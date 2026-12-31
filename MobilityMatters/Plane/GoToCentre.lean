module

public import MobilityMatters.Plane.SmallestDisk
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-!
# Go-to-the-centre (GtC) is contracting, and it keeps every edge

Hub task 6831, step S1 of the plan in `Survey/NearGathering/SsyncDisorientedModel.lean`.  Pure plane
geometry: neither the model nor the engine is imported, and no survey row is proved here.

Source: [Castenow2022Unifying] (Castenow, Harbig, Jung, Knollmann, Meyer auf der Heide),
pp. 23:8, 23:11-23:12, 23:27-23:29, 23:42.  `V` is the viewing range (the paper scales it to `1` in
Algorithm 4), `S` is the finite set of the points that a robot at `p` sees, its own point included,
all within `V` of `p`.

| source | Lean name | status |
|---|---|---|
| Definition 1, p. 23:8 (λ-centered point) | `IsCentered` | DEFINED |
| Definition 11, p. 23:11 (scaled polytope `Q(p, β)`) | `scaledHull` | DEFINED |
| Algorithm 4, p. 23:27 (GtC) | `gtc`, `limitTimes`, `gtcTime` | DEFINED |
| Algorithm 4, lines 6-7: the target is in every limit circle, and closest to the centre | `gtc_limit`, `gtc_closest` | PROVED |
| Lemma 26, p. 23:27 (the centre is `√3/8`-centered) | `center_isCentered` | PROVED, with the better constant `1/2` |
| half-way to the centre stays in every limit circle | `halfway_limit` | PROVED |
| every move goes at least half way | `half_le_gtcTime`, `gtc_half_way` | PROVED |
| Theorem 13, p. 23:12, for a point on the segment from `p` to an α-centered point | `IsCentered.lineMap` | PROVED (this case only) |
| Theorem 14, p. 23:12, the two conditions on the target: `(√3/8, 1/2)` | `gtc_alpha_beta` | PROVED, with `(1/2, 1/2)` |
| Theorem 14 with Theorem 13: the target is λ-centered | `gtc_isCentered` | PROVED, `λ = 1/4` |
| the "invariant" of Definition 2, p. 23:8 | `gtc_frame` | PROVED |
| the "collapsing" of Definition 3, p. 23:8, threshold `V/2` | `gtc_eq_center` | PROVED |
| the two edge bounds used in Lemma 43, p. 23:42 | `gtc_edge_both`, `gtc_edge_one` | PROVED for GtC |
| the same for all points of the two collision vectors, p. 23:42 | `gtc_edge_segments` | PROVED for GtC |
| Theorem 18, Lemmas 33 to 43 for a general protocol | none | NOT STATED (hub tasks 6832 to 6835) |

## Remarks

* **Another proof of Lemma 26.**  The paper takes a segment parallel to a side of an acute triangle.
  Here the centre `c` is a convex combination of at most three contact points (`sed_contact`,
  separation, Carathéodory).  The largest weight, of a contact point `a`, is at least `1/3`, so
  `c - (a - c)/2` is also in the hull, and `c` is the midpoint of a segment whose length is the radius,
  hence at least half the diameter.  The upper bound `1/2` on that weight is not needed.
* **Edge bounds.**  The proof of Lemma 43 uses them for every λ-contracting protocol, although
  Definition 2 asks only that the graph stays connected (remark 1 of the model file).  They are proved
  here for GtC only, from the limit circles: both ends of both moves are in the disc of radius `V/2`
  about the midpoint of the edge.
-/

namespace MobilityMatters.Survey.NearGathering.Contracting

open MobilityMatters.Plane hiding midpoint
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
open AffineMap (lineMap)

/-! ## Definitions -/

/-- **[Castenow2022Unifying] Definition 1 (p. 23:8)**: `x` is a `lam`-centered point of `Q`, the
midpoint of a segment contained in `Q` whose length is `lam` times the diameter of `Q`. -/
def IsCentered (lam : ℝ) (Q : Set P) (x : P) : Prop :=
  ∃ a b : P, segment ℝ a b ⊆ Q ∧ x = midpoint ℝ a b ∧ dist a b = lam * Metric.diam Q

/-- **[Castenow2022Unifying] Definition 11 (p. 23:11)**: the polytope `Q(c, β)`, the image of `Q` under
the homothety with centre `c` and factor `1 - β`. -/
def scaledHull (Q : Set P) (c : P) (β : ℝ) : Set P := (fun z => c + (1 - β) • (z - c)) '' Q

/-- The parameters `t` in `[0, 1]` for which the point at `t` on the segment from `p` to the centre
is in every limit circle (Algorithm 4, lines 3 to 6): the disc of radius `V/2` about the midpoint of
`p` and `q`, for every point `q` seen. -/
def limitTimes (V : ℝ) (S : Finset P) (p : P) : Set ℝ :=
  {t | t ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ q ∈ S, dist (lineMap p (center S) t : P) (midpoint ℝ p q) ≤ V / 2}

/-- The largest admissible parameter. -/
noncomputable def gtcTime (V : ℝ) (S : Finset P) (p : P) : ℝ := sSup (limitTimes V S p)

/-- **Go-to-the-centre, [Castenow2022Unifying] Algorithm 4 (p. 23:27)**, viewing range `V`: the point of
the segment from `p` to the centre of the smallest enclosing circle of `S` that is in every limit
circle and closest to the centre. -/
noncomputable def gtc (V : ℝ) (S : Finset P) (p : P) : P := lineMap p (center S) (gtcTime V S p)

/-! ## Centered points -/

/-- A segment that is long enough can be shortened to the exact length of Definition 1. -/
theorem isCentered_of_le {lam : ℝ} (hlam : 0 ≤ lam) {Q : Set P} (hQ : Convex ℝ Q) {a b : P}
    (ha : a ∈ Q) (hb : b ∈ Q) (h : lam * Metric.diam Q ≤ dist a b) :
    IsCentered lam Q (midpoint ℝ a b) := by
  have h0 : 0 ≤ lam * Metric.diam Q := mul_nonneg hlam Metric.diam_nonneg
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ s * dist a b = lam * Metric.diam Q := by
    rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with h1 | h1
    · exact ⟨0, le_rfl, zero_le_one, by rw [← h1] at h ⊢; linarith⟩
    · exact ⟨lam * Metric.diam Q / dist a b, div_nonneg h0 h1.le, (div_le_one h1).2 h,
        div_mul_cancel₀ _ h1.ne'⟩
  have hm : midpoint ℝ a b ∈ Q := hQ.segment_subset ha hb (midpoint_mem_segment a b)
  refine ⟨lineMap (midpoint ℝ a b) a s, lineMap (midpoint ℝ a b) b s,
    hQ.segment_subset (hQ.lineMap_mem hm ha ⟨hs0, hs1⟩) (hQ.lineMap_mem hm hb ⟨hs0, hs1⟩), ?_, ?_⟩
  · simp only [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]
    module
  · rw [← hs, dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hs0]

/-- A centered point is centered for every smaller constant. -/
theorem IsCentered.mono {lam mu : ℝ} {Q : Set P} {x : P} (h : IsCentered lam Q x)
    (hQ : Convex ℝ Q) (hmu : 0 ≤ mu) (hle : mu ≤ lam) : IsCentered mu Q x := by
  obtain ⟨a, b, hs, rfl, hd⟩ := h
  refine isCentered_of_le hmu hQ (hs (left_mem_segment ℝ a b)) (hs (right_mem_segment ℝ a b)) ?_
  rw [hd]
  exact mul_le_mul_of_nonneg_right hle Metric.diam_nonneg

/-- A centered point of `Q` is in `Q`. -/
theorem IsCentered.mem {lam : ℝ} {Q : Set P} {x : P} (h : IsCentered lam Q x) : x ∈ Q := by
  obtain ⟨a, b, hs, rfl, -⟩ := h
  exact hs (midpoint_mem_segment a b)

/-- **Theorem 13 of [Castenow2022Unifying] (p. 23:12) on a segment**: going the part `t` of the way from
a point of `Q` to a `lam`-centered point ends in a `t * lam`-centered point. -/
theorem IsCentered.lineMap {lam : ℝ} {Q : Set P} {c p : P} (h : IsCentered lam Q c)
    (hQ : Convex ℝ Q) (hp : p ∈ Q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsCentered (t * lam) Q (AffineMap.lineMap p c t) := by
  obtain ⟨a, b, hs, rfl, hd⟩ := h
  have ha := hs (left_mem_segment ℝ a b)
  have hb := hs (right_mem_segment ℝ a b)
  refine ⟨AffineMap.lineMap p a t, AffineMap.lineMap p b t,
    hQ.segment_subset (hQ.lineMap_mem hp ha ht) (hQ.lineMap_mem hp hb ht), ?_, ?_⟩
  · simp only [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]
    module
  · rw [mul_assoc, ← hd, dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht.1]

/-! ## The centre of the smallest enclosing circle is `1/2`-centered -/

/-- Every closed half-plane bounded by a line through the centre contains a contact point.  (The
statement and proof of `sed_contact` in `Survey/Convergence/Rows/LimitedSsyncAndo.lean`, a proof file
of another family that is not imported here.) -/
private theorem sed_contact {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) (w : P) :
    ∃ x ∈ S, dist x c = ρ ∧ 0 ≤ inner ℝ w (x - c) := by
  have hS := isSED_nonempty h
  by_contra hn
  push Not at hn
  have hρ : 0 ≤ ρ := by
    obtain ⟨x, hx⟩ := hS
    exact dist_nonneg.trans (h.1 x hx)
  have key : ∀ x ∈ S, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      dist x (c - t • w) ^ 2 < ρ ^ 2 := by
    intro x hx
    have e : ∀ t : ℝ, dist x (c - t • w) ^ 2 =
        dist x c ^ 2 - t * (-(2 * inner ℝ w (x - c)) - t * ‖w‖ ^ 2) := fun t => by
      rw [dist_eq_norm, dist_eq_norm, show x - (c - t • w) = (x - c) + t • w by abel,
        norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
      ring
    rcases (h.1 x hx).lt_or_eq with hlt | heq
    · have hc : Filter.Tendsto (fun t : ℝ => dist x c ^ 2 -
          t * (-(2 * inner ℝ w (x - c)) - t * ‖w‖ ^ 2)) (nhds 0)
          (nhds (dist x c ^ 2 - 0 * (-(2 * inner ℝ w (x - c)) - 0 * ‖w‖ ^ 2))) :=
        Continuous.tendsto (by fun_prop) 0
      have hl : dist x c ^ 2 - 0 * (-(2 * inner ℝ w (x - c)) - 0 * ‖w‖ ^ 2) < ρ ^ 2 := by
        have := dist_nonneg (x := x) (y := c)
        nlinarith
      filter_upwards [(hc.eventually_lt_const hl).filter_mono nhdsWithin_le_nhds] with t ht
      rw [e]; exact ht
    · have hd := hn x hx heq
      have hc : Filter.Tendsto (fun t : ℝ => -(2 * inner ℝ w (x - c)) - t * ‖w‖ ^ 2) (nhds 0)
          (nhds (-(2 * inner ℝ w (x - c)) - 0 * ‖w‖ ^ 2)) := Continuous.tendsto (by fun_prop) 0
      filter_upwards [(hc.eventually_const_lt (u := 0) (by linarith)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      rw [e, heq]
      have := mul_pos (Set.mem_Ioi.1 ht0) ht
      linarith
  obtain ⟨t, ht⟩ := ((Finset.eventually_all S).2 key).exists
  have hlt : S.sup' hS (fun x => dist x (c - t • w)) < ρ :=
    (Finset.sup'_lt_iff hS).2 fun x hx => lt_of_pow_lt_pow_left₀ 2 hρ (ht x hx)
  exact absurd (h.2 _ _ fun x hx => Finset.le_sup' (fun x => dist x _) hx) (not_le.2 hlt)

/-- **The centre is in the convex hull of the contact points** (the points of `S` on the circle). -/
theorem center_mem_contact_hull {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) :
    c ∈ convexHull ℝ {x : P | x ∈ S ∧ dist x c = ρ} := by
  by_contra hn
  have hfin : ({x : P | x ∈ S ∧ dist x c = ρ}).Finite := S.finite_toSet.subset fun x hx => hx.1
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isClosed_convexHull ℝ) hn
  obtain ⟨x, hx, hd, h0⟩ := sed_contact h (-(InnerProductSpace.toDual ℝ P).symm f)
  rw [inner_neg_left, InnerProductSpace.toDual_symm_apply, map_sub] at h0
  have := h2 x (subset_convexHull ℝ _ ⟨hx, hd⟩)
  linarith

/-- **Three contact points, one of weight at least `1/3`**: for some contact point `a`, the hull also
contains the point `c - (a - c)/2`. -/
theorem exists_contact_opposite {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) :
    ∃ a ∈ S, dist a c = ρ ∧ c - (1 / 2 : ℝ) • (a - c) ∈ convexHull ℝ (S : Set P) := by
  classical
  obtain ⟨ι, _, z, w, hz, hai, hw0, hw1, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull (center_mem_contact_hull h)
  have hz' : ∀ i, z i ∈ S ∧ dist (z i) c = ρ := fun i => hz ⟨i, rfl⟩
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    have h3 : Module.finrank ℝ P = 2 := by simp
    omega
  obtain ⟨k, hk⟩ : ∃ k, 1 / 3 ≤ w k := by
    by_contra hn
    push Not at hn
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      rw [h0, Finset.sum_empty] at hw1
      exact zero_ne_one hw1
    have h1 := Finset.sum_lt_sum_of_nonempty hne fun i _ => hn i
    rw [hw1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hcard
    linarith
  refine ⟨z k, (hz' k).1, (hz' k).2, ?_⟩
  have e : c - (1 / 2 : ℝ) • (z k - c) =
      ∑ i, ((3 / 2 : ℝ) * w i - if i = k then 1 / 2 else 0) • z i := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hwz, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    module
  rw [e]
  refine (convex_convexHull ℝ (S : Set P)).sum_mem (fun i _ => ?_) ?_
    fun i _ => subset_convexHull ℝ _ (hz' i).1
  · by_cases hi : i = k
    · subst hi; rw [ite_eq_left rfl]; linarith
    · rw [ite_eq_right hi]; have := hw0 i; linarith
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, Finset.sum_ite_eq']
    norm_num

/-- The diameter is at most twice the radius of an enclosing circle. -/
theorem diam_le_two_radius {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) :
    Metric.diam (S : Set P) ≤ 2 * ρ := by
  obtain ⟨x, hx⟩ := isSED_nonempty h
  have hρ : 0 ≤ ρ := dist_nonneg.trans (h.1 x hx)
  refine Metric.diam_le_of_forall_dist_le (by linarith) fun a ha b hb => ?_
  have h1 := h.1 a ha
  have h2 := h.1 b hb
  have := dist_triangle_right a b c
  linarith

/-- **The centre is the midpoint of a segment of the hull whose length is the radius**, which is at
least half the diameter. -/
theorem center_midpoint {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) :
    ∃ a ∈ convexHull ℝ (S : Set P), ∃ b ∈ convexHull ℝ (S : Set P),
      c = midpoint ℝ a b ∧ dist a b = ρ ∧ Metric.diam (S : Set P) / 2 ≤ dist a b := by
  obtain ⟨a, ha, hd, hb⟩ := exists_contact_opposite h
  have hc : c ∈ convexHull ℝ (S : Set P) :=
    convexHull_mono (fun x hx => hx.1) (center_mem_contact_hull h)
  have hl : dist (midpoint ℝ c a) (c - (1 / 2 : ℝ) • (a - c)) = ρ := by
    rw [← hd, dist_eq_norm, dist_eq_norm]
    congr 1
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  refine ⟨midpoint ℝ c a, (convex_convexHull ℝ _).segment_subset hc (subset_convexHull ℝ _ ha)
    (midpoint_mem_segment c a), _, hb, ?_, hl, ?_⟩
  · simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  · rw [hl]
    have := diam_le_two_radius h
    linarith

/-- **[Castenow2022Unifying] Lemma 26 (p. 23:27), with the constant `1/2`** in place of `√3/8`: the
centre of the smallest enclosing circle is a `1/2`-centered point of the convex hull. -/
theorem center_isCentered {S : Finset P} (hS : S.Nonempty) :
    IsCentered (1 / 2) (convexHull ℝ (S : Set P)) (center S) := by
  obtain ⟨a, ha, b, hb, hc, -, hd⟩ := center_midpoint (isSED_center hS)
  rw [hc]
  refine isCentered_of_le (by norm_num) (convex_convexHull ℝ _) ha hb ?_
  rw [convexHull_diam]
  linarith

/-! ## The limit circles -/

section Limit

variable {V : ℝ} {S : Finset P} {p : P}

/-- The centre is within `V` of every point seen. -/
theorem center_near (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) {q : P} (hq : q ∈ S) :
    dist (center S) q ≤ V := by
  have h := isSED_center ⟨p, hp⟩
  rw [dist_comm]
  exact (h.1 q hq).trans (h.2 p V fun x hx => by rw [dist_comm]; exact hV x hx)

/-- **Half-way to the centre stays in every limit circle.** -/
theorem halfway_limit (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) {q : P} (hq : q ∈ S) :
    dist (midpoint ℝ p (center S)) (midpoint ℝ p q) ≤ V / 2 := by
  have h1 := dist_midpoint_midpoint_le p (center S) p q
  have h2 := center_near hp hV hq
  rw [dist_self] at h1
  linarith

theorem half_mem_limitTimes (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) :
    (1 / 2 : ℝ) ∈ limitTimes V S p := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun q hq => ?_⟩
  have h := halfway_limit hp hV hq
  rwa [midpoint, invOf_eq_inv, ← one_div] at h

theorem isCompact_limitTimes (V : ℝ) (S : Finset P) (p : P) : IsCompact (limitTimes V S p) := by
  have e : limitTimes V S p = Set.Icc (0 : ℝ) 1 ∩
      ⋂ q ∈ S, {t | dist (lineMap p (center S) t : P) (midpoint ℝ p q) ≤ V / 2} := by
    ext t; simp [limitTimes]
  rw [e]
  refine isCompact_Icc.inter_right (isClosed_biInter fun q _ => ?_)
  exact isClosed_le (AffineMap.lineMap_continuous.dist continuous_const) continuous_const

theorem gtcTime_mem (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) :
    gtcTime V S p ∈ limitTimes V S p :=
  (isCompact_limitTimes V S p).sSup_mem ⟨_, half_mem_limitTimes hp hV⟩

theorem le_gtcTime {t : ℝ} (ht : t ∈ limitTimes V S p) : t ≤ gtcTime V S p :=
  le_csSup (isCompact_limitTimes V S p).bddAbove ht

/-- **Every move goes at least half way** to the centre. -/
theorem half_le_gtcTime (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) : 1 / 2 ≤ gtcTime V S p :=
  le_gtcTime (half_mem_limitTimes hp hV)

theorem gtcTime_le_one (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) : gtcTime V S p ≤ 1 :=
  (gtcTime_mem hp hV).1.2

/-- Every move goes at least half way, as distances. -/
theorem gtc_half_way (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) :
    dist p (center S) / 2 ≤ dist p (gtc V S p) := by
  have h := half_le_gtcTime hp hV
  rw [gtc, dist_left_lineMap, Real.norm_of_nonneg (by linarith)]
  have := mul_le_mul_of_nonneg_right h (dist_nonneg (x := p) (y := center S))
  linarith

/-- Algorithm 4, line 6: the target is on the segment from `p` to the centre. -/
theorem gtc_mem_segment (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) :
    gtc V S p ∈ segment ℝ p (center S) := by
  rw [segment_eq_image_lineMap]
  exact ⟨_, (gtcTime_mem hp hV).1, rfl⟩

/-- Algorithm 4, line 6: **the target is in every limit circle**. -/
theorem gtc_limit (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) {q : P} (hq : q ∈ S) :
    dist (gtc V S p) (midpoint ℝ p q) ≤ V / 2 := (gtcTime_mem hp hV).2 q hq

/-- Algorithm 4, line 7: **no point of the segment in every limit circle is closer to the centre.** -/
theorem gtc_closest (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) {x : P}
    (hx : x ∈ segment ℝ p (center S)) (hl : ∀ q ∈ S, dist x (midpoint ℝ p q) ≤ V / 2) :
    dist (gtc V S p) (center S) ≤ dist x (center S) := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have h1 := le_gtcTime (V := V) (S := S) (p := p) ⟨ht, hl⟩
  have h2 := gtcTime_le_one hp hV
  rw [gtc, dist_lineMap_right, dist_lineMap_right, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

/-- "Collapsing" (Definition 3, p. 23:8), threshold `V/2`: if the points seen have diameter at most
`V/2`, the target is the centre itself, so robots that see the same points get the same target. -/
theorem gtc_eq_center (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V)
    (hd : Metric.diam (S : Set P) ≤ V / 2) : gtc V S p = center S := by
  have h := isSED_center ⟨p, hp⟩
  have hr : ∀ x ∈ S, dist (center S) x ≤ V / 2 := fun x hx => by
    rw [dist_comm]
    refine (h.1 x hx).trans ((h.2 p _ fun y hy => ?_).trans hd)
    exact Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hy hp
  have h1 : (1 : ℝ) ∈ limitTimes V S p := by
    refine ⟨⟨zero_le_one, le_rfl⟩, fun q hq => ?_⟩
    rw [AffineMap.lineMap_apply_one]
    have := dist_midpoint_midpoint_le (center S) (center S) p q
    rw [_root_.midpoint_self] at this
    have := hr p hp
    have := hr q hq
    linarith
  rw [gtc, le_antisymm (gtcTime_le_one hp hV) (le_gtcTime h1), AffineMap.lineMap_apply_one]

/-! ## GtC is contracting -/

/-- **[Castenow2022Unifying] Theorem 14 (p. 23:12), the target, with `(1/2, 1/2)`** in place of
`(√3/8, 1/2)`: the centre is a `1/2`-centered point of the hull, and the target is in the hull scaled
by `1/2` about the centre (Definition 12, p. 23:11). -/
theorem gtc_alpha_beta (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) :
    IsCentered (1 / 2) (convexHull ℝ (S : Set P)) (center S) ∧
      gtc V S p ∈ scaledHull (convexHull ℝ (S : Set P)) (center S) (1 / 2) := by
  have hc := center_isCentered ⟨p, hp⟩
  have h1 := half_le_gtcTime hp hV
  have h2 := gtcTime_le_one hp hV
  refine ⟨hc, lineMap p (center S) (2 * gtcTime V S p - 1), (convex_convexHull ℝ _).lineMap_mem
    (subset_convexHull ℝ _ hp) hc.mem ⟨by linarith, by linarith⟩, ?_⟩
  simp only [gtc, AffineMap.lineMap_apply_module]
  module

/-- **GtC is contracting with `λ = 1/4`** (Theorems 13 and 14, p. 23:12): the target is a
`1/4`-centered point of the convex hull of the points seen. -/
theorem gtc_isCentered (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) :
    IsCentered (1 / 4) (convexHull ℝ (S : Set P)) (gtc V S p) := by
  have h := (center_isCentered ⟨p, hp⟩).lineMap (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ hp) (gtcTime_mem hp hV).1
  have h1 := half_le_gtcTime hp hV
  exact h.mono (convex_convexHull ℝ _) (by norm_num) (by linarith)

/-- The target is in the convex hull of the points seen. -/
theorem gtc_mem_hull (hp : p ∈ S) (hV : ∀ q ∈ S, dist p q ≤ V) :
    gtc V S p ∈ convexHull ℝ (S : Set P) := (gtc_isCentered hp hV).mem

end Limit

/-! ## The edges -/

section Edges

variable {V : ℝ} {S T : Finset P} {p q : P}

/-- The whole move is in the limit circle of every point seen. -/
theorem move_limit (hp : p ∈ S) (hV : ∀ r ∈ S, dist p r ≤ V) (hq : q ∈ S) {y : P}
    (hy : y ∈ segment ℝ p (gtc V S p)) : dist y (midpoint ℝ p q) ≤ V / 2 := by
  have h1 : p ∈ Metric.closedBall (midpoint ℝ p q) (V / 2) := by
    rw [Metric.mem_closedBall, dist_left_midpoint, Real.norm_of_nonneg zero_le_two]
    have := hV q hq
    linarith
  exact (convex_closedBall _ _).segment_subset h1 (gtc_limit hp hV hq) hy

/-- **All points of the two moves of an edge are within `V`** (p. 23:42): `S` and `T` are the points
seen from `p` and from `q`, and each sees the other. -/
theorem gtc_edge_segments (hp : p ∈ S) (hS : ∀ r ∈ S, dist p r ≤ V) (hq : q ∈ T)
    (hT : ∀ r ∈ T, dist q r ≤ V) (hqS : q ∈ S) (hpT : p ∈ T) {y z : P}
    (hy : y ∈ segment ℝ p (gtc V S p)) (hz : z ∈ segment ℝ q (gtc V T q)) : dist y z ≤ V := by
  have h1 := move_limit hp hS hqS hy
  have h2 := move_limit hq hT hpT hz
  rw [_root_.midpoint_comm] at h2
  have := dist_triangle_right y z (midpoint ℝ p q)
  linarith

/-- **First edge bound of Lemma 43 (p. 23:42), for GtC**: both ends of an edge move, and the targets
are within `V`. -/
theorem gtc_edge_both (hp : p ∈ S) (hS : ∀ r ∈ S, dist p r ≤ V) (hq : q ∈ T)
    (hT : ∀ r ∈ T, dist q r ≤ V) (hqS : q ∈ S) (hpT : p ∈ T) :
    dist (gtc V S p) (gtc V T q) ≤ V :=
  gtc_edge_segments hp hS hq hT hqS hpT (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

/-- **Second edge bound of Lemma 43 (p. 23:42), for GtC**: one end moves, the other is inactive, and
the target is within `V` of the inactive robot. -/
theorem gtc_edge_one (hp : p ∈ S) (hS : ∀ r ∈ S, dist p r ≤ V) (hqS : q ∈ S) :
    dist (gtc V S p) q ≤ V := by
  have h1 := gtc_limit hp hS hqS
  have h2 : dist q (midpoint ℝ p q) ≤ V / 2 := by
    rw [dist_right_midpoint, Real.norm_of_nonneg zero_le_two]
    have := hS q hqS
    linarith
  have := dist_triangle_right (gtc V S p) q (midpoint ℝ p q)
  linarith

end Edges

/-! ## Frames -/

/-- **GtC is invariant** (Definition 2, p. 23:8): computed in the coordinates of a frame, with the
viewing range in the unit of the frame, it gives the coordinates of the same point. -/
theorem gtc_frame (F : Frame) (V : ℝ) {S : Finset P} (hS : S.Nonempty) (p : P) :
    gtc (F.scale * V) (S.image F.toLocal) (F.toLocal p) = F.toLocal (gtc V S p) := by
  have hl : ∀ t : ℝ, (lineMap (F.toLocal p) (F.toLocal (center S)) t : P) =
      F.toLocal (lineMap p (center S) t) := fun t => ((affF F).apply_lineMap p (center S) t).symm
  have e : limitTimes (F.scale * V) (S.image F.toLocal) (F.toLocal p) = limitTimes V S p := by
    ext t
    simp only [limitTimes, Set.mem_ofPred_eq, center_frame F hS, Finset.forall_mem_image, hl,
      ← frame_midpoint, frame_dist, mul_div_assoc, mul_le_mul_iff_right₀ F.scale_pos]
  rw [gtc, gtc, gtcTime, gtcTime, e, center_frame F hS, hl]

end MobilityMatters.Survey.NearGathering.Contracting
