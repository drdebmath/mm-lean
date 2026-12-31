module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterPaths
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHcbSegLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterAngles

@[expose] public section

/-!
# UCF ASYNC (#1329): one event keeps a Half-disk case-B transfer

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6, off-line case-B progress | `hdg_caseB_step` | PROVED |

Proof (Flocchini2017Uniform, procedure Half-disk p. 36, Lemma 5.3.6 pp. 61-63). The target `e`
is on `SEC` and on the principal line, so it is the anchor `x a` or `x b` (`hcb_anchor`), which do
not move. The chord `[x i, F'(e)]` meets the line only at `F'(e)` (`hcb_seg_line`); landing there
leaves the singleton `{x' i}`. Otherwise the residual path lies on `[x' i, F'(e)]` (`hcb_order`).
The angle from `e` does not increase along the chord, strictly if `i` moved (`hdg_angle_seg_lt`).
For another robot `j`: a singleton did not move; a radial robot keeps its angle (same ray) and,
being on the line, has angle `0` or `π`, so it never ties with `x' i` (`hdg_cross_eq_zero_iff`);
a case-B robot towards the opposite anchor only increases its angle from `e` (`hdg_angle_neg`); a
case-B robot towards `e` would tie with `i` in angle and distance on the Half-disk side, hence
coincide with it (`hdg_eq_of_angle_dist`). On a tie at `x'` neither robot moved, and the order at
`x` applies. Added import: AsyncCircleLookHalfDiskOuterAngles (sibling, already in the parent's
closure). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The cross product is additive in its second argument: `cross w (a + b) = cross w a + cross w b`. -/
theorem hcb_cross_add (w a b : P) : cross w (a + b) = cross w a + cross w b :=
  dup_hcb_cross_add w a b

/-- Order on a segment: if `y` lies on the segment from `a` to `f` and `x` lies on the segment from `a` to `y`, then `y` lies on the segment from `x` to `f`. -/
theorem hcb_order {a f x y : P} (hy : y ∈ segment ℝ a f) (hx : x ∈ segment ℝ a y) :
    y ∈ segment ℝ x f :=
  mem_segment_iff_wbtw.2 ((mem_segment_iff_wbtw.1 hy).trans_left_right (mem_segment_iff_wbtw.1 hx))

/-- A segment from a point off the line of `u` to a point on it meets the line only there. -/
theorem hcb_seg_line {o u xj A q : P} (hxj : cross u (xj - o) ≠ 0) (hA : cross u (A - o) = 0)
    (hq : q ∈ segment ℝ xj A) (hc : cross u (q - o) = 0) : q = A :=
  dup_hcb_seg_line hxj hA hq hc

/-- Two vectors of equal norm on one line through `0` are equal or opposite. -/
theorem hcb_anchor {u v : P} (hu0 : u ≠ 0) (hn : ‖v‖ = ‖u‖) (hc : cross u v = 0) :
    v = u ∨ v = -u :=
  dup_hcb_anchor hu0 hn hc

/-- Vectors on the line of `v ≠ 0` span that line with every other vector on it. -/
theorem hcb_cross_par {v w z : P} (hv : v ≠ 0) (hw : cross v w = 0) (hz : cross v z = 0) :
    cross w z = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, w = l • v := ⟨_, hdo_parallel hv hw⟩
  rw [hl, hdo_cross_comm, hdo_cross_smul, hdo_cross_comm z v, hz]
  ring

/-- An off-line case-B transfer robot (procedure Half-disk, case B) after one event that moves
every robot inside its path: its residual path is a singleton or it is still a case-B transfer
towards the same anchor. -/
theorem hdg_caseB_step {n : ℕ} {x x' : Fin n → P} {p p' : Fin n → Set P} {a b i : Fin n} {e : P}
    (hinj : Function.Injective x)
    (hS : IsHalfDisk (Finset.univ.image x)) (hnc : ¬ IsCentral (Finset.univ.image x))
    (hr : 0 < radius (Finset.univ.image x))
    (hab : Antipodal (Finset.univ.image x) (x a) (x b)) (hpa : p a = {x a}) (hpb : p b = {x b})
    (hall : ∀ k, p k = {x k} ∨
      (cross (x a - center (Finset.univ.image x)) (x k - center (Finset.univ.image x)) = 0 ∧
        ¬ InSED3 (Finset.univ.image x) (x k) ∧
        p k ⊆ segment ℝ (x k) (antiFoot (Finset.univ.image x) (x k)) ∧
        ∀ j, j ≠ k → SameRay ℝ (x j - center (Finset.univ.image x)) (x k - center (Finset.univ.image x)) →
          dist (x k) (center (Finset.univ.image x)) < dist (x j) (center (Finset.univ.image x))) ∨
      ∃ e, CentralHalfCaseB (Finset.univ.image x) x p (x a - center (Finset.univ.image x)) k e)
    (hmem' : ∀ k, x' k ∈ p' k) (hsub : ∀ k, p' k ⊆ p k)
    (hseg : ∀ k, x' k ≠ x k → p' k = {x' k} ∨
      ∃ y, p k = segment ℝ (x k) y ∧ p' k = segment ℝ (x' k) y)
    (hc : center (Finset.univ.image x') = center (Finset.univ.image x))
    (hρ : radius (Finset.univ.image x') = radius (Finset.univ.image x))
    (hi : CentralHalfCaseB (Finset.univ.image x) x p (x a - center (Finset.univ.image x)) i e) :
    p' i = {x' i} ∨ CentralHalfCaseB (Finset.univ.image x') x' p' (x' a - center (Finset.univ.image x')) i e := by
  set S := Finset.univ.image x with hSdef
  set S' := Finset.univ.image x' with hS'def
  obtain ⟨heS, heSEC, hecr, hicr, hisub, hicl⟩ := hi
  have hmemS : ∀ k, x k ∈ S := fun k => Finset.mem_image_of_mem x (Finset.mem_univ k)
  have hxo : ∀ k, x k ≠ center S := fun k h =>
    hnc (show center S ∈ S from h ▸ hmemS k)
  have hxa' : x' a = x a := by
    have := hsub a (hmem' a)
    rw [hpa] at this
    exact this
  have hxb' : x' b = x b := by
    have := hsub b (hmem' b)
    rw [hpb] at this
    exact this
  have hv0 : x a - center S ≠ 0 := sub_ne_zero.2 (hxo a)
  have heo : e ≠ center S := fun h => hnc (show center S ∈ S from h ▸ heS)
  have hen : ‖e - center S‖ = ‖x a - center S‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, show dist e (center S) = radius S from heSEC,
      show dist (x a) (center S) = radius S from hab.1]
  have heab : e = x a ∨ e = x b := by
    rcases hcb_anchor hv0 hen hecr with h | h
    · left; exact sub_left_inj.1 h
    · right
      rw [hab.2.2, neg_neg] at h
      exact sub_left_inj.1 h
  have hev : cross (e - center S) (x a - center S) = 0 := by
    rw [hdo_cross_comm, hecr, neg_zero]
  have hcrossE : ∀ z, cross (x a - center S) z ≠ 0 → cross (e - center S) z ≠ 0 :=
    fun z hz h => hz (hcb_cross_par (sub_ne_zero.2 heo) hev h)
  have hcrossE2 : ∀ z, cross (x a - center S) z = 0 → cross (e - center S) z = 0 :=
    fun z h => hcb_cross_par hv0 hecr h
  have hAe : antiFoot S e - center S =
      (radius S / 3 / dist e (center S)) • (e - center S) := by
    unfold antiFoot; rw [add_sub_cancel_left]
  have hμ : 0 < radius S / 3 / dist e (center S) := div_pos (by linarith) (dist_pos.2 heo)
  have hAline : cross (x a - center S) (antiFoot S e - center S) = 0 := by
    rw [hAe, hdo_cross_smul, hecr, mul_zero]
  have hAF' : antiFoot S' e = antiFoot S e := by unfold antiFoot; rw [hc, hρ]
  have hxi' : x' i ∈ segment ℝ (x i) (antiFoot S e) := hisub (hsub i (hmem' i))
  by_cases hsing : p' i = {x' i}
  · left; exact hsing
  right
  have hon' : cross (x a - center S) (x' i - center S) ≠ 0 := by
    intro h0
    have hA := hcb_seg_line hicr hAline hxi' h0
    apply hsing
    have hne : x' i ≠ x i := by
      intro h
      rw [h] at h0
      exact hicr h0
    rcases hseg i hne with h | ⟨y, hy1, hy2⟩
    · exact h
    · have hyp : y ∈ p i := by rw [hy1]; exact right_mem_segment ℝ _ _
      have hxp : x' i ∈ segment ℝ (x i) y := by rw [← hy1]; exact hsub i (hmem' i)
      have hyf := hcb_order (hisub hyp) hxp
      rw [← hA, segment_same, Set.mem_singleton_iff] at hyf
      rw [hy2, hyf, segment_same]
  have hx'io : x' i ≠ center S := by
    intro h
    apply hon'
    rw [h, sub_self, hdo_cross_zero]
  have hθi : EuclideanGeometry.angle e (center S) (x' i) ≤
        EuclideanGeometry.angle e (center S) (x i) ∧
      (x' i ≠ x i → EuclideanGeometry.angle e (center S) (x' i) <
        EuclideanGeometry.angle e (center S) (x i)) := by
    have hlt : x' i ≠ x i → EuclideanGeometry.angle e (center S) (x' i) <
        EuclideanGeometry.angle e (center S) (x i) :=
      fun hne => hdg_angle_seg_lt hμ heo (hcrossE _ hicr) hxi' hne
    refine ⟨?_, hlt⟩
    by_cases hne : x' i = x i
    · rw [hne]
    · exact (hlt hne).le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases heab with h | h
    · rw [h, ← hxa']; exact Finset.mem_image_of_mem x' (Finset.mem_univ a)
    · rw [h, ← hxb']; exact Finset.mem_image_of_mem x' (Finset.mem_univ b)
  · show dist e (center S') = radius S'
    rw [hc, hρ]
    exact heSEC
  · rw [hc, hxa']; exact hecr
  · rw [hc, hxa']; exact hon'
  · rw [hAF']
    by_cases hne : x' i = x i
    · rw [hne]; exact (hsub i).trans hisub
    · rcases hseg i hne with h | ⟨y, hy1, hy2⟩
      · exact absurd h hsing
      · have hyp : y ∈ p i := by rw [hy1]; exact right_mem_segment ℝ _ _
        have hxp : x' i ∈ segment ℝ (x i) y := by rw [← hy1]; exact hsub i (hmem' i)
        have hyf := hcb_order (hisub hyp) hxp
        rw [hy2]
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hyf
  · intro j hji hje
    unfold theta
    rw [hc]
    rcases hall j with hj | hj | ⟨ej, hjB⟩
    · -- a robot with a singleton path did not move
      have hxj : x' j = x j := by
        have := hsub j (hmem' j)
        rw [hj] at this
        exact this
      rw [hxj] at hje ⊢
      have hcl := hicl j hji hje
      unfold theta at hcl
      refine ⟨hθi.1.trans hcl.1, fun ht => ?_⟩
      by_cases hne : x' i = x i
      · rw [hne] at ht ⊢; exact hcl.2 ht
      · exfalso
        have := hθi.2 hne
        linarith [hcl.1]
    · -- a radial robot keeps its angle and lies on the line
      obtain ⟨hjx, hjout, hjsub, -⟩ := hj
      obtain ⟨lj, hlj0, -, hlj⟩ := hdo_radial (hxo j) hjout hr (hjsub (hsub j (hmem' j)))
      have hxje : x j ≠ e := by
        intro h
        have hjab : j = a ∨ j = b := by
          rcases heab with h' | h'
          · left; exact hinj (h.trans h')
          · right; exact hinj (h.trans h')
        have hpj : p j = {x j} := by
          rcases hjab with h' | h' <;> rw [h']
          · exact hpa
          · exact hpb
        apply hje
        have := hsub j (hmem' j)
        rw [hpj] at this
        rw [show x' j = x j from this, h]
      have hθj : EuclideanGeometry.angle e (center S) (x' j) =
          EuclideanGeometry.angle e (center S) (x j) := by
        rw [hdg_angle_def, hdg_angle_def, hlj, InnerProductGeometry.angle_smul_right_of_pos _ _ hlj0]
      have hcl := hicl j hji hxje
      unfold theta at hcl
      refine ⟨by rw [hθj]; exact hθi.1.trans hcl.1, fun ht => ?_⟩
      exfalso
      rw [hθj] at ht
      have h1 := (hdg_cross_eq_zero_iff heo (hxo j)).1 (hcrossE2 _ hjx)
      rw [ht] at h1
      exact hcrossE _ hon' ((hdg_cross_eq_zero_iff heo hx'io).2 h1)
    · -- another case-B robot
      obtain ⟨hejS, hejSEC, hejcr, hjcr, hjsub, hjcl⟩ := hjB
      have hejo : ej ≠ center S := fun h => hnc (show center S ∈ S from h ▸ hejS)
      have hejn : ‖ej - center S‖ = ‖e - center S‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, show dist e (center S) = radius S from heSEC,
          show dist ej (center S) = radius S from hejSEC]
      have hcee : cross (e - center S) (ej - center S) = 0 := hcb_cross_par hv0 hecr hejcr
      have hxje : x j ≠ e := fun h => hjcr (by rw [h]; exact hecr)
      have hcl := hicl j hji hxje
      unfold theta at hcl
      rcases hcb_anchor (sub_ne_zero.2 heo) hejn hcee with hsame | hopp
      · -- towards the same anchor: it would coincide with `i`
        exfalso
        have hej : ej = e := sub_left_inj.1 hsame
        rw [hej] at hjcl
        have hxie : x i ≠ e := fun h => hicr (by rw [h]; exact hecr)
        have hcl2 := hjcl i (Ne.symm hji) hxie
        unfold theta at hcl2
        have hθeq : EuclideanGeometry.angle e (center S) (x i) =
            EuclideanGeometry.angle e (center S) (x j) := le_antisymm hcl.1 hcl2.1
        have hdeq : dist (x i) (center S) = dist (x j) (center S) :=
          le_antisymm (hcl.2 hθeq.symm) (hcl2.2 hθeq)
        obtain ⟨w, hw0, hwS⟩ := hS
        have hwv : cross (x a - center S) w = 0 := by
          obtain ⟨c0, -, hc0⟩ := hdo_principal (hmemS a) (hmemS b) hab.2.2 hv0 ⟨hw0, hwS⟩
          rw [hc0, hdo_cross_smul, hdo_cross_self, mul_zero]
        have hwe : cross w (e - center S) = 0 := hcb_cross_par hv0 hwv hecr
        exact hji (hinj (hdg_eq_of_angle_dist hw0 heo hwe (hwS _ (hmemS j)) (hwS _ (hmemS i))
          hθeq.symm hdeq.symm))
      · -- towards the opposite anchor: its angle from `e` only grows
        have hθneg : ∀ z, EuclideanGeometry.angle ej (center S) z =
            Real.pi - EuclideanGeometry.angle e (center S) z := fun z => hdg_angle_neg hopp
        have hμj : 0 < radius S / 3 / dist ej (center S) :=
          div_pos (by linarith) (dist_pos.2 hejo)
        have hejv : cross (ej - center S) (x a - center S) = 0 := by
          rw [hdo_cross_comm, hejcr, neg_zero]
        have hjc : cross (ej - center S) (x j - center S) ≠ 0 :=
          fun h => hjcr (hcb_cross_par (sub_ne_zero.2 hejo) hejv h)
        have hxj' : x' j ∈ segment ℝ (x j) (antiFoot S ej) := hjsub (hsub j (hmem' j))
        have hθj : x' j ≠ x j → EuclideanGeometry.angle ej (center S) (x' j) <
            EuclideanGeometry.angle ej (center S) (x j) :=
          fun hne => hdg_angle_seg_lt hμj hejo hjc hxj' hne
        have hle_j : EuclideanGeometry.angle e (center S) (x j) ≤
            EuclideanGeometry.angle e (center S) (x' j) := by
          by_cases hne : x' j = x j
          · rw [hne]
          · have := hθj hne
            rw [hθneg, hθneg] at this
            linarith
        refine ⟨hθi.1.trans (hcl.1.trans hle_j), fun ht => ?_⟩
        have hi_eq : x' i = x i := by
          by_contra hne
          have := hθi.2 hne
          linarith [hcl.1]
        have hj_eq : x' j = x j := by
          by_contra hne
          have := hθj hne
          rw [hθneg, hθneg] at this
          linarith [hθi.1, hcl.1]
        rw [hi_eq, hj_eq] at ht ⊢
        exact hcl.2 ht

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
