module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterPaths
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHcbSegLine

@[expose] public section

/-!
# UCF ASYNC (#1329): one event keeps a Half-disk radial transfer

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6, radial progress | `hdg_radial_step` | PROVED |

Proof (Flocchini2017Uniform, procedure Half-disk p. 36, Lemma 5.3.6 pp. 61-63). An anchor `a`, `b`
has a singleton path. Otherwise every point of the radial segment `[x i, F'(x i)]` is
`o + l (x i - o)` with `0 < l ≤ 1`, at distance `> R/3` unless it is `F'(x i)` (`hrs_param`), and
the anti-footprint is the same at `x' i` (`hrs_af`, centre and radius unchanged). If `x' i = F'(x i)`
the residual path `[x' i, y]` with `y ∈ [x' i, F'(x i)]` (`hrs_order`) is `{x' i}`. Closest on the
ray at `x'`: a singleton robot did not move; two radial robots on one ray contradict strict
closeness; a case-B robot `j` meets the line only at `F'(e)` (`hrs_seg_line`), and `e` on the ray
of `x i ≠ e` (`hrs_anchor`) would give `θ(e, x j) ≤ θ(e, x i) = 0`, putting `x j` on the line.
The hypothesis `hS` is not needed. Imports unchanged. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Cross product is additive in its second argument: `cross w (a + b) = cross w a + cross w b`. -/
theorem hrs_cross_add (w a b : P) : cross w (a + b) = cross w a + cross w b :=
  dup_hcb_cross_add w a b

/-- A point of a radial segment from outside `SED/3`: a positive scaling at most one, strictly
outside `SED/3` unless it is the anti-footprint. -/
theorem hrs_param {S : Finset P} {xi q : P} (hR : 0 < radius S) (hout : ¬ InSED3 S xi)
    (hq : q ∈ segment ℝ xi (antiFoot S xi)) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ q - center S = l • (xi - center S) ∧
      (q = antiFoot S xi ∨ radius S / 3 < dist q (center S)) := by
  have hd : radius S / 3 < dist xi (center S) := not_le.1 hout
  have hd0 : 0 < dist xi (center S) := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = radius S / 3 / dist xi (center S) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact div_pos (by linarith) hd0
  have hk1 : k < 1 := by rw [hk]; exact (div_lt_one hd0).2 hd
  have hkd : k * dist xi (center S) = radius S / 3 := by
    rw [hk]; exact div_mul_cancel₀ _ hd0.ne'
  have hA : antiFoot S xi - center S = k • (xi - center S) := by
    rw [hk]; unfold antiFoot; rw [add_sub_cancel_left]
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have ho : center S = s • center S + t • center S := by rw [← add_smul, hst, one_smul]
  have e : s • xi + t • antiFoot S xi - center S = (s + t * k) • (xi - center S) := by
    calc s • xi + t • antiFoot S xi - center S
        = s • xi + t • antiFoot S xi - (s • center S + t • center S) := by rw [← ho]
      _ = s • (xi - center S) + t • (antiFoot S xi - center S) := by
          rw [smul_sub, smul_sub]; abel
      _ = (s + t * k) • (xi - center S) := by rw [hA, smul_smul, ← add_smul]
  have hl : 0 < s + t * k := by
    have h1 : k * (s + t) = k := by rw [hst, mul_one]
    nlinarith [mul_nonneg hs (sub_nonneg.2 hk1.le)]
  have hl1 : s + t * k ≤ 1 := by
    have := mul_le_of_le_one_right ht hk1.le
    linarith
  refine ⟨s + t * k, hl, hl1, e, ?_⟩
  rcases hs.lt_or_eq with h | h
  · right
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hl, ← dist_eq_norm, ← hkd]
    have key : (s + t * k) * dist xi (center S) - k * dist xi (center S) =
        s * (1 - k) * dist xi (center S) := by
      have ht' : t = 1 - s := by linarith
      rw [ht']; ring
    nlinarith [mul_pos (mul_pos h (sub_pos.2 hk1)) hd0]
  · left
    have ht1 : t = 1 := by linarith
    rw [← h, ht1, zero_smul, one_smul, zero_add]

/-- The anti-footprint depends only on the ray, the centre and the radius. -/
theorem hrs_af {S S' : Finset P} {xi q : P} {l : ℝ} (hc : center S' = center S)
    (hρ : radius S' = radius S) (hq : q - center S = l • (xi - center S)) (hl : 0 < l)
    (_hxi : xi ≠ center S) : antiFoot S' q = antiFoot S xi := by
  unfold antiFoot
  rw [hc, hρ, dist_eq_norm, dist_eq_norm, hq, norm_smul, Real.norm_eq_abs, abs_of_pos hl,
    smul_smul]
  congr 2
  rw [mul_comm l, ← div_div, div_mul_cancel₀ _ hl.ne']

/-- For `xi` different from the centre of `S` and `0 ≤ radius S`, the anti-footprint of `xi` lies at distance `radius S / 3` from the centre. -/
theorem hrs_af_dist {S : Finset P} {xi : P} (hR : 0 ≤ radius S) (hxi : xi ≠ center S) :
    dist (antiFoot S xi) (center S) = radius S / 3 := by
  unfold antiFoot
  rw [dist_self_add_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (div_nonneg hR (by norm_num)) dist_nonneg), ← dist_eq_norm,
    div_mul_cancel₀ _ (dist_pos.2 hxi).ne']

/-- Segment ordering: if `y` lies on `[a, f]` and `x` lies on `[a, y]`, then `y` lies on `[x, f]`. -/
theorem hrs_order {a f x y : P} (hy : y ∈ segment ℝ a f) (hx : x ∈ segment ℝ a y) :
    y ∈ segment ℝ x f :=
  mem_segment_iff_wbtw.2 ((mem_segment_iff_wbtw.1 hy).trans_left_right (mem_segment_iff_wbtw.1 hx))

/-- A segment from a point off the line of `u` to a point on it meets the line only there. -/
theorem hrs_seg_line {o u xj A q : P} (hxj : cross u (xj - o) ≠ 0) (hA : cross u (A - o) = 0)
    (hq : q ∈ segment ℝ xj A) (hc : cross u (q - o) = 0) : q = A :=
  dup_hcb_seg_line hxj hA hq hc

/-- Two vectors of equal norm on one line through `0` are equal or opposite. -/
theorem hrs_anchor {u v : P} (hu0 : u ≠ 0) (hn : ‖v‖ = ‖u‖) (hc : cross u v = 0) :
    v = u ∨ v = -u :=
  dup_hcb_anchor hu0 hn hc

/-- A radial transfer robot (procedure Half-disk, case A or on-line case B) after one event that
moves every robot inside its path: its residual path is a singleton or it is still a radial
transfer, closest on its ray. -/
theorem hdg_radial_step {n : ℕ} {x x' : Fin n → P} {p p' : Fin n → Set P} {a b i : Fin n}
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
    (hi : (cross (x a - center (Finset.univ.image x)) (x i - center (Finset.univ.image x)) = 0 ∧
        ¬ InSED3 (Finset.univ.image x) (x i) ∧
        p i ⊆ segment ℝ (x i) (antiFoot (Finset.univ.image x) (x i)) ∧
        ∀ j, j ≠ i → SameRay ℝ (x j - center (Finset.univ.image x)) (x i - center (Finset.univ.image x)) →
          dist (x i) (center (Finset.univ.image x)) < dist (x j) (center (Finset.univ.image x)))) :
    p' i = {x' i} ∨
      (cross (x' a - center (Finset.univ.image x')) (x' i - center (Finset.univ.image x')) = 0 ∧
        ¬ InSED3 (Finset.univ.image x') (x' i) ∧
        p' i ⊆ segment ℝ (x' i) (antiFoot (Finset.univ.image x') (x' i)) ∧
        ∀ j, j ≠ i → SameRay ℝ (x' j - center (Finset.univ.image x')) (x' i - center (Finset.univ.image x')) →
          dist (x' i) (center (Finset.univ.image x')) < dist (x' j) (center (Finset.univ.image x'))) := by
  have _u := hS
  set S := Finset.univ.image x with hSdef
  set S' := Finset.univ.image x' with hS'def
  obtain ⟨hix, hiout, hisub, hicl⟩ := hi
  have hxo : ∀ k, x k ≠ center S := fun k h =>
    hnc (show center S ∈ S from h ▸ Finset.mem_image_of_mem x (Finset.mem_univ k))
  have hxa' : x' a = x a := by
    have := hsub a (hmem' a)
    rw [hpa] at this
    exact this
  -- an anchor keeps its singleton path
  by_cases hiab : i = a ∨ i = b
  · left
    have hpi : p i = {x i} := by
      rcases hiab with h | h <;> rw [h]
      · exact hpa
      · exact hpb
    have h1 : x' i = x i := by
      have := hsub i (hmem' i)
      rw [hpi] at this
      exact this
    apply Set.Subset.antisymm
    · intro z hz
      have := hsub i hz
      rw [hpi, Set.mem_singleton_iff] at this
      rw [Set.mem_singleton_iff, this, h1]
    · rw [Set.singleton_subset_iff]; exact hmem' i
  push Not at hiab
  obtain ⟨l, hl0, hl1, hli, hlf⟩ := hrs_param hr hiout (hisub (hsub i (hmem' i)))
  have hAF : antiFoot S' (x' i) = antiFoot S (x i) := hrs_af hc hρ hli hl0 (hxo i)
  rcases hlf with hf | hf
  · -- the robot reached its anti-footprint: the residual path is a singleton
    left
    have hne : x' i ≠ x i := by
      intro h
      apply hiout
      unfold InSED3
      rw [← h, hf, hrs_af_dist hr.le (hxo i)]
    rcases hseg i hne with h | ⟨y, hy1, hy2⟩
    · exact h
    · have hyp : y ∈ p i := by rw [hy1]; exact right_mem_segment ℝ _ _
      have hxp : x' i ∈ segment ℝ (x i) y := by rw [← hy1]; exact hsub i (hmem' i)
      have hyf := hrs_order (hisub hyp) hxp
      rw [← hf, segment_same, Set.mem_singleton_iff] at hyf
      rw [hy2, hyf, segment_same]
  · right
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc, hxa', hli, hdo_cross_smul, hix, mul_zero]
    · unfold InSED3
      rw [hc, hρ]
      exact not_le.2 hf
    · rw [hAF]
      by_cases hne : x' i = x i
      · rw [hne]; exact (hsub i).trans hisub
      · rcases hseg i hne with h | ⟨y, hy1, hy2⟩
        · rw [h]; exact Set.singleton_subset_iff.2 (left_mem_segment ℝ _ _)
        · have hyp : y ∈ p i := by rw [hy1]; exact right_mem_segment ℝ _ _
          have hxp : x' i ∈ segment ℝ (x i) y := by rw [← hy1]; exact hsub i (hmem' i)
          have hyf := hrs_order (hisub hyp) hxp
          rw [hy2]
          exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hyf
    · intro j hji hsr
      rw [hc] at hsr ⊢
      rw [hli] at hsr
      have hsr' : SameRay ℝ (x' j - center S) (x i - center S) := by
        have := hsr.pos_smul_right (inv_pos.2 hl0)
        rwa [inv_smul_smul₀ hl0.ne'] at this
      have hdi : dist (x' i) (center S) ≤ dist (x i) (center S) := by
        rw [dist_eq_norm, dist_eq_norm, hli, norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
        exact mul_le_of_le_one_left (norm_nonneg _) hl1
      rcases hall j with hj | hj | ⟨e, hjB⟩
      · -- a robot with a singleton path did not move
        have hxj : x' j = x j := by
          have := hsub j (hmem' j)
          rw [hj] at this
          exact this
        rw [hxj] at hsr' ⊢
        exact lt_of_le_of_lt hdi (hicl j hji hsr')
      · -- two radial robots on one ray
        obtain ⟨-, hjout, hjsub, hjcl⟩ := hj
        obtain ⟨lj, hlj0, -, hlj, -⟩ := hrs_param hr hjout (hjsub (hsub j (hmem' j)))
        rw [hlj] at hsr'
        have h2 : SameRay ℝ (x j - center S) (x i - center S) := by
          have := hsr'.pos_smul_left (inv_pos.2 hlj0)
          rwa [inv_smul_smul₀ hlj0.ne'] at this
        have c1 := hicl j hji h2
        have c2 := hjcl i (Ne.symm hji) h2.symm
        exact absurd (c1.trans c2) (lt_irrefl _)
      · -- a case-B robot reaches the line only at its anti-footprint
        exfalso
        obtain ⟨heS, heSEC, hecr, hjcr, hjsub, hjcl⟩ := hjB
        have hu0 : x a - center S ≠ 0 := sub_ne_zero.2 (hxo a)
        have he0 : e ≠ center S := fun h => hnc (show center S ∈ S from h ▸ heS)
        have hAe : antiFoot S e - center S =
            (radius S / 3 / dist e (center S)) • (e - center S) := by
          unfold antiFoot; rw [add_sub_cancel_left]
        have hkpos : 0 < radius S / 3 / dist e (center S) :=
          div_pos (by linarith) (dist_pos.2 he0)
        have hAline : cross (x a - center S) (antiFoot S e - center S) = 0 := by
          rw [hAe, hdo_cross_smul, hecr, mul_zero]
        have hxj' := hjsub (hsub j (hmem' j))
        have hon : cross (x a - center S) (x' j - center S) = 0 := by
          have hsr0 := hsr'
          rcases hsr0 with h0 | h0 | ⟨r1, r2, hr1, hr2, he⟩
          · rw [h0, hdo_cross_zero]
          · exact absurd h0 (sub_ne_zero.2 (hxo i))
          · have h3 : cross (x a - center S) (r1 • (x' j - center S)) = 0 := by
              rw [he, hdo_cross_smul, hix, mul_zero]
            rw [hdo_cross_smul] at h3
            exact (mul_eq_zero.1 h3).resolve_left hr1.ne'
        have hxjA : x' j = antiFoot S e := hrs_seg_line hjcr hAline hxj' hon
        rw [hxjA, hAe] at hsr'
        have hsr2 : SameRay ℝ (e - center S) (x i - center S) := by
          have := hsr'.pos_smul_left (inv_pos.2 hkpos)
          rwa [inv_smul_smul₀ hkpos.ne'] at this
        obtain ⟨r1, r2, hr1, hr2, hrr⟩ :=
          hsr2.exists_pos (sub_ne_zero.2 he0) (sub_ne_zero.2 (hxo i))
        have hθi : theta S e (x i) = 0 := by
          rw [hdo_theta]
          apply hdo_angle_zero (sub_ne_zero.2 he0) (div_pos hr1 hr2)
          rw [div_eq_inv_mul, mul_smul, hrr, inv_smul_smul₀ hr2.ne']
        have hie : x i ≠ e := by
          intro h
          have hn : ‖x i - center S‖ = ‖x a - center S‖ := by
            rw [← dist_eq_norm, ← dist_eq_norm, h,
              show dist e (center S) = radius S from heSEC,
              show dist (x a) (center S) = radius S from hab.1]
          rcases hrs_anchor hu0 hn hix with h1 | h1
          · exact hiab.1 (hinj (sub_left_inj.1 h1))
          · rw [hab.2.2, neg_neg] at h1
            exact hiab.2 (hinj (sub_left_inj.1 h1))
        have h0 := (hjcl i (Ne.symm hji) hie).1
        rw [hθi] at h0
        have hpos : 0 < theta S e (x j) := by
          rw [hdo_theta]
          apply hdo_angle_pos
          intro hz
          obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, e - center S = lam • (x a - center S) :=
            ⟨_, hdo_parallel hu0 hecr⟩
          have hlam0 : lam ≠ 0 := by
            rintro rfl
            rw [zero_smul] at hlam
            exact he0 (sub_eq_zero.1 hlam)
          rw [hlam, hdo_cross_comm, hdo_cross_smul, hdo_cross_comm (x j - center S)] at hz
          apply hjcr
          have h4 : lam * cross (x a - center S) (x j - center S) = 0 := by linarith
          exact (mul_eq_zero.1 h4).resolve_left hlam0
        linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
