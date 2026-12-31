module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInv
public import MobilityMatters.Survey.UniformCircleFormation.Shared.HxeArgPos
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHfrCrossNeg

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Half-disk invariant at t3 (Lemma 5.3.6, p. 62)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 p. 62. Subtask (B) of hub #1651
(`half_lateral_exit`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 62, the #1080 invariant at t3 | `halfFilled_inv_start` | PROVED |
| helper: a leg in its sector avoids the centre and the other robots' rays (a thin application of the shared `dup_clean`) | `hts_clean` | PROVED |

Proof. Static geometry at `t3`. The radius is positive (no robot at the centre, `n ≥ 5`); the
principal line gives two antipodal robots `a`, `b` on `SEC` (`chg_halfDisk_antipodal`), and a robot
on `SEC` is not in `SED/3`, so it has no `EarlyRadial` leg and is frozen (path `{x}`). Some robot is
in `SED/3` because no principal ray is in case B. Every other moving robot has an `EarlyRadial` leg
`x → d` with `d` on a segment `x q` inside the open sector of `x` among the other robots; since the
two anchors are among those robots, the sector turns by less than `π`, so the whole segment `x q`
avoids the centre and the rays of all other robots (`hts_clean`). Hence such a robot is not
co-radial, lies in the interior of `SED/3` and its leg stays in `SED/3` (class 2). Two legs on a
common ray: a frozen robot is on no other leg's ray; of two moving robots one has a radial leg
(`OneTurn`), whose points lie on its own ray, which the other leg avoids. So only frozen robots
can share a ray (and then each point is on its robot's ray), and the legs are pairwise disjoint
by injectivity.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The dot product of a vector `v : P` with itself is the square of its norm: `dot v v = ‖v‖ ^ 2`. -/
theorem hts_dot_self (v : P) : dot v v = ‖v‖ ^ 2 :=
  dup_dot_self v



/-- A positive scalar multiple of `e - c` has the same argument from `c` as `e` itself: if `κ > 0` and `y - c = κ • (e - c)`, then `argAt c y = argAt c e`. -/
theorem hts_arg_pos {c y e : P} {κ : ℝ} (hκ : 0 < κ) (h : y - c = κ • (e - c)) :
    argAt c y = argAt c e :=
  ucf_arg_pos hκ h


/-- The clockwise angle `cw c x y` lies in the half-open interval `[0, 2π)`. -/
theorem hts_cw_mem (c x y : P) : cw c x y ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) :=
  dup_cw_mem c x y

/-- Opposite directions are at clockwise angle `π`. -/
theorem hts_cw_pi {c x y : P} (h0 : cross (x - c) (y - c) = 0) (hd : dot (x - c) (y - c) < 0) :
    cw c x y = Real.pi :=
  dup_cw_pi h0 hd


/-- `cross` and `dot` give the clockwise angle. -/
theorem hts_trig (c a b : P) : ∃ K : ℝ, 0 ≤ K ∧
    cross (a - c) (b - c) = -K * Real.sin (cw c a b) ∧
    dot (a - c) (b - c) = K * Real.cos (cw c a b) :=
  dup_trig c a b

/-- If `cross (a - c) (b - c) < 0`, then the clockwise angle `cw c a b` from `a` to `b` about `c` lies strictly between `0` and `π`. -/
theorem hts_cross_neg {c a b : P} (h : cross (a - c) (b - c) < 0) :
    0 < cw c a b ∧ cw c a b < Real.pi := dup_cross_neg h

/-- If `0 < cross (a - c) (b - c)`, then the clockwise angle `cw c a b` from `a` to `b` about `c` exceeds `π`. -/
theorem hts_cross_pos {c a b : P} (h : 0 < cross (a - c) (b - c)) : Real.pi < cw c a b := dup_cross_pos h

/-- The Lagrange identity for the dot and cross products: `dot X Q ^ 2 + cross X Q ^ 2 = (‖X‖ * ‖Q‖) ^ 2`. -/
theorem hts_dc_sq (X Q : P) : dot X Q ^ 2 + cross X Q ^ 2 = (‖X‖ * ‖Q‖) ^ 2 :=
  dup_dc_sq X Q

/-- A vector `Q` with `cross X Q = 0` is parallel to the nonzero vector `X`: it is the scalar multiple `(dot X Q / dot X X) • X`, with the orthogonal-projection coefficient. -/
theorem hts_par {X Q : P} (hX : X ≠ 0) (h : cross X Q = 0) :
    Q = (dot X Q / dot X X) • X :=
  dup_par hX h

/-- The clockwise angle from a point `x` to itself about `c` is `0`: `cw c x x = 0`. -/
theorem hts_cw_self (c x : P) : cw c x x = 0 :=
  dup_cw_self c x

/-- Along a chord turning clockwise by less than `π`, the clockwise angle from the start grows to
the end and the chord avoids the centre. -/
theorem hts_cw_seg {c x q y : P} (hx : x ≠ c) (hq : q ≠ c) (hlt : cw c x q < Real.pi)
    (hy : y ∈ segment ℝ x q) : y ≠ c ∧ cw c x y ≤ cw c x q :=
  dup_cw_seg hx hq hlt hy

/-- Two points `a` and `z`, both distinct from `c`, on the same ray from `c` (that is, `SameRay ℝ (a - c) (z - c)`) have the same argument from `c`: `argAt c a = argAt c z`. -/
theorem hts_arg_eq {c a z : P} (h : SameRay ℝ (a - c) (z - c)) (ha : a ≠ c) (hz : z ≠ c) :
    argAt c a = argAt c z :=
  dup_arg_eq h ha hz

/-- From any point, one of two antipodal directions is clockwise within `π`. -/
theorem hts_half_pi {c e e' : P} (x : P) (hee : e' - c = -(e - c)) (hec : e ≠ c) :
    cw c x e < Real.pi ∨ cw c x e' < Real.pi :=
  dup_half_pi x hee hec

/-- A leg inside its sector (`SameSector` with two antipodal robots `e`, `e'` among the others)
avoids the centre and the rays of all other robots. -/
theorem hts_clean {c x q e e' : P} {E : Finset P} (hx : x ≠ c) (hq : q ≠ c)
    (hE : ∀ z ∈ E, z ≠ c) (he : e ∈ E) (he' : e' ∈ E) (hee : e' - c = -(e - c)) (hec : e ≠ c)
    (hS : SameSector c E x q) :
    ∀ a ∈ segment ℝ x q, a ≠ c ∧ ∀ z ∈ E, ¬ SameRay ℝ (a - c) (z - c) := dup_clean hx hq hE he he' hee hec hS

/-- Lemma 5.3.6 p. 62 (time `t3`): at a filled time the #1080 Half-disk invariant holds for the
residual legs `halfPath`, and the legs are pairwise disjoint. -/
theorem halfFilled_inv_start {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {t3 : ℕ}
    (hI : Function.Injective (r.posAt t3)) (hfill : HalfFilledAt r t3) :
    CentralHalfInv r (halfPath r) t3 t3 ∧
      ∀ i j, i ≠ j → Disjoint (halfPath r t3 i) (halfPath r t3 j) := by
  obtain ⟨hC, hH, -, hB, htraj, hone⟩ := hfill
  have hmem : ∀ i, r.posAt t3 i ∈ cfgAt r t3 := fun i => rif_mem r t3 i
  have hnc : ∀ i, r.posAt t3 i ≠ center (cfgAt r t3) := fun i h => hC (by unfold IsCentral; rw [← h]; exact hmem i)
  have hR : 0 < radius (cfgAt r t3) := by
    have h1 := (isSED_center ⟨_, hmem ⟨0, by omega⟩⟩).1 _ (hmem ⟨0, by omega⟩)
    have h2 := dist_pos.2 (hnc ⟨0, by omega⟩)
    linarith
  obtain ⟨e1, he1, e2, he2, hA⟩ := chg_halfDisk_antipodal ⟨_, hmem ⟨0, by omega⟩⟩ hR hH
  obtain ⟨ia, hia⟩ := rif_cfg r t3 he1
  obtain ⟨ib, hib⟩ := rif_cfg r t3 he2
  have hfro : ∀ i, OnSEC (cfgAt r t3) (r.posAt t3 i) → pcPend r t3 i = r.posAt t3 i := by
    intro i hon
    rcases htraj i with h | h
    · exact h
    · have h3 := h.2.1
      unfold InInt3 at h3
      unfold OnSEC at hon
      rw [hon] at h3
      linarith
  have hfz : ∀ i, pcPend r t3 i = r.posAt t3 i → halfPath r t3 i = {r.posAt t3 i} := by
    intro i h
    unfold halfPath
    rw [h, segment_same]
  have F1 : ∀ i, pcPend r t3 i ≠ r.posAt t3 i →
      EarlyRadial (cfgAt r t3) (r.posAt t3 i) (pcPend r t3 i) ∧
        ∀ a ∈ halfPath r t3 i, a ≠ center (cfgAt r t3) ∧ ∀ z ∈ cfgAt r t3, z ≠ r.posAt t3 i →
          ¬ SameRay ℝ (a - center (cfgAt r t3)) (z - center (cfgAt r t3)) := by
    intro i hmv
    have hE := (htraj i).resolve_left hmv
    refine ⟨hE, ?_⟩
    obtain ⟨hxc, hint, q, hq3, hdq, hss⟩ := hE
    have hne : ∀ e, OnSEC (cfgAt r t3) e → e ≠ r.posAt t3 i := by
      intro e he h
      rw [h] at he
      unfold InInt3 at hint
      unfold OnSEC at he
      linarith
    have hq : q ≠ center (cfgAt r t3) := by
      intro h
      unfold OnSEC3 at hq3
      rw [h, dist_self] at hq3
      linarith
    have hec : e2 ≠ center (cfgAt r t3) := by
      intro h
      have := hA.2.1
      unfold OnSEC at this
      rw [h, dist_self] at this
      linarith
    have key := hts_clean (E := (cfgAt r t3).erase (r.posAt t3 i)) hxc hq
      (fun z hz h => hC (by unfold IsCentral; rw [← h]; exact (Finset.mem_erase.1 hz).2))
      (Finset.mem_erase.2 ⟨hne e2 hA.2.1, he2⟩) (Finset.mem_erase.2 ⟨hne e1 hA.1, he1⟩)
      hA.2.2 hec hss
    intro a ha
    have ha' : a ∈ segment ℝ (r.posAt t3 i) q :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hdq ha
    obtain ⟨hac, hz⟩ := key a ha'
    exact ⟨hac, fun z hzS hzx => hz z (Finset.mem_erase.2 ⟨hzx, hzS⟩)⟩
  have F2 : ∀ j, SameRay ℝ (pcPend r t3 j - center (cfgAt r t3))
      (r.posAt t3 j - center (cfgAt r t3)) → ∀ a ∈ halfPath r t3 j,
        SameRay ℝ (a - center (cfgAt r t3)) (r.posAt t3 j - center (cfgAt r t3)) := by
    intro j hj a ha
    obtain ⟨α, β, hα, hβ, hab, rfl⟩ := ha
    have e : α • (r.posAt t3 j - center (cfgAt r t3)) +
        β • (pcPend r t3 j - center (cfgAt r t3)) =
        α • r.posAt t3 j + β • pcPend r t3 j - (α + β) • center (cfgAt r t3) := by
      simp only [smul_sub, add_smul]
      abel
    rw [hab, one_smul] at e
    rw [← e]
    exact ((SameRay.refl _).nonneg_smul_left hα).add_left (hj.nonneg_smul_left hβ)
  have key : ∀ i j, i ≠ j → ∀ q ∈ halfPath r t3 i, ∀ q' ∈ halfPath r t3 j,
      SameRay ℝ (q - center (cfgAt r t3)) (q' - center (cfgAt r t3)) →
        pcPend r t3 i = r.posAt t3 i ∧ pcPend r t3 j = r.posAt t3 j := by
    intro i j hij q hq q' hq' hsr
    have hx : r.posAt t3 i ≠ r.posAt t3 j := fun h => hij (hI h)
    by_cases hi : pcPend r t3 i = r.posAt t3 i
    · by_cases hj : pcPend r t3 j = r.posAt t3 j
      · exact ⟨hi, hj⟩
      rw [hfz i hi, Set.mem_singleton_iff] at hq
      subst hq
      exact absurd hsr.symm (((F1 j hj).2 q' hq').2 _ (hmem i) hx)
    · by_cases hj : pcPend r t3 j = r.posAt t3 j
      · rw [hfz j hj, Set.mem_singleton_iff] at hq'
        subst hq'
        exact absurd hsr (((F1 i hi).2 q hq).2 _ (hmem j) hx.symm)
      rcases hone i j hij hi hj with hr | hr
      · have h1 := F2 i hr q hq
        have h2 : SameRay ℝ (q' - center (cfgAt r t3)) (r.posAt t3 i - center (cfgAt r t3)) :=
          hsr.symm.trans h1 (fun h => absurd (sub_eq_zero.1 h) ((F1 i hi).2 q hq).1)
        exact absurd h2 (((F1 j hj).2 q' hq').2 _ (hmem i) hx)
      · have h1 := F2 j hr q' hq'
        have h2 : SameRay ℝ (q - center (cfgAt r t3)) (r.posAt t3 j - center (cfgAt r t3)) :=
          hsr.trans h1 (fun h => absurd (sub_eq_zero.1 h) ((F1 j hj).2 q' hq').1)
        exact absurd h2 (((F1 i hi).2 q hq).2 _ (hmem j) hx.symm)
  refine ⟨?_, ?_⟩
  · dsimp only [CentralHalfInv]
    refine ⟨le_rfl, hH, hC, hR, rfl, rfl, ?_, ?_, ia, ib, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hno
      push Not at hno
      obtain ⟨v, hv⟩ := hH
      apply hB v hv
      refine ⟨1, Or.inl rfl, fun z hz hz3 => ?_⟩
      obtain ⟨k, hk⟩ := rif_cfg r t3 (Finset.mem_filter.1 hz).1
      exact hno k (hk ▸ hz3)
    · intro i q hq
      by_cases hi : pcPend r t3 i = r.posAt t3 i
      · rw [hfz i hi, Set.mem_singleton_iff] at hq
        rw [hq]
        exact hnc i
      · exact ((F1 i hi).2 q hq).1
    · rw [hia, hib]
      exact hA
    · exact hfz ia (hfro ia (by rw [hia]; exact hA.1))
    · exact hfz ib (hfro ib (by rw [hib]; exact hA.2.1))
    · intro i j hij q hq q' hq' hsr
      obtain ⟨hi, hj⟩ := key i j hij q hq q' hq' hsr
      rw [hfz i hi, Set.mem_singleton_iff] at hq
      rw [hfz j hj, Set.mem_singleton_iff] at hq'
      rw [hq, hq']
      exact ⟨Or.inl (SameRay.refl _), Or.inl (SameRay.refl _)⟩
    · intro i
      by_cases hi : pcPend r t3 i = r.posAt t3 i
      · exact Or.inl (hfz i hi)
      right
      left
      obtain ⟨hE, hP⟩ := F1 i hi
      obtain ⟨-, hint, q, hq3, hdq, -⟩ := hE
      refine ⟨?_, hint, ?_⟩
      · rintro ⟨y, hy, hne, hsr⟩
        exact (hP _ (left_mem_segment ℝ _ _)).2 y hy (Ne.symm hne) hsr
      · intro a ha
        have ha' : a ∈ segment ℝ (r.posAt t3 i) q :=
          (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hdq ha
        show InSED3 _ a
        unfold InSED3
        exact rif_seg_le hint.le (le_of_eq hq3) ha'
  · intro i j hij
    rw [Set.disjoint_left]
    intro a ha ha'
    obtain ⟨hi, hj⟩ := key i j hij a ha a ha' (SameRay.refl _)
    rw [hfz i hi, Set.mem_singleton_iff] at ha
    rw [hfz j hj, Set.mem_singleton_iff] at ha'
    exact hij (hI (ha.symm.trans ha'))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
