module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCentralHalfCoRadialRadialInv
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupChrInt3Between
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CoradialRegularOnsecCommon

@[expose] public section

/-!
# ASYNC uniform circle formation: one event of the Co-radial radial prefix

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 19 (SED) | `chr_sed_keep` | PROVED |
| geometry | `chr_int3_between`, `chr_not_halfDisk` | PROVED |
| Flocchini2017Uniform, procedure Co-radial p. 36, Lemma 5.3.5 | `chr_inv_step` (helpers `chr_core_look`, `chr_core_move`, `chr_core_out`, `chr_ready_of`) | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The smallest enclosing disk is kept when the points of `SEC` stay and no point leaves the
disk (`chg_sed_sub`, `isSED_unique`). -/
theorem chr_sed_keep {S S' : Finset P} (hS : S.Nonempty)
    (hin : ∀ y ∈ S', dist y (center S) ≤ radius S) (hsec : ∀ y ∈ S, OnSEC S y → y ∈ S') :
    center S' = center S ∧ radius S' = radius S := by
  exact dupCoradial_sed_keep hS hin hsec

/-- A point strictly inside a segment with both ends in the closed disk `SED/3` is in its
interior. -/
theorem chr_int3_between {S : Finset P} {x d y : P} (hx : InSED3 S x) (hd : InSED3 S d)
    (hy : y ∈ segment ℝ x d) (hyx : y ≠ x) (hyd : y ≠ d) : InInt3 S y :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.int3_between_shared hx hd hy hyx hyd

/-- Two antipodal points of `SEC` and points strictly on both sides of their line exclude a
Half-disk set. -/
theorem chr_not_halfDisk {S : Finset P} {a b i j : P} (hab : Antipodal S a b) (ha : a ∈ S)
    (hb : b ∈ S) (hi : i ∈ S) (hj : j ∈ S) (hi' : 0 < cross (a - center S) (i - center S))
    (hj' : cross (a - center S) (j - center S) < 0) : ¬ IsHalfDisk S := by
  rintro ⟨v, hv, hall⟩
  have h1 := hall a ha
  have h2 := hall b hb
  have hbe : b - center S = -(a - center S) := by rw [hab.2.2, neg_neg]
  rw [hbe] at h2
  have hneg : cross v (-(a - center S)) = -cross v (a - center S) := by
    simp only [cross, WithLp.ofLp_neg, Pi.neg_apply]; ring
  have hc : cross v (a - center S) = 0 := le_antisymm h1 (by linarith)
  have he : a - center S ≠ 0 := by
    intro h
    rw [h] at hi'
    simp [cross] at hi'
  have hee : 0 ≤ dot (a - center S) (a - center S) := chg_dot_self_nonneg _
  have id1 : ∀ w : P, dot (a - center S) (a - center S) * cross v w =
      cross v (a - center S) * dot (a - center S) w + dot v (a - center S) * cross (a - center S) w := by
    intro w; simp only [cross, dot]; ring
  have hi2 := id1 (i - center S)
  have hj2 := id1 (j - center S)
  rw [hc, zero_mul, zero_add] at hi2 hj2
  have hvi := mul_nonpos_of_nonneg_of_nonpos hee (hall i hi)
  have hvj := mul_nonpos_of_nonneg_of_nonpos hee (hall j hj)
  have k1 : dot v (a - center S) ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos h hi'
    linarith
  have k2 : 0 ≤ dot v (a - center S) := by
    by_contra h
    push Not at h
    have := mul_pos_of_neg_of_neg h hj'
    linarith
  have hk : dot v (a - center S) = 0 := le_antisymm k1 k2
  apply hv
  refine chg_zero_of he ?_ ?_
  · unfold cross at hc ⊢; linarith
  · unfold dot at hk ⊢; linarith

/-! ## Helpers for one event -/

/-- `y' ∈ [y, d]` and `q ∈ [y', d]` give `y' ∈ [y, q]`. -/
theorem chr_wbtw_mid {y y' d q : P} (hy' : y' ∈ segment ℝ y d) (hq : q ∈ segment ℝ y' d) :
    y' ∈ segment ℝ y q :=
  mem_segment_iff_wbtw.2
    ((mem_segment_iff_wbtw.1 hy').trans_right_left (mem_segment_iff_wbtw.1 hq))

/-- `y' ∈ [y, d]` and `y ∈ [y', d]` force `y = y'`. -/
theorem chr_seg_back {y y' d : P} (hy' : y' ∈ segment ℝ y d) (hy : y ∈ segment ℝ y' d) :
    y = y' :=
  (wbtw_swap_left_iff ℝ d).1 ⟨mem_segment_iff_wbtw.1 hy', mem_segment_iff_wbtw.1 hy⟩

/-- If `y'` lies on the segment `[y, q]` and `y - c`, `q - c` are on one ray, then `y - c` and `y' - c` are on one ray (a convex combination of same-ray vectors stays on that ray). -/
theorem chr_ray_comb {c y q y' : P} (hy' : y' ∈ segment ℝ y q)
    (h : SameRay ℝ (y - c) (q - c)) : SameRay ℝ (y - c) (y' - c) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy'
  have e : a • y + b • q - c = a • (y - c) + b • (q - c) := by
    linear_combination (norm := module) hab • c
  rw [e]
  exact (SameRay.sameRay_nonneg_smul_right _ ha).add_right (h.nonneg_smul_right hb)

/-- The residual start of a segment stays on the ray of a later point of the segment. -/
theorem chr_ray_mid {c y y' d q : P} (hy' : y' ∈ segment ℝ y d) (hq : q ∈ segment ℝ y' d)
    (hyc : y ≠ c) (h : SameRay ℝ (y - c) (q - c)) : SameRay ℝ (y' - c) (q - c) :=
  (chr_ray_comb (chr_wbtw_mid hy' hq) h).symm.trans h fun h0 => absurd h0 (sub_ne_zero.2 hyc)

/-- On one ray the cross product with `w` keeps its strict sign. -/
theorem chr_sign_ray {w a b : P} (h : SameRay ℝ a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (0 < cross w a → 0 < cross w b) ∧ (cross w a < 0 → cross w b < 0) := by
  obtain ⟨r1, r2, h1, h2, he⟩ := h.exists_pos ha hb
  have e : r2 * cross w b = r1 * cross w a := by
    rw [← chr_cross_smul_right, ← chr_cross_smul_right, he]
  constructor
  · intro hp
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos h2.le hc
    have := mul_pos h1 hp
    linarith
  · intro hn
    by_contra hc
    push Not at hc
    have := mul_nonneg h2.le hc
    have := mul_neg_of_pos_of_neg h1 hn
    linarith

/-- A point `z` of the segment `[y, antiFoot S y]` is a convex combination `a·y + b·antiFoot`
(`a, b ≥ 0`, `a + b = 1`, and `a = 0` forces `z = antiFoot S y`), and `z - center S` is the
multiple `(a + b·(radius S/3)/dist y (center S))` of `y - center S`. Positivity of this
coefficient is not stated here; it needs `y ≠ center S` and `0 < radius S` (`chr_af_ne`). -/
theorem chr_af_param {S : Finset P} {y z : P} (hz : z ∈ segment ℝ y (antiFoot S y)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ (a = 0 → z = antiFoot S y) ∧
      z - center S = (a + b * (radius S / 3 / dist y (center S))) • (y - center S) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨a, b, ha, hb, hab, fun h0 => ?_, ?_⟩
  · rw [h0, zero_smul, zero_add, show b = 1 by linarith, one_smul]
  · rw [antiFoot]
    linear_combination (norm := module) hab • center S

/-- The radial segment to the anti-footprint misses the centre. -/
theorem chr_af_ne {S : Finset P} {y z : P} (hy : y ≠ center S) (hr : 0 < radius S)
    (hz : z ∈ segment ℝ y (antiFoot S y)) : z ≠ center S := by
  obtain ⟨a, b, ha, hb, hab, -, e⟩ := chr_af_param hz
  have hk : 0 < radius S / 3 / dist y (center S) := div_pos (by linarith) (dist_pos.2 hy)
  have hpos : 0 < a + b * (radius S / 3 / dist y (center S)) := by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h, zero_add, show b = 1 by linarith, one_mul]; exact hk
    · linarith [mul_nonneg hb hk.le]
  intro h
  rw [h, sub_self] at e
  exact smul_ne_zero hpos.ne' (sub_ne_zero.2 hy) e.symm

/-- The segment between two points of the closed disk `SED/3` lies in that disk (convexity of the closed ball of radius `radius S / 3`). -/
theorem chr_seg_sed3 {S : Finset P} {y d : P} (hy : InSED3 S y) (hd : InSED3 S d) :
    segment ℝ y d ⊆ {q | InSED3 S q} := fun _ hq =>
  Metric.mem_closedBall.1 ((convex_closedBall (center S) (radius S / 3)).segment_subset
    (Metric.mem_closedBall.2 hy) (Metric.mem_closedBall.2 hd) hq)

/-- A second-gate robot moving inwards on `segment(y, d) ⊆ segment(y, antiFoot y)`, not yet at
`d`, stays outside `SED/3`, on its ray, no farther out, with the same anti-footprint. -/
theorem chr_af_step {S : Finset P} {y d z : P} (hr : 0 < radius S) (hy : ¬ InSED3 S y)
    (hd : d ∈ segment ℝ y (antiFoot S y)) (hz : z ∈ segment ℝ y d) (hzd : z ≠ d) :
    ¬ InSED3 S z ∧ dist z (center S) ≤ dist y (center S) ∧
      SameRay ℝ (y - center S) (z - center S) ∧
      segment ℝ z d ⊆ segment ℝ z (antiFoot S z) := by
  have hz' : z ∈ segment ℝ y (antiFoot S y) :=
    (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hd hz
  have hD : radius S / 3 < dist y (center S) := by
    unfold InSED3 at hy; push Not at hy; exact hy
  have hDp : 0 < dist y (center S) := by linarith
  have hzaf : z ≠ antiFoot S y := by
    intro h
    rw [h] at hz
    exact hzd (h.trans ((wbtw_swap_right_iff ℝ y).1
      ⟨mem_segment_iff_wbtw.1 hz, mem_segment_iff_wbtw.1 hd⟩))
  obtain ⟨a, b, ha, hb, hab, h0, e⟩ := chr_af_param hz'
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => hzaf (h0 h.symm)
  have hkD : radius S / 3 / dist y (center S) * dist y (center S) = radius S / 3 :=
    div_mul_cancel₀ _ hDp.ne'
  have hk0 : 0 ≤ radius S / 3 / dist y (center S) := div_nonneg (by linarith) hDp.le
  have hl : 0 < a + b * (radius S / 3 / dist y (center S)) := by
    linarith [mul_nonneg hb hk0]
  have hdz : dist z (center S) =
      (a + b * (radius S / 3 / dist y (center S))) * dist y (center S) := by
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hl, ← dist_eq_norm]
  have hd1 : dist z (center S) = radius S / 3 + a * (dist y (center S) - radius S / 3) := by
    rw [hdz]; linear_combination (radius S / 3) * hab + b * hkD
  have hd2 : dist z (center S) = dist y (center S) - b * (dist y (center S) - radius S / 3) := by
    rw [hdz]; linear_combination (dist y (center S)) * hab + b * hkD
  have haf : antiFoot S z = antiFoot S y := by
    unfold antiFoot
    rw [hdz, e, smul_smul]
    congr 2
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold InSED3; push Not
    rw [hd1]
    linarith [mul_pos ha' (sub_pos.2 hD)]
  · rw [hd2]
    linarith [mul_nonneg hb (sub_nonneg.2 hD.le)]
  · rw [e]; exact SameRay.sameRay_nonneg_smul_right _ hl.le
  · have hw : Wbtw ℝ z d (antiFoot S y) :=
      (mem_segment_iff_wbtw.1 hd).trans_left_right (mem_segment_iff_wbtw.1 hz)
    rw [haf]
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (mem_segment_iff_wbtw.2 hw)

/-- A path that keeps its value at `j` keeps the kind of `j`. -/
theorem chr_kind_congr {n : ℕ} {S : Finset P} {x : Fin n → P} {p p' : Fin n → Set P} {v : P}
    {s j : Fin n} (he : p' j = p j) (h : CHRKind S x p v s j) : CHRKind S x p' v s j := by
  unfold CHRKind CHRPending at *
  rcases h with h | h | h | ⟨rfl, h⟩
  · rw [he]; exact Or.inl h
  · rw [he]; exact Or.inr (Or.inl h)
  · rw [he]; exact Or.inr (Or.inr (Or.inl h))
  · rw [he]; exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))

/-- The fresh destination of procedure Co-radial while a gate is open. -/
theorem chr_fresh_dest {S : Finset P} {y d : P}
    (hg : (∃ z ∈ S, ¬ IsCoRadialPt S z ∧ InInt3 S z) ∨
      ∃ z ∈ S, ClosestCoRadial S z ∧ ¬ InSED3 S z)
    (hd : d ∈ orStay (coRadialDest S y) y) :
    (d = antiFoot S y ∧ ¬ IsCoRadialPt S y ∧ InInt3 S y) ∨
      (d = antiFoot S y ∧ ClosestCoRadial S y ∧ ¬ InSED3 S y) ∨ d = y := by
  unfold coRadialDest at hd
  by_cases hg1 : ∃ z ∈ S, ¬ IsCoRadialPt S z ∧ InInt3 S z
  · rw [ite_eq_left hg1] at hd
    by_cases hpi : ¬ IsCoRadialPt S y ∧ InInt3 S y
    · rw [ite_eq_left hpi, orStay, ite_eq_left (Set.singleton_nonempty _), Set.mem_singleton_iff] at hd
      exact Or.inl ⟨hd, hpi⟩
    · rw [ite_eq_right hpi, orStay, ite_eq_left (Set.singleton_nonempty _), Set.mem_singleton_iff] at hd
      exact Or.inr (Or.inr hd)
  · have hg2 := hg.resolve_left hg1
    rw [ite_eq_right hg1, ite_eq_left hg2] at hd
    by_cases hpi : ClosestCoRadial S y ∧ ¬ InSED3 S y
    · rw [ite_eq_left hpi, orStay, ite_eq_left (Set.singleton_nonempty _), Set.mem_singleton_iff] at hd
      exact Or.inr (Or.inl ⟨hd, hpi⟩)
    · rw [ite_eq_right hpi, orStay, ite_eq_left (Set.singleton_nonempty _), Set.mem_singleton_iff] at hd
      exact Or.inr (Or.inr hd)

/-- The invariant without its Co-radial conjunct (and with the Half-disk and Central exclusions
left to `chr_core_out`). -/
def CHRCoreAt {n : ℕ} (S : Finset P) (x : Fin n → P) (p : Fin n → Set P) : Prop :=
  0 < radius S ∧ (∃ k, InSED3 S (x k)) ∧
    (∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j,
      SameRay ℝ (q - center S) (q' - center S) →
        SameRay ℝ (x i - center S) (q - center S) ∧
        SameRay ℝ (x j - center S) (q' - center S)) ∧
    (∀ i q, q ∈ p i → q ≠ center S) ∧
    ∃ a b s, Antipodal S (x a) (x b) ∧
      (∃ i, 0 < cross (x a - center S) (x i - center S)) ∧
      (∃ j, cross (x a - center S) (x j - center S) < 0) ∧
      (∀ i q, q ∈ p i →
        (0 < cross (x a - center S) (x i - center S) →
          0 < cross (x a - center S) (q - center S)) ∧
        (cross (x a - center S) (x i - center S) < 0 →
          cross (x a - center S) (q - center S) < 0)) ∧
      ∀ i, CHRKind S x p (x a - center S) s i

/-- The core gives the invariant when the configuration is Co-radial, and an entry otherwise. -/
theorem chr_core_out {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) {t : ℕ}
    (hD : ∀ i j, i ≠ j → Disjoint (path t i) (path t j))
    (hc : CHRCoreAt (cfgAt r t) (r.posAt t) (path t))
    (regular_onSEC : ∀ {S : Finset P} {a b : P},
      a ∈ S → b ∈ S → Antipodal S a b → ¬ IsHalfDisk S → IsRegular S →
        ∀ q ∈ S, OnSEC S q) :
    CHRInv r path t ∨ centralHalfEntry r path t := by
  obtain ⟨hr, ⟨k, hk⟩, hov, hcen, a, b, s, hA, ⟨i0, hi0⟩, ⟨j0, hj0⟩, hside, hkind⟩ := hc
  have hxS : ∀ j, r.posAt t j ∈ cfgAt r t :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hinj := chr_inj laws hD
  have hmem := laws.pos_mem t
  have hHD : ¬ IsHalfDisk (cfgAt r t) :=
    chr_not_halfDisk hA (hxS a) (hxS b) (hxS i0) (hxS j0) hi0 hj0
  have hCen : ¬ IsCentral (cfgAt r t) := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact hcen i _ (hmem i) hi
  by_cases hco : IsCoRadial (cfgAt r t)
  · exact Or.inl ⟨hco, hHD, hCen, hr, ⟨k, hk⟩, hov, hcen, a, b, s, hA, ⟨i0, hi0⟩, ⟨j0, hj0⟩,
      hside, hkind⟩
  right; left
  have hreg : ¬ IsRegular (cfgAt r t) := by
    intro hR
    have := regular_onSEC (hxS a) (hxS b) hA hHD hR _ (hxS k)
    unfold OnSEC at this
    unfold InSED3 at hk
    linarith
  have hpre : ¬ IsPreRegular (cfgAt r t) := by
    intro hP
    have hcard : (cfgAt r t).card = n := by
      unfold cfgAt
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact preRegular_not_inSED3 (by rw [hcard]; exact hn) hP _ (hxS k) hk
  refine ⟨hreg, hpre, hCen, hHD, hco, fun i => ?_, fun i j hij q hq q' hq' hsr => ?_⟩
  · rcases hkind i with h | ⟨-, h2, h3⟩ | ⟨h1, -, -⟩ | ⟨-, -, h1, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h2, h3⟩
    · exact absurd ⟨_, hxS i, h1.1⟩ hco
    · exact absurd ⟨_, hxS s, h1.1⟩ hco
  · obtain ⟨h1, h2⟩ := hov i j hij q hq q' hq' hsr
    apply hco
    refine ⟨_, hxS i, _, hxS j, fun h => hij (hinj h), ?_⟩
    exact h1.trans (hsr.trans h2.symm fun h => absurd h (sub_ne_zero.2 (hcen j q' hq')))
      fun h => absurd h (sub_ne_zero.2 (hcen i q hq))

/-- With neither gate open, the configuration is ready for the turn (as in `chr_inv_safe`). -/
theorem chr_ready_of {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) {u : ℕ}
    (hI : CHRInv r path u)
    (hg1 : ¬ ∃ y ∈ cfgAt r u, ¬ IsCoRadialPt (cfgAt r u) y ∧ InInt3 (cfgAt r u) y)
    (hg2 : ¬ ∃ y ∈ cfgAt r u, ClosestCoRadial (cfgAt r u) y ∧ ¬ InSED3 (cfgAt r u) y) :
    CHRReady r path u := by
  obtain ⟨hco, hHD, hCen, hr, hk, hov, hcen, a, b, s, hA, -, -, -, hkind⟩ := hI
  have hxS : ∀ j, r.posAt u j ∈ cfgAt r u :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hmem := laws.pos_mem u
  have hv0 : r.posAt u a - center (cfgAt r u) ≠ 0 := by
    intro h
    have hoa := hA.1
    rw [OnSEC, dist_eq_norm, h, norm_zero] at hoa
    linarith
  have hrest : ∀ i, i ≠ s → path u i = {r.posAt u i} := by
    intro i his
    rcases hkind i with h | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩
    · exact h
    · exact absurd ⟨_, hxS i, h1, h2⟩ hg1
    · exact absurd ⟨_, hxS i, h1, h2⟩ hg2
    · exact absurd h1 his
  refine ⟨hco, hHD, hr, hk, ⟨a, b, hA⟩, hcen, hov, ?_⟩
  by_cases hps : CHRPending (cfgAt r u) (r.posAt u) (path u) (r.posAt u a - center (cfgAt r u)) s
  · right
    obtain ⟨e1, e2, e3, w, hw, e5, k, e6, e7⟩ := hps
    have hws : cross w (r.posAt u s - center (cfgAt r u)) = 0 := by
      rcases hw with rfl | rfl
      · exact e1
      · rw [chr_cross_neg_left, e1, neg_zero]
    refine ⟨s, hrest, e2, e3, ⟨w, ?_, hws, ⟨a, b, hA, ?_⟩, ⟨k, e6, e7⟩, ?_⟩, ?_⟩
    · rcases hw with rfl | rfl
      · exact hv0
      · exact neg_ne_zero.2 hv0
    · rcases hw with rfl | rfl
      · exact chr_cross_self _
      · rw [chr_cross_neg_left, chr_cross_self, neg_zero]
    · intro q hq
      by_cases hqs : q = r.posAt u s
      · left; rw [hqs]
      · exact Or.inr (e5 q hq hqs)
    · intro q hq hsr
      by_contra hqs
      have h1 := (e5 q hq hqs).1
      have h2 := chr_cross_sameRay hsr (sub_ne_zero.2 (hcen s _ (hmem s)))
        (sub_ne_zero.2 (hcen s q hq)) hws
      linarith
  · left
    intro i
    rcases hkind i with h | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd ⟨_, hxS i, h1, h2⟩ hg1
    · exact absurd ⟨_, hxS i, h1, h2⟩ hg2
    · exact absurd h hps

/-- A fresh Look while a gate is open keeps the core: positions are unchanged, and the looking
robot gets the first-gate kind, the second-gate kind, or stays. -/
theorem chr_core_look {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) {u : ℕ}
    (hD : ∀ i j, i ≠ j → Disjoint (path u i) (path u j)) (hI : CHRInv r path u)
    (regular_onSEC : ∀ {S : Finset P} {a b : P},
      a ∈ S → b ∈ S → Antipodal S a b → ¬ IsHalfDisk S → IsRegular S →
        ∀ q ∈ S, OnSEC S q)
    {i : Fin n} (hidle : (r.state u).phase i = .idle) (hev : r.ev u = .look i)
    (hg : (∃ y ∈ cfgAt r u, ¬ IsCoRadialPt (cfgAt r u) y ∧ InInt3 (cfgAt r u) y) ∨
      ∃ y ∈ cfgAt r u, ClosestCoRadial (cfgAt r u) y ∧ ¬ InSED3 (cfgAt r u) y) :
    CHRCoreAt (cfgAt r (u + 1)) (r.posAt (u + 1)) (path (u + 1)) := by
  have hgen := chr_genDest hn laws hD hI regular_onSEC
  obtain ⟨-, -, -, hr, hk, hov, hcen, a, b, s, hA, hpos, hneg, hside, hkind⟩ := hI
  obtain ⟨hx', hp'⟩ := coRadial_look_update r path laws.idle laws.moving laws.looked hev hidle
  have hS : cfgAt r (u + 1) = cfgAt r u := by unfold cfgAt; rw [hx']
  have hpj : ∀ j, j ≠ i → path (u + 1) j = path u j := fun j hj => by
    rw [hp', Function.update_of_ne hj]
  have hmem := laws.pos_mem u
  have hmi := laws.pos_mem (u + 1) i
  rw [hx'] at hmi
  have hxc : r.posAt u i ≠ center (cfgAt r u) := hcen i _ (hmem i)
  obtain ⟨-, d, hd, hsub⟩ := laws.fresh u i hidle hev
  rw [hgen] at hd
  have hnew : ∀ q ∈ path (u + 1) i, q ≠ center (cfgAt r u) ∧
      SameRay ℝ (r.posAt u i - center (cfgAt r u)) (q - center (cfgAt r u)) := by
    intro q hq
    rcases chr_fresh_dest hg hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl
    · exact ⟨chr_af_ne hxc hr (hsub hq), chr_seg_antiFoot_ray hr.le (hsub hq)⟩
    · exact ⟨chr_af_ne hxc hr (hsub hq), chr_seg_antiFoot_ray hr.le (hsub hq)⟩
    · have hq' := hsub hq
      rw [segment_same, Set.mem_singleton_iff] at hq'
      subst hq'
      exact ⟨hxc, SameRay.refl _⟩
  have hki : CHRKind (cfgAt r u) (r.posAt u) (path (u + 1))
      (r.posAt u a - center (cfgAt r u)) s i := by
    rcases chr_fresh_dest hg hd with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | rfl
    · refine Or.inr (Or.inl ⟨h1, h2, fun q hq => chr_seg_sed3 (le_of_lt h2) ?_ (hsub hq)⟩)
      exact (chr_dist_antiFoot hxc hr.le).le
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, hsub⟩))
    · left
      rw [segment_same] at hsub
      exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hmi)
  show CHRCoreAt (cfgAt r (u + 1)) (r.posAt (u + 1)) (path (u + 1))
  rw [hS, hx']
  refine ⟨hr, hk, ?_, ?_, a, b, s, hA, hpos, hneg, ?_, fun j => ?_⟩
  · intro j m hjm q hq q' hq' hsr
    by_cases hj : j = i
    · rw [hj] at hq hjm ⊢
      rw [hpj m (Ne.symm hjm)] at hq'
      obtain ⟨hqc, h1⟩ := hnew q hq
      exact ⟨h1, (hov i m hjm _ (hmem i) q' hq'
        (h1.trans hsr fun h0 => absurd h0 (sub_ne_zero.2 hqc))).2⟩
    by_cases hm : m = i
    · rw [hm] at hq' hjm ⊢
      rw [hpj j hjm] at hq
      obtain ⟨hqc, h1⟩ := hnew q' hq'
      exact ⟨(hov j i hjm q hq _ (hmem i)
        (hsr.trans h1.symm fun h0 => absurd h0 (sub_ne_zero.2 hqc))).1, h1⟩
    rw [hpj j hj] at hq
    rw [hpj m hm] at hq'
    exact hov j m hjm q hq q' hq' hsr
  · intro j q hq
    by_cases hj : j = i
    · rw [hj] at hq; exact (hnew q hq).1
    · rw [hpj j hj] at hq; exact hcen j q hq
  · intro j q hq
    by_cases hj : j = i
    · rw [hj] at hq ⊢
      obtain ⟨hqc, hsr⟩ := hnew q hq
      exact chr_sign_ray hsr (sub_ne_zero.2 hxc) (sub_ne_zero.2 hqc)
    · rw [hpj j hj] at hq; exact hside j q hq
  · by_cases hj : j = i
    · rw [hj]; exact hki
    · exact chr_kind_congr (hpj j hj) (hkind j)

/-- An event with no fresh Look keeps the core: the disk is kept, every residual path keeps
its kind or becomes a singleton, and no robot changes side. -/
theorem chr_core_move {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) {u : ℕ}
    (hD : ∀ i j, i ≠ j → Disjoint (path u i) (path u j)) (hI : CHRInv r path u)
    (hnf : ∀ j, ¬ (r.ev u = .look j ∧ (r.state u).phase j = .idle)) :
    CHRCoreAt (cfgAt r (u + 1)) (r.posAt (u + 1)) (path (u + 1)) := by
  obtain ⟨-, -, -, hr, ⟨k, hk⟩, hov, hcen, a, b, s, hA, ⟨i0, hi0⟩, ⟨j0, hj0⟩, hside, hkind⟩ := hI
  have hinj := chr_inj laws hD
  have hxS : ∀ j, r.posAt u j ∈ cfgAt r u :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hxS' : ∀ j, r.posAt (u + 1) j ∈ cfgAt r (u + 1) :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hmem := laws.pos_mem u
  have hsh : ∀ j, path (u + 1) j ⊆ path u j := fun j => laws.shrink u j (hnf j)
  have hm1 : ∀ j, r.posAt (u + 1) j ∈ path u j := fun j => hsh j (laws.pos_mem (u + 1) j)
  have hres := fun j => coRadial_event_residual r path laws.idle laws.moving laws.looked (hnf j)
  have hSne : (cfgAt r u).Nonempty := ⟨_, hxS a⟩
  have hdisk : ∀ y ∈ cfgAt r u, dist y (center (cfgAt r u)) ≤ radius (cfgAt r u) :=
    (isSED_center hSne).1
  have hxc : ∀ j, r.posAt u j ≠ center (cfgAt r u) := fun j => hcen j _ (hmem j)
  have hx'c : ∀ j, r.posAt (u + 1) j ≠ center (cfgAt r u) := fun j => hcen j _ (hm1 j)
  have hcl_sec : ∀ y, ClosestCoRadial (cfgAt r u) y → ¬ OnSEC (cfgAt r u) y := by
    rintro y ⟨⟨z, hz, hco⟩, hcl⟩ hon
    have h1 := hcl z hz hco
    have h2 := hdisk z hz
    unfold OnSEC at hon
    linarith
  have hsec_rest : ∀ j, OnSEC (cfgAt r u) (r.posAt u j) → path u j = {r.posAt u j} := by
    intro j hon
    rcases hkind j with h | ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨rfl, -, h1, -⟩
    · exact h
    · exfalso; unfold InInt3 at h2; unfold OnSEC at hon; linarith
    · exact absurd hon (hcl_sec _ h1)
    · exact absurd hon (hcl_sec _ h1)
  have hrest_stay : ∀ j, path u j = {r.posAt u j} → r.posAt (u + 1) j = r.posAt u j := by
    intro j h
    have := hm1 j
    rw [h] at this
    exact this
  have hpdisk : ∀ j, ∀ q ∈ path u j, dist q (center (cfgAt r u)) ≤ radius (cfgAt r u) := by
    intro j q hq
    rcases hkind j with h | ⟨-, -, h3⟩ | ⟨-, -, h3⟩ | ⟨rfl, -, -, h3, -⟩
    · rw [h, Set.mem_singleton_iff] at hq; rw [hq]; exact hdisk _ (hxS j)
    · have : InSED3 (cfgAt r u) q := h3 hq
      unfold InSED3 at this; linarith
    · have hj := hdisk _ (hxS j)
      have haf := chr_dist_antiFoot (hxc j) hr.le
      exact Metric.mem_closedBall.1 ((convex_closedBall (center (cfgAt r u))
        (radius (cfgAt r u))).segment_subset (Metric.mem_closedBall.2 hj)
        (Metric.mem_closedBall.2 (by rw [haf]; linarith)) (h3 hq))
    · have : InSED3 (cfgAt r u) q := h3 hq
      unfold InSED3 at this; linarith
  obtain ⟨hc', hR'⟩ := chr_sed_keep (S' := cfgAt r (u + 1)) hSne
    (fun y hy => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact hpdisk j _ (hm1 j))
    (fun y hy hon => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← hrest_stay j (hsec_rest j hon)]
      exact hxS' j)
  have e3 : ∀ y, InSED3 (cfgAt r (u + 1)) y ↔ InSED3 (cfgAt r u) y := fun y => by
    unfold InSED3; rw [hc', hR']
  have eI : ∀ y, InInt3 (cfgAt r (u + 1)) y ↔ InInt3 (cfgAt r u) y := fun y => by
    unfold InInt3; rw [hc', hR']
  have eaf : ∀ y, antiFoot (cfgAt r (u + 1)) y = antiFoot (cfgAt r u) y := fun y => by
    unfold antiFoot; rw [hc', hR']
  have eth : ∀ y z, theta (cfgAt r (u + 1)) y z = theta (cfgAt r u) y z := fun y z => by
    unfold theta; rw [hc']
  have hxa := hrest_stay a (hsec_rest a hA.1)
  have hxb := hrest_stay b (hsec_rest b hA.2.1)
  -- co-radial at `u + 1` means co-radial at `u`
  have hco_back : ∀ j m, j ≠ m →
      SameRay ℝ (r.posAt (u + 1) j - center (cfgAt r u)) (r.posAt (u + 1) m - center (cfgAt r u)) →
      CoRadialWith (cfgAt r u) (r.posAt u j) (r.posAt u m) := by
    intro j m hjm hsr
    obtain ⟨h1, h2⟩ := hov j m hjm _ (hm1 j) _ (hm1 m) hsr
    refine ⟨fun h => hjm (hinj h), ?_⟩
    exact h1.trans (hsr.trans h2.symm fun h0 => absurd h0 (sub_ne_zero.2 (hx'c m)))
      fun h0 => absurd h0 (sub_ne_zero.2 (hx'c j))
  have hL2 : ∀ j, ∀ q ∈ path (u + 1) j,
      SameRay ℝ (r.posAt u j - center (cfgAt r u)) (q - center (cfgAt r u)) →
      SameRay ℝ (r.posAt (u + 1) j - center (cfgAt r u)) (q - center (cfgAt r u)) := by
    intro j q hq h
    rcases hres j with h1 | ⟨d, h1, h2⟩
    · rw [h1, Set.mem_singleton_iff] at hq
      subst hq
      exact SameRay.refl _
    · have hy' : r.posAt (u + 1) j ∈ segment ℝ (r.posAt u j) d := by rw [← h1]; exact hm1 j
      rw [h2] at hq
      exact chr_ray_mid hy' hq (hxc j) h
  have hpartner : ∀ j m, ClosestCoRadial (cfgAt r u) (r.posAt u j) →
      CoRadialWith (cfgAt r u) (r.posAt u j) (r.posAt u m) → path u m = {r.posAt u m} := by
    intro j m hcl hcw
    have hlt := hcl.2 _ (hxS m) hcw
    have hcw' : CoRadialWith (cfgAt r u) (r.posAt u m) (r.posAt u j) := ⟨hcw.1.symm, hcw.2.symm⟩
    rcases hkind m with h | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨rfl, -, h1, -⟩
    · exact h
    · exact absurd ⟨_, hxS j, hcw'⟩ h1
    · linarith [h1.2 _ (hxS j) hcw']
    · linarith [h1.2 _ (hxS j) hcw']
  have hclosest : ∀ j, ClosestCoRadial (cfgAt r u) (r.posAt u j) →
      dist (r.posAt (u + 1) j) (center (cfgAt r u)) ≤ dist (r.posAt u j) (center (cfgAt r u)) →
      SameRay ℝ (r.posAt u j - center (cfgAt r u)) (r.posAt (u + 1) j - center (cfgAt r u)) →
      ClosestCoRadial (cfgAt r (u + 1)) (r.posAt (u + 1) j) := by
    intro j hcl hle hsr
    obtain ⟨⟨y, hy, hcw⟩, -⟩ := id hcl
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hy
    have hxm := hrest_stay m (hpartner j m hcl hcw)
    have hlt := hcl.2 _ hy hcw
    refine ⟨⟨r.posAt (u + 1) m, hxS' m, ?_, ?_⟩, ?_⟩
    · intro h
      rw [h, hxm] at hle
      linarith
    · rw [hc', hxm]
      exact hsr.symm.trans hcw.2 fun h0 => absurd h0 (sub_ne_zero.2 (hxc j))
    · intro y' hy' hcw'
      obtain ⟨m', -, rfl⟩ := Finset.mem_image.1 hy'
      have hjm : j ≠ m' := fun h => hcw'.1 (by rw [h])
      have hsr' := hcw'.2
      rw [hc'] at hsr'
      have hcw2 := hco_back j m' hjm hsr'
      have hxm' := hrest_stay m' (hpartner j m' hcl hcw2)
      have := hcl.2 _ (hxS m') hcw2
      rw [hc', hxm']
      linarith
  have hfp : ∀ j, 0 < cross (r.posAt u a - center (cfgAt r u)) (r.posAt u j - center (cfgAt r u)) →
      0 < cross (r.posAt u a - center (cfgAt r u)) (r.posAt (u + 1) j - center (cfgAt r u)) :=
    fun j h => (hside j _ (hm1 j)).1 h
  have hfn : ∀ j, cross (r.posAt u a - center (cfgAt r u)) (r.posAt u j - center (cfgAt r u)) < 0 →
      cross (r.posAt u a - center (cfgAt r u)) (r.posAt (u + 1) j - center (cfgAt r u)) < 0 :=
    fun j h => (hside j _ (hm1 j)).2 h
  have hline : ∀ j,
      cross (r.posAt u a - center (cfgAt r u)) (r.posAt u j - center (cfgAt r u)) = 0 →
      (j = s ∧ r.posAt (u + 1) j ≠ r.posAt u j ∧
        CHRPending (cfgAt r u) (r.posAt u) (path u) (r.posAt u a - center (cfgAt r u)) s) ∨
      cross (r.posAt u a - center (cfgAt r u)) (r.posAt (u + 1) j - center (cfgAt r u)) = 0 := by
    intro j hj0
    rcases hkind j with h | ⟨h1, h2, -⟩ | ⟨-, -, h3⟩ | ⟨rfl, hps⟩
    · right; rw [hrest_stay j h]; exact hj0
    · exact (chr_line_hit hxS hmem hov hcen hr hA h1 h2 (hmem j) hj0).elim
    · right
      exact chr_cross_sameRay (chr_seg_antiFoot_ray hr.le (h3 (hm1 j)))
        (sub_ne_zero.2 (hxc j)) (sub_ne_zero.2 (hx'c j)) hj0
    · by_cases hxs : r.posAt (u + 1) j = r.posAt u j
      · right; rw [hxs]; exact hj0
      · left; exact ⟨rfl, hxs, hps⟩
  have hside' : ∀ j q, q ∈ path (u + 1) j →
      (0 < cross (r.posAt u a - center (cfgAt r u)) (r.posAt (u + 1) j - center (cfgAt r u)) →
        0 < cross (r.posAt u a - center (cfgAt r u)) (q - center (cfgAt r u))) ∧
      (cross (r.posAt u a - center (cfgAt r u)) (r.posAt (u + 1) j - center (cfgAt r u)) < 0 →
        cross (r.posAt u a - center (cfgAt r u)) (q - center (cfgAt r u)) < 0) := by
    intro j q hq
    rcases lt_trichotomy (cross (r.posAt u a - center (cfgAt r u))
      (r.posAt u j - center (cfgAt r u))) 0 with hn | h0 | hp
    · have h1 := hfn j hn
      constructor <;> intro h
      · linarith
      · exact (hside j q (hsh j hq)).2 hn
    · rcases hline j h0 with ⟨rfl, hxs, hps⟩ | h1
      · obtain ⟨-, -, -, w, hw, e5, -⟩ := hps
        have hq' : q ≠ r.posAt u j := by
          intro hqe
          rcases hres j with h1 | ⟨d, h1, h2⟩
          · rw [h1, Set.mem_singleton_iff] at hq
            exact hxs (hq.symm.trans hqe)
          · have hy' : r.posAt (u + 1) j ∈ segment ℝ (r.posAt u j) d := by
              rw [← h1]; exact hm1 j
            rw [h2, hqe] at hq
            exact hxs (chr_seg_back hy' hq).symm
        have hA1 := (e5 _ (hm1 j) hxs).1
        have hA2 := (e5 q (hsh j hq) hq').1
        rcases hw with rfl | rfl
        · constructor <;> intro h <;> linarith
        · rw [chr_cross_neg_left] at hA1 hA2
          constructor <;> intro h <;> linarith
      · rw [h1]
        constructor <;> intro h <;> exact absurd h (lt_irrefl 0)
    · have h1 := hfp j hp
      constructor <;> intro h
      · exact (hside j q (hsh j hq)).1 hp
      · linarith
  have hk' : InSED3 (cfgAt r u) (r.posAt (u + 1) k) := by
    rcases hkind k with h | ⟨-, -, h3⟩ | ⟨-, h2, -⟩ | ⟨rfl, -, -, h3, -⟩
    · rw [hrest_stay k h]; exact hk
    · exact h3 (hm1 k)
    · exact absurd hk h2
    · exact h3 (hm1 k)
  have hkind' : ∀ j, CHRKind (cfgAt r (u + 1)) (r.posAt (u + 1)) (path (u + 1))
      (r.posAt u a - center (cfgAt r u)) s j := by
    intro j
    rcases hres j with hsing | ⟨d, h1, h2⟩
    · exact Or.inl hsing
    have hy' : r.posAt (u + 1) j ∈ segment ℝ (r.posAt u j) d := by rw [← h1]; exact hm1 j
    have hdj : d ∈ path u j := by rw [h1]; exact right_mem_segment ℝ _ _
    by_cases hxd : r.posAt (u + 1) j = d
    · left; rw [h2, hxd, segment_same]
    rcases hkind j with h | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨rfl, hps⟩
    · left
      refine Set.eq_singleton_iff_unique_mem.2 ⟨laws.pos_mem (u + 1) j, fun q hq => ?_⟩
      have := hsh j hq
      rw [h, Set.mem_singleton_iff] at this
      rw [this, hrest_stay j h]
    · right; left
      refine ⟨?_, ?_, fun q hq => (e3 q).2 (h3' (hsh j hq))⟩
      · rintro ⟨y, hy, hcw⟩
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hy
        have hjm : j ≠ m := fun h => hcw.1 (by rw [h])
        have hsr := hcw.2
        rw [hc'] at hsr
        exact h1' ⟨_, hxS m, hco_back j m hjm hsr⟩
      · rw [eI]
        by_cases hxx : r.posAt (u + 1) j = r.posAt u j
        · rw [hxx]; exact h2'
        · exact chr_int3_between (le_of_lt h2') (h3' hdj) hy' hxx hxd
    · obtain ⟨k1, k2, k4, k5⟩ := chr_af_step hr h2' (h3' hdj) hy' hxd
      right; right; left
      refine ⟨hclosest j h1' k2 k4, by rw [e3]; exact k1, ?_⟩
      rw [h2, eaf]
      exact k5
    · obtain ⟨e1, e2, e3', w, hw, e5, k', e6, e7⟩ := hps
      have hws : cross w (r.posAt u j - center (cfgAt r u)) = 0 := by
        rcases hw with rfl | rfl
        · exact e1
        · rw [chr_cross_neg_left, e1, neg_zero]
      by_cases hxx : r.posAt (u + 1) j = r.posAt u j
      · right; right; right
        refine ⟨rfl, ?_, hclosest j e2 (le_of_eq (by rw [hxx])) (by simp only [hxx, SameRay.refl]),
          fun q hq => (e3 q).2 (e3' (hsh j hq)), w, hw, fun q hq hqx => ?_, k', ?_,
          fun m hm => ?_⟩
        · rw [hc', hxx]; exact e1
        · rw [hxx] at hqx
          rw [hc', eth, hxx]
          exact e5 q (hsh j hq) hqx
        · rw [hc']
          rcases hw with rfl | rfl
          · exact hfp k' e6
          · rw [chr_cross_neg_left] at e6 ⊢
            have := hfn k' (by linarith)
            linarith
        · rw [hc'] at hm
          apply e7 m
          rcases lt_trichotomy (cross (r.posAt u a - center (cfgAt r u))
            (r.posAt u m - center (cfgAt r u))) 0 with hn | h0 | hp
          · have := hfn m hn
            rcases hw with rfl | rfl
            · linarith
            · rw [chr_cross_neg_left] at hm ⊢; linarith
          · rcases hline m h0 with ⟨rfl, hne, -⟩ | h1
            · exact absurd hxx hne
            · rcases hw with rfl | rfl
              · linarith
              · rw [chr_cross_neg_left] at hm; linarith
          · have := hfp m hp
            rcases hw with rfl | rfl
            · exact hp
            · rw [chr_cross_neg_left] at hm ⊢; linarith
      · right; left
        refine ⟨?_, ?_, fun q hq => (e3 q).2 (e3' (hsh j hq))⟩
        · rintro ⟨y, hy, hcw⟩
          obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hy
          have hjm : j ≠ m := fun h => hcw.1 (by rw [h])
          have hsr := hcw.2
          rw [hc'] at hsr
          have h1 := (hov j m hjm _ (hm1 j) _ (hm1 m) hsr).1
          have hz := chr_cross_sameRay h1 (sub_ne_zero.2 (hxc j)) (sub_ne_zero.2 (hx'c j)) hws
          have := (e5 _ (hm1 j) hxx).1
          linarith
        · rw [eI]
          exact chr_int3_between (e3' (hmem j)) (e3' hdj) hy' hxx hxd
  show CHRCoreAt (cfgAt r (u + 1)) (r.posAt (u + 1)) (path (u + 1))
  refine ⟨by rw [hR']; exact hr, ⟨k, by rw [e3]; exact hk'⟩, ?_, ?_, a, b, s, ?_,
    ⟨i0, ?_⟩, ⟨j0, ?_⟩, ?_, fun j => ?_⟩
  · intro j m hjm q hq q' hq' hsr
    rw [hc'] at hsr ⊢
    obtain ⟨h1, h2⟩ := hov j m hjm q (hsh j hq) q' (hsh m hq') hsr
    exact ⟨hL2 j q hq h1, hL2 m q' hq' h2⟩
  · intro j q hq
    rw [hc']
    exact hcen j q (hsh j hq)
  · unfold Antipodal OnSEC
    rw [hc', hR', hxa, hxb]
    exact hA
  · rw [hxa, hc']; exact hfp i0 hi0
  · rw [hxa, hc']; exact hfn j0 hj0
  · intro j q hq
    rw [hxa, hc']
    exact hside' j q hq
  · rw [hxa, hc']
    exact hkind' j

/-- One event keeps the invariant, or the configuration stops being Co-radial and is an entry.
The `SEC` robots are at rest and stay, every path stays in the disk, so the disk is kept
(`chr_sed_keep`). Residual paths (`coRadial_event_residual`): a surviving private path is based in
the interior of `SED/3` (`chr_int3_between`); a second-gate transfer keeps its ray and stays
closest (robots co-radial with it are farther and at rest); the turn `s` either has not moved
(still pending, the side robot `k` unique since no robot changes side) or has moved off the
line and is private (the overlap field) and in the interior of `SED/3`. A fresh Look follows
`chr_genDest`. Anchors and both sides persist (`chr_not_halfDisk`). If no co-radial pair is left,
no robot is of the second-gate or pending kind, and the overlap field forbids shared rays:
`centralHalfEntry` (no Regular set by `regular_onSEC`, no Pre-regular set by
`preRegular_not_inSED3`). With neither gate open at `u` the Co-radial procedure turns every
closest robot by `minGap/3`, which the invariant does not cover: then the configuration at `u` is
already `CHRReady` (as in `chr_inv_safe`). -/
theorem chr_inv_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) {u : ℕ}
    (hD : ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hD' : ∀ i j, i ≠ j → Disjoint (path (u + 1) i) (path (u + 1) j))
    (hI : CHRInv r path u)
    (regular_onSEC : ∀ {S : Finset P} {a b : P},
      a ∈ S → b ∈ S → Antipodal S a b → ¬ IsHalfDisk S → IsRegular S →
        ∀ q ∈ S, OnSEC S q) :
    CHRInv r path (u + 1) ∨ centralHalfEntry r path (u + 1) ∨ CHRReady r path u := by
  by_cases hfresh : ∃ i, (r.state u).phase i = .idle ∧ r.ev u = .look i
  · obtain ⟨i, hidle, hev⟩ := hfresh
    by_cases hg : (∃ y ∈ cfgAt r u, ¬ IsCoRadialPt (cfgAt r u) y ∧ InInt3 (cfgAt r u) y) ∨
        ∃ y ∈ cfgAt r u, ClosestCoRadial (cfgAt r u) y ∧ ¬ InSED3 (cfgAt r u) y
    · exact (chr_core_out hn laws hD'
        (chr_core_look hn laws hD hI regular_onSEC hidle hev hg) regular_onSEC).imp_right Or.inl
    · exact Or.inr (Or.inr (chr_ready_of laws hI (fun h => hg (Or.inl h))
        (fun h => hg (Or.inr h))))
  · exact (chr_core_out hn laws hD' (chr_core_move laws hD hI
      fun j h => hfresh ⟨j, h.2, h.1⟩) regular_onSEC).imp_right Or.inl

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
