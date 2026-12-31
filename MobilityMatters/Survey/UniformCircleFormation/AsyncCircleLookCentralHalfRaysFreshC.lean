module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChrfcCrossZero

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk ray clause, a fresh case-C Look keeps the ray clause

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 (halfDiskMoves, AsyncCircleAlgorithm.lean)
and Lemmas 5.3.4–5.3.6, pp. 59–63. Run-free geometry piece of task #2455
(`centralHalf_step_rays`, AsyncCircleLookCentralHalfInvStepRays.lean).

Proof outline. The turning robot `x k` is on the principal line; its target `d` is strictly on
the side `w` (`w = v`, or `w = -v` when all robots are on the line), where no robot stands. A
point `q ≠ x k` of the chord is strictly on that side. A path `p j` meeting the ray of `q`:
a still robot, a radial transfer (class 3) or a case-B transfer (class 4) stays in the closed
other side; a class-2 path would cross the line at a point on an anchor ray, and the ray clause
then makes `x j` co-radial with that anchor; a class-5 turn on the ray of `x k` contradicts
`ClosestIn`, and one on the opposite ray has a chord with negative inner product against
`x k - o`, while the chord of `x k` has positive inner product.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6, Half-disk ray clause | `centralHalf_rays_fresh_caseC` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Thin application of the shared `ucf_cross_zero_right` (Shared/ChrfcCrossZero.lean). -/
private theorem chrfc_cross_zero (v : P) : cross v 0 = 0 := ucf_cross_zero_right v

/-- Two vectors on one ray have inner products of the same sign with a fixed vector. -/
private theorem chrfc_inner_of_sameRay {z u w : P} (h : SameRay ℝ u w) (hu : u ≠ 0) (hw : w ≠ 0)
    (hpos : 0 < @inner ℝ P _ z u) : 0 < @inner ℝ P _ z w := by
  obtain ⟨r1, r2, h1, h2, he⟩ := h.exists_pos hu hw
  have hc := congrArg (fun t => @inner ℝ P _ z t) he
  simp only [real_inner_smul_right] at hc
  have : 0 < r2 * @inner ℝ P _ z w := hc ▸ mul_pos h1 hpos
  exact pos_of_mul_pos_right this h2.le

/-- Two vectors on one ray have cross products of the same sign with a fixed vector. -/
private theorem chrfc_cross_of_sameRay {z u w : P} (h : SameRay ℝ u w) (hu : u ≠ 0) (hw : w ≠ 0)
    (hpos : 0 < cross z u) : 0 < cross z w := by
  obtain ⟨r1, r2, h1, h2, he⟩ := h.exists_pos hu hw
  have hc := congrArg (cross z) he
  rw [ch4_cross_smul_right, ch4_cross_smul_right] at hc
  have : 0 < r2 * cross z w := hc ▸ mul_pos h1 hpos
  exact pos_of_mul_pos_right this h2.le

/-- A segment with both ends in a closed half-plane through `o` stays in it. -/
private theorem chrfc_cross_closed {w o x d q : P} (hx : cross w (x - o) ≤ 0)
    (hd : cross w (d - o) ≤ 0) (hq : q ∈ segment ℝ x d) : cross w (q - o) ≤ 0 := by
  obtain ⟨t, ht₀, ht₁, ht⟩ := ch4_seg_combo (o := o) hq
  rw [ht, chg_cross_add, ch4_cross_smul_right, ch4_cross_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht₁) hx)
    (mul_nonpos_of_nonneg_of_nonpos ht₀ hd)

/-- A segment from the closed half-plane to its open complement meets the boundary line. -/
private theorem chrfc_hits_line {w o x d q : P} (hx : cross w (x - o) ≤ 0)
    (hq : q ∈ segment ℝ x d) (hqpos : 0 < cross w (q - o)) :
    ∃ r ∈ segment ℝ x d, cross w (r - o) = 0 := by
  have hd : 0 < cross w (d - o) := by
    by_contra! hd
    exact (not_lt_of_ge (chrfc_cross_closed hx hd hq)) hqpos
  have hden : 0 < cross w (d - o) - cross w (x - o) := sub_pos.mpr (hx.trans_lt hd)
  set t := -cross w (x - o) / (cross w (d - o) - cross w (x - o)) with htdef
  have ht₀ : 0 ≤ t := div_nonneg (neg_nonneg.mpr hx) hden.le
  have ht₁ : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have hmem : (1 - t) • x + t • d ∈ segment ℝ x d :=
    ⟨1 - t, t, sub_nonneg.mpr ht₁, ht₀, by ring, rfl⟩
  refine ⟨(1 - t) • x + t • d, hmem, ?_⟩
  obtain ⟨s, _, _, hs⟩ := ch4_seg_combo (o := o) hmem
  have hcomb : (1 - t) • x + t • d - o = (1 - t) • (x - o) + t • (d - o) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [hcomb, chg_cross_add, ch4_cross_smul_right, ch4_cross_smul_right]
  have ht : t * (cross w (d - o) - cross w (x - o)) = -cross w (x - o) :=
    div_mul_cancel₀ _ hden.ne'
  linear_combination ht

/-- Ray clause for a fresh Half-disk Look in case C (both principal rays meet `SED/3`): the
closest robot of a principal ray turns sixty degrees to `SEC/3` into the empty side (either side
when all robots are collinear). Every point of the new segment lies on the ray of `x k`, or on a
ray that no other path meets. -/
theorem centralHalf_rays_fresh_caseC {n : ℕ} (hn : 5 ≤ n) {S : Finset P} {x : Fin n → P} {p : Fin n → Set P} {a b : Fin n}
    (hS : S = Finset.univ.image x) (hH : IsHalfDisk S) (hC : ¬ IsCentral S)
    (hR : 0 < radius S) (h3 : ∃ k, InSED3 S (x k))
    (havoid : ∀ i q, q ∈ p i → q ≠ center S) (hmem : ∀ i, x i ∈ p i)
    (hseg : ∀ i, ∃ d, p i = segment ℝ (x i) d) (hD : ∀ i j, i ≠ j → Disjoint (p i) (p j))
    (hab : let o := center S;
      Antipodal S (x a) (x b) ∧ p a = {x a} ∧ p b = {x b} ∧
        (∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j,
          SameRay ℝ (q - o) (q' - o) →
            (SameRay ℝ (x i - o) (q - o) ∨
              ∃ e, CentralHalfCaseBCore S x p (x a - o) i e ∧ q = antiFoot S e) ∧
            (SameRay ℝ (x j - o) (q' - o) ∨
              ∃ e, CentralHalfCaseBCore S x p (x a - o) j e ∧ q' = antiFoot S e)) ∧
        ∀ i, p i = {x i} ∨
          (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ p i ⊆ {q | InSED3 S q}) ∨
          (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
            p i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
            ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
          (∃ e, CentralHalfCaseBCore S x p (x a - o) i e) ∨
          (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
            (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
            ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
                ¬ SameRay ℝ (x k - o) (x i - o)) ∨
              ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
                ∀ q ∈ p k, cross (x a - o) (q - o) = 0) ∧
            ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ p i ⊆ segment ℝ (x i) y ∧
            ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
              ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
                ∃ k, cross w (x k - o) < 0) ∧
              (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
              ∀ j, 0 < cross w (x j - o) → ∀ q ∈ p j, theta S (antipode S (x i)) q ≤ Real.pi / 3))
    (k : Fin n) (hk : p k = {x k}) {v : P} (hv : IsPrincipalDir S v) (hnA : ¬ HalfCaseA S v) (hnB : ¬ HalfCaseB S v)
    {d : P} (hd : d ∈ halfDiskMoves S v (x k)) :
    ∀ q ∈ segment ℝ (x k) d, q ≠ center S ∧
      (SameRay ℝ (x k - center S) (q - center S) ∨
        (q = d ∧ ∃ e ∈ S, OnSEC S e ∧ cross (x a - center S) (e - center S) = 0 ∧
          cross (x a - center S) (x k - center S) ≠ 0 ∧ d = antiFoot S e ∧
          ∀ j, j ≠ k → x j ≠ e → theta S e (x k) ≤ theta S e (x j) ∧
            (theta S e (x j) = theta S e (x k) →
              dist (x k) (center S) ≤ dist (x j) (center S))) ∨
        ∀ j, j ≠ k → ∀ q' ∈ p j, ¬ SameRay ℝ (q - center S) (q' - center S)) := by
  classical
  have hxS (j : Fin n) : x j ∈ S := by
    rw [hS]
    exact Finset.mem_image_of_mem x (Finset.mem_univ j)
  dsimp only at hab
  obtain ⟨hanti, hpa, hpb, hrays, hpaths⟩ := hab
  set o := center S with ho
  have hne (j : Fin n) : x j - o ≠ 0 :=
    sub_ne_zero.mpr (havoid j (x j) (hmem j))
  have hdistinct {j l : Fin n} (hjl : j ≠ l) : x j ≠ x l := by
    intro he
    have hl : x j ∈ p l := by
      rw [he]
      exact hmem l
    exact Set.disjoint_left.mp (hD j l hjl) (hmem j) hl
  have hv0 : v ≠ 0 := hv.1
  have hvle (j : Fin n) : cross v (x j - o) ≤ 0 := hv.2 (x j) (hxS j)
  -- The anchors span the principal line.
  have hab' : x a - o = -(x b - o) := hanti.2.2
  have hva0 : cross v (x a - o) = 0 := by
    have h1 := hvle a
    have h2 := hvle b
    have h3 : cross v (x a - o) = -cross v (x b - o) := by
      rw [hab', ch4_cross_neg_right]
    linarith
  obtain ⟨ta, hta⟩ := ch4_parallel hv0 hva0
  have hta0 : ta ≠ 0 := by
    rintro rfl
    exact hne a (by rw [hta, zero_smul])
  have hcross_a (z : P) : cross (x a - o) z = ta * cross v z := by
    rw [hta, ch4_cross_smul_left]
  -- Unfold case C of procedure Half-disk.
  simp only [halfDiskMoves, hnA, hnB, ↓reduceIte] at hd
  obtain ⟨σ, _, hcl, hturn, hside⟩ := hd
  have hθ : InnerProductGeometry.angle (x k - o) (d - o) = Real.pi / 3 := hturn.2
  have hkray := (Finset.mem_filter.mp hcl.1).2
  have hlinek : cross v (x k - o) = 0 := hkray.1
  have hiray : 0 < σ * dot v (x k - o) := hkray.2
  -- The target side `w`: strictly holds `d`, and no robot stands strictly on it.
  obtain ⟨c, hwd, hwle⟩ : ∃ c : ℝ, 0 < c * cross v (d - o) ∧
      ∀ j, c * cross v (x j - o) ≤ 0 := by
    rcases hside with h | ⟨h, hall⟩
    · exact ⟨1, by rw [one_mul]; exact h, fun j => by rw [one_mul]; exact hvle j⟩
    · refine ⟨-1, by linarith, fun j => ?_⟩
      have := hall (x j) (hxS j)
      linarith
  set w : P := c • v with hw
  have hwv (z : P) : cross w z = c * cross v z := ch4_cross_smul_left v z c
  have hwd' : 0 < cross w (d - o) := by rw [hwv]; exact hwd
  have hwle' (j : Fin n) : cross w (x j - o) ≤ 0 := by rw [hwv]; exact hwle j
  have hwleS : ∀ z ∈ S, cross w (z - o) ≤ 0 := by
    intro z hz
    rw [hS] at hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    exact hwle' j
  have hfoot : ∀ z ∈ S, cross w (antiFoot S z - o) ≤ 0 := by
    intro z hz
    have hf : antiFoot S z - o = (radius S / 3 / dist z o) • (z - o) := by
      rw [ho]
      dsimp [antiFoot]
      abel
    have hc : 0 ≤ radius S / 3 / dist z o := by
      have := dist_nonneg (x := z) (y := o)
      positivity
    rw [hf, ch4_cross_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hc (hwleS z hz)
  have hwk : cross w (x k - o) = 0 := by rw [hwv, hlinek, mul_zero]
  intro q hq
  by_cases hqk : q = x k
  · subst hqk
    exact ⟨sub_ne_zero.mp (hne k), Or.inl (SameRay.refl _)⟩
  obtain ⟨t, ht0, _, ht⟩ := ch4_seg_combo (o := o) hq
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with h | h
    · exfalso
      apply hqk
      rw [← h, sub_zero, one_smul, zero_smul, add_zero] at ht
      exact sub_left_injective ht
    · exact h
  have hqpos : 0 < cross w (q - o) := by
    rw [ht, chg_cross_add, ch4_cross_smul_right, ch4_cross_smul_right, hwk, mul_zero,
      zero_add]
    exact mul_pos htpos hwd'
  have hqo' : q - o ≠ 0 := by
    intro h
    rw [h, chrfc_cross_zero] at hqpos
    exact lt_irrefl _ hqpos
  refine ⟨sub_ne_zero.mp hqo', Or.inr (Or.inr ?_)⟩
  have hiq := ch4_turn_seg_inner (hne k) hθ hq
  intro j hjk q' hq'j hsr
  have hq'o : q' - o ≠ 0 := sub_ne_zero.mpr (havoid j q' hq'j)
  have hq'pos : 0 < cross w (q' - o) := chrfc_cross_of_sameRay hsr hqo' hq'o hqpos
  have hkq' := chrfc_inner_of_sameRay hsr hqo' hq'o hiq
  by_cases hsingle : p j = {x j}
  · rw [hsingle, Set.mem_singleton_iff] at hq'j
    subst hq'j
    exact (not_lt_of_ge (hwle' j)) hq'pos
  have hja : j ≠ a := by
    intro he
    subst j
    exact hsingle hpa
  have hjb : j ≠ b := by
    intro he
    subst j
    exact hsingle hpb
  rcases hpaths j with h | ⟨hco, _, _⟩ | ⟨_, _, hsub, _⟩ | ⟨e, he⟩ |
    ⟨hl, _, hclosest, _, y, _, hθy, hsub, _⟩
  · exact hsingle h
  · -- Class 2: the path would cross the principal line on an anchor ray.
    obtain ⟨dj, hdj⟩ := hseg j
    have hq'' : q' ∈ segment ℝ (x j) dj := hdj ▸ hq'j
    obtain ⟨r, hr, hr0⟩ := chrfc_hits_line (hwle' j) hq'' hq'pos
    have hrp : r ∈ p j := hdj ▸ hr
    have hro : r - o ≠ 0 := sub_ne_zero.mpr (havoid j r hrp)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hwd
      exact lt_irrefl _ hwd
    have hrv : cross (x a - o) (r - o) = 0 := by
      rw [hwv] at hr0
      rw [hcross_a, (mul_eq_zero.mp hr0).resolve_left hc0, mul_zero]
    obtain ⟨s, hs⟩ := ch4_parallel (hne a) hrv
    have key : ∀ l, j ≠ l → ∀ s' : ℝ, 0 < s' → r - o = s' • (x l - o) → False := by
      intro l hjl s' hs' hrs
      have hsr' : SameRay ℝ (r - o) (x l - o) := by
        rw [hrs]
        exact ch4_sameRay_smul _ hs'
      obtain ⟨h1, _⟩ := hrays j l hjl r hrp (x l) (hmem l) hsr'
      rcases h1 with h1 | ⟨e, he, -⟩
      · apply hco
        refine ⟨x l, hxS l, hdistinct hjl, ?_⟩
        exact h1.trans hsr' (fun h => absurd h hro)
      · have hle := chrfc_cross_closed (hwle' j) (hfoot e he.1) (he.2.2.2.2.1 hq'j)
        exact (not_lt_of_ge hle) hq'pos
    rcases lt_trichotomy s 0 with hsn | hs0 | hsp
    · refine key b hjb (-s) (neg_pos.mpr hsn) ?_
      rw [hs, hab', smul_neg, neg_smul]
    · exact hro (by rw [hs, hs0, zero_smul])
    · exact key a hja s hsp hs
  · -- Class 3: a radial transfer stays in the closed other side.
    have hle := chrfc_cross_closed (hwle' j) (hfoot (x j) (hxS j)) (hsub hq'j)
    exact (not_lt_of_ge hle) hq'pos
  · -- Class 4: a case-B transfer stays in the closed other side.
    have hle := chrfc_cross_closed (hwle' j) (hfoot e he.1) (he.2.2.2.2.1 hq'j)
    exact (not_lt_of_ge hle) hq'pos
  · -- Class 5: a pending turn on the principal line.
    have hlj : cross v (x j - o) = 0 := by
      rw [hcross_a] at hl
      exact (mul_eq_zero.mp hl).resolve_left hta0
    obtain ⟨tk, htk⟩ := ch4_parallel hv0 hlinek
    have hkj : cross (x k - o) (x j - o) = 0 := by
      rw [htk, ch4_cross_smul_left, hlj, mul_zero]
    obtain ⟨s, hs⟩ := ch4_parallel (hne k) hkj
    by_cases hsp : 0 < s
    · have hjray : x j ∈ rayPts S v σ := by
        unfold rayPts
        refine Finset.mem_filter.mpr ⟨hxS j, hlj, ?_⟩
        rw [← ho, hs, ch4_dot_smul_right]
        calc
          0 < s * (σ * dot v (x k - o)) := mul_pos hsp hiray
          _ = σ * (s * dot v (x k - o)) := by ring
      have hsame : SameRay ℝ (x k - o) (x j - o) := by
        rw [hs]
        exact (ch4_sameRay_smul (x k - o) hsp).symm
      exact (not_lt_of_ge (hcl.2 (x j) hjray)) (hclosest k hjk.symm hsame)
    · have hθj : InnerProductGeometry.angle (x j - o) (y - o) = Real.pi / 3 := hθy
      have hjq := ch4_turn_seg_inner (hne j) hθj (hsub hq'j)
      rw [hs, real_inner_smul_left] at hjq
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hsp) hkq'.le)) hjq

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
