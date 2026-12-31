module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers04

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix, a safe fresh Look (case-C turn is safe)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemma 5.3.6, p. 62.
The invariant describes the pending paths from the earlier phases (Lemmas 5.3.4–5.3.5).
Piece of task #2416 (`centralHalf_inv_safe_core`), one case of `halfDiskMoves`.

| Source | Lean name | Status |
| --- | --- | --- |
| Procedure Half-disk, case C, and Lemma 5.3.6, collision freedom | `centralHalf_safe_caseC` | PROVED (CONDITIONAL: prefix invariant and current path laws) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Alias of `ch4_cross_smul_left`, kept for `AsyncCircleLookCentralHalfInvSafe`. -/
theorem chsc_cross_left (u z : P) (t : ℝ) : cross (t • u) z = t * cross u z :=
  ch4_cross_smul_left u z t

/-- Negating the first argument negates the signed cross product: `cross (-u) z = -cross u z`, the `t = -1` case of `ch4_cross_smul_left`. Used in `centralHalf_safe_caseC` to switch the half-plane normal from `v` to `-v`. -/
theorem chsc_cross_neg_left (u z : P) : cross (-u) z = -cross u z := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul] using ch4_cross_smul_left u z (-1)

/-- Alias of `ch4_dot_smul_right`, kept for `AsyncCircleLookCentralHalfInvSafe`. -/
theorem chsc_dot_right (u z : P) (t : ℝ) : dot u (t • z) = t * dot u z :=
  ch4_dot_smul_right u z t

/-- Alias of `ch4_parallel`, kept for `AsyncCircleLookCentralHalfInvSafe`. -/
theorem chsc_parallel {u z : P} (hu : u ≠ 0) (hz : cross u z = 0) :
    ∃ t : ℝ, z = t • u :=
  ch4_parallel hu hz

theorem chsc_sameRay_pos {u z : P} {t : ℝ} (hu : u ≠ 0) (ht : 0 < t)
    (hz : z = t • u) : SameRay ℝ u z := by
  let d : P := (1 + t) • u
  have hdt : 0 < 1 + t := by linarith
  have hmem (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 + t) :
      a • u ∈ segment ℝ 0 d := by
    rw [segment_eq_image']
    refine ⟨a / (1 + t), ⟨div_nonneg ha hdt.le, (div_le_iff₀ hdt).2 ?_⟩, ?_⟩
    · simpa only [one_mul] using ha'
    · simp only [d, sub_zero, zero_add, smul_smul, div_mul_cancel₀ _ hdt.ne']
  have hu' : u ∈ segment ℝ 0 d := by
    simpa only [one_smul] using hmem 1 zero_le_one (by linarith)
  have hz' : z ∈ segment ℝ 0 d := by
    rw [hz]
    exact hmem t ht.le (by linarith)
  simpa only [sub_zero] using chg_sameRay hu' hz' hu

theorem chsc_segment_combo {o x d q : P} {t : ℝ} (ht : q - x = t • (d - x)) :
    q - o = (1 - t) • (x - o) + t • (d - o) := by
  rw [eq_add_of_sub_eq ht]
  module

theorem chsc_cross_affine {w o x d q : P} {t : ℝ} (ht : q - x = t • (d - x)) :
    cross w (q - o) = (1 - t) * cross w (x - o) + t * cross w (d - o) := by
  rw [chsc_segment_combo ht, chg_cross_add, ch4_cross_smul_right, ch4_cross_smul_right]

theorem chsc_cross_closed {w o x d q : P} (hx : cross w (x - o) ≤ 0)
    (hd : cross w (d - o) ≤ 0) (hq : q ∈ segment ℝ x d) : cross w (q - o) ≤ 0 := by
  obtain ⟨t, ht₀, ht₁, ht⟩ := chg_seg_param hq
  rw [chsc_cross_affine ht]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht₁) hx)
    (mul_nonpos_of_nonneg_of_nonpos ht₀ hd)

theorem chsc_hits_line {w o x d q : P} (hx : cross w (x - o) ≤ 0)
    (hq : q ∈ segment ℝ x d) (hqpos : 0 < cross w (q - o)) :
    ∃ p ∈ segment ℝ x d, cross w (p - o) = 0 := by
  have hd : 0 < cross w (d - o) := by
    by_contra! hd
    exact (not_lt_of_ge (chsc_cross_closed hx hd hq)) hqpos
  let t := -cross w (x - o) / (cross w (d - o) - cross w (x - o))
  have hden : 0 < cross w (d - o) - cross w (x - o) := sub_pos.mpr (hx.trans_lt hd)
  have ht₀ : 0 ≤ t := div_nonneg (neg_nonneg.mpr hx) hden.le
  have ht₁ : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  refine ⟨x + t • (d - x), ?_, ?_⟩
  · rw [segment_eq_image']
    exact ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  · have hp : x + t • (d - x) - x = t • (d - x) := by abel
    rw [chsc_cross_affine hp]
    have ht : t * (cross w (d - o) - cross w (x - o)) = -cross w (x - o) :=
      div_mul_cancel₀ _ hden.ne'
    calc
      (1 - t) * cross w (x - o) + t * cross w (d - o) =
          cross w (x - o) + t * (cross w (d - o) - cross w (x - o)) := by ring
      _ = 0 := by rw [ht, add_neg_cancel]

/-- Alias of `ch4_turn_inner`, kept for `AsyncCircleLookCentralHalfInvSafe`. -/
theorem chsc_turn_inner {u z : P}
    (h : InnerProductGeometry.angle u z = Real.pi / 3) : 0 < inner ℝ u z :=
  ch4_turn_inner h

/-- A fresh case-C turn (both principal rays meet `SED/3`; `x i` closest on its ray turns sixty degrees to `y` on `SEC/3`, into the empty side, or into either side when all robots are on the line) meets no other path. -/
theorem centralHalf_safe_caseC {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ)
    (hmem : ∀ j, r.posAt s j ∈ path s j)
    (hseg : ∀ j, ∃ d, path s j = segment ℝ (r.posAt s j) d)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInvCore r path start s)
    {v : P} (hv : IsPrincipalDir (cfgAt r s) v) {i : Fin n}
    (hnA : ¬ HalfCaseA (cfgAt r s) v) (hnB : ¬ HalfCaseB (cfgAt r s) v) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hcl : ClosestIn (cfgAt r s) (rayPts (cfgAt r s) v σ) (r.posAt s i))
    {y : P} (hy : y ∈ turnPts (cfgAt r s) (r.posAt s i) (Real.pi / 3))
    (hside : 0 < cross v (y - center (cfgAt r s)) ∨
      (cross v (y - center (cfgAt r s)) < 0 ∧ ∀ z ∈ cfgAt r s, 0 ≤ cross v (z - center (cfgAt r s)))) :
    ∀ j, j ≠ i → Disjoint (segment ℝ (r.posAt s i) y) (path s j) := by
  classical
  let S := cfgAt r s
  let x := r.posAt s
  let o := center S
  rcases hinv with ⟨_, _, _, _, _, _, _, hne, a, b, hab, ha, hb, hray, hpaths⟩
  let u := x a - o
  have hxmem (k : Fin n) : x k ∈ S := by
    change r.posAt s k ∈ cfgAt r s
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hxne (k : Fin n) : x k ≠ o := hne k _ (hmem k)
  have hu : u ≠ 0 := sub_ne_zero.mpr (hxne a)
  have hxb : x b - o = -u := by
    change x b - o = -(x a - o)
    have hh : x a - o = -(x b - o) := hab.2.2
    rw [hh, neg_neg]
  have huv : cross u v = 0 := by
    have hap : cross v u ≤ 0 := hv.2 _ (hxmem a)
    have hbp : cross v (x b - o) ≤ 0 := hv.2 _ (hxmem b)
    rw [hxb, ch4_cross_neg_right] at hbp
    have hswap : cross u v = -cross v u := by
      simp only [cross]
      ring
    rw [hswap]
    linarith
  obtain ⟨c, hc⟩ := ch4_parallel hu huv
  have hc₀ : c ≠ 0 := fun he => hv.1 (by simp [hc, he])
  have hlineV (z : P) : cross v (z - o) = 0 ↔ cross u (z - o) = 0 := by
    rw [hc, ch4_cross_smul_left, mul_eq_zero]
    simp [hc₀]
  obtain ⟨w, hw, hwS, hwy⟩ :
      ∃ w : P, (w = v ∨ w = -v) ∧
        (∀ z ∈ S, cross w (z - o) ≤ 0) ∧ 0 < cross w (y - o) := by
    rcases hside with hp | ⟨hp, hs⟩
    · exact ⟨v, Or.inl rfl, hv.2, hp⟩
    · refine ⟨-v, Or.inr rfl, ?_, ?_⟩
      · intro z hz
        rw [chsc_cross_neg_left]
        exact neg_nonpos.mpr (hs z hz)
      · rw [chsc_cross_neg_left]
        exact neg_pos.mpr hp
  have hlineW (z : P) : cross w (z - o) = 0 ↔ cross u (z - o) = 0 := by
    rcases hw with he | he
    · simpa only [he] using hlineV z
    · rw [he, chsc_cross_neg_left, neg_eq_zero]
      exact hlineV z
  have hiRay : x i ∈ S ∧ cross v (x i - o) = 0 ∧ 0 < σ * dot v (x i - o) := by
    simpa only [rayPts, Finset.mem_filter] using hcl.1
  have hiLine : cross u (x i - o) = 0 := (hlineV _).mp hiRay.2.1
  have hiw : cross w (x i - o) = 0 := (hlineW _).mpr hiLine
  have hanchor (p : P) (hp : cross u (p - o) = 0) (hp₀ : p ≠ o) :
      ∃ k : Fin n, (k = a ∨ k = b) ∧ SameRay ℝ (p - o) (x k - o) := by
    obtain ⟨t, ht⟩ := ch4_parallel hu hp
    have ht₀ : t ≠ 0 := by
      intro he
      exact (sub_ne_zero.mpr hp₀) (by simpa only [he, zero_smul] using ht)
    rcases lt_or_gt_of_ne ht₀ with hneg | hpos
    · refine ⟨b, Or.inr rfl,
        (chsc_sameRay_pos (sub_ne_zero.mpr (hxne b)) (neg_pos.mpr hneg) ?_).symm⟩
      rw [ht, hxb]
      simp
    · exact ⟨a, Or.inl rfl, (chsc_sameRay_pos hu hpos ht).symm⟩
  have hfoot (z : P) (hz : cross u (z - o) = 0) :
      cross w (antiFoot S z - o) = 0 := by
    have he : antiFoot S z - o = (radius S / 3 / dist z o) • (z - o) := by
      dsimp [antiFoot, o]
      abel
    rw [he, ch4_cross_smul_right, (hlineW _).mpr hz, mul_zero]
  have hbclosed {j : Fin n} {e q : P} (he : CentralHalfCaseBCore S x (path s) u j e)
      (hq : q ∈ path s j) : cross w (q - o) ≤ 0 := by
    rcases he with ⟨_, _, hel, _, hep, _⟩
    exact chsc_cross_closed (hwS _ (hxmem j)) (hfoot e hel).le (hep hq)
  intro j hji
  apply Set.disjoint_left.mpr
  intro q hq hqj
  have hqi : q ≠ x i := by
    intro he
    exact (Set.disjoint_left.mp (hD i j hji.symm)) (hmem i) (by simpa only [he] using hqj)
  obtain ⟨t, ht₀, ht₁, ht⟩ := chg_seg_param hq
  have htpos : 0 < t := by
    apply lt_of_le_of_ne ht₀
    intro he
    rw [← he, zero_smul, sub_eq_zero] at ht
    exact hqi ht
  have hqpos : 0 < cross w (q - o) := by
    rw [chsc_cross_affine ht, hiw, mul_zero, zero_add]
    exact mul_pos htpos hwy
  rcases hpaths j with hsingle | ⟨hnc, _, _⟩ | ⟨hjl, _, hjp, _⟩ | ⟨e, he⟩ | hjturn
  · have he : q = x j := by
      simpa only [hsingle, Set.mem_singleton_iff] using hqj
    exact (not_lt_of_ge (hwS _ (hxmem j))) (by simpa only [he] using hqpos)
  · -- The path reaches the principal line before it can enter the empty side.
    obtain ⟨d, hd⟩ := hseg j
    have hqd : q ∈ segment ℝ (x j) d := by simpa only [hd] using hqj
    obtain ⟨p, hpd, hpl⟩ := chsc_hits_line (hwS _ (hxmem j)) hqd hqpos
    have hpj : p ∈ path s j := by rwa [hd]
    have hp₀ : p ≠ o := hne j p hpj
    obtain ⟨k, hk, hpk⟩ := hanchor p ((hlineW _).mp hpl) hp₀
    have hkpath : path s k = {x k} := by
      rcases hk with rfl | rfl
      · exact ha
      · exact hb
    have hjk : j ≠ k := by
      intro he
      have heq : q = x k := by
        have hqk : q ∈ path s k := by simpa only [he] using hqj
        simpa only [hkpath, Set.mem_singleton_iff] using hqk
      exact (not_lt_of_ge (hwS _ (hxmem k))) (by simpa only [heq] using hqpos)
    rcases (hray j k hjk p hpj (x k) (hmem k) hpk).1 with hxp | ⟨e, he, _⟩
    · have hxjk : x j ≠ x k := by
        intro he
        have hj' : x j ∈ path s k := by
          rw [he]
          exact hmem k
        exact (Set.disjoint_left.mp (hD j k hjk)) (hmem j) hj'
      have hpne : p - o ≠ 0 := sub_ne_zero.mpr hp₀
      exact hnc ⟨x k, hxmem k, hxjk, hxp.trans hpk (fun hz => (hpne hz).elim)⟩
    · exact (not_lt_of_ge (hbclosed he hqj)) hqpos
  · exact (not_lt_of_ge (chsc_cross_closed (hwS _ (hxmem j))
      (hfoot _ hjl).le (hjp hqj))) hqpos
  · exact (not_lt_of_ge (hbclosed he hqj)) hqpos
  · rcases hjturn with ⟨hjl, _, hjcl, _, d, _, hdangle, hdp, _⟩
    obtain ⟨a', ha'⟩ := ch4_parallel hu hiLine
    have hijl : cross (x i - o) (x j - o) = 0 := by
      rw [ha', ch4_cross_smul_left, hjl, mul_zero]
    have hi₀ : x i - o ≠ 0 := sub_ne_zero.mpr (hxne i)
    obtain ⟨b', hb'⟩ := ch4_parallel hi₀ hijl
    have hb₀ : b' ≠ 0 := by
      intro he
      exact (sub_ne_zero.mpr (hxne j)) (by simpa only [he, zero_smul] using hb')
    rcases lt_or_gt_of_ne hb₀ with hbneg | hbpos
    · -- The two turns stay on opposite sides of the perpendicular through the centre.
      have hself : 0 ≤ inner ℝ (x i - o) (x i - o) := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_nonneg _
      have hyangle : InnerProductGeometry.angle (x i - o) (y - o) = Real.pi / 3 := hy.2
      have hqinner : 0 < inner ℝ (x i - o) (q - o) := by
        simp only [chsc_segment_combo ht, inner_add_right, real_inner_smul_right]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) hself)
          (mul_pos htpos (ch4_turn_inner hyangle))
      have hjinner : inner ℝ (x i - o) (x j - o) ≤ 0 := by
        rw [hb', real_inner_smul_right]
        exact mul_nonpos_of_nonpos_of_nonneg hbneg.le hself
      have hdinner : inner ℝ (x i - o) (d - o) < 0 := by
        have hp : 0 < inner ℝ (x j - o) (d - o) := ch4_turn_inner hdangle
        rw [hb', real_inner_smul_left] at hp
        exact ((mul_pos_iff.mp hp).resolve_left (fun he => (not_lt_of_ge hbneg.le) he.1)).2
      obtain ⟨l, hl₀, hl₁, hl⟩ := chg_seg_param (hdp hqj)
      have hqclosed : inner ℝ (x i - o) (q - o) ≤ 0 := by
        simp only [chsc_segment_combo hl, inner_add_right, real_inner_smul_right]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl₁) hjinner)
          (mul_nonpos_of_nonneg_of_nonpos hl₀ hdinner.le)
      exact (not_lt_of_ge hqclosed) hqinner
    · -- Strict closestness of the pending turn excludes a second closest robot on its ray.
      have hjray : x j ∈ rayPts S v σ := by
        rw [rayPts, Finset.mem_filter]
        refine ⟨hxmem j, (hlineV _).mpr hjl, ?_⟩
        change 0 < σ * dot v (x j - o)
        rw [hb', ch4_dot_smul_right, mul_left_comm σ b']
        exact mul_pos hbpos hiRay.2.2
      exact (not_lt_of_ge (hcl.2 _ hjray))
        (hjcl i hji.symm (chsc_sameRay_pos hi₀ hbpos hb'))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
