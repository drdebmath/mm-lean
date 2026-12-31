module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggardAnchor
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixPairEdges
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixPairAdj
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixPairUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixEdgeDir

@[expose] public section

/-!
# Uniform circle formation in ASYNC, n = 6 companion continuum: constant ratio of the moved levels

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54 and Lemma 5.2.31 pp. 54-55
(lines `l`, `l'` parallel; intercept theorem `|xa| = λ |xb|`). Subtask of #1185 (G1, handoff
outline (i) pairing uniqueness and (ii) homothety of the supporting hexagons).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.30/5.2.31: `|qa| = λ |qb|` with one `λ > 0` for every companion completion | `sixFamily_ratio` | PROVED (using the proved subtask lemmas `sixPair_edges`, `sixPair_adj`, `sixPair_unique`, `sixDir_edge`, tasks 1247-1250) |
| still points of a marked pair are `sixAdj` in `S` (rays are scaled by positive factors) | `sfrat_adj` | PROVED |

Proof. Fix one companion completion `T0`; its still points pair as `{s1, s2}`, `{s3, s4}` on two
marked edges (`sixPair_edges`), and each pair is consecutive around `c = center S` (`sixPair_adj`,
transported to `S` by `sfrat_adj`). In any other companion completion `T` the still points pair
consecutively too, so the pairing is the same (`sixPair_unique`, the movers' ray `a` being the
fifth point). The movers' edge of `T` is then parallel to the fixed vector
`D = sixDir (s2 - s1) (s4 - s3)` (`sixDir_edge`; this replaces the paper's homothety: the third
marked edge of a regular hexagon has the direction fixed by the other two). With
`qa = c + ta (a - c)`, `qb = c + tb (b - c)`, `cross D (qb - qa) = 0` gives
`ta cross D (a - c) = tb cross D (b - c)`; both crosses are non-zero since `c, qa, qb` are not
collinear (`sixPair_adj` on the movers' pair), so `|qa| / |qb|` is the constant
`|cross D (b - c) / cross D (a - c)| |a - c| / |b - c|` (intercept theorem). The hypotheses
`hC`, `h4`, `hjob` give `M ⊆ S`, `center S ∉ S`, not Half-disk; `hinf` is not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Scaling either argument of `cross` by a real `k` scales the cross product by `k`: `cross u (k • w) = k * cross u w` and `cross (k • u) w = k * cross u w`. -/
theorem sfrat_cr (k : ℝ) (u w : P) :
    cross u (k • w) = k * cross u w ∧ cross (k • u) w = k * cross u w := by
  constructor <;> simp [cross] <;> ring

/-- A plane vector whose coordinates `0` and `1` both vanish is the zero vector. -/
theorem sfrat_ext {v : P} (h0 : v.ofLp 0 = 0) (h1 : v.ofLp 1 = 0) : v = 0 := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A marked pair of still points seen from `c` is `sixAdj` in `S`: the points of `T` are the
points of `S` moved along their rays from `c` by positive factors. -/
theorem sfrat_adj {S T : Finset P} {g : P → P} {c s t : P} (hinj : Set.InjOn g S)
    (hTe : T = S.image g)
    (hk : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ g x - c = k • (x - c)) (hs : s ∈ S) (ht : t ∈ S)
    (hgs : g s = s) (hgt : g t = t)
    (h : cross (s - c) (t - c) ≠ 0 ∧ ∀ x ∈ T, x ≠ s → x ≠ t →
      ¬ (0 ≤ cross (s - c) (t - c) * cross (s - c) (x - c) ∧
        0 ≤ cross (s - c) (t - c) * cross (x - c) (t - c))) : sixAdj c S s t := by
  refine ⟨h.1, fun x hx hxs hxt hneg => ?_⟩
  obtain ⟨k, hk0, hkx⟩ := hk x hx
  have hgxs : g x ≠ s := fun e => hxs (hinj hx hs (e.trans hgs.symm))
  have hgxt : g x ≠ t := fun e => hxt (hinj hx ht (e.trans hgt.symm))
  have hgxT : g x ∈ T := by rw [hTe]; exact Finset.mem_image_of_mem g hx
  apply h.2 (g x) hgxT hgxs hgxt
  rw [hkx, (sfrat_cr k _ _).1, (sfrat_cr k _ _).2]
  constructor
  · rw [mul_left_comm]; exact mul_nonneg hk0.le hneg.1
  · rw [mul_left_comm]; exact mul_nonneg hk0.le hneg.2

/-- If both points `t1`, `t2` of a two-element pair lie in a set `E`, then every element of the finset `{t1, t2}` lies in `E`. -/
theorem sfrat_pair {t1 t2 s : P} {E : Set P} (h1 : t1 ∈ E) (h2 : t2 ∈ E)
    (hs : s ∈ ({t1, t2} : Finset P)) : s ∈ E := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> assumption

/-- The data of one companion completion: a supporting hexagon, the two still pairs on two marked
edges, the movers on the third, both still pairs `sixAdj` in `S`, the centre strictly inside. -/
theorem sfrat_key {S M T : Finset P} {a b : P} (h6 : S.card = 6) (hH : ¬ IsHalfDisk S)
    (hMS : M ⊆ S) (hab : a ≠ b) (hM : M = {a, b}) (hT : T ∈ sixCompanion S M) :
    ∃ (o : P) (ρ φ : ℝ) (p i j k : ℕ) (t1 t2 t3 t4 : P), IsMarkedSupporting T o ρ φ p ∧
      T.card = 6 ∧ i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      S \ M = {t1, t2, t3, t4} ∧ t1 ≠ t2 ∧ t3 ≠ t4 ∧
      t1 ∈ supEdge o ρ φ T.card (2 * i + p) ∧ t2 ∈ supEdge o ρ φ T.card (2 * i + p) ∧
      t3 ∈ supEdge o ρ φ T.card (2 * j + p) ∧ t4 ∈ supEdge o ρ φ T.card (2 * j + p) ∧
      (∀ q ∈ T \ (S \ M), q ∈ supEdge o ρ φ T.card (2 * k + p)) ∧
      sixAdj (center S) S t1 t2 ∧ sixAdj (center S) S t3 t4 ∧
      (∀ E : ℕ, inner ℝ (center S - o) (polyEdgesNormal φ T.card E) <
        ρ * Real.cos (Real.pi / T.card)) := by
  obtain ⟨o, ρ, φ, p, i, j, k, t1, t2, t3, t4, hms, hT6, hi, hj, hk, hij, hik, hjk, hSM, h12, h34,
    e1, e2, e3, e4, hq⟩ := sixPair_edges h6 hMS hab hM hT
  have hin := apf_inside (by omega) hH hT.1 hms
  obtain ⟨g, hinj, hTe, hfix, hkk⟩ := apf_mem hT.1
  have hmem : ∀ y, y ∈ S \ M → y ∈ S ∧ g y = y ∧ y ∈ T := by
    intro y hy
    obtain ⟨hyS, hyM⟩ := Finset.mem_sdiff.1 hy
    have hgy := hfix y hyS hyM
    have hgyT : g y ∈ T := by rw [hTe]; exact Finset.mem_image_of_mem g hyS
    rw [hgy] at hgyT
    exact ⟨hyS, hgy, hgyT⟩
  have m1 := hmem t1 (by rw [hSM]; simp)
  have m2 := hmem t2 (by rw [hSM]; simp)
  have m3 := hmem t3 (by rw [hSM]; simp)
  have m4 := hmem t4 (by rw [hSM]; simp)
  refine ⟨o, ρ, φ, p, i, j, k, t1, t2, t3, t4, hms, hT6, hi, hj, hk, hij, hik, hjk, hSM, h12, h34,
    e1, e2, e3, e4, hq, ?_, ?_, hin⟩
  · exact sfrat_adj hinj hTe hkk m1.1 m2.1 m1.2.1 m2.2.1
      (sixPair_adj hT6 hms hin m1.2.2 m2.2.2 h12 e1 e2)
  · exact sfrat_adj hinj hTe hkk m3.1 m4.1 m3.2.1 m4.2.1
      (sixPair_adj hT6 hms hin m3.2.2 m4.2.2 h34 e3 e4)

/-- n = 6, class 4, moving class `{a, b}`: there is one `λ > 0` such that in every companion
completion the moved point `qa` on the ray of `a` and the moved point `qb` on the ray of `b`
satisfy `|qa| = λ |qb|` (distances from the centre of `SED(S)`). Paper route: the four still
points pair consecutively around the centre in the same way for every completion, so two marked
edge lines are fixed, all supporting hexagons are homothetic about their intersection, the
movers' edge has a fixed direction, and the intercept theorem gives the constant ratio. -/
theorem sixFamily_ratio {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite)
    {a b : P} (hab : a ≠ b) (hM : M = {a, b}) :
    ∃ l : ℝ, 0 < l ∧ ∀ T ∈ sixCompanion S M, ∀ qa qb : P, T \ (S \ M) = {qa, qb} →
      qa ≠ center S → qb ≠ center S → OnRay (center S) a qa → OnRay (center S) b qb →
      dist qa (center S) = l * dist qb (center S) := by
  obtain ⟨hH, hMc⟩ := apf_job hjob
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hinjα := apf_alpha_inj h4 hSne
  have hMS : M ⊆ S := by
    rcases hMc with rfl | rfl
    · exact (apf_select hinjα h4).1
    · exact (apf_walker hSne hC hcen hinjα).1
  have haM : a ∈ M := by rw [hM]; simp
  have hbM : b ∈ M := by rw [hM]; simp
  have haS : a ∈ S := hMS haM
  have hbS : b ∈ S := hMS hbM
  have hray : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ¬ SameRay ℝ (y - center S) (z - center S) :=
    fun y hy z hz hyz hs => hC ⟨y, hy, z, hz, hyz, hs⟩
  have hM2 : M.card = 2 := by rw [hM]; exact Finset.card_pair hab
  have hc4 : (S \ M).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card hMS
    omega
  have ha0 : a - center S ≠ 0 := sub_ne_zero.2 (fun e => hcen (e ▸ haS))
  have hb0 : b - center S ≠ 0 := sub_ne_zero.2 (fun e => hcen (e ▸ hbS))
  by_cases hne : (sixCompanion S M).Nonempty
  swap
  · exact ⟨1, one_pos, fun T hT => absurd ⟨T, hT⟩ hne⟩
  obtain ⟨T0, hT0⟩ := hne
  obtain ⟨-, -, -, -, -, -, -, s1, s2, s3, s4, -, -, -, -, -, -, -, -, hS0, hs12, hs34, -, -, -, -,
    -, a12, a34, -⟩ := sfrat_key h6 hH hMS hab hM hT0
  have hcard : ({s1, s2, s3, s4} : Finset P).card = 4 := hS0 ▸ hc4
  have hsub : ({s1, s2, s3, s4} : Finset P) ⊆ S := hS0 ▸ Finset.sdiff_subset
  have hax : a ∉ ({s1, s2, s3, s4} : Finset P) := by
    rw [← hS0, Finset.mem_sdiff]
    exact fun h => h.2 haM
  refine ⟨if cross (sixDir (s2 - s1) (s4 - s3)) (a - center S) ≠ 0 ∧
      cross (sixDir (s2 - s1) (s4 - s3)) (b - center S) ≠ 0 then
      |cross (sixDir (s2 - s1) (s4 - s3)) (b - center S) /
        cross (sixDir (s2 - s1) (s4 - s3)) (a - center S)| * ‖a - center S‖ / ‖b - center S‖
      else 1, ?_, ?_⟩
  · split_ifs with h
    · exact div_pos (mul_pos (abs_pos.2 (div_ne_zero h.2 h.1)) (norm_pos_iff.2 ha0))
        (norm_pos_iff.2 hb0)
    · exact one_pos
  intro T hT qa qb hq hqa hqb hra hrb
  obtain ⟨o, ρ, φ, p, i, j, k, t1, t2, t3, t4, hms, hT6, hi, hj, hk, hij, hik, hjk, hSM, -, -,
    e1, e2, e3, e4, hqk, b12, b34, hin⟩ := sfrat_key h6 hH hMS hab hM hT
  have hqaT : qa ∈ T \ (S \ M) := by rw [hq]; simp
  have hqbT : qb ∈ T \ (S \ M) := by rw [hq]; simp
  have ka := hqk qa hqaT
  have kb := hqk qb hqbT
  obtain ⟨ta, hta0, eqa⟩ := hra
  obtain ⟨tb, htb0, eqb⟩ := hrb
  have hta : 0 < ta := lt_of_le_of_ne hta0 (fun e => hqa (by rw [eqa, ← e, zero_smul, add_zero]))
  have htb : 0 < tb := lt_of_le_of_ne htb0 (fun e => hqb (by rw [eqb, ← e, zero_smul, add_zero]))
  have da : qa - center S = ta • (a - center S) := by rw [eqa]; abel
  have db : qb - center S = tb • (b - center S) := by rw [eqb]; abel
  have hqab : qa ≠ qb := by
    intro e
    apply hray a haS b hbS hab
    have h1 : ta • (a - center S) = tb • (b - center S) := by rw [← da, ← db, e]
    have h2 : a - center S = (tb / ta) • (b - center S) := by
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hta.ne', one_smul]
    rw [h2]
    exact SameRay.sameRay_pos_smul_left _ (div_pos htb hta)
  have hcr := (sixPair_adj hT6 hms hin (Finset.mem_sdiff.1 hqaT).1 (Finset.mem_sdiff.1 hqbT).1
    hqab ka kb).1
  -- the pairing of the still points is the one of `T0`
  have ht : ({t1, t2, t3, t4} : Finset P) = {s1, s2, s3, s4} := hSM.symm.trans hS0
  have hdir : sixDir (s2 - s1) (s4 - s3) ≠ 0 ∧ cross (sixDir (s2 - s1) (s4 - s3)) (qb - qa) = 0 := by
    have ka6 : qa ∈ supEdge o ρ φ 6 (2 * k + p) := hT6 ▸ ka
    have kb6 : qb ∈ supEdge o ρ φ 6 (2 * k + p) := hT6 ▸ kb
    rcases sixPair_unique hray hcen haS hax hsub hcard ht a12 a34 b12 b34 with
      ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · have f1 : s1 ∈ supEdge o ρ φ 6 (2 * i + p) := hT6 ▸ sfrat_pair (s := s1) e1 e2 (by rw [hp1]; simp)
      have f2 : s2 ∈ supEdge o ρ φ 6 (2 * i + p) := hT6 ▸ sfrat_pair (s := s2) e1 e2 (by rw [hp1]; simp)
      have f3 : s3 ∈ supEdge o ρ φ 6 (2 * j + p) := hT6 ▸ sfrat_pair (s := s3) e3 e4 (by rw [hp2]; simp)
      have f4 : s4 ∈ supEdge o ρ φ 6 (2 * j + p) := hT6 ▸ sfrat_pair (s := s4) e3 e4 (by rw [hp2]; simp)
      exact sixDir_edge hms.1 hi hj hk hij hik hjk hs12 hs34 f1 f2 f3 f4 ka6 kb6
    · have f1 : s1 ∈ supEdge o ρ φ 6 (2 * j + p) := hT6 ▸ sfrat_pair (s := s1) e3 e4 (by rw [hp2]; simp)
      have f2 : s2 ∈ supEdge o ρ φ 6 (2 * j + p) := hT6 ▸ sfrat_pair (s := s2) e3 e4 (by rw [hp2]; simp)
      have f3 : s3 ∈ supEdge o ρ φ 6 (2 * i + p) := hT6 ▸ sfrat_pair (s := s3) e1 e2 (by rw [hp1]; simp)
      have f4 : s4 ∈ supEdge o ρ φ 6 (2 * i + p) := hT6 ▸ sfrat_pair (s := s4) e1 e2 (by rw [hp1]; simp)
      exact sixDir_edge hms.1 hj hi hk hij.symm hjk hik hs12 hs34 f1 f2 f3 f4 ka6 kb6
  -- intercept theorem
  set D := sixDir (s2 - s1) (s4 - s3) with hD
  set ua := a - center S with hua
  set ub := b - center S with hub
  have hX : cross ua ub ≠ 0 := by
    intro h0
    apply hcr
    rw [da, db, (sfrat_cr ta _ _).2, (sfrat_cr tb _ _).1, h0, mul_zero, mul_zero]
  have hqq : qb - qa = tb • ub - ta • ua := by rw [← da, ← db]; abel
  have hαβ : tb * cross D ub = ta * cross D ua := by
    have h := hdir.2
    rw [hqq] at h
    have e : cross D (tb • ub - ta • ua) = tb * cross D ub - ta * cross D ua := by
      (simp [cross]; ring)
    rw [e] at h
    linarith
  have i0 : D.ofLp 0 * cross ua ub = ua.ofLp 0 * cross D ub - ub.ofLp 0 * cross D ua := by
    unfold cross; ring
  have i1 : D.ofLp 1 * cross ua ub = ua.ofLp 1 * cross D ub - ub.ofLp 1 * cross D ua := by
    unfold cross; ring
  have hboth : ¬ (cross D ua = 0 ∧ cross D ub = 0) := by
    rintro ⟨h1, h2⟩
    apply hdir.1
    rw [h1, h2, mul_zero, mul_zero, sub_zero] at i0 i1
    exact sfrat_ext ((mul_eq_zero.1 i0).resolve_right hX) ((mul_eq_zero.1 i1).resolve_right hX)
  have hα : cross D ua ≠ 0 := by
    intro h0
    apply hboth ⟨h0, ?_⟩
    rw [h0, mul_zero] at hαβ
    exact (mul_eq_zero.1 hαβ).resolve_left htb.ne'
  have hβ : cross D ub ≠ 0 := by
    intro h0
    apply hboth ⟨?_, h0⟩
    rw [h0, mul_zero] at hαβ
    exact (mul_eq_zero.1 hαβ.symm).resolve_left hta.ne'
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hα, hβ⟩)]
  have hrat : cross D ub / cross D ua = ta / tb := by
    rw [div_eq_div_iff hα htb.ne']
    linarith
  rw [hrat, abs_of_pos (div_pos hta htb), dist_eq_norm, dist_eq_norm, da, db, norm_smul,
    norm_smul, Real.norm_of_nonneg hta.le, Real.norm_of_nonneg htb.le]
  have hnb : ‖ub‖ ≠ 0 := norm_ne_zero_iff.2 hb0
  field_simp

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
