module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the per-class contract of the critical-point rule (§5.2)

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 (Procedure Cautious Move, pp. 33-34),
§5.1 (Lemma 5.1.3, Thm 5.1.4: adding critical points is harmless) and §5.2 (pp. 40-57: the
critical sets are given class by class). Subtask of #1068 (#750 part B).

The critical-point rule of `AsyncPreRegularCover` is assembled from one rule per configuration
class (`ucfClass`: Equiangular, Biangular, Double-biangular, other Periodic, the rest), plus the
auxiliary points `crHalf` (one point at distance `radius / 2` on the ray of each robot; after
transposition every mover of a cautious move gets a critical point strictly inside the open
annulus, as Lemmas 5.3.3, 5.3.8 and 5.3.9 need). `ClassCover k Ck` is what each class file proves.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 transposed critical points | `crHalf` | DEFINITION |
| §4.1 classes by period | `ucfClass` | DEFINITION |
| §5.1-5.2 per-class obligations | `CritCoverOn`, `ClassCover` | DEFINITION |
| similarity invariance (non-Co-radial sets for `ucfClass`) | `ucfClass_frame`, `crHalf_frame` | PROVED |
| radial moves keep the angles (centre fixed, movers on their rays) | `ucfClass_prefix` | PROVED |
| §4.2.1 + `crHalf` (nearest candidate is the transposed `radius / 2` point or closer) | `annulus_of_crHalf` | PROVED |

Helpers `pcd_*`: a map moving each point along its own ray from a common centre keeps
`cwNext`, `cwSeq`, `alphaSeq` and hence `ucfClass` (`pcd_alpha`, `pcd_class`); a cautious job
excludes Central and Co-radial sets (`pcd_job`); distances along a ray (`pcd_dist_*`). Axioms:
propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The auxiliary critical points: on the ray of each point of `S`, the point at distance
`radius S / 2` from the centre (the centre itself for a point at the centre). -/
def crHalf (S : Finset P) : Finset P :=
  S.image fun x => center S + (radius S / 2 / dist x (center S)) • (x - center S)

/-- The configuration class of §5.2 by period: `0` Equiangular, `1` Biangular, `2`
Double-biangular, `3` the other Periodic sets, `4` the rest (Aperiodic for sets that are not
Co-radial). -/
def ucfClass (S : Finset P) : ℕ :=
  if IsEquiangular S then 0
  else if IsBiangular S then 1
  else if IsDoubleBiangular S then 2
  else if IsPeriodic S then 3
  else 4

/-- The run obligations of `CritCover` restricted to cautious moves whose frozen start lies in
the class `K`. -/
structure CritCoverOn (K : Finset P → Prop) (Cr : CritRule) (n : ℕ) : Prop where
  finite_stops : ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
    ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start dir movers}, FrozenAt r start →
      K (cfgAt r start) →
      ∃ stops : Fin n → Finset P, ∀ {t}, CautiousPrefix stdWalker stdFinish r start t dir movers →
        (∀ s ≤ t, Function.Injective (r.posAt s)) →
        ∀ i ∈ movers, ∀ y ∈ cautiousDest (cfgAt r t) (movers.image (r.posAt t))
          (Cr (cfgAt r t)) dir (r.posAt t i), y ≠ r.posAt t i → y ∈ stops i
  cover : ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
    ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start t dir movers}, FrozenAt r start →
      K (cfgAt r start) →
      CautiousPrefix stdWalker stdFinish r start t dir movers →
      (∀ s ≤ t + 1, Function.Injective (r.posAt s)) →
      IsPreRegular (cfgAt r (t + 1)) →
      ∀ s, start ≤ s → s ≤ t → cfgAt r (t + 1) ⊆ Cr (cfgAt r s)

/-- The contract of class `k`: `Ck` commutes with similarities on the sets of class `k` that are
not Co-radial, and every rule equal to `crHalf ∪ Ck` on those sets meets the run obligations for
cautious moves starting in class `k`. -/
def ClassCover (k : ℕ) (Ck : CritRule) : Prop :=
  (∀ (F : Frame) (S : Finset P), ¬ IsCoRadial S → ucfClass S = k →
      Ck (S.image F.toLocal) = (Ck S).image F.toLocal) ∧
    ∀ n, 5 < n → ∀ Cr : CritRule,
      (∀ S, ¬ IsCoRadial S → ucfClass S = k → Cr S = crHalf S ∪ Ck S) →
      CritCoverOn (fun S => ucfClass S = k) Cr n


/-! ## Helpers: radial transport of angle sequences, rays and the cautious candidates -/

/-- Scaling the vector from `c` to `a` by the positive scalar `k` to obtain `b` does not change the argument at `c`: `argAt c b = argAt c a`. -/
theorem pcd_argAt {c a b : P} {k : ℝ} (hk : 0 < k) (h : b - c = k • (a - c)) :
    argAt c b = argAt c a := by
  unfold argAt
  rw [h]
  have e : (⟨(k • (a - c)).ofLp 0, (k • (a - c)).ofLp 1⟩ : ℂ) =
      (k : ℂ) * ⟨(a - c).ofLp 0, (a - c).ofLp 1⟩ := by
    apply Complex.ext <;> simp
  rw [e, Complex.arg_real_mul _ hk]

/-- Scaling the two vectors from `c` by the positive scalars `k` and `l` respectively does not change the Euclidean angle between them: the angle at `c` between `a'` and `b'` equals the angle at `c` between `a` and `b`. -/
theorem pcd_angle {c a b a' b' : P} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (ha : a' - c = k • (a - c)) (hb : b' - c = l • (b - c)) :
    EuclideanGeometry.angle a' c b' = EuclideanGeometry.angle a c b := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  rw [ha, hb, InnerProductGeometry.angle_smul_left_of_pos _ _ hk,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hl]

/-- If `T` is the image of `S` under `g`, `g` is injective on `S`, `T` and `S` have the same centre, `T` is not Co-radial, and `g` preserves the clockwise order `cw` about that centre, then the clockwise next point of `g y` in `T` is `g` applied to the clockwise next point of `y` in `S`, for `y ∈ S`. -/
theorem pcd_next {S T : Finset P} {g : P → P} (hT : T = S.image g) (hinj : Set.InjOn g S)
    (hcT : center T = center S) (hCT : ¬ IsCoRadial T)
    (hcw : ∀ a ∈ S, ∀ b ∈ S, cw (center S) (g a) (g b) = cw (center S) a b)
    {y : P} (hy : y ∈ S) : cwNext T (g y) = g (cwNext S y) := by
  subst hT
  by_cases he : (S.erase y).Nonempty
  · obtain ⟨hm, hmin⟩ := fc_next_spec he
    have hmS := Finset.mem_of_mem_erase hm
    have hmy := Finset.ne_of_mem_erase hm
    apply fc_next_eq hCT
    · exact Finset.mem_erase.2 ⟨fun h => hmy (hinj hmS hy h), Finset.mem_image_of_mem _ hmS⟩
    · intro z' hz'
      obtain ⟨hz'ne, hz'T⟩ := Finset.mem_erase.1 hz'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'T
      have hzy : z ≠ y := fun h => hz'ne (by rw [h])
      rw [hcT, hcw y hy _ hmS, hcw y hy z hz]
      exact hmin z (Finset.mem_erase.2 ⟨hzy, hz⟩)
  · rw [fc_next_self he]
    apply fc_next_self
    rintro ⟨z', hz'⟩
    obtain ⟨hne, hT⟩ := Finset.mem_erase.1 hz'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hT
    exact he ⟨z, Finset.mem_erase.2 ⟨fun h => hne (by rw [h]), hz⟩⟩

/-- Under the same image, injectivity, common-centre, non-Co-radial and clockwise-order hypotheses as `pcd_next`, the iterated clockwise sequences correspond: the `i`-th term of `cwSeq T (g x)` is `g` applied to the `i`-th term of `cwSeq S x`, for `x ∈ S`. -/
theorem pcd_seq {S T : Finset P} {g : P → P} (hT : T = S.image g) (hinj : Set.InjOn g S)
    (hcT : center T = center S) (hCT : ¬ IsCoRadial T)
    (hcw : ∀ a ∈ S, ∀ b ∈ S, cw (center S) (g a) (g b) = cw (center S) a b)
    {x : P} (hx : x ∈ S) (i : ℕ) : cwSeq T (g x) i = g (cwSeq S x i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fc_seq_succ, fc_seq_succ, ih, pcd_next hT hinj hcT hCT hcw (fc_seq_mem hx i)]

/-- A map moving every point of `S` along its own ray from the (common) centre keeps the
clockwise angle sequences. -/
theorem pcd_alpha {S T : Finset P} {g : P → P} (hT : T = S.image g) (hinj : Set.InjOn g S)
    (hcT : center T = center S) (hCT : ¬ IsCoRadial T)
    (hray : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S))
    {x : P} (hx : x ∈ S) : alphaSeq T (g x) = alphaSeq S x := by
  have hcw : ∀ a ∈ S, ∀ b ∈ S, cw (center S) (g a) (g b) = cw (center S) a b := by
    intro a ha b hb
    obtain ⟨k, hk, hka⟩ := hray a ha
    obtain ⟨l, hl, hlb⟩ := hray b hb
    unfold cw
    rw [pcd_argAt hk hka, pcd_argAt hl hlb]
  have htheta : ∀ a ∈ S, ∀ b ∈ S, theta T (g a) (g b) = theta S a b := by
    intro a ha b hb
    obtain ⟨k, hk, hka⟩ := hray a ha
    obtain ⟨l, hl, hlb⟩ := hray b hb
    unfold theta
    rw [hcT]
    exact pcd_angle hk hl hka hlb
  have hcard : T.card = S.card := by rw [hT]; exact Finset.card_image_of_injOn hinj
  apply List.ext_getElem
  · simp [alphaSeq, hcard]
  · intro i h1 h2
    simp only [alphaSeq, List.getElem_ofFn]
    rw [pcd_seq hT hinj hcT hCT hcw hx, pcd_seq hT hinj hcT hCT hcw hx,
      htheta _ (fc_seq_mem hx _) _ (fc_seq_mem hx _)]

/-- If `T` is the image of `S` under `g`, `g` is injective on `S`, and `g` carries each point's `alphaSeq` in `S` to the corresponding `alphaSeq` in `T`, then `T` and `S` have the same configuration class `ucfClass`. -/
theorem pcd_class {S T : Finset P} {g : P → P} (hT : T = S.image g) (hinj : Set.InjOn g S)
    (halpha : ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x) : ucfClass T = ucfClass S := by
  subst hT
  have hcard : (S.image g).card = S.card := Finset.card_image_of_injOn hinj
  have hA : (S.image g).image (alphaSeq (S.image g)) = S.image (alphaSeq S) := by
    rw [Finset.image_image]; exact Finset.image_congr fun x hx => halpha x hx
  have hB : (S.image g).image (betaSeq (S.image g)) = S.image (betaSeq S) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x hx => by simp only [Function.comp, betaSeq, halpha x hx]
  have hM : (S.image g).image (mu (S.image g)) = S.image (mu S) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun x hx => by simp only [Function.comp, mu, betaSeq, halpha x hx]
  have hper : period (S.image g) = period S := by unfold period; rw [hA]
  have hnum : numClasses (S.image g) = numClasses S := by unfold numClasses; rw [hM]
  have hamin : alphaMin (S.image g) = alphaMin S := by
    unfold alphaMin
    by_cases hS : S.Nonempty
    · rw [dite_eq_left hS, dite_eq_left (hS.image g)]; exact fc_min'_congr hA _ _
    · rw [dite_eq_right hS, dite_eq_right (fun h => hS (Finset.image_nonempty.1 h))]
  have hbmin : betaMin (S.image g) = betaMin S := by
    unfold betaMin
    by_cases hS : S.Nonempty
    · rw [dite_eq_left hS, dite_eq_left (hS.image g)]; exact fc_min'_congr hB _ _
    · rw [dite_eq_right hS, dite_eq_right (fun h => hS (Finset.image_nonempty.1 h))]
  unfold ucfClass IsEquiangular IsBiangular IsDoubleBiangular IsBiPeriodic IsPeriodic
  simp only [hper, hnum, hcard, hamin, hbmin]
  split_ifs <;> rfl

/-- A successful cautious job for `S` (a value `some v` from `cautiousJob W Fs S`) is only issued for a set that is neither Central nor Co-radial. -/
theorem pcd_job {W : WalkerRule} {Fs : FinishRule} {S : Finset P} {v : Bool × Finset P}
    (h : cautiousJob W Fs S = some v) : ¬ IsCentral S ∧ ¬ IsCoRadial S := by
  unfold cautiousJob at h
  dsimp only at h
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · split_ifs at h
  · split_ifs at h

/-- For a nonempty set `S` whose centre is not itself a point of `S`, the radius `radius S` is strictly positive. -/
theorem pcd_radius_pos {S : Finset P} (hS : S.Nonempty) (hc : center S ∉ S) : 0 < radius S := by
  by_contra h
  obtain ⟨x, hx⟩ := hS
  have h1 := (isSED_center ⟨x, hx⟩).1 x hx
  have h2 : dist x (center S) = 0 := le_antisymm (by linarith) dist_nonneg
  rw [dist_eq_zero] at h2
  exact hc (h2 ▸ hx)

/-- The distance between the points at parameters `a` and `b` on the ray from `c` through `x` is `|a * dist x c - b * dist x c|`. -/
theorem pcd_dist_ray (c x : P) (a b : ℝ) :
    dist (c + a • (x - c)) (c + b • (x - c)) = |a * dist x c - b * dist x c| := by
  rw [dist_eq_norm, show c + a • (x - c) - (c + b • (x - c)) = (a - b) • (x - c) by
      rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← sub_mul, abs_mul,
    abs_of_nonneg dist_nonneg]

/-- The distance from `x` to the point at parameter `b` on the ray from `c` through `x` is `|dist x c - b * dist x c|`. -/
theorem pcd_dist_x (c x : P) (b : ℝ) :
    dist x (c + b • (x - c)) = |dist x c - b * dist x c| := by
  rw [dist_eq_norm, show x - (c + b • (x - c)) = (1 - b) • (x - c) by
      rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
    show dist x c - b * dist x c = (1 - b) * dist x c by ring, abs_mul,
    abs_of_nonneg dist_nonneg]

/-- The distance from the centre `c` to the point at parameter `a` on the ray from `c` through `x` is `|a| * dist x c`. -/
theorem pcd_dist_c (c x : P) (a : ℝ) : dist (c + a • (x - c)) c = |a| * dist x c := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]

/-- The midpoint of the points at parameters `a` and `b` on the line `c + t • v` is the point at parameter `(a + b) / 2` on the same line. -/
theorem pcd_mid (c v : P) (a b : ℝ) :
    midpoint ℝ (c + a • v) (c + b • v) = c + ((a + b) / 2) • v := by
  rw [midpoint_eq_smul_add]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
  ring

/-- Every candidate in `insert d (pathCritical S C d x)` lies on the same ray from `center S` through `x` as `d`, whenever `d` itself is on that ray. -/
theorem pcd_onRay_cand {S C : Finset P} {d x q : P} (hd : OnRay (center S) x d)
    (hq : q ∈ insert d (pathCritical S C d x)) : OnRay (center S) x q := by
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact hd
  unfold pathCritical at hq
  dsimp only at hq
  rcases Finset.mem_union.1 hq with hq | hq
  · exact (Finset.mem_filter.1 hq).2
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.1 hq
    obtain ⟨s, hs, rfl⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨t, ht, rfl⟩ := (Finset.mem_filter.1 hb).2
    exact ⟨(s + t) / 2, by positivity, pcd_mid _ _ _ _⟩


theorem ucfClass_frame (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S) :
    ucfClass (S.image F.toLocal) = ucfClass S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  unfold ucfClass IsEquiangular IsPeriodic
  simp only [period_frame F hS hC, isBiangular_frame F hS hC, isDoubleBiangular_frame F hS hC,
    Finset.card_image_of_injective _ (frame_injective F)]
  split_ifs <;> rfl

theorem crHalf_frame (F : Frame) (S : Finset P) :
    crHalf (S.image F.toLocal) = (crHalf S).image F.toLocal := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [crHalf]
  unfold crHalf
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp only [Function.comp]
  rw [center_frame F hS, radius_frame F hS, frame_dist, mul_div_assoc F.scale (radius S) 2,
    mul_div_mul_left _ _ F.scale_pos.ne', frame_lineMap]

/-- Radial moves with a fixed disk keep the angles, hence the class, along a cautious move. -/
theorem ucfClass_prefix {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) :
    ucfClass (cfgAt r s) = ucfClass (cfgAt r start) := by
  have ht0 : start ≤ t := h1.trans h2
  have hPs := hP.2 s h1 h2
  have hP0 := hP.2 start le_rfl ht0
  dsimp only at hPs hP0
  obtain ⟨hjob, hcen, hrad, hmov, hstill⟩ := hPs
  obtain ⟨hjob0, -, -, -, -⟩ := hP0
  obtain ⟨hcs, hCs⟩ := pcd_job hjob
  obtain ⟨hc0, -⟩ := pcd_job hjob0
  have hinj0 : Function.Injective (r.posAt start) := hI start ht0
  have hinjs : Function.Injective (r.posAt s) := hI s h2
  let g : P → P := fun p => if h : ∃ i, r.posAt start i = p then r.posAt s h.choose else p
  have hg : ∀ i, g (r.posAt start i) = r.posAt s i := by
    intro i
    have h : ∃ j, r.posAt start j = r.posAt start i := ⟨i, rfl⟩
    simp only [g, dite_eq_left h]
    rw [hinj0 h.choose_spec]
  have hT : cfgAt r s = (cfgAt r start).image g := by
    unfold cfgAt
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => (hg i).symm
  have hinj : Set.InjOn g (cfgAt r start) := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    rw [hg, hg] at hab
    rw [hinjs hab]
  have hmem0 : ∀ i, r.posAt start i ∈ cfgAt r start := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmems : ∀ i, r.posAt s i ∈ cfgAt r s := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hray : ∀ x ∈ cfgAt r start, ∃ k : ℝ, 0 < k ∧
      g x - center (cfgAt r start) = k • (x - center (cfgAt r start)) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [hg]
    by_cases hi : i ∈ movers
    · have hfoot := (hmov i hi).1
      unfold foot at hfoot
      rw [hcen, hrad] at hfoot
      have e1 := add_left_cancel hfoot
      have hR : 0 < radius (cfgAt r start) := pcd_radius_pos ⟨_, hmem0 i⟩ hc0
      have hρ0 : 0 < dist (r.posAt start i) (center (cfgAt r start)) := by
        refine dist_pos.2 fun h => hc0 ?_
        show center (cfgAt r start) ∈ cfgAt r start
        rw [← h]; exact hmem0 i
      have hρs : 0 < dist (r.posAt s i) (center (cfgAt r start)) := by
        refine dist_pos.2 fun h => hcs ?_
        show center (cfgAt r s) ∈ cfgAt r s
        rw [hcen, ← h]; exact hmems i
      refine ⟨dist (r.posAt s i) (center (cfgAt r start)) /
        dist (r.posAt start i) (center (cfgAt r start)), div_pos hρs hρ0, ?_⟩
      have hs1 : (dist (r.posAt s i) (center (cfgAt r start)) / radius (cfgAt r start)) *
          (radius (cfgAt r start) / dist (r.posAt s i) (center (cfgAt r start))) = 1 := by
        rw [div_mul_div_comm, mul_comm (dist (r.posAt s i) (center (cfgAt r start))),
          div_self (mul_ne_zero hR.ne' hρs.ne')]
      have hs2 : (dist (r.posAt s i) (center (cfgAt r start)) / radius (cfgAt r start)) *
          (radius (cfgAt r start) / dist (r.posAt start i) (center (cfgAt r start))) =
          dist (r.posAt s i) (center (cfgAt r start)) /
            dist (r.posAt start i) (center (cfgAt r start)) := by
        rw [div_mul_div_comm, mul_comm (dist (r.posAt s i) (center (cfgAt r start))),
          mul_div_mul_left _ _ hR.ne']
      calc r.posAt s i - center (cfgAt r start)
          = ((dist (r.posAt s i) (center (cfgAt r start)) / radius (cfgAt r start)) *
            (radius (cfgAt r start) / dist (r.posAt s i) (center (cfgAt r start)))) •
              (r.posAt s i - center (cfgAt r start)) := by rw [hs1, one_smul]
        _ = (dist (r.posAt s i) (center (cfgAt r start)) / radius (cfgAt r start)) •
            ((radius (cfgAt r start) / dist (r.posAt s i) (center (cfgAt r start))) •
              (r.posAt s i - center (cfgAt r start))) := by rw [smul_smul]
        _ = (dist (r.posAt s i) (center (cfgAt r start)) / radius (cfgAt r start)) •
            ((radius (cfgAt r start) / dist (r.posAt start i) (center (cfgAt r start))) •
              (r.posAt start i - center (cfgAt r start))) := by rw [e1]
        _ = _ := by rw [smul_smul, hs2]
    · exact ⟨1, one_pos, by rw [hstill i hi, one_smul]⟩
  exact pcd_class hT hinj fun x hx => pcd_alpha hT hinj hcen hCs hray hx

/-- With the points `crHalf S` among the critical points, a robot leaving `SEC/3` (towards
`SEC`) or `SEC` (towards `SEC/3`) stops strictly inside the open annulus. -/
theorem annulus_of_crHalf {S M C : Finset P} {dir : Bool} (hS : 1 < S.card)
    (hC : crHalf S ⊆ C) {x : P} (hon : if dir then OnSEC3 S x else OnSEC S x)
    {y : P} (hy : y ∈ cautiousDest S M C dir x) (hyx : y ≠ x) :
    radius S / 3 < dist y (center S) ∧ dist y (center S) < radius S := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hS
  have hR : 0 < radius S := radius_pos hp hq hpq
  obtain ⟨z, hz, hzc⟩ : ∃ z ∈ S, z ≠ center S := by
    by_cases h : p = center S
    · exact ⟨q, hq, fun h' => hpq (h.trans h'.symm)⟩
    · exact ⟨p, hp, h⟩
  have hzc' : 0 < dist z (center S) := dist_pos.2 hzc
  have h0C : center S + (radius S / 2 / dist z (center S)) • (z - center S) ∈ C :=
    hC (Finset.mem_image_of_mem _ hz)
  have hh0 : dist (center S + (radius S / 2 / dist z (center S)) • (z - center S)) (center S)
      = radius S / 2 := by
    rw [pcd_dist_c, abs_of_nonneg (div_nonneg (div_nonneg hR.le (by norm_num)) dist_nonneg),
      div_mul_cancel₀ _ hzc'.ne']
  have hhP : ∀ d, center S + (dist (center S + (radius S / 2 / dist z (center S)) •
      (z - center S)) (center S) / dist x (center S)) • (x - center S) ∈
        pathCritical S C d x := fun d =>
    Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h0C)),
      _, div_nonneg dist_nonneg dist_nonneg, rfl⟩)
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte, OnSEC] at hon
    have hρ : 0 < dist x (center S) := by rw [hon]; exact hR
    have hcanc : ∀ a : ℝ, a / dist x (center S) * dist x (center S) = a :=
      fun a => div_mul_cancel₀ a hρ.ne'
    simp only [cautiousDest, antiFoot, Bool.false_eq_true, ↓reduceIte] at hy
    have hdray : OnRay (center S) x
        (center S + (radius S / 3 / dist x (center S)) • (x - center S)) :=
      ⟨_, div_nonneg (div_nonneg hR.le (by norm_num)) dist_nonneg, rfl⟩
    have e1 : |radius S - radius S / 3| = 2 * radius S / 3 := by
      rw [abs_of_pos (by linarith)]; ring
    have e2 : |radius S - radius S / 2| = radius S / 2 := by
      rw [abs_of_pos (by linarith)]; ring
    have hhd : dist (center S + (dist (center S + (radius S / 2 / dist z (center S)) •
        (z - center S)) (center S) / dist x (center S)) • (x - center S))
        (center S + (radius S / 3 / dist x (center S)) • (x - center S)) <
        dist x (center S + (radius S / 3 / dist x (center S)) • (x - center S)) := by
      simp only [pcd_dist_ray, pcd_dist_x, hh0, hcanc]
      rw [hon, e1, abs_of_pos (by linarith)]
      linarith
    split_ifs at hy with hxM hfar hne
    · obtain ⟨hyc, hmin⟩ := hy
      obtain ⟨hyin, hyd⟩ := Finset.mem_filter.1 hyc
      obtain ⟨τ, hτ, rfl⟩ := pcd_onRay_cand hdray hyin
      have hm := hmin _ (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (hhP _), hhd⟩)
      simp only [pcd_dist_ray, pcd_dist_x, hh0, hcanc] at hyd hm
      rw [pcd_dist_c, abs_of_nonneg hτ]
      rw [hon] at hyd hm ⊢
      rw [e1] at hyd
      rw [e2] at hm
      obtain ⟨a1, a2⟩ := abs_lt.1 hyd
      obtain ⟨b1, b2⟩ := abs_le.1 hm
      constructor <;> linarith
    · exact absurd ⟨_, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (hhP _), hhd⟩⟩ hne
    · exact absurd (Set.mem_singleton_iff.1 hy) hyx
    · exact absurd (Set.mem_singleton_iff.1 hy) hyx
  · simp only [↓reduceIte, OnSEC3] at hon
    have hρ : 0 < dist x (center S) := by rw [hon]; linarith
    have hcanc : ∀ a : ℝ, a / dist x (center S) * dist x (center S) = a :=
      fun a => div_mul_cancel₀ a hρ.ne'
    simp only [cautiousDest, foot, ↓reduceIte] at hy
    have hdray : OnRay (center S) x
        (center S + (radius S / dist x (center S)) • (x - center S)) :=
      ⟨_, div_nonneg hR.le dist_nonneg, rfl⟩
    have e1 : |radius S / 3 - radius S| = 2 * radius S / 3 := by
      rw [abs_of_neg (by linarith)]; ring
    have e2 : |radius S / 3 - radius S / 2| = radius S / 6 := by
      rw [abs_of_neg (by linarith)]; ring
    have hhd : dist (center S + (dist (center S + (radius S / 2 / dist z (center S)) •
        (z - center S)) (center S) / dist x (center S)) • (x - center S))
        (center S + (radius S / dist x (center S)) • (x - center S)) <
        dist x (center S + (radius S / dist x (center S)) • (x - center S)) := by
      simp only [pcd_dist_ray, pcd_dist_x, hh0, hcanc]
      rw [hon, e1, abs_of_neg (by linarith)]
      linarith
    split_ifs at hy with hxM hfar hne
    · obtain ⟨hyc, hmin⟩ := hy
      obtain ⟨hyin, hyd⟩ := Finset.mem_filter.1 hyc
      obtain ⟨τ, hτ, rfl⟩ := pcd_onRay_cand hdray hyin
      have hm := hmin _ (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (hhP _), hhd⟩)
      simp only [pcd_dist_ray, pcd_dist_x, hh0, hcanc] at hyd hm
      rw [pcd_dist_c, abs_of_nonneg hτ]
      rw [hon] at hyd hm ⊢
      rw [e1] at hyd
      rw [e2] at hm
      obtain ⟨a1, a2⟩ := abs_lt.1 hyd
      obtain ⟨b1, b2⟩ := abs_le.1 hm
      constructor <;> linarith
    · exact absurd ⟨_, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (hhP _), hhd⟩⟩ hne
    · exact absurd (Set.mem_singleton_iff.1 hy) hyx
    · exact absurd (Set.mem_singleton_iff.1 hy) hyx

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

