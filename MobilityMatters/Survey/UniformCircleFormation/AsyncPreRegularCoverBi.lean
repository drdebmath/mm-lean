module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiCrit
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFivePcMono
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFivePcRay

@[expose] public section

/-!
# Uniform circle formation in ASYNC: critical sets for Equiangular and Biangular configurations (§5.2)

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1, §5.1 and §5.2 Thm 5.2.11 (Equiangular, Lemma 5.2.10) and Thm 5.2.19 (Biangular, Lemmas 5.2.14, 5.2.17, 5.2.18), pp. 40-46.
Subtask of #1068 (#750 part B). Contract: `ClassCover` of `AsyncPreRegularCoverDefs`.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.11 | `exists_classCover_equiangular` | PROVED (with `equiangular_cover_feet`, subtask #1107) |
| Thm 5.2.19 | `exists_classCover_biangular` | PROVED (with `exists_biangular_crit`, subtask #1108) |
| Lemma 5.1.1 (one finite stop set per mover) | `bi_finite_stops` | PROVED |

The Equiangular rule is `footSet` (the paper's critical points on `SEC`); its equivariance
(`bi_footSet_frame`) and its invariance along a cautious prefix (`bi_footSet_prefix`) are proved
here, and the cover reduces to `equiangular_cover_feet` (Lemma 5.2.10). For both classes the
finite-stops obligation follows from `bi_finite_stops`: when the class rule stays inside one finite
set along the move, the candidates of `cautiousDest` (endpoint, critical points on the ray, their
transposed copies and midpoints) lie in one finite set fixed at the frozen start, because centre,
radius, rays, feet and `crHalf` are invariant along the prefix (`bi_ray`, `bi_crHalf_prefix`,
`bi_pc_ray`, `bi_pc_mono`). Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Helpers: candidates of a cautious move along a fixed ray -/

/-- The input critical points enter `pathCritical` monotonically. -/
theorem bi_pc_mono {S C C' : Finset P} (h : C ⊆ C') (d x : P) :
    pathCritical S C d x ⊆ pathCritical S C' d x := ucf_dup_pc_mono h d x

/-- A point at a given distance on the ray through `x` only depends on the ray. -/
theorem bi_scale_ray {c a x : P} {L κ : ℝ} (hκ : 0 < κ) (hx : x - c = κ • (a - c))
    (ha : a ≠ c) : c + (L / dist x c) • (x - c) = c + (L / dist a c) • (a - c) := ucf_dup_scale_ray hκ hx ha

/-- The critical points on the path of a robot only depend on the centre and its ray. -/
theorem bi_pc_ray {S I C : Finset P} {d x a : P} {κ : ℝ} (hc : center S = center I)
    (hκ : 0 < κ) (hx : x - center I = κ • (a - center I)) (ha : a ≠ center I) :
    pathCritical S C d x = pathCritical I C d a := ucf_dup_pc_ray hc hκ hx ha

/-- The cautious protocol only proposes the endpoint or a critical point of the path. -/
theorem bi_dest_mem {S M C : Finset P} {dir : Bool} {x y : P}
    (hy : y ∈ cautiousDest S M C dir x) (hyx : y ≠ x) :
    y ∈ insert (if dir then foot S x else antiFoot S x)
      (pathCritical S C (if dir then foot S x else antiFoot S x) x) := ucf_dup_dest_mem hy hyx

/-! ## Helpers: invariants of a cautious prefix -/

/-- A mover stays on its initial ray (centre and radius are fixed, the foot is fixed). -/
theorem bi_ray {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) {i : Fin n} (hi : i ∈ movers) :
    r.posAt start i ≠ center (cfgAt r start) ∧ ∃ κ : ℝ, 0 < κ ∧
      r.posAt s i - center (cfgAt r start) = κ • (r.posAt start i - center (cfgAt r start)) := by
  have hPs := hP.2 s h1 h2
  have hP0 := hP.2 start le_rfl (h1.trans h2)
  dsimp only at hPs hP0
  obtain ⟨hjob, hcen, hrad, hmov, -⟩ := hPs
  obtain ⟨hjob0, -, -, -, -⟩ := hP0
  have hcs := (pcd_job hjob).1
  have hc0 := (pcd_job hjob0).1
  have hmem0 : r.posAt start i ∈ cfgAt r start := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmems : r.posAt s i ∈ cfgAt r s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hne0 : r.posAt start i ≠ center (cfgAt r start) := by
    intro h
    apply hc0
    show center (cfgAt r start) ∈ cfgAt r start
    rw [← h]
    exact hmem0
  refine ⟨hne0, ?_⟩
  have hfoot := (hmov i hi).1
  unfold foot at hfoot
  rw [hcen, hrad] at hfoot
  have e1 := add_left_cancel hfoot
  have hR : 0 < radius (cfgAt r start) := pcd_radius_pos ⟨_, hmem0⟩ hc0
  have hρ0 : 0 < dist (r.posAt start i) (center (cfgAt r start)) := dist_pos.2 hne0
  have hρs : 0 < dist (r.posAt s i) (center (cfgAt r start)) := by
    refine dist_pos.2 fun h => hcs ?_
    show center (cfgAt r s) ∈ cfgAt r s
    rw [hcen, ← h]
    exact hmems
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

/-- The auxiliary points `crHalf` do not change along a cautious prefix. -/
theorem bi_crHalf_prefix {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) :
    crHalf (cfgAt r s) = crHalf (cfgAt r start) := by
  have hPs := hP.2 s h1 h2
  dsimp only at hPs
  obtain ⟨-, hcen, hrad, -, hstill⟩ := hPs
  have e : ∀ i, center (cfgAt r start) + (radius (cfgAt r start) / 2 /
      dist (r.posAt s i) (center (cfgAt r start))) • (r.posAt s i - center (cfgAt r start)) =
      center (cfgAt r start) + (radius (cfgAt r start) / 2 /
      dist (r.posAt start i) (center (cfgAt r start))) •
        (r.posAt start i - center (cfgAt r start)) := by
    intro i
    by_cases hi : i ∈ movers
    · obtain ⟨hne, κ, hκ, hray⟩ := bi_ray hP h1 h2 hi
      exact bi_scale_ray hκ hray hne
    · rw [hstill i hi]
  unfold crHalf
  rw [hcen, hrad]
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨r.posAt start i, Finset.mem_image_of_mem _ (Finset.mem_univ i), (e i).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨r.posAt s i, Finset.mem_image_of_mem _ (Finset.mem_univ i), e i⟩

/-- The footprints do not change along a cautious prefix. -/
theorem bi_footSet_prefix {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) :
    footSet (cfgAt r s) = footSet (cfgAt r start) := by
  have hPs := hP.2 s h1 h2
  dsimp only at hPs
  obtain ⟨-, hcen, hrad, hmov, hstill⟩ := hPs
  have e : ∀ i, foot (cfgAt r s) (r.posAt s i) = foot (cfgAt r start) (r.posAt start i) := by
    intro i
    by_cases hi : i ∈ movers
    · exact (hmov i hi).1
    · rw [hstill i hi]
      unfold foot
      rw [hcen, hrad]
  unfold footSet
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨r.posAt start i, Finset.mem_image_of_mem _ (Finset.mem_univ i), (e i).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨r.posAt s i, Finset.mem_image_of_mem _ (Finset.mem_univ i), e i⟩

theorem bi_footSet_frame (F : Frame) (S : Finset P) :
    footSet (S.image F.toLocal) = (footSet S).image F.toLocal := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [footSet]
  unfold footSet
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  exact foot_frame F hS x

/-- Lemma 5.1.1 (finite stops): if the class rule stays inside one finite set along a cautious
move, every proposed stop of a mover lies in one finite set fixed at the frozen start. -/
theorem bi_finite_stops {k n : ℕ} {Ck Cr : CritRule}
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = k → Cr S = crHalf S ∪ Ck S)
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg)) {start : ℕ}
    {dir : Bool} {movers : Finset (Fin n)} (hk : ucfClass (cfgAt r start) = k)
    (hB : ∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
      (∀ s ≤ t, Function.Injective (r.posAt s)) → Ck (cfgAt r t) ⊆ B) :
    ∃ stops : Fin n → Finset P, ∀ {t : ℕ},
      CautiousPrefix stdWalker stdFinish r start t dir movers →
        (∀ s ≤ t, Function.Injective (r.posAt s)) →
        ∀ i ∈ movers, ∀ y ∈ cautiousDest (cfgAt r t) (movers.image (r.posAt t))
          (Cr (cfgAt r t)) dir (r.posAt t i), y ≠ r.posAt t i → y ∈ stops i := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨fun i => insert (if dir then foot (cfgAt r start) (r.posAt start i)
      else antiFoot (cfgAt r start) (r.posAt start i))
    (pathCritical (cfgAt r start) (crHalf (cfgAt r start) ∪ B)
      (if dir then foot (cfgAt r start) (r.posAt start i)
        else antiFoot (cfgAt r start) (r.posAt start i)) (r.posAt start i)), ?_⟩
  intro t hP hI i hi y hy hyx
  have hmem := bi_dest_mem hy hyx
  have hPt := hP.2 t hP.1 le_rfl
  dsimp only at hPt
  obtain ⟨hjob, hcen, -, hmov, -⟩ := hPt
  have hd : (if dir then foot (cfgAt r t) (r.posAt t i) else antiFoot (cfgAt r t) (r.posAt t i)) =
      (if dir then foot (cfgAt r start) (r.posAt start i)
        else antiFoot (cfgAt r start) (r.posAt start i)) := by
    obtain ⟨e1, e2⟩ := hmov i hi
    rw [e1, e2]
  rw [hd] at hmem
  have hks : ucfClass (cfgAt r t) = k := (ucfClass_prefix hP hI hP.1 le_rfl).trans hk
  have hsub : Cr (cfgAt r t) ⊆ crHalf (cfgAt r start) ∪ B := by
    rw [hCr _ (pcd_job hjob).2 hks, bi_crHalf_prefix hP hP.1 le_rfl]
    exact Finset.union_subset_union (Finset.Subset.refl _) (hB hP hI)
  obtain ⟨hne, κ, hκ, hray⟩ := bi_ray hP hP.1 le_rfl hi
  show y ∈ insert _ _
  rcases Finset.mem_insert.1 hmem with h | h
  · rw [h]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rw [← bi_pc_ray hcen hκ hray hne]
    exact bi_pc_mono hsub _ _ h

/-- Thm 5.2.11: Equiangular sets (`ucfClass = 0`). -/
theorem exists_classCover_equiangular : ∃ Ck : CritRule, ClassCover 0 Ck := by
  refine ⟨footSet, fun F S _ _ => bi_footSet_frame F S, ?_⟩
  intro n hn Cr hCr
  refine ⟨?_, ?_⟩
  · intro tg hG r start dir movers hF hk
    exact bi_finite_stops hCr r hk
      ⟨footSet (cfgAt r start), fun hP _ => le_of_eq (bi_footSet_prefix hP hP.1 le_rfl)⟩
  · intro tg hG r start t dir movers hF hk hP hI hpre s h1 h2
    have hk' : ucfClass (cfgAt r start) = 0 := hk
    have hIt : ∀ u ≤ t, Function.Injective (r.posAt u) := fun u hu => hI u (by omega)
    have hPs := hP.2 s h1 h2
    dsimp only at hPs
    have hks : ucfClass (cfgAt r s) = 0 := (ucfClass_prefix hP hIt h1 h2).trans hk'
    rw [hCr _ (pcd_job hPs.1).2 hks, bi_footSet_prefix hP h1 h2]
    exact (equiangular_cover_feet hn hG r hF hk' hP hI hpre).trans Finset.subset_union_right

/-- Thm 5.2.19: Biangular sets (`ucfClass = 1`). -/
theorem exists_classCover_biangular : ∃ Ck : CritRule, ClassCover 1 Ck := by
  obtain ⟨Ck, hfr, hrun⟩ := exists_biangular_crit
  refine ⟨Ck, hfr, ?_⟩
  intro n hn Cr hCr
  refine ⟨?_, ?_⟩
  · intro tg hG r start dir movers hF hk
    exact bi_finite_stops hCr r hk (hrun n hn Cr hCr hG r hF hk).1
  · intro tg hG r start t dir movers hF hk hP hI hpre s h1 h2
    exact (hrun n hn Cr hCr hG r hF hk).2 hP hI hpre s h1 h2

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
