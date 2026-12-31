module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverLaggard
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverRun

@[expose] public section

/-!
# Uniform circle formation in ASYNC: `sixRule` covers formed Pre-regular sets (Lemma 5.2.31)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1123 (n = 6 Aperiodic critical rule, companion continuum).

`sixRule_cover` is proved here from three subtask lemmas (#1138-#1140, all proved) and the #1111 lemmas
`radialCompletions_prefix`, `radialCompletions_step`: the formed set is a radial completion of
every prefix configuration; a non-companion one lies in the finite family `sixNonCompanion`
(#1138); a companion one is Cautious-Move-reachable (`sixLaggard`, finite by #1138 and #1139)
or its moved points are chain points (#1140), and the chain points are finitely many
(`sixChainPts_finite`, proved here: two geometric level sequences in `[radius / 3, radius]`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 (companion continuum, Lemma 5.2.30) | `sixRule_cover` | PROVED (via #1138, #1139, #1140 and `radialCompletions_prefix`/`radialCompletions_step`, all proved) |
| chain levels finite (geometric sequences in a window) | `sixCov_geom`, `sixChainPts_finite` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A geometric sequence meets a window `[lo, hi]` with `0 < lo` in finitely many values. -/
theorem sixCov_geom (a b lo hi : ℝ) (hlo : 0 < lo) :
    ({u | ∃ i : ℕ, u = a * b ^ i} ∩ Set.Icc lo hi).Finite := by
  have hab : ∀ i : ℕ, a * b ^ i ≤ |a| * |b| ^ i := fun i => by
    rw [← abs_pow, ← abs_mul]; exact le_abs_self _
  rcases lt_trichotomy |b| 1 with hb | hb | hb
  · have ht : Filter.Tendsto (fun i : ℕ => |a| * |b| ^ i) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg b) hb).const_mul |a|
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hlo))
    refine ((Set.finite_Iio N).image (fun i => a * b ^ i)).subset ?_
    rintro u ⟨⟨i, rfl⟩, hl, -⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hi
    have := hN i (not_lt.1 hi)
    linarith [hab i]
  · refine (Set.toFinite ({a, -a} : Set ℝ)).subset ?_
    rintro u ⟨⟨i, rfl⟩, -⟩
    have h1 : |b ^ i| = 1 := by rw [abs_pow, hb, one_pow]
    rcases (abs_eq zero_le_one).1 h1 with h | h
    · simp [h]
    · simp [h]
  · by_cases ha : a = 0
    · refine Set.finite_empty.subset ?_
      rintro u ⟨⟨i, rfl⟩, hl, -⟩
      simp [ha] at hl; linarith
    have ht : Filter.Tendsto (fun i : ℕ => |a| * |b| ^ i) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop (abs_pos.2 ha)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_gt_atTop hi)
    refine ((Set.finite_Iio N).image (fun i => a * b ^ i)).subset ?_
    rintro u ⟨⟨i, rfl⟩, hl, hh⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hi
    have h3 := hN i (not_lt.1 hi)
    have h4 : |a * b ^ i| = |a| * |b| ^ i := by rw [abs_mul, abs_pow]
    rw [abs_of_pos (hlo.trans_le hl)] at h4
    linarith

/-- The chain points are finitely many (the levels form two geometric sequences in the window
`[radius / 3, radius]`). -/
theorem sixChainPts_finite {S : Finset P} (M : Finset P) (hR : 0 < radius S) :
    (sixChainPts S M).Finite := by
  have hL : (sixChainLevels S M).Finite := by
    unfold sixChainLevels
    rw [Set.union_inter_distrib_right]
    refine (sixCov_geom _ _ _ _ (by linarith)).union ?_
    refine (sixCov_geom (sixHigh S M) (sixRatio S M)⁻¹ (radius S / 3) (radius S) (by linarith)).subset ?_
    rintro u ⟨⟨i, rfl⟩, h⟩
    exact ⟨⟨i, by rw [div_eq_mul_inv, inv_pow]⟩, h⟩
  refine ((M.finite_toSet.prod hL).image
    (fun p : P × ℝ => center S + (p.2 / dist p.1 (center S)) • (p.1 - center S))).subset ?_
  rintro q ⟨m, hm, l, hl, rfl⟩
  exact ⟨(m, l), ⟨hm, hl⟩, rfl⟩

/-- If `X` is a finite set of finite configurations and `T ∈ X`, then `T` is contained in `sixFinSup X`, the finite union of the members of `X`. -/
theorem sixCov_finSup {X : Set (Finset P)} {T : Finset P} (h : X.Finite) (hT : T ∈ X) :
    T ⊆ sixFinSup X := by
  unfold sixFinSup
  simp only [h, ↓reduceDIte]
  intro p hp
  exact Finset.mem_sup.2 ⟨T, h.mem_toFinset.2 hT, hp⟩

/-- If `X` is a finite set of points and `p ∈ X`, then `p` belongs to `sixFinPts X`, the finite set of points of `X`. -/
theorem sixCov_finPts {X : Set P} {p : P} (h : X.Finite) (hp : p ∈ X) : p ∈ sixFinPts X := by
  unfold sixFinPts
  simp only [h, ↓reduceDIte]
  exact h.mem_toFinset.2 hp

/-- Lemma 5.2.31 cover (n = 6, companion continuum): a Pre-regular configuration formed after a
cautious prefix lies in the critical points of every configuration of the prefix. -/
theorem sixRule_cover {Cr : CritRule}
    (hCr : ∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ sixRule S)
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 6 tg)) {start : ℕ} {dir : Bool}
    {movers : Finset (Fin 6)} (hF : FrozenAt r start) (h4 : ucfClass (cfgAt r start) = 4)
    (hinf : ¬ (radialCompletions (cfgAt r start) (movers.image (r.posAt start))).Finite)
    {t : ℕ} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s)) (hR : IsPreRegular (cfgAt r (t + 1)))
    (s : ℕ) (h1 : start ≤ s) (h2 : s ≤ t) : cfgAt r (t + 1) ⊆ Cr (cfgAt r s) := by
  have hIt : ∀ s ≤ t, Function.Injective (r.posAt s) := fun s hs => hI s (by omega)
  have hjob : cautiousJob stdWalker stdFinish (cfgAt r s) =
      some (dir, movers.image (r.posAt s)) := (hP.2 s h1 h2).1
  have hC : ¬ IsCoRadial (cfgAt r s) := (pcd_job hjob).2
  have hcen : center (cfgAt r s) ∉ cfgAt r s := (pcd_job hjob).1
  have h4s : ucfClass (cfgAt r s) = 4 := (ucfClass_prefix hP hIt h1 h2).trans h4
  have hinfs : ¬ (radialCompletions (cfgAt r s) (movers.image (r.posAt s))).Finite := by
    rw [radialCompletions_prefix hP hIt h1 h2]; exact hinf
  have h6 : (cfgAt r s).card = 6 := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hIt s h2), Finset.card_univ, Fintype.card_fin]
  have hne : (cfgAt r s).Nonempty := Finset.card_pos.1 (by omega)
  have hRad : 0 < radius (cfgAt r s) := pcd_radius_pos hne hcen
  rw [hCr _ _ _ hC h4s hjob hinfs]
  refine subset_trans ?_ Finset.subset_union_right
  set S := cfgAt r s with hS
  set M := movers.image (r.posAt s) with hM
  have hrule : sixRule S = (S \ M) ∪ sixFinSup (sixNonCompanion S M) ∪
      sixFinSup (sixLaggard S M dir) ∪ sixFinPts (sixChainPts S M) := by
    unfold sixRule
    rw [hjob]
    simp only [hinfs, ↓reduceIte]
  rw [hrule]
  have hNC := sixNonCompanion_finite h6 hC h4s hjob
  have hTc : cfgAt r (t + 1) ∈ radialCompletions S M :=
    radialCompletions_step (by norm_num) hG r hF hP hI hR h1 h2
  by_cases hE : OnMarkedEdge (cfgAt r (t + 1)) (cfgAt r (t + 1) \ (S \ M))
  · rcases sixCompanion_formed hCr hG r hF h4 hinf hP hI hR s h1 h2 ⟨hTc, hE⟩ with hL | hL
    · have hLf : (sixLaggard S M dir).Finite := by
        refine (hNC.union (sixLaggard_companion_finite h6 hC h4s hjob)).subset ?_
        intro T hT
        by_cases hE' : OnMarkedEdge T (T \ (S \ M))
        · exact Or.inr ⟨hT, hT.1, hE'⟩
        · exact Or.inl ⟨hT.1, hE'⟩
      intro p hp
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (sixCov_finSup hLf hL hp))
    · intro p hp
      by_cases hpS : p ∈ S \ M
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpS))
      · exact Finset.mem_union_right _ (sixCov_finPts (sixChainPts_finite M hRad) (hL p hp hpS))
  · intro p hp
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (sixCov_finSup hNC ⟨hTc, hE⟩ hp)))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
