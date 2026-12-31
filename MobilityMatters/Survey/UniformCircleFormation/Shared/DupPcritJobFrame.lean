module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdEquivariant

@[expose] public section

/-!
# Shared helpers of the Periodic critical rule and the radial-completion rule

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 pp. 33-34, §5.2 Thm 5.2.29. Shared by
`AsyncPreRegularCoverPeriodicCrit` and `AsyncPreRegularCoverRadial`, which used to prove them twice.

| Source | Lean name | Status |
| --- | --- | --- |
| Algorithm UCF: the cautious job commutes with similarities | `pcrit_job_frame` | PROVED |
| radial completions transport forward along a frame | `pcrit_rc_frame_mp` | PROVED |
| §4.2.1 a mover stays on its initial ray | `pcrit_ray` | PROVED |
| §4.2.1 the window `[R/3, R]` of a cautious move | `pcrit_window` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The cautious job selected by Algorithm UCF commutes with similarities. -/
theorem pcrit_job_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    cautiousJob stdWalker stdFinish (S.image F.toLocal) =
      (cautiousJob stdWalker stdFinish S).map (fun o => (o.1, o.2.image F.toLocal)) := by
  have e1 : (∃ y ∈ S.image F.toLocal, InInt3 (S.image F.toLocal) y) ↔ ∃ y ∈ S, InInt3 S y := by
    simp only [Finset.exists_mem_image, inInt3_frame F hS]
  simp only [cautiousJob]
  by_cases h1 : IsRegular S
  · rw [ite_eq_left ((isRegular_frame F S).2 h1), ite_eq_left h1]
    try rfl
  rw [ite_eq_right (mt (isRegular_frame F S).1 h1), ite_eq_right h1]
  by_cases h2 : IsPreRegular S
  · rw [ite_eq_left ((isPreRegular_frame F S).2 h2), ite_eq_left h2]
    try rfl
  rw [ite_eq_right (mt (isPreRegular_frame F S).1 h2), ite_eq_right h2]
  by_cases h3 : IsCentral S
  · rw [ite_eq_left ((isCentral_frame F hS).2 h3), ite_eq_left h3]
    try rfl
  rw [ite_eq_right (mt (isCentral_frame F hS).1 h3), ite_eq_right h3]
  by_cases h4 : IsHalfDisk S
  · rw [ite_eq_left ((isHalfDisk_frame F hS).2 h4), ite_eq_left h4]
    try rfl
  rw [ite_eq_right (mt (isHalfDisk_frame F hS).1 h4), ite_eq_right h4]
  by_cases h5 : IsCoRadial S
  · rw [ite_eq_left ((isCoRadial_frame F hS).2 h5), ite_eq_left h5]
    try rfl
  rw [ite_eq_right (mt (isCoRadial_frame F hS).1 h5), ite_eq_right h5]
  have hall : (if ∃ y ∈ S.image F.toLocal, InInt3 (S.image F.toLocal) y then none
      else some (true, selectC (S.image F.toLocal))) =
      (if ∃ y ∈ S, InInt3 S y then none else some (true, selectC S)).map
        (fun o => (o.1, o.2.image F.toLocal)) := by
    by_cases h : ∃ y ∈ S, InInt3 S y
    · rw [ite_eq_left (e1.2 h), ite_eq_left h]
      try rfl
    · rw [ite_eq_right (mt e1.1 h), ite_eq_right h, selectC_frame F hS h5]
      try rfl
  have hwait (hV : IsValid S) :
      (if intPts (S.image F.toLocal) ⊆ stdWalker (S.image F.toLocal)
        then some (false, stdWalker (S.image F.toLocal))
        else if ∃ y ∈ S.image F.toLocal, InInt3 (S.image F.toLocal) y then none
        else some (true, selectC (S.image F.toLocal))) =
      (if intPts S ⊆ stdWalker S then some (false, stdWalker S)
        else if ∃ y ∈ S, InInt3 S y then none else some (true, selectC S)).map
        (fun o => (o.1, o.2.image F.toLocal)) := by
    have hW := walkerEquivariant_stdWalker F S hV
    have e : intPts (S.image F.toLocal) ⊆ stdWalker (S.image F.toLocal) ↔
        intPts S ⊆ stdWalker S := by
      rw [hW, intPts_frame F hS, Finset.image_subset_image_iff (frame_injective F)]
    by_cases h : intPts S ⊆ stdWalker S
    · rw [ite_eq_left (e.2 h), ite_eq_left h, hW]
      try rfl
    · rw [ite_eq_right (mt e.1 h), ite_eq_right h, hall]
  have eR : (IsValid (S.image F.toLocal) ∧ IsReady (S.image F.toLocal)) ↔
      (IsValid S ∧ IsReady S) := and_congr (isValid_frame F hS) (isReady_frame F hS h5)
  by_cases h6 : IsValid S ∧ IsReady S
  · rw [ite_eq_left (eR.2 h6), ite_eq_left h6]
    have hFs : ∀ y ∈ S, stdFinish (S.image F.toLocal) (F.toLocal y) =
        F.toLocal (stdFinish S y) :=
      fun y hy => finishEquivariant_stdFinish F S y h6.1 h6.2 hy
    have hofl : ∀ y ∈ S, OnFinishLine stdFinish (S.image F.toLocal) (F.toLocal y) ↔
        OnFinishLine stdFinish S y := by
      intro y hy
      unfold OnFinishLine
      rw [center_frame F hS, hFs y hy, frame_sameRay]
    have e2 : (∃ y ∈ intPts (S.image F.toLocal),
        ¬ OnFinishLine stdFinish (S.image F.toLocal) y) ↔
        ∃ y ∈ intPts S, ¬ OnFinishLine stdFinish S y := by
      rw [intPts_frame F hS, Finset.exists_mem_image]
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, fun h' => h ((hofl y (fc_int_mem hy).1).2 h')⟩,
        fun ⟨y, hy, h⟩ => ⟨y, hy, fun h' => h ((hofl y (fc_int_mem hy).1).1 h')⟩⟩
    by_cases hi : ∃ y ∈ S, InInt3 S y
    · rw [ite_eq_left (e1.2 hi), ite_eq_left hi]
      try rfl
    rw [ite_eq_right (mt e1.1 hi), ite_eq_right hi]
    by_cases hf : ∃ y ∈ intPts S, ¬ OnFinishLine stdFinish S y
    · rw [ite_eq_left (e2.2 hf), ite_eq_left hf]
      try rfl
    rw [ite_eq_right (mt e2.1 hf), ite_eq_right hf]
    exact hwait h6.1
  rw [ite_eq_right (mt eR.1 h6), ite_eq_right h6]
  have eW : (IsValid (S.image F.toLocal) ∧ IsWaiting (S.image F.toLocal)) ↔
      (IsValid S ∧ IsWaiting S) := and_congr (isValid_frame F hS) (isWaiting_frame F hS h5)
  by_cases h7 : IsValid S ∧ IsWaiting S
  · rw [ite_eq_left (eW.2 h7), ite_eq_left h7]
    exact hwait h7.1
  rw [ite_eq_right (mt eW.1 h7), ite_eq_right h7]
  exact hall

/-- Forward equivariance of radial completions: if `S` is nonempty (`hS`) and `T` is a radial completion of `S` for the moving class `M` (`hT`), then its image under `F.toLocal` is a radial completion of `S.image F.toLocal` for `M.image F.toLocal`. -/
theorem pcrit_rc_frame_mp (F : Frame) {S M T : Finset P} (hS : S.Nonempty)
    (hT : T ∈ radialCompletions S M) :
    T.image F.toLocal ∈ radialCompletions (S.image F.toLocal) (M.image F.toLocal) := by
  simp only [radialCompletions, Set.mem_ofPred_eq] at hT ⊢
  obtain ⟨hpre, g, hinj, rfl, hoff, hon⟩ := hT
  refine ⟨(isPreRegular_frame F _).2 hpre, fun y => F.toLocal (g (F.toGlobal y)), ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    simp only [Frame.toGlobal_toLocal] at hab
    rw [hinj (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (frame_injective F hab)]
  · rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp only [Function.comp_apply, Frame.toGlobal_toLocal]
  · intro y hy hyM
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hxM : x ∉ M := fun h => hyM (Finset.mem_image_of_mem _ h)
    simp only [Frame.toGlobal_toLocal, hoff x hx hxM]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k, hk, hray, hlo, hhi⟩ := hon x hx
    refine ⟨k, hk, ?_, ?_, ?_⟩ <;>
      simp only [Frame.toGlobal_toLocal, center_frame F hS, radius_frame F hS, frame_dist]
    · rw [toLocal_sub', toLocal_sub', hray, map_smul]
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlo F.scale_pos.le
    · exact mul_le_mul_of_nonneg_left hhi F.scale_pos.le

/-- A mover stays on its initial ray (as `bi_ray` of `AsyncPreRegularCoverBi`). -/
theorem pcrit_ray {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) {i : Fin n} (hi : i ∈ movers) :
    ∃ κ : ℝ, 0 < κ ∧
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

/-- The window of a cautious move. `dir = true` (Move All to SEC): from `d ∈ [R/3, R]` outwards
to `R`; `dir = false` (Move Walkers to SEC/3): from `d` inwards to `R/3`. Both stay in
`[R/3, R]`. -/
theorem pcrit_window {dir : Bool} {s R R' d L : ℝ} (hs : s = if dir then 1 else -1)
    (hR' : R' = if dir then R else R / 3) (h1 : R / 3 ≤ d) (h2 : d ≤ R)
    (hA : s * d ≤ s * L) (hB : s * L ≤ s * R') : R / 3 ≤ L ∧ L ≤ R := by
  subst hs hR'
  cases dir
  · simp only [Bool.false_eq_true, ite_false] at hA hB
    constructor <;> linarith
  · simp only [ite_true] at hA hB
    constructor <;> linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
