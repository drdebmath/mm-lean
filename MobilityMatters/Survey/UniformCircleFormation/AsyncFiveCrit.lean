module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFivePcMono
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFivePcRay

@[expose] public section

/-!
# Uniform circle formation in ASYNC, five robots: the critical points crHalf

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75). Subtask of #731.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.4.3 (critical points `crHalf` for n = 5) | `critOk_crHalf_five` | PROVED |

The helpers `five_*` are `bi_pc_mono`, `bi_scale_ray`, `bi_pc_ray`, `bi_dest_mem`, `bi_ray` and
`bi_crHalf_prefix` of `AsyncPreRegularCoverBi` (stated there for `stdWalker`/`stdFinish`),
generalized to every walker rule and finish rule: their proofs use only the `CautiousPrefix`
fields. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The input critical points enter `pathCritical` monotonically. -/
theorem five_pc_mono {S C C' : Finset P} (h : C ⊆ C') (d x : P) :
    pathCritical S C d x ⊆ pathCritical S C' d x := ucf_dup_pc_mono h d x

/-- A point at a given distance on the ray through `x` only depends on the ray. -/
theorem five_scale_ray {c a x : P} {L κ : ℝ} (hκ : 0 < κ) (hx : x - c = κ • (a - c))
    (ha : a ≠ c) : c + (L / dist x c) • (x - c) = c + (L / dist a c) • (a - c) := ucf_dup_scale_ray hκ hx ha

/-- The critical points on the path of a robot only depend on the centre and its ray. -/
theorem five_pc_ray {S I C : Finset P} {d x a : P} {κ : ℝ} (hc : center S = center I)
    (hκ : 0 < κ) (hx : x - center I = κ • (a - center I)) (ha : a ≠ center I) :
    pathCritical S C d x = pathCritical I C d a := ucf_dup_pc_ray hc hκ hx ha

/-- The cautious protocol only proposes the endpoint or a critical point of the path. -/
theorem five_dest_mem {S M C : Finset P} {dir : Bool} {x y : P}
    (hy : y ∈ cautiousDest S M C dir x) (hyx : y ≠ x) :
    y ∈ insert (if dir then foot S x else antiFoot S x)
      (pathCritical S C (if dir then foot S x else antiFoot S x) x) := ucf_dup_dest_mem hy hyx

/-! ## Helpers: invariants of a cautious prefix -/

open MobilityMatters.Assemble.Plane MobilityMatters.Survey.UniformCircleFormation.Models
  MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly in
/-- A mover stays on its initial ray (centre and radius are fixed, the foot is fixed). -/
theorem five_ray {W : WalkerRule} {Fs : FinishRule} {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix W Fs r start t dir movers)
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

open MobilityMatters.Assemble.Plane MobilityMatters.Survey.UniformCircleFormation.Models
  MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly in
/-- The auxiliary points `crHalf` do not change along a cautious prefix. -/
theorem five_crHalf_prefix {W : WalkerRule} {Fs : FinishRule} {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix W Fs r start t dir movers)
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
    · obtain ⟨hne, κ, hκ, hray⟩ := five_ray hP h1 h2 hi
      exact five_scale_ray hκ hray hne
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


open MobilityMatters.Assemble.Plane MobilityMatters.Survey.UniformCircleFormation.Models
  MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly in
/-- Lemma 5.1.1 (finite stops) for the rule `crHalf`, as `bi_finite_stops` with `B = ∅`: every
proposed stop of a mover lies in one finite set fixed at the start of the cautious move. -/
theorem five_finite_stops {W : WalkerRule} {Fs : FinishRule} {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} :
    ∃ stops : Fin n → Finset P, ∀ {t : ℕ}, CautiousPrefix W Fs r start t dir movers →
      (∀ s ≤ t, Function.Injective (r.posAt s)) →
      ∀ i ∈ movers, ∀ y ∈ cautiousDest (cfgAt r t) (movers.image (r.posAt t))
        (crHalf (cfgAt r t)) dir (r.posAt t i), y ≠ r.posAt t i → y ∈ stops i := by
  refine ⟨fun i => insert (if dir then foot (cfgAt r start) (r.posAt start i)
      else antiFoot (cfgAt r start) (r.posAt start i))
    (pathCritical (cfgAt r start) (crHalf (cfgAt r start))
      (if dir then foot (cfgAt r start) (r.posAt start i)
        else antiFoot (cfgAt r start) (r.posAt start i)) (r.posAt start i)), ?_⟩
  intro t hP _ i hi y hy hyx
  have hmem := five_dest_mem (S := cfgAt r t) (M := movers.image (r.posAt t))
    (C := crHalf (cfgAt r t)) (dir := dir) (x := r.posAt t i) hy hyx
  have hPt := hP.2 t hP.1 le_rfl
  dsimp only at hPt
  obtain ⟨-, hcen, -, hmov, -⟩ := hPt
  have hd : (if dir then foot (cfgAt r t) (r.posAt t i)
      else antiFoot (cfgAt r t) (r.posAt t i)) =
      (if dir then foot (cfgAt r start) (r.posAt start i)
        else antiFoot (cfgAt r start) (r.posAt start i)) := by
    obtain ⟨e1, e2⟩ := hmov i hi
    rw [e1, e2]
  rw [hd] at hmem
  obtain ⟨hne, κ, hκ, hray⟩ := five_ray hP hP.1 le_rfl hi
  show y ∈ insert _ _
  rcases Finset.mem_insert.1 hmem with h | h
  · rw [h]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rw [← five_pc_ray hcen hκ hray hne, ← five_crHalf_prefix hP hP.1 le_rfl]
    exact h

/-- For five robots the auxiliary points `crHalf` meet the obligations of `CritOk` for every walker
and finish rule: the annulus stop (`annulus_of_crHalf`), one finite set of stops per mover over a
cautious move (as `bi_finite_stops`), and vacuous interception (`not_preRegular_cfgAt_of_odd`). -/
theorem critOk_crHalf_five (W : WalkerRule) (Fs : FinishRule) : CritOk W Fs crHalf 5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro S M dir hS _ x _ hon y hy hyx
    exact annulus_of_crHalf (by omega) (Finset.Subset.refl _) hon hy hyx
  · intro tg _ r start dir movers _
    exact five_finite_stops r
  · intro tg _ r start t dir movers _ _ hI hpre
    exact absurd hpre (not_preRegular_cfgAt_of_odd ⟨2, rfl⟩ (hI (t + 1) le_rfl))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
