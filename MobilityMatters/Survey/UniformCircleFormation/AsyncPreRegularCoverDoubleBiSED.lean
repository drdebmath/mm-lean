module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicJob
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Double-biangular trajectory completions are radial completions

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 pp. 33-34 (trajectories of one cautious
move are radial and stay in `SED`), Thm 5.2.5 (no point of a Pre-regular set in `SED/3`), Lemmas
5.2.14, 5.2.20 (the sliding keeps `SED`). Subtask of #1127 (#1109).

The hypothesis `hT` is, verbatim, membership in `segCompletions S M dir` of
AsyncPreRegularCoverDoubleBiFinite.lean (#1127), spelled out because that file imports this one.
`pfsComp` is the set of Pre-regular radial completions of AsyncPreRegularCoverRadialSmall.lean.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 + Thm 5.2.5: a trajectory completion is a radial completion keeping `SED` | `dbf_sed` | PROVED |

Proof notes. The job excludes Central sets (`pcd_job`), so every point of `S` is off the centre
`c` and `R = radius S > 0`. A mover `x` goes to a point of `[x, c + a(x - c)]` with
`a = R/d` (foot) or `R/(3d)` (anti-foot), `d = |x - c| ≤ R`; so `g x - c = k (x - c)` with
`k = (1 - t) + t a > 0` and `|g x - c| = (1 - t) d + t a d ≤ R` (`dbs_seg`, `dbs_dist`).
`SED(T) = SED(S)`: for Move All to SEC (`dir = true`) a point of `S` on `SEC` is its own foot,
so all of `E(S)` stays and `fr_sed_super` applies. For Move Walkers to SEC/3 (`dir = false`) the
movers are the walkers `stdWalker S` and hold every internal point (`dbs_job_false`), so every
non-mover is on `SEC`; the walkers are empty or one analogy class (`pjc_walker`), and as
`numClasses S = 2` some `y` is outside it; with period 4 the points `cwSeq S y (4j)` share the
angle sequence of `y`, so they stay fixed on `SEC` and form a regular `n/4`-gon, which meets every
closed half-plane through `c` (`p4s_half`, copied from `pt4_sed`), pinning `SED`. Finally
`R/3 ≤ |g x - c|` by Thm 5.2.5 for `T` (`preRegular_not_inSED3`). `selectC_subset` is in
`Shared/Helpers05`. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Move Walkers to SEC/3: the movers are the walkers and hold every internal point. -/
theorem dbs_job_false {S M : Finset P} (h : cautiousJob stdWalker stdFinish S = some (false, M)) :
    M = stdWalker S ∧ intPts S ⊆ stdWalker S := by
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h <;> simp_all

/-- A point of the segment from `x` to a point of its ray beyond the centre `c`. -/
theorem dbs_seg {c x y : P} {a : ℝ} (hy : y ∈ segment ℝ x (c + a • (x - c))) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y - c = ((1 - t) + t * a) • (x - c) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
  obtain rfl : s = 1 - t := by linarith
  refine ⟨t, ht, by linarith, ?_⟩
  module

/-- If `y - c = k • (x - c)` with `k ≥ 0`, then the distance of `y` to `c` is `k` times the distance of `x` to `c`. -/
theorem dbs_dist {c x y : P} {k : ℝ} (hk : 0 ≤ k) (h : y - c = k • (x - c)) :
    dist y c = k * dist x c := by
  rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, ← dist_eq_norm]

/-- A double-biangular set `S` (more than 5 points, not co-radial, `ucfClass S = 2`) with cautious job `(dir, M)`: every Pre-regular trajectory completion `T` (the image of `S` under an injective `g` that fixes non-movers and moves each mover `x` along the segment towards its foot (`dir = true`) or anti-foot (`dir = false`)) is a Pre-regular radial completion in `pfsComp S` (movers: those off `SEC` for Move All to SEC, all of `M` otherwise), and has the same centre and radius as `S`, i.e. keeps `SED`. -/
theorem dbf_sed {S M T : Finset P} {dir : Bool} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hT : IsPreRegular T ∧ ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧
      (∀ x ∈ S, x ∉ M → g x = x) ∧
      ∀ x ∈ M, g x ∈ segment ℝ x (if dir then foot S x else antiFoot S x)) :
    T ∈ pfsComp S (if dir then M.filter (fun x => ¬ OnSEC S x) else M) ∧
      center T = center S ∧ radius T = radius S := by
  obtain ⟨hTP, g, hinj, rfl, hfix, hseg⟩ := hT
  obtain ⟨hcen, -⟩ := pcd_job hjob
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have hR : 0 < radius S := pcd_radius_pos hS hcen
  have hpos : ∀ x ∈ S, 0 < dist x (center S) := fun x hx =>
    dist_pos.2 (fun h => hcen (show center S ∈ S from h ▸ hx))
  have hle : ∀ x ∈ S, dist x (center S) ≤ radius S := fun x hx => (isSED_center hS).1 x hx
  have hMS : M ⊆ S := by
    rcases (pjc_job hjob).2 with rfl | rfl
    · exact selectC_subset S
    · exact Finset.filter_subset _ _
  -- the target of each mover lies on its ray, at distance `a * dist x c ≤ radius`
  have htgt : ∀ x ∈ S, ∃ a : ℝ, 0 < a ∧ a * dist x (center S) ≤ radius S ∧
      (if dir then foot S x else antiFoot S x) = center S + a • (x - center S) := by
    intro x hx
    have hd := hpos x hx
    cases dir
    · refine ⟨radius S / 3 / dist x (center S), by positivity, ?_, rfl⟩
      rw [div_mul_cancel₀ _ hd.ne']; linarith
    · refine ⟨radius S / dist x (center S), by positivity, ?_, rfl⟩
      rw [div_mul_cancel₀ _ hd.ne']
  have hmray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      dist (g x) (center S) ≤ radius S := by
    intro x hxM
    have hx := hMS hxM
    obtain ⟨a, ha, had, he⟩ := htgt x hx
    have hs := hseg x hxM
    rw [he] at hs
    obtain ⟨t, ht0, ht1, hk⟩ := dbs_seg hs
    have hk0 : 0 < (1 - t) + t * a := by
      rcases eq_or_lt_of_le ht1 with h | h
      · rw [h]; linarith
      · nlinarith
    refine ⟨_, hk0, hk, ?_⟩
    rw [dbs_dist hk0.le hk]
    have h1 : (1 - t) * dist x (center S) ≤ (1 - t) * radius S :=
      mul_le_mul_of_nonneg_left (hle x hx) (by linarith)
    have h2 : t * (a * dist x (center S)) ≤ t * radius S := mul_le_mul_of_nonneg_left had ht0
    nlinarith
  have hcov : ∀ t ∈ S.image g, dist t (center S) ≤ radius S := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    by_cases hxM : x ∈ M
    · obtain ⟨_, _, _, hd⟩ := hmray x hxM
      exact hd
    · rw [hfix x hx hxM]; exact hle x hx
  -- Move All to SEC keeps every point of `S` on `SEC`
  have hkeep : dir = true → ∀ x ∈ S, OnSEC S x → g x = x := by
    intro hdir x hx hon
    by_cases hxM : x ∈ M
    · have hs := hseg x hxM
      subst hdir
      have hf : foot S x = x := by
        unfold foot
        rw [show dist x (center S) = radius S from hon, div_self hR.ne', one_smul,
          add_sub_cancel]
      simp only [↓reduceIte, hf, segment_same, Set.mem_singleton_iff] at hs
      exact hs
    · exact hfix x hx hxM
  have hsed : center (S.image g) = center S ∧ radius (S.image g) = radius S := by
    have hTne : (S.image g).Nonempty := hS.image g
    cases dir
    · -- Move Walkers to SEC/3: the other analogy class is on `SEC` and pins `SED`
      obtain ⟨hMw, hint⟩ := dbs_job_false hjob
      have hoff : ∀ x ∈ S, x ∉ M → OnSEC S x := by
        intro x hx hxM
        by_contra hon
        exact hxM (hMw ▸ hint (Finset.mem_filter.2 ⟨hx, hon⟩))
      have hD : IsDoubleBiangular S := by
        unfold ucfClass at h2; split_ifs at h2 <;> omega
      obtain ⟨-, hp, hnum⟩ := hD
      obtain ⟨hn4, hrot⟩ := p4s_per h5 hC hp
      obtain ⟨m, hm⟩ : ∃ m, S.card = 4 * m := ⟨S.card / 4, by omega⟩
      obtain ⟨y, hy, hyM⟩ : ∃ y ∈ S, ∀ w ∈ S, alphaSeq S w = alphaSeq S y → w ∉ M := by
        rcases hMw ▸ pjc_walker hS hC hcen with hM0 | ⟨z, hz, hMz⟩
        · obtain ⟨y, hy⟩ := hS
          exact ⟨y, hy, fun w _ _ => by rw [hM0]; exact Finset.notMem_empty w⟩
        · obtain ⟨y, hy, hyz⟩ : ∃ y ∈ S, mu S y ≠ mu S z := by
            by_contra hall
            push Not at hall
            have hsub : S.image (mu S) ⊆ {mu S z} := by
              intro L hL
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hL
              exact Finset.mem_singleton.2 (hall w hw)
            have := Finset.card_le_card hsub
            unfold numClasses at hnum
            rw [hnum, Finset.card_singleton] at this
            omega
          refine ⟨y, hy, fun w _ hwy hwM => ?_⟩
          rw [hMz, analogyClass, Finset.mem_filter] at hwM
          apply hyz
          rw [← hwM.2]
          unfold mu betaSeq
          rw [hwy]
      have hB4 := hrot y hy
      have horb : ∀ j, 4 * j < S.card → cwSeq S y (4 * j) ∉ M ∧ OnSEC S (cwSeq S y (4 * j)) := by
        intro j _
        have hal : alphaSeq S (cwSeq S y (4 * j)) = alphaSeq S y := by
          rw [p4s_alpha_rot hC hy, p4s_rot_mod hB4, show 4 * j % 4 = 0 by omega,
            List.rotate_zero]
        have hnot := hyM _ (fc_seq_mem hy _) hal
        exact ⟨hnot, hoff _ (fc_seq_mem hy _) hnot⟩
      have horbT : ∀ j, 4 * j < S.card → cwSeq S y (4 * j) ∈ S.image g := by
        intro j hj
        rw [← hfix _ (fc_seq_mem hy _) (horb j hj).1]
        exact Finset.mem_image_of_mem _ (fc_seq_mem hy _)
      have hSED : IsSED (S.image g) (center S) (radius S) := by
        refine ⟨hcov, fun c' ρ' hc' => ?_⟩
        obtain ⟨j, hj, hin⟩ := p4s_half h5 hC hm hy hB4 (center S - c')
        have hkT := horbT j hj
        have hkon : dist (cwSeq S y (4 * j)) (center S) = radius S := (horb j hj).2
        have hkc' := hc' _ hkT
        have e1 : cwSeq S y (4 * j) - c' =
            (cwSeq S y (4 * j) - center S) + (center S - c') := by abel
        have hsq : radius S ^ 2 ≤ dist (cwSeq S y (4 * j)) c' ^ 2 := by
          rw [dist_eq_norm, e1, norm_add_sq_real, ← dist_eq_norm, hkon]
          nlinarith [sq_nonneg ‖center S - c'‖]
        have h0 : 0 ≤ dist (cwSeq S y (4 * j)) c' := dist_nonneg
        nlinarith
      exact isSED_unique (isSED_center hTne) hSED
    · -- Move All to SEC: every point of `S` on `SEC` stays
      have hE : extPts S ⊆ S.image g := by
        intro x hx
        obtain ⟨hxS, hon⟩ := fc_ext_mem hx
        rw [← hkeep rfl x hxS hon]
        exact Finset.mem_image_of_mem _ hxS
      exact isSED_unique (isSED_center hTne) (fr_sed_super hS hE hcov)
  have hcard : (S.image g).card = S.card := Finset.card_image_of_injOn hinj
  refine ⟨⟨hTP, g, hinj, rfl, ?_, ?_⟩, hsed.1, hsed.2⟩
  · intro x hx hxM'
    cases dir
    · exact hfix x hx (by simpa using hxM')
    · by_cases hxM : x ∈ M
      · have hon : OnSEC S x := by
          by_contra hn
          exact hxM' (by simp only [↓reduceIte]; exact Finset.mem_filter.2 ⟨hxM, hn⟩)
        exact hkeep rfl x hx hon
      · exact hfix x hx hxM
  · intro x hxM'
    have hxM : x ∈ M := by
      cases dir
      · simpa using hxM'
      · simp only [↓reduceIte, Finset.mem_filter] at hxM'
        exact hxM'.1
    obtain ⟨k, hk, he, hd⟩ := hmray x hxM
    refine ⟨k, hk, he, ?_, hd⟩
    have hn := preRegular_not_inSED3 (by omega) hTP (g x)
      (Finset.mem_image_of_mem _ (hMS hxM))
    unfold InSED3 at hn
    rw [hsed.1, hsed.2] at hn
    linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
