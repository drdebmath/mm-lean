module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiJob
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiTwo
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiOne
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiEquid
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiSlide

@[expose] public section

/-!
# Uniform circle formation in ASYNC: radial completions of a Biangular cautious move (Thm 5.2.19)

Source: [Flocchini2017Uniform] (arXiv version), §5.2 Lemmas 5.2.14, 5.2.17, 5.2.18 and Thm 5.2.19
pp. 44-46; §4.2.1 pp. 33-34. Subtask of #1108 (#1089 B).

`biSlide S M lam` slides every point of `M` along its own ray from the centre of `SED(S)` to the
distance `lam` (the other points stay). `biLams S M` is the set of distances in
`[radius S / 3, radius S]` whose slide is Pre-regular, `biRP S M` its infimum (the distance `r_P`
at which the rays of the moving class meet the boundary of the regular `n/2`-gon `P` of case (c),
p. 46, when the paper's characterisation holds), and `biDmax S M` the largest distance of a point of
`M` from the centre.

`biangular_completions` is the dichotomy of Thm 5.2.19 for the moving class `M` of the selected
cautious job of a Biangular set (`ucfClass = 1`), stated for the points `M' = biMov S M dir` that
actually move: for a move to `SEC` the points of `M` strictly inside `SEC` (the Lean `selectC`
returns all of `S` in case (c), and a robot already on `SEC` is its own foot and never moves; the
first stub with `M` in place of `M'` was false, counterexample in the notes of #1128). Either only
finitely many Pre-regular radial completions of `M'` exist (cases (a), Lemma 5.2.17, and (b),
Lemma 5.2.18 via 5.2.14; and the walkers branch `dir = false`, where `stdWalker` selects nobody
because a Biangular set has one analogy class), or case (c): the move goes to `SEC` (`dir = true`),
`max r_P d_max < R` (implied by the next two items when the completions are infinite), every
Pre-regular radial completion puts all of `M'` at one common distance, and every common distance in
`[max r_P d_max, R]` gives a Pre-regular set (p. 46: Pre-regular iff no robot strictly inside `P`
and the moving class equidistant from the centre; the paper asserts this without proof, and its
threshold `r_P` is not the right one, see the notes of #1128, so `r_P` is defined as the infimum
`biRP`).

| Source | Lean name | Status |
| --- | --- | --- |
| §5.2 radial slide of the moving class | `biSlide`, `biLams`, `biRP`, `biDmax`, `biMov` | DEFINITION |
| Thm 5.2.19 (Lemmas 5.2.14, 5.2.17, 5.2.18, case (c) p. 46) | `biangular_completions` | PROVED from the stubs of #1285-#1289 (job cases, Lemma 5.2.17, Lemma 5.2.18, case (c) equidistance and slide) |
| `max r_P d_max < R` from equidistance and infinitely many completions | `bif_lt`, `bif_slide_eq` | PROVED |
| no movers: one completion; cautious jobs exclude Central sets | `bif_nil_finite`, `bif_not_central` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Every point of `M` slides along its own ray from the centre of `SED(S)` to the distance `lam`;
the other points of `S` stay. -/
def biSlide (S M : Finset P) (lam : ℝ) : Finset P :=
  S.image fun x => if x ∈ M then center S + (lam / dist x (center S)) • (x - center S) else x

/-- The distances in `[radius S / 3, radius S]` at which the slide of `M` is Pre-regular. -/
def biLams (S M : Finset P) : Set ℝ :=
  {lam | radius S / 3 ≤ lam ∧ lam ≤ radius S ∧ IsPreRegular (biSlide S M lam)}

/-- The least Pre-regular slide distance (`r_P` of case (c), Thm 5.2.19 p. 46). -/
def biRP (S M : Finset P) : ℝ := sInf (biLams S M)

/-- The largest distance of a point of `M` from the centre of `SED(S)` (`0` if `M` is empty). -/
def biDmax (S M : Finset P) : ℝ := sSup ((fun x => dist x (center S)) '' (M : Set P))

/-- The points of the moving class that actually move: for a move to `SEC` (`dir = true`) the
points of `M` strictly inside `SEC` (a point of `M` already on `SEC` is its own foot and stays);
for a move inward (`dir = false`) all of `M`. -/
def biMov (S M : Finset P) (dir : Bool) : Finset P :=
  if dir then M.filter (fun x => dist x (center S) < radius S) else M

/-- A cautious job excludes Central sets (Algorithm UCF). -/
theorem bif_not_central {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) : center S ∉ S := by
  intro hc
  have hc' : IsCentral S := hc
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h

/-- With no movers the only radial completion is `S` itself. -/
theorem bif_nil_finite (S : Finset P) : (radialCompletions S ∅).Finite := by
  refine (Set.finite_singleton S).subset fun T hT => ?_
  simp only [radialCompletions, Set.mem_ofPred_eq] at hT
  obtain ⟨-, g, -, rfl, hfix, -⟩ := hT
  have h : S.image g = S.image id :=
    Finset.image_congr fun x hx => hfix x hx (Finset.notMem_empty x)
  rw [Set.mem_singleton_iff, h, Finset.image_id]

/-- A radial completion whose movers end at one distance `lam` is the slide `biSlide S M lam`. -/
theorem bif_slide_eq {S M : Finset P} (hc : center S ∉ S) {g : P → P} {lam : ℝ}
    (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S)
    (hlam : ∀ x ∈ M, dist (g x) (center S) = lam) :
    S.image g = biSlide S M lam := by
  unfold biSlide
  refine Finset.image_congr fun x hx => ?_
  have hxS : x ∈ S := hx
  split_ifs with hxM
  · obtain ⟨k, hk, hkx, -, -⟩ := hray x hxM
    have hd : 0 < dist x (center S) := dist_pos.2 fun h => hc (h ▸ hxS)
    have hdist : dist (g x) (center S) = k * dist x (center S) := by
      rw [dist_eq_norm, hkx, norm_smul, Real.norm_of_nonneg hk.le, ← dist_eq_norm]
    have hkl : k = lam / dist x (center S) := by
      rw [eq_div_iff hd.ne', ← hdist, hlam x hxM]
    rw [← hkl, ← hkx]
    abel
  · exact hfix x hxS hxM

/-- `max r_P d_max < R` when the completions are infinite and all equidistant (Thm 5.2.19 case (c),
the second item of `biangular_completions`). -/
theorem bif_lt {S M : Finset P} (hS : S.Nonempty) (hc : center S ∉ S) (hMS : M ⊆ S)
    (hM : ∀ x ∈ M, dist x (center S) < radius S)
    (hcom : ∀ g : P → P, Set.InjOn g S → IsPreRegular (S.image g) →
      (∀ x ∈ S, x ∉ M → g x = x) →
      (∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
        radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S) →
      ∃ lam : ℝ, ∀ x ∈ M, dist (g x) (center S) = lam)
    (hinf : ¬ (radialCompletions S M).Finite) :
    max (biRP S M) (biDmax S M) < radius S := by
  have hR : 0 < radius S := pcd_radius_pos hS hc
  rcases M.eq_empty_or_nonempty with hM0 | hMne
  · subst hM0
    exact absurd (bif_nil_finite S) hinf
  refine max_lt ?_ ?_
  · obtain ⟨T, hT, hTne⟩ := Set.Infinite.exists_notMem_finset hinf {biSlide S M (radius S)}
    simp only [radialCompletions, Set.mem_ofPred_eq] at hT
    obtain ⟨hpre, g, hinj, rfl, hfix, hray⟩ := hT
    obtain ⟨lam, hlam⟩ := hcom g hinj hpre hfix hray
    have hT := bif_slide_eq hc hfix hray hlam
    obtain ⟨m, hm⟩ := hMne
    obtain ⟨-, -, -, h3, hle⟩ := hray m hm
    rw [hlam m hm] at h3 hle
    have hne : lam ≠ radius S := by
      rintro rfl
      exact hTne (Finset.mem_singleton.2 hT)
    have hmem : lam ∈ biLams S M := by
      show _ ∧ _ ∧ _
      exact ⟨h3, hle, hT ▸ hpre⟩
    have hbdd : BddBelow (biLams S M) :=
      ⟨0, fun x hx => (div_nonneg hR.le (by norm_num)).trans hx.1⟩
    exact (csInf_le hbdd hmem).trans_lt (lt_of_le_of_ne hle hne)
  · obtain ⟨m, hm, hmax⟩ := M.exists_max_image (fun x => dist x (center S)) hMne
    refine lt_of_le_of_lt ?_ (hM m hm)
    unfold biDmax
    refine csSup_le ⟨_, m, Finset.mem_coe.2 hm, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmax x hx

/-- Thm 5.2.19 (Lemmas 5.2.14, 5.2.17, 5.2.18, case (c) p. 46): for a Biangular set, the moving
points `M' = biMov S M dir` of the selected cautious job have finitely many Pre-regular radial
completions, or (case (c)) the move goes to `SEC`, `max r_P d_max < R`, every Pre-regular radial
completion puts `M'` at one common distance, and every common distance from `max r_P d_max` up to
`R` gives a Pre-regular set. -/
theorem biangular_completions {S M : Finset P} {dir : Bool} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h1 : ucfClass S = 1)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (radialCompletions S (biMov S M dir)).Finite ∨
      (dir = true ∧
        max (biRP S (biMov S M dir)) (biDmax S (biMov S M dir)) < radius S ∧
        (∀ g : P → P, Set.InjOn g S → IsPreRegular (S.image g) →
          (∀ x ∈ S, x ∉ biMov S M dir → g x = x) →
          (∀ x ∈ biMov S M dir, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
            radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S) →
          ∃ lam : ℝ, ∀ x ∈ biMov S M dir, dist (g x) (center S) = lam) ∧
        ∀ lam : ℝ, max (biRP S (biMov S M dir)) (biDmax S (biMov S M dir)) ≤ lam →
          lam ≤ radius S → IsPreRegular (biSlide S (biMov S M dir) lam)) := by
  have hH := ucf_not_halfDisk_of_cautiousJob hjob
  have hc := bif_not_central hjob
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have hmov : ∀ N : Finset P,
      biMov S N true = N.filter fun x => dist x (center S) < radius S := fun N => by
    simp [biMov]
  rcases bi_job_cases h5 hC h1 hjob with ⟨rfl, rfl⟩ | ⟨rfl, hMS, hxy⟩ |
      ⟨rfl, e, he, heS, hE, hMe⟩ | ⟨rfl, hMS, e, he, heS, hE⟩
  · left
    have h0 : biMov S ∅ false = ∅ := by simp [biMov]
    rw [h0]
    exact bif_nil_finite S
  · left
    rw [hmov]
    exact bi_completions_finite_two h5 hC h1 hH hc ((Finset.filter_subset _ _).trans hMS)
      (fun x hx => (Finset.mem_filter.1 hx).2) hxy
  · left
    rw [hmov]
    exact bi_completions_finite_one h5 hC h1 hH hc he heS hE
      ((Finset.filter_subset _ _).trans hMe) (fun x hx => (Finset.mem_filter.1 hx).2)
  · rw [hMS, hmov]
    by_cases hfin : (radialCompletions S (S.filter fun x => dist x (center S) < radius S)).Finite
    · exact Or.inl hfin
    have hcom := bi_caseC_equidistant h5 hC h1 hH hc he heS hE
    refine Or.inr ⟨rfl, bif_lt hS hc (Finset.filter_subset _ _)
      (fun x hx => (Finset.mem_filter.1 hx).2) hcom hfin, hcom, ?_⟩
    intro lam hlam hle
    exact bi_caseC_slide h5 hC h1 hH hc he heS hE lam (le_of_max_le_left hlam) hle

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
