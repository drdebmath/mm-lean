module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiJob
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiCount
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiNonComp
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEight
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Double-biangular completions (Lemmas 5.2.14, 5.2.20, 5.2.21)

Source: [Flocchini2017Uniform] (arXiv version), §5.2 Lemmas 5.2.3, 5.2.7, 5.2.14 (p. 44),
5.2.20, 5.2.21 and Thm 5.2.22 (pp. 47-50); §4.2.1 pp. 33-34. Subtask of #1109 (#1090 A).

`segCompletions S M dir` collects the Pre-regular sets obtained from `S` by keeping the points
outside `M` fixed and moving each point `x` of `M` along its trajectory, the segment from `x` to
its endpoint (`foot S x` on SEC for `dir = true`, Move All to SEC; `antiFoot S x` on SEC/3 for
`dir = false`, Move Walkers to SEC/3). A point of `M` already at its endpoint stays still.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 trajectories of one cautious move | `segCompletions` | DEFINITION |
| Thm 5.2.22, n ≥ 12 (Lemmas 5.2.14, 5.2.20, 5.2.21: at most one completion each) | `doubleBi_segCompletions_finite` | PROVED |
| Thm 5.2.22, n = 8 (Lemma 5.2.21: segments A, B, E, F, critical points from a(t0)) | `exists_doubleBiangular_crit8` | PROVED |
| a Double-biangular set has period 4, so `4 ∣ n` (sizes 6, 7, 9, 10, 11 carry none) | `dbf_double`, `p4s_per` | PROVED |
| a cautious job excludes Half-disk sets | `ucf_not_halfDisk_of_cautiousJob` | PROVED (in `Shared/Helpers05`) |

Proof of `doubleBi_segCompletions_finite`. `4 ∣ n` (`p4s_per`), so `n ≥ 12`. By `dbf_job` the
moving set `M` has at most `n/2` points and either (case A, Lemma 5.2.14) `dir = true` and a point
of `M` is already on `SEC`, or (case B, Lemmas 5.2.20/5.2.21) every point outside `M` is on `SEC`
and `M` is empty or one analogy class. By `dbf_sed` every completion is a radial completion
(`pfsComp`) keeping `SED`, whose movers are the points of `M` off `SEC` (`dir = true`) or `M`.
Case A: fewer than `n/2` movers, so `radial_completions_finite_of_small` (Obs. 5.2.13, Lemma
5.2.14 by counting) applies. Case B with `M = ∅`: the only completion is `S`. Case B with `M` a
class: by `dbf_exists` (counting, `n ≥ 12`) a completion either carries polygon data from four fixed
points on three marked edges, which determine it (`pfs_unique`; Lemma 5.2.21 for `n ≥ 12` and the
companion part of Lemma 5.2.14), or no marked edge holds two fixed points, the non-companion case
of Lemma 5.2.20 (`dbf_noncomp_finite`). The paper's "at most one" is weakened to finiteness, which
is all the critical rule needs.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The Pre-regular sets reachable from `S` when the points outside `M` stay fixed and each point
`x` of `M` moves along its trajectory from `x` towards `foot S x` (`dir = true`) or
`antiFoot S x` (`dir = false`). -/
def segCompletions (S M : Finset P) (dir : Bool) : Set (Finset P) :=
  {T | IsPreRegular T ∧ ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧
    (∀ x ∈ S, x ∉ M → g x = x) ∧
    ∀ x ∈ M, g x ∈ segment ℝ x (if dir then foot S x else antiFoot S x)}

/-- `ucfClass S = 2` means Double-biangular. -/
theorem dbf_double {S : Finset P} (h2 : ucfClass S = 2) : IsDoubleBiangular S := by
  unfold ucfClass at h2
  split_ifs at h2 <;> omega

/-- The movers of Move All to SEC that are already on `SEC` stay: a radial completion with the
points of `M` off `SEC` as movers is one with all of `M` as movers. -/
theorem dbf_comp_mono {S M T : Finset P} {dir : Bool} (hMS : M ⊆ S)
    (h : T ∈ pfsComp S (if dir then M.filter (fun x => ¬ OnSEC S x) else M)) :
    T ∈ pfsComp S M := by
  cases dir
  · simpa using h
  · change T ∈ pfsComp S (M.filter fun x => ¬ OnSEC S x) at h
    obtain ⟨hpre, g, hinj, hT, hfix, hray⟩ := h
    refine ⟨hpre, g, hinj, hT, fun x hx hxM => hfix x hx fun h' => hxM (Finset.mem_filter.1 h').1,
      fun x hxM => ?_⟩
    by_cases hx : OnSEC S x
    · have hgx : g x = x := hfix x (hMS hxM) fun h' => (Finset.mem_filter.1 h').2 hx
      have hd := dist_nonneg (x := x) (y := center S)
      unfold OnSEC at hx
      refine ⟨1, one_pos, by rw [hgx, one_smul], ?_, ?_⟩
      · rw [hgx, hx]; linarith
      · rw [hgx, hx]
    · exact hray x (Finset.mem_filter.2 ⟨hxM, hx⟩)

/-- Thm 5.2.22 for `n ≥ 12` (Lemma 5.2.14 when the other class is not all on SEC; Lemmas 5.2.20
and 5.2.21 when it is): the moving class of the selected cautious job of a Double-biangular set
has only finitely many Pre-regular completions along its trajectories. Sizes `6, 7, 9, 10, 11`
carry no Double-biangular set (period 4, two analogy classes); `8` is the continuum case of
Lemma 5.2.21 and is excluded here. -/
theorem doubleBi_segCompletions_finite {S M : Finset P} {dir : Bool} (h5 : 5 < S.card)
    (h8 : S.card ≠ 8) (hC : ¬ IsCoRadial S) (h2 : ucfClass S = 2)
    (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (segCompletions S M dir).Finite := by
  have hp : period S = 4 := (dbf_double h2).2.1
  have h4 := (p4s_per h5 hC hp).1
  have h12 : 12 ≤ S.card := by omega
  have hH : ¬ IsHalfDisk S := ucf_not_halfDisk_of_cautiousJob hjob
  obtain ⟨hMS, hMc2, hcase⟩ := dbf_job h5 hC h2 hjob
  have hsub : ∀ T ∈ segCompletions S M dir,
      T ∈ pfsComp S (if dir then M.filter (fun x => ¬ OnSEC S x) else M) ∧
        center T = center S ∧ radius T = radius S := fun T hT => dbf_sed h5 hC h2 hjob hT
  rcases hcase with ⟨hd, x, hxM, hxS⟩ | ⟨hF, hM0 | ⟨z, hz, hMz⟩⟩
  · -- Case A (Lemma 5.2.14): fewer than `n/2` points actually move.
    subst hd
    have hlt : (M.filter fun x => ¬ OnSEC S x).card < M.card :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hxM, not_not.2 hxS⟩)
    have hfin : (pfsComp S (M.filter fun x => ¬ OnSEC S x)).Finite :=
      radial_completions_finite_of_small (by omega) hH (by omega) (Or.inl (by omega))
    refine hfin.subset fun T hT => ?_
    exact (hsub T hT).1
  · -- Case B with no mover: the only completion is `S`.
    subst hM0
    refine (Set.finite_singleton S).subset fun T hT => ?_
    obtain ⟨-, g, -, rfl, hfix, -⟩ := hT
    rw [Set.mem_singleton_iff]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hfix w hw (by simp)]
      exact hw
    · intro hy
      exact ⟨y, hy, hfix y hy (by simp)⟩
  · -- Case B (Lemmas 5.2.20, 5.2.21): polygon data from fixed points, or non-companion.
    have hB := dbf_noncomp_finite h5 hC h2 hH hMS ⟨z, hz, hMz⟩ hF
    set D : Finset (P × P × P × P × ℕ × ℕ) :=
      S ×ˢ S ×ˢ S ×ˢ S ×ˢ Finset.range S.card ×ˢ Finset.range S.card
    refine Set.Finite.subset ((D.finite_toSet.biUnion (t := fun d =>
        {T | T ∈ pfsComp S M ∧
          pfsGood T d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2}) fun d _ => ?_).union
        hB) ?_
    · apply Set.Subsingleton.finite
      intro T1 h1 T2 h2
      exact pfs_unique (by omega) hH h1.1 h2.1 h1.2 h2.2
    · intro T hT
      obtain ⟨h1, hc, hr⟩ := hsub T hT
      have hTM : T ∈ pfsComp S M := dbf_comp_mono hMS h1
      rcases dbf_exists h12 hH hMc2 hTM with
        ⟨p1, hp1, p2, hp2, p3, hp3, p5, hp5, dj, hdj, dk, hdk, hg⟩ | hn
      · refine Set.mem_union_left _ ?_
        simp only [Set.mem_iUnion]
        refine ⟨(p1, p2, p3, p5, dj, dk), ?_, hTM, hg⟩
        simp [D, hp1, hp2, hp3, hp5, hdj, hdk]
      · exact Set.mem_union_right _ ⟨hTM, hc, hr, hn⟩

/-- Thm 5.2.22 for `n = 8` (Lemma 5.2.21, pp. 48-49: the admissible positions of the movers form
closed segments `A, B, E, F`; the critical points are computed from the mover closest to SEC and
its distance to the midpoint `a*`): an equivariant class rule on the Double-biangular sets of eight
points, with a finite envelope along one cautious move and covering every Pre-regular configuration
formed by the move. It must be a function of the current configuration. -/
theorem exists_doubleBiangular_crit8 : ∃ Ck : CritRule,
    (∀ (F : Frame) (S : Finset P), ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 →
      Ck (S.image F.toLocal) = (Ck S).image F.toLocal) ∧
    ∀ Cr : CritRule,
      (∀ S, ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 → Cr S = crHalf S ∪ Ck S) →
      ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
      ∀ (r : PlaneEventRun axes_async (localAlgo 8 tg)) {start : ℕ} {dir : Bool}
        {movers : Finset (Fin 8)}, FrozenAt r start → ucfClass (cfgAt r start) = 2 →
        (∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t, Function.Injective (r.posAt s)) → Ck (cfgAt r t) ⊆ B) ∧
        ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t + 1, Function.Injective (r.posAt s)) →
          IsPreRegular (cfgAt r (t + 1)) →
          ∀ s, start ≤ s → s ≤ t → cfgAt r (t + 1) ⊆ Cr (cfgAt r s) := by
  exact dbc8_crit

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
