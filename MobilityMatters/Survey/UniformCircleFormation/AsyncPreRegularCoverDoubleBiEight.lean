module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicCrit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiJob
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiSED
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiNonComp
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightRun
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the n = 8 Double-biangular critical rule (Lemma 5.2.21)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.21 pp. 48-49 (n = 8: the admissible
positions of the movers form closed segments `A, B, E, F`; critical points from the mover closest
to SEC and its distance to the midpoint `a*`), Lemmas 5.2.14, 5.2.20 and Thm 5.2.22 pp. 44-50,
§4.2.1 pp. 33-34, Thms 5.1.2, 5.1.4. Subtask of #1127 (#1109).

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.22 for n = 8 (Lemmas 5.2.14, 5.2.20, 5.2.21) | `dbc8_crit` | PROVED (uses `d8_comp_finite` #1345, `d8_run_mono`/`d8_run_cover` #1346, `d8_sel_frame` #1347, `dbf_job` #1278, `dbf_sed` #1279, `dbf_noncomp_finite` #1281) |
| Thm 5.2.22, n = 8: the selected completions are finite | `d8_sel_finite` | PROVED |

The rule is `Ck8 S = pcritOf (d8_sel S)` (`AsyncPreRegularCoverDoubleBiEightCore`): the points of
the Pre-regular completions, along the trajectories of the current cautious job, that are
non-companion (Lemma 5.2.20), flat (the paper's `{a*, b*, c, d, e*, f*, g, h}`) or have the
current lead, the least distance of a mover to its endpoint (the paper's
`{a(t), b2, c, d, e1, f1, g, h}` from the mover closest to SEC). It is a function of the current
configuration. `d8_sel_finite` follows the case split of `dbf_job`: case A (`dir = true`, a mover
on SEC) by `radial_completions_finite_of_small` (Lemma 5.2.14), no mover trivially, case B by
`dbf_noncomp_finite` (Lemma 5.2.20) and `d8_comp_finite` (Lemma 5.2.21, the continuum cut to a
finite set by the lead). Equivariance is `d8_sel_frame` with `pcrit_of_frame`; the envelope is the
value at the start (`d8_run_mono`); the cover is `d8_run_cover` with `pcrit_cover`. Helpers
`d8_pcrit_sub`, `d8_comp_mono` copy `dbc_pcrit_sub`, `dbf_comp_mono` (their files import this one);
`ucf_not_halfDisk_of_cautiousJob` is in `Shared/Helpers05`. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Monotonicity of `pcritOf`: if `A ⊆ A'` and `A'` is finite, the critical points of `A` lie among those of `A'`. Used to bound the envelope at time `t` by the value at the start of the move (`dbc8_crit`). -/
theorem d8_pcrit_sub {A A' : Set (Finset P)} (hA' : A'.Finite) (h : A ⊆ A') :
    pcritOf A ⊆ pcritOf A' := by
  intro x hx
  unfold pcritOf at hx
  split_ifs at hx with hf
  · rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨T, hT, hxT⟩ : ∃ T ∈ A, x ∈ T := hx
    exact pcrit_cover hA' (h hT) hxT
  · exact absurd hx (Finset.notMem_empty x)

/-- Completions for the reduced mover set (the movers off SEC when `dir = true`, else `M`) are completions for `M` when `M ⊆ S`: movers on SEC are fixed by the map and trivially satisfy the ray condition with scale 1 (their distance to the centre equals the radius). Lets `d8_sel_finite` compare the selected completions with `pfsComp S M`. Copy of `dbc_pcrit_sub`'s companion `dbf_comp_mono`. -/
theorem d8_comp_mono {S M T : Finset P} {dir : Bool} (hMS : M ⊆ S)
    (h : T ∈ pfsComp S (if dir then M.filter (fun x => ¬ OnSEC S x) else M)) :
    T ∈ pfsComp S M := by
  cases dir
  · simpa using h
  · simp only [↓reduceIte] at h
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

/-- For an 8-point, non-co-radial configuration `S` of class 2 (Double-biangular), the set `d8_sel S` of selected Pre-regular completions is finite. Follows the case split of `dbf_job`: no job gives the empty set; case A (`dir = true`, a mover on SEC) reduces to the radial completions of the movers off SEC (Lemma 5.2.14); a job with all movers fixed gives `{S}`; case B is the union of the non-companion completions (`dbf_noncomp_finite`, Lemma 5.2.20) and the flat or lead-minimal ones (`d8_comp_finite`, Lemma 5.2.21). Ensures `pcritOf (d8_sel S)` is a genuine finite set of points. -/
theorem d8_sel_finite {S : Finset P} (h8 : S.card = 8) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) : (d8_sel S).Finite := by
  unfold d8_sel
  rcases hjob : cautiousJob stdWalker stdFinish S with _ | ⟨dir, M⟩
  · exact Set.finite_empty
  show (d8_selOf S M dir).Finite
  have hH : ¬ IsHalfDisk S := ucf_not_halfDisk_of_cautiousJob hjob
  obtain ⟨hMS, hMc2, hcase⟩ := dbf_job (by omega) hC h2 hjob
  have hsub : ∀ T ∈ d8_selOf S M dir,
      T ∈ pfsComp S (if dir then M.filter (fun x => ¬ OnSEC S x) else M) ∧
        center T = center S ∧ radius T = radius S := fun T hT => dbf_sed (by omega) hC h2 hjob hT.1
  rcases hcase with ⟨hd, x, hxM, hxS⟩ | ⟨hF, hM0 | ⟨z, hz, hMz⟩⟩
  · subst hd
    have hlt : (M.filter fun x => ¬ OnSEC S x).card < M.card :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hxM, not_not.2 hxS⟩)
    have hfin : (pfsComp S (M.filter fun x => ¬ OnSEC S x)).Finite :=
      radial_completions_finite_of_small (by omega) hH (by omega) (Or.inl (by omega))
    refine hfin.subset fun T hT => ?_
    have h1 := (hsub T hT).1
    simpa only [↓reduceIte] using h1
  · subst hM0
    refine (Set.finite_singleton S).subset fun T hT => ?_
    obtain ⟨⟨-, g, -, rfl, hfix, -⟩, -⟩ := hT
    rw [Set.mem_singleton_iff]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hfix w hw (by simp)]
      exact hw
    · intro hy
      exact ⟨y, hy, hfix y hy (by simp)⟩
  · have hB := dbf_noncomp_finite (by omega) hC h2 hH hMS ⟨z, hz, hMz⟩ hF
    have hK := d8_comp_finite dir h8 hC h2 hH hMS ⟨z, hz, hMz⟩ hF
    refine (hB.union hK).subset fun T hT => ?_
    obtain ⟨h1, hc, hr⟩ := hsub T hT
    have hTM : T ∈ pfsComp S M := d8_comp_mono hMS h1
    by_cases hn : d8_nc S M T
    · exact Set.mem_union_left _ ⟨hTM, hc, hr, hn⟩
    · rcases hT.2 with h | h | h
      · exact absurd h hn
      · exact Set.mem_union_right _ ⟨hTM, hc, hr, hn, Or.inl h⟩
      · exact Set.mem_union_right _ ⟨hTM, hc, hr, hn, Or.inr h⟩

theorem d8_card {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo 8 tg)} {s : ℕ}
    (h : Function.Injective (r.posAt s)) : (cfgAt r s).card = 8 := by
  unfold cfgAt
  rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

/-- Thm 5.2.22 for `n = 8`: an equivariant class rule on the Double-biangular sets of eight points,
a function of the current configuration, with a finite envelope along one cautious move and
covering every Pre-regular configuration formed by the move. -/
theorem dbc8_crit : ∃ Ck : CritRule,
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
  have hfin : ∀ S : Finset P, ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 →
      (d8_sel S).Finite := fun S hC h2 h8 => d8_sel_finite h8 hC h2
  refine ⟨fun S => pcritOf (d8_sel S), fun F S hC h2 h8 => ?_, ?_⟩
  · show pcritOf (d8_sel (S.image F.toLocal)) = (pcritOf (d8_sel S)).image F.toLocal
    rw [d8_sel_frame F hC h2 h8, pcrit_of_frame]
  intro Cr hCr tg hG r start dir movers hF h2
  have hCr' : ∀ S, ¬ IsCoRadial S → ucfClass S = 2 → S.card = 8 →
      Cr S = crHalf S ∪ pcritOf (d8_sel S) := hCr
  -- facts at an instant `s` of the move
  have hat : ∀ {t s : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
      (∀ s ≤ t, Function.Injective (r.posAt s)) → start ≤ s → s ≤ t →
      (cfgAt r s).card = 8 ∧ ¬ IsCoRadial (cfgAt r s) ∧ ucfClass (cfgAt r s) = 2 := by
    intro t s hP hI h1 h2'
    refine ⟨d8_card (hI s h2'), (pcd_job (hP.2 s h1 h2').1).2, ?_⟩
    rw [ucfClass_prefix hP hI h1 h2', h2]
  refine ⟨⟨pcritOf (d8_sel (cfgAt r start)), fun {t} hP hI => ?_⟩, fun {t} hP hI hPre s h1 h2' => ?_⟩
  · obtain ⟨h8, hC, h20⟩ := hat hP hI le_rfl hP.1
    exact d8_pcrit_sub (hfin _ hC h20 h8) (d8_run_mono hfin hCr' hG r hF h2 hP hI)
  · have hI' : ∀ s ≤ t, Function.Injective (r.posAt s) := fun s hs => hI s (by omega)
    obtain ⟨h8, hC, h2s⟩ := hat hP hI' h1 h2'
    rw [hCr' _ hC h2s h8]
    exact (pcrit_cover (hfin _ hC h2s h8)
      (d8_run_cover hfin hCr' hG r hF h2 hP hI hPre h1 h2')).trans Finset.subset_union_right

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
