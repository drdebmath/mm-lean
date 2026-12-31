module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggardAnchor
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyType
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyOrdConn
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyClosed

@[expose] public section

/-!
# Uniform circle formation in ASYNC, n = 6 companion continuum: the levels form a closed interval

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54 and Lemma 5.2.31 pp. 54-55
(intervals `aa'`, `bb'`). Subtask of #1185 (G2, handoff outline (iii) converse construction of
the intermediate hexagons and (iv) compactness).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.30: the levels of each mover form a nondegenerate closed interval | `sixFamily_levels` | PROVED from subtasks #1238-#1242 (`sixFamily_type` U, `sixLevels_ordConnected` V, `sixLevels_isClosed` W, all proved) |
| levels lie in the window `[radius S / 3, radius S]` | `sl_window` | PROVED |
| infinitely many companion completions give infinitely many levels | `sl_infinite` | PROVED |

Proof: the levels are bounded by the window (`sl_window`), closed (piece W) and order-connected
(piece V) given the common hexagon type (piece U, `sixFamily_type`); infinite because the
non-companion completions are finite (`sixNonCompanion_finite`) and only finitely many companion
completions pass through a fixed moved point (`sixCompanion_anchor_finite`, `sl_infinite`). A
nonempty, bounded, closed, order-connected set is `Icc (sInf) (sSup)`; two distinct levels give
`lo < hi`, the window gives `0 < lo`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Every level of a companion completion lies in the radial window. -/
theorem sl_window {S M : Finset P} {u : ℝ} {m : P} (hu : u ∈ sixLevels S M m) :
    radius S / 3 ≤ u ∧ u ≤ radius S := by
  obtain ⟨T, hT, p, hp, -, -, rfl⟩ := hu
  obtain ⟨⟨-, g, -, hTe, hfix, hray⟩, -⟩ := hT
  obtain ⟨hpT, hpS⟩ := Finset.mem_sdiff.1 hp
  rw [hTe] at hpT
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hpT
  have hxM : x ∈ M := by
    by_contra hxM
    apply hpS
    rw [hfix x hx hxM]
    exact Finset.mem_sdiff.2 ⟨hx, hxM⟩
  obtain ⟨k, -, -, h1, h2⟩ := hray x hxM
  exact ⟨h1, h2⟩

/-- Infinitely many radial completions give infinitely many levels of each mover. -/
theorem sl_infinite {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) {m : P} (hm : m ∈ M) :
    (sixLevels S M m).Infinite := by
  intro hfin
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hRpos : 0 < radius S := pcd_radius_pos hSne hcen
  obtain ⟨hH, hMc⟩ := apf_job hjob
  have hinjα := apf_alpha_inj h4 hSne
  have hMS : M ⊆ S := by
    rcases hMc with h | h <;> rw [h]
    · exact (apf_select hinjα h4).1
    · exact (apf_walker hSne hC hcen hinjα).1
  have hmS : m ∈ S := hMS hm
  have hmz : 0 < dist m (center S) := dist_pos.2 (fun h => hcen (by rw [← h]; exact hmS))
  have hmz' : dist m (center S) ≠ 0 := hmz.ne'
  have hcomp : ¬ (sixCompanion S M).Finite := by
    intro hc
    apply hinf
    refine Set.Finite.subset ((sixNonCompanion_finite h6 hC h4 hjob).union hc) ?_
    intro T hT
    by_cases h : OnMarkedEdge T (T \ (S \ M))
    · exact Or.inr ⟨hT, h⟩
    · exact Or.inl ⟨hT, h⟩
  apply hcomp
  have hpts : ((fun u : ℝ => center S + (u / dist m (center S)) • (m - center S)) ''
      sixLevels S M m).Finite := hfin.image _
  refine Set.Finite.subset (hpts.biUnion
    (t := fun p => {T | T ∈ sixCompanion S M ∧ p ∈ T \ (S \ M)})
    fun p _ => sixCompanion_anchor_finite h6 hC h4 hjob p) ?_
  intro T hT
  obtain ⟨⟨-, g, hinj, hTe, hfix, hray⟩, -⟩ := id hT
  obtain ⟨k, hk, hkx, h1, h2⟩ := hray m hm
  have hqT : g m ∈ T := by
    rw [hTe]
    exact Finset.mem_image_of_mem g hmS
  have hqS : g m ∉ S \ M := by
    intro h
    obtain ⟨hyS, hyM⟩ := Finset.mem_sdiff.1 h
    have e := hinj (Finset.mem_coe.2 hyS) (Finset.mem_coe.2 hmS) (hfix _ hyS hyM)
    rw [e] at hyM
    exact hyM hm
  have hqz : g m ≠ center S := by
    intro h
    rw [h, dist_self] at h1
    linarith
  have hqmem : g m ∈ T \ (S \ M) := Finset.mem_sdiff.2 ⟨hqT, hqS⟩
  have hlev : dist (g m) (center S) ∈ sixLevels S M m :=
    ⟨T, hT, g m, hqmem, hqz, ⟨k, hk.le, by rw [← hkx]; abel⟩, rfl⟩
  have hd : dist (g m) (center S) = k * dist m (center S) := by
    rw [dist_eq_norm, hkx, norm_smul, Real.norm_of_nonneg hk.le, dist_eq_norm]
  have hk' : dist (g m) (center S) / dist m (center S) = k := by
    rw [hd]
    field_simp
  have hpt : center S + (dist (g m) (center S) / dist m (center S)) • (m - center S) = g m := by
    rw [hk', ← hkx]
    abel
  exact Set.mem_iUnion₂.2 ⟨g m, ⟨dist (g m) (center S), hlev, hpt⟩, hT, hqmem⟩

/-- n = 6, class 4, infinitely many radial completions: the levels of each mover in the companion
completions form a nondegenerate closed interval `[lo, hi]`, `0 < lo`. Paper route: the
supporting hexagons of companion completions are one homothety family; the feasible scales are an
intersection of closed intervals (closed segments, window `[R/3, R]`) and the level is affine in
the scale; nondegenerate because a completion is determined by one moved point
(`sixCompanion_anchor_finite`) and the non-companion completions are finite
(`sixNonCompanion_finite`). -/
theorem sixFamily_levels {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite)
    {m : P} (hm : m ∈ M) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ sixLevels S M m = Set.Icc lo hi := by
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hRpos : 0 < radius S := pcd_radius_pos hSne hcen
  obtain ⟨φ0, A1, A2, hU⟩ := sixFamily_type h6 hC h4 hjob hinf
  have hclosed := sixLevels_isClosed h6 hC h4 hjob hinf hU hm
  have hord := sixLevels_ordConnected h6 hC h4 hjob hinf hU hm
  have hinfl := sl_infinite h6 hC h4 hjob hinf hm
  have hne : (sixLevels S M m).Nonempty := hinfl.nonempty
  have hbb : BddBelow (sixLevels S M m) := ⟨radius S / 3, fun u hu => (sl_window hu).1⟩
  have hba : BddAbove (sixLevels S M m) := ⟨radius S, fun u hu => (sl_window hu).2⟩
  have hlo : sInf (sixLevels S M m) ∈ sixLevels S M m := hclosed.csInf_mem hne hbb
  have hhi : sSup (sixLevels S M m) ∈ sixLevels S M m := hclosed.csSup_mem hne hba
  have hlo_pos : radius S / 3 ≤ sInf (sixLevels S M m) :=
    le_csInf hne fun u hu => (sl_window hu).1
  obtain ⟨x, hx, y, hy, hxy⟩ := hinfl.nontrivial
  refine ⟨sInf (sixLevels S M m), sSup (sixLevels S M m), by linarith, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hxy with h | h
    · have h1 := csInf_le hbb hx
      have h2 := le_csSup hba hy
      linarith
    · have h1 := csInf_le hbb hy
      have h2 := le_csSup hba hx
      linarith
  · refine Set.Subset.antisymm (fun u hu => ⟨csInf_le hbb hu, le_csSup hba hu⟩) ?_
    exact hord.out hlo hhi

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
