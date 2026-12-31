module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourJob

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the cautious job of a Double-biangular set (Thm 5.2.22)

Source: [Flocchini2017Uniform] (arXiv version), proof of Thm 5.2.22 pp. 49-50 (only one analogy
class moves; Move All to SEC lets a class with an internal point move while the other class is not
all on SEC only if some of its robots are already on SEC, Obs. 4.1.1; Move Walkers to SEC/3 assumes
the other class on SEC, Obs. 4.1.19), §4.2 pp. 33-35 (`selectC`, `extClass`, `stdWalker`).
Subtask of #1127 (#1109).

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.22 proof, the moving class and its two cases | `dbf_job` | PROVED |

Proof: `ucfClass S = 2` gives `¬ IsBiangular S` and `IsDoubleBiangular S` (period 4, two
analogy classes). Strong classes have `n/4` points (`pjc_card_mul`) and an analogy class is one
or two strong classes (`pjc_analogy_card`); two classes cover `S` (`dbj_two`), so both have
`n/2` points (`dbj_card`). Move All to SEC (`dir = true`, `dbj_job`): `selectC S` is the
`extClass` of the analogy classes (a class containing an external point, `dbj_ext`), or else the
`pickClass`; a picked class with no point on SEC leaves the external points (`eqc_sec_pt`) in the
other class, which then lies on SEC (otherwise `extClass` would not be `none`); an empty pick
means no class has a point off SEC (`dbj_pick_empty`, all classes have the same size). Move
Walkers to SEC/3 (`dir = false`): `intPts S ⊆ stdWalker S`, and the walkers are empty or one
analogy class (`pjc_walker`, centre not in `S` by `pcd_job`). Helpers `dbj_*`. Axioms: propext,
Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The moving set and direction of a cautious job: Move All to SEC, or the walkers towards
SEC/3 when every internal point is a walker. -/
theorem dbj_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    (dir = true ∧ M = selectC S) ∨
      (dir = false ∧ M = stdWalker S ∧ intPts S ⊆ stdWalker S) := by
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h <;> first
    | (cases h; done)
    | (cases h; exact Or.inl ⟨rfl, rfl⟩)
    | (cases h; exact Or.inr ⟨rfl, rfl, by assumption⟩)

/-- With two analogy classes, every point is analogous to one of two non-analogous points. -/
theorem dbj_two {S : Finset P} (hnum : numClasses S = 2) {x y w : P} (hx : x ∈ S) (hy : y ∈ S)
    (hw : w ∈ S) (hxy : mu S x ≠ mu S y) : mu S w = mu S x ∨ mu S w = mu S y := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  have hsub : (insert (mu S x) (insert (mu S y) ({mu S w} : Finset (List ℝ)))) ⊆ S.image (mu S) := by
    intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl
    · exact Finset.mem_image_of_mem _ hx
    · exact Finset.mem_image_of_mem _ hy
    · exact Finset.mem_image_of_mem _ hw
  have h3 : (insert (mu S x) (insert (mu S y) ({mu S w} : Finset (List ℝ)))).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hxy, Ne.symm h1, Ne.symm h2, rfl⟩
  have := Finset.card_le_card hsub
  unfold numClasses at hnum
  omega

/-- Both analogy classes of a Double-biangular set have `n/2` points. -/
theorem dbj_card {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hD : IsDoubleBiangular S) {x : P} (hx : x ∈ S) :
    2 * (analogyClass S x).card = S.card := by
  have hD' : IsBiPeriodic S ∧ period S = 4 ∧ numClasses S = 2 := hD
  obtain ⟨-, hp, hnum⟩ := hD'
  have hcard : S.card = 4 * (strongClass S x).card := by rw [← hp]; exact pjc_card_mul hC hx
  rcases pjc_analogy_card hC hx with h | h
  · exfalso
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ∉ analogyClass S x := by
      by_contra hno
      have hsub : S ⊆ analogyClass S x := fun y hy => by_contra fun h' => hno ⟨y, hy, h'⟩
      have := Finset.card_le_card hsub
      omega
    have hxy : mu S x ≠ mu S y := fun e => hyx (Finset.mem_filter.2 ⟨hy, e.symm⟩)
    have hsub : S ⊆ analogyClass S x ∪ analogyClass S y := by
      intro w hw
      rcases dbj_two hnum hx hy hw hxy with e | e
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, e⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, e⟩)
    have hy2 : (analogyClass S y).card ≤ 2 * (strongClass S x).card := by
      rw [← pjc_sc_card hC hx hy]
      rcases pjc_analogy_card hC hy with e | e <;> omega
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  · omega

theorem dbj_ext {cls : P → Finset P} {S C : Finset P} (h : extClass cls S = some C) :
    (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y := by
  unfold extClass at h
  split_ifs at h with hh
  have e := Option.some.inj h
  subst e
  exact Classical.choose_spec hh

theorem dbj_pick_empty {S : Finset P} {Q : Finset P → Prop} (h : pickClass S Q = ∅) :
    ∀ x ∈ S, ¬ Q (analogyClass S x) := by
  intro x hx hQ
  unfold pickClass at h
  split_ifs at h with hne
  · obtain ⟨z, hz, hzm⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hne.image (mu S)))
    have hmem : z ∈ (∅ : Finset P) := by
      rw [← h]; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1, hzm⟩
    simp at hmem
  · exact hne ⟨x, Finset.mem_filter.2 ⟨hx, hQ⟩⟩

/-- The moving set `M` of the cautious job of a Double-biangular set is contained in `S`, has at
most `n/2` points, and either (`dir = true`, Move All to SEC) some point of `M` is already on
`SEC` (the Lemma 5.2.14 case), or every point outside `M` is on `SEC` and `M` is empty or one
analogy class (the Lemma 5.2.20 / 5.2.21 case). -/
theorem dbf_job {S M : Finset P} {dir : Bool} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    M ⊆ S ∧ 2 * M.card ≤ S.card ∧
      ((dir = true ∧ ∃ x ∈ M, OnSEC S x) ∨
        ((∀ x ∈ S, x ∉ M → OnSEC S x) ∧ (M = ∅ ∨ ∃ z ∈ S, M = analogyClass S z))) := by
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have hc : center S ∉ S := (pcd_job hjob).1
  have hB : ¬ IsBiangular S := by
    intro h; unfold ucfClass at h2; split_ifs at h2; simp_all
  have hD : IsDoubleBiangular S := by
    by_contra h; unfold ucfClass at h2; split_ifs at h2 <;> simp_all
  have hcardA : ∀ x ∈ S, 2 * (analogyClass S x).card = S.card := fun x hx =>
    dbj_card h5 hC hD hx
  have hnum : numClasses S = 2 := (show IsBiPeriodic S ∧ period S = 4 ∧ numClasses S = 2 from hD).2.2
  rcases dbj_job hjob with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hsub⟩
  · obtain ⟨C, hext, hsC⟩ | ⟨hext, hsP⟩ :
        (∃ C, extClass (analogyClass S) S = some C ∧ selectC S = C) ∨
        (extClass (analogyClass S) S = none ∧ selectC S = pickClass S fun C =>
          (∃ y ∈ C, ¬ OnSEC S y) ∧
            ∀ z ∈ S, (∃ y ∈ analogyClass S z, ¬ OnSEC S y) →
              C.card ≤ (analogyClass S z).card) := by
      unfold selectC
      rw [ite_eq_right hB, ite_eq_left hD]
      cases extClass (analogyClass S) S with
      | none => exact Or.inr ⟨rfl, rfl⟩
      | some C => exact Or.inl ⟨C, rfl, rfl⟩
    · -- an `extClass`: a class containing an external point
      obtain ⟨⟨e, heE, rfl⟩, -, -⟩ := dbj_ext hext
      obtain ⟨heS, heon⟩ := fc_ext_mem heE
      rw [hsC]
      exact ⟨Finset.filter_subset _ _, (hcardA e heS).le,
        Or.inl ⟨rfl, e, Finset.mem_filter.2 ⟨heS, rfl⟩, heon⟩⟩
    · rw [hsP]
      rcases pickClass_eq_empty_or_analogyClass S (fun C => (∃ y ∈ C, ¬ OnSEC S y) ∧
          ∀ z ∈ S, (∃ y ∈ analogyClass S z, ¬ OnSEC S y) →
            C.card ≤ (analogyClass S z).card) with hP | ⟨z, hz, -, hPz⟩
      · rw [hP]
        refine ⟨Finset.empty_subset _, by simp, Or.inr ⟨fun x hx _ => ?_, Or.inl rfl⟩⟩
        by_contra hxo
        refine dbj_pick_empty hP x hx ⟨⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩, hxo⟩, fun z hz _ => ?_⟩
        have h1 := hcardA x hx
        have h2 := hcardA z hz
        omega
      · rw [hPz]
        refine ⟨Finset.filter_subset _ _, (hcardA z hz).le, ?_⟩
        by_cases hon : ∃ x ∈ analogyClass S z, OnSEC S x
        · exact Or.inl ⟨rfl, hon⟩
        · refine Or.inr ⟨fun x hx hxM => ?_, Or.inr ⟨z, hz, rfl⟩⟩
          by_contra hxo
          have hzx : mu S z ≠ mu S x := fun e => hxM (Finset.mem_filter.2 ⟨hx, e.symm⟩)
          have hother : ∀ y ∈ S, OnSEC S y → mu S y = mu S x := by
            intro y hy hyon
            rcases dbj_two hnum hz hx hy hzx with e | e
            · exact absurd ⟨y, Finset.mem_filter.2 ⟨hy, e⟩, hyon⟩ hon
            · exact e
          obtain ⟨e, heS, heon⟩ := eqc_sec_pt hS
          have heA : e ∈ analogyClass S x := Finset.mem_filter.2 ⟨heS, hother e heS heon⟩
          have hsome := fc_extClass_some (cls := analogyClass S) (S := S) (C := analogyClass S x)
            (fun a b h => fc_analogy_uniq S a b h)
            ⟨⟨e, Finset.mem_filter.2 ⟨heS, heon⟩, (fc_analogy_uniq S x e heA).symm⟩,
              fun y hy => by
                obtain ⟨hyS, hyon⟩ := fc_ext_mem hy
                exact Finset.mem_filter.2 ⟨hyS, hother y hyS hyon⟩,
              ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩, hxo⟩⟩
          rw [hext] at hsome
          cases hsome
  · have hout : ∀ x ∈ S, x ∉ stdWalker S → OnSEC S x := fun x hx hxM =>
      by_contra fun hxo => hxM (hsub (Finset.mem_filter.2 ⟨hx, hxo⟩))
    rcases pjc_walker hS hC hc with hW | ⟨z, hz, hW⟩
    · refine ⟨by rw [hW]; exact Finset.empty_subset _, by rw [hW]; simp,
        Or.inr ⟨hout, Or.inl hW⟩⟩
    · refine ⟨by rw [hW]; exact Finset.filter_subset _ _, by rw [hW]; exact (hcardA z hz).le,
        Or.inr ⟨hout, Or.inr ⟨z, hz, hW⟩⟩⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
