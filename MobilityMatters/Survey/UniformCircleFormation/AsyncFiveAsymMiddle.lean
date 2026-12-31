module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleWalkerGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameReloc

@[expose] public section

/-!
# Five robots: radial move and principal singleton relocation

Source: Flocchini2017Uniform, arXiv Theorem 5.4.3 (p. 75), asymmetric case.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, p. 75 (asymmetric case: radial move of a movable singleton, principal relocation) | `five_asym_middle` | PROVED |

Proof: `movable_class_radial_geometry` for the class `{w}` gives the intermediate set
`M = insert (antiFoot A w) (A.erase w)`: injective image of `A`, same centre, not Co-radial, not
Half-disk, `extPts M = A.erase w`, `intPts M = {antiFoot A w}`, and `{w}` relocates `I(M)`.
A single internal point makes `M` Waiting, hence Valid; the relocation to `w` (the analogy class
`{w}` of `A`) makes it Ready. The radius is read at an external point. The principal relocation
(`std_principalReloc_spec`) is `{p}` with `p = f (antiFoot A w)` on `SEC` in the sector of
`antiFoot A w`, which is the sector of `w` (same ray, `mlg_arg`). `std_relocation_valid` and
`ft_center_radius` give the projected set `insert p (A.erase w)`; `p ∉ A.erase w`
(`fr_sameSector_ne`), and `p` is a midpoint by the definition of the principal relocation.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The intermediate set after the singleton walker moves to its anti-footprint. -/
noncomputable def fiveAsymMid (A : Finset P) (w : P) : Finset P :=
  insert (antiFoot A w) (A.erase w)

/-- Geometry of the intermediate set and its principal relocation. -/
structure FiveAsymMiddle (A : Finset P) (w p : P) : Prop where
  middle_valid : IsValid (fiveAsymMid A w)
  middle_ready : IsReady (fiveAsymMid A w)
  middle_card : (fiveAsymMid A w).card = 5
  middle_center : center (fiveAsymMid A w) = center A
  middle_radius : radius (fiveAsymMid A w) = radius A
  external : extPts (fiveAsymMid A w) = A.erase w
  internal : intPts (fiveAsymMid A w) = {antiFoot A w}
  principal : principalReloc (fiveAsymMid A w) = {p}
  principal_sector : SameSector (center A) (A.erase w) w p
  projected_valid : IsValid (insert p (A.erase w))
  projected_sec : ∀ x ∈ insert p (A.erase w), OnSEC (insert p (A.erase w)) x
  projected_center : center (insert p (A.erase w)) = center A
  projected_radius : radius (insert p (A.erase w)) = radius A
  projected_card : (insert p (A.erase w)).card = 5
  midpoint : IsMidpointIn (insert p (A.erase w)) p

/-- A movable singleton has a Valid, Ready radial move with a principal singleton relocation. -/
theorem five_asym_middle {A : Finset P} {w : P} (hcard : A.card = 5) (hA : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) (hw : w ∈ A) (hmov : IsMovable A {w}) :
    ∃ p, FiveAsymMiddle A w p := by
  obtain ⟨himg, hinj, hray, hcen, hnCR, hnHD, hon, -, -, hintEq, hext, hrel⟩ :=
    movable_class_radial_geometry hA hsec hmov
  have hTM : (A \ {w}) ∪ ({w} : Finset P).image (antiFoot A) = fiveAsymMid A w := by
    unfold fiveAsymMid
    rw [Finset.sdiff_singleton_eq_erase, Finset.image_singleton, Finset.union_comm,
      ← Finset.insert_eq]
  rw [hTM] at himg hcen hnCR hnHD hon hintEq hext hrel
  rw [Finset.sdiff_singleton_eq_erase] at hext
  rw [Finset.image_singleton] at hintEq
  -- the intermediate set
  have hEr : (A.erase w).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hw]
    omega
  have hcardM : (fiveAsymMid A w).card = 5 := by
    rw [← himg, Finset.card_image_of_injOn hinj, hcard]
  have hrM : radius (fiveAsymMid A w) = radius A := by
    obtain ⟨e, he⟩ := hEr
    have h1 : OnSEC (fiveAsymMid A w) e :=
      (fc_ext_mem (show e ∈ extPts (fiveAsymMid A w) by rw [hext]; exact he)).2
    have h2 : dist e (center A) = radius A := hsec e (Finset.mem_erase.1 he).2
    unfold OnSEC at h1
    rw [hcen] at h1
    linarith
  have hWait : IsWaiting (fiveAsymMid A w) := by
    refine ⟨fun x hx hlt => ?_, fun x hx y hy => ?_⟩
    · unfold InInt3 at hlt
      have hd := dist_nonneg (x := x) (y := center (fiveAsymMid A w))
      rcases hon x hx with h | h
      · unfold OnSEC at h; linarith
      · unfold OnSEC3 at h; linarith
    · rw [hintEq, Finset.mem_singleton] at hx hy
      rw [hx, hy]
  have hMv : IsValid (fiveAsymMid A w) := ⟨by omega, hnCR, hnHD, Or.inr hWait⟩
  have hMr : IsReady (fiveAsymMid A w) := by
    refine ⟨fun x hx => (hon x hx).imp id (fun h => ?_), {w}, hrel, ?_⟩
    · unfold OnSEC3 at h; unfold InSED3; exact h.le
    · rw [hext, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hw]
      exact hmov.1
  -- the principal relocation
  obtain ⟨⟨f, hf, hPr⟩, hmid⟩ := std_principalReloc_spec hMv
  rw [hintEq, Finset.image_singleton] at hPr
  have hmemI : antiFoot A w ∈ intPts (fiveAsymMid A w) := by
    rw [hintEq]; exact Finset.mem_singleton_self _
  obtain ⟨hpOn, hss⟩ := hf.2 _ hmemI
  have hRel : IsRelocation (fiveAsymMid A w) {f (antiFoot A w)} :=
    ⟨f, hf, by rw [hintEq, Finset.image_singleton]⟩
  generalize hp : f (antiFoot A w) = p at hPr hpOn hss hRel
  refine ⟨p, ?_⟩
  -- the sector of `w`
  obtain ⟨t, ht, hxt⟩ := hray w hw
  simp only [Finset.mem_singleton_self, ite_true] at hxt
  have harg := mlg_arg ht hxt
  have hsec' : SameSector (center A) (A.erase w) w p := by
    have h := hss
    rw [hcen, hext] at h
    unfold SameSector cw at h ⊢
    rw [harg] at h
    exact h
  -- the projected set
  have hEU : extPts (fiveAsymMid A w) ∪ {p} = insert p (A.erase w) := by
    rw [hext, Finset.union_comm, ← Finset.insert_eq]
  obtain ⟨hPv, hPon⟩ := std_relocation_valid hMv hRel
  rw [hEU] at hPv hPon
  have hMne : (fiveAsymMid A w).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hPc, hPrad⟩ := ft_center_radius (T := insert p (A.erase w)) hMne
    (by rw [hext]; exact Finset.subset_insert _ _)
    (by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]; exact hpOn
      · exact (fc_ext_mem (show x ∈ extPts (fiveAsymMid A w) by rw [hext]; exact h)).2)
  have hpE : p ∉ A.erase w := by
    have h := fr_sameSector_ne hss
    rw [hext] at h
    exact h
  have hcardP : (insert p (A.erase w)).card = 5 := by
    simp [Finset.card_insert_of_notMem hpE, Finset.card_erase_of_mem hw, hcard]
  have hmidP : IsMidpointIn (insert p (A.erase w)) p := by
    rw [hPr] at hmid
    have h := hmid p (Finset.mem_singleton_self _)
    rw [hEU] at h
    exact h
  exact ⟨hMv, hMr, hcardM, hcen, hrM, hext, hintEq, hPr, hsec', hPv, hPon,
    hPc.trans hcen, hPrad.trans hrM, hcardP, hmidP⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
