module

public import MobilityMatters.Survey.Gathering.NakaiLineEval2

@[expose] public section

/-!
# Nakai et al., three robots: sharp outcomes in the gathering modes

`proof/gathering-lights-async.md` §8, step 3.  The outcomes that drive the gathering modes forward:
in `GPa` an S robot turns E while an M robot is around, and an M robot off the E point heads for it
once no S is left; in `GPb` an S end robot turns M once no end robot shows E, and an M end robot off
the midpoint heads for it once no S is left.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

variable {cf : Cf1}

/-- If some robot shows S, some robot shows M and some robot shows E in `cf`, then the colour set
`colset1 cf` is `{cS, cM, cE}`. Used in `eval_GPa_SM` and `eval_GPb_S`. -/
theorem colset1_SME (hS : ∃ j, (cf j).2 = cS) (hM : ∃ j, (cf j).2 = cM) (hE : ∃ j, (cf j).2 = cE) :
    colset1 cf = {cS, cM, cE} := by
  rcases colset1_cases cf with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, hc⟩
  · exact absurd hM h
  · exact absurd hS h
  · exact absurd hS h
  · exact absurd hE h
  · exact absurd hM h
  · exact absurd hS h
  · exact hc

/-- If no robot shows S, some robot shows M and some robot shows E in `cf`, then the colour set
`colset1 cf` is `{cM, cE}`. Used in `eval_GPa_M_far`. -/
theorem colset1_ME (hS : ¬ ∃ j, (cf j).2 = cS) (hM : ∃ j, (cf j).2 = cM) (hE : ∃ j, (cf j).2 = cE) :
    colset1 cf = {cM, cE} := by
  rcases colset1_cases cf with ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, hc⟩ | ⟨h, -⟩
  · exact absurd h hS
  · exact absurd hE h
  · exact absurd hM h
  · exact absurd h hS
  · exact absurd h hS
  · exact hc
  · exact absurd h hS

/-- `GPa`: with an M robot around, an S robot (on `g`) turns E. -/
theorem eval_GPa_SM {g : ℝ} (hE : ∃ j, (cf j).2 = cE) (hEg : ∀ j, (cf j).2 = cE → (cf j).1 = g)
    (hSg : ∀ j, (cf j).2 = cS → (cf j).1 = g) (hM : ∃ j, (cf j).2 = cM) {i : Fin 3}
    (hi : (cf i).2 = cS) (b : Bool) : lumi1 cf i b = (cE, g) := by
  have hpts : ptsOf cf cE = {g} := by
    apply ptsOf_eq; intro x; simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; obtain ⟨j, hj⟩ := hE; exact ⟨j, hj, hEg j hj⟩
    · rintro ⟨j, hj, rfl⟩; exact hEg j hj
  have hSE : ((occ1 cf).filter fun x => cS ∈ colsAt1 cf x ∨ cE ∈ colsAt1 cf x).card = 1 := by
    rw [filterSE_eq, hpts]
    have : ptsOf cf cS ⊆ {g} := by
      intro x hx; obtain ⟨j, hj, rfl⟩ := mem_ptsOf.1 hx; rw [hSg j hj]; simp
    rw [Finset.union_eq_right.2 this, Finset.card_singleton]
  rw [lumi1_SME (colset1_SME ⟨i, hi⟩ hM hE), if_pos ⟨hSE, hi⟩, hSg i hi]

/-- `GPa`: with no S left, an M robot off the E point `g` heads for it. -/
theorem eval_GPa_M_far {g : ℝ} (hE : ∃ j, (cf j).2 = cE) (hEg : ∀ j, (cf j).2 = cE → (cf j).1 = g)
    (hnS : ¬ ∃ j, (cf j).2 = cS) {i : Fin 3} (hi : (cf i).2 = cM) (hx : (cf i).1 ≠ g) (b : Bool) :
    lumi1 cf i b = (cM, g) := by
  have hpts : ptsOf cf cE = {g} := by
    apply ptsOf_eq; intro x; simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; obtain ⟨j, hj⟩ := hE; exact ⟨j, hj, hEg j hj⟩
    · rintro ⟨j, hj, rfl⟩; exact hEg j hj
  have hnum : num1 cf cE = 1 := by rw [num1_eq, hpts, Finset.card_singleton]
  have hpE : pE1 cf = g := by rw [pE1, ePts1_eq, hpts, avg1_singleton]
  have hk : 2 ≤ (occ1 cf).card := by
    obtain ⟨j, hj⟩ := hE
    have : ({(cf i).1, g} : Finset ℝ) ⊆ occ1 cf := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_occ1 cf i
      · rw [← hEg j hj]; exact mem_occ1 cf j
    have := Finset.card_le_card this
    rwa [Finset.card_pair hx] at this
  rw [lumi1_ME (colset1_ME hnS ⟨i, hi⟩ hE), if_pos ⟨hnum, hk⟩, hpE, if_pos hx, hi]

/-- `GPb`: an S end robot turns M once no end robot shows E. -/
theorem eval_GPb_S {a j c : Fin 3} (haj : a ≠ j) (hac : a ≠ c) (hjc : j ≠ c) {L R : ℝ} (hLR : L < R)
    (hjE : (cf j).2 = cE) (hjx : (cf j).1 = (L + R) / 2) (haL : (cf a).1 = L) (hcR : (cf c).1 = R)
    (haE : (cf a).2 ≠ cE) (hcE : (cf c).2 ≠ cE) {i : Fin 3} (hij : i ≠ j) (hi : (cf i).2 = cS)
    (b : Bool) : lumi1 cf i b = (cM, (cf i).1) := by
  set m := (L + R) / 2 with hm
  have hLm : L < m := by rw [hm]; linarith
  have hmR : m < R := by rw [hm]; linarith
  obtain ⟨hlo, hhi, hk, hends, hinner, hLi, hMi, hRi⟩ := conf3 haj hac hjc haL hjx hcR hLm hmR
  have hall : ∀ k, k = a ∨ k = j ∨ k = c := fun k => fin3_third haj hac.symm hjc.symm k
  have hcL := colsAt1_single haL hLi
  have hcR' := colsAt1_single hcR hRi
  have hcm := colsAt1_single hjx hMi
  rw [hjE] at hcm
  have hend : (cf i).1 ∈ ends1 cf := by
    rw [hends]; rcases hall i with rfl | rfl | rfl
    · rw [haL]; simp
    · exact absurd rfl hij
    · rw [hcR]; simp
  have hk2 : ¬ (occ1 cf).card = 2 := by rw [hk]; decide
  have hinE : ∀ x ∈ inner1 cf, colsAt1 cf x = {cE} := by rw [hinner]; simpa using hcm
  by_cases hM : ∃ k, (cf k).2 = cM
  · have hSE : ((occ1 cf).filter fun x => cS ∈ colsAt1 cf x ∨ cE ∈ colsAt1 cf x).card ≠ 1 := by
      rw [filterSE_eq]
      have h1 : (cf i).1 ∈ ptsOf cf cS ∪ ptsOf cf cE := Finset.mem_union_left _ (mem_ptsOf.2 ⟨i, hi, rfl⟩)
      have h2 : m ∈ ptsOf cf cS ∪ ptsOf cf cE := Finset.mem_union_right _ (mem_ptsOf.2 ⟨j, hjE, hjx⟩)
      have hne : (cf i).1 ≠ m := by
        rcases hall i with rfl | rfl | rfl
        · rw [haL]; exact hLm.ne
        · exact absurd rfl hij
        · rw [hcR]; exact hmR.ne'
      intro h; exact hne (Finset.card_le_one.1 h.le _ h1 _ h2)
    have hnoE : ∀ x ∈ ends1 cf, cE ∉ colsAt1 cf x := by
      rw [hends]; simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      rw [hcL, hcR']; simp only [Finset.mem_singleton]
      exact ⟨fun h => haE h.symm, fun h => hcE h.symm⟩
    rw [lumi1_SME (colset1_SME ⟨i, hi⟩ hM ⟨j, hjE⟩), if_neg (fun h => hSE h.1),
      if_pos ⟨hk, hinE, hend, hi, hnoE⟩]
  · -- both ends show S
    have hS2 : ∀ k, k ≠ j → (cf k).2 = cS := by
      intro k hk'
      rcases col3 (cf k).2 with h | h | h
      · exact h
      · exact absurd ⟨k, h⟩ hM
      · rcases hall k with rfl | rfl | rfl
        · exact absurd h haE
        · exact absurd rfl hk'
        · exact absurd h hcE
    have hcol : colset1 cf = {cS, cE} := by
      rcases colset1_cases cf with ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, hc⟩ | ⟨h, -⟩ |
        ⟨-, h, -⟩
      · exact absurd ⟨j, hjE⟩ h
      · exact absurd ⟨i, hi⟩ h
      · exact absurd ⟨i, hi⟩ h
      · exact absurd ⟨j, hjE⟩ h
      · exact hc
      · exact absurd ⟨i, hi⟩ h
      · exact absurd h hM
    have hallS : ∀ x ∈ ends1 cf, colsAt1 cf x = {cS} := by
      rw [hends]; simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      rw [hcL, hcR', hS2 a haj, hS2 c (Ne.symm hjc)]; exact ⟨rfl, rfl⟩
    rw [lumi1_SE hcol, if_neg hk2, if_pos ⟨hk, hinE⟩,
      if_neg (fun h => absurd (h.2.2.symm.trans hi) cS_ne_cE'.symm), if_pos ⟨hallS, hi⟩]

/-- `GPb`: with no S left, an M end robot off the midpoint heads for it. -/
theorem eval_GPb_M_far {a j c : Fin 3} (haj : a ≠ j) (hac : a ≠ c) (hjc : j ≠ c) {L R : ℝ}
    (hjE : (cf j).2 = cE) (hjx : (cf j).1 = (L + R) / 2) (haE : (cf a).2 ≠ cE) (hcE : (cf c).2 ≠ cE)
    (hnS : ¬ ∃ k, (cf k).2 = cS) {i : Fin 3} (hi : (cf i).2 = cM) (hx : (cf i).1 ≠ (L + R) / 2)
    (b : Bool) : lumi1 cf i b = (cM, (L + R) / 2) := by
  have hall : ∀ k, k = a ∨ k = j ∨ k = c := fun k => fin3_third haj hac.symm hjc.symm k
  refine eval_GPa_M_far ⟨j, hjE⟩ (fun k hk => ?_) hnS hi hx b
  rcases hall k with rfl | rfl | rfl
  · exact absurd hk haE
  · exact hjx
  · exact absurd hk hcE

end MobilityMatters.Survey.Gathering.Nakai
