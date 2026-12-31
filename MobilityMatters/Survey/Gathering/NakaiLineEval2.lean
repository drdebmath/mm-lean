module

public import MobilityMatters.Survey.Gathering.NakaiLineEval
public import MobilityMatters.Survey.Gathering.NakaiTriangle

@[expose] public section

/-!
# Nakai et al., three robots: LUMI-Gather-in-ASYNC on three points

`proof/gathering-lights-async.md` §8, step 3.  The outcome of `lumi1` on the three-point
configurations of the line phase: a start on three points, all S (`eval_A0`), the all-E stage
(`eval_C3b`), and the gathering on the midpoint after it (`eval_GPb`).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

variable {cf : Cf1}

/-- Three robots on three points `L < z < R`. -/
theorem conf3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {L z R : ℝ}
    (ha : (cf a).1 = L) (hb : (cf b).1 = z) (hc : (cf c).1 = R) (h1 : L < z) (h2 : z < R) :
    lo1 cf = L ∧ hi1 cf = R ∧ (occ1 cf).card = 3 ∧ ends1 cf = {L, R} ∧ inner1 cf = {z} ∧
      (∀ k, (cf k).1 = L → k = a) ∧ (∀ k, (cf k).1 = z → k = b) ∧ (∀ k, (cf k).1 = R → k = c) := by
  have hall : ∀ k, k = a ∨ k = b ∨ k = c := fun k => fin3_third hab hac.symm hbc.symm k
  have hpos : ∀ k, (cf k).1 = L ∨ (cf k).1 = z ∨ (cf k).1 = R := by
    intro k; rcases hall k with rfl | rfl | rfl
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  have hlo : lo1 cf = L := lo1_eq ⟨a, ha⟩ (fun k => by rcases hpos k with h | h | h <;> rw [h] <;> linarith)
  have hhi : hi1 cf = R := hi1_eq ⟨c, hc⟩ (fun k => by rcases hpos k with h | h | h <;> rw [h] <;> linarith)
  have hocc : occ1 cf = {L, z, R} := occ1_eq (by
    intro x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, ha⟩
      · exact ⟨b, hb⟩
      · exact ⟨c, hc⟩
    · rintro ⟨k, rfl⟩; exact hpos k)
  have hLz : L ≠ z := h1.ne
  have hzR : z ≠ R := h2.ne
  have hLR : L ≠ R := (h1.trans h2).ne
  have hcard : (occ1 cf).card = 3 := by
    rw [hocc, Finset.card_insert_of_notMem (by simp [hLz, hLR]), Finset.card_pair hzR]
  refine ⟨hlo, hhi, hcard, by rw [ends1, hlo, hhi], ?_, ?_, ?_, ?_⟩
  · rw [inner1, ends1, hlo, hhi, hocc]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, h'⟩
      · exact absurd (Or.inl h) h'
      · exact h
      · exact absurd (Or.inr h) h'
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by rintro (h | h) <;> [exact hLz h.symm; exact hzR h]⟩
  · intro k hk; rcases hall k with rfl | rfl | rfl
    · rfl
    · rw [hb] at hk; exact absurd hk.symm hLz
    · rw [hc] at hk; exact absurd hk hLR.symm
  · intro k hk; rcases hall k with rfl | rfl | rfl
    · rw [ha] at hk; exact absurd hk hLz
    · rfl
    · rw [hc] at hk; exact absurd hk hzR.symm
  · intro k hk; rcases hall k with rfl | rfl | rfl
    · rw [ha] at hk; exact absurd hk hLR
    · rw [hb] at hk; exact absurd hk hzR
    · rfl

/-- The colours at a point held by one robot. -/
theorem colsAt1_single {a : Fin 3} {x : ℝ} (hx : (cf a).1 = x) (h : ∀ k, (cf k).1 = x → k = a) :
    colsAt1 cf x = {(cf a).2} := by
  ext c; rw [mem_colsAt1, Finset.mem_singleton]
  constructor
  · rintro ⟨k, h1, h2⟩; rw [← h2, h k h1]
  · intro hc; exact ⟨a, hx, hc.symm⟩

/-! ## A start on three points -/

/-- **A0**: all S on `P < z < Q`; the end robots stay, the inner one heads for an end. -/
theorem eval_A0 {a j c : Fin 3} (haj : a ≠ j) (hac : a ≠ c) (hjc : j ≠ c) {P Q : ℝ}
    (hS : ∀ k, (cf k).2 = cS) (ha : (cf a).1 = P) (hc : (cf c).1 = Q) (h1 : P < (cf j).1)
    (h2 : (cf j).1 < Q) (i : Fin 3) (b : Bool) :
    (i ≠ j → lumi1 cf i b = (cS, (cf i).1)) ∧ (lumi1 cf j b = (cS, P) ∨ lumi1 cf j b = (cS, Q)) := by
  obtain ⟨hlo, hhi, hk, hends, -, -, hjz, -⟩ := conf3 haj hac hjc ha rfl hc h1 h2
  have hcol : colset1 cf = {cS} := colset1_eq (by
    intro k; simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, hS 0⟩
    · rintro ⟨l, hl⟩; rw [← hl, hS l])
  have hk1 : ¬ (occ1 cf).card = 1 := by rw [hk]; decide
  have hk2 : ¬ (occ1 cf).card = 2 := by rw [hk]; decide
  have hall : ∀ k, k = a ∨ k = j ∨ k = c := fun k => fin3_third haj hac.symm hjc.symm k
  refine ⟨fun hi => ?_, ?_⟩
  · rw [lumi1_S hcol, if_neg hk1, if_neg hk2, if_pos, hS i]
    rw [hends]
    rcases hall i with rfl | rfl | rfl
    · rw [ha]; simp
    · exact absurd rfl hi
    · rw [hc]; simp
  · rw [lumi1_S hcol, if_neg hk1, if_neg hk2, if_neg, hS j]
    · unfold pn1; rw [hlo, hhi]; split_ifs <;> simp
    · rw [hends]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1.ne', h2.ne⟩

/-! ## The all-E stage on three points -/

/-- **C3b**: all E on `L < z < R`.  The inner robot heads for the midpoint; the end robots turn S
once it is there. -/
theorem eval_C3b {a j c : Fin 3} (haj : a ≠ j) (hac : a ≠ c) (hjc : j ≠ c) {L R : ℝ}
    (hE : ∀ k, (cf k).2 = cE) (ha : (cf a).1 = L) (hc : (cf c).1 = R) (h1 : L < (cf j).1)
    (h2 : (cf j).1 < R) (i : Fin 3) (b : Bool) :
    (i ≠ j → lumi1 cf i b = (cE, (cf i).1) ∨ (lumi1 cf i b = (cS, (cf i).1) ∧ (cf j).1 = (L + R) / 2)) ∧
      (lumi1 cf j b = (cE, (cf j).1) ∨ lumi1 cf j b = (cE, (L + R) / 2)) := by
  obtain ⟨hlo, hhi, hk, hends, hinner, -, -, -⟩ := conf3 haj hac hjc ha rfl hc h1 h2
  have hcol : colset1 cf = {cE} := colset1_eq (by
    intro k; simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, hE 0⟩
    · rintro ⟨l, hl⟩; rw [← hl, hE l])
  have hk1 : ¬ (occ1 cf).card = 1 := by rw [hk]; decide
  have hk2 : ¬ (occ1 cf).card = 2 := by rw [hk]; decide
  have hmid : mid1 cf = (L + R) / 2 := by rw [mid1, hlo, hhi]
  have hall : ∀ k, k = a ∨ k = j ∨ k = c := fun k => fin3_third haj hac.symm hjc.symm k
  have hin : (∀ x ∈ inner1 cf, x = mid1 cf) ↔ (cf j).1 = (L + R) / 2 := by
    rw [hinner, hmid]; simp
  refine ⟨fun hi => ?_, ?_⟩
  · have hend : (cf i).1 ∈ ends1 cf := by
      rw [hends]
      rcases hall i with rfl | rfl | rfl
      · rw [ha]; simp
      · exact absurd rfl hi
      · rw [hc]; simp
    rw [lumi1_E hcol, if_neg hk1, if_neg hk2]
    by_cases hm : (cf j).1 = (L + R) / 2
    · rw [if_pos (hin.2 hm), if_pos hend]; exact Or.inr ⟨rfl, hm⟩
    · rw [if_neg (fun h => hm (hin.1 h)), if_pos hend, hE i]; exact Or.inl rfl
  · have hend : (cf j).1 ∉ ends1 cf := by
      rw [hends]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1.ne', h2.ne⟩
    rw [lumi1_E hcol, if_neg hk1, if_neg hk2, hE j]
    by_cases hm : (cf j).1 = (L + R) / 2
    · rw [if_pos (hin.2 hm), if_neg hend]; exact Or.inl rfl
    · rw [if_neg (fun h => hm (hin.1 h)), if_neg hend, hmid]; exact Or.inr rfl

/-! ## Gathering on the midpoint after the all-E stage -/

/-- **GPb**: robot `j` shows E on the midpoint `m`; the end robots `a` (origin `L`) and `c` (origin
`R`) are on their ends while they show E or S, or while some robot shows S; an end robot shows M only
when no end robot shows E; not every robot is on `m`. -/
theorem eval_GPb {a j c : Fin 3} (haj : a ≠ j) (hac : a ≠ c) (hjc : j ≠ c) {L R : ℝ} (hLR : L < R)
    (hjE : (cf j).2 = cE) (hjx : (cf j).1 = (L + R) / 2)
    (ha : (cf a).2 ≠ cM → (cf a).1 = L) (hc : (cf c).2 ≠ cM → (cf c).1 = R)
    (hSM : (∃ k, (cf k).2 = cS) → (cf a).1 = L ∧ (cf c).1 = R)
    (hME : (∃ k, (cf k).2 = cM) → (cf a).2 ≠ cE ∧ (cf c).2 ≠ cE)
    (hnA : ¬ ∀ k, (cf k).1 = (L + R) / 2) (i : Fin 3) (b : Bool) :
    (i = j → lumi1 cf i b = (cE, (cf i).1)) ∧
    (i ≠ j → (cf i).2 = cE → lumi1 cf i b = (cS, (cf i).1)) ∧
    (i ≠ j → (cf i).2 = cS → lumi1 cf i b = (cS, (cf i).1) ∨
      (lumi1 cf i b = (cM, (cf i).1) ∧ (cf a).2 ≠ cE ∧ (cf c).2 ≠ cE)) ∧
    (i ≠ j → (cf i).2 = cM → lumi1 cf i b = (cM, (cf i).1) ∨
      (lumi1 cf i b = (cM, (L + R) / 2) ∧ ∀ k, (cf k).2 ≠ cS)) := by
  set m := (L + R) / 2 with hm
  have hLm : L < m := by rw [hm]; linarith
  have hmR : m < R := by rw [hm]; linarith
  have hall : ∀ k, k = a ∨ k = j ∨ k = c := fun k => fin3_third haj hac.symm hjc.symm k
  have hjne : ∀ k, k ≠ j → k = a ∨ k = c := by
    intro k hk; rcases hall k with h | h | h
    · exact Or.inl h
    · exact absurd h hk
    · exact Or.inr h
  -- the three-point configuration, when every end robot is on its end
  have three : (cf a).1 = L → (cf c).1 = R →
      (occ1 cf).card = 3 ∧ ends1 cf = {L, R} ∧ inner1 cf = {m} ∧ mid1 cf = m ∧
        colsAt1 cf m = {cE} ∧ colsAt1 cf L = {(cf a).2} ∧ colsAt1 cf R = {(cf c).2} ∧
        (∀ k, (cf k).1 ∈ ends1 cf ↔ k ≠ j) := by
    intro haL hcR
    obtain ⟨hlo, hhi, hk, hends, hinner, hL, hM, hR⟩ := conf3 haj hac hjc haL hjx hcR hLm hmR
    refine ⟨hk, hends, hinner, by rw [mid1, hlo, hhi], by rw [colsAt1_single hjx hM, hjE],
      colsAt1_single haL hL, colsAt1_single hcR hR, fun k => ?_⟩
    rw [hends]; simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hall k with rfl | rfl | rfl
    · simp [haL, haj]
    · rw [hjx]; simp only [ne_eq, not_true_eq_false, iff_false, not_or]; exact ⟨hLm.ne', hmR.ne⟩
    · simp [hcR, hjc.symm]
  rcases colset1_cases cf with ⟨-, -, hnE, -⟩ | ⟨-, -, hnE, -⟩ | ⟨-, -, -, hcol⟩ | ⟨-, -, hnE, -⟩ |
    ⟨hS, hnM, -, hcol⟩ | ⟨hnS, hM, -, hcol⟩ | ⟨hS, hM, -, hcol⟩
  · exact absurd ⟨j, hjE⟩ hnE
  · exact absurd ⟨j, hjE⟩ hnE
  · -- all E: every robot on its end
    have hallE : ∀ k, (cf k).2 = cE := by
      intro k; have := (mem_colset1 (cf := cf)).2 ⟨k, rfl⟩; rw [hcol, Finset.mem_singleton] at this
      exact this
    have haL := ha (by rw [hallE a]; decide); have hcR := hc (by rw [hallE c]; decide)
    obtain ⟨hk, -, hinner, hmid, -, -, -, hend⟩ := three haL hcR
    have hk1 : ¬ (occ1 cf).card = 1 := by rw [hk]; decide
    have hk2 : ¬ (occ1 cf).card = 2 := by rw [hk]; decide
    have hin : ∀ x ∈ inner1 cf, x = mid1 cf := by rw [hinner, hmid]; simp
    refine ⟨fun hi => ?_, fun hi _ => ?_, fun _ hi => absurd (hallE i ▸ hi) (by decide),
      fun _ hi => absurd (hallE i ▸ hi) (by decide)⟩
    · subst hi; rw [lumi1_E hcol, if_neg hk1, if_neg hk2, if_pos hin, if_neg (fun h => (hend _).1 h rfl),
        hallE]
    · rw [lumi1_E hcol, if_neg hk1, if_neg hk2, if_pos hin, if_pos ((hend i).2 hi)]
  · exact absurd ⟨j, hjE⟩ hnE
  · -- S and E: every robot on its end
    obtain ⟨haL, hcR⟩ := hSM hS
    obtain ⟨hk, hends, hinner, -, hcm, hcL, hcR', hend⟩ := three haL hcR
    have hk2 : ¬ (occ1 cf).card = 2 := by rw [hk]; decide
    have hinE : (occ1 cf).card = 3 ∧ ∀ x ∈ inner1 cf, colsAt1 cf x = {cE} := ⟨hk, by rw [hinner]; simpa using hcm⟩
    have hnM' : ∀ k, (cf k).2 ≠ cM := fun k h => hnM ⟨k, h⟩
    refine ⟨fun hi => ?_, fun hi hiE => ?_, fun hi hiS => ?_, fun _ hiM => absurd hiM (hnM' i)⟩
    · subst hi
      rw [lumi1_SE hcol, if_neg hk2, if_pos hinE, if_neg (fun h => (hend _).1 h.2.1 rfl),
        if_neg (fun h => absurd (h.2.symm.trans hjE) (by decide)), hjE]
    · -- an E end robot: two E points
      have hnum : 1 < num1 cf cE := by
        rw [num1_eq]
        have h1 : m ∈ ptsOf cf cE := mem_ptsOf.2 ⟨j, hjE, hjx⟩
        have h2 : (cf i).1 ∈ ptsOf cf cE := mem_ptsOf.2 ⟨i, hiE, rfl⟩
        have hne : (cf i).1 ≠ m := by
          rcases hjne i hi with rfl | rfl
          · rw [haL]; exact hLm.ne
          · rw [hcR]; exact hmR.ne'
        exact Finset.one_lt_card.2 ⟨_, h2, _, h1, hne⟩
      rw [lumi1_SE hcol, if_neg hk2, if_pos hinE, if_pos ⟨hnum, (hend i).2 hi, hiE⟩]
    · rw [lumi1_SE hcol, if_neg hk2, if_pos hinE, if_neg (fun h => absurd (h.2.2.symm.trans hiS) (by decide))]
      by_cases hall' : ∀ x ∈ ends1 cf, colsAt1 cf x = {cS}
      · rw [if_pos ⟨hall', hiS⟩]
        right; refine ⟨rfl, ?_, ?_⟩
        · have := hall' L (by rw [hends]; simp); rw [hcL] at this
          rw [Finset.singleton_inj.1 this]; decide
        · have := hall' R (by rw [hends]; simp); rw [hcR'] at this
          rw [Finset.singleton_inj.1 this]; decide
      · rw [if_neg (fun h => hall' h.1), hiS]; exact Or.inl rfl
  · -- M and E, no S: one E point
    have hnS' : ∀ k, (cf k).2 ≠ cS := fun k h => hnS ⟨k, h⟩
    obtain ⟨haE, hcE⟩ := hME hM
    have hpts : ptsOf cf cE = {m} := by
      apply ptsOf_eq; intro x; simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨j, hjE, hjx⟩
      · rintro ⟨k, hk, rfl⟩
        rcases hall k with rfl | rfl | rfl
        · exact absurd hk haE
        · exact hjx
        · exact absurd hk hcE
    have hnum : num1 cf cE = 1 := by rw [num1_eq, hpts, Finset.card_singleton]
    have hpE : pE1 cf = m := by rw [pE1, ePts1_eq, hpts, avg1_singleton]
    have hk : 2 ≤ (occ1 cf).card := by
      by_contra h
      apply hnA; intro k
      have h1 : (occ1 cf).card ≤ 1 := by omega
      have := Finset.card_le_one.1 h1 _ (mem_occ1 cf k) _ (mem_occ1 cf j)
      rw [this, hjx]
    rw [lumi1_ME hcol, if_pos ⟨hnum, hk⟩, hpE]
    refine ⟨fun hi => ?_, fun hi hiE => ?_, fun _ hiS => absurd hiS (hnS' i), fun _ hiM => ?_⟩
    · subst hi; rw [if_neg (by rw [hjx]; exact not_not.2 rfl), hjE]
    · rcases hjne i hi with rfl | rfl
      · exact absurd hiE haE
      · exact absurd hiE hcE
    · split_ifs with h
      · right; rw [hiM]; exact ⟨rfl, hnS'⟩
      · left; rw [hiM]
  · -- S, M and E: every robot on its end
    obtain ⟨haL, hcR⟩ := hSM hS
    obtain ⟨haE, hcE⟩ := hME hM
    obtain ⟨hk, hends, hinner, -, hcm, hcL, hcR', hend⟩ := three haL hcR
    have hSE : ((occ1 cf).filter fun x => cS ∈ colsAt1 cf x ∨ cE ∈ colsAt1 cf x).card ≠ 1 := by
      rw [filterSE_eq]
      obtain ⟨k, hk'⟩ := hS
      have h1 : (cf k).1 ∈ ptsOf cf cS ∪ ptsOf cf cE := Finset.mem_union_left _ (mem_ptsOf.2 ⟨k, hk', rfl⟩)
      have h2 : m ∈ ptsOf cf cS ∪ ptsOf cf cE := Finset.mem_union_right _ (mem_ptsOf.2 ⟨j, hjE, hjx⟩)
      have hne : (cf k).1 ≠ m := by
        rcases hall k with rfl | rfl | rfl
        · rw [haL]; exact hLm.ne
        · rw [hjE] at hk'; exact absurd hk' (by decide)
        · rw [hcR]; exact hmR.ne'
      intro h; exact hne (Finset.card_le_one.1 h.le _ h1 _ h2)
    have hinE : ∀ x ∈ inner1 cf, colsAt1 cf x = {cE} := by rw [hinner]; simpa using hcm
    have hnoE : ∀ x ∈ ends1 cf, cE ∉ colsAt1 cf x := by
      rw [hends]; simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      rw [hcL, hcR']; simp only [Finset.mem_singleton]
      exact ⟨fun h => haE h.symm, fun h => hcE h.symm⟩
    rw [lumi1_SME hcol, if_neg (fun h => hSE h.1)]
    refine ⟨fun hi => ?_, fun hi hiE => ?_, fun hi hiS => ?_, fun _ hiM => ?_⟩
    · subst hi; rw [if_neg (fun h => absurd (h.2.2.2.1.symm.trans hjE) (by decide)), hjE]
    · rcases hjne i hi with rfl | rfl
      · exact absurd hiE haE
      · exact absurd hiE hcE
    · rw [if_pos ⟨hk, hinE, (hend i).2 hi, hiS, hnoE⟩]; exact Or.inr ⟨rfl, haE, hcE⟩
    · rw [if_neg (fun h => absurd (h.2.2.2.1.symm.trans hiM) (by decide)), hiM]; exact Or.inl rfl

/-! ## Sharper forms -/

/-- In a start on three points the inner robot heads for a nearest end. -/
theorem eval_A0_near {a j c : Fin 3} (haj : a ≠ j) (hac : a ≠ c) (hjc : j ≠ c) {P Q : ℝ}
    (hS : ∀ k, (cf k).2 = cS) (ha : (cf a).1 = P) (hc : (cf c).1 = Q) (h1 : P < (cf j).1)
    (h2 : (cf j).1 < Q) (b : Bool) :
    ∃ e, lumi1 cf j b = (cS, e) ∧ (e = P ∨ e = Q) ∧ |(cf j).1 - e| ≤ (cf j).1 - P ∧
      |(cf j).1 - e| ≤ Q - (cf j).1 := by
  obtain ⟨hlo, hhi, hk, hends, -, -, -, -⟩ := conf3 haj hac hjc ha rfl hc h1 h2
  have hcol : colset1 cf = {cS} := colset1_eq (by
    intro k; simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, hS 0⟩
    · rintro ⟨l, hl⟩; rw [← hl, hS l])
  have hk1 : ¬ (occ1 cf).card = 1 := by rw [hk]; decide
  have hk2 : ¬ (occ1 cf).card = 2 := by rw [hk]; decide
  have hne : (cf j).1 ∉ ends1 cf := by
    rw [hends]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1.ne', h2.ne⟩
  refine ⟨pn1 cf j b, by rw [lumi1_S hcol, if_neg hk1, if_neg hk2, if_neg hne, hS j], ?_⟩
  unfold pn1; rw [hlo, hhi]
  split_ifs with e1 e2
  · exact ⟨Or.inl rfl, by rw [abs_of_nonneg (by linarith)], by rw [abs_of_nonneg (by linarith)]; linarith⟩
  · exact ⟨Or.inr rfl, by rw [abs_of_nonpos (by linarith)]; linarith, by rw [abs_of_nonpos (by linarith)]; linarith⟩
  · exact ⟨Or.inl rfl, by rw [abs_of_nonneg (by linarith)], by rw [abs_of_nonneg (by linarith)]; linarith⟩
  · exact ⟨Or.inr rfl, by rw [abs_of_nonpos (by linarith)]; linarith, by rw [abs_of_nonpos (by linarith)]; linarith⟩

/-- In the all-E stage, once the inner robot is on the midpoint the end robots turn S. -/
theorem eval_C3b_mid {a j c : Fin 3} (haj : a ≠ j) (hac : a ≠ c) (hjc : j ≠ c) {L R : ℝ}
    (hE : ∀ k, (cf k).2 = cE) (ha : (cf a).1 = L) (hc : (cf c).1 = R) (h1 : L < (cf j).1)
    (h2 : (cf j).1 < R) (hm : (cf j).1 = (L + R) / 2) (i : Fin 3) (hi : i ≠ j) (b : Bool) :
    lumi1 cf i b = (cS, (cf i).1) := by
  obtain ⟨hlo, hhi, hk, hends, hinner, -, -, -⟩ := conf3 haj hac hjc ha rfl hc h1 h2
  have hcol : colset1 cf = {cE} := colset1_eq (by
    intro k; simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, hE 0⟩
    · rintro ⟨l, hl⟩; rw [← hl, hE l])
  have hk1 : ¬ (occ1 cf).card = 1 := by rw [hk]; decide
  have hk2 : ¬ (occ1 cf).card = 2 := by rw [hk]; decide
  have hall : ∀ k, k = a ∨ k = j ∨ k = c := fun k => fin3_third haj hac.symm hjc.symm k
  have hin : ∀ x ∈ inner1 cf, x = mid1 cf := by
    rw [hinner, mid1, hlo, hhi]; simpa using hm
  have hend : (cf i).1 ∈ ends1 cf := by
    rw [hends]
    rcases hall i with rfl | rfl | rfl
    · rw [ha]; simp
    · exact absurd rfl hi
    · rw [hc]; simp
  rw [lumi1_E hcol, if_neg hk1, if_neg hk2, if_pos hin, if_pos hend]

/-- In the all-E stage, an inner robot off the midpoint heads for it. -/
theorem eval_C3b_inner {a j c : Fin 3} (haj : a ≠ j) (hac : a ≠ c) (hjc : j ≠ c) {L R : ℝ}
    (hE : ∀ k, (cf k).2 = cE) (ha : (cf a).1 = L) (hc : (cf c).1 = R) (h1 : L < (cf j).1)
    (h2 : (cf j).1 < R) (hm : (cf j).1 ≠ (L + R) / 2) (b : Bool) :
    lumi1 cf j b = (cE, (L + R) / 2) := by
  rcases (eval_C3b haj hac hjc hE ha hc h1 h2 j b).2 with e | e
  · -- the first form is only taken on the midpoint
    obtain ⟨hlo, hhi, hk, hends, hinner, -, -, -⟩ := conf3 haj hac hjc ha rfl hc h1 h2
    have hcol : colset1 cf = {cE} := colset1_eq (by
      intro k; simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, hE 0⟩
      · rintro ⟨l, hl⟩; rw [← hl, hE l])
    have hk1 : ¬ (occ1 cf).card = 1 := by rw [hk]; decide
    have hk2 : ¬ (occ1 cf).card = 2 := by rw [hk]; decide
    have hin : ¬ ∀ x ∈ inner1 cf, x = mid1 cf := by
      rw [hinner, mid1, hlo, hhi]; simpa using hm
    have hne : (cf j).1 ∉ ends1 cf := by
      rw [hends]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1.ne', h2.ne⟩
    rw [lumi1_E hcol, if_neg hk1, if_neg hk2, if_neg hin, if_neg hne, hE j, mid1, hlo, hhi]
  · exact e

end MobilityMatters.Survey.Gathering.Nakai
