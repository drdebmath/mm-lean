module

public import MobilityMatters.Survey.Gathering.NakaiLine

@[expose] public section

/-!
# Nakai et al., three robots: what LUMI-Gather-in-ASYNC does on a line

`proof/gathering-lights-async.md` §8, step 3.  The outcome of `lumi1` (Algorithm 5 on coordinates)
in each situation the line phase meets: a cycle's first stage (`eval_C1`: S robots on the two ends,
M robots inside), its second stage (`eval_C2`: no S), the gathering on one E point (`eval_GPa`), the
two-point return to S (`eval_C3a`), the three-point all-E stage (`eval_C3b`), and a start on three
points (`eval_A0`).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

variable {cf : Cf1}

/-! ## The ingredients -/

theorem mem_occ1_iff {x : ℝ} : x ∈ occ1 cf ↔ ∃ j, (cf j).1 = x := by
  simp [occ1]

theorem mem_colset1 {c : Fin 3} : c ∈ colset1 cf ↔ ∃ j, (cf j).2 = c := by
  simp [colset1]

theorem colset1_eq {s : Finset (Fin 3)} (h : ∀ c, c ∈ s ↔ ∃ j, (cf j).2 = c) : colset1 cf = s := by
  ext c; rw [mem_colset1, h]

theorem mem_colsAt1 {x : ℝ} {c : Fin 3} : c ∈ colsAt1 cf x ↔ ∃ j, (cf j).1 = x ∧ (cf j).2 = c := by
  simp [colsAt1]

/-- The points showing colour `c`. -/
noncomputable def ptsOf (cf : Cf1) (c : Fin 3) : Finset ℝ :=
  (Finset.univ.filter fun j => (cf j).2 = c).image fun j => (cf j).1

theorem mem_ptsOf {c : Fin 3} {x : ℝ} : x ∈ ptsOf cf c ↔ ∃ j, (cf j).2 = c ∧ (cf j).1 = x := by
  simp [ptsOf]

theorem filter_colsAt1 (p : Finset (Fin 3) → Prop) (c : Fin 3) (hp : ∀ s, p s ↔ c ∈ s) :
    (occ1 cf).filter (fun x => p (colsAt1 cf x)) = ptsOf cf c := by
  ext x
  simp only [Finset.mem_filter, hp, mem_occ1_iff, mem_colsAt1, mem_ptsOf]
  constructor
  · rintro ⟨-, j, h1, h2⟩; exact ⟨j, h2, h1⟩
  · rintro ⟨j, h2, h1⟩; exact ⟨⟨j, h1⟩, j, h1, h2⟩

theorem filter_c (c : Fin 3) : (occ1 cf).filter (fun x => c ∈ colsAt1 cf x) = ptsOf cf c := by
  ext x
  simp only [Finset.mem_filter, mem_occ1_iff, mem_colsAt1, mem_ptsOf]
  constructor
  · rintro ⟨-, j, h1, h2⟩; exact ⟨j, h2, h1⟩
  · rintro ⟨j, h2, h1⟩; exact ⟨⟨j, h1⟩, j, h1, h2⟩

theorem num1_eq (c : Fin 3) : num1 cf c = (ptsOf cf c).card := by
  unfold num1; rw [filter_c]

theorem ePts1_eq : ePts1 cf = ptsOf cf cE := by
  unfold ePts1; rw [filter_c]

theorem filterSE_eq : (occ1 cf).filter (fun x => cS ∈ colsAt1 cf x ∨ cE ∈ colsAt1 cf x) =
    ptsOf cf cS ∪ ptsOf cf cE := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, mem_occ1_iff, mem_colsAt1, mem_ptsOf]
  constructor
  · rintro ⟨-, ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩⟩
    · exact Or.inl ⟨j, h2, h1⟩
    · exact Or.inr ⟨j, h2, h1⟩
  · rintro (⟨j, h2, h1⟩ | ⟨j, h2, h1⟩)
    · exact ⟨⟨j, h1⟩, Or.inl ⟨j, h1, h2⟩⟩
    · exact ⟨⟨j, h1⟩, Or.inr ⟨j, h1, h2⟩⟩

theorem avg1_singleton (e : ℝ) : avg1 {e} = e := by simp [avg1]

theorem lo1_eq {P : ℝ} (hP : ∃ j, (cf j).1 = P) (h : ∀ j, P ≤ (cf j).1) : lo1 cf = P := by
  apply le_antisymm
  · exact lo1_le cf (mem_occ1_iff.2 hP)
  · obtain ⟨j, hj⟩ := mem_occ1_iff.1 (lo1_mem cf); rw [← hj]; exact h j

theorem hi1_eq {Q : ℝ} (hQ : ∃ j, (cf j).1 = Q) (h : ∀ j, (cf j).1 ≤ Q) : hi1 cf = Q := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := mem_occ1_iff.1 (hi1_mem cf); rw [← hj]; exact h j
  · exact le_hi1 cf (mem_occ1_iff.2 hQ)

theorem occ1_eq {s : Finset ℝ} (h : ∀ x, x ∈ s ↔ ∃ j, (cf j).1 = x) : occ1 cf = s := by
  ext x; rw [mem_occ1_iff, h]

theorem ptsOf_eq {c : Fin 3} {s : Finset ℝ} (h : ∀ x, x ∈ s ↔ ∃ j, (cf j).2 = c ∧ (cf j).1 = x) :
    ptsOf cf c = s := by
  ext x; rw [mem_ptsOf, h]

theorem ends1_eq {P Q : ℝ} (hP : lo1 cf = P) (hQ : hi1 cf = Q) : ends1 cf = {P, Q} := by
  rw [ends1, hP, hQ]

/-! ## `lumi1` per colour set -/

theorem lumi1_S (h : colset1 cf = {cS}) (i : Fin 3) (b : Bool) :
    lumi1 cf i b = (if (occ1 cf).card = 1 then ((cf i).2, (cf i).1)
      else if (occ1 cf).card = 2 then (cM, mid1 cf)
      else if (cf i).1 ∈ ends1 cf then ((cf i).2, (cf i).1) else ((cf i).2, pn1 cf i b)) := by
  simp only [lumi1, h, if_true]

theorem lumi1_SM (h : colset1 cf = {cS, cM}) (i : Fin 3) (b : Bool) :
    lumi1 cf i b = (if num1 cf cS = 1 then (if (cf i).2 = cS then (cE, (cf i).1) else ((cf i).2, (cf i).1))
      else if num1 cf cS = 2 ∧ (∀ x ∈ occ1 cf, cS ∈ colsAt1 cf x → x ∈ ends1 cf) ∧ (cf i).2 = cS then
        (cM, mid1 cf)
      else if 2 ≤ num1 cf cS ∧ (cf i).2 = cS then (cM, (cf i).1)
      else ((cf i).2, (cf i).1)) := by
  simp only [lumi1, h]; simp (config := { decide := true }) only [if_false, if_true]

theorem lumi1_SE (h : colset1 cf = {cS, cE}) (i : Fin 3) (b : Bool) :
    lumi1 cf i b = (if (occ1 cf).card = 2 then (if (cf i).2 = cE then (cS, (cf i).1) else ((cf i).2, (cf i).1))
      else if (occ1 cf).card = 3 ∧ ∀ x ∈ inner1 cf, colsAt1 cf x = {cE} then
        (if 1 < num1 cf cE ∧ (cf i).1 ∈ ends1 cf ∧ (cf i).2 = cE then (cS, (cf i).1)
          else if (∀ x ∈ ends1 cf, colsAt1 cf x = {cS}) ∧ (cf i).2 = cS then (cM, (cf i).1)
          else ((cf i).2, (cf i).1))
      else ((cf i).2, (cf i).1)) := by
  simp only [lumi1, h]; simp (config := { decide := true }) only [if_false, if_true]

theorem lumi1_M (h : colset1 cf = {cM}) (i : Fin 3) (b : Bool) :
    lumi1 cf i b = (cE, (cf i).1) := by
  simp only [lumi1, h]; simp (config := { decide := true }) only [if_false, if_true]

theorem lumi1_ME (h : colset1 cf = {cM, cE}) (i : Fin 3) (b : Bool) :
    lumi1 cf i b = (if num1 cf cE = 1 ∧ 2 ≤ (occ1 cf).card then
        (if (cf i).1 ≠ pE1 cf then ((cf i).2, pE1 cf) else ((cf i).2, (cf i).1))
      else if (cf i).2 = cM then (cE, (cf i).1) else ((cf i).2, (cf i).1)) := by
  simp only [lumi1, h]; simp (config := { decide := true }) only [if_false, if_true]

theorem lumi1_E (h : colset1 cf = {cE}) (i : Fin 3) (b : Bool) :
    lumi1 cf i b = (if (occ1 cf).card = 1 then ((cf i).2, (cf i).1)
      else if (occ1 cf).card = 2 then (cS, (cf i).1)
      else if ∀ x ∈ inner1 cf, x = mid1 cf then
        (if (cf i).1 ∈ ends1 cf then (cS, (cf i).1) else ((cf i).2, (cf i).1))
      else if (cf i).1 ∈ ends1 cf then ((cf i).2, (cf i).1) else ((cf i).2, mid1 cf)) := by
  simp only [lumi1, h]; simp (config := { decide := true }) only [if_false, if_true]

theorem lumi1_SME (h : colset1 cf = {cS, cM, cE}) (i : Fin 3) (b : Bool) :
    lumi1 cf i b =
      (if ((occ1 cf).filter fun x => cS ∈ colsAt1 cf x ∨ cE ∈ colsAt1 cf x).card = 1 ∧ (cf i).2 = cS then
        (cE, (cf i).1)
      else if (occ1 cf).card = 3 ∧ (∀ x ∈ inner1 cf, colsAt1 cf x = {cE}) ∧ (cf i).1 ∈ ends1 cf ∧
          (cf i).2 = cS ∧ (∀ x ∈ ends1 cf, cE ∉ colsAt1 cf x) then (cM, (cf i).1)
      else ((cf i).2, (cf i).1)) := by
  simp only [lumi1, h]; simp (config := { decide := true }) only [if_false, if_true]

/-! ## Colour sets from the colours present -/

theorem col3 (k : Fin 3) : k = cS ∨ k = cM ∨ k = cE := by
  fin_cases k <;> simp [cS, cM, cE]

/-- The colour set, from which colours are present. -/
theorem colset1_cases (cf : Cf1) :
    let S := ∃ j, (cf j).2 = cS
    let M := ∃ j, (cf j).2 = cM
    let E := ∃ j, (cf j).2 = cE
    (S ∧ ¬ M ∧ ¬ E ∧ colset1 cf = {cS}) ∨ (¬ S ∧ M ∧ ¬ E ∧ colset1 cf = {cM}) ∨
    (¬ S ∧ ¬ M ∧ E ∧ colset1 cf = {cE}) ∨ (S ∧ M ∧ ¬ E ∧ colset1 cf = {cS, cM}) ∨
    (S ∧ ¬ M ∧ E ∧ colset1 cf = {cS, cE}) ∨ (¬ S ∧ M ∧ E ∧ colset1 cf = {cM, cE}) ∨
    (S ∧ M ∧ E ∧ colset1 cf = {cS, cM, cE}) := by
  intro S M E
  have hne : S ∨ M ∨ E := by
    rcases col3 (cf 0).2 with h | h | h
    · exact Or.inl ⟨0, h⟩
    · exact Or.inr (Or.inl ⟨0, h⟩)
    · exact Or.inr (Or.inr ⟨0, h⟩)
  have key : ∀ s : Finset (Fin 3), (cS ∈ s ↔ S) → (cM ∈ s ↔ M) → (cE ∈ s ↔ E) → colset1 cf = s := by
    intro s h1 h2 h3
    apply colset1_eq
    intro c
    rcases col3 c with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  by_cases hS : S <;> by_cases hM : M <;> by_cases hE : E
  · right; right; right; right; right; right
    exact ⟨hS, hM, hE, key _ (by simp [hS]) (by simp [hM]) (by simp [hE])⟩
  · right; right; right; left
    exact ⟨hS, hM, hE, key _ (by simp [hS]) (by simp [hM]) (by simp [hE, cS, cM, cE])⟩
  · right; right; right; right; left
    exact ⟨hS, hM, hE, key _ (by simp [hS]) (by simp [hM, cS, cM, cE]) (by simp [hE])⟩
  · left
    exact ⟨hS, hM, hE, key _ (by simp [hS]) (by simp [hM, cS, cM]) (by simp [hE, cS, cE])⟩
  · right; right; right; right; right; left
    exact ⟨hS, hM, hE, key _ (by simp [hS, cS, cM, cE]) (by simp [hM]) (by simp [hE])⟩
  · right; left
    exact ⟨hS, hM, hE, key _ (by simp [hS, cS, cM]) (by simp [hM]) (by simp [hE, cM, cE])⟩
  · right; right; left
    exact ⟨hS, hM, hE, key _ (by simp [hS, cS, cE]) (by simp [hM, cM, cE]) (by simp [hE])⟩
  · exfalso; rcases hne with h | h | h
    · exact hS h
    · exact hM h
    · exact hE h

theorem cS_ne_cM' : cS ≠ cM := by decide
theorem cS_ne_cE' : cS ≠ cE := by decide
theorem cM_ne_cE' : cM ≠ cE := by decide

/-! ## Stage 1 of a cycle -/

/-- **Stage 1** (`C1`): S robots on the ends `P < Q`, M robots on the segment, no E.  An S robot
goes to the midpoint as M, or (when the S robots are all on its point) turns E; an M robot stays. -/
theorem eval_C1 {P Q : ℝ} (hPQ : P < Q) (hnE : ∀ j, (cf j).2 ≠ cE) (hS : ∃ j, (cf j).2 = cS)
    (hSpos : ∀ j, (cf j).2 = cS → (cf j).1 = P ∨ (cf j).1 = Q)
    (hin : ∀ j, P ≤ (cf j).1 ∧ (cf j).1 ≤ Q)
    (hall : (∀ j, (cf j).2 = cS) → (∃ j, (cf j).1 = P) ∧ (∃ j, (cf j).1 = Q))
    (i : Fin 3) (b : Bool) :
    ((cf i).2 = cS → lumi1 cf i b = (cM, (P + Q) / 2) ∨
        (lumi1 cf i b = (cE, (cf i).1) ∧ ∀ j, (cf j).2 = cS → (cf j).1 = (cf i).1)) ∧
      ((cf i).2 = cM → lumi1 cf i b = (cM, (cf i).1)) := by
  have hE : ¬ ∃ j, (cf j).2 = cE := fun ⟨j, hj⟩ => hnE j hj
  rcases colset1_cases cf with ⟨-, hM, -, hc⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, hM, -, hc⟩ | ⟨-, -, h1, -⟩ |
    ⟨h1, -⟩ | ⟨-, -, h1, -⟩
  · -- all S: two points
    have hallS : ∀ j, (cf j).2 = cS := by
      intro j; rcases col3 (cf j).2 with h | h | h
      · exact h
      · exact absurd ⟨j, h⟩ hM
      · exact absurd ⟨j, h⟩ hE
    obtain ⟨hP, hQ⟩ := hall hallS
    have hocc : occ1 cf = {P, Q} := occ1_eq (by
      intro x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact hP
        · exact hQ
      · rintro ⟨j, rfl⟩; exact hSpos j (hallS j))
    have hlo : lo1 cf = P := lo1_eq hP (fun j => (hin j).1)
    have hhi : hi1 cf = Q := hi1_eq hQ (fun j => (hin j).2)
    have hk : (occ1 cf).card = 2 := by rw [hocc, Finset.card_pair hPQ.ne]
    refine ⟨fun _ => Or.inl ?_, fun h => absurd (hallS i ▸ h) cS_ne_cM'⟩
    rw [lumi1_S hc, if_neg (by rw [hk]; decide), if_pos hk, mid1, hlo, hhi]
  · exact absurd hS h1
  · exact absurd hS h1
  · -- S and M
    have hSP : ∀ x, x ∈ ptsOf cf cS → x = P ∨ x = Q := by
      intro x hx; obtain ⟨j, h1, rfl⟩ := mem_ptsOf.1 hx; exact hSpos j h1
    by_cases h1 : (ptsOf cf cS).card = 1
    · refine ⟨fun hi => Or.inr ⟨?_, ?_⟩, fun hi => ?_⟩
      · rw [lumi1_SM hc, num1_eq, if_pos h1, if_pos hi]
      · intro j hj
        obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
        have a1 : (cf j).1 ∈ ptsOf cf cS := mem_ptsOf.2 ⟨j, hj, rfl⟩
        have a2 : (cf i).1 ∈ ptsOf cf cS := mem_ptsOf.2 ⟨i, hi, rfl⟩
        rw [he, Finset.mem_singleton] at a1 a2; rw [a1, a2]
      · rw [lumi1_SM hc, num1_eq, if_pos h1, if_neg (by rw [hi]; exact cS_ne_cM'.symm)]
        rw [hi]
    · -- S on both ends
      have hsub : ptsOf cf cS ⊆ {P, Q} := by
        intro x hx; rcases hSP x hx with rfl | rfl <;> simp
      have hne : (ptsOf cf cS).Nonempty := by
        obtain ⟨j, hj⟩ := hS; exact ⟨_, mem_ptsOf.2 ⟨j, hj, rfl⟩⟩
      have h2 : ptsOf cf cS = {P, Q} := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_pair hPQ.ne]
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hPQ.ne] at this
        have := hne.card_pos
        omega
      have hP : ∃ j, (cf j).1 = P := by
        obtain ⟨j, -, hj⟩ := mem_ptsOf.1 (show P ∈ ptsOf cf cS by rw [h2]; simp); exact ⟨j, hj⟩
      have hQ : ∃ j, (cf j).1 = Q := by
        obtain ⟨j, -, hj⟩ := mem_ptsOf.1 (show Q ∈ ptsOf cf cS by rw [h2]; simp); exact ⟨j, hj⟩
      have hlo : lo1 cf = P := lo1_eq hP (fun j => (hin j).1)
      have hhi : hi1 cf = Q := hi1_eq hQ (fun j => (hin j).2)
      have hcard : (ptsOf cf cS).card = 2 := by rw [h2, Finset.card_pair hPQ.ne]
      have hends : ∀ x ∈ occ1 cf, cS ∈ colsAt1 cf x → x ∈ ends1 cf := by
        intro x _ hx
        obtain ⟨j, h1, h2'⟩ := mem_colsAt1.1 hx
        rw [ends1_eq hlo hhi, ← h1]
        rcases hSpos j h2' with h | h <;> simp [h]
      refine ⟨fun hi => Or.inl ?_, fun hi => ?_⟩
      · rw [lumi1_SM hc, num1_eq, if_neg h1, if_pos ⟨hcard, hends, hi⟩, mid1, hlo, hhi]
      · rw [lumi1_SM hc, num1_eq, if_neg h1, if_neg (fun h => cS_ne_cM' (h.2.2.symm.trans hi)),
          if_neg (fun h => cS_ne_cM' (h.2.symm.trans hi)), hi]
  · exact absurd h1 hE
  · exact absurd hS h1
  · exact absurd h1 hE

/-! ## Stage 2 of a cycle -/

/-- **Stage 2** (`C2`): no S, some M.  An M robot turns E where it is, or (one E point) goes to it
as M; an E robot stays. -/
theorem eval_C2 (hnS : ∀ j, (cf j).2 ≠ cS) (hM : ∃ j, (cf j).2 = cM) (i : Fin 3) (b : Bool) :
    ((cf i).2 = cM → lumi1 cf i b = (cE, (cf i).1) ∨ lumi1 cf i b = (cM, (cf i).1) ∨
        ∃ j, (cf j).2 = cE ∧ lumi1 cf i b = (cM, (cf j).1)) ∧
      ((cf i).2 = cE → lumi1 cf i b = (cE, (cf i).1)) := by
  have hS : ¬ ∃ j, (cf j).2 = cS := fun ⟨j, hj⟩ => hnS j hj
  rcases colset1_cases cf with ⟨h1, -⟩ | ⟨-, -, -, hc⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ |
    ⟨-, -, hE, hc⟩ | ⟨h1, -⟩
  · exact absurd h1 hS
  · refine ⟨fun _ => Or.inl (lumi1_M hc i b), fun hi => ?_⟩
    exfalso; have := mem_colset1.2 ⟨i, hi⟩; rw [hc] at this; simp [cM, cE] at this
  · exact absurd hM h1
  · exact absurd h1 hS
  · exact absurd h1 hS
  · rw [lumi1_ME hc]
    by_cases h1 : num1 cf cE = 1 ∧ 2 ≤ (occ1 cf).card
    · rw [if_pos h1]
      obtain ⟨e, he⟩ := Finset.card_eq_one.1 (by rw [← num1_eq]; exact h1.1)
      have hpE : pE1 cf = e := by rw [pE1, ePts1_eq, he, avg1_singleton]
      obtain ⟨j, hj, hje⟩ := mem_ptsOf.1 (show e ∈ ptsOf cf cE by rw [he]; simp)
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · by_cases h2 : (cf i).1 ≠ pE1 cf
        · rw [if_pos h2, hi, hpE, ← hje]; exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
        · rw [if_neg h2, hi]; exact Or.inr (Or.inl rfl)
      · have : (cf i).1 = pE1 cf := by
          have h3 : (cf i).1 ∈ ptsOf cf cE := mem_ptsOf.2 ⟨i, hi, rfl⟩
          rw [he, Finset.mem_singleton] at h3; rw [h3, hpE]
        rw [if_neg (not_not.2 this), hi]
    · rw [if_neg h1]
      refine ⟨fun hi => Or.inl (by rw [if_pos hi]), fun hi => ?_⟩
      rw [if_neg (by rw [hi]; exact cM_ne_cE'.symm), hi]
  · exact absurd h1 hS

/-! ## Gathering on the E point -/

/-- **Gathering on one E point** (`GPa`): E robots and S robots on `g`.  An E robot stays; an S
robot stays or turns E; an M robot stays, goes to `g`, or (alone with the others on `g`) turns E. -/
theorem eval_GPa {g : ℝ} (hE : ∃ j, (cf j).2 = cE) (hEg : ∀ j, (cf j).2 = cE → (cf j).1 = g)
    (hSg : ∀ j, (cf j).2 = cS → (cf j).1 = g) (i : Fin 3) (b : Bool) :
    ((cf i).2 = cE → lumi1 cf i b = (cE, g)) ∧
      ((cf i).2 = cS → lumi1 cf i b = (cS, g) ∨ lumi1 cf i b = (cE, g)) ∧
      ((cf i).2 = cM → lumi1 cf i b = (cM, (cf i).1) ∨ lumi1 cf i b = (cM, g) ∨
        (lumi1 cf i b = (cE, (cf i).1) ∧ (cf i).1 = g)) := by
  have hpts : ptsOf cf cE = {g} := by
    apply ptsOf_eq; intro x; simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; obtain ⟨j, hj⟩ := hE; exact ⟨j, hj, hEg j hj⟩
    · rintro ⟨j, hj, rfl⟩; exact hEg j hj
  have hnum : num1 cf cE = 1 := by rw [num1_eq, hpts, Finset.card_singleton]
  have hpE : pE1 cf = g := by rw [pE1, ePts1_eq, hpts, avg1_singleton]
  rcases colset1_cases cf with ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, hc⟩ | ⟨-, -, h1, -⟩ |
    ⟨-, hM, -, hc⟩ | ⟨hS, -, -, hc⟩ | ⟨-, -, -, hc⟩
  · exact absurd hE h1
  · exact absurd hE h1
  · -- all E, all on g
    have hall : ∀ j, (cf j).2 = cE := by
      intro j; have := (mem_colset1 (cf := cf)).2 ⟨j, rfl⟩; rw [hc, Finset.mem_singleton] at this; exact this
    have hk : (occ1 cf).card = 1 := by
      rw [occ1_eq (s := {g}) (by
        intro x; simp only [Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨0, hEg 0 (hall 0)⟩
        · rintro ⟨j, rfl⟩; exact hEg j (hall j)), Finset.card_singleton]
    refine ⟨fun hi => ?_, fun hi => absurd (hall i ▸ hi) cS_ne_cE'.symm,
      fun hi => absurd (hall i ▸ hi) cM_ne_cE'.symm⟩
    rw [lumi1_E hc, if_pos hk, hi, hEg i hi]
  · exact absurd hE h1
  · -- S and E, all on g
    have hall : ∀ j, (cf j).1 = g := by
      intro j; rcases col3 (cf j).2 with h | h | h
      · exact hSg j h
      · exact absurd ⟨j, h⟩ hM
      · exact hEg j h
    have hk : (occ1 cf).card = 1 := by
      rw [occ1_eq (s := {g}) (by
        intro x; simp only [Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨0, hall 0⟩
        · rintro ⟨j, rfl⟩; exact hall j), Finset.card_singleton]
    have h2 : ¬ (occ1 cf).card = 2 := by rw [hk]; decide
    have h3 : ¬ ((occ1 cf).card = 3 ∧ ∀ x ∈ inner1 cf, colsAt1 cf x = {cE}) := by
      rw [hk]; intro h; exact absurd h.1 (by decide)
    refine ⟨fun hi => ?_, fun hi => Or.inl ?_, fun hi => absurd ⟨i, hi⟩ hM⟩
    · rw [lumi1_SE hc, if_neg h2, if_neg h3, hi, hall i]
    · rw [lumi1_SE hc, if_neg h2, if_neg h3, hi, hall i]
  · -- M and E
    rw [lumi1_ME hc, hnum, hpE]
    refine ⟨fun hi => ?_, fun hi => absurd ⟨i, hi⟩ hS, fun hi => ?_⟩
    · have := hEg i hi
      split_ifs with h1 h2
      · exact absurd this h2
      · rw [hi, this]
      · rename_i h; exact absurd (h.symm.trans hi) cM_ne_cE'
      · rw [hi, this]
    · split_ifs with h1 h2
      · right; left; rw [hi]
      · left; rw [hi]
      · right; right
        refine ⟨rfl, ?_⟩
        -- one point: everyone on g
        have hk : (occ1 cf).card ≤ 1 := by
          by_contra h; exact h1 ⟨rfl, by omega⟩
        obtain ⟨j, hj⟩ := hE
        have hg : g ∈ occ1 cf := mem_occ1_iff.2 ⟨j, hEg j hj⟩
        exact Finset.card_le_one.1 hk _ (mem_occ1 cf i) _ hg
  · -- S, M and E
    have hSE : ((occ1 cf).filter fun x => cS ∈ colsAt1 cf x ∨ cE ∈ colsAt1 cf x).card = 1 := by
      rw [filterSE_eq, hpts]
      have : ptsOf cf cS ⊆ {g} := by
        intro x hx; obtain ⟨j, hj, rfl⟩ := mem_ptsOf.1 hx; rw [hSg j hj]; simp
      rw [Finset.union_eq_right.2 this, Finset.card_singleton]
    rw [lumi1_SME hc]
    refine ⟨fun hi => ?_, fun hi => Or.inr ?_, fun hi => Or.inl ?_⟩
    · rw [if_neg (fun h => cS_ne_cE' (h.2.symm.trans hi)),
        if_neg (fun h => cS_ne_cE' (h.2.2.2.1.symm.trans hi)), hi, hEg i hi]
    · rw [if_pos ⟨hSE, hi⟩, hSg i hi]
    · rw [if_neg (fun h => cS_ne_cM' (h.2.symm.trans hi)),
        if_neg (fun h => cS_ne_cM' (h.2.2.2.1.symm.trans hi)), hi]

/-! ## Back to S on two points -/

/-- **Back to S** (`C3a`): no M, some E, two points.  Every robot writes S where it is. -/
theorem eval_C3a (hnM : ∀ j, (cf j).2 ≠ cM) (hE : ∃ j, (cf j).2 = cE) (hk : (occ1 cf).card = 2)
    (i : Fin 3) (b : Bool) : lumi1 cf i b = (cS, (cf i).1) := by
  have hM : ¬ ∃ j, (cf j).2 = cM := fun ⟨j, hj⟩ => hnM j hj
  have hci : (cf i).2 = cS ∨ (cf i).2 = cE := by
    rcases col3 (cf i).2 with h | h | h
    · exact Or.inl h
    · exact absurd h (hnM i)
    · exact Or.inr h
  rcases colset1_cases cf with ⟨-, -, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, -, hc⟩ | ⟨-, h1, -⟩ |
    ⟨-, -, -, hc⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · exact absurd hE h1
  · exact absurd h1 hM
  · rw [lumi1_E hc, if_neg (by rw [hk]; decide), if_pos hk]
  · exact absurd h1 hM
  · rw [lumi1_SE hc, if_pos hk]
    rcases hci with h | h
    · rw [if_neg (by rw [h]; exact cS_ne_cE'), h]
    · rw [if_pos h]
  · exact absurd h1 hM
  · exact absurd h1 hM

end MobilityMatters.Survey.Gathering.Nakai
