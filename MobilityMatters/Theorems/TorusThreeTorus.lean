module

public import MobilityMatters.Theorems.TorusThreeLocal
public import MobilityMatters.Theorems.TorusQ4Torus

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Three robots on the torus model: from the plane to the torus

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting lemma file, used by
`TorusThreeEvery` (`a2_solves`, rows `obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_0` and
the agent optimality rows of `GeneratedTorusThree.lean`).  Proves no row itself.  Reachable (root
import).

A configuration of A₂ on the `C × R` torus (`C, R ≥ 7`) is described by **lifted** robots of
the plane: a base point `X ∈ ℤ²` and the three robots at `X + rel i` with their colours
(`RealAt`).  When the lifted nodes are *faithful* (`FaithfulS`, from `TorusQ4Torus`) the view of
every robot on the torus is its view in the plane (`wcell_slot`), so its move and new colour are
one of those of the table (`move_mem`).

* `step_safe`: from a safe set (`stepOK`) every round of the torus is a round of the plane
  (`succQ`), without a swap; `step_goes`: the same for the steps of `chain_ok`;
* `step_travel`: the travelling pair moves one node per round, the landmark stays;
* `relift_D`: the departure, `C - 3` steps from the landmark, is the arrival three steps before
  the next copy of the landmark.
-/

namespace MobilityMatters.Theorems.TorusThreeTorus

open MobilityMatters.Assemble.LuminousTorus MobilityMatters.Theorems.TorusThreeLocal
open MobilityMatters.Theorems.TorusQ4Local (P noSwapB)
open MobilityMatters.Theorems.TorusQ4Torus (proj shift_proj proj_add proj_eq_iff proj_add_cancel
  dvd_small nearOffsets slot_mem_near near_bound FaithfulS far_half act_slot leastOf_congr
  canonF_congr)

variable {C R : ℕ}

/-! ## Faithful sets on the tori with sides at least seven -/

/-- The separation criterion for sides at least seven: two lifted nodes are close (a `5 × 5`
box) or far along one coordinate (at least three, and at least three short of a full turn). -/
def Sep7 (C R : ℕ) (p q : P) : Prop :=
  (q.1 - p.1 ≤ 4 ∧ p.1 - q.1 ≤ 4 ∧ q.2 - p.2 ≤ 4 ∧ p.2 - q.2 ≤ 4) ∨
  ((3 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ C - 3) ∨ (3 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ C - 3)) ∨
  ((3 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ R - 3) ∨ (3 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ R - 3))

lemma faithful_of_sep7 (hC : 7 ≤ C) (hR : 7 ≤ R) (S : List P)
    (h : ∀ p ∈ S, ∀ q ∈ S, Sep7 C R p q) : FaithfulS C R S := by
  intro p hp q hq o ho he
  obtain ⟨b1, b2, b3, b4⟩ := near_bound o ho
  rw [proj_eq_iff] at he
  obtain ⟨h1, h2⟩ := he
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  have hC' : (0 : ℤ) < C := by omega
  have hR' : (0 : ℤ) < R := by omega
  rcases h p hp q hq with hn | hx | hy
  · have e1 := dvd_small hC' h1 (by omega) (by omega)
    have e2 := dvd_small hR' h2 (by omega) (by omega)
    ext <;> simp <;> omega
  · exfalso
    rcases hx with hx | hx
    · have := dvd_small hC' h1 (by omega) (by omega); omega
    · have := dvd_small hC' h1 (by omega) (by omega); omega
  · exfalso
    rcases hy with hy | hy
    · have := dvd_small hR' h2 (by omega) (by omega); omega
    · have := dvd_small hR' h2 (by omega) (by omega); omega

lemma faithful_box4 (hC : 7 ≤ C) (hR : 7 ≤ R) (S : List Q) (h : box4 S = true) :
    FaithfulS C R (S.map Prod.fst) := by
  apply faithful_of_sep7 hC hR
  intro p hp q hq
  left
  simp only [box4, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
  exact h x hx y hy

/-! ## Lifted robots -/

/-- **The torus configuration `c` realises the lifted robots `X + S`**: the robots are at the
nodes `X + rel i`, the offsets `rel i` are distinct, and the robots with their colours are the
elements of `S`. -/
def RealAt (c : TConfig C R 3 3) (X : P) (S : List Q) : Prop :=
  ∃ rel : Fin 3 → P, (∀ i, (c i).pos = proj C R (X + rel i)) ∧ Function.Injective rel ∧
    ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x

lemma realAt_congr {c : TConfig C R 3 3} {X : P} {S S' : List Q} (h : RealAt c X S)
    (hS : ∀ q, q ∈ S ↔ q ∈ S') : RealAt c X S' := by
  obtain ⟨rel, h1, h2, h3⟩ := h
  exact ⟨rel, h1, h2, fun q => (hS q).symm.trans (h3 q)⟩

lemma sameSetQ_iff {a b : List Q} (h : sameSetQ a b = true) : ∀ q, q ∈ a ↔ q ∈ b := by
  simp only [sameSetQ, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact fun q => ⟨h.1 q, h.2 q⟩

lemma realAt_proj {c : TConfig C R 3 3} {X X' : P} {S : List Q} (h : RealAt c X S)
    (hX : proj C R X = proj C R X') : RealAt c X' S := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  refine ⟨rel, fun i => ?_, hinj, himg⟩
  rw [hc, proj_add, proj_add, hX]

/-- Moving the base point. -/
lemma realAt_shift {c : TConfig C R 3 3} {X : P} {S : List Q} (v : P)
    (h : RealAt c X (S.map fun x => (x.1 + v, x.2))) : RealAt c (X + v) S := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  refine ⟨fun i => rel i - v, fun i => ?_, fun i j hij => hinj (by simpa using hij), fun x => ?_⟩
  · rw [hc, add_assoc X v, add_sub_cancel]
  · constructor
    · intro hx
      obtain ⟨i, hi⟩ := (himg (x.1 + v, x.2)).mp (List.mem_map.mpr ⟨x, hx, rfl⟩)
      refine ⟨i, ?_⟩
      rw [Prod.ext_iff] at hi ⊢
      simp only at hi ⊢
      exact ⟨by rw [hi.1]; abel, hi.2⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp ((himg (rel i, (c i).col)).mpr ⟨i, rfl⟩)
      rw [Prod.ext_iff] at hye
      simp only at hye
      have : y = (rel i - v, (c i).col) := Prod.ext (eq_sub_of_add_eq hye.1) hye.2
      rw [← this]; exact hy

/-! ## The view of a robot on the torus is its view in the plane -/

lemma occC_cons (x : Q) (S : List Q) (u : P) :
    occC (x :: S) u = if x.1 = u then some x.2 else occC S u := by
  unfold occC
  by_cases h : x.1 = u <;> simp [List.find?_cons, h]

lemma optAt_patOf (S : List Q) (p : P) (s : Fin 12) :
    optAt (patOf S p) (slot s) = occC S (p + slot s) := by
  fin_cases s <;> rfl

lemma cellsOfC_slot (S : List Q) (p : P) (s : Fin 12) :
    cellsOfC (patOf S p) (slot s) = cellAtC (fun u => occC S (p + u)) (slot s) := by
  unfold cellsOfC cellAtC
  by_cases hfar : isFar (slot s) = true
  · obtain ⟨s', hs'⟩ := far_half s hfar
    rw [hs', optAt_patOf, optAt_patOf]
  · simp only [hfar, Bool.false_eq_true, false_and, ite_false, optAt_patOf]

section view

variable {c : TConfig C R 3 3} {X : P} {S : List Q} {rel : Fin 3 → P}
  (hc : ∀ i, (c i).pos = proj C R (X + rel i)) (hinj : Function.Injective rel)
  (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : FaithfulS C R (S.map Prod.fst))
include hc hinj himg hfa

omit hc hinj hfa in
lemma rel_mem (i : Fin 3) : (rel i, (c i).col) ∈ S := (himg _).mpr ⟨i, rfl⟩

omit hc hinj hfa in
lemma relpos_mem (i : Fin 3) : rel i ∈ S.map Prod.fst :=
  List.mem_map.mpr ⟨_, rel_mem himg i, rfl⟩

omit hc hinj hfa in
lemma mem_fst (q : P) : q ∈ S.map Prod.fst ↔ ∃ i, rel i = q := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, rfl⟩ := (himg x).mp hx
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact relpos_mem himg i

lemma occ_iff (i : Fin 3) (o : P) (ho : o ∈ nearOffsets) :
    occT c (proj C R (X + rel i + o)) ↔ rel i + o ∈ S.map Prod.fst := by
  unfold occT
  constructor
  · rintro ⟨j, hj⟩
    rw [hc, add_assoc, proj_add_cancel] at hj
    have := hfa (rel i) (relpos_mem himg i) (rel j) (relpos_mem himg j) o ho hj.symm
    rw [this]; exact relpos_mem himg j
  · intro h
    obtain ⟨j, hj⟩ := (mem_fst himg _).mp h
    exact ⟨j, by rw [hc, hj, add_assoc]⟩

lemma pos_inj (i j : Fin 3) (h : (c i).pos = (c j).pos) : i = j := by
  rw [hc, hc, proj_add_cancel] at h
  have h0 : ((0 : ℤ), (0 : ℤ)) = (0 : P) := rfl
  have := hfa (rel i) (relpos_mem himg i) (rel j) (relpos_mem himg j) (0, 0)
    (by simp [nearOffsets]) (by rw [h0, add_zero]; exact h)
  rw [h0, add_zero] at this
  exact hinj this

omit hc hfa in
lemma occC_iff (u : P) (j : Fin 3) : occC S u = some j ↔ ∃ i, rel i = u ∧ (c i).col = j := by
  unfold occC
  constructor
  · intro h
    obtain ⟨x, hx, hxj⟩ := Option.map_eq_some_iff.mp h
    have hxS := List.mem_of_find?_eq_some hx
    have hxu : x.1 = u := by simpa using List.find?_some hx
    obtain ⟨i, rfl⟩ := (himg x).mp hxS
    exact ⟨i, hxu, hxj⟩
  · rintro ⟨i, rfl, rfl⟩
    cases hf : S.find? (fun x => decide (x.1 = rel i)) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hf
      exact hf _ (rel_mem himg i) (by simp)
    | some x =>
      have hxS := List.mem_of_find?_eq_some hf
      have hxu : x.1 = rel i := by simpa using List.find?_some hf
      obtain ⟨i', hi'⟩ := (himg x).mp hxS
      have : i' = i := hinj (by rw [← hxu, ← hi'])
      subst this
      simp [← hi']

lemma count_eq (q : Pos C R) (j : Fin 3) :
    countT c q j = if ∃ i, (c i).pos = q ∧ (c i).col = j then 1 else 0 := by
  unfold countT
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk; exact pos_inj hc hinj himg hfa k i (hk.1.trans hi.1.symm)
    · rintro rfl; exact hi
  · rename_i h
    rw [Finset.card_eq_zero]
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hk => h ⟨k, hk⟩

lemma content_at (i : Fin 3) (o : P) (ho : o ∈ nearOffsets) :
    contentT c (proj C R (X + rel i + o)) =
      List.ofFn fun j : Fin 3 => if occC S (rel i + o) = some j then 1 else 0 := by
  unfold contentT
  congr 1
  funext j
  rw [count_eq hc hinj himg hfa]
  congr 1
  apply propext
  rw [occC_iff hinj himg]
  constructor
  · rintro ⟨k, hk, hkj⟩
    rw [hc, add_assoc, proj_add_cancel] at hk
    exact ⟨k, (hfa (rel i) (relpos_mem himg i) (rel k) (relpos_mem himg k) o ho hk.symm).symm, hkj⟩
  · rintro ⟨k, hk, hkj⟩
    exact ⟨k, by rw [hc, hk, add_assoc], hkj⟩

lemma wcell_slot (i : Fin 3) (s : Fin 12) :
    wcell c (c i).pos (slot s) = cellAtC (fun u => occC S (rel i + u)) (slot s) := by
  unfold wcell cellAtC
  simp only [hc, shift_proj]
  rw [content_at hc hinj himg hfa i _ (slot_mem_near s)]
  by_cases hfar : isFar (slot s) = true
  · obtain ⟨s', hs'⟩ := far_half s hfar
    rw [hs']
    have : rel i + slot s' ∈ S.map Prod.fst ↔ (occC S (rel i + slot s')).isSome = true := by
      rw [mem_fst himg, Option.isSome_iff_exists]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨(c k).col, (occC_iff hinj himg _ _).mpr ⟨k, hk, rfl⟩⟩
      · rintro ⟨j, hj⟩
        obtain ⟨k, hk, -⟩ := (occC_iff hinj himg _ _).mp hj
        exact ⟨k, hk⟩
    simp only [occ_iff hc hinj himg hfa i _ (slot_mem_near s')]
    simp only [hfar, true_and, this]
  · simp only [hfar, Bool.false_eq_true, false_and, ite_false]

lemma viewIn_eq (i : Fin 3) (g : Fin 8) :
    viewIn g (wcell c (c i).pos) = viewIn g (cellsOfC (patOf S (rel i))) := by
  funext j
  unfold viewIn
  obtain ⟨s, hs⟩ := act_slot g j
  rw [hs, wcell_slot hc hinj himg hfa, cellsOfC_slot]

end view

/-! ## The move of a robot -/

lemma pm_spec (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    (b : Fin 3 × List (Option (Fin 3))) (hb : inTab b = true) :
    ∀ x ∈ movesC F b.1 (cellsOfC b.2), x ∈ pm b := by
  unfold pm
  cases h : cmTab.find? (fun e => decide (e.1 = b)) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at h
    unfold inTab at hb
    obtain ⟨e, he, hb⟩ := List.any_eq_true.mp hb
    exact h e he hb
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hk : e.1 = b := by simpa using List.find?_some h
    intro x hx
    have := cmTab_spec e he
    rw [← hk] at hx
    rcases hF with rfl | rfl
    · exact this.1 x hx
    · exact this.2 x hx

lemma cmTab_near : ∀ e ∈ cmTab, ∀ x ∈ e.2, x.1 ∈ nearOffsets := by decide

lemma pm_near (b : Fin 3 × List (Option (Fin 3))) : ∀ x ∈ pm b, x.1 ∈ nearOffsets := by
  unfold pm
  cases h : cmTab.find? (fun e => decide (e.1 = b)) with
  | none => simp
  | some e => exact cmTab_near e (List.mem_of_find?_eq_some h)

lemma inTab_of_pm {b : Fin 3 × List (Option (Fin 3))} {x : P × Fin 3} (h : pm b = [x]) :
    inTab b = true := by
  unfold pm at h
  unfold inTab
  cases hf : cmTab.find? (fun e => decide (e.1 = b)) with
  | none => rw [hf] at h; simp at h
  | some e =>
    have := List.find?_some hf
    exact List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some hf, this⟩

/-- **The move and the new colour of a robot are those of the table** (the robot sees, on the
torus, the coloured pattern of its lifted node). -/
lemma move_mem (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    {c : TConfig C R 3 3} {X : P} {S : List Q} {rel : Fin 3 → P}
    (hc : ∀ i, (c i).pos = proj C R (X + rel i)) (hinj : Function.Injective rel)
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : FaithfulS C R (S.map Prod.fst))
    (i : Fin 3) (g : Fin 8) (hg : g ∈ F)
    (hgv : viewIn g (wcell c (c i).pos) = canonF F (wcell c (c i).pos))
    (htab : inTab ((c i).col, patOf S (rel i)) = true) :
    (act g (a2Rule (viewT F c i)).2.vec, (a2Rule (viewT F c i)).1) ∈
      pm ((c i).col, patOf S (rel i)) := by
  have hv := viewIn_eq hc hinj himg hfa i
  have hcan := canonF_congr hv F
  apply pm_spec F hF _ htab
  unfold movesC
  rw [List.mem_map]
  refine ⟨g, ?_, ?_⟩
  · rw [List.mem_filter]
    refine ⟨hg, ?_⟩
    rw [← hv g, ← hcan]
    exact decide_eq_true hgv
  · unfold a2Rule viewT
    rw [hcan]

/-! ## A round -/

/-- One round of A₂ (the round of the model, at the types of three robots and three colours). -/
def tstep (F : List (Fin 8)) (σ : Fin 3 → Fin 8) (c : TConfig C R 3 3) : TConfig C R 3 3 :=
  stepT F a2Algo σ c

lemma tstep_pos (F : List (Fin 8)) (σ : Fin 3 → Fin 8) (c : TConfig C R 3 3) (i : Fin 3) :
    (tstep F σ c i).pos = shift (c i).pos (act (σ i) (a2Rule (viewT F c i)).2.vec) := rfl

lemma tstep_col (F : List (Fin 8)) (σ : Fin 3 → Fin 8) (c : TConfig C R 3 3) (i : Fin 3) :
    (tstep F σ c i).col = (a2Rule (viewT F c i)).1 := rfl

/-- The frames `σ` are admissible for the configuration `c`. -/
def Adm (F : List (Fin 8)) (c : TConfig C R 3 3) (σ : Fin 3 → Fin 8) : Prop :=
  ∀ i, σ i ∈ F ∧ viewIn (σ i) (wcell c (c i).pos) = canonF F (wcell c (c i).pos)

/-- No two robots swap along an edge during the round from `c` to `c'`. -/
def NoSwap (c c' : TConfig C R 3 3) : Prop :=
  ∀ i j, i ≠ j → ¬ ((c' i).pos = (c j).pos ∧ (c' j).pos = (c i).pos)

lemma mem_combosQ : ∀ (ls : List (List Q)) (l : List Q),
    l ∈ combosQ ls ↔ List.Forall₂ (· ∈ ·) l ls
  | [], l => by simp [combosQ]
  | x :: ls, l => by
    rw [List.forall₂_cons_right_iff]
    simp only [combosQ, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨m, hm, r, hr, rfl⟩
      exact ⟨m, r, hm, (mem_combosQ ls r).mp hr, rfl⟩
    · rintro ⟨m, r, hm, hr, rfl⟩
      exact ⟨m, hm, r, (mem_combosQ ls r).mpr hr, rfl⟩

lemma mem_zip_mapQ (g : Q → Q) : ∀ (l : List Q), ∀ q ∈ l,
    (q.1, (g q).1) ∈ (l.map Prod.fst).zip ((l.map g).map Prod.fst)
  | [], q, h => by simp at h
  | a :: l, q, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_zip_mapQ g l q h)

/-- **A round from a safe set is a round of the plane**: the new configuration realises one of
the successors `succQ S`, and no two robots swap. -/
theorem step_safe (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    {c : TConfig C R 3 3} {X : P} {S : List Q} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
    (hreal : RealAt c X S) (hok : stepOK S = true) (hfa : FaithfulS C R (S.map Prod.fst)) :
    (∃ S' ∈ succQ S, RealAt (tstep F σ c) X S') ∧ NoSwap c (tstep F σ c) := by
  obtain ⟨rel, hc, hinj, himg⟩ := hreal
  simp only [stepOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨htab, hcomb⟩ := hok
  obtain ⟨δ, hδdef⟩ : ∃ δ : Fin 3 → P, ∀ i, δ i = act (σ i) (a2Rule (viewT F c i)).2.vec :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : Fin 3 → Fin 3, ∀ i, κ i = (a2Rule (viewT F c i)).1 :=
    ⟨_, fun _ => rfl⟩
  have hδ : ∀ i, (δ i, κ i) ∈ pm ((c i).col, patOf S (rel i)) := fun i => by
    rw [hδdef, hκdef]
    exact move_mem F hF hc hinj himg hfa i (σ i) (hσ i).1 (hσ i).2
      (htab (rel i, (c i).col) (rel_mem himg i))
  obtain ⟨rel', hrel'⟩ : ∃ rel' : Fin 3 → P, ∀ i, rel' i = rel i + δ i := ⟨_, fun _ => rfl⟩
  have hpos : ∀ i, (tstep F σ c i).pos = proj C R (X + rel' i) := by
    intro i
    rw [tstep_pos, hc, shift_proj, ← hδdef, hrel', add_assoc]
  have hcol : ∀ i, (tstep F σ c i).col = κ i := fun i => by rw [tstep_col, hκdef]
  classical
  let g : Q → Q := fun q => if h : ∃ i, (rel i, (c i).col) = q then (rel' h.choose, κ h.choose)
    else q
  have hg : ∀ i, g (rel i, (c i).col) = (rel' i, κ i) := by
    intro i
    have h : ∃ j, (rel j, (c j).col) = (rel i, (c i).col) := ⟨i, rfl⟩
    have hci : h.choose = i := hinj (congrArg Prod.fst h.choose_spec)
    simp only [g, h, dite_true, hci]
  have hD : S.map g ∈ succQ S := by
    unfold succQ
    rw [mem_combosQ, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro q hq
    obtain ⟨i, rfl⟩ := (himg q).mp hq
    rw [hg]
    unfold optsQ
    exact List.mem_map.mpr ⟨(δ i, κ i), hδ i, by rw [hrel']⟩
  obtain ⟨hnd, hsw⟩ := hcomb _ hD
  have hinj' : Function.Injective rel' := by
    intro i j h
    have h' : (g (rel i, (c i).col)).1 = (g (rel j, (c j).col)).1 := by rw [hg, hg]; exact h
    rw [List.map_map] at hnd
    have := List.inj_on_of_nodup_map hnd (rel_mem himg i) (rel_mem himg j) h'
    exact hinj (congrArg Prod.fst this)
  refine ⟨⟨S.map g, hD, rel', hpos, hinj', ?_⟩, ?_⟩
  · intro q
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, rfl⟩ := (himg x).mp hx
      exact ⟨i, by rw [hg, hcol]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(rel i, (c i).col), rel_mem himg i, by rw [hg, hcol]⟩
  · intro i j hij ⟨h1, h2⟩
    rw [hpos, hc, proj_add_cancel] at h1 h2
    rw [hrel'] at h1 h2
    have e1 := hfa (rel i) (relpos_mem himg i) (rel j) (relpos_mem himg j) (δ i)
      (pm_near _ _ (hδ i)) h1
    have e2 := hfa (rel j) (relpos_mem himg j) (rel i) (relpos_mem himg i) (δ j)
      (pm_near _ _ (hδ j)) h2
    simp only [noSwapB, List.all_eq_true] at hsw
    have := hsw _ (mem_zip_mapQ g S _ (rel_mem himg i)) _ (mem_zip_mapQ g S _ (rel_mem himg j))
    simp only [hg, hrel', Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq] at this
    rcases this with (h | h) | h
    · exact h e1
    · exact h e2
    · exact hij (hinj h)

/-- **A step of `chain_ok`**: from a set `S` with `goesTo S T`, the next configuration realises
`T`, without a swap. -/
theorem step_goes (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    (hC : 7 ≤ C) (hR : 7 ≤ R) {c : TConfig C R 3 3} {X : P} {S T : List Q}
    (σ : Fin 3 → Fin 8) (hσ : Adm F c σ) (hreal : RealAt c X S) (h : goesTo S T = true) :
    RealAt (tstep F σ c) X T ∧ NoSwap c (tstep F σ c) := by
  simp only [goesTo, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hok, hbox⟩, hall⟩ := h
  obtain ⟨⟨S', hS', hreal'⟩, hsw⟩ := step_safe F hF σ hσ hreal hok (faithful_box4 hC hR S hbox)
  exact ⟨realAt_congr hreal' (sameSetQ_iff (hall S' hS')), hsw⟩

end MobilityMatters.Theorems.TorusThreeTorus
