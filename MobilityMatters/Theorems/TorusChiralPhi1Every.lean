module

public import MobilityMatters.Theorems.TorusChiralPhi1Local
public import MobilityMatters.Theorems.TorusChiralTwoEvery
public import MobilityMatters.Theorems.TorusThreePhi1Every

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Three robots with two colours explore every torus with chirality, `φ = 1`, sides at least four

**Linkage to the survey (artifact audit, hub task 330).**  Class: a supporting file of a proof of
generated rows.  `c112_solves` is used by `Survey/ExplorationLuminous/GeneratedTorusPhi1.lean`
(`c112_meets`) for the rows `obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_0`
(`result_chirality`) and `obligation_optimal_agents_torus_fsync_perpetual_chirality`
(`optimal_agents_chirality`), and for the upper half of the colour optimality
(`colours_two_upper_chirality`).  c112 is search-found, not the paper's `A₁`; the rows ask for some
algorithm.  Reachable (root import).

The algorithm **c112** (three robots, two colours, chirality; `Theorems/TorusChiralPhi1Local.lean`)
**explores every `C × R` torus with `C, R ≥ 4` perpetually**, with exclusivity, under every
admissible scheduler of the torus model with `φ = 1` and the four rotations as frames
(`Assemble/LuminousTorusPhi1.lean`, `assembleChirality`): `c112_solves`.  The sides
`C, R ≥ 4 = 3 · 1 + 1` are exactly the tori the model lets an algorithm of three robots admit.

The proof is the one of `Theorems/TorusThreePhi1Every.lean` (A₂ at `φ = 1`), whose faithfulness
criterion at distance one (`Faithful1`, `Sep1`) it reuses:

* **the cycle** (`cycle`): from the column `K` at `X`, the robots make `S1`, `S2`, `S3`, the
  vertical pair travels east (`T k`, `2 ≤ k ≤ C`, `step_travel`) until it is above the landmark
  left at `X + (1, -1)` (`T (C + 1)`, which is the column `K'` at `X + (1, -1)`, `relift_T`),
  after `C + 3` rounds; meanwhile every node of the row of `X` was visited;
* **exclusivity** (`phase_all`, `phase_inj`, `phase_step`) and **perpetual exploration**
  (`c112_explores`: the `n`-th cycle visits the row `-n`).
-/

namespace MobilityMatters.Theorems.TorusChiralPhi1Every

open MobilityMatters.Assemble.LuminousTorus (act allFrames rotFrames slot Pos shift TCell TConfig
  TMove wcell isFar occT contentT countT)
open MobilityMatters.Assemble.LuminousTorusPhi1 (nb4 viewIn canonF leastOf better TView TorusAlgo
  stepT runT AdmissibleT SolvesTorus viewT)
open MobilityMatters.Theorems.TorusChiralPhi1Local
open MobilityMatters.Theorems.TorusChiralTwoLocal (Q cA cB sameSetQ occC combosQ)
open MobilityMatters.Theorems.TorusChiralTwoTorus (RealAt realAt_congr sameSetQ_iff realAt_proj
  realAt_shift occC_cons rel_mem relpos_mem mem_fst occC_iff NoSwap mem_combosQ mem_zip_mapQ)
open MobilityMatters.Theorems.TorusChiralTwoEvery (realAt_map realAt_relift occC_append_far
  occC_map_shift)
open MobilityMatters.Theorems.TorusThreePhi1Every (near1 nb4_mem_near near1_bound Faithful1 Sep1
  faithful_of_sep1 act_nb isFar_nb nb_l1 far_of leastOf_congr canonF_congr)
open MobilityMatters.Theorems.TorusQ4Local (P noSwapB)
open MobilityMatters.Theorems.TorusQ4Torus (proj shift_proj proj_add proj_eq_iff proj_add_cancel
  dvd_small)

variable {C R : ℕ}

lemma faithful_box2 (hC : 4 ≤ C) (hR : 4 ≤ R) (S : List Q) (h : box2 S = true) :
    Faithful1 C R (S.map Prod.fst) := by
  apply faithful_of_sep1 hC hR
  intro p hp q hq
  left
  simp only [box2, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
  exact h x hx y hy

/-! ## The view of a robot on the torus is its view in the plane -/

lemma optAt_patOf (S : List Q) (p : P) (s : Fin 4) :
    optAt (patOf S p) (nb4 s) = occC S (p + nb4 s) := by
  fin_cases s <;> rfl

lemma cellsOfC_nb (S : List Q) (p : P) (s : Fin 4) :
    cellsOfC (patOf S p) (nb4 s) = cellAtC (fun u => occC S (p + u)) (nb4 s) := by
  unfold cellsOfC cellAtC
  rw [optAt_patOf]

section view

variable {c : TConfig C R 2 3} {X : P} {S : List Q} {rel : Fin 3 → P}
  (hc : ∀ i, (c i).pos = proj C R (X + rel i)) (hinj : Function.Injective rel)
  (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : Faithful1 C R (S.map Prod.fst))
include hc hinj himg hfa

lemma pos_inj (i j : Fin 3) (h : (c i).pos = (c j).pos) : i = j := by
  rw [hc, hc, proj_add_cancel] at h
  have h0 : ((0 : ℤ), (0 : ℤ)) = (0 : P) := rfl
  have := hfa (rel i) (relpos_mem himg i) (rel j) (relpos_mem himg j) (0, 0)
    (by simp [near1]) (by rw [h0, add_zero]; exact h)
  rw [h0, add_zero] at this
  exact hinj this

lemma count_eq (q : Pos C R) (j : Fin 2) :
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

lemma content_at (i : Fin 3) (o : P) (ho : o ∈ near1) :
    contentT c (proj C R (X + rel i + o)) =
      List.ofFn fun j : Fin 2 => if occC S (rel i + o) = some j then 1 else 0 := by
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

lemma wcell_nb (i : Fin 3) (s : Fin 4) :
    wcell c (c i).pos (nb4 s) = cellAtC (fun u => occC S (rel i + u)) (nb4 s) := by
  unfold wcell cellAtC
  simp only [hc, shift_proj, isFar_nb, Bool.false_eq_true, false_and, ite_false]
  rw [content_at hc hinj himg hfa i _ (nb4_mem_near s)]

lemma viewIn_eq (i : Fin 3) (g : Fin 8) :
    viewIn g (wcell c (c i).pos) = viewIn g (cellsOfC (patOf S (rel i))) := by
  funext j
  unfold viewIn
  obtain ⟨s, hs⟩ := act_nb g j
  rw [hs, wcell_nb hc hinj himg hfa, cellsOfC_nb]

end view

/-! ## The move of a robot -/

lemma pm_spec (b : Fin 2 × List (Option (Fin 2))) (hb : inTab b = true) :
    ∀ x ∈ movesC rotFrames b.1 (cellsOfC b.2), x ∈ pm b := by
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
    rw [← hk] at hx
    exact cmTab_spec e he x hx

lemma cmTab_near : ∀ e ∈ cmTab, ∀ x ∈ e.2, x.1 ∈ near1 := by decide

lemma pm_near (b : Fin 2 × List (Option (Fin 2))) : ∀ x ∈ pm b, x.1 ∈ near1 := by
  unfold pm
  cases h : cmTab.find? (fun e => decide (e.1 = b)) with
  | none => simp
  | some e => exact cmTab_near e (List.mem_of_find?_eq_some h)

lemma inTab_of_pm {b : Fin 2 × List (Option (Fin 2))} {x : P × Fin 2} (h : pm b = [x]) :
    inTab b = true := by
  unfold pm at h
  unfold inTab
  cases hf : cmTab.find? (fun e => decide (e.1 = b)) with
  | none => rw [hf] at h; simp at h
  | some e =>
    have := List.find?_some hf
    exact List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some hf, this⟩

/-- **The move and the new colour of a robot are those of the table.** -/
lemma move_mem {c : TConfig C R 2 3} {X : P} {S : List Q} {rel : Fin 3 → P}
    (hc : ∀ i, (c i).pos = proj C R (X + rel i)) (hinj : Function.Injective rel)
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : Faithful1 C R (S.map Prod.fst))
    (i : Fin 3) (g : Fin 8) (hg : g ∈ rotFrames)
    (hgv : viewIn g (wcell c (c i).pos) = canonF rotFrames (wcell c (c i).pos))
    (htab : inTab ((c i).col, patOf S (rel i)) = true) :
    (act g (c112Rule (viewT rotFrames c i)).2.vec, (c112Rule (viewT rotFrames c i)).1) ∈
      pm ((c i).col, patOf S (rel i)) := by
  have hv := viewIn_eq hc hinj himg hfa i
  have hcan := canonF_congr hv rotFrames
  apply pm_spec _ htab
  unfold movesC
  rw [List.mem_map]
  refine ⟨g, ?_, ?_⟩
  · rw [List.mem_filter]
    refine ⟨hg, ?_⟩
    rw [← hv g, ← hcan]
    exact decide_eq_true hgv
  · unfold c112Rule viewT
    rw [hcan]

/-! ## A round -/

/-- One round of c112 at `φ = 1`, with the four rotations. -/
def tstep (σ : Fin 3 → Fin 8) (c : TConfig C R 2 3) : TConfig C R 2 3 :=
  stepT rotFrames c112Algo σ c

lemma tstep_pos (σ : Fin 3 → Fin 8) (c : TConfig C R 2 3) (i : Fin 3) :
    (tstep σ c i).pos = shift (c i).pos (act (σ i) (c112Rule (viewT rotFrames c i)).2.vec) := rfl

lemma tstep_col (σ : Fin 3 → Fin 8) (c : TConfig C R 2 3) (i : Fin 3) :
    (tstep σ c i).col = (c112Rule (viewT rotFrames c i)).1 := rfl

/-- The frames `σ` are admissible for the configuration `c` (at `φ = 1`, rotations). -/
def Adm (c : TConfig C R 2 3) (σ : Fin 3 → Fin 8) : Prop :=
  ∀ i, σ i ∈ rotFrames ∧ viewIn (σ i) (wcell c (c i).pos) = canonF rotFrames (wcell c (c i).pos)

/-- **A round from a safe set is a round of the plane**, without a swap. -/
theorem step_safe {c : TConfig C R 2 3} {X : P} {S : List Q} (σ : Fin 3 → Fin 8) (hσ : Adm c σ)
    (hreal : RealAt c X S) (hok : stepOK S = true) (hfa : Faithful1 C R (S.map Prod.fst)) :
    (∃ S' ∈ succQ S, RealAt (tstep σ c) X S') ∧ NoSwap c (tstep σ c) := by
  obtain ⟨rel, hc, hinj, himg⟩ := hreal
  simp only [stepOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨htab, hcomb⟩ := hok
  obtain ⟨δ, hδdef⟩ : ∃ δ : Fin 3 → P, ∀ i, δ i = act (σ i) (c112Rule (viewT rotFrames c i)).2.vec :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : Fin 3 → Fin 2, ∀ i, κ i = (c112Rule (viewT rotFrames c i)).1 :=
    ⟨_, fun _ => rfl⟩
  have hδ : ∀ i, (δ i, κ i) ∈ pm ((c i).col, patOf S (rel i)) := fun i => by
    rw [hδdef, hκdef]
    exact move_mem hc hinj himg hfa i (σ i) (hσ i).1 (hσ i).2
      (htab (rel i, (c i).col) (rel_mem himg i))
  obtain ⟨rel', hrel'⟩ : ∃ rel' : Fin 3 → P, ∀ i, rel' i = rel i + δ i := ⟨_, fun _ => rfl⟩
  have hpos : ∀ i, (tstep σ c i).pos = proj C R (X + rel' i) := by
    intro i
    rw [tstep_pos, hc, shift_proj, ← hδdef, hrel', add_assoc]
  have hcol : ∀ i, (tstep σ c i).col = κ i := fun i => by rw [tstep_col, hκdef]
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

/-- **A step of `chain_ok`**. -/
theorem step_goes (hC : 4 ≤ C) (hR : 4 ≤ R) {c : TConfig C R 2 3} {X : P} {S T : List Q}
    (σ : Fin 3 → Fin 8) (hσ : Adm c σ) (hreal : RealAt c X S) (h : goesTo S T = true) :
    RealAt (tstep σ c) X T ∧ NoSwap c (tstep σ c) := by
  simp only [goesTo, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hok, hbox⟩, hall⟩ := h
  obtain ⟨⟨S', hS', hreal'⟩, hsw⟩ := step_safe σ hσ hreal hok (faithful_box2 hC hR S hbox)
  exact ⟨realAt_congr hreal' (sameSetQ_iff (hall S' hS')), hsw⟩

/-! ## Determined rounds -/

theorem step_det {c : TConfig C R 2 3} {X : P} {S : List Q} (σ : Fin 3 → Fin 8) (hσ : Adm c σ)
    {rel : Fin 3 → P} (hc : ∀ i, (c i).pos = proj C R (X + rel i)) (hinj : Function.Injective rel)
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : Faithful1 C R (S.map Prod.fst))
    (mv : Fin 3 → P × Fin 2) (hmv : ∀ i, pm ((c i).col, patOf S (rel i)) = [mv i]) :
    ∀ i, (tstep σ c i).pos = proj C R (X + (rel i + (mv i).1)) ∧
      (tstep σ c i).col = (mv i).2 := by
  intro i
  have h := move_mem hc hinj himg hfa i (σ i) (hσ i).1 (hσ i).2 (inTab_of_pm (hmv i))
  rw [hmv i, List.mem_singleton] at h
  refine ⟨?_, ?_⟩
  · rw [tstep_pos, hc, shift_proj, ← add_assoc, ← congrArg Prod.fst h]
  · rw [tstep_col, ← congrArg Prod.snd h]

lemma noSwap_of {c c' : TConfig C R 2 3} {X : P} {S : List Q} {rel : Fin 3 → P}
    (hc : ∀ i, (c i).pos = proj C R (X + rel i))
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : Faithful1 C R (S.map Prod.fst))
    (d : Fin 3 → P) (hc' : ∀ i, (c' i).pos = proj C R (X + (rel i + d i)))
    (hd : ∀ i, d i ∈ near1)
    (hns : ∀ i j, i ≠ j → rel i + d i = rel j → rel j + d j = rel i → False) : NoSwap c c' := by
  intro i j hij ⟨h1, h2⟩
  rw [hc' i, hc j, proj_add_cancel] at h1
  rw [hc' j, hc i, proj_add_cancel] at h2
  exact hns i j hij (hfa _ (relpos_mem himg i) _ (relpos_mem himg j) _ (hd i) h1)
    (hfa _ (relpos_mem himg j) _ (relpos_mem himg i) _ (hd j) h2)

/-- **A determined round on a faithful set**: every robot `x` of `S` sees a pattern with the
single move `d x`; the robots go to the images, which are apart and do not swap. -/
theorem step_map {c : TConfig C R 2 3} {X : P}
    {S T : List Q} (σ : Fin 3 → Fin 8) (hσ : Adm c σ) (h : RealAt c X S)
    (hfa : Faithful1 C R (S.map Prod.fst)) (d : Q → P × Fin 2)
    (hd : ∀ x ∈ S, pm (x.2, patOf S x.1) = [d x])
    (hT : T = S.map fun x => (x.1 + (d x).1, (d x).2))
    (hpos : ∀ x ∈ S, ∀ y ∈ S, x.1 + (d x).1 = y.1 + (d y).1 → x = y)
    (hns : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.1 + (d x).1 = y.1 → y.1 + (d y).1 = x.1 → False) :
    RealAt (tstep σ c) X T ∧ NoSwap c (tstep σ c) := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  have hstep := step_det σ hσ hc hinj himg hfa (fun i => d (rel i, (c i).col))
    (fun i => hd _ (rel_mem himg i))
  refine ⟨realAt_map (fun x => (x.1 + (d x).1, (d x).2)) hT hpos himg hinj (fun i => hstep i), ?_⟩
  apply noSwap_of hc himg hfa (fun i => (d (rel i, (c i).col)).1) (fun i => (hstep i).1)
  · intro i
    exact pm_near _ _ (by rw [hd _ (rel_mem himg i)]; exact List.mem_singleton_self _)
  · intro i j hij e1 e2
    exact hns _ (rel_mem himg i) _ (rel_mem himg j)
      (fun h => hij (hinj (congrArg Prod.fst h))) e1 e2

/-! ## Patterns of the travel -/

lemma patOf_append_far (S : List Q) (x : Q) (p : P) (h : ∀ s : Fin 4, p + nb4 s ≠ x.1) :
    patOf (S ++ [x]) p = patOf S p := by
  unfold patOf
  apply List.map_congr_left
  intro s _
  exact occC_append_far _ _ _ (Ne.symm (h s))

lemma patOf_cons_far (S : List Q) (x : Q) (p : P) (h : ∀ s : Fin 4, p + nb4 s ≠ x.1) :
    patOf (x :: S) p = patOf S p := by
  unfold patOf
  apply List.map_congr_left
  intro s _
  rw [occC_cons, if_neg (Ne.symm (h s))]

lemma patOf_map_shift (S : List Q) (v p : P) :
    patOf (S.map fun x => (x.1 + v, x.2)) (p + v) = patOf S p := by
  unfold patOf
  apply List.map_congr_left
  intro s _
  rw [show p + v + nb4 s = p + nb4 s + v by abel, occC_map_shift]

lemma T_split (k : ℤ) : T k = PT.map (fun x => (x.1 + (k, 0), x.2)) ++ [((1, -1), cA)] := by
  simp [T, PT]

lemma patT_A {k : ℤ} (hk : 2 ≤ k) : patOf (T k) (k, 0) = patOf PT (0, 0) := by
  rw [T_split, patOf_append_far _ _ _ (far_of (by simp; omega))]
  convert patOf_map_shift PT (k, 0) (0, 0) using 2
  ext <;> simp

lemma patT_B {k : ℤ} (hk : 2 ≤ k) : patOf (T k) (k, 1) = patOf PT (0, 1) := by
  rw [T_split, patOf_append_far _ _ _ (far_of (by simp; omega))]
  convert patOf_map_shift PT (k, 0) (0, 1) using 2
  ext <;> simp

lemma patT_L {k : ℤ} (hk : 2 ≤ k) : patOf (T k) (1, -1) = patOf LA (0, 0) := by
  unfold T
  rw [patOf_cons_far _ _ _ (far_of (by simp; omega)),
    patOf_cons_far _ _ _ (far_of (by simp; omega))]
  have : ([((1, -1), cA)] : List Q) = LA.map fun x => (x.1 + (1, -1), x.2) := by
    simp [LA]
  rw [this]
  convert patOf_map_shift LA (1, -1) (0, 0) using 2
  ext <;> simp

lemma faithful_T (hC : 4 ≤ C) (hR : 4 ≤ R) {k : ℤ} (hk : 2 ≤ k) (hk' : k ≤ C) :
    Faithful1 C R ((T k).map Prod.fst) := by
  apply faithful_of_sep1 hC hR
  intro p hp q hq
  simp only [T, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
  simp only [Sep1] <;> omega

lemma box_of_goes {S T : List Q} (h : goesTo S T = true) : box2 S = true := by
  simp only [goesTo, Bool.and_eq_true] at h
  exact h.1.2

/-! ## The steps of the cycle -/

section steps

variable (hC : 4 ≤ C) (hR : 4 ≤ R) {c : TConfig C R 2 3} (σ : Fin 3 → Fin 8) (hσ : Adm c σ)
include hC hR hσ

/-- **A travelling round**: the vertical pair steps east, the landmark stays. -/
theorem step_travel {X : P} {k : ℤ} (hk : 2 ≤ k) (hk' : k ≤ C) (h : RealAt c X (T k)) :
    RealAt (tstep σ c) X (T (k + 1)) ∧ NoSwap c (tstep σ c) := by
  obtain ⟨pA, pB, pL⟩ := travel_pm
  refine step_map σ hσ h (faithful_T hC hR hk hk')
    (fun x => if x.1 = ((1, -1) : P) then ((0, 0), cA) else ((1, 0), x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · show pm (cA, patOf (T k) (k, 0)) = _
      rw [patT_A hk, pA]; simp
    · show pm (cB, patOf (T k) (k, 1)) = _
      rw [patT_B hk, pB]; simp
    · show pm (cA, patOf (T k) (1, -1)) = _
      rw [patT_L hk, pL]; simp
  · simp [T]
  · intro x hx y hy hxy
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [Prod.ext_iff] at hxy ⊢ <;> omega
  · intro x hx y hy hne e1 e2
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [Prod.ext_iff] at hne e1 e2 <;> omega

/-- A step of the chain. -/
theorem step_chain {X : P} {S T : List Q} (hg : goesTo S T = true) (h : RealAt c X S) :
    RealAt (tstep σ c) X T ∧ NoSwap c (tstep σ c) :=
  step_goes hC hR σ hσ h hg

end steps

/-- **The relift**: the pair above the next copy of the landmark (`T (C + 1)`) is the column
`K'` at `(1, -1)`. -/
theorem relift_T {c : TConfig C R 2 3} {X : P} (h : RealAt c X (T ((C : ℤ) + 1))) :
    RealAt c X K' := by
  have h' : RealAt c X [((1, 0), cA), ((1, 1), cB), ((1, -1), cA)] := by
    refine realAt_relift h (fun x => if x.1 = ((1, -1) : P) then x else (x.1 + (-(C : ℤ), 0), x.2))
      ?_ ?_ ?_
    · intro x hx
      simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [proj]
    · intro x hx y hy hxy
      simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [Prod.ext_iff] at hxy ⊢ <;> omega
    · simp [T]
  exact realAt_congr h' (sameSetQ_iff (by decide))

lemma K'_eq : K' = K.map fun x => (x.1 + (1, -1), x.2) := by decide

/-! ## The phase invariant -/

/-- **The phase invariant**: the configuration is one of the sets of the cycle. -/
def Phase (C R : ℕ) (c : TConfig C R 2 3) : Prop :=
  ∃ X : P, RealAt c X K ∨ RealAt c X S1 ∨ RealAt c X S2 ∨ RealAt c X S3 ∨
    ∃ k : ℤ, 2 ≤ k ∧ k ≤ (C : ℤ) ∧ RealAt c X (T k)

lemma inj_of {c : TConfig C R 2 3} {X : P} {S : List Q} (h : RealAt c X S)
    (hfa : Faithful1 C R (S.map Prod.fst)) : ∀ i j, (c i).pos = (c j).pos → i = j := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  exact pos_inj hc hinj himg hfa

/-- **In every phase the robots are on distinct nodes.** -/
theorem phase_inj (hC : 4 ≤ C) (hR : 4 ≤ R) {c : TConfig C R 2 3} (h : Phase C R c) :
    ∀ i j, (c i).pos = (c j).pos → i = j := by
  obtain ⟨g1, g2, g3, g4⟩ := chain_ok
  obtain ⟨X, hK | h1 | h2 | h3 | ⟨k, hk, hk', hT⟩⟩ := h
  · exact inj_of hK (faithful_box2 hC hR _ (box_of_goes g1))
  · exact inj_of h1 (faithful_box2 hC hR _ (box_of_goes g2))
  · exact inj_of h2 (faithful_box2 hC hR _ (box_of_goes g3))
  · exact inj_of h3 (faithful_box2 hC hR _ (box_of_goes g4))
  · exact inj_of hT (faithful_T hC hR hk hk')

/-- **The phase invariant is kept by every round, and no two robots swap.** -/
theorem phase_step (hC : 4 ≤ C) (hR : 4 ≤ R) {c : TConfig C R 2 3} (σ : Fin 3 → Fin 8)
    (hσ : Adm c σ) (h : Phase C R c) : Phase C R (tstep σ c) ∧ NoSwap c (tstep σ c) := by
  obtain ⟨g1, g2, g3, g4⟩ := chain_ok
  obtain ⟨X, hK | h1 | h2 | h3 | ⟨k, hk, hk', hT⟩⟩ := h
  · obtain ⟨h', hsw⟩ := step_chain hC hR σ hσ g1 hK
    exact ⟨⟨X, Or.inr (Or.inl h')⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := step_chain hC hR σ hσ g2 h1
    exact ⟨⟨X, Or.inr (Or.inr (Or.inl h'))⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := step_chain hC hR σ hσ g3 h2
    exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inl h')))⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := step_chain hC hR σ hσ g4 h3
    exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inr ⟨2, le_refl _, by omega, h'⟩)))⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := step_travel hC hR σ hσ hk hk' hT
    by_cases hlast : k = (C : ℤ)
    · subst hlast
      have hK' := relift_T h'
      rw [K'_eq] at hK'
      exact ⟨⟨_, Or.inl (realAt_shift _ hK')⟩, hsw⟩
    · exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, by omega, h'⟩)))⟩, hsw⟩

/-! ## The start -/

/-- **The start of c112 is the column `K`** at the origin. -/
theorem start_real : RealAt (c112Start C R) (0, 0) K := by
  refine ⟨![(0, 0), (0, 1), (0, 2)], fun i => ?_, fun i j h => ?_, fun x => ?_⟩
  · fin_cases i <;> simp [c112Start, MobilityMatters.Theorems.TorusQ4Torus.proj]
  · fin_cases i <;> fin_cases j <;> simp [Prod.ext_iff] at h ⊢
  · simp only [K, List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_succ,
      Fin.exists_fin_zero]
    constructor
    · rintro (rfl | rfl | rfl)
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (h | h | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)

/-! ## The run -/

section run

variable (C R) (hC : 4 ≤ C) (hR : 4 ≤ R)
  (σ : ℕ → Fin 3 → Fin 8) (hσ : AdmissibleT rotFrames c112Algo C R σ)

/-- The run of c112 under the scheduler `σ`. -/
abbrev run (t : ℕ) : TConfig C R 2 3 := runT rotFrames c112Algo C R σ t

lemma run_succ (t : ℕ) : run C R σ (t + 1) = tstep (σ t) (run C R σ t) := rfl

include hσ in
lemma adm (t : ℕ) : Adm (run C R σ t) (σ t) := fun i => hσ t i

include hC hR hσ in
/-- **Every configuration of the run is in a phase.** -/
theorem phase_all : ∀ t, Phase C R (run C R σ t)
  | 0 => ⟨(0, 0), Or.inl start_real⟩
  | t + 1 => (phase_step hC hR (σ t) (adm C R σ hσ t) (phase_all t)).1

/-- The node `q` is visited between the rounds `t0` and `t1`. -/
def VisIn (t0 t1 : ℕ) (q : Pos C R) : Prop := ∃ t, t0 ≤ t ∧ t ≤ t1 ∧ ∃ i, (run C R σ t i).pos = q

lemma visIn_of_real {t : ℕ} {X : P} {S : List Q} (h : RealAt (run C R σ t) X S) {v : Q}
    (hv : v ∈ S) : ∃ i, (run C R σ t i).pos = proj C R (X + v.1) := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  obtain ⟨i, rfl⟩ := (himg v).mp hv
  exact ⟨i, hc i⟩

include hC hR hσ in
/-- **The travel**: from `T 2`, the pair is at `2 + m` after `m` more rounds, up to the pair
above the next copy of the landmark. -/
theorem travel_run (t0 : ℕ) (X : P) (h : RealAt (run C R σ t0) X (T 2)) :
    ∀ m : ℕ, m ≤ C - 1 → RealAt (run C R σ (t0 + m)) X (T (2 + m)) := by
  intro m
  induction m with
  | zero => intro _; simpa using h
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have e : (2 : ℤ) + ((m + 1 : ℕ) : ℤ) = 2 + m + 1 := by push_cast; ring
    rw [e, show t0 + (m + 1) = t0 + m + 1 by ring, run_succ]
    exact (step_travel hC hR (σ _) (adm C R σ hσ _) (by omega) (by omega) hprev).1

include hC hR hσ in
/-- **One cycle**: from the column at `X`, after `C + 3` rounds the robots form the column at
`X + (1, -1)`, and every node of the row of `X` was visited. -/
theorem cycle (t0 : ℕ) (X : P) (h : RealAt (run C R σ t0) X K) :
    RealAt (run C R σ (t0 + C + 3)) (X + (1, -1)) K ∧
      ∀ x : ℤ, VisIn C R σ t0 (t0 + C + 3) (proj C R (X + (x, 0))) := by
  obtain ⟨g1, g2, g3, g4⟩ := chain_ok
  have h1 : RealAt (run C R σ (t0 + 1)) X S1 :=
    (step_chain hC hR (σ _) (adm C R σ hσ _) g1 h).1
  have h2 : RealAt (run C R σ (t0 + 2)) X S2 :=
    (step_chain hC hR (σ _) (adm C R σ hσ _) g2 h1).1
  have h3 : RealAt (run C R σ (t0 + 3)) X S3 :=
    (step_chain hC hR (σ _) (adm C R σ hσ _) g3 h2).1
  have h4 : RealAt (run C R σ (t0 + 4)) X (T 2) :=
    (step_chain hC hR (σ _) (adm C R σ hσ _) g4 h3).1
  have htr := travel_run C R hC hR σ hσ (t0 + 4) X h4
  have hTl : RealAt (run C R σ (t0 + C + 3)) X (T ((C : ℤ) + 1)) := by
    have := htr (C - 1) le_rfl
    rw [show t0 + 4 + (C - 1) = t0 + C + 3 by omega,
      show (2 : ℤ) + ((C - 1 : ℕ) : ℤ) = (C : ℤ) + 1 by
        push_cast [Nat.cast_sub (by omega : 1 ≤ C)]; ring] at this
    exact this
  have hK' := relift_T hTl
  rw [K'_eq] at hK'
  refine ⟨realAt_shift _ hK', ?_⟩
  -- the row of `X`: every node `X + (y, 0)`, `0 ≤ y < C`
  have hrow : ∀ y : ℤ, 0 ≤ y → y < C → VisIn C R σ t0 (t0 + C + 3) (proj C R (X + (y, 0))) := by
    intro y hy0 hy1
    by_cases hy : y = 0
    · subst hy
      obtain ⟨i, hi⟩ := visIn_of_real C R σ h (v := ((0, 0), cA)) (by simp [K])
      exact ⟨t0, le_rfl, by omega, i, hi⟩
    by_cases hy' : y = 1
    · subst hy'
      obtain ⟨i, hi⟩ := visIn_of_real C R σ h2 (v := ((1, 0), cA)) (by simp [S2])
      exact ⟨t0 + 2, by omega, by omega, i, hi⟩
    · have hm : (y - 2).toNat ≤ C - 1 := by omega
      have := htr (y - 2).toNat hm
      rw [show (2 : ℤ) + ((y - 2).toNat : ℤ) = y by rw [Int.toNat_of_nonneg (by omega)]; ring]
        at this
      obtain ⟨i, hi⟩ := visIn_of_real C R σ this (v := ((y, 0), cA)) (by simp [T])
      exact ⟨t0 + 4 + (y - 2).toNat, by omega, by omega, i, hi⟩
  intro x
  have hC0 : (0 : ℤ) < C := by omega
  have h0 := Int.emod_nonneg x (by omega : (C : ℤ) ≠ 0)
  have h1' := Int.emod_lt_of_pos x hC0
  have hv := hrow (x % C) h0 h1'
  have heq : proj C R (X + (x % C, 0)) = proj C R (X + (x, 0)) := by
    rw [proj_add X, proj_add X]
    congr 1
    rw [proj_eq_iff]
    refine ⟨⟨x / C, ?_⟩, by simp⟩
    have hd := Int.emod_add_mul_ediv x C
    simp only
    linarith
  rw [← heq]; exact hv

include hC hR hσ in
/-- **The column after `n` cycles** is at `(n, -n)`. -/
theorem column_at : ∀ n : ℕ, RealAt (run C R σ (n * (C + 3))) ((n : ℤ), -(n : ℤ)) K
  | 0 => by
    have h := (start_real : RealAt (c112Start C R) (0, 0) K)
    simp only [zero_mul, Nat.cast_zero, neg_zero]
    exact h
  | n + 1 => by
    have := (cycle C R hC hR σ hσ _ _ (column_at n)).1
    rw [show n * (C + 3) + C + 3 = (n + 1) * (C + 3) by ring] at this
    have e : (((n + 1 : ℕ) : ℤ), -((n + 1 : ℕ) : ℤ)) = ((n : ℤ), -(n : ℤ)) + (1, -1) := by
      ext <;> simp; ring
    rw [e]; exact this

include hC hR hσ in
/-- **Perpetual exploration**: every node of the torus is visited at arbitrarily late rounds. -/
theorem c112_explores : ∀ v : Pos C R, ∀ T : ℕ, ∃ t, T ≤ t ∧ ∃ i, (run C R σ t i).pos = v := by
  intro v T
  have : NeZero C := ⟨by omega⟩
  have : NeZero R := ⟨by omega⟩
  set n : ℕ := R * T + (R - v.2.val) with hn
  have hv2 := v.2.val_lt
  obtain ⟨-, hrow⟩ := cycle C R hC hR σ hσ _ _ (column_at C R hC hR σ hσ n)
  obtain ⟨t, ht0, -, i, hi⟩ := hrow ((v.1.val : ℤ) - n)
  refine ⟨t, ?_, i, ?_⟩
  · have : T ≤ n := by
      have : T ≤ R * T := Nat.le_mul_of_pos_left T (by omega)
      omega
    have : n ≤ n * (C + 3) := Nat.le_mul_of_pos_right n (by omega)
    omega
  · rw [hi]
    ext
    · simp [proj]
    · simp only [proj, Prod.snd_add]
      rw [show (-(n : ℤ) + 0 : ℤ) = ((v.2.val : ℕ) : ℤ) - ((R * (T + 1) : ℕ) : ℤ) by
        rw [hn]; push_cast [Nat.cast_sub (by omega : v.2.val ≤ R)]; ring]
      push_cast
      simp

end run

/-- **c112 solves perpetual exploration with exclusivity at `φ = 1`, with chirality, on every
torus with sides at least four.** -/
theorem c112_solves (C R : ℕ) (hC : 4 ≤ C) (hR : 4 ≤ R) : SolvesTorus rotFrames c112Algo C R := by
  refine ⟨fun i j h => ?_, fun σ hσ => ⟨fun t i j h => ?_, fun t i j hij => ?_, ?_⟩⟩
  · exact inj_of (start_real (C := C) (R := R))
      (faithful_box2 hC hR K (box_of_goes chain_ok.1)) i j h
  · exact phase_inj hC hR (phase_all C R hC hR σ hσ t) i j h
  · exact (phase_step hC hR (σ t) (adm C R σ hσ t) (phase_all C R hC hR σ hσ t)).2 i j hij
  · exact c112_explores C R hC hR σ hσ

end MobilityMatters.Theorems.TorusChiralPhi1Every

#print axioms MobilityMatters.Theorems.TorusChiralPhi1Every.c112_solves
