module

public import MobilityMatters.Theorems.TorusThreePhi1Local
public import MobilityMatters.Theorems.TorusThreeEvery

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Three robots explore every torus with `φ = 1` and sides at least four

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting file of row proofs.
`a2_solves` is used by `Survey/ExplorationLuminous/GeneratedTorusPhi1.lean` (`a2_meets`,
`a2_meets_chirality`) for the rows `obligation_Darwich2023Torus_torus_fsync_perpetual_0`
(`result_A2`) and `obligation_optimal_agents_torus_fsync_perpetual`; its faithfulness criterion is
reused by `TorusChiralPhi1Every`.  Reachable (root import).

The algorithm **A₂** of Darwich et al. (three robots, three colours;
`Theorems/TorusThreePhi1Local.lean`) **explores every `C × R` torus with `C, R ≥ 4`
perpetually**, with exclusivity, under every admissible scheduler of the torus model with
`φ = 1` (`Assemble/LuminousTorusPhi1.lean`), without chirality (the eight frames) and with
chirality (the four rotations): `a2_solves`.  The sides `C, R ≥ 4 = 3 · 1 + 1` are exactly the
tori the model lets an algorithm of three robots admit.

The proof is the one of `Theorems/TorusThreeEvery.lean` (`φ = 2`, sides `≥ 7`), on the four
neighbours:

* **lifting** (`RealAt`, from `TorusThreeTorus`): a configuration is a set of robots of the plane
  `ℤ²` around a base point; when the lifted set is *faithful at distance one* (`Faithful1`: two
  lifted nodes that a robot could confuse with a neighbour on the torus are equal; `Sep1`, which
  holds on the tori with sides at least four for the sets in a `3 × 3` box and for the travelling
  sets) the view of a robot on the torus is its view in the plane (`viewIn_eq`), so its move is
  one of the table (`move_mem`);
* **the cycle** (`cycle`): from the column `K` at `X`, the lower `F` steps sideways (`Ms s`), the
  pair departs (`Ds s 2`) and travels along the row (`Ds s k`, `2 ≤ k ≤ C - 1`,
  `step_travel`) until the leader is under the next copy of the landmark (`Ds s C`, which is the
  arrival `As s 0` at `X + (s C, 0)`, `relift_D`), and the robots form the column at
  `X + (0, -1)`, after `C + 1` rounds; meanwhile every node of the row of `X` was visited;
* **exclusivity** (`phase_all`, `phase_inj`, `phase_step`) and **perpetual exploration**
  (`a2_explores`).
-/

namespace MobilityMatters.Theorems.TorusThreePhi1Every

open MobilityMatters.Assemble.LuminousTorus (act allFrames rotFrames slot Pos shift TCell TConfig
  TMove wcell isFar occT contentT countT)
open MobilityMatters.Assemble.LuminousTorusPhi1 (nb4 viewIn canonF leastOf better TView TorusAlgo
  stepT runT AdmissibleT SolvesTorus viewT)
open MobilityMatters.Theorems.TorusThreePhi1Local
open MobilityMatters.Theorems.TorusThreeLocal (Q cF cB cL sameSetQ occC K K' Ms Ds As Pr Bo
  combosQ a2Start)
open MobilityMatters.Theorems.TorusThreeTorus (RealAt realAt_congr sameSetQ_iff realAt_proj
  realAt_shift occC_cons rel_mem relpos_mem mem_fst occC_iff NoSwap mem_combosQ mem_zip_mapQ)
open MobilityMatters.Theorems.TorusThreeEvery (realAt_map occC_append_far occC_map_shift Sgn sgn_mem
  Ds_split K'_eq start_real)
open MobilityMatters.Theorems.TorusQ4Local (P noSwapB)
open MobilityMatters.Theorems.TorusQ4Torus (proj shift_proj proj_add proj_eq_iff proj_add_cancel
  dvd_small)

variable {C R : ℕ}

/-! ## Faithful sets at distance one -/

/-- The offsets a robot reads at `φ = 1`: its own node and the four neighbours. -/
def near1 : List P := (0, 0) :: (List.finRange 4).map nb4

lemma nb4_mem_near (s : Fin 4) : nb4 s ∈ near1 := by simp [near1]

lemma near1_bound : ∀ o ∈ near1, -1 ≤ o.1 ∧ o.1 ≤ 1 ∧ -1 ≤ o.2 ∧ o.2 ≤ 1 ∧ (o.1 = 0 ∨ o.2 = 0) := by
  decide

/-- **Faithful lifted set at distance one**: two lifted nodes of `S` that a robot could confuse
on the torus (one at a near offset of the other, modulo the sides) are equal. -/
def Faithful1 (C R : ℕ) (S : List P) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ o ∈ near1, proj C R (p + o) = proj C R q → p + o = q

/-- The separation criterion for sides at least four: two lifted nodes are close (a `3 × 3`
box), or far along one coordinate (at least two, and at least two short of a full turn), or
apart along both coordinates (at least one, and at least one short of a full turn). -/
def Sep1 (C R : ℕ) (p q : P) : Prop :=
  (q.1 - p.1 ≤ 2 ∧ p.1 - q.1 ≤ 2 ∧ q.2 - p.2 ≤ 2 ∧ p.2 - q.2 ≤ 2) ∨
  ((2 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ C - 2) ∨ (2 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ C - 2)) ∨
  ((2 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ R - 2) ∨ (2 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ R - 2)) ∨
  (((1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ C - 1) ∨ (1 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ C - 1)) ∧
    ((1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ R - 1) ∨ (1 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ R - 1)))

lemma faithful_of_sep1 (hC : 4 ≤ C) (hR : 4 ≤ R) (S : List P)
    (h : ∀ p ∈ S, ∀ q ∈ S, Sep1 C R p q) : Faithful1 C R S := by
  intro p hp q hq o ho he
  obtain ⟨b1, b2, b3, b4, b5⟩ := near1_bound o ho
  rw [proj_eq_iff] at he
  obtain ⟨h1, h2⟩ := he
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  have hC' : (0 : ℤ) < C := by omega
  have hR' : (0 : ℤ) < R := by omega
  rcases h p hp q hq with hn | hx | hy | ⟨hx, hy⟩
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
  · exfalso
    rcases b5 with b5 | b5
    · rcases hx with hx | hx
      · have := dvd_small hC' h1 (by omega) (by omega); omega
      · have := dvd_small hC' h1 (by omega) (by omega); omega
    · rcases hy with hy | hy
      · have := dvd_small hR' h2 (by omega) (by omega); omega
      · have := dvd_small hR' h2 (by omega) (by omega); omega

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

lemma act_nb : ∀ g : Fin 8, ∀ j : Fin 4, ∃ s : Fin 4, act g (nb4 j) = nb4 s := by decide

lemma isFar_nb : ∀ s : Fin 4, isFar (nb4 s) = false := by decide

section view

variable {c : TConfig C R 3 3} {X : P} {S : List Q} {rel : Fin 3 → P}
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

lemma content_at (i : Fin 3) (o : P) (ho : o ∈ near1) :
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

lemma leastOf_congr {N N' : P → TCell} (h : ∀ g, viewIn g N = viewIn g N') (l : List (Fin 8)) :
    leastOf N l = leastOf N' l := by
  have hb : better N = better N' := by
    funext p g; unfold better; rw [h g]
  cases l with
  | nil => simp only [leastOf, h]
  | cons g rest => simp only [leastOf, hb, h]

lemma canonF_congr {N N' : P → TCell} (h : ∀ g, viewIn g N = viewIn g N') (F : List (Fin 8)) :
    canonF F N = canonF F N' := by
  unfold canonF; rw [leastOf_congr h]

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

lemma cmTab_near : ∀ e ∈ cmTab, ∀ x ∈ e.2, x.1 ∈ near1 := by decide

lemma pm_near (b : Fin 3 × List (Option (Fin 3))) : ∀ x ∈ pm b, x.1 ∈ near1 := by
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

/-- **The move and the new colour of a robot are those of the table.** -/
lemma move_mem (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    {c : TConfig C R 3 3} {X : P} {S : List Q} {rel : Fin 3 → P}
    (hc : ∀ i, (c i).pos = proj C R (X + rel i)) (hinj : Function.Injective rel)
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : Faithful1 C R (S.map Prod.fst))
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

/-- One round of A₂ at `φ = 1`. -/
def tstep (F : List (Fin 8)) (σ : Fin 3 → Fin 8) (c : TConfig C R 3 3) : TConfig C R 3 3 :=
  stepT F a2Algo σ c

lemma tstep_pos (F : List (Fin 8)) (σ : Fin 3 → Fin 8) (c : TConfig C R 3 3) (i : Fin 3) :
    (tstep F σ c i).pos = shift (c i).pos (act (σ i) (a2Rule (viewT F c i)).2.vec) := rfl

lemma tstep_col (F : List (Fin 8)) (σ : Fin 3 → Fin 8) (c : TConfig C R 3 3) (i : Fin 3) :
    (tstep F σ c i).col = (a2Rule (viewT F c i)).1 := rfl

/-- The frames `σ` are admissible for the configuration `c` (at `φ = 1`). -/
def Adm (F : List (Fin 8)) (c : TConfig C R 3 3) (σ : Fin 3 → Fin 8) : Prop :=
  ∀ i, σ i ∈ F ∧ viewIn (σ i) (wcell c (c i).pos) = canonF F (wcell c (c i).pos)

/-- **A round from a safe set is a round of the plane**, without a swap. -/
theorem step_safe (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    {c : TConfig C R 3 3} {X : P} {S : List Q} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
    (hreal : RealAt c X S) (hok : stepOK S = true) (hfa : Faithful1 C R (S.map Prod.fst)) :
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
    (hC : 4 ≤ C) (hR : 4 ≤ R) {c : TConfig C R 3 3} {X : P} {S T : List Q}
    (σ : Fin 3 → Fin 8) (hσ : Adm F c σ) (hreal : RealAt c X S) (h : goesTo S T = true) :
    RealAt (tstep F σ c) X T ∧ NoSwap c (tstep F σ c) := by
  simp only [goesTo, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hok, hbox⟩, hall⟩ := h
  obtain ⟨⟨S', hS', hreal'⟩, hsw⟩ := step_safe F hF σ hσ hreal hok (faithful_box2 hC hR S hbox)
  exact ⟨realAt_congr hreal' (sameSetQ_iff (hall S' hS')), hsw⟩

/-! ## Determined rounds -/

/-- **A determined round**: when every robot sees a pattern of the table with a single move,
the robot makes that move and takes that colour. -/
theorem step_det (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    {c : TConfig C R 3 3} {X : P} {S : List Q} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
    {rel : Fin 3 → P} (hc : ∀ i, (c i).pos = proj C R (X + rel i)) (hinj : Function.Injective rel)
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : Faithful1 C R (S.map Prod.fst))
    (mv : Fin 3 → P × Fin 3) (hmv : ∀ i, pm ((c i).col, patOf S (rel i)) = [mv i]) :
    ∀ i, (tstep F σ c i).pos = proj C R (X + (rel i + (mv i).1)) ∧
      (tstep F σ c i).col = (mv i).2 := by
  intro i
  have h := move_mem F hF hc hinj himg hfa i (σ i) (hσ i).1 (hσ i).2 (inTab_of_pm (hmv i))
  rw [hmv i, List.mem_singleton] at h
  refine ⟨?_, ?_⟩
  · rw [tstep_pos, hc, shift_proj, ← add_assoc, ← congrArg Prod.fst h]
  · rw [tstep_col, ← congrArg Prod.snd h]

/-- No swap, from the moves. -/
lemma noSwap_of {c c' : TConfig C R 3 3} {X : P} {S : List Q} {rel : Fin 3 → P}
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

lemma nb_l1 : ∀ s : Fin 4, (nb4 s).1 + (nb4 s).2 ≤ 1 ∧ (nb4 s).1 - (nb4 s).2 ≤ 1 ∧
    -(nb4 s).1 + (nb4 s).2 ≤ 1 ∧ -(nb4 s).1 - (nb4 s).2 ≤ 1 := by decide

lemma far_of {p q : P} (h : 2 ≤ (q.1 - p.1) + (q.2 - p.2) ∨ 2 ≤ (q.1 - p.1) - (q.2 - p.2) ∨
    2 ≤ -(q.1 - p.1) + (q.2 - p.2) ∨ 2 ≤ -(q.1 - p.1) - (q.2 - p.2)) :
    ∀ s : Fin 4, p + nb4 s ≠ q := by
  intro s hs
  have := nb_l1 s
  rw [Prod.ext_iff] at hs
  simp only [Prod.fst_add, Prod.snd_add] at hs
  omega

lemma pat_DL {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 2 ≤ k) :
    patOf (Ds s k) (s * k, 0) = patOf (Pr s) (s, 0) := by
  rw [Ds_split, patOf_append_far _ _ _ (far_of (by rcases hs with rfl | rfl <;> simp <;> omega)),
    show ((s * k, 0) : P) = (s, 0) + (s * (k - 1), 0) by ext <;> simp; ring, patOf_map_shift]

lemma pat_DF {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 2 ≤ k) :
    patOf (Ds s k) (s * (k - 1), 0) = patOf (Pr s) (0, 0) := by
  rw [Ds_split, patOf_append_far _ _ _ (far_of (by rcases hs with rfl | rfl <;> simp <;> omega))]
  convert patOf_map_shift (Pr s) (s * (k - 1), 0) (0, 0) using 2
  ext <;> simp

lemma pat_DB {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 2 ≤ k) :
    patOf (Ds s k) (0, 1) = patOf Bo (0, 0) := by
  unfold Ds
  rw [patOf_cons_far _ _ _ (far_of (by rcases hs with rfl | rfl <;> simp <;> omega)),
    patOf_cons_far _ _ _ (far_of (by rcases hs with rfl | rfl <;> simp <;> omega))]
  have : ([((0, 1), cB)] : List Q) = Bo.map fun x => (x.1 + (0, 1), x.2) := by
    simp [Bo]
  rw [this]
  convert patOf_map_shift Bo (0, 1) (0, 0) using 2
  ext <;> simp

lemma travel_pm_s {s : ℤ} (hs : Sgn s) :
    pm (cL, patOf (Pr s) (s, 0)) = [((s, 0), cL)] ∧ pm (cF, patOf (Pr s) (0, 0)) = [((s, 0), cF)] ∧
    pm (cB, patOf Bo (0, 0)) = [((0, 0), cB)] := travel_pm s (sgn_mem hs)

/-! ## Faithful sets of the cycle -/

lemma faithful_Ds (hC : 4 ≤ C) (hR : 4 ≤ R) {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 2 ≤ k)
    (hk' : k ≤ C - 1) : Faithful1 C R ((Ds s k).map Prod.fst) := by
  apply faithful_of_sep1 hC hR
  intro p hp q hq
  simp only [Ds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hs with rfl | rfl <;>
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
  simp only [Sep1] <;> omega

lemma chain_K : (stepOK K && box2 K &&
    (succQ K).all fun S' => sameSetQ S' (Ms 1) || sameSetQ S' (Ms (-1))) = true := chain_ok.1

lemma chain_s {s : ℤ} (hs : Sgn s) :
    goesTo (Ms s) (Ds s 2) = true ∧ goesTo (As s 0) K' = true ∧ box2 (Ds s 2) = true :=
  chain_ok.2 s (sgn_mem hs)

lemma box_of_goes {S T : List Q} (h : goesTo S T = true) : box2 S = true := by
  simp only [goesTo, Bool.and_eq_true] at h
  exact h.1.2

/-! ## The steps of the cycle -/

section steps

variable (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (hC : 4 ≤ C) (hR : 4 ≤ R)
  {c : TConfig C R 3 3} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
include hF hC hR hσ

/-- The column: the lower `F` steps sideways. -/
theorem step_K {X : P} (h : RealAt c X K) :
    (∃ s, Sgn s ∧ RealAt (tstep F σ c) X (Ms s)) ∧ NoSwap c (tstep F σ c) := by
  have hK := chain_K
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hK
  obtain ⟨⟨hok, hbox⟩, hall⟩ := hK
  obtain ⟨⟨S', hS', hreal'⟩, hsw⟩ := step_safe F hF σ hσ h hok (faithful_box2 hC hR K hbox)
  refine ⟨?_, hsw⟩
  rcases hall S' hS' with h1 | h1
  · exact ⟨1, Or.inl rfl, realAt_congr hreal' (sameSetQ_iff h1)⟩
  · exact ⟨-1, Or.inr rfl, realAt_congr hreal' (sameSetQ_iff h1)⟩

/-- **A travelling round**: the leader and the follower step along `s`, the landmark stays. -/
theorem step_travel {X : P} {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 2 ≤ k) (hk' : k ≤ C - 1)
    (h : RealAt c X (Ds s k)) :
    RealAt (tstep F σ c) X (Ds s (k + 1)) ∧ NoSwap c (tstep F σ c) := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  have hfa := faithful_Ds hC hR hs hk hk'
  obtain ⟨pL, pF, pB⟩ := travel_pm_s hs
  let mv : Fin 3 → P × Fin 3 := fun i => if (c i).col = cB then ((0, 0), cB) else ((s, 0), (c i).col)
  have hmem : ∀ i, (rel i, (c i).col) = ((s * k, 0), cL) ∨ (rel i, (c i).col) = ((s * (k - 1), 0), cF) ∨
      (rel i, (c i).col) = ((0, 1), cB) := by
    intro i
    have := rel_mem himg i
    simpa [Ds] using this
  have hmv : ∀ i, pm ((c i).col, patOf (Ds s k) (rel i)) = [mv i] := by
    intro i
    rcases hmem i with h | h | h <;> rw [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h <;>
      simp only [mv, h1, h2]
    · rw [pat_DL hs hk, pL]; rfl
    · rw [pat_DF hs hk, pF]; rfl
    · rw [pat_DB hs hk, pB]; rfl
  have hstep := step_det F hF σ hσ hc hinj himg hfa mv hmv
  let φ : Q → Q := fun x => if x.2 = cB then x else (x.1 + (s, 0), x.2)
  have hφ : Function.Injective φ := by
    intro x y hxy
    simp only [φ] at hxy
    by_cases hx : x.2 = cB <;> by_cases hy : y.2 = cB <;> simp only [hx, hy, ite_true, ite_false] at hxy
    · exact hxy
    · exact absurd (hxy ▸ hx : (y.1 + (s, 0), y.2).2 = cB) hy
    · exact absurd (hxy ▸ hy : (x.1 + (s, 0), x.2).2 = cB).symm.symm hx
    · rw [Prod.mk.injEq] at hxy
      exact Prod.ext (add_right_cancel hxy.1) hxy.2
  have hmvφ : ∀ i, (rel i + (mv i).1, (mv i).2) = φ (rel i, (c i).col) := by
    intro i
    simp only [mv, φ]
    split <;> simp_all
  refine ⟨realAt_map φ hφ (fun x => ?_) ?_ himg hinj (fun i => ?_), ?_⟩
  · simp only [Ds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, φ]
    rcases hs with rfl | rfl <;>
    · simp only [show (cL : Fin 3) ≠ cB by decide, show (cF : Fin 3) ≠ cB by decide, ite_true,
        ite_false, Prod.mk_add_mk, add_zero]
      constructor
      · rintro (rfl | rfl | rfl)
        · left; ext <;> simp <;> ring
        · right; left; ext <;> simp <;> ring
        · right; right; rfl
      · rintro (rfl | rfl | rfl)
        · left; ext <;> simp <;> ring
        · right; left; ext <;> simp <;> ring
        · right; right; rfl
  · intro x hx y hy hxy
    simp only [Ds, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hs with rfl | rfl <;>
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | (simp [Prod.ext_iff] at hxy <;> omega)
  · rw [← hmvφ]; exact hstep i
  · apply noSwap_of hc himg hfa (fun i => (mv i).1) (fun i => (hstep i).1)
    · intro i; simp only [mv]; split <;> rcases hs with rfl | rfl <;> dsimp only <;> decide
    · intro i j hij e1 e2
      have hsum : (mv i).1 + (mv j).1 = 0 := by
        have : rel i + (mv i).1 + (mv j).1 = rel i := by rw [e1, e2]
        have := congrArg (fun x => x - rel i) this
        simpa [add_assoc] using this
      by_cases hi : (c i).col = cB <;> by_cases hj : (c j).col = cB <;>
        simp only [mv, hi, hj, ite_true, ite_false] at hsum e1
      · exact hij (hinj (by rw [Prod.mk_zero_zero, add_zero] at e1; exact e1))
      · rcases hs with rfl | rfl <;> simp [Prod.ext_iff] at hsum
      · rcases hs with rfl | rfl <;> simp [Prod.ext_iff] at hsum
      · rcases hs with rfl | rfl <;> simp [Prod.ext_iff] at hsum

/-- A step of the chain. -/
theorem step_chain {X : P} {S T : List Q} (hg : goesTo S T = true) (h : RealAt c X S) :
    RealAt (tstep F σ c) X T ∧ NoSwap c (tstep F σ c) :=
  step_goes F hF hC hR σ hσ h hg

end steps

/-- **The relift**: the pair `C` steps from the landmark (the leader under the next copy of the
landmark) is the arrival `As s 0` at the next copy. -/
theorem relift_D {c : TConfig C R 3 3} {X : P} {s : ℤ} (hs : Sgn s)
    (h : RealAt c X (Ds s (C : ℤ))) : RealAt c (X + (s * C, 0)) (As s 0) := by
  apply realAt_shift
  obtain ⟨rel, hc, hinj, himg⟩ := h
  let φ : Q → Q := fun x => if x.2 = cB then (x.1 + (s * C, 0), x.2) else x
  have key : ∀ x : Q, (φ x).2 = x.2 := by intro x; simp only [φ]; split <;> rfl
  have hφ : Function.Injective φ := by
    intro x y hxy
    have h2 : x.2 = y.2 := by rw [← key x, ← key y, hxy]
    by_cases hb : y.2 = cB
    · simp only [φ, h2, hb, ite_true] at hxy
      exact Prod.ext (add_right_cancel (congrArg Prod.fst hxy)) (h2)
    · simp only [φ, h2, hb, ite_false] at hxy
      exact hxy
  refine realAt_map φ hφ (fun x => ?_) ?_ himg hinj (fun i => ⟨?_, ?_⟩)
  · simp only [Ds, As, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      φ, List.map_cons, List.map_nil]
    simp only [show (cL : Fin 3) ≠ cB by decide, show (cF : Fin 3) ≠ cB by decide, ite_true,
      ite_false, Prod.mk_add_mk, add_zero, zero_add]
    constructor
    · rintro (rfl | rfl | rfl)
      · left; ext <;> simp <;> ring
      · right; left; ext <;> simp <;> ring
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · left; ext <;> simp <;> ring
      · right; left; ext <;> simp <;> ring
      · right; right; rfl
  · intro x hx y hy hxy
    simp only [As, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hs with rfl | rfl <;>
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | (simp [Prod.ext_iff] at hxy <;> omega)
  · simp only [φ]
    split
    · rw [hc, ← add_assoc, proj_add (X + rel i)]
      simp [proj]
    · exact hc i
  · simp only [φ]; split <;> rfl

/-! ## The phase invariant -/

/-- **The phase invariant**: the configuration is one of the sets of the cycle. -/
def Phase (C R : ℕ) (c : TConfig C R 3 3) : Prop :=
  ∃ X : P, RealAt c X K ∨ ∃ s, Sgn s ∧ (RealAt c X (Ms s) ∨
    (∃ k : ℤ, 2 ≤ k ∧ k ≤ (C : ℤ) - 1 ∧ RealAt c X (Ds s k)) ∨ RealAt c X (As s 0))

lemma inj_of {c : TConfig C R 3 3} {X : P} {S : List Q} (h : RealAt c X S)
    (hfa : Faithful1 C R (S.map Prod.fst)) : ∀ i j, (c i).pos = (c j).pos → i = j := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  exact pos_inj hc hinj himg hfa

/-- **In every phase the robots are on distinct nodes.** -/
theorem phase_inj (hC : 4 ≤ C) (hR : 4 ≤ R) {c : TConfig C R 3 3} (h : Phase C R c) :
    ∀ i j, (c i).pos = (c j).pos → i = j := by
  obtain ⟨X, hK | ⟨s, hs, hM | ⟨k, hk, hk', hD⟩ | hA⟩⟩ := h
  · have hch := chain_K
    simp only [Bool.and_eq_true] at hch
    exact inj_of hK (faithful_box2 hC hR K hch.1.2)
  · exact inj_of hM (faithful_box2 hC hR _ (box_of_goes (chain_s hs).1))
  · exact inj_of hD (faithful_Ds hC hR hs hk hk')
  · exact inj_of hA (faithful_box2 hC hR _ (box_of_goes (chain_s hs).2.1))

lemma proj_sC (s : ℤ) : proj C R ((s * C : ℤ), (0 : ℤ)) = 0 := by
  simp [proj]

/-- **The phase invariant is kept by every round, and no two robots swap.** -/
theorem phase_step (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    (hC : 4 ≤ C) (hR : 4 ≤ R) {c : TConfig C R 3 3} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
    (h : Phase C R c) : Phase C R (tstep F σ c) ∧ NoSwap c (tstep F σ c) := by
  obtain ⟨X, hK | ⟨s, hs, hM | ⟨k, hk, hk', hD⟩ | hA⟩⟩ := h
  · obtain ⟨⟨s, hs, h'⟩, hsw⟩ := step_K F hF hC hR σ hσ hK
    exact ⟨⟨X, Or.inr ⟨s, hs, Or.inl h'⟩⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := step_chain F hF hC hR σ hσ (chain_s hs).1 hM
    exact ⟨⟨X, Or.inr ⟨s, hs, Or.inr (Or.inl ⟨2, le_refl _, by omega, h'⟩)⟩⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := step_travel F hF hC hR σ hσ hs hk hk' hD
    by_cases hlast : k = (C : ℤ) - 1
    · subst hlast
      rw [show (C : ℤ) - 1 + 1 = C by ring] at h'
      exact ⟨⟨_, Or.inr ⟨s, hs, Or.inr (Or.inr (relift_D hs h'))⟩⟩, hsw⟩
    · exact ⟨⟨X, Or.inr ⟨s, hs, Or.inr (Or.inl ⟨k + 1, by omega, by omega, h'⟩)⟩⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := step_chain F hF hC hR σ hσ (chain_s hs).2.1 hA
    rw [K'_eq] at h'
    exact ⟨⟨_, Or.inl (realAt_shift _ h')⟩, hsw⟩

/-! ## The run -/

section run

variable (C R) (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (hC : 4 ≤ C) (hR : 4 ≤ R)
  (σ : ℕ → Fin 3 → Fin 8) (hσ : AdmissibleT F a2Algo C R σ)

/-- The run of A₂ under the scheduler `σ`. -/
abbrev run (t : ℕ) : TConfig C R 3 3 := runT F a2Algo C R σ t

lemma run_succ (t : ℕ) : run C R F σ (t + 1) = tstep F (σ t) (run C R F σ t) := rfl

include hσ in
lemma adm (t : ℕ) : Adm F (run C R F σ t) (σ t) := fun i => hσ t i

include hF hC hR hσ in
/-- **Every configuration of the run is in a phase.** -/
theorem phase_all : ∀ t, Phase C R (run C R F σ t)
  | 0 => ⟨(0, 0), Or.inl start_real⟩
  | t + 1 => (phase_step F hF hC hR (σ t) (adm C R F σ hσ t) (phase_all t)).1

/-- The node `q` is visited between the rounds `t0` and `t1`. -/
def VisIn (t0 t1 : ℕ) (q : Pos C R) : Prop := ∃ t, t0 ≤ t ∧ t ≤ t1 ∧ ∃ i, (run C R F σ t i).pos = q

lemma visIn_of_real {t : ℕ} {X : P} {S : List Q} (h : RealAt (run C R F σ t) X S) {v : Q}
    (hv : v ∈ S) : ∃ i, (run C R F σ t i).pos = proj C R (X + v.1) := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  obtain ⟨i, rfl⟩ := (himg v).mp hv
  exact ⟨i, hc i⟩

include hF hC hR hσ in
/-- **The travel**: from the departure, the pair is `2 + m` steps from the landmark's column
after `m` more rounds, up to the leader under the next copy of the landmark. -/
theorem travel_run (t0 : ℕ) (X : P) {s : ℤ} (hs : Sgn s) (h : RealAt (run C R F σ t0) X (Ds s 2)) :
    ∀ m : ℕ, m ≤ C - 2 → RealAt (run C R F σ (t0 + m)) X (Ds s (2 + m)) := by
  intro m
  induction m with
  | zero => intro _; simpa using h
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have e : (2 : ℤ) + ((m + 1 : ℕ) : ℤ) = 2 + m + 1 := by push_cast; ring
    rw [e, show t0 + (m + 1) = t0 + m + 1 by ring, run_succ]
    exact (step_travel F hF hC hR (σ _) (adm C R F σ hσ _) hs (by omega) (by omega) hprev).1

include hF hC hR hσ in
/-- **One cycle** (Theorem 5 of the paper): from the column at `X`, after `C + 1` rounds the
robots form the column at `X + (0, -1)`, and every node of the row of `X` was visited. -/
theorem cycle (t0 : ℕ) (X : P) (h : RealAt (run C R F σ t0) X K) :
    RealAt (run C R F σ (t0 + C + 1)) (X + (0, -1)) K ∧
      ∀ x : ℤ, VisIn C R F σ t0 (t0 + C + 1) (proj C R (X + (x, 0))) := by
  obtain ⟨⟨s, hs, hM⟩, -⟩ := step_K F hF hC hR (σ t0) (adm C R F σ hσ t0) h
  have hM' : RealAt (run C R F σ (t0 + 1)) X (Ms s) := hM
  have hD2 : RealAt (run C R F σ (t0 + 2)) X (Ds s 2) :=
    (step_chain F hF hC hR (σ _) (adm C R F σ hσ _) (chain_s hs).1 hM').1
  have htr := travel_run C R F hF hC hR σ hσ (t0 + 2) X hs hD2
  have hDl : RealAt (run C R F σ (t0 + C)) X (Ds s (C : ℤ)) := by
    have := htr (C - 2) le_rfl
    rw [show t0 + 2 + (C - 2) = t0 + C by omega,
      show (2 : ℤ) + ((C - 2 : ℕ) : ℤ) = (C : ℤ) by push_cast [Nat.cast_sub (by omega : 2 ≤ C)]; ring]
      at this
    exact this
  have hA0 := relift_D hs hDl
  have hK' := (step_chain F hF hC hR (σ _) (adm C R F σ hσ _) (chain_s hs).2.1 hA0).1
  rw [K'_eq] at hK'
  have hKn : RealAt (run C R F σ (t0 + C + 1)) (X + (s * C, 0) + (0, -1)) K := realAt_shift _ hK'
  refine ⟨realAt_proj hKn ?_, ?_⟩
  · rw [proj_add, proj_add, proj_add X, proj_sC, add_zero]
  · -- the row of `X`: every node `X + (s y, 0)`, `0 ≤ y < C`
    have hrow : ∀ y : ℤ, 0 ≤ y → y < C →
        VisIn C R F σ t0 (t0 + C + 1) (proj C R (X + (s * y, 0))) := by
      intro y hy0 hy1
      by_cases hy : y = 0
      · subst hy
        obtain ⟨i, hi⟩ := visIn_of_real C R F σ h (v := ((0, 0), cF)) (by simp [K])
        exact ⟨t0, le_rfl, by omega, i, by rw [hi]; simp⟩
      · -- the follower, in `Ds s (y + 1)`
        have hm : (y - 1).toNat ≤ C - 2 := by omega
        have := htr (y - 1).toNat hm
        rw [show (2 : ℤ) + ((y - 1).toNat : ℤ) = y + 1 by rw [Int.toNat_of_nonneg (by omega)]; ring]
          at this
        obtain ⟨i, hi⟩ := visIn_of_real C R F σ this (v := ((s * (y + 1 - 1), 0), cF)) (by simp [Ds])
        refine ⟨t0 + 2 + (y - 1).toNat, by omega, by omega, i, by rw [hi, add_sub_cancel_right]⟩
    intro x
    have hC0 : (0 : ℤ) < C := by omega
    set y := (s * x) % C with hydef
    have h0 := Int.emod_nonneg (s * x) (by omega : (C : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (s * x) hC0
    have hv := hrow y h0 h1
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have heq : proj C R (X + (s * y, 0)) = proj C R (X + (x, 0)) := by
      rw [proj_add X, proj_add X]
      congr 1
      rw [proj_eq_iff]
      refine ⟨⟨s * ((s * x) / C), ?_⟩, by simp⟩
      have hd := Int.emod_add_mul_ediv (s * x) C
      simp only
      calc x - s * y = s * s * x - s * y := by rw [hss, one_mul]
        _ = s * (s * x - y) := by ring
        _ = s * (C * ((s * x) / C)) := by rw [hydef]; congr 1; omega
        _ = (C : ℤ) * (s * ((s * x) / C)) := by ring
    rw [← heq]; exact hv

include hF hC hR hσ in
/-- **The column after `n` cycles** is at `(0, -n)`. -/
theorem column_at : ∀ n : ℕ, RealAt (run C R F σ (n * (C + 1))) (0, -(n : ℤ)) K
  | 0 => by
    have h := (start_real : RealAt (a2Start C R) (0, 0) K)
    simp only [zero_mul, Nat.cast_zero, neg_zero]
    exact h
  | n + 1 => by
    have := (cycle C R F hF hC hR σ hσ _ _ (column_at n)).1
    rw [show n * (C + 1) + C + 1 = (n + 1) * (C + 1) by ring] at this
    have e : ((0 : ℤ), -((n + 1 : ℕ) : ℤ)) = ((0 : ℤ), -(n : ℤ)) + (0, -1) := by
      ext <;> simp; ring
    rw [e]; exact this

include hF hC hR hσ in
/-- **Perpetual exploration**: every node of the torus is visited at arbitrarily late rounds. -/
theorem a2_explores : ∀ v : Pos C R, ∀ T : ℕ, ∃ t, T ≤ t ∧ ∃ i, (run C R F σ t i).pos = v := by
  intro v T
  have : NeZero C := ⟨by omega⟩
  have : NeZero R := ⟨by omega⟩
  set n : ℕ := R * T + (R - v.2.val) with hn
  have hv2 := v.2.val_lt
  obtain ⟨-, hrow⟩ := cycle C R F hF hC hR σ hσ _ _ (column_at C R F hF hC hR σ hσ n)
  obtain ⟨t, ht0, -, i, hi⟩ := hrow (v.1.val : ℤ)
  refine ⟨t, ?_, i, ?_⟩
  · have : T ≤ n := by
      have : T ≤ R * T := Nat.le_mul_of_pos_left T (by omega)
      omega
    have : n ≤ n * (C + 1) := Nat.le_mul_of_pos_right n (by omega)
    omega
  · rw [hi]
    ext
    · simp [proj]
    · simp only [proj, zero_add, Prod.snd_add]
      rw [show (-(n : ℤ) + 0 : ℤ) = ((v.2.val : ℕ) : ℤ) - ((R * (T + 1) : ℕ) : ℤ) by
        rw [hn]; push_cast [Nat.cast_sub (by omega : v.2.val ≤ R)]; ring]
      push_cast
      simp

end run

/-- **A₂ solves perpetual exploration with exclusivity at `φ = 1` on every torus with sides at
least four**, without chirality (`F = allFrames`) and with chirality (`F = rotFrames`). -/
theorem a2_solves (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (C R : ℕ)
    (hC : 4 ≤ C) (hR : 4 ≤ R) : SolvesTorus F a2Algo C R := by
  refine ⟨fun i j h => ?_, fun σ hσ => ⟨fun t i j h => ?_, fun t i j hij => ?_, ?_⟩⟩
  · have hK := chain_K
    simp only [Bool.and_eq_true] at hK
    exact inj_of (start_real (C := C) (R := R)) (faithful_box2 hC hR K hK.1.2) i j h
  · exact phase_inj hC hR (phase_all C R F hF hC hR σ hσ t) i j h
  · exact (phase_step F hF hC hR (σ t) (adm C R F σ hσ t) (phase_all C R F hF hC hR σ hσ t)).2
      i j hij
  · exact a2_explores C R F hF hC hR σ hσ

end MobilityMatters.Theorems.TorusThreePhi1Every

#print axioms MobilityMatters.Theorems.TorusThreePhi1Every.a2_solves
