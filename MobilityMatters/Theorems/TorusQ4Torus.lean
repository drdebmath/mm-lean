module

public import MobilityMatters.Theorems.TorusQ4Local

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Algorithm Q4 on the torus model: from the plane to the torus

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting lemma file, used by
`TorusQ4Every` (rows `obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_1`,
`_chirality_phi2_1`) and by `TorusThreeTorus`, `TorusChiralTwoTorus`, `TorusChiralTwoEvery`.  Proves
no row itself.  Reachable (root import).

A configuration of Q4 on the `C × R` torus (`C, R ≥ 9`) is described by **lifted** nodes of the
plane: a landmark `L ∈ ℤ²` and the four robots at `L + rel i` (`RealAt`).  When the lifted set is
*faithful* (`FaithfulS`: two lifted nodes that a robot could confuse on the torus are equal) the
view of every robot on the torus is its view in the plane (`wcell_eq`), so its move is one of the
moves of the table (`move_mem`).  Two kinds of lifted sets are faithful: the sets in a `7 × 7`
box (`faithful_box`; the meetings), and the travelling configurations whose triple is between
four steps before and three steps past the landmark (`faithful_travel`).

* `step_safe`: from a safe set of the meetings (`stepOK`), every round of the torus is a round
  of the plane (`psucc`), without a swap;
* `step_travel`: a travelling configuration translates its triple by one node per round, the
  landmark stays, without a swap;
* `relift_exit`: at the end of a meeting, the configuration is a travelling configuration with
  respect to the next copy of the new landmark.
-/

namespace MobilityMatters.Theorems.TorusQ4Torus

open MobilityMatters.Assemble.LuminousTorus MobilityMatters.Theorems.TorusQ4Local

/-! ## Lifted nodes -/

/-- The node of the torus of a lifted node. -/
def proj (C R : ℕ) (q : P) : Pos C R := ((q.1 : ZMod C), (q.2 : ZMod R))

variable {C R : ℕ}

lemma shift_proj (q o : P) : shift (proj C R q) o = proj C R (q + o) := by
  simp [shift, proj]

lemma proj_add (a b : P) : proj C R (a + b) = proj C R a + proj C R b := by
  simp [proj]

lemma proj_eq_iff (a b : P) :
    proj C R a = proj C R b ↔ (C : ℤ) ∣ b.1 - a.1 ∧ (R : ℤ) ∣ b.2 - a.2 := by
  simp only [proj, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub]

lemma proj_add_cancel (L a b : P) : proj C R (L + a) = proj C R (L + b) ↔ proj C R a = proj C R b := by
  rw [proj_eq_iff, proj_eq_iff]
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]

lemma dvd_small {c x : ℤ} (hc : 0 < c) (h : c ∣ x) (h1 : -c < x) (h2 : x < c) : x = 0 := by
  obtain ⟨q, rfl⟩ := h
  have : q = 0 := by
    rcases lt_trichotomy q 0 with hq | hq | hq
    · nlinarith
    · exact hq
    · nlinarith
  simp [this]

lemma proj_period (a b : ℤ) : proj C R ((C : ℤ) * a, (R : ℤ) * b) = 0 := by
  simp [proj]

/-- The offsets a robot reads: its own node and the twelve slots. -/
def nearOffsets : List P := (0, 0) :: (List.finRange 12).map slot

lemma slot_mem_near (s : Fin 12) : slot s ∈ nearOffsets := by
  simp [nearOffsets]

lemma near_bound : ∀ o ∈ nearOffsets, -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2 ∧ o.2 ≤ 2 := by
  decide

/-- **Faithful lifted set**: two lifted nodes of `S` that a robot could confuse on the torus
(one at a near offset of the other, modulo the sides) are equal. -/
def FaithfulS (C R : ℕ) (S : List P) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ o ∈ nearOffsets, proj C R (p + o) = proj C R q → p + o = q

/-- The separation criterion: two lifted nodes are close (a `7 × 7` box) or far along one
coordinate (at least three, and at least three short of a full turn). -/
def Sep (C R : ℕ) (p q : P) : Prop :=
  (q.1 - p.1 ≤ 6 ∧ p.1 - q.1 ≤ 6 ∧ q.2 - p.2 ≤ 6 ∧ p.2 - q.2 ≤ 6) ∨
  ((3 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ C - 3) ∨ (3 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ C - 3)) ∨
  ((3 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ R - 3) ∨ (3 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ R - 3))

lemma faithful_of_sep (hC : 9 ≤ C) (hR : 9 ≤ R) (S : List P)
    (h : ∀ p ∈ S, ∀ q ∈ S, Sep C R p q) : FaithfulS C R S := by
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

lemma faithful_box (hC : 9 ≤ C) (hR : 9 ≤ R) (S : List P) (h : boxOK S = true) :
    FaithfulS C R S := by
  apply faithful_of_sep hC hR
  intro p hp q hq
  left
  simp only [boxOK, List.all_eq_true, decide_eq_true_eq] at h
  exact h p hp q hq


/-! ## The view of a robot on the torus is its view in the plane -/

/-- **The torus configuration `c` realises the lifted set `L + S`**: the robots are at the nodes
`L + rel i`, the offsets `rel i` are distinct and are the elements of `S`. -/
def RealAt (c : TConfig C R 1 4) (L : P) (S : List P) : Prop :=
  ∃ rel : Fin 4 → P, (∀ i, (c i).pos = proj C R (L + rel i)) ∧ Function.Injective rel ∧
    ∀ q, q ∈ S ↔ ∃ i, rel i = q

lemma realAt_congr {c : TConfig C R 1 4} {L : P} {S S' : List P} (h : RealAt c L S)
    (hS : ∀ q, q ∈ S ↔ q ∈ S') : RealAt c L S' := by
  obtain ⟨rel, h1, h2, h3⟩ := h
  exact ⟨rel, h1, h2, fun q => (hS q).symm.trans (h3 q)⟩

lemma occ12_congr {S S' : List P} {p p' : P} (h : ∀ s : Fin 12, p + slot s ∈ S ↔ p' + slot s ∈ S') :
    occ12 S p = occ12 S' p' := by
  unfold occ12
  apply List.map_congr_left
  intro s _
  exact decide_eq_decide.mpr (h s)

lemma bitOf_occ12 (S : List P) (p : P) (s : Fin 12) :
    bitOf (occ12 S p) (slot s) = decide (p + slot s ∈ S) := by
  fin_cases s <;> rfl

lemma far_half : ∀ s : Fin 12, isFar (slot s) = true → ∃ s' : Fin 12, half (slot s) = slot s' := by
  decide

lemma act_slot : ∀ g : Fin 8, ∀ j : Fin 12, ∃ s : Fin 12, act g (slot j) = slot s := by
  decide

lemma cellsOf_slot (S : List P) (p : P) (s : Fin 12) :
    cellsOf (occ12 S p) (slot s) = cellAt (fun u => decide (p + u ∈ S)) (slot s) := by
  unfold cellsOf cellAt
  by_cases hfar : isFar (slot s) = true
  · obtain ⟨s', hs'⟩ := far_half s hfar
    rw [hs', bitOf_occ12, bitOf_occ12]
  · simp only [hfar, Bool.false_eq_true, false_and, ite_false, bitOf_occ12]

lemma card_filter_inj {n : ℕ} {β : Type*} [DecidableEq β] {f : Fin n → β}
    (hf : Function.Injective f) (q : β) :
    ((Finset.univ : Finset (Fin n)).filter fun i => f i = q).card =
      if ∃ i, f i = q then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj; exact hf (hj.trans hi.symm)
    · rintro rfl; exact hi
  · rename_i h
    rw [Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hj => h ⟨j, hj⟩

section view

variable {c : TConfig C R 1 4} {L : P} {S : List P} {rel : Fin 4 → P}
  (hc : ∀ i, (c i).pos = proj C R (L + rel i)) (hinj : Function.Injective rel)
  (himg : ∀ q, q ∈ S ↔ ∃ i, rel i = q) (hfa : FaithfulS C R S)
include hc hinj himg hfa

omit hc hinj hfa in
lemma rel_mem (i : Fin 4) : rel i ∈ S := (himg _).mpr ⟨i, rfl⟩

lemma occ_iff (i : Fin 4) (o : P) (ho : o ∈ nearOffsets) :
    occT c (proj C R (L + rel i + o)) ↔ rel i + o ∈ S := by
  unfold occT
  constructor
  · rintro ⟨j, hj⟩
    rw [hc, add_assoc, proj_add_cancel] at hj
    have := hfa (rel i) (rel_mem himg i) (rel j) (rel_mem himg j) o ho hj.symm
    rw [this]; exact rel_mem himg j
  · intro h
    obtain ⟨j, hj⟩ := (himg _).mp h
    exact ⟨j, by rw [hc, hj, add_assoc]⟩

lemma pos_inj (i j : Fin 4) (h : (c i).pos = (c j).pos) : i = j := by
  rw [hc, hc, proj_add_cancel] at h
  have h0 : ((0 : ℤ), (0 : ℤ)) = (0 : P) := rfl
  have := hfa (rel i) (rel_mem himg i) (rel j) (rel_mem himg j) (0, 0)
    (by simp [nearOffsets]) (by rw [h0, add_zero]; exact h)
  rw [h0, add_zero] at this
  exact hinj this

lemma content_eq (q : Pos C R) : contentT c q = [if occT c q then 1 else 0] := by
  unfold contentT countT
  simp only [List.ofFn_succ, List.ofFn_zero]
  congr 1
  have hcol : ∀ i : Fin 4, (c i).col = 0 := fun i => Subsingleton.elim _ _
  simp only [hcol, and_true]
  have hpi : Function.Injective fun i => (c i).pos := fun i j h => pos_inj hc hinj himg hfa i j h
  exact card_filter_inj hpi q

lemma wcell_slot (i : Fin 4) (s : Fin 12) :
    wcell c (c i).pos (slot s) = cellAt (fun u => decide (rel i + u ∈ S)) (slot s) := by
  unfold wcell cellAt
  simp only [hc, shift_proj, content_eq hc hinj himg hfa,
    occ_iff hc hinj himg hfa i _ (slot_mem_near s), decide_eq_true_eq]
  by_cases hfar : isFar (slot s) = true
  · obtain ⟨s', hs'⟩ := far_half s hfar
    simp only [hs', occ_iff hc hinj himg hfa i _ (slot_mem_near s')]
  · simp only [hfar, Bool.false_eq_true, false_and, ite_false]

lemma viewIn_eq (i : Fin 4) (g : Fin 8) :
    viewIn g (wcell c (c i).pos) = viewIn g (cellsOf (occ12 S (rel i))) := by
  funext j
  unfold viewIn
  obtain ⟨s, hs⟩ := act_slot g j
  rw [hs, wcell_slot hc hinj himg hfa, cellsOf_slot]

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

lemma pm_spec (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (b : List Bool)
    (hb : inTab b = true) : ∀ x ∈ movesF F (cellsOf b), x ∈ pm b := by
  unfold pm
  cases h : pmTab.find? (fun e => decide (e.1 = b)) with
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
    have := pmTab_spec e he
    rw [← hk] at hx
    rcases hF with rfl | rfl
    · exact this.1 x hx
    · exact this.2 x hx

lemma pmTab_near : ∀ e ∈ pmTab, ∀ x ∈ e.2, x ∈ nearOffsets := by decide

lemma pm_near (b : List Bool) : ∀ x ∈ pm b, x ∈ nearOffsets := by
  unfold pm
  cases h : pmTab.find? (fun e => decide (e.1 = b)) with
  | none => simp
  | some e => exact pmTab_near e (List.mem_of_find?_eq_some h)

/-- **The move of a robot is a move of the table** (the robot sees, on the torus, the occupancy
pattern of its lifted node). -/
lemma move_mem (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    {c : TConfig C R 1 4} {L : P} {S : List P} {rel : Fin 4 → P}
    (hc : ∀ i, (c i).pos = proj C R (L + rel i)) (hinj : Function.Injective rel)
    (himg : ∀ q, q ∈ S ↔ ∃ i, rel i = q) (hfa : FaithfulS C R S)
    (i : Fin 4) (g : Fin 8) (hg : g ∈ F)
    (hgv : viewIn g (wcell c (c i).pos) = canonF F (wcell c (c i).pos))
    (htab : inTab (occ12 S (rel i)) = true) :
    act g (q4Rule (viewT F c i)).2.vec ∈ pm (occ12 S (rel i)) := by
  have hv := viewIn_eq hc hinj himg hfa i
  have hcan := canonF_congr hv F
  apply pm_spec F hF _ htab
  unfold movesF
  rw [List.mem_map]
  refine ⟨g, ?_, ?_⟩
  · rw [List.mem_filter]
    refine ⟨hg, ?_⟩
    rw [← hv g, ← hcan]
    exact decide_eq_true hgv
  · unfold q4Rule viewT
    rw [hcan]

/-! ## A round from a safe set -/

lemma mem_combos : ∀ (ls : List (List P)) (l : List P), l ∈ combos ls ↔ List.Forall₂ (· ∈ ·) l ls
  | [], l => by simp [combos]
  | x :: ls, l => by
    rw [List.forall₂_cons_right_iff]
    simp only [combos, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨m, hm, r, hr, rfl⟩
      exact ⟨m, r, hm, (mem_combos ls r).mp hr, rfl⟩
    · rintro ⟨m, r, hm, hr, rfl⟩
      exact ⟨m, hm, r, (mem_combos ls r).mpr hr, rfl⟩

lemma mem_zip_map (g : P → P) : ∀ (l : List P), ∀ q ∈ l, (q, g q) ∈ l.zip (l.map g)
  | [], q, h => by simp at h
  | a :: l, q, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_zip_map g l q h)

lemma mem_insertP (p : P) : ∀ (l : List P) (q : P), q ∈ insertP p l ↔ q = p ∨ q ∈ l
  | [], q => by simp [insertP]
  | a :: l, q => by
    unfold insertP
    by_cases h1 : p = a
    · subst h1; simp only [ite_true, List.mem_cons]; tauto
    · simp only [h1, ↓reduceIte]
      split
      · simp only [List.mem_cons]
      · simp only [List.mem_cons, mem_insertP p l q]; tauto

lemma mem_sortP : ∀ (l : List P) (q : P), q ∈ sortP l ↔ q ∈ l
  | [], q => by simp [sortP]
  | a :: l, q => by
    simp only [sortP, mem_insertP, mem_sortP l q, List.mem_cons]

/-- One round of Q4 (the round of the model, at the types of four robots and one colour). -/
def qstep (F : List (Fin 8)) (σ : Fin 4 → Fin 8) (c : TConfig C R 1 4) : TConfig C R 1 4 :=
  stepT F q4Algo σ c

lemma qstep_pos (F : List (Fin 8)) (σ : Fin 4 → Fin 8) (c : TConfig C R 1 4) (i : Fin 4) :
    (qstep F σ c i).pos = shift (c i).pos (act (σ i) (q4Rule (viewT F c i)).2.vec) := rfl

/-- The frames `σ` are admissible for the configuration `c`. -/
def Adm (F : List (Fin 8)) (c : TConfig C R 1 4) (σ : Fin 4 → Fin 8) : Prop :=
  ∀ i, σ i ∈ F ∧ viewIn (σ i) (wcell c (c i).pos) = canonF F (wcell c (c i).pos)

/-- No two robots swap along an edge during the round from `c` to `c'`. -/
def NoSwap (c c' : TConfig C R 1 4) : Prop :=
  ∀ i j, i ≠ j → ¬ ((c' i).pos = (c j).pos ∧ (c' j).pos = (c i).pos)

/-- **A round from a safe set of the meetings is a round of the plane**: the new configuration
realises one of the successors `psucc S`, and no two robots swap. -/
theorem step_safe (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    {c : TConfig C R 1 4} {L : P} {S : List P} (σ : Fin 4 → Fin 8) (hσ : Adm F c σ)
    (hreal : RealAt c L S) (hok : stepOK S = true) (hfa : FaithfulS C R S) :
    (∃ S' ∈ psucc S, RealAt (qstep F σ c) L S') ∧ NoSwap c (qstep F σ c) := by
  obtain ⟨rel, hc, hinj, himg⟩ := hreal
  simp only [stepOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨htab, hcomb⟩ := hok
  set δ : Fin 4 → P := fun i => act (σ i) (q4Rule (viewT F c i)).2.vec with hδdef
  have hδ : ∀ i, δ i ∈ pm (occ12 S (rel i)) := fun i =>
    move_mem F hF hc hinj himg hfa i (σ i) (hσ i).1 (hσ i).2 (htab _ (rel_mem himg i))
  set rel' : Fin 4 → P := fun i => rel i + δ i with hrel'
  have hpos : ∀ i, (qstep F σ c i).pos = proj C R (L + rel' i) := by
    intro i
    rw [qstep_pos, hc, shift_proj, add_assoc]
  classical
  let g : P → P := fun q => if h : ∃ i, rel i = q then rel' h.choose else q
  have hg : ∀ i, g (rel i) = rel' i := by
    intro i
    have h : ∃ j, rel j = rel i := ⟨i, rfl⟩
    simp only [g, h, dite_true]
    rw [hinj h.choose_spec]
  have hD : S.map g ∈ combosOf S := by
    unfold combosOf
    rw [mem_combos, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro q hq
    obtain ⟨i, rfl⟩ := (himg q).mp hq
    rw [hg]
    unfold opts
    exact List.mem_map.mpr ⟨δ i, hδ i, rfl⟩
  obtain ⟨hnd, hsw⟩ := hcomb _ hD
  have hinj' : Function.Injective rel' := by
    intro i j h
    have h' : g (rel i) = g (rel j) := by rw [hg, hg, h]
    exact hinj (List.inj_on_of_nodup_map hnd (rel_mem himg i) (rel_mem himg j) h')
  refine ⟨⟨sortP (S.map g), List.mem_map.mpr ⟨_, hD, rfl⟩, rel', hpos, hinj', ?_⟩, ?_⟩
  · intro q
    rw [mem_sortP, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, rfl⟩ := (himg x).mp hx
      exact ⟨i, (hg i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨rel i, rel_mem himg i, hg i⟩
  · intro i j hij ⟨h1, h2⟩
    rw [hpos, hc, proj_add_cancel] at h1 h2
    have e1 := hfa (rel i) (rel_mem himg i) (rel j) (rel_mem himg j) (δ i)
      (pm_near _ _ (hδ i)) h1
    have e2 := hfa (rel j) (rel_mem himg j) (rel i) (rel_mem himg i) (δ j)
      (pm_near _ _ (hδ j)) h2
    simp only [noSwapB, List.all_eq_true] at hsw
    have := hsw _ (mem_zip_map g S _ (rel_mem himg i)) _ (mem_zip_map g S _ (rel_mem himg j))
    simp only [hg, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq] at this
    rcases this with (h | h) | h
    · exact h e1
    · exact h e2
    · exact hij (hinj h)


/-! ## Travel -/

lemma travel_ne_zero (m : Mac) (k : ℤ) (hk : 3 ≤ k) (o : P) (ho : o ∈ m.shape) :
    m.base - (k * m.dir.1, k * m.dir.2) + o ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  cases m <;>
  · simp only [Mac.shape, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> simp [Mac.base, Mac.dir] at h1 h2 <;> omega

lemma proj_lap (m : Mac) : proj C R (m.lap C R) = 0 := by
  cases m <;> simp [Mac.lap, Mac.track, Mac.dir, proj]

lemma mem_travelSet (m : Mac) (L : P) (k : ℤ) (q : P) :
    q ∈ travelSet m L k ↔ q = L ∨ ∃ o ∈ m.shape, q = L + m.base - (k * m.dir.1, k * m.dir.2) + o := by
  simp only [travelSet, List.mem_cons, List.mem_map]
  constructor
  · rintro (h | ⟨o, ho, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨o, ho, rfl⟩
  · rintro (h | ⟨o, ho, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨o, ho, rfl⟩

/-- **The travelling configurations are faithful** while the triple is between four steps before
and three steps past the next copy of the landmark. -/
lemma faithful_travel (hC : 9 ≤ C) (hR : 9 ≤ R) (m : Mac) (k : ℤ) (hk : 4 ≤ k)
    (hk' : k ≤ m.track C R - 3) : FaithfulS C R (travelSet m 0 k) := by
  apply faithful_of_sep hC hR
  intro p hp q hq
  rw [mem_travelSet] at hp hq
  cases m <;>
  · simp only [Mac.shape, Mac.base, Mac.dir, Mac.track, List.mem_cons, List.not_mem_nil,
      or_false] at hp hq hk'
    rcases hp with rfl | ⟨o, ho | ho | ho, rfl⟩ <;>
    rcases hq with rfl | ⟨o', ho' | ho' | ho', rfl⟩ <;>
    (try subst ho) <;> (try subst ho') <;>
    simp only [Sep, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero] <;> omega

/-- The occupancy pattern of the landmark of a travelling configuration: nothing in view. -/
lemma occ12_travel_landmark (m : Mac) (k : ℤ) (hk : 4 ≤ k) :
    occ12 (travelSet m 0 k) 0 = occ12 [] 0 := by
  apply occ12_congr
  intro s
  simp only [List.not_mem_nil, iff_false, mem_travelSet, not_or, not_exists, not_and, zero_add]
  obtain ⟨b1, b2, b3, b4⟩ := near_bound _ (slot_mem_near s)
  have hs : slot s ≠ 0 := by revert s; decide
  refine ⟨hs, fun o ho => ?_⟩
  cases m <;>
  · simp only [Mac.shape, Mac.base, Mac.dir, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;>
    · intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp [Mac.base, Mac.dir] at h1 h2
      omega

/-- The occupancy pattern of a robot of the travelling triple: the triple alone. -/
lemma occ12_travel_triple (m : Mac) (k : ℤ) (hk : 4 ≤ k) (o : P) (ho : o ∈ m.shape) :
    occ12 (travelSet m 0 k) (m.base - (k * m.dir.1, k * m.dir.2) + o) = occ12 m.shape o := by
  apply occ12_congr
  intro s
  obtain ⟨b1, b2, b3, b4⟩ := near_bound _ (slot_mem_near s)
  rw [mem_travelSet]
  constructor
  · rintro (h | ⟨o', ho', h⟩)
    · exfalso
      cases m <;>
      · simp only [Mac.shape, Mac.base, Mac.dir, List.mem_cons, List.not_mem_nil, or_false] at ho
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        rcases ho with rfl | rfl | rfl <;> simp [Mac.base, Mac.dir] at h1 h2 <;> omega
    · have : o + slot s = o' := by
        have h' : (m.base - (k * m.dir.1, k * m.dir.2)) + (o + slot s) =
            (m.base - (k * m.dir.1, k * m.dir.2)) + o' := by
          rw [← add_assoc, h, zero_add]
        exact add_left_cancel h'
      rw [this]; exact ho'
  · intro h
    right
    exact ⟨o + slot s, h, by rw [zero_add, add_assoc]⟩

lemma pm_triple : ∀ m : Mac, ∀ o ∈ m.shape, pm (occ12 m.shape o) = [m.dir] := by
  intro m; cases m <;> decide

lemma pm_empty : pm (occ12 [] 0) = [(0, 0)] := by decide

lemma inTab_triple : ∀ m : Mac, ∀ o ∈ m.shape, inTab (occ12 m.shape o) = true := by
  intro m; cases m <;> decide

lemma inTab_empty : inTab (occ12 [] 0) = true := by decide

/-- **A travelling round**: the triple moves one node towards the landmark, the landmark stays,
and no two robots swap. -/
theorem step_travel (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    (hC : 9 ≤ C) (hR : 9 ≤ R) {c : TConfig C R 1 4} {L : P} (σ : Fin 4 → Fin 8)
    (hσ : Adm F c σ) (m : Mac) (k : ℤ) (hk : 4 ≤ k) (hk' : k ≤ m.track C R - 3)
    (hreal : RealAt c L (travelSet m 0 k)) :
    RealAt (qstep F σ c) L (travelSet m 0 (k - 1)) ∧ NoSwap c (qstep F σ c) := by
  obtain ⟨rel, hc, hinj, himg⟩ := hreal
  have hfa := faithful_travel hC hR m k hk hk'
  -- the move of each robot
  have hmove : ∀ i, act (σ i) (q4Rule (viewT F c i)).2.vec = if rel i = 0 then 0 else m.dir := by
    intro i
    have hi := rel_mem himg i
    rw [mem_travelSet] at hi
    rcases hi with h0 | ⟨o, ho, hq⟩
    · have htab : inTab (occ12 (travelSet m 0 k) (rel i)) = true := by
        rw [h0, occ12_travel_landmark m k hk]; exact inTab_empty
      have := move_mem F hF hc hinj himg hfa i (σ i) (hσ i).1 (hσ i).2 htab
      rw [h0, occ12_travel_landmark m k hk, pm_empty, List.mem_singleton] at this
      rw [this, ite_eq_left_of_eq_true _ _ (eq_true h0)]; rfl
    · rw [zero_add] at hq
      have htab : inTab (occ12 (travelSet m 0 k) (rel i)) = true := by
        rw [hq, occ12_travel_triple m k hk o ho]; exact inTab_triple m o ho
      have := move_mem F hF hc hinj himg hfa i (σ i) (hσ i).1 (hσ i).2 htab
      rw [hq, occ12_travel_triple m k hk o ho, pm_triple m o ho, List.mem_singleton] at this
      have hne : rel i ≠ 0 := by
        rw [hq]; exact travel_ne_zero m k (by omega) o ho
      rw [this, ite_eq_right_of_eq_false _ _ (eq_false hne)]
  set rel' : Fin 4 → P := fun i => rel i + (if rel i = 0 then 0 else m.dir) with hrel'
  have hpos : ∀ i, (qstep F σ c i).pos = proj C R (L + rel' i) := by
    intro i
    rw [qstep_pos, hmove, hc, shift_proj, add_assoc]
  -- the shape of the new configuration
  have hshape : ∀ i, rel i ≠ 0 → ∃ o ∈ m.shape, rel i = m.base - (k * m.dir.1, k * m.dir.2) + o := by
    intro i hi
    have := rel_mem himg i
    rw [mem_travelSet] at this
    rcases this with h | ⟨o, ho, h⟩
    · exact absurd h hi
    · exact ⟨o, ho, by rw [h, zero_add]⟩
  have hshift : ∀ o : P, m.base - (k * m.dir.1, k * m.dir.2) + o + m.dir =
      m.base - ((k - 1) * m.dir.1, (k - 1) * m.dir.2) + o := by
    intro o; ext <;> simp <;> ring
  have hne' : ∀ o ∈ m.shape, m.base - ((k - 1) * m.dir.1, (k - 1) * m.dir.2) + o ≠ 0 :=
    fun o ho => travel_ne_zero m (k - 1) (by omega) o ho
  refine ⟨⟨rel', hpos, ?_, ?_⟩, ?_⟩
  · intro i j h
    simp only [hrel'] at h
    by_cases hi : rel i = 0 <;> by_cases hj : rel j = 0
    · exact hinj (hi.trans hj.symm)
    · exfalso
      simp only [hi, hj, ite_true, ite_false, add_zero] at h
      obtain ⟨o, ho, hq⟩ := hshape j hj
      rw [hq, hshift] at h
      exact hne' o ho h.symm
    · exfalso
      simp only [hi, hj, ite_true, ite_false, add_zero] at h
      obtain ⟨o, ho, hq⟩ := hshape i hi
      rw [hq, hshift] at h
      exact hne' o ho h
    · simp only [hi, hj, ite_false] at h
      exact hinj (add_right_cancel h)
  · intro q
    rw [mem_travelSet, zero_add]
    constructor
    · rintro (rfl | ⟨o, ho, rfl⟩)
      · obtain ⟨i, hi⟩ := (himg 0).mp (by rw [mem_travelSet]; exact Or.inl rfl)
        exact ⟨i, by simp only [hrel', hi, ite_true, add_zero]⟩
      · obtain ⟨i, hi⟩ := (himg _).mp (by
          rw [mem_travelSet]; exact Or.inr ⟨o, ho, by rw [zero_add]⟩)
        refine ⟨i, ?_⟩
        have hne : rel i ≠ 0 := by
          rw [hi]; exact travel_ne_zero m k (by omega) o ho
        show rel i + (if rel i = 0 then (0 : P) else m.dir) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), hi]
        exact hshift o
    · rintro ⟨i, rfl⟩
      by_cases hi : rel i = 0
      · left; simp only [hrel', hi, ite_true, add_zero]
      · right
        obtain ⟨o, ho, hq⟩ := hshape i hi
        refine ⟨o, ho, ?_⟩
        show rel i + (if rel i = 0 then (0 : P) else m.dir) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hi), hq]
        exact hshift o
  · intro i j hij ⟨h1, h2⟩
    rw [hpos, hc, proj_add_cancel] at h1 h2
    have hz : (0 : P) ∈ nearOffsets := by decide
    have hdn : m.dir ∈ nearOffsets := by cases m <;> decide
    have hd : (if rel i = 0 then (0 : P) else m.dir) ∈ nearOffsets := by split <;> assumption
    have hd' : (if rel j = 0 then (0 : P) else m.dir) ∈ nearOffsets := by split <;> assumption
    have e1 := hfa (rel i) (rel_mem himg i) (rel j) (rel_mem himg j) _ hd h1
    have e2 := hfa (rel j) (rel_mem himg j) (rel i) (rel_mem himg i) _ hd' h2
    have hsum : (if rel i = 0 then (0 : P) else m.dir) + (if rel j = 0 then (0 : P) else m.dir) = 0 := by
      have : rel i + (if rel i = 0 then (0 : P) else m.dir) + (if rel j = 0 then (0 : P) else m.dir) =
          rel i := by rw [e1, e2]
      have := congrArg (fun x => x - rel i) this
      simpa [add_assoc] using this
    by_cases hi : rel i = 0 <;> by_cases hj : rel j = 0
    · exact hij (hinj (hi.trans hj.symm))
    · simp only [hi, hj, ite_true, ite_false, zero_add] at hsum
      cases m <;> simp [Mac.dir] at hsum
    · simp only [hi, hj, ite_true, ite_false, add_zero] at hsum
      cases m <;> simp [Mac.dir] at hsum
    · simp only [hi, hj, ite_false] at hsum
      cases m <;> simp [Mac.dir, Prod.ext_iff] at hsum


/-! ## Changing the lift -/

lemma realAt_proj {c : TConfig C R 1 4} {L L' : P} {S : List P} (h : RealAt c L S)
    (hL : proj C R L = proj C R L') : RealAt c L' S := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  refine ⟨rel, fun i => ?_, hinj, himg⟩
  rw [hc, proj_add, proj_add, hL]

/-- **At the end of a meeting** the configuration is a travelling configuration with respect to
the next copy of the new landmark (one lap further along the direction of travel). -/
theorem relift_exit (hC : 9 ≤ C) (hR : 9 ≤ R) {c : TConfig C R 1 4} {L Le : P} {m : Mac}
    (h : RealAt c L (travelSet m Le (-3))) :
    RealAt c (L + Le + m.lap C R) (travelSet m 0 (m.track C R - 3)) := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  classical
  set rel'' : Fin 4 → P := fun i => if rel i = Le then 0 else rel i - Le - m.lap C R with hdef
  have hlap : ∀ o : P, Le + m.base - ((-3) * m.dir.1, (-3) * m.dir.2) + o - Le - m.lap C R =
      0 + m.base - ((m.track C R - 3) * m.dir.1, (m.track C R - 3) * m.dir.2) + o := by
    intro o; ext <;> simp [Mac.lap] <;> ring
  have hfar : ∀ i, rel i ≠ Le → rel i ≠ Le + m.lap C R := by
    intro i hi he
    have := (himg _).mpr ⟨i, rfl⟩
    rw [mem_travelSet] at this
    rcases this with h | ⟨o, ho, h⟩
    · exact hi h
    · rw [he] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      cases m <;>
      · simp only [Mac.shape, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;>
          simp [Mac.lap, Mac.track, Mac.base, Mac.dir] at h1 h2 <;> omega
  refine ⟨rel'', fun i => ?_, fun i j hij => ?_, fun q => ?_⟩
  · rw [hc]
    by_cases hi : rel i = Le
    · simp only [hdef, hi, ite_true, add_zero, proj_add, proj_lap]
    · simp only [hdef, hi, ite_false]
      congr 1; abel
  · simp only [hdef] at hij
    by_cases hi : rel i = Le <;> by_cases hj : rel j = Le
    · exact hinj (hi.trans hj.symm)
    · exfalso; simp only [hi, hj, ite_true, ite_false] at hij
      exact hfar j hj (by rw [eq_comm, sub_sub, sub_eq_zero] at hij; exact hij)
    · exfalso; simp only [hi, hj, ite_true, ite_false] at hij
      exact hfar i hi (by rw [sub_sub, sub_eq_zero] at hij; exact hij)
    · simp only [hi, hj, ite_false] at hij
      exact hinj (by simpa using hij)
  · rw [mem_travelSet]
    constructor
    · rintro (rfl | ⟨o, ho, rfl⟩)
      · obtain ⟨i, hi⟩ := (himg Le).mp (by rw [mem_travelSet]; exact Or.inl rfl)
        exact ⟨i, by simp only [hdef, hi, ite_true]⟩
      · obtain ⟨i, hi⟩ := (himg _).mp (by rw [mem_travelSet]; exact Or.inr ⟨o, ho, rfl⟩)
        refine ⟨i, ?_⟩
        have hne : rel i ≠ Le := by
          rw [hi]; intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          cases m <;>
          · simp only [Mac.shape, List.mem_cons, List.not_mem_nil, or_false] at ho
            rcases ho with rfl | rfl | rfl <;> simp [Mac.base, Mac.dir] at h1 h2 <;> omega
        show (if rel i = Le then (0 : P) else rel i - Le - m.lap C R) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), hi]
        exact hlap o
    · rintro ⟨i, rfl⟩
      have := (himg (rel i)).mpr ⟨i, rfl⟩
      rw [mem_travelSet] at this
      rcases this with h | ⟨o, ho, h⟩
      · left; simp only [hdef, h, ite_true]
      · right
        refine ⟨o, ho, ?_⟩
        by_cases hi : rel i = Le
        · exfalso
          rw [h] at hi
          have h1 := congrArg Prod.fst hi
          have h2 := congrArg Prod.snd hi
          cases m <;>
          · simp only [Mac.shape, List.mem_cons, List.not_mem_nil, or_false] at ho
            rcases ho with rfl | rfl | rfl <;> simp [Mac.base, Mac.dir] at h1 h2 <;> omega
        · show (if rel i = Le then (0 : P) else rel i - Le - m.lap C R) = _
          rw [ite_eq_right_of_eq_false _ _ (eq_false hi), h]
          exact hlap o

/-! ## The phase invariant -/

lemma sameSet_iff {a b : List P} (h : sameSet a b = true) : ∀ q, q ∈ a ↔ q ∈ b := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact fun q => ⟨h.1 q, h.2 q⟩

lemma meetOK_m (m : Mac) : meetOK m = true := by
  cases m
  · exact meetOK_all.1
  · exact meetOK_all.2.1
  · exact meetOK_all.2.2.1
  · exact meetOK_all.2.2.2

lemma meet_step_ok (m : Mac) : ∀ j < m.E, ∀ n ∈ levels m j, stepOK n.1 = true ∧ boxOK n.1 = true := by
  have h := meetOK_m m
  simp only [meetOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact fun j hj n hn => h.1 j hj n hn

lemma meet_exit (m : Mac) :
    ∀ n ∈ levels m m.E, ∃ x ∈ m.exits, sameSet n.1 (travelSet x.1 x.2 (-3)) = true := by
  have h := meetOK_m m
  simp only [meetOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  exact h.2

lemma levels_succ (m : Mac) (j : ℕ) (n : List P × List P) (hn : n ∈ levels m j) (S' : List P)
    (hS : S' ∈ psucc n.1) : (S', sortP (n.2 ++ S')) ∈ levels m (j + 1) := by
  simp only [levels, List.mem_flatMap]
  exact ⟨n, hn, List.mem_map.mpr ⟨S', hS, rfl⟩⟩

lemma app_mem (m : Mac) : (m.app, m.app) ∈ levels m 0 := by simp [levels]

lemma E_pos (m : Mac) : 0 < m.E := by cases m <;> decide

lemma track_ge (hC : 9 ≤ C) (hR : 9 ≤ R) (m : Mac) : 9 ≤ m.track C R := by
  cases m <;> simp [Mac.track] <;> omega

/-- **The phase invariant**: the configuration is in a meeting (one of the enumerated
configurations, before the end) or travelling (the triple between five steps before and three
steps past the next copy of the landmark). -/
def Phase (C R : ℕ) (c : TConfig C R 1 4) : Prop :=
  ∃ L : P, (∃ m j n, j < m.E ∧ n ∈ levels m j ∧ RealAt c L n.1) ∨
    (∃ m k, 5 ≤ k ∧ k ≤ m.track C R - 3 ∧ RealAt c L (travelSet m 0 k))

/-- **In every phase the robots are on distinct nodes.** -/
theorem phase_inj (hC : 9 ≤ C) (hR : 9 ≤ R) {c : TConfig C R 1 4} (h : Phase C R c) :
    ∀ i j, (c i).pos = (c j).pos → i = j := by
  obtain ⟨L, ⟨m, j, n, hj, hn, ⟨rel, hc, hinj, himg⟩⟩ | ⟨m, k, hk, hk', ⟨rel, hc, hinj, himg⟩⟩⟩ := h
  · exact pos_inj hc hinj himg (faithful_box hC hR _ (meet_step_ok m j hj n hn).2)
  · exact pos_inj hc hinj himg (faithful_travel hC hR m k (by omega) hk')

/-- **The phase invariant is kept by every round, and no two robots swap.** -/
theorem phase_step (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    (hC : 9 ≤ C) (hR : 9 ≤ R) {c : TConfig C R 1 4} (σ : Fin 4 → Fin 8) (hσ : Adm F c σ)
    (h : Phase C R c) : Phase C R (qstep F σ c) ∧ NoSwap c (qstep F σ c) := by
  obtain ⟨L, ⟨m, j, n, hj, hn, hreal⟩ | ⟨m, k, hk, hk', hreal⟩⟩ := h
  · obtain ⟨hok, hbox⟩ := meet_step_ok m j hj n hn
    obtain ⟨⟨S', hS', hreal'⟩, hsw⟩ := step_safe F hF σ hσ hreal hok (faithful_box hC hR _ hbox)
    refine ⟨?_, hsw⟩
    have hn' := levels_succ m j n hn S' hS'
    by_cases hj' : j + 1 < m.E
    · exact ⟨L, Or.inl ⟨m, j + 1, _, hj', hn', hreal'⟩⟩
    · have hE : j + 1 = m.E := by omega
      rw [hE] at hn'
      obtain ⟨x, hx, hsame⟩ := meet_exit m _ hn'
      have := relift_exit hC hR (realAt_congr hreal' (sameSet_iff hsame))
      have ht := track_ge hC hR x.1
      exact ⟨_, Or.inr ⟨x.1, x.1.track C R - 3, by omega, le_refl _, this⟩⟩
  · obtain ⟨hreal', hsw⟩ := step_travel F hF hC hR σ hσ m k (by omega) hk' hreal
    refine ⟨?_, hsw⟩
    by_cases hk5 : 5 ≤ k - 1
    · exact ⟨L, Or.inr ⟨m, k - 1, hk5, by omega, hreal'⟩⟩
    · have hk4 : k - 1 = 4 := by omega
      rw [hk4] at hreal'
      refine ⟨L, Or.inl ⟨m, 0, (m.app, m.app), E_pos m, app_mem m, ?_⟩⟩
      exact realAt_congr hreal' (fun q => by simp only [Mac.app, mem_sortP])


/-! ## The start -/

/-- The lifted start: the landmark at `(C - 4, 2)` (the copy of `(-4, 2)` ahead of the triple). -/
def startRel (C : ℕ) : Fin 4 → P :=
  ![(4 - (C : ℤ), -2), (4 - (C : ℤ), 0), (5 - (C : ℤ), -1), (0, 0)]

/-- **The start of Q4 is a travelling configuration** (approach state `A`), the triple `C - 4`
steps before the landmark. -/
theorem start_real (hC : 9 ≤ C) :
    RealAt (q4Algo.start C R : TConfig C R 1 4) ((C : ℤ) - 4, 2) (travelSet .A 0 ((C : ℤ) - 4)) := by
  refine ⟨startRel C, fun i => ?_, fun i j h => ?_, fun q => ?_⟩
  · fin_cases i <;> simp [q4Algo, startRel, proj]
  · fin_cases i <;> fin_cases j <;> simp [startRel, Prod.ext_iff] at h ⊢ <;> omega
  · rw [mem_travelSet]
    simp only [Mac.shape, Mac.base, Mac.dir, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, Fin.exists_fin_succ, Fin.exists_fin_zero, startRel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one]
    have e1 : (0 : P) + (0, -2) - (((C : ℤ) - 4) * 1, ((C : ℤ) - 4) * 0) + (0, 0) =
        (4 - (C : ℤ), -2) := by ext <;> simp
    have e2 : (0 : P) + (0, -2) - (((C : ℤ) - 4) * 1, ((C : ℤ) - 4) * 0) + (0, 2) =
        (4 - (C : ℤ), 0) := by ext <;> simp
    have e3 : (0 : P) + (0, -2) - (((C : ℤ) - 4) * 1, ((C : ℤ) - 4) * 0) + (1, 1) =
        (5 - (C : ℤ), -1) := by ext <;> simp <;> ring
    rw [e1, e2, e3, Prod.mk_zero_zero]
    constructor
    · rintro (h | h | h | h) <;> subst h <;> simp
    · rintro (h | h | h | h) <;> subst h <;> simp

end MobilityMatters.Theorems.TorusQ4Torus
