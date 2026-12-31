module

public import MobilityMatters.Theorems.TorusThreeTorus

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Three robots explore every torus with `φ = 2`, without chirality

**Linkage to the survey (artifact audit, hub task 331).**  Class: a supporting file of row proofs.
`a2_solves` is used by `Survey/ExplorationLuminous/GeneratedTorusThree.lean` for the rows
`obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_0` (`result_A2_phi2`),
`obligation_optimal_agents_torus_fsync_perpetual_phi2` and
`obligation_optimal_agents_torus_fsync_perpetual_chirality_phi2`; `TorusThreePhi1Every` builds on
it.  Reachable (root import).

The algorithm **A₂** of Darwich et al. (three robots, three colours; `Theorems/TorusThreeLocal.lean`)
**explores every `C × R` torus with `C, R ≥ 7` perpetually**, with exclusivity, under every
admissible scheduler of the torus model of `Assemble/LuminousTorus.lean` (`φ = 2`), without
chirality (the eight frames) and with chirality (the four rotations): `a2_solves`.  The sides
`C, R ≥ 7 = 2 · 3 + 1` are exactly the tori the model lets an algorithm of three robots admit.

The proof follows the paper's (Theorem 5 and its generic Theorem 3):

* **the cycle** (`cycle`): from the column `K` (`F`, `F`, `B` upwards) at the base point `X`, the
  lower `F` steps sideways (east or west, the scheduler's choice: `Ms s`), the pair `L F`
  travels along the row (`Ds s k`, `step_travel`), arrives under the landmark (`As s j`), and
  after `C + 1` rounds the robots form the column again at `X + (0, -1)`; meanwhile every node of
  the row of `X` was visited;
* **exclusivity** (`phase_all`, `phase_inj`, `phase_step`): every configuration of the run is one
  of the sets of the cycle, lifted faithfully;
* **perpetual exploration** (`a2_explores`): the `n`-th cycle visits the row `-n`, so every row is
  visited again and again.

With these, the agent complexity of both variants `torus-fsync-perpetual-phi2` and
`torus-fsync-perpetual-chirality-phi2` is exactly three (`optimal_agents_phi2`,
`optimal_agents_chirality_phi2`; the lower half is `GeneratedTorusLower.three_le_agents_phi2`),
and the paper's result `A₂` (three robots, three colours, no chirality) holds at `φ = 2`
(`result_A2_phi2`).
-/

namespace MobilityMatters.Theorems.TorusThreeEvery

open MobilityMatters.Assemble.LuminousTorus MobilityMatters.Theorems.TorusThreeLocal
  MobilityMatters.Theorems.TorusThreeTorus
open MobilityMatters.Theorems.TorusQ4Local (P)
open MobilityMatters.Theorems.TorusQ4Torus (proj shift_proj proj_add proj_eq_iff proj_add_cancel
  nearOffsets FaithfulS)

variable {C R : ℕ}

/-! ## Generic steps -/

/-- Mapping the lifted robots by an injective map `φ` (the robots go to the images). -/
lemma realAt_map {c c' : TConfig C R 3 3} {X : P} {S T : List Q} (φ : Q → Q)
    (hφ : Function.Injective φ) (hT : ∀ x, x ∈ T ↔ ∃ y ∈ S, φ y = x)
    (hfunT : ∀ x ∈ T, ∀ y ∈ T, x.1 = y.1 → x = y) {rel : Fin 3 → P}
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hinj : Function.Injective rel)
    (hc' : ∀ i, (c' i).pos = proj C R (X + (φ (rel i, (c i).col)).1) ∧
      (c' i).col = (φ (rel i, (c i).col)).2) : RealAt c' X T := by
  have hmemT : ∀ i, φ (rel i, (c i).col) ∈ T := fun i => (hT _).mpr ⟨_, rel_mem himg i, rfl⟩
  have he : ∀ i, (φ (rel i, (c i).col)).1 = (φ (rel i, (c i).col)).1 := fun _ => rfl
  refine ⟨fun i => (φ (rel i, (c i).col)).1, fun i => (hc' i).1, fun i j hij => ?_, fun x => ?_⟩
  · have := hfunT _ (hmemT i) _ (hmemT j) hij
    exact hinj (congrArg Prod.fst (hφ this))
  · have hcol : ∀ i, ((φ (rel i, (c i).col)).1, (c' i).col) = φ (rel i, (c i).col) := by
      intro i; rw [(hc' i).2]
    simp only [hcol]
    rw [hT]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, rfl⟩ := (himg y).mp hy
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rel_mem himg i, rfl⟩

/-- **A determined round**: when every robot sees a pattern of the table with a single move,
the robot makes that move and takes that colour. -/
theorem step_det (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    {c : TConfig C R 3 3} {X : P} {S : List Q} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
    {rel : Fin 3 → P} (hc : ∀ i, (c i).pos = proj C R (X + rel i)) (hinj : Function.Injective rel)
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : FaithfulS C R (S.map Prod.fst))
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
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : FaithfulS C R (S.map Prod.fst))
    (d : Fin 3 → P) (hc' : ∀ i, (c' i).pos = proj C R (X + (rel i + d i)))
    (hd : ∀ i, d i ∈ nearOffsets)
    (hns : ∀ i j, i ≠ j → rel i + d i = rel j → rel j + d j = rel i → False) : NoSwap c c' := by
  intro i j hij ⟨h1, h2⟩
  rw [hc' i, hc j, proj_add_cancel] at h1
  rw [hc' j, hc i, proj_add_cancel] at h2
  exact hns i j hij (hfa _ (relpos_mem himg i) _ (relpos_mem himg j) _ (hd i) h1)
    (hfa _ (relpos_mem himg j) _ (relpos_mem himg i) _ (hd j) h2)

/-! ## Patterns of the travel -/

lemma occC_append_far (S : List Q) (x : Q) (u : P) (h : x.1 ≠ u) :
    occC (S ++ [x]) u = occC S u := by
  unfold occC
  rw [List.find?_append]
  simp [h]

lemma patOf_append_far (S : List Q) (x : Q) (p : P) (h : ∀ s : Fin 12, p + slot s ≠ x.1) :
    patOf (S ++ [x]) p = patOf S p := by
  unfold patOf
  apply List.map_congr_left
  intro s _
  exact occC_append_far _ _ _ (Ne.symm (h s))

lemma patOf_cons_far (S : List Q) (x : Q) (p : P) (h : ∀ s : Fin 12, p + slot s ≠ x.1) :
    patOf (x :: S) p = patOf S p := by
  unfold patOf
  apply List.map_congr_left
  intro s _
  rw [occC_cons, if_neg (Ne.symm (h s))]

lemma occC_map_shift (S : List Q) (v u : P) :
    occC (S.map fun x => (x.1 + v, x.2)) (u + v) = occC S u := by
  unfold occC
  rw [List.find?_map]
  simp only [Function.comp_def, add_left_inj, Option.map_map]

lemma patOf_map_shift (S : List Q) (v p : P) :
    patOf (S.map fun x => (x.1 + v, x.2)) (p + v) = patOf S p := by
  unfold patOf
  apply List.map_congr_left
  intro s _
  rw [show p + v + slot s = p + slot s + v by abel, occC_map_shift]

lemma slot_l1 : ∀ s : Fin 12, (slot s).1 + (slot s).2 ≤ 2 ∧ (slot s).1 - (slot s).2 ≤ 2 ∧
    -(slot s).1 + (slot s).2 ≤ 2 ∧ -(slot s).1 - (slot s).2 ≤ 2 := by decide

/-- The sign of a direction of travel. -/
def Sgn (s : ℤ) : Prop := s = 1 ∨ s = -1

lemma sgn_mem {s : ℤ} (hs : Sgn s) : s ∈ ([1, -1] : List ℤ) := by
  rcases hs with rfl | rfl <;> simp

lemma far_of {p q : P} (h : 3 ≤ (q.1 - p.1) + (q.2 - p.2) ∨ 3 ≤ (q.1 - p.1) - (q.2 - p.2) ∨
    3 ≤ -(q.1 - p.1) + (q.2 - p.2) ∨ 3 ≤ -(q.1 - p.1) - (q.2 - p.2)) :
    ∀ s : Fin 12, p + slot s ≠ q := by
  intro s hs
  have := slot_l1 s
  rw [Prod.ext_iff] at hs
  simp only [Prod.fst_add, Prod.snd_add] at hs
  omega

lemma Ds_split (s k : ℤ) :
    Ds s k = (Pr s).map (fun x => (x.1 + (s * (k - 1), 0), x.2)) ++ [((0, 1), cB)] := by
  simp only [Ds, Pr, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq, Prod.mk.injEq, Prod.mk_add_mk, add_zero, zero_add, and_true]
  ring

lemma pat_DL {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 3 ≤ k) :
    patOf (Ds s k) (s * k, 0) = patOf (Pr s) (s, 0) := by
  rw [Ds_split, patOf_append_far _ _ _ (far_of (by rcases hs with rfl | rfl <;> simp <;> omega)),
    show ((s * k, 0) : P) = (s, 0) + (s * (k - 1), 0) by ext <;> simp; ring, patOf_map_shift]

lemma pat_DF {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 3 ≤ k) :
    patOf (Ds s k) (s * (k - 1), 0) = patOf (Pr s) (0, 0) := by
  rw [Ds_split, patOf_append_far _ _ _ (far_of (by rcases hs with rfl | rfl <;> simp <;> omega))]
  convert patOf_map_shift (Pr s) (s * (k - 1), 0) (0, 0) using 2
  ext <;> simp

lemma pat_DB {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 3 ≤ k) :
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

lemma faithful_Ds (hC : 7 ≤ C) (hR : 7 ≤ R) {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 2 ≤ k)
    (hk' : k ≤ C - 3) : FaithfulS C R ((Ds s k).map Prod.fst) := by
  apply faithful_of_sep7 hC hR
  intro p hp q hq
  simp only [Ds, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hs with rfl | rfl <;>
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
  simp only [Sep7] <;> omega

lemma chain_K : (stepOK K && box4 K &&
    (succQ K).all fun S' => sameSetQ S' (Ms 1) || sameSetQ S' (Ms (-1))) = true := chain_ok.1

lemma chain_s {s : ℤ} (hs : Sgn s) :
    goesTo (Ms s) (Ds s 2) = true ∧ goesTo (Ds s 2) (Ds s 3) = true ∧
      goesTo (As s 3) (As s 2) = true ∧ goesTo (As s 2) (As s 1) = true ∧
      goesTo (As s 1) (As s 0) = true ∧ goesTo (As s 0) K' = true := chain_ok.2 s (sgn_mem hs)

lemma box_of_goes {S T : List Q} (h : goesTo S T = true) : box4 S = true := by
  simp only [goesTo, Bool.and_eq_true] at h
  exact h.1.2

/-! ## The steps of the cycle -/

section steps

variable (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (hC : 7 ≤ C) (hR : 7 ≤ R)
  {c : TConfig C R 3 3} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
include hF hC hR hσ

/-- The column: the lower `F` steps sideways. -/
theorem step_K {X : P} (h : RealAt c X K) :
    (∃ s, Sgn s ∧ RealAt (tstep F σ c) X (Ms s)) ∧ NoSwap c (tstep F σ c) := by
  have hK := chain_K
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hK
  obtain ⟨⟨hok, hbox⟩, hall⟩ := hK
  obtain ⟨⟨S', hS', hreal'⟩, hsw⟩ := step_safe F hF σ hσ h hok (faithful_box4 hC hR K hbox)
  refine ⟨?_, hsw⟩
  rcases hall S' hS' with h1 | h1
  · exact ⟨1, Or.inl rfl, realAt_congr hreal' (sameSetQ_iff h1)⟩
  · exact ⟨-1, Or.inr rfl, realAt_congr hreal' (sameSetQ_iff h1)⟩

/-- **A travelling round**: the leader and the follower step along `s`, the landmark stays. -/
theorem step_travel {X : P} {s : ℤ} (hs : Sgn s) {k : ℤ} (hk : 3 ≤ k) (hk' : k ≤ C - 4)
    (h : RealAt c X (Ds s k)) :
    RealAt (tstep F σ c) X (Ds s (k + 1)) ∧ NoSwap c (tstep F σ c) := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  have hfa := faithful_Ds hC hR hs (by omega : 2 ≤ k) (by omega)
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

/-- **The relift**: the departure `C - 3` steps from the landmark is the arrival three steps
before the next copy of the landmark. -/
theorem relift_D {c : TConfig C R 3 3} {X : P} {s : ℤ} (hs : Sgn s)
    (h : RealAt c X (Ds s ((C : ℤ) - 3))) : RealAt c (X + (s * C, 0)) (As s 3) := by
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

lemma K'_eq : K' = K.map fun x => (x.1 + (0, -1), x.2) := by decide

/-! ## The phase invariant -/

/-- **The phase invariant**: the configuration is one of the sets of the cycle. -/
def Phase (C R : ℕ) (c : TConfig C R 3 3) : Prop :=
  ∃ X : P, RealAt c X K ∨ ∃ s, Sgn s ∧ (RealAt c X (Ms s) ∨
    (∃ k : ℤ, 2 ≤ k ∧ k ≤ (C : ℤ) - 3 ∧ RealAt c X (Ds s k)) ∨
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ 2 ∧ RealAt c X (As s j))

lemma inj_of {c : TConfig C R 3 3} {X : P} {S : List Q} (h : RealAt c X S)
    (hfa : FaithfulS C R (S.map Prod.fst)) : ∀ i j, (c i).pos = (c j).pos → i = j := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  exact pos_inj hc hinj himg hfa

/-- **In every phase the robots are on distinct nodes.** -/
theorem phase_inj (hC : 7 ≤ C) (hR : 7 ≤ R) {c : TConfig C R 3 3} (h : Phase C R c) :
    ∀ i j, (c i).pos = (c j).pos → i = j := by
  obtain ⟨X, hK | ⟨s, hs, hM | ⟨k, hk, hk', hD⟩ | ⟨j, hj, hj', hA⟩⟩⟩ := h
  · have hch := chain_K
    simp only [Bool.and_eq_true] at hch
    exact inj_of hK (faithful_box4 hC hR K hch.1.2)
  · exact inj_of hM (faithful_box4 hC hR _ (box_of_goes (chain_s hs).1))
  · exact inj_of hD (faithful_Ds hC hR hs hk hk')
  · have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    obtain ⟨-, -, -, h2, h1, h0⟩ := chain_s hs
    rcases hj3 with rfl | rfl | rfl
    · exact inj_of hA (faithful_box4 hC hR _ (box_of_goes h0))
    · exact inj_of hA (faithful_box4 hC hR _ (box_of_goes h1))
    · exact inj_of hA (faithful_box4 hC hR _ (box_of_goes h2))

lemma proj_sC (s : ℤ) : proj C R ((s * C : ℤ), (0 : ℤ)) = 0 := by
  simp [proj]

/-- **The phase invariant is kept by every round, and no two robots swap.** -/
theorem phase_step (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    (hC : 7 ≤ C) (hR : 7 ≤ R) {c : TConfig C R 3 3} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
    (h : Phase C R c) : Phase C R (tstep F σ c) ∧ NoSwap c (tstep F σ c) := by
  obtain ⟨X, hK | ⟨s, hs, hM | ⟨k, hk, hk', hD⟩ | ⟨j, hj, hj', hA⟩⟩⟩ := h
  · obtain ⟨⟨s, hs, h'⟩, hsw⟩ := step_K F hF hC hR σ hσ hK
    exact ⟨⟨X, Or.inr ⟨s, hs, Or.inl h'⟩⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := step_chain F hF hC hR σ hσ (chain_s hs).1 hM
    exact ⟨⟨X, Or.inr ⟨s, hs, Or.inr (Or.inl ⟨2, le_refl _, by omega, h'⟩)⟩⟩, hsw⟩
  · by_cases h2 : k = 2
    · subst h2
      obtain ⟨h', hsw⟩ := step_chain F hF hC hR σ hσ (chain_s hs).2.1 hD
      exact ⟨⟨X, Or.inr ⟨s, hs, Or.inr (Or.inl ⟨3, by omega, by omega, h'⟩)⟩⟩, hsw⟩
    · by_cases hlast : k = (C : ℤ) - 3
      · subst hlast
        have hA3 := relift_D hs hD
        obtain ⟨h', hsw⟩ := step_chain F hF hC hR σ hσ (chain_s hs).2.2.1 hA3
        exact ⟨⟨_, Or.inr ⟨s, hs, Or.inr (Or.inr ⟨2, by omega, le_refl _, h'⟩)⟩⟩, hsw⟩
      · obtain ⟨h', hsw⟩ := step_travel F hF hC hR σ hσ hs (by omega : 3 ≤ k) (by omega) hD
        exact ⟨⟨X, Or.inr ⟨s, hs, Or.inr (Or.inl ⟨k + 1, by omega, by omega, h'⟩)⟩⟩, hsw⟩
  · obtain ⟨-, -, -, h2, h1, h0⟩ := chain_s hs
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj3 with rfl | rfl | rfl
    · obtain ⟨h', hsw⟩ := step_chain F hF hC hR σ hσ h0 hA
      rw [K'_eq] at h'
      exact ⟨⟨_, Or.inl (realAt_shift _ h')⟩, hsw⟩
    · obtain ⟨h', hsw⟩ := step_chain F hF hC hR σ hσ h1 hA
      exact ⟨⟨X, Or.inr ⟨s, hs, Or.inr (Or.inr ⟨0, le_refl _, by omega, h'⟩)⟩⟩, hsw⟩
    · obtain ⟨h', hsw⟩ := step_chain F hF hC hR σ hσ h2 hA
      exact ⟨⟨X, Or.inr ⟨s, hs, Or.inr (Or.inr ⟨1, by omega, by omega, h'⟩)⟩⟩, hsw⟩

/-! ## The start -/

/-- **The start of A₂ is the column `K`** at the origin. -/
theorem start_real : RealAt (a2Start C R) (0, 0) K := by
  refine ⟨![(0, 0), (0, 1), (0, 2)], fun i => ?_, fun i j h => ?_, fun x => ?_⟩
  · fin_cases i <;> simp [a2Start, proj]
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

variable (C R) (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (hC : 7 ≤ C) (hR : 7 ≤ R)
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
/-- **The departure and the travel**: from the turn, the pair is `2 + m` steps from the
landmark's column after `m` more rounds. -/
theorem travel_run (t0 : ℕ) (X : P) {s : ℤ} (hs : Sgn s) (h : RealAt (run C R F σ t0) X (Ds s 2)) :
    ∀ m : ℕ, m ≤ C - 5 → RealAt (run C R F σ (t0 + m)) X (Ds s (2 + m)) := by
  intro m
  induction m with
  | zero => intro _; simpa using h
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have e : (2 : ℤ) + ((m + 1 : ℕ) : ℤ) = 2 + m + 1 := by push_cast; ring
    rw [e, show t0 + (m + 1) = t0 + m + 1 by ring, run_succ]
    by_cases hm0 : m = 0
    · subst hm0
      simpa using (step_chain F hF hC hR (σ _) (adm C R F σ hσ _) (chain_s hs).2.1
        (by simpa using hprev)).1
    · exact (step_travel F hF hC hR (σ _) (adm C R F σ hσ _) hs (by omega)
        (by omega) hprev).1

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
  have hDl : RealAt (run C R F σ (t0 + C - 3)) X (Ds s ((C : ℤ) - 3)) := by
    have := htr (C - 5) le_rfl
    rw [show t0 + 2 + (C - 5) = t0 + C - 3 by omega,
      show (2 : ℤ) + ((C - 5 : ℕ) : ℤ) = (C : ℤ) - 3 by push_cast [Nat.cast_sub (by omega : 5 ≤ C)]; ring]
      at this
    exact this
  have hA3 := relift_D hs hDl
  obtain ⟨-, -, g3, g2, g1, g0⟩ := chain_s hs
  have hA2 : RealAt (run C R F σ (t0 + C - 2)) (X + (s * C, 0)) (As s 2) := by
    rw [show t0 + C - 2 = t0 + C - 3 + 1 by omega]
    exact (step_chain F hF hC hR (σ _) (adm C R F σ hσ _) g3 hA3).1
  have hA1 : RealAt (run C R F σ (t0 + C - 1)) (X + (s * C, 0)) (As s 1) := by
    rw [show t0 + C - 1 = t0 + C - 2 + 1 by omega]
    exact (step_chain F hF hC hR (σ _) (adm C R F σ hσ _) g2 hA2).1
  have hA0 : RealAt (run C R F σ (t0 + C)) (X + (s * C, 0)) (As s 0) := by
    rw [show t0 + C = t0 + C - 1 + 1 by omega]
    exact (step_chain F hF hC hR (σ _) (adm C R F σ hσ _) g1 hA1).1
  have hK' := (step_chain F hF hC hR (σ _) (adm C R F σ hσ _) g0 hA0).1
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
      by_cases hyF : y ≤ (C : ℤ) - 4
      · -- the follower, in `Ds s (y + 1)`
        have hm : (y - 1).toNat ≤ C - 5 := by omega
        have := htr (y - 1).toNat hm
        rw [show (2 : ℤ) + ((y - 1).toNat : ℤ) = y + 1 by rw [Int.toNat_of_nonneg (by omega)]; ring]
          at this
        obtain ⟨i, hi⟩ := visIn_of_real C R F σ this (v := ((s * (y + 1 - 1), 0), cF)) (by simp [Ds])
        refine ⟨t0 + 2 + (y - 1).toNat, by omega, by omega, i, by rw [hi, add_sub_cancel_right]⟩
      by_cases hyL : y = (C : ℤ) - 3
      · subst hyL
        obtain ⟨i, hi⟩ := visIn_of_real C R F σ hDl (v := ((s * ((C : ℤ) - 3), 0), cL)) (by simp [Ds])
        exact ⟨t0 + C - 3, by omega, by omega, i, hi⟩
      · -- the leader, in `As s (C - y)`
        have hy2 : y = (C : ℤ) - 2 ∨ y = (C : ℤ) - 1 := by omega
        have key : ∀ j : ℤ, y = C - j → ∀ t, RealAt (run C R F σ t) (X + (s * C, 0)) (As s j) →
            t0 ≤ t → t ≤ t0 + C + 1 → VisIn C R F σ t0 (t0 + C + 1) (proj C R (X + (s * y, 0))) := by
          intro j hjy t ht ht0 ht1
          obtain ⟨i, hi⟩ := visIn_of_real C R F σ ht (v := ((-(s * j), 0), cL)) (by simp [As])
          refine ⟨t, ht0, ht1, i, ?_⟩
          rw [hi, add_assoc, proj_add X, proj_add X]
          congr 1
          rw [Prod.mk_add_mk, add_zero, show s * C + -(s * j) = s * y by rw [hjy]; ring]
        rcases hy2 with hy2 | hy2
        · exact key 2 (by omega) _ hA2 (by omega) (by omega)
        · exact key 1 (by omega) _ hA1 (by omega) (by omega)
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

/-- **A₂ solves perpetual exploration with exclusivity on every torus with sides at least
seven**, without chirality (`F = allFrames`) and with chirality (`F = rotFrames`). -/
theorem a2_solves (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) (C R : ℕ)
    (hC : 7 ≤ C) (hR : 7 ≤ R) : SolvesTorus F a2Algo C R := by
  refine ⟨fun i j h => ?_, fun σ hσ => ⟨fun t i j h => ?_, fun t i j hij => ?_, ?_⟩⟩
  · have hK := chain_K
    simp only [Bool.and_eq_true] at hK
    exact inj_of (start_real (C := C) (R := R)) (faithful_box4 hC hR K hK.1.2) i j h
  · exact phase_inj hC hR (phase_all C R F hF hC hR σ hσ t) i j h
  · exact (phase_step F hF hC hR (σ t) (adm C R F σ hσ t) (phase_all C R F hF hC hR σ hσ t)).2
      i j hij
  · exact a2_explores C R F hF hC hR σ hσ

end MobilityMatters.Theorems.TorusThreeEvery

#print axioms MobilityMatters.Theorems.TorusThreeEvery.a2_solves
