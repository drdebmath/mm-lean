module

public import MobilityMatters.Theorems.TorusChiralTwoTorus

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Three robots with two colours explore every torus with chirality (`φ = 2`)

**Linkage to the survey (artifact audit, hub task 330).**  Class: a supporting file of a proof of
generated rows.  `c121_solves` is used by `Survey/ExplorationLuminous/GeneratedTorusChiralTwo.lean`
for the row `obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0`
(`result_A1_chirality_phi2`) and the upper half of
`obligation_optimal_colours_torus_fsync_perpetual_chirality_phi2`
(`optimal_colours_chirality_phi2_upper`); its lemmas (`realAt_map`, `realAt_relift`, …) are also
used by `Theorems/TorusChiralPhi1Every.lean`.  c121 is search-found, not the paper's `A₁`.
Reachable (root import).

The algorithm **c121** (three robots, two colours `A`, `B`; `Theorems/TorusChiralTwoLocal.lean`,
found by the search of `search/torus`) **explores every `C × R` torus with `C, R ≥ 7`
perpetually**, with exclusivity, under every admissible scheduler of the torus model of
`Assemble/LuminousTorus.lean` (`φ = 2`) **with chirality** (the frames are the four rotations):
`c121_solves`.  The sides `C, R ≥ 7 = 2 · 3 + 1` are exactly the tori the model lets an
algorithm of three robots admit.

The proof follows the one of A₂ (`TorusThreeEvery`):

* **the cycle** (`cycle`): from the column `K` (`A`, `B`, `B` upwards) at the base point `X`,
  two rounds of turn (`T1`, `T2`); the horizontal pair `A B` travels north along the columns
  `-1`, `0` (`V k`, `stepV`) and arrives under its landmark (`Va j`); the vertical pair travels
  west along the rows `-2`, `-1` (`H k`, `stepH`) and arrives east of its landmark (`Ha j`); two
  rounds of end (`E1`, `E2`), and after `C + R - 1` rounds the robots form the column again at
  `X + (0, -2)`; meanwhile every node of the rows `-1` and `-2` of `X` was visited;
* **exclusivity** (`phase_inj`, `phase_step`): every configuration of the run is one of the sets
  of the cycle, lifted faithfully;
* **perpetual exploration** (`c121_explores`): the `n`-th cycle visits the rows `-2n - 1` and
  `-2n - 2`, so every row is visited again and again.

The run is deterministic: every robot of every set of the cycle sees a pattern with a single
move under the four rotations (`cmTab_spec`).
-/

namespace MobilityMatters.Theorems.TorusChiralTwoEvery

open MobilityMatters.Assemble.LuminousTorus MobilityMatters.Theorems.TorusChiralTwoLocal
  MobilityMatters.Theorems.TorusChiralTwoTorus
open MobilityMatters.Theorems.TorusQ4Local (P)
open MobilityMatters.Theorems.TorusQ4Torus (proj shift_proj proj_add proj_eq_iff proj_add_cancel
  nearOffsets FaithfulS)

variable {C R : ℕ}

/-! ## Generic steps -/

/-- Mapping the lifted robots by a map `φ` that keeps the nodes of `S` apart. -/
lemma realAt_map {c c' : TConfig C R 2 3} {X : P} {S T : List Q} (φ : Q → Q)
    (hT : T = S.map φ) (hinjS : ∀ x ∈ S, ∀ y ∈ S, (φ x).1 = (φ y).1 → x = y) {rel : Fin 3 → P}
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hinj : Function.Injective rel)
    (hc' : ∀ i, (c' i).pos = proj C R (X + (φ (rel i, (c i).col)).1) ∧
      (c' i).col = (φ (rel i, (c i).col)).2) : RealAt c' X T := by
  refine ⟨fun i => (φ (rel i, (c i).col)).1, fun i => (hc' i).1, fun i j hij => ?_, fun x => ?_⟩
  · exact hinj (congrArg Prod.fst (hinjS _ (rel_mem himg i) _ (rel_mem himg j) hij))
  · have hcol : ∀ i, ((φ (rel i, (c i).col)).1, (c' i).col) = φ (rel i, (c i).col) := by
      intro i; rw [(hc' i).2]
    simp only [hcol]
    rw [hT, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, rfl⟩ := (himg y).mp hy
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rel_mem himg i, rfl⟩

/-- **A determined round**: when every robot sees a pattern of the table with a single move,
the robot makes that move and takes that colour. -/
theorem step_det (F : List (Fin 8)) (hF : F = rotFrames)
    {c : TConfig C R 2 3} {X : P} {S : List Q} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
    {rel : Fin 3 → P} (hc : ∀ i, (c i).pos = proj C R (X + rel i)) (hinj : Function.Injective rel)
    (himg : ∀ x, x ∈ S ↔ ∃ i, (rel i, (c i).col) = x) (hfa : FaithfulS C R (S.map Prod.fst))
    (mv : Fin 3 → P × Fin 2) (hmv : ∀ i, pm ((c i).col, patOf S (rel i)) = [mv i]) :
    ∀ i, (tstep F σ c i).pos = proj C R (X + (rel i + (mv i).1)) ∧
      (tstep F σ c i).col = (mv i).2 := by
  intro i
  have h := move_mem F hF hc hinj himg hfa i (σ i) (hσ i).1 (hσ i).2 (inTab_of_pm (hmv i))
  rw [hmv i, List.mem_singleton] at h
  refine ⟨?_, ?_⟩
  · rw [tstep_pos, hc, shift_proj, ← add_assoc, ← congrArg Prod.fst h]
  · rw [tstep_col, ← congrArg Prod.snd h]

/-- No swap, from the moves. -/
lemma noSwap_of {c c' : TConfig C R 2 3} {X : P} {S : List Q} {rel : Fin 3 → P}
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

/-- **A determined round on a faithful set**: every robot `x` of `S` sees a pattern with the
single move `d x`; the robots go to the images, which are apart and do not swap. -/
theorem step_map (F : List (Fin 8)) (hF : F = rotFrames) {c : TConfig C R 2 3} {X : P}
    {S T : List Q} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ) (h : RealAt c X S)
    (hfa : FaithfulS C R (S.map Prod.fst)) (d : Q → P × Fin 2)
    (hd : ∀ x ∈ S, pm (x.2, patOf S x.1) = [d x])
    (hT : T = S.map fun x => (x.1 + (d x).1, (d x).2))
    (hpos : ∀ x ∈ S, ∀ y ∈ S, x.1 + (d x).1 = y.1 + (d y).1 → x = y)
    (hns : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.1 + (d x).1 = y.1 → y.1 + (d y).1 = x.1 → False) :
    RealAt (tstep F σ c) X T ∧ NoSwap c (tstep F σ c) := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  have hstep := step_det F hF σ hσ hc hinj himg hfa (fun i => d (rel i, (c i).col))
    (fun i => hd _ (rel_mem himg i))
  refine ⟨realAt_map (fun x => (x.1 + (d x).1, (d x).2)) hT hpos himg hinj (fun i => hstep i), ?_⟩
  apply noSwap_of hc himg hfa (fun i => (d (rel i, (c i).col)).1) (fun i => (hstep i).1)
  · intro i
    exact pm_near _ _ (by rw [hd _ (rel_mem himg i)]; exact List.mem_singleton_self _)
  · intro i j hij e1 e2
    exact hns _ (rel_mem himg i) _ (rel_mem himg j)
      (fun h => hij (hinj (congrArg Prod.fst h))) e1 e2

/-- **The relift**: the same configuration, with some lifted nodes moved by periods of the
torus. -/
lemma realAt_relift {c : TConfig C R 2 3} {X : P} {S T : List Q} (h : RealAt c X S)
    (φ : Q → Q) (hφ : ∀ x ∈ S, (φ x).2 = x.2 ∧ proj C R (φ x).1 = proj C R x.1)
    (hinjS : ∀ x ∈ S, ∀ y ∈ S, (φ x).1 = (φ y).1 → x = y) (hT : T = S.map φ) :
    RealAt c X T := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  refine realAt_map φ hT hinjS himg hinj (fun i => ⟨?_, (hφ _ (rel_mem himg i)).1.symm⟩)
  rw [proj_add, (hφ _ (rel_mem himg i)).2, ← proj_add, hc]

/-! ## Patterns of the travels -/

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

lemma far_of {p q : P} (h : 3 ≤ (q.1 - p.1) + (q.2 - p.2) ∨ 3 ≤ (q.1 - p.1) - (q.2 - p.2) ∨
    3 ≤ -(q.1 - p.1) + (q.2 - p.2) ∨ 3 ≤ -(q.1 - p.1) - (q.2 - p.2)) :
    ∀ s : Fin 12, p + slot s ≠ q := by
  intro s hs
  have := slot_l1 s
  rw [Prod.ext_iff] at hs
  simp only [Prod.fst_add, Prod.snd_add] at hs
  omega

/-- The pattern of a robot of a pair `Pr` shifted by `v`, with a far landmark `x` behind. -/
lemma pat_pair (Pr : List Q) (v : P) (x : Q) (p : P) (h : ∀ s : Fin 12, p + v + slot s ≠ x.1) :
    patOf (Pr.map (fun y => (y.1 + v, y.2)) ++ [x]) (p + v) = patOf Pr p := by
  rw [patOf_append_far _ _ _ h, patOf_map_shift]

/-- The pattern of a far landmark. -/
lemma pat_land (a b : Q) (u : P) (ha : ∀ s : Fin 12, u + slot s ≠ a.1)
    (hb : ∀ s : Fin 12, u + slot s ≠ b.1) : patOf [a, b, (u, cB)] u = patOf Bo (0, 0) := by
  rw [patOf_cons_far _ _ _ ha, patOf_cons_far _ _ _ hb]
  have : ([(u, cB)] : List Q) = Bo.map fun x => (x.1 + u, x.2) := by simp [Bo]
  rw [this]
  convert patOf_map_shift Bo u (0, 0) using 2
  simp

lemma V_split (k : ℤ) : V k = PV.map (fun y => (y.1 + (-1, k), y.2)) ++ [((-1, -1), cB)] := by
  simp only [V, PV, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    Prod.mk_add_mk, zero_add]
  norm_num

lemma H_split (k : ℤ) : H k = PH.map (fun y => (y.1 + (-k, -2), y.2)) ++ [((0, -1), cB)] := by
  simp only [H, PH, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    Prod.mk_add_mk, zero_add]
  norm_num

lemma patV_A {k : ℤ} (hk : 2 ≤ k) : patOf (V k) (-1, k) = patOf PV (0, 0) := by
  rw [V_split, patOf_append_far _ _ _ (far_of (by simp; omega))]
  convert patOf_map_shift PV (-1, k) (0, 0) using 2
  simp

lemma patV_B {k : ℤ} (hk : 2 ≤ k) : patOf (V k) (0, k) = patOf PV (1, 0) := by
  rw [V_split, patOf_append_far _ _ _ (far_of (by simp; omega))]
  convert patOf_map_shift PV (-1, k) (1, 0) using 2
  simp

lemma patV_L {k : ℤ} (hk : 2 ≤ k) : patOf (V k) (-1, -1) = patOf Bo (0, 0) := by
  unfold V
  exact pat_land _ _ _ (far_of (by simp; omega)) (far_of (by simp; omega))

lemma patH_A {k : ℤ} (hk : 3 ≤ k) : patOf (H k) (-k, -2) = patOf PH (0, 0) := by
  rw [H_split, patOf_append_far _ _ _ (far_of (by simp; omega))]
  convert patOf_map_shift PH (-k, -2) (0, 0) using 2
  simp

lemma patH_B {k : ℤ} (hk : 3 ≤ k) : patOf (H k) (-k, -1) = patOf PH (0, 1) := by
  rw [H_split, patOf_append_far _ _ _ (far_of (by simp; omega))]
  convert patOf_map_shift PH (-k, -2) (0, 1) using 2
  ext <;> simp

lemma patH_L {k : ℤ} (hk : 3 ≤ k) : patOf (H k) (0, -1) = patOf Bo (0, 0) := by
  unfold H
  exact pat_land _ _ _ (far_of (by simp; omega)) (far_of (by simp; omega))

/-! ## Faithful sets of the cycle -/

lemma faithful_V (hC : 7 ≤ C) (hR : 7 ≤ R) {k : ℤ} (hk : 3 ≤ k) (hk' : k ≤ (R : ℤ) - 4) :
    FaithfulS C R ((V k).map Prod.fst) := by
  apply faithful_of_sep7 hC hR
  intro p hp q hq
  simp only [V, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
  simp only [Sep7] <;> omega

lemma faithful_H (hC : 7 ≤ C) (hR : 7 ≤ R) {k : ℤ} (hk : 2 ≤ k) (hk' : k ≤ (C : ℤ) - 3) :
    FaithfulS C R ((H k).map Prod.fst) := by
  apply faithful_of_sep7 hC hR
  intro p hp q hq
  simp only [H, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
  simp only [Sep7] <;> omega

lemma box_of_goes {S T : List Q} (h : goesTo S T = true) : box4 S = true := by
  simp only [goesTo, Bool.and_eq_true] at h
  exact h.1.2

/-! ## The steps of the cycle -/

section steps

variable (F : List (Fin 8)) (hF : F = rotFrames) (hC : 7 ≤ C) (hR : 7 ≤ R)
  {c : TConfig C R 2 3} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
include hF hC hR hσ

/-- **A round of the vertical travel**: the horizontal pair steps north, the landmark stays. -/
theorem stepV {X : P} {k : ℤ} (hk : 3 ≤ k) (hk' : k ≤ (R : ℤ) - 5) (h : RealAt c X (V k)) :
    RealAt (tstep F σ c) X (V (k + 1)) ∧ NoSwap c (tstep F σ c) := by
  have hk1 : k ≠ -1 := by omega
  obtain ⟨pA, pB, -, -, pL⟩ := travel_pm
  refine step_map F hF σ hσ h (faithful_V hC hR hk (by omega))
    (fun x => if x.1 = ((-1, -1) : P) then ((0, 0), cB) else ((0, 1), x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · show pm (cA, patOf (V k) (-1, k)) = _
      rw [patV_A (by omega), pA]; simp [hk1]
    · show pm (cB, patOf (V k) (0, k)) = _
      rw [patV_B (by omega), pB]; simp
    · show pm (cB, patOf (V k) (-1, -1)) = _
      rw [patV_L (by omega), pL]; simp
  · simp [V, hk1]
  · intro x hx y hy hxy
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [hk1, Prod.ext_iff] at hxy ⊢ <;> omega
  · intro x hx y hy hne e1 e2
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [hk1, Prod.ext_iff] at hne e1 e2 <;> omega

/-- **A round of the horizontal travel**: the vertical pair steps west, the landmark stays. -/
theorem stepH {X : P} {k : ℤ} (hk : 3 ≤ k) (hk' : k ≤ (C : ℤ) - 4) (h : RealAt c X (H k)) :
    RealAt (tstep F σ c) X (H (k + 1)) ∧ NoSwap c (tstep F σ c) := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨-, -, pA, pB, pL⟩ := travel_pm
  refine step_map F hF σ hσ h (faithful_H hC hR (by omega) (by omega))
    (fun x => if x.1 = ((0, -1) : P) then ((0, 0), cB) else ((-1, 0), x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · show pm (cA, patOf (H k) (-k, -2)) = _
      rw [patH_A hk, pA]; simp
    · show pm (cB, patOf (H k) (-k, -1)) = _
      rw [patH_B hk, pB]; simp [hk0]
    · show pm (cB, patOf (H k) (0, -1)) = _
      rw [patH_L hk, pL]; simp
  · simp [H, hk0]; ring
  · intro x hx y hy hxy
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [hk0, Prod.ext_iff] at hxy ⊢ <;> omega
  · intro x hx y hy hne e1 e2
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [hk0, Prod.ext_iff] at hne e1 e2

/-- A step of the chain. -/
theorem step_chain {X : P} {S T : List Q} (hg : goesTo S T = true) (h : RealAt c X S) :
    RealAt (tstep F σ c) X T ∧ NoSwap c (tstep F σ c) :=
  step_goes F hF hC hR σ hσ h hg

end steps

/-! ## The relifts -/

/-- **The relift of the vertical travel**: the pair `R - 3` rows above the landmark is the pair
three rows below the next copy of the landmark. -/
theorem relift_V (hR : 7 ≤ R) {c : TConfig C R 2 3} {X : P} (h : RealAt c X (V ((R : ℤ) - 4))) :
    RealAt c (X + ((0 : ℤ), (R : ℤ))) (Va 3) := by
  have hR1 : (R : ℤ) - 4 ≠ -1 := by omega
  apply realAt_shift
  refine realAt_relift h (fun x => if x.1 = ((-1, -1) : P) then (x.1 + ((0 : ℤ), (R : ℤ)), x.2) else x)
    ?_ ?_ ?_
  · intro x hx
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hR1, proj]
  · intro x hx y hy hxy
    simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [hR1, Prod.ext_iff] at hxy ⊢ <;> omega
  · simp [V, Va, hR1]; ring

/-- **The relift of the horizontal travel**: the pair `C - 3` columns west of the landmark is
the pair three columns east of the next copy of the landmark. -/
theorem relift_H (hC : 7 ≤ C) {c : TConfig C R 2 3} {X : P} (h : RealAt c X (H ((C : ℤ) - 3))) :
    RealAt c (X + (-(C : ℤ), 0)) (Ha 3) := by
  have hC1 : (3 : ℤ) - C ≠ 0 := by omega
  have hC2 : -((C : ℤ) - 3) ≠ 0 := by omega
  apply realAt_shift
  refine realAt_relift h (fun x => if x.1 = ((0, -1) : P) then (x.1 + (-(C : ℤ), 0), x.2) else x)
    ?_ ?_ ?_
  · intro x hx
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hC1, hC2, proj]
  · intro x hx y hy hxy
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [hC1, hC2, Prod.ext_iff] at hxy ⊢ <;> omega
  · simp [H, Ha, hC1, hC2]; ring

lemma K'_eq : K' = K.map fun x => (x.1 + (0, -2), x.2) := by decide

/-! ## The phase invariant -/

/-- **The phase invariant**: the configuration is one of the sets of the cycle. -/
def Phase (C R : ℕ) (c : TConfig C R 2 3) : Prop :=
  ∃ X : P, RealAt c X K ∨ RealAt c X T1 ∨ RealAt c X T2 ∨
    (∃ k : ℤ, 3 ≤ k ∧ k ≤ (R : ℤ) - 4 ∧ RealAt c X (V k)) ∨
    (∃ j : ℤ, 1 ≤ j ∧ j ≤ 2 ∧ RealAt c X (Va j)) ∨
    (∃ k : ℤ, 2 ≤ k ∧ k ≤ (C : ℤ) - 3 ∧ RealAt c X (H k)) ∨
    (∃ j : ℤ, 1 ≤ j ∧ j ≤ 2 ∧ RealAt c X (Ha j)) ∨
    RealAt c X E1 ∨ RealAt c X E2

lemma inj_of {c : TConfig C R 2 3} {X : P} {S : List Q} (h : RealAt c X S)
    (hfa : FaithfulS C R (S.map Prod.fst)) : ∀ i j, (c i).pos = (c j).pos → i = j := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  exact pos_inj hc hinj himg hfa

lemma inj_goes (hC : 7 ≤ C) (hR : 7 ≤ R) {c : TConfig C R 2 3} {X : P} {S T : List Q}
    (h : RealAt c X S) (hg : goesTo S T = true) : ∀ i j, (c i).pos = (c j).pos → i = j :=
  inj_of h (faithful_box4 hC hR S (box_of_goes hg))

/-- **In every phase the robots are on distinct nodes.** -/
theorem phase_inj (hC : 7 ≤ C) (hR : 7 ≤ R) {c : TConfig C R 2 3} (h : Phase C R c) :
    ∀ i j, (c i).pos = (c j).pos → i = j := by
  obtain ⟨gK, g1, g2, gVa3, gVa2, gVa1, gH2, gHa3, gHa2, gHa1, gE1, gE2⟩ := chain_ok
  obtain ⟨X, hK | hT1 | hT2 | ⟨k, hk, hk', hV⟩ | ⟨j, hj, hj', hVa⟩ | ⟨k, hk, hk', hH⟩ |
    ⟨j, hj, hj', hHa⟩ | hE1 | hE2⟩ := h
  · exact inj_goes hC hR hK gK
  · exact inj_goes hC hR hT1 g1
  · exact inj_goes hC hR hT2 g2
  · exact inj_of hV (faithful_V hC hR hk hk')
  · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact inj_goes hC hR hVa gVa1
    · exact inj_goes hC hR hVa gVa2
  · exact inj_of hH (faithful_H hC hR hk hk')
  · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact inj_goes hC hR hHa gHa1
    · exact inj_goes hC hR hHa gHa2
  · exact inj_goes hC hR hE1 gE1
  · exact inj_goes hC hR hE2 gE2

/-- **The phase invariant is kept by every round, and no two robots swap.** -/
theorem phase_step (F : List (Fin 8)) (hF : F = rotFrames)
    (hC : 7 ≤ C) (hR : 7 ≤ R) {c : TConfig C R 2 3} (σ : Fin 3 → Fin 8) (hσ : Adm F c σ)
    (h : Phase C R c) : Phase C R (tstep F σ c) ∧ NoSwap c (tstep F σ c) := by
  obtain ⟨gK, g1, g2, gVa3, gVa2, gVa1, gH2, gHa3, gHa2, gHa1, gE1, gE2⟩ := chain_ok
  have sc := fun {X : P} {S T : List Q} (hg : goesTo S T = true) (h : RealAt c X S) =>
    step_chain F hF hC hR σ hσ hg h
  obtain ⟨X, hK | hT1 | hT2 | ⟨k, hk, hk', hV⟩ | ⟨j, hj, hj', hVa⟩ | ⟨k, hk, hk', hH⟩ |
    ⟨j, hj, hj', hHa⟩ | hE1 | hE2⟩ := h
  · obtain ⟨h', hsw⟩ := sc gK hK
    exact ⟨⟨X, Or.inr (Or.inl h')⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := sc g1 hT1
    exact ⟨⟨X, Or.inr (Or.inr (Or.inl h'))⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := sc g2 hT2
    exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inl ⟨3, le_refl _, by omega, h'⟩)))⟩, hsw⟩
  · by_cases hl : k = (R : ℤ) - 4
    · subst hl
      obtain ⟨h', hsw⟩ := sc gVa3 (relift_V hR hV)
      exact ⟨⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, by omega, le_refl _, h'⟩))))⟩, hsw⟩
    · obtain ⟨h', hsw⟩ := stepV F hF hC hR σ hσ hk (by omega) hV
      exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, by omega, h'⟩)))⟩, hsw⟩
  · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · obtain ⟨h', hsw⟩ := sc gVa1 hVa
      exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨2, le_refl _, by omega, h'⟩)))))⟩, hsw⟩
    · obtain ⟨h', hsw⟩ := sc gVa2 hVa
      exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, le_refl _, by omega, h'⟩))))⟩, hsw⟩
  · by_cases h2 : k = 2
    · subst h2
      obtain ⟨h', hsw⟩ := sc gH2 hH
      exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨3, by omega, by omega, h'⟩)))))⟩, hsw⟩
    · by_cases hl : k = (C : ℤ) - 3
      · subst hl
        obtain ⟨h', hsw⟩ := sc gHa3 (relift_H hC hH)
        exact ⟨⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨2, by omega, le_refl _, h'⟩))))))⟩, hsw⟩
      · obtain ⟨h', hsw⟩ := stepH F hF hC hR σ hσ (by omega) (by omega) hH
        exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k + 1, by omega, by omega, h'⟩)))))⟩, hsw⟩
  · rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · obtain ⟨h', hsw⟩ := sc gHa1 hHa
      exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))⟩, hsw⟩
    · obtain ⟨h', hsw⟩ := sc gHa2 hHa
      exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨1, le_refl _, by omega, h'⟩))))))⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := sc gE1 hE1
    exact ⟨⟨X, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))))⟩, hsw⟩
  · obtain ⟨h', hsw⟩ := sc gE2 hE2
    rw [K'_eq] at h'
    exact ⟨⟨_, Or.inl (realAt_shift _ h')⟩, hsw⟩

/-! ## The start -/

/-- **The start of c121 is the column `K`** at the origin. -/
theorem start_real : RealAt (c121Start C R) (0, 0) K := by
  refine ⟨![(0, 0), (0, 1), (0, 2)], fun i => ?_, fun i j h => ?_, fun x => ?_⟩
  · fin_cases i <;> simp [c121Start, proj]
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

variable (C R) (F : List (Fin 8)) (hF : F = rotFrames) (hC : 7 ≤ C) (hR : 7 ≤ R)
  (σ : ℕ → Fin 3 → Fin 8) (hσ : AdmissibleT F c121Algo C R σ)

/-- The run of c121 under the scheduler `σ`. -/
abbrev run (t : ℕ) : TConfig C R 2 3 := runT F c121Algo C R σ t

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

/-- A robot of a realised set visits its node. -/
lemma visIn_of_real {t0 t1 t : ℕ} (ht : t0 ≤ t ∧ t ≤ t1) {B : P} {S : List Q}
    (h : RealAt (run C R F σ t) B S) {u : P} (hu : ∃ col, (u, col) ∈ S) {q : Pos C R}
    (hq : proj C R (B + u) = q) : VisIn C R F σ t0 t1 q := by
  obtain ⟨rel, hc, hinj, himg⟩ := h
  obtain ⟨col, hcol⟩ := hu
  obtain ⟨i, hi⟩ := (himg _).mp hcol
  refine ⟨t, ht.1, ht.2, i, ?_⟩
  rw [hc i, ← hq, show rel i = u from congrArg Prod.fst hi]

lemma proj_col {X B : P} {u x r : ℤ} (hB : ∃ a b : ℤ, B = X + (a * C, b * R))
    (hu : ∃ m : ℤ, x = u + m * C) : proj C R (B + (u, r)) = proj C R (X + (x, r)) := by
  obtain ⟨a, b, rfl⟩ := hB
  obtain ⟨m, rfl⟩ := hu
  rw [proj_eq_iff]
  simp only [Prod.fst_add, Prod.snd_add]
  exact ⟨⟨m - a, by ring⟩, ⟨-b, by ring⟩⟩

include hF hC hR hσ in
/-- **The vertical travel**: from `V 3`, the pair is `3 + m` rows above after `m` rounds. -/
theorem travelV_run (t0 : ℕ) (X : P) (h : RealAt (run C R F σ t0) X (V 3)) :
    ∀ m : ℕ, m ≤ R - 7 → RealAt (run C R F σ (t0 + m)) X (V (3 + m)) := by
  intro m
  induction m with
  | zero => intro _; simpa using h
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    rw [show (3 : ℤ) + ((m + 1 : ℕ) : ℤ) = 3 + m + 1 by push_cast; ring,
      show t0 + (m + 1) = t0 + m + 1 by ring, run_succ]
    exact (stepV F hF hC hR (σ _) (adm C R F σ hσ _) (by omega) (by omega) hprev).1

include hF hC hR hσ in
/-- **The horizontal travel**: from `H 3`, the pair is `3 + m` columns west after `m` rounds. -/
theorem travelH_run (t0 : ℕ) (X : P) (h : RealAt (run C R F σ t0) X (H 3)) :
    ∀ m : ℕ, m ≤ C - 6 → RealAt (run C R F σ (t0 + m)) X (H (3 + m)) := by
  intro m
  induction m with
  | zero => intro _; simpa using h
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    rw [show (3 : ℤ) + ((m + 1 : ℕ) : ℤ) = 3 + m + 1 by push_cast; ring,
      show t0 + (m + 1) = t0 + m + 1 by ring, run_succ]
    exact (stepH F hF hC hR (σ _) (adm C R F σ hσ _) (by omega) (by omega) hprev).1

include hF hC hR hσ in
/-- **One cycle**: from the column at `X`, after `C + R - 1` rounds the robots form the column at
`X + (0, -2)`, and every node of the rows `-1` and `-2` of `X` was visited. -/
theorem cycle (t0 : ℕ) (X : P) (h : RealAt (run C R F σ t0) X K) :
    RealAt (run C R F σ (t0 + (C + R - 1))) (X + (0, -2)) K ∧
      ∀ x r : ℤ, (r = -1 ∨ r = -2) →
        VisIn C R F σ t0 (t0 + (C + R - 1)) (proj C R (X + (x, r))) := by
  obtain ⟨gK, g1, g2, gVa3, gVa2, gVa1, gH2, gHa3, gHa2, gHa1, gE1, gE2⟩ := chain_ok
  have sc := fun (t : ℕ) {B : P} {S T : List Q} (hg : goesTo S T = true)
      (h : RealAt (run C R F σ t) B S) =>
    (step_chain F hF hC hR (σ t) (adm C R F σ hσ t) hg h).1
  have hT1 : RealAt (run C R F σ (t0 + 1)) X T1 := sc _ gK h
  have hT2 : RealAt (run C R F σ (t0 + 2)) X T2 := sc _ g1 hT1
  have hV3 : RealAt (run C R F σ (t0 + 3)) X (V 3) := sc _ g2 hT2
  have hVl : RealAt (run C R F σ (t0 + (R - 4))) X (V ((R : ℤ) - 4)) := by
    have := travelV_run C R F hF hC hR σ hσ (t0 + 3) X hV3 (R - 7) le_rfl
    rw [show t0 + 3 + (R - 7) = t0 + (R - 4) by omega,
      show (3 : ℤ) + ((R - 7 : ℕ) : ℤ) = (R : ℤ) - 4 by
        push_cast [Nat.cast_sub (by omega : 7 ≤ R)]; ring] at this
    exact this
  set X1 : P := X + ((0 : ℤ), (R : ℤ)) with hX1
  have hVa3 : RealAt (run C R F σ (t0 + (R - 4))) X1 (Va 3) := relift_V hR hVl
  have hVa2 : RealAt (run C R F σ (t0 + (R - 3))) X1 (Va 2) := by
    rw [show t0 + (R - 3) = t0 + (R - 4) + 1 by omega]; exact sc _ gVa3 hVa3
  have hVa1 : RealAt (run C R F σ (t0 + (R - 2))) X1 (Va 1) := by
    rw [show t0 + (R - 2) = t0 + (R - 3) + 1 by omega]; exact sc _ gVa2 hVa2
  have hH2 : RealAt (run C R F σ (t0 + (R - 1))) X1 (H 2) := by
    rw [show t0 + (R - 1) = t0 + (R - 2) + 1 by omega]; exact sc _ gVa1 hVa1
  have hH3 : RealAt (run C R F σ (t0 + R)) X1 (H 3) := by
    rw [show t0 + R = t0 + (R - 1) + 1 by omega]; exact sc _ gH2 hH2
  have htr := travelH_run C R F hF hC hR σ hσ (t0 + R) X1 hH3
  have hHl : RealAt (run C R F σ (t0 + R + (C - 6))) X1 (H ((C : ℤ) - 3)) := by
    have := htr (C - 6) le_rfl
    rw [show (3 : ℤ) + ((C - 6 : ℕ) : ℤ) = (C : ℤ) - 3 by
        push_cast [Nat.cast_sub (by omega : 6 ≤ C)]; ring] at this
    exact this
  set X2 : P := X1 + (-(C : ℤ), 0) with hX2
  have hHa3 : RealAt (run C R F σ (t0 + R + (C - 6))) X2 (Ha 3) := relift_H hC hHl
  have hHa2 : RealAt (run C R F σ (t0 + R + (C - 5))) X2 (Ha 2) := by
    rw [show t0 + R + (C - 5) = t0 + R + (C - 6) + 1 by omega]; exact sc _ gHa3 hHa3
  have hHa1 : RealAt (run C R F σ (t0 + R + (C - 4))) X2 (Ha 1) := by
    rw [show t0 + R + (C - 4) = t0 + R + (C - 5) + 1 by omega]; exact sc _ gHa2 hHa2
  have hE1 : RealAt (run C R F σ (t0 + R + (C - 3))) X2 E1 := by
    rw [show t0 + R + (C - 3) = t0 + R + (C - 4) + 1 by omega]; exact sc _ gHa1 hHa1
  have hE2 : RealAt (run C R F σ (t0 + R + (C - 2))) X2 E2 := by
    rw [show t0 + R + (C - 2) = t0 + R + (C - 3) + 1 by omega]; exact sc _ gE1 hE1
  have hK' : RealAt (run C R F σ (t0 + (C + R - 1))) X2 K' := by
    rw [show t0 + (C + R - 1) = t0 + R + (C - 2) + 1 by omega]; exact sc _ gE2 hE2
  rw [K'_eq] at hK'
  have hB1 : ∃ a b : ℤ, X1 = X + (a * C, b * R) := ⟨0, 1, by rw [hX1]; simp⟩
  have hB2 : ∃ a b : ℤ, X2 = X + (a * C, b * R) :=
    ⟨-1, 1, by rw [hX2, hX1]; ext <;> simp⟩
  refine ⟨realAt_proj (realAt_shift _ hK') ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := hB2
    rw [hab, proj_eq_iff]
    simp only [Prod.fst_add, Prod.snd_add]
    exact ⟨⟨-a, by ring⟩, ⟨-b, by ring⟩⟩
  · intro x r hr
    have hC0 : (0 : ℤ) < C := by omega
    have hy0 := Int.emod_nonneg x (by omega : (C : ℤ) ≠ 0)
    have hy1 := Int.emod_lt_of_pos x hC0
    have hd := Int.emod_add_mul_ediv x C
    set y := x % C with hy
    set q := x / C with hq
    have mH : ∀ k : ℤ, ∃ col, ((-k, r), col) ∈ H k := fun k => by
      rcases hr with rfl | rfl
      · exact ⟨cB, by simp [H]⟩
      · exact ⟨cA, by simp [H]⟩
    by_cases hy0' : y = 0
    · -- the end `E1`: the column `0`
      refine visIn_of_real C R F σ (t := t0 + R + (C - 3)) ⟨by omega, by omega⟩ hE1 (u := (0, r))
        ?_ (proj_col C R hB2 ⟨q, by linear_combination -hd + hy0'⟩)
      rcases hr with rfl | rfl
      · exact ⟨cA, by simp [E1]⟩
      · exact ⟨cA, by simp [E1]⟩
    by_cases hy12 : y ≤ 2
    · -- the arrival `Ha y`
      have mHa : ∀ j : ℤ, ∃ col, ((j, r), col) ∈ Ha j := fun j => by
        rcases hr with rfl | rfl
        · exact ⟨cB, by simp [Ha]⟩
        · exact ⟨cA, by simp [Ha]⟩
      rcases (by omega : y = 1 ∨ y = 2) with h1 | h2
      · exact visIn_of_real C R F σ (t := t0 + R + (C - 4)) ⟨by omega, by omega⟩ hHa1
          (h1 ▸ mHa y) (proj_col C R hB2 ⟨q, by linear_combination -hd + h1⟩)
      · exact visIn_of_real C R F σ (t := t0 + R + (C - 5)) ⟨by omega, by omega⟩ hHa2
          (h2 ▸ mHa y) (proj_col C R hB2 ⟨q, by linear_combination -hd + h2⟩)
    by_cases hyl : y = (C : ℤ) - 1
    · -- the arrival `Va 1`: the column `-1`
      refine visIn_of_real C R F σ (t := t0 + (R - 2)) ⟨by omega, by omega⟩ hVa1 (u := (-1, r))
        ?_ (proj_col C R hB1 ⟨q + 1, by linear_combination -hd + hyl⟩)
      rcases hr with rfl | rfl
      · exact ⟨cB, by simp [Va]⟩
      · exact ⟨cA, by simp [Va]⟩
    by_cases hy2 : y = (C : ℤ) - 2
    · exact visIn_of_real C R F σ (t := t0 + (R - 1)) ⟨by omega, by omega⟩ hH2 (mH 2)
        (proj_col C R hB1 ⟨q + 1, by linear_combination -hd + hy2⟩)
    · -- the travel `H k`, `k = C - y`
      have hm : ((C : ℤ) - y - 3).toNat ≤ C - 6 := by omega
      have hHk := htr _ hm
      rw [show (3 : ℤ) + (((C : ℤ) - y - 3).toNat : ℤ) = (C : ℤ) - y by
        rw [Int.toNat_of_nonneg (by omega)]; ring] at hHk
      exact visIn_of_real C R F σ (t := t0 + R + ((C : ℤ) - y - 3).toNat) ⟨by omega, by omega⟩
        hHk (mH _) (proj_col C R hB1 ⟨q + 1, by linear_combination -hd⟩)

include hF hC hR hσ in
/-- **The column after `n` cycles** is at `(0, -2n)`. -/
theorem column_at : ∀ n : ℕ, RealAt (run C R F σ (n * (C + R - 1))) (0, -(2 * n : ℤ)) K
  | 0 => by
    simp only [zero_mul, Nat.cast_zero, mul_zero, neg_zero]
    exact start_real
  | n + 1 => by
    have := (cycle C R F hF hC hR σ hσ _ _ (column_at n)).1
    rw [show n * (C + R - 1) + (C + R - 1) = (n + 1) * (C + R - 1) by ring] at this
    have e : ((0 : ℤ), -(2 * ((n + 1 : ℕ) : ℤ))) = ((0 : ℤ), -(2 * (n : ℤ))) + (0, -2) := by
      ext <;> simp; ring
    rw [e]; exact this

include hF hC hR hσ in
/-- **Perpetual exploration**: every node of the torus is visited at arbitrarily late rounds. -/
theorem c121_explores : ∀ v : Pos C R, ∀ T : ℕ, ∃ t, T ≤ t ∧ ∃ i, (run C R F σ t i).pos = v := by
  intro v T
  have : NeZero C := ⟨by omega⟩
  have : NeZero R := ⟨by omega⟩
  have hv2 := v.2.val_lt
  set w : ℕ := R - v.2.val with hw
  set n : ℕ := R * T + (w - 1) / 2 with hn
  set r : ℤ := -((w : ℤ) - 2 * (((w - 1) / 2 : ℕ) : ℤ)) with hr
  have hr12 : r = -1 ∨ r = -2 := by omega
  obtain ⟨-, hrow⟩ := cycle C R F hF hC hR σ hσ _ _ (column_at C R F hF hC hR σ hσ n)
  obtain ⟨t, ht0, -, i, hi⟩ := hrow (v.1.val : ℤ) r hr12
  refine ⟨t, ?_, i, ?_⟩
  · have : T ≤ n := by
      have : T ≤ R * T := Nat.le_mul_of_pos_left T (by omega)
      omega
    have : n ≤ n * (C + R - 1) := Nat.le_mul_of_pos_right n (by omega)
    omega
  · rw [hi]
    ext
    · simp [proj]
    · simp only [proj, zero_add, Prod.snd_add]
      rw [show -(2 * (n : ℤ)) + r = ((v.2.val : ℕ) : ℤ) - ((R * (2 * T + 1) : ℕ) : ℤ) by
        rw [hr, hn, hw]; push_cast [Nat.cast_sub (by omega : v.2.val ≤ R)]; ring]
      push_cast
      simp

end run

/-- **c121 solves perpetual exploration with exclusivity on every torus with sides at least
seven**, with chirality (`F = rotFrames`). -/
theorem c121_solves (C R : ℕ) (hC : 7 ≤ C) (hR : 7 ≤ R) : SolvesTorus rotFrames c121Algo C R := by
  have hF : rotFrames = rotFrames := rfl
  refine ⟨fun i j h => ?_, fun σ hσ => ⟨fun t i j h => ?_, fun t i j hij => ?_, ?_⟩⟩
  · exact inj_goes hC hR (start_real (C := C) (R := R)) chain_ok.1 i j h
  · exact phase_inj hC hR (phase_all C R rotFrames hF hC hR σ hσ t) i j h
  · exact (phase_step rotFrames hF hC hR (σ t) (adm C R rotFrames σ hσ t)
      (phase_all C R rotFrames hF hC hR σ hσ t)).2 i j hij
  · exact c121_explores C R rotFrames hF hC hR σ hσ

end MobilityMatters.Theorems.TorusChiralTwoEvery

#print axioms MobilityMatters.Theorems.TorusChiralTwoEvery.c121_solves
