module

public import MobilityMatters.Plane.LCM

@[expose] public section

/-!
# gathering/fcom_ssync: Terai2023 Algorithm 2, the phase on two and three locations
(subtask of hub task 705)

[Terai2023Gathering] §4.2 p.20-22, Algorithm 2 "Ext-Light-Gather-with-3colors", Lemmas 15-20:
external light, rigid, 3 colours A, B, C, local-unawareness, set-view, SSYNC. Its input
configurations are the **forms**: at most two locations, or three collinear locations one of
which is the midpoint of the other two (p.20 "|pf pm| = |pm pn|"), all robots with colour A.

Geometric reading, independent of the engine: robot `i` sees, in its frame of the round, its
own position, the set of all positions (set-view; its own position included) and the coloured
positions of the robots that are **not** at its own point (local-unawareness, external light:
it does not see its own colour). Every activated robot writes a colour (the engine's FCOM
compute always writes one: Algorithm 2's implicit "no action" is rendered as colour A and stay,
which is only used on waiting endpoint robots of colour A or on views that do not occur).
-/

namespace MobilityMatters.Survey.Gathering.FcomSsyncTeraiAlg2

open MobilityMatters.Plane

/-- Colour A (the preset colour). -/
def colA : Fin 3 := 0
/-- Colour B. -/
def colB : Fin 3 := 1
/-- Colour C. -/
def colC : Fin 3 := 2

/-- The **forms** of Algorithm 2's input (p.20): at most two locations, or three locations
`a`, the midpoint of `a b`, and `b`. -/
def Form (S : Finset P) : Prop :=
  S.card ≤ 2 ∨ ∃ a b : P, a ≠ b ∧ S = {a, midpoint ℝ a b, b}

/-- The colours seen at the point `x` (`L_x(SS_i)`, set-view). -/
noncomputable def colsAt (L : Finset (P × Fin 3)) (x : P) : Finset (Fin 3) :=
  open Classical in (L.filter (fun q => q.1 = x)).image Prod.snd

/-- **The local-unaware view** of robot `i` in the frame `fr`: its own position, the set of all
positions, and the coloured positions of the robots not at its own point, all local. -/
noncomputable def unawareLocal {k : ℕ} (fr : Frame) (pos : Fin k → P) (col : Fin k → Fin 3)
    (i : Fin k) : P × Finset P × Finset (P × Fin 3) :=
  open Classical in
  (fr.toLocal (pos i), (Finset.univ.image pos).image fr.toLocal,
    (Finset.univ.filter (fun j => pos j ≠ pos i)).image (fun j => (fr.toLocal (pos j), col j)))

/-- **Algorithm 2** on a local-unaware view `(o, S, L)`: the new colour and the destination
(local coordinates). Two locations: `pf` is the other location (lines 1-4). Three locations
of a form: `pm` is the midpoint (the centroid of the three points), `pf = 2 pm - o` the
farthest one (lines 5-14). Otherwise colour A and stay. -/
noncomputable def alg2 (v : P × Finset P × Finset (P × Fin 3)) : Fin 3 × P :=
  open Classical in
  if v.2.1.card = 2 then
    if colC ∈ colsAt v.2.2 (∑ p ∈ v.2.1.erase v.1, p) then
      (colC, ∑ p ∈ v.2.1.erase v.1, p)
    else if colsAt v.2.2 (∑ p ∈ v.2.1.erase v.1, p) = {colA} then
      (colB, midpoint ℝ v.1 (∑ p ∈ v.2.1.erase v.1, p))
    else if colsAt v.2.2 (∑ p ∈ v.2.1.erase v.1, p) = {colB} then (colC, v.1)
    else (colA, v.1)
  else if v.2.1.card = 3 then
    if v.1 = (3 : ℝ)⁻¹ • ∑ p ∈ v.2.1, p then (colB, v.1)
    else if colsAt v.2.2 ((2 : ℝ) • ((3 : ℝ)⁻¹ • ∑ p ∈ v.2.1, p) - v.1) = {colB} ∧
        colsAt v.2.2 ((3 : ℝ)⁻¹ • ∑ p ∈ v.2.1, p) = {colB} then (colC, v.1)
    else if (colsAt v.2.2 ((2 : ℝ) • ((3 : ℝ)⁻¹ • ∑ p ∈ v.2.1, p) - v.1) ∩ {colA, colC}).Nonempty ∧
        colsAt v.2.2 ((3 : ℝ)⁻¹ • ∑ p ∈ v.2.1, p) = {colB} then
      (colB, (3 : ℝ)⁻¹ • ∑ p ∈ v.2.1, p)
    else (colA, v.1)
  else (colA, v.1)

/-- **One SSYNC round** of a rule on local-unaware views, rigid moves: the activated robots
`act` go to the global point of the rule's destination and write its colour; the others keep
their position and colour. -/
noncomputable def ruleStep {k : ℕ} (rule : P × Finset P × Finset (P × Fin 3) → Fin 3 × P)
    (act : Set (Fin k)) (fr : Fin k → Frame) (pos : Fin k → P) (col : Fin k → Fin 3) :
    (Fin k → P) × (Fin k → Fin 3) :=
  open Classical in
  (fun i => if i ∈ act then (fr i).toGlobal (rule (unawareLocal (fr i) pos col i)).2 else pos i,
   fun i => if i ∈ act then (rule (unawareLocal (fr i) pos col i)).1 else col i)

/-! ### Status (hub task 711)

| Source ([Terai2023Gathering]) | Lean | Status |
|---|---|---|
| p.20: forms are read in the robot's frame | `form_image_toLocal` | PROVED |
| Lemmas 15-20 (Theorem 6, phase on the forms), Fig. 4 | `alg2_gathers` | PROVED |

Proof: `alg2_map` (Algorithm 2 is equivariant under `Frame.toLocal` on the forms) turns a
round into the global `Step`; `Inv` is the colour-configuration invariant of Fig. 4 (`AA` = `P1`,
`A(A|B)A` = `P2`, `B(A+C)` = `P3`, `BB(A+C)` = `P4`, gathered = `PG`), preserved by `Inv_step`;
progress uses the potential `mu` (colour weight, then the robots at the far endpoint of
`BB(A+C)`) and fairness (`fair_lemma`): in each phase one robot's activation lowers `mu`, and
until then the configuration is unchanged or (halving while `y` is all A, `YA`) `mu` is constant.

### Helpers: geometry of the forms -/

theorem pm_eq (p q : P) : MobilityMatters.Plane.midpoint p q = _root_.midpoint ℝ p q := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  simp [MobilityMatters.Plane.midpoint]

theorem toLocal_mid (F : Frame) (a b : P) :
    F.toLocal (_root_.midpoint ℝ a b) = _root_.midpoint ℝ (F.toLocal a) (F.toLocal b) := by
  have h := F.toGlobal_midpoint (F.toLocal a) (F.toLocal b)
  rw [F.toGlobal_toLocal, F.toGlobal_toLocal] at h
  have h2 := congrArg F.toLocal h
  rw [F.toLocal_toGlobal, pm_eq, pm_eq] at h2
  exact h2.symm

theorem toGlobal_mid (F : Frame) (a b : P) :
    F.toGlobal (_root_.midpoint ℝ a b) = _root_.midpoint ℝ (F.toGlobal a) (F.toGlobal b) := by
  have h := F.toGlobal_midpoint a b
  rw [pm_eq, pm_eq] at h
  exact h

theorem toLocal_inj (F : Frame) : Function.Injective F.toLocal := by
  intro a b h
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

theorem mid_ne_left {x y : P} (h : x ≠ y) : _root_.midpoint ℝ x y ≠ x := by
  rw [Ne, midpoint_eq_left_iff]; exact h

theorem mid_ne_right {x y : P} (h : x ≠ y) : _root_.midpoint ℝ x y ≠ y := by
  rw [Ne, midpoint_eq_right_iff]; exact h

theorem midmid_ne {x y : P} (h : x ≠ y) :
    _root_.midpoint ℝ (_root_.midpoint ℝ x y) y ≠ x := by
  intro h2
  apply h
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv] at h2
  have e : x - y = (-4/3 : ℝ) • ((2 : ℝ)⁻¹ • ((2 : ℝ)⁻¹ • (x + y) + y) - x) := by module
  rw [h2, sub_self, smul_zero] at e
  exact sub_eq_zero.mp e

theorem sum_three {x y : P} (h : x ≠ y) :
    ∑ p ∈ ({x, _root_.midpoint ℝ x y, y} : Finset P), p = x + (_root_.midpoint ℝ x y + y) := by
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simpa using mid_ne_right h
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(mid_ne_left h).symm, h⟩

theorem cen_three {x y : P} (h : x ≠ y) :
    (3 : ℝ)⁻¹ • ∑ p ∈ ({x, _root_.midpoint ℝ x y, y} : Finset P), p = _root_.midpoint ℝ x y := by
  rw [sum_three h, midpoint_eq_smul_add, invOf_eq_inv]
  module

theorem two_mid_sub (x y : P) : (2 : ℝ) • _root_.midpoint ℝ x y - x = y := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  module

theorem card_three {x y : P} (h : x ≠ y) :
    ({x, _root_.midpoint ℝ x y, y} : Finset P).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair (mid_ne_right h)]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨(mid_ne_left h).symm, h⟩

theorem three_swap (x y : P) :
    ({x, _root_.midpoint ℝ x y, y} : Finset P) = {y, _root_.midpoint ℝ y x, x} := by
  rw [_root_.midpoint_comm]
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem form_image (g : P → P) (hg : Function.Injective g)
    (hm : ∀ a b, g (_root_.midpoint ℝ a b) = _root_.midpoint ℝ (g a) (g b)) (S : Finset P)
    (hS : Form S) : Form (S.image g) := by
  rcases hS with h | ⟨a, b, hab, rfl⟩
  · left; exact (Finset.card_image_le).trans h
  · right
    refine ⟨g a, g b, fun h => hab (hg h), ?_⟩
    simp [Finset.image_insert, Finset.image_singleton, hm]

/-! ### Algorithm 2 on the forms, case by case -/

/-- The two-location rule of Algorithm 2, with the colours `cq` seen at the other location. -/
noncomputable def rule2 (o q : P) (cq : Finset (Fin 3)) : Fin 3 × P :=
  if colC ∈ cq then (colC, q)
  else if cq = {colA} then (colB, _root_.midpoint ℝ o q)
  else if cq = {colB} then (colC, o)
  else (colA, o)

/-- The endpoint rule of Algorithm 2 on a three-location form. -/
noncomputable def rule3 (a m : P) (cb cm : Finset (Fin 3)) : Fin 3 × P :=
  if cb = {colB} ∧ cm = {colB} then (colC, a)
  else if (cb ∩ {colA, colC}).Nonempty ∧ cm = {colB} then (colB, m)
  else (colA, a)

theorem alg2_two {o q : P} (h : o ≠ q) (L : Finset (P × Fin 3)) :
    alg2 (o, {o, q}, L) = rule2 o q (colsAt L q) := by
  have hc : ({o, q} : Finset P).card = 2 := Finset.card_pair h
  have he : ∑ p ∈ ({o, q} : Finset P).erase o, p = q := by
    rw [Finset.erase_insert (by simpa using h), Finset.sum_singleton]
  simp only [alg2, hc, he, rule2, ite_true]

theorem alg2_mid {x y : P} (h : x ≠ y) (L : Finset (P × Fin 3)) :
    alg2 (_root_.midpoint ℝ x y, {x, _root_.midpoint ℝ x y, y}, L)
      = (colB, _root_.midpoint ℝ x y) := by
  simp only [alg2, card_three h, cen_three h]
  simp

theorem alg2_end {x y : P} (h : x ≠ y) (L : Finset (P × Fin 3)) :
    alg2 (x, {x, _root_.midpoint ℝ x y, y}, L)
      = rule3 x (_root_.midpoint ℝ x y) (colsAt L y) (colsAt L (_root_.midpoint ℝ x y)) := by
  have hx : x ≠ _root_.midpoint ℝ x y := (mid_ne_left h).symm
  simp only [alg2, card_three h, cen_three h, two_mid_sub, rule3]
  simp [hx]

theorem alg2_other (o : P) (S : Finset P) (L : Finset (P × Fin 3)) (h2 : S.card ≠ 2)
    (h3 : S.card ≠ 3) : alg2 (o, S, L) = (colA, o) := by
  simp [alg2, h2, h3]

theorem colsAt_map (φ : P → P) (hφ : Function.Injective φ) (L : Finset (P × Fin 3)) (z : P) :
    colsAt (L.image (fun q => (φ q.1, q.2))) (φ z) = colsAt L z := by
  ext c
  simp only [colsAt, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨u, v, huv, he⟩, ha⟩, rfl⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨u, v, ⟨huv, hφ ha⟩, rfl⟩
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact ⟨φ a, b, ⟨⟨a, b, hab, rfl⟩, rfl⟩, rfl⟩

theorem pair_of_card_two {S : Finset P} {o : P} (h : S.card = 2) (ho : o ∈ S) :
    ∃ q, o ≠ q ∧ S = {o, q} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl
  · exact ⟨b, hab, rfl⟩
  · exact ⟨a, hab.symm, Finset.pair_comm _ _⟩

/-- **Algorithm 2 is equivariant** on the forms under an injective map that preserves midpoints. -/
theorem alg2_map (φ : P → P) (hφ : Function.Injective φ)
    (hm : ∀ a b, φ (_root_.midpoint ℝ a b) = _root_.midpoint ℝ (φ a) (φ b)) (S : Finset P)
    (hS : Form S) (o : P) (ho : o ∈ S) (L : Finset (P × Fin 3)) :
    alg2 (φ o, S.image φ, L.image (fun q => (φ q.1, q.2)))
      = ((alg2 (o, S, L)).1, φ (alg2 (o, S, L)).2) := by
  have hcard : (S.image φ).card = S.card := Finset.card_image_of_injective _ hφ
  by_cases h2 : S.card = 2
  · obtain ⟨q, hoq, rfl⟩ := pair_of_card_two h2 ho
    have hi : (({o, q} : Finset P).image φ) = {φ o, φ q} := by simp
    rw [hi, alg2_two (fun h => hoq (hφ h)), alg2_two hoq, colsAt_map φ hφ]
    unfold rule2
    split_ifs <;> simp [hm]
  by_cases h3 : S.card = 3
  · rcases hS with hS | ⟨a, b, hab, rfl⟩
    · omega
    have hi : (({a, _root_.midpoint ℝ a b, b} : Finset P).image φ)
        = {φ a, _root_.midpoint ℝ (φ a) (φ b), φ b} := by simp [hm]
    have hab' : φ a ≠ φ b := fun h => hab (hφ h)
    rw [hi]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl
    · rw [alg2_end hab', alg2_end hab, colsAt_map φ hφ, ← hm, colsAt_map φ hφ]
      unfold rule3
      split_ifs <;> simp [hm]
    · rw [hm, alg2_mid hab', alg2_mid hab, hm]
    · rw [three_swap (φ a) (φ o), three_swap a o, alg2_end hab'.symm, alg2_end hab.symm, colsAt_map φ hφ,
        ← hm, colsAt_map φ hφ]
      unfold rule3
      split_ifs <;> simp [hm]
  · rw [alg2_other _ _ _ (by rw [hcard]; exact h2) (by rw [hcard]; exact h3),
      alg2_other _ _ _ h2 h3]

/-! ### The global reading of a round -/

open Classical in
/-- The coloured positions seen by robot `i`, global coordinates. -/
noncomputable def Lg {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (i : Fin k) :
    Finset (P × Fin 3) :=
  (Finset.univ.filter (fun j => pos j ≠ pos i)).image (fun j => (pos j, col j))

open Classical in
/-- Algorithm 2's decision of robot `i`, read in global coordinates. -/
noncomputable def dec {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (i : Fin k) : Fin 3 × P :=
  alg2 (pos i, Finset.univ.image pos, Lg pos col i)

open Classical in
/-- The colours of the robots at the point `z`. -/
noncomputable def colsG {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (z : P) :
    Finset (Fin 3) :=
  (Finset.univ.filter (fun j => pos j = z)).image col

open Classical in
theorem unawareLocal_eq {k : ℕ} (fr : Frame) (pos : Fin k → P) (col : Fin k → Fin 3)
    (i : Fin k) : unawareLocal fr pos col i = (fr.toLocal (pos i),
      (Finset.univ.image pos).image fr.toLocal,
      (Lg pos col i).image (fun q => (fr.toLocal q.1, q.2))) := by
  simp only [unawareLocal, Lg, Finset.image_image]
  rfl

open Classical in
theorem ruleStep_eq {k : ℕ} (act : Set (Fin k)) (fr : Fin k → Frame) (pos : Fin k → P)
    (col : Fin k → Fin 3) (hS : Form (Finset.univ.image pos)) :
    ruleStep alg2 act fr pos col =
      (fun i => if i ∈ act then (dec pos col i).2 else pos i,
       fun i => if i ∈ act then (dec pos col i).1 else col i) := by
  have key : ∀ i, alg2 (unawareLocal (fr i) pos col i)
      = ((dec pos col i).1, (fr i).toLocal (dec pos col i).2) := by
    intro i
    rw [unawareLocal_eq]
    exact alg2_map _ (toLocal_inj _) (toLocal_mid _) _ hS _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
  simp only [ruleStep, key, Frame.toGlobal_toLocal]

open Classical in
/-- One SSYNC round in global coordinates. -/
def Step {k : ℕ} (act : Set (Fin k)) (pos : Fin k → P) (col : Fin k → Fin 3)
    (pos' : Fin k → P) (col' : Fin k → Fin 3) : Prop :=
  ∀ j, pos' j = (if j ∈ act then (dec pos col j).2 else pos j) ∧
    col' j = (if j ∈ act then (dec pos col j).1 else col j)

theorem step_a {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P} {col col' : Fin k → Fin 3}
    (hs : Step act pos col pos' col') {j : Fin k} (ha : j ∈ act) :
    pos' j = (dec pos col j).2 ∧ col' j = (dec pos col j).1 := by
  have h := hs j
  rw [ite_eq_left ha, ite_eq_left ha] at h
  exact h

theorem step_n {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P} {col col' : Fin k → Fin 3}
    (hs : Step act pos col pos' col') {j : Fin k} (ha : j ∉ act) :
    pos' j = pos j ∧ col' j = col j := by
  have h := hs j
  rw [ite_eq_right ha, ite_eq_right ha] at h
  exact h

theorem colsAt_Lg {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (i : Fin k) {z : P}
    (hz : z ≠ pos i) : colsAt (Lg pos col i) z = colsG pos col z := by
  ext c
  simp only [colsAt, Lg, colsG, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ⟨⟨j, hj, rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨j, rfl, rfl⟩
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨pos j, col j, ⟨⟨j, hz, rfl, rfl⟩, rfl⟩, rfl⟩

theorem mem_colsG {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (z : P) (c : Fin 3) :
    c ∈ colsG pos col z ↔ ∃ j, pos j = z ∧ col j = c := by
  simp [colsG]

theorem colsG_single {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {z : P} {c : Fin 3} :
    colsG pos col z = {c} ↔ (∃ j, pos j = z) ∧ ∀ j, pos j = z → col j = c := by
  rw [Finset.eq_singleton_iff_unique_mem, mem_colsG]
  constructor
  · rintro ⟨⟨j, hj, -⟩, h⟩
    exact ⟨⟨j, hj⟩, fun l hl => h _ ((mem_colsG _ _ _ _).2 ⟨l, hl, rfl⟩)⟩
  · rintro ⟨⟨j, hj⟩, h⟩
    refine ⟨⟨j, hj, h j hj⟩, fun c' hc' => ?_⟩
    obtain ⟨l, hl, rfl⟩ := (mem_colsG _ _ _ _).1 hc'
    exact h l hl

open Classical in
theorem img_eq {k : ℕ} {pos : Fin k → P} (T : Finset P) (hin : ∀ i, pos i ∈ T)
    (hocc : ∀ z ∈ T, ∃ i, pos i = z) : Finset.univ.image pos = T := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact hin i
  · exact hocc z

theorem hAB : colA ≠ colB := by decide
theorem hAC : colA ≠ colC := by decide
theorem hBC : colB ≠ colC := by decide

theorem col_ne_B {c : Fin 3} (h : c ≠ colB) : c = colA ∨ c = colC := by
  revert c; unfold colA colB colC; decide

theorem col_ne_C {c : Fin 3} (h : c ≠ colC) : c = colA ∨ c = colB := by
  revert c; unfold colA colB colC; decide

theorem rule2_C {o q : P} {cq : Finset (Fin 3)} (h : colC ∈ cq) : rule2 o q cq = (colC, q) := by
  simp [rule2, h]

theorem rule2_A (o q : P) : rule2 o q {colA} = (colB, _root_.midpoint ℝ o q) := by
  simp [rule2, colA, colC]

theorem rule2_B (o q : P) : rule2 o q {colB} = (colC, o) := by
  simp [rule2, colA, colB, colC]

theorem rule3_A (a m : P) (cm : Finset (Fin 3)) :
    rule3 a m {colA} cm = if cm = {colB} then (colB, m) else (colA, a) := by
  have hne : ({colA} : Finset (Fin 3)) ≠ {colB} := by simp [colA, colB]
  unfold rule3
  by_cases h : cm = {colB} <;> simp [h, hne]

theorem rule3_BB (a m : P) : rule3 a m {colB} {colB} = (colC, a) := by
  simp [rule3]

theorem rule3_AC {a m : P} {cb : Finset (Fin 3)} (hn : (cb ∩ {colA, colC}).Nonempty)
    (hb : cb ≠ {colB}) : rule3 a m cb {colB} = (colB, m) := by
  simp [rule3, hn, hb]

open Classical in
theorem dec_two {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (hxy : x ≠ y)
    (himg : Finset.univ.image pos = {x, y}) {i : Fin k} (hi : pos i = x) :
    dec pos col i = rule2 x y (colsG pos col y) := by
  unfold dec
  rw [himg, hi, alg2_two hxy, colsAt_Lg _ _ _ (by rw [hi]; exact hxy.symm)]

open Classical in
theorem dec_mid {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (hxy : x ≠ y)
    (himg : Finset.univ.image pos = {x, _root_.midpoint ℝ x y, y}) {i : Fin k}
    (hi : pos i = _root_.midpoint ℝ x y) : dec pos col i = (colB, _root_.midpoint ℝ x y) := by
  unfold dec
  rw [himg, hi, alg2_mid hxy]

open Classical in
theorem dec_end {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (hxy : x ≠ y)
    (himg : Finset.univ.image pos = {x, _root_.midpoint ℝ x y, y}) {i : Fin k}
    (hi : pos i = x) : dec pos col i = rule3 x (_root_.midpoint ℝ x y) (colsG pos col y)
      (colsG pos col (_root_.midpoint ℝ x y)) := by
  unfold dec
  rw [himg, hi, alg2_end hxy, colsAt_Lg _ _ _ (by rw [hi]; exact hxy.symm),
    colsAt_Lg _ _ _ (by rw [hi]; exact mid_ne_left hxy)]

open Classical in
theorem dec_end' {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (hxy : x ≠ y)
    (himg : Finset.univ.image pos = {x, _root_.midpoint ℝ x y, y}) {i : Fin k}
    (hi : pos i = y) : dec pos col i = rule3 y (_root_.midpoint ℝ x y) (colsG pos col x)
      (colsG pos col (_root_.midpoint ℝ x y)) := by
  unfold dec
  rw [himg, three_swap, hi, alg2_end hxy.symm, _root_.midpoint_comm y x,
    colsAt_Lg _ _ _ (by rw [hi]; exact hxy), colsAt_Lg _ _ _ (by rw [hi]; exact mid_ne_right hxy)]

open Classical in
theorem dec_one {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {p : P}
    (himg : Finset.univ.image pos = {p}) {i : Fin k} (hi : pos i = p) :
    dec pos col i = (colA, p) := by
  unfold dec
  rw [himg, hi, alg2_other] <;> simp

/-! ### The phases of Fig. 4 -/

/-- Gathered. -/
def PG {k : ℕ} (pos : Fin k → P) : Prop := ∃ p, ∀ i, pos i = p

/-- `AA`: two locations, all colour A. -/
def P1 {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (x y : P) : Prop :=
  x ≠ y ∧ (∃ i, pos i = x) ∧ (∃ i, pos i = y) ∧ ∀ i, (pos i = x ∨ pos i = y) ∧ col i = colA

/-- `A(A|B)A`: a three-location form, endpoints A, midpoint A or B. -/
def P2 {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (x y : P) : Prop :=
  x ≠ y ∧ (∃ i, pos i = x) ∧ (∃ i, pos i = _root_.midpoint ℝ x y) ∧ (∃ i, pos i = y) ∧
    ∀ i, ((pos i = x ∨ pos i = y) ∧ col i = colA) ∨
      (pos i = _root_.midpoint ℝ x y ∧ col i ≠ colC)

/-- `B(A+C)`: two locations, `x` all B, `y` colours A or C. -/
def P3 {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (x y : P) : Prop :=
  x ≠ y ∧ (∃ i, pos i = x) ∧ (∃ i, pos i = y) ∧
    ∀ i, (pos i = x ∧ col i = colB) ∨ (pos i = y ∧ col i ≠ colB)

/-- `BB(A+C)`: a three-location form, `x` and the midpoint all B, `y` colours A or C. -/
def P4 {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (x y : P) : Prop :=
  x ≠ y ∧ (∃ i, pos i = x) ∧ (∃ i, pos i = _root_.midpoint ℝ x y) ∧ (∃ i, pos i = y) ∧
    ∀ i, ((pos i = x ∨ pos i = _root_.midpoint ℝ x y) ∧ col i = colB) ∨
      (pos i = y ∧ col i ≠ colB)

/-- The invariant: gathered or one of the phases. -/
def Inv {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) : Prop :=
  PG pos ∨ ∃ x y, P1 pos col x y ∨ P2 pos col x y ∨ P3 pos col x y ∨ P4 pos col x y

open Classical in
theorem img2 {k : ℕ} {pos : Fin k → P} {x y : P} (h1 : ∃ i, pos i = x) (h2 : ∃ i, pos i = y)
    (h : ∀ i, pos i = x ∨ pos i = y) : Finset.univ.image pos = {x, y} := by
  refine img_eq _ (fun i => ?_) (fun z hz => ?_)
  · rcases h i with h | h <;> simp [h]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [h1, h2]

open Classical in
theorem img3 {k : ℕ} {pos : Fin k → P} {x m y : P} (h1 : ∃ i, pos i = x) (h2 : ∃ i, pos i = m)
    (h3 : ∃ i, pos i = y) (h : ∀ i, pos i = x ∨ pos i = m ∨ pos i = y) :
    Finset.univ.image pos = {x, m, y} := by
  refine img_eq _ (fun i => ?_) (fun z hz => ?_)
  · rcases h i with h | h | h <;> simp [h]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [h1, h2, h3]

open Classical in
theorem P1_img {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P}
    (h : P1 pos col x y) : Finset.univ.image pos = {x, y} :=
  img2 h.2.1 h.2.2.1 (fun i => (h.2.2.2 i).1)

open Classical in
theorem P2_img {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P}
    (h : P2 pos col x y) : Finset.univ.image pos = {x, _root_.midpoint ℝ x y, y} := by
  obtain ⟨-, h1, h2, h3, h⟩ := h
  refine img3 h1 h2 h3 (fun i => ?_)
  rcases h i with ⟨h | h, -⟩ | ⟨h, -⟩ <;> simp [h]

open Classical in
theorem P3_img {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P}
    (h : P3 pos col x y) : Finset.univ.image pos = {x, y} := by
  obtain ⟨-, h1, h2, h⟩ := h
  refine img2 h1 h2 (fun i => ?_)
  rcases h i with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

open Classical in
theorem P4_img {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P}
    (h : P4 pos col x y) : Finset.univ.image pos = {x, _root_.midpoint ℝ x y, y} := by
  obtain ⟨-, h1, h2, h3, h⟩ := h
  refine img3 h1 h2 h3 (fun i => ?_)
  rcases h i with ⟨h | h, -⟩ | ⟨h, -⟩ <;> simp [h]

open Classical in
theorem Inv_form {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} (h : Inv pos col) :
    Form (Finset.univ.image pos) := by
  rcases h with ⟨p, hp⟩ | ⟨x, y, h | h | h | h⟩
  · left
    calc (Finset.univ.image pos).card ≤ ({p} : Finset P).card :=
          Finset.card_le_card (fun z hz => by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
            simp [hp i])
      _ ≤ 2 := by simp
  · left; rw [P1_img h]; exact (Finset.card_insert_le _ _).trans (by simp)
  · right; exact ⟨x, y, h.1, P2_img h⟩
  · left; rw [P3_img h]; exact (Finset.card_insert_le _ _).trans (by simp)
  · right; exact ⟨x, y, h.1, P4_img h⟩

theorem colsG_of {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {z : P} {c : Fin 3}
    (hocc : ∃ j, pos j = z) (h : ∀ j, pos j = z → col j = c) : colsG pos col z = {c} :=
  colsG_single.2 ⟨hocc, h⟩

/-! ### The decisions in each phase -/

theorem dP1 {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (h : P1 pos col x y)
    (j : Fin k) : dec pos col j = (colB, _root_.midpoint ℝ x y) := by
  have himg := P1_img h
  obtain ⟨hxy, h1, h2, hall⟩ := h
  rcases (hall j).1 with hj | hj
  · rw [dec_two hxy himg hj, colsG_of h2 (fun l _ => (hall l).2), rule2_A]
  · rw [dec_two hxy.symm (by rw [himg, Finset.pair_comm]) hj,
      colsG_of h1 (fun l _ => (hall l).2), rule2_A, _root_.midpoint_comm]

theorem dP2_mid {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (h : P2 pos col x y)
    {j : Fin k} (hj : pos j = _root_.midpoint ℝ x y) :
    dec pos col j = (colB, _root_.midpoint ℝ x y) :=
  dec_mid h.1 (P2_img h) hj

open Classical in
theorem dP2_end {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (h : P2 pos col x y)
    {j : Fin k} (hj : pos j = x ∨ pos j = y) :
    dec pos col j = if (∀ l, pos l = _root_.midpoint ℝ x y → col l = colB)
      then (colB, _root_.midpoint ℝ x y) else (colA, pos j) := by
  have himg := P2_img h
  obtain ⟨hxy, h1, hm, h3, hall⟩ := h
  have hcA : ∀ z, z ≠ _root_.midpoint ℝ x y → (∃ i, pos i = z) → colsG pos col z = {colA} :=
    fun z hz hocc => colsG_of hocc (fun l hl => by
      rcases hall l with ⟨-, hc⟩ | ⟨hl', -⟩
      · exact hc
      · exact absurd (hl.symm.trans hl') hz)
  have hcm : colsG pos col (_root_.midpoint ℝ x y) = {colB} ↔
      ∀ l, pos l = _root_.midpoint ℝ x y → col l = colB :=
    ⟨fun e => (colsG_single.1 e).2, fun e => colsG_of hm e⟩
  rcases hj with hj | hj
  · rw [dec_end hxy himg hj, hcA y (mid_ne_right hxy).symm h3, rule3_A, hj]
    by_cases e : ∀ l, pos l = _root_.midpoint ℝ x y → col l = colB
    · rw [ite_eq_left e, ite_eq_left (hcm.2 e)]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e (hcm.1 e'))]
  · rw [dec_end' hxy himg hj, hcA x (mid_ne_left hxy).symm h1, rule3_A, hj]
    by_cases e : ∀ l, pos l = _root_.midpoint ℝ x y → col l = colB
    · rw [ite_eq_left e, ite_eq_left (hcm.2 e)]
    · rw [ite_eq_right e, ite_eq_right (fun e' => e (hcm.1 e'))]

open Classical in
theorem dP3_x {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (h : P3 pos col x y)
    {j : Fin k} (hj : pos j = x) :
    dec pos col j = if (∃ l, pos l = y ∧ col l = colC) then (colC, y)
      else (colB, _root_.midpoint ℝ x y) := by
  have himg := P3_img h
  obtain ⟨hxy, h1, h2, hall⟩ := h
  rw [dec_two hxy himg hj]
  by_cases hC : ∃ l, pos l = y ∧ col l = colC
  · rw [ite_eq_left hC, rule2_C ((mem_colsG _ _ _ _).2 hC)]
  · rw [ite_eq_right hC, colsG_of h2 (fun l hl => ?_), rule2_A]
    rcases hall l with ⟨hl', -⟩ | ⟨-, hc⟩
    · exact absurd (hl'.symm.trans hl) hxy
    · rcases col_ne_B hc with e | e
      · exact e
      · exact absurd ⟨l, hl, e⟩ hC

theorem dP3_y {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (h : P3 pos col x y)
    {j : Fin k} (hj : pos j = y) : dec pos col j = (colC, y) := by
  have himg := P3_img h
  obtain ⟨hxy, h1, h2, hall⟩ := h
  rw [dec_two hxy.symm (by rw [himg, Finset.pair_comm]) hj, colsG_of h1 (fun l hl => ?_),
    rule2_B]
  rcases hall l with ⟨-, hc⟩ | ⟨hl', -⟩
  · exact hc
  · exact absurd (hl.symm.trans hl') hxy

theorem dP4 {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (h : P4 pos col x y)
    (j : Fin k) : (pos j ≠ y → dec pos col j = (colB, _root_.midpoint ℝ x y)) ∧
      (pos j = y → dec pos col j = (colC, y)) := by
  have himg := P4_img h
  obtain ⟨hxy, h1, hm, h3, hall⟩ := h
  have hcB : ∀ z, z ≠ y → (∃ i, pos i = z) → colsG pos col z = {colB} :=
    fun z hz hocc => colsG_of hocc (fun l hl => by
      rcases hall l with ⟨-, hc⟩ | ⟨hl', -⟩
      · exact hc
      · exact absurd (hl.symm.trans hl') hz)
  have hmB := hcB _ (mid_ne_right hxy) hm
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · rcases hall j with ⟨hj' | hj', -⟩ | ⟨hj', -⟩
    · rw [dec_end hxy himg hj', hmB]
      obtain ⟨i3, hi3⟩ := h3
      have hc3 : col i3 ≠ colB := by
        rcases hall i3 with ⟨hi | hi, -⟩ | ⟨-, hc⟩
        · exact absurd (hi.symm.trans hi3) hxy
        · exact absurd (hi.symm.trans hi3) (mid_ne_right hxy)
        · exact hc
      have hmem : col i3 ∈ colsG pos col y := (mem_colsG _ _ _ _).2 ⟨i3, hi3, rfl⟩
      refine rule3_AC ⟨col i3, Finset.mem_inter.2 ⟨hmem, ?_⟩⟩ (fun e => ?_)
      · rcases col_ne_B hc3 with e | e <;> simp [e]
      · rw [e, Finset.mem_singleton] at hmem; exact hc3 hmem
    · exact dec_mid hxy himg hj'
    · exact absurd hj' hj
  · rw [dec_end' hxy himg hj, hmB, hcB x hxy h1, rule3_BB]

/-! ### The invariant is preserved -/

theorem N_ABA {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (hxy : x ≠ y)
    (h : ∀ j, ((pos j = x ∨ pos j = y) ∧ col j = colA) ∨
      (pos j = _root_.midpoint ℝ x y ∧ col j = colB)) : Inv pos col := by
  have hmx := mid_ne_left hxy
  have hmy := mid_ne_right hxy
  by_cases ex : ∃ i, pos i = x <;> by_cases ey : ∃ i, pos i = y <;>
    by_cases em : ∃ i, pos i = _root_.midpoint ℝ x y
  · exact Or.inr ⟨x, y, Or.inr (Or.inl ⟨hxy, ex, em, ey, fun j =>
      (h j).imp id (fun h' => ⟨h'.1, by rw [h'.2]; exact hBC⟩)⟩)⟩
  · refine Or.inr ⟨x, y, Or.inl ⟨hxy, ex, ey, fun j => ?_⟩⟩
    rcases h j with h' | h'
    · exact h'
    · exact absurd ⟨j, h'.1⟩ em
  · refine Or.inr ⟨_, x, Or.inr (Or.inr (Or.inl ⟨hmx, em, ex, fun j => ?_⟩))⟩
    rcases h j with ⟨hj | hj, hc⟩ | ⟨hj, hc⟩
    · exact Or.inr ⟨hj, by rw [hc]; exact hAB⟩
    · exact absurd ⟨j, hj⟩ ey
    · exact Or.inl ⟨hj, hc⟩
  · refine Or.inl ⟨x, fun j => ?_⟩
    rcases h j with ⟨hj | hj, -⟩ | ⟨hj, -⟩
    · exact hj
    · exact absurd ⟨j, hj⟩ ey
    · exact absurd ⟨j, hj⟩ em
  · refine Or.inr ⟨_, y, Or.inr (Or.inr (Or.inl ⟨hmy, em, ey, fun j => ?_⟩))⟩
    rcases h j with ⟨hj | hj, hc⟩ | ⟨hj, hc⟩
    · exact absurd ⟨j, hj⟩ ex
    · exact Or.inr ⟨hj, by rw [hc]; exact hAB⟩
    · exact Or.inl ⟨hj, hc⟩
  · refine Or.inl ⟨y, fun j => ?_⟩
    rcases h j with ⟨hj | hj, -⟩ | ⟨hj, -⟩
    · exact absurd ⟨j, hj⟩ ex
    · exact hj
    · exact absurd ⟨j, hj⟩ em
  · refine Or.inl ⟨_root_.midpoint ℝ x y, fun j => ?_⟩
    rcases h j with ⟨hj | hj, -⟩ | ⟨hj, -⟩
    · exact absurd ⟨j, hj⟩ ex
    · exact absurd ⟨j, hj⟩ ey
    · exact hj
  · refine Or.inl ⟨x, fun j => ?_⟩
    rcases h j with ⟨hj | hj, -⟩ | ⟨hj, -⟩
    · exact hj
    · exact absurd ⟨j, hj⟩ ey
    · exact absurd ⟨j, hj⟩ em

theorem N4 {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (hxy : x ≠ y)
    (hy : ∃ i, pos i = y)
    (h : ∀ j, ((pos j = x ∨ pos j = _root_.midpoint ℝ x y) ∧ col j = colB) ∨
      (pos j = y ∧ col j ≠ colB)) :
    P4 pos col x y ∨ P3 pos col (_root_.midpoint ℝ x y) y ∨ P3 pos col x y ∨
      ∀ j, pos j = y := by
  by_cases ex : ∃ i, pos i = x <;> by_cases em : ∃ i, pos i = _root_.midpoint ℝ x y
  · exact Or.inl ⟨hxy, ex, em, hy, h⟩
  · refine Or.inr (Or.inr (Or.inl ⟨hxy, ex, hy, fun j => ?_⟩))
    rcases h j with ⟨hj | hj, hc⟩ | h'
    · exact Or.inl ⟨hj, hc⟩
    · exact absurd ⟨j, hj⟩ em
    · exact Or.inr h'
  · refine Or.inr (Or.inl ⟨mid_ne_right hxy, em, hy, fun j => ?_⟩)
    rcases h j with ⟨hj | hj, hc⟩ | h'
    · exact absurd ⟨j, hj⟩ ex
    · exact Or.inl ⟨hj, hc⟩
    · exact Or.inr h'
  · refine Or.inr (Or.inr (Or.inr fun j => ?_))
    rcases h j with ⟨hj | hj, -⟩ | h'
    · exact absurd ⟨j, hj⟩ ex
    · exact absurd ⟨j, hj⟩ em
    · exact h'.1

theorem N4_inv {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (hxy : x ≠ y)
    (hy : ∃ i, pos i = y)
    (h : ∀ j, ((pos j = x ∨ pos j = _root_.midpoint ℝ x y) ∧ col j = colB) ∨
      (pos j = y ∧ col j ≠ colB)) : Inv pos col := by
  rcases N4 hxy hy h with h' | h' | h' | h'
  · exact Or.inr ⟨x, y, Or.inr (Or.inr (Or.inr h'))⟩
  · exact Or.inr ⟨_, y, Or.inr (Or.inr (Or.inl h'))⟩
  · exact Or.inr ⟨x, y, Or.inr (Or.inr (Or.inl h'))⟩
  · exact Or.inl ⟨y, h'⟩

/-- In the phases `B(A+C)` and `BB(A+C)` the decision of a robot: the robots at `y` turn C and
stay; the others go to `y` with colour C or to the midpoint with colour B. -/
theorem dec_BBAC {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P}
    (h : P3 pos col x y ∨ P4 pos col x y) (j : Fin k) :
    (pos j = y → dec pos col j = (colC, y)) ∧ (pos j ≠ y →
      dec pos col j = (colC, y) ∨ dec pos col j = (colB, _root_.midpoint ℝ x y)) := by
  rcases h with h | h
  · refine ⟨dP3_y h, fun hj => ?_⟩
    rcases h.2.2.2 j with ⟨hj', -⟩ | ⟨hj', -⟩
    · rw [dP3_x h hj']
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact absurd hj' hj
  · exact ⟨(dP4 h j).2, fun hj => Or.inr ((dP4 h j).1 hj)⟩

theorem all_BBAC {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P}
    (h : P3 pos col x y ∨ P4 pos col x y) (j : Fin k) :
    ((pos j = x ∨ pos j = _root_.midpoint ℝ x y) ∧ col j = colB) ∨
      (pos j = y ∧ col j ≠ colB) := by
  rcases h with h | h
  · rcases h.2.2.2 j with h' | h'
    · exact Or.inl ⟨Or.inl h'.1, h'.2⟩
    · exact Or.inr h'
  · exact h.2.2.2.2 j

/-- In the phases `B(A+C)` and `BB(A+C)` the next configuration is again of the shape
`BB(A+C)` (possibly with empty locations), and `y` stays occupied. -/
theorem next_BBAC {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P} {col col' : Fin k → Fin 3}
    {x y : P} (h : P3 pos col x y ∨ P4 pos col x y) (hs : Step act pos col pos' col') :
    (∃ i, pos' i = y) ∧ ∀ j, ((pos' j = x ∨ pos' j = _root_.midpoint ℝ x y) ∧ col' j = colB) ∨
      (pos' j = y ∧ col' j ≠ colB) := by
  have hd := dec_BBAC h
  have hy : ∃ i, pos i = y := by rcases h with h | h; exacts [h.2.2.1, h.2.2.2.1]
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨i, hi⟩ := hy
    refine ⟨i, ?_⟩
    by_cases ha : i ∈ act
    · rw [(step_a hs ha).1, (hd i).1 hi]
    · rw [(step_n hs ha).1, hi]
  · by_cases ha : j ∈ act
    · obtain ⟨hp, hc⟩ := step_a hs ha
      by_cases hj : pos j = y
      · rw [(hd j).1 hj] at hp hc
        exact Or.inr ⟨hp, by rw [hc]; exact hBC.symm⟩
      · rcases (hd j).2 hj with e | e <;> rw [e] at hp hc
        · exact Or.inr ⟨hp, by rw [hc]; exact hBC.symm⟩
        · exact Or.inl ⟨Or.inr hp, hc⟩
    · obtain ⟨hp, hc⟩ := step_n hs ha
      rw [hp, hc]; exact all_BBAC h j

theorem step_PG {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P} {col col' : Fin k → Fin 3}
    {p : P} (hp : ∀ i, pos i = p) (hs : Step act pos col pos' col') : ∀ i, pos' i = p := by
  intro i
  by_cases ha : i ∈ act
  · rw [(step_a hs ha).1, dec_one (img_eq {p} (fun j => by simp [hp j])
      (fun z hz => ⟨i, by rw [Finset.mem_singleton.1 hz]; exact hp i⟩)) (hp i)]
  · rw [(step_n hs ha).1, hp i]

theorem Inv_step {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P} {col col' : Fin k → Fin 3}
    (hI : Inv pos col) (hs : Step act pos col pos' col') : Inv pos' col' := by
  rcases hI with ⟨p, hp⟩ | ⟨x, y, h | h | h | h⟩
  · exact Or.inl ⟨p, step_PG hp hs⟩
  · refine N_ABA h.1 (fun j => ?_)
    by_cases ha : j ∈ act
    · obtain ⟨hp, hc⟩ := step_a hs ha
      rw [dP1 h j] at hp hc
      exact Or.inr ⟨hp, hc⟩
    · obtain ⟨hp, hc⟩ := step_n hs ha
      rw [hp, hc]; exact Or.inl (h.2.2.2 j)
  · by_cases hmB : ∀ l, pos l = _root_.midpoint ℝ x y → col l = colB
    · refine N_ABA h.1 (fun j => ?_)
      rcases h.2.2.2.2 j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩
      · by_cases ha : j ∈ act
        · obtain ⟨hp, hc⟩ := step_a hs ha
          rw [dP2_end h hj, ite_eq_left hmB] at hp hc
          exact Or.inr ⟨hp, hc⟩
        · obtain ⟨hp, hc⟩ := step_n hs ha
          rw [hp, hc]; exact Or.inl ⟨hj, hcj⟩
      · by_cases ha : j ∈ act
        · obtain ⟨hp, hc⟩ := step_a hs ha
          rw [dP2_mid h hj] at hp hc
          exact Or.inr ⟨hp, hc⟩
        · obtain ⟨hp, hc⟩ := step_n hs ha
          rw [hp, hc]; exact Or.inr ⟨hj, hmB j hj⟩
    · have hpos : ∀ j, pos' j = pos j := by
        intro j
        by_cases ha : j ∈ act
        · rw [(step_a hs ha).1]
          rcases h.2.2.2.2 j with ⟨hj, -⟩ | ⟨hj, -⟩
          · rw [dP2_end h hj, ite_eq_right hmB]
          · rw [dP2_mid h hj, hj]
        · exact (step_n hs ha).1
      obtain ⟨hxy, ⟨i1, h1⟩, ⟨i2, h2⟩, ⟨i3, h3⟩, hall⟩ := h
      have h' : P2 pos col x y := ⟨hxy, ⟨i1, h1⟩, ⟨i2, h2⟩, ⟨i3, h3⟩, hall⟩
      refine Or.inr ⟨x, y, Or.inr (Or.inl ⟨hxy, ⟨i1, by rw [hpos, h1]⟩, ⟨i2, by rw [hpos, h2]⟩,
        ⟨i3, by rw [hpos, h3]⟩, fun j => ?_⟩)⟩
      rw [hpos]
      rcases hall j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩
      · by_cases ha : j ∈ act
        · obtain ⟨-, hc⟩ := step_a hs ha
          rw [dP2_end h' hj, ite_eq_right hmB] at hc
          exact Or.inl ⟨hj, hc⟩
        · exact Or.inl ⟨hj, by rw [(step_n hs ha).2]; exact hcj⟩
      · by_cases ha : j ∈ act
        · obtain ⟨-, hc⟩ := step_a hs ha
          rw [dP2_mid h' hj] at hc
          exact Or.inr ⟨hj, by rw [hc]; exact hBC⟩
        · exact Or.inr ⟨hj, by rw [(step_n hs ha).2]; exact hcj⟩
  · obtain ⟨hy, hall⟩ := next_BBAC (Or.inl h) hs
    exact N4_inv h.1 hy hall
  · obtain ⟨hy, hall⟩ := next_BBAC (Or.inr h) hs
    exact N4_inv h.1 hy hall

/-! ### The potential -/

/-- The colour score: A = 2, B = 1, C = 0 (colours only go down along a run, Fig. 4). -/
def sc (c : Fin 3) : ℕ := 2 - c.val

/-- The colour weight of a configuration. -/
def W {k : ℕ} (col : Fin k → Fin 3) : ℕ := ∑ j, sc (col j)

/-- A robot of colour B such that the midpoint of it and some robot of colour C carries a robot
of colour B: in `BB(A+C)` exactly the robots at the far endpoint `x`. -/
def far {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (i : Fin k) : Prop :=
  col i = colB ∧ ∃ j l, col j = colB ∧ col l = colC ∧ pos j = _root_.midpoint ℝ (pos i) (pos l)

open Classical in
/-- The number of far robots. -/
noncomputable def F {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) : ℕ :=
  (Finset.univ.filter (far pos col)).card

/-- The potential: colour weight first, then the far robots. -/
noncomputable def mu (k : ℕ) (pos : Fin k → P) (col : Fin k → Fin 3) : ℕ :=
  (k + 1) * W col + F pos col

theorem sc_C_le (c : Fin 3) : sc colC ≤ sc c := by
  unfold sc colC; simp

theorem sc_B_le {c : Fin 3} (h : c ≠ colC) : sc colB ≤ sc c := by
  rcases col_ne_C h with rfl | rfl <;> decide

theorem sc_BA : sc colB ≤ sc colA := by decide

theorem sc_lt {a b : Fin 3} (h : sc a ≤ sc b) (hne : a ≠ b) : sc a < sc b := by
  refine lt_of_le_of_ne h (fun e => hne (Fin.ext ?_))
  unfold sc at e
  have := a.isLt
  have := b.isLt
  omega

open Classical in
theorem F_le {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) : F pos col ≤ k := by
  unfold F
  calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

theorem mu_lt_W {k : ℕ} {pos pos' : Fin k → P} {col col' : Fin k → Fin 3}
    (hm : ∀ j, sc (col' j) ≤ sc (col j)) (hch : ∃ j, col' j ≠ col j) :
    mu k pos' col' < mu k pos col := by
  obtain ⟨j, hj⟩ := hch
  have hW : W col' < W col :=
    Finset.sum_lt_sum (fun j _ => hm j) ⟨j, Finset.mem_univ _, sc_lt (hm j) hj⟩
  have hF := F_le pos' col'
  have h2 := Nat.mul_le_mul_left (k + 1) (show W col' + 1 ≤ W col from hW)
  rw [Nat.mul_add, Nat.mul_one] at h2
  unfold mu
  generalize (k + 1) * W col' = a at *
  generalize (k + 1) * W col = b at *
  omega

theorem mono_of_step {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P}
    {col col' : Fin k → Fin 3} (hm : ∀ j, sc (dec pos col j).1 ≤ sc (col j))
    (hs : Step act pos col pos' col') : ∀ j, sc (col' j) ≤ sc (col j) := by
  intro j
  by_cases ha : j ∈ act
  · rw [(step_a hs ha).2]; exact hm j
  · rw [(step_n hs ha).2]

theorem prog_generic {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P}
    {col col' : Fin k → Fin 3} {j0 : Fin k} (hm : ∀ j, sc (dec pos col j).1 ≤ sc (col j))
    (hst : ∀ j, (dec pos col j).1 = col j → (dec pos col j).2 = pos j)
    (hp : (dec pos col j0).1 ≠ col j0) (hs : Step act pos col pos' col') :
    (j0 ∈ act → mu k pos' col' < mu k pos col) ∧
      ((pos' = pos ∧ col' = col) ∨ mu k pos' col' < mu k pos col) := by
  have hm' := mono_of_step hm hs
  by_cases hch : ∃ j, col' j ≠ col j
  · have := mu_lt_W (pos := pos) (pos' := pos') hm' hch
    exact ⟨fun _ => this, Or.inr this⟩
  · push Not at hch
    refine ⟨fun ha => absurd ((step_a hs ha).2.symm.trans (hch j0)) hp,
      Or.inl ⟨funext fun j => ?_, funext hch⟩⟩
    by_cases ha : j ∈ act
    · obtain ⟨h1, h2⟩ := step_a hs ha
      rw [h1]; exact hst j (h2.symm.trans (hch j))
    · exact (step_n hs ha).1

theorem prog_P2a {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P}
    {col col' : Fin k → Fin 3} {x y : P} {j0 : Fin k} (h : P2 pos col x y)
    (hj0 : pos j0 = _root_.midpoint ℝ x y) (hA : col j0 = colA)
    (hs : Step act pos col pos' col') :
    (j0 ∈ act → mu k pos' col' < mu k pos col) ∧
      ((pos' = pos ∧ col' = col) ∨ mu k pos' col' < mu k pos col) := by
  have hmB : ¬ ∀ l, pos l = _root_.midpoint ℝ x y → col l = colB :=
    fun e => hAB (hA.symm.trans (e j0 hj0))
  refine prog_generic (fun j => ?_) (fun j => ?_) ?_ hs
  · rcases h.2.2.2.2 j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩
    · rw [dP2_end h hj, ite_eq_right hmB, hcj]
    · rw [dP2_mid h hj]; exact sc_B_le hcj
  · rcases h.2.2.2.2 j with ⟨hj, -⟩ | ⟨hj, -⟩
    · rw [dP2_end h hj, ite_eq_right hmB]; intro _; rfl
    · rw [dP2_mid h hj]; intro _; exact hj.symm
  · rw [dP2_mid h hj0, hA]; exact hAB.symm

theorem prog_P2b {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P}
    {col col' : Fin k → Fin 3} {x y : P} {j0 : Fin k} (h : P2 pos col x y)
    (hmB : ∀ l, pos l = _root_.midpoint ℝ x y → col l = colB) (hj0 : pos j0 = x)
    (hs : Step act pos col pos' col') :
    (j0 ∈ act → mu k pos' col' < mu k pos col) ∧
      ((pos' = pos ∧ col' = col) ∨ mu k pos' col' < mu k pos col) := by
  have hA0 : col j0 = colA := by
    rcases h.2.2.2.2 j0 with ⟨-, hc⟩ | ⟨hj, -⟩
    · exact hc
    · exact absurd (hj0.symm.trans hj) (mid_ne_left h.1).symm
  refine prog_generic (fun j => ?_) (fun j => ?_) ?_ hs
  · rcases h.2.2.2.2 j with ⟨hj, hcj⟩ | ⟨hj, hcj⟩
    · rw [dP2_end h hj, ite_eq_left hmB, hcj]; exact sc_BA
    · rw [dP2_mid h hj, hmB j hj]
  · rcases h.2.2.2.2 j with ⟨hj, hcj⟩ | ⟨hj, -⟩
    · rw [dP2_end h hj, ite_eq_left hmB, hcj]; intro e; exact absurd e hAB.symm
    · rw [dP2_mid h hj]; intro _; exact hj.symm
  · rw [dP2_end h (Or.inl hj0), ite_eq_left hmB, hA0]; exact hAB.symm

theorem prog_P3C {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P}
    {col col' : Fin k → Fin 3} {x y : P} {j0 : Fin k} (h : P3 pos col x y)
    (hC : ∃ l, pos l = y ∧ col l = colC) (hj0 : pos j0 = x)
    (hs : Step act pos col pos' col') :
    (j0 ∈ act → mu k pos' col' < mu k pos col) ∧
      ((pos' = pos ∧ col' = col) ∨ mu k pos' col' < mu k pos col) := by
  have hB0 : col j0 = colB := by
    rcases h.2.2.2 j0 with ⟨-, hc⟩ | ⟨hj, -⟩
    · exact hc
    · exact absurd (hj0.symm.trans hj) h.1
  refine prog_generic (fun j => ?_) (fun j => ?_) ?_ hs
  · rcases h.2.2.2 j with ⟨hj, -⟩ | ⟨hj, -⟩
    · rw [dP3_x h hj, ite_eq_left hC]; exact sc_C_le _
    · rw [dP3_y h hj]; exact sc_C_le _
  · rcases h.2.2.2 j with ⟨hj, hcj⟩ | ⟨hj, -⟩
    · rw [dP3_x h hj, ite_eq_left hC, hcj]; intro e; exact absurd e hBC.symm
    · rw [dP3_y h hj]; intro _; exact hj.symm
  · rw [dP3_x h hj0, ite_eq_left hC, hB0]; exact hBC.symm

theorem far_imp {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (hxy : x ≠ y)
    (hB : ∀ j, col j = colB → pos j = x ∨ pos j = _root_.midpoint ℝ x y)
    (hC : ∀ l, col l = colC → pos l = y) {i : Fin k} (hf : far pos col i) : pos i = x := by
  obtain ⟨hiB, j, l, hjB, hlC, hj⟩ := hf
  rw [hC l hlC] at hj
  rcases hB i hiB with h | h
  · exact h
  · exfalso
    rw [h] at hj
    rcases hB j hjB with h' | h' <;> rw [h'] at hj
    · exact midmid_ne hxy hj.symm
    · exact mid_ne_left (mid_ne_right hxy) hj.symm

open Classical in
theorem F_P4 {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} {x y : P} (h : P4 pos col x y)
    (hC : ∃ l, col l = colC) :
    F pos col = (Finset.univ.filter (fun i => pos i = x)).card := by
  obtain ⟨hxy, -, ⟨im, him⟩, -, hall⟩ := h
  have hB : ∀ j, col j = colB → pos j = x ∨ pos j = _root_.midpoint ℝ x y := fun j hj => by
    rcases hall j with ⟨h', -⟩ | ⟨-, h'⟩
    · exact h'
    · exact absurd hj h'
  have hCy : ∀ l, col l = colC → pos l = y := fun l hl => by
    rcases hall l with ⟨-, h'⟩ | ⟨h', -⟩
    · exact absurd (h'.symm.trans hl) hBC
    · exact h'
  unfold F
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact far_imp hxy hB hCy
  · intro hi
    obtain ⟨l, hl⟩ := hC
    have hiB : col i = colB := by
      rcases hall i with ⟨-, h'⟩ | ⟨h', -⟩
      · exact h'
      · exact absurd (hi.symm.trans h') hxy
    have hmB : col im = colB := by
      rcases hall im with ⟨-, h'⟩ | ⟨h', -⟩
      · exact h'
      · exact absurd (him.symm.trans h') (mid_ne_right hxy)
    exact ⟨hiB, im, l, hmB, hl, by rw [him, hi, hCy l hl]⟩

open Classical in
theorem F_zero {k : ℕ} {pos : Fin k → P} {col : Fin k → Fin 3} (h : ∀ j, col j ≠ colC) :
    F pos col = 0 := by
  unfold F
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨-, j, l, -, hl, -⟩
  exact h l hl

open Classical in
theorem prog_P4C {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P}
    {col col' : Fin k → Fin 3} {x y : P} {j0 : Fin k} (h : P4 pos col x y)
    (hC : ∃ l, col l = colC) (hj0 : pos j0 = x)
    (hs : Step act pos col pos' col') :
    (j0 ∈ act → mu k pos' col' < mu k pos col) ∧
      ((pos' = pos ∧ col' = col) ∨ mu k pos' col' < mu k pos col) := by
  have hxy := h.1
  have hall := h.2.2.2.2
  have hcB : ∀ j, pos j ≠ y → col j = colB := fun j hj => by
    rcases hall j with ⟨-, h'⟩ | ⟨h', -⟩
    · exact h'
    · exact absurd h' hj
  have hm : ∀ j, sc (dec pos col j).1 ≤ sc (col j) := by
    intro j
    by_cases hj : pos j = y
    · rw [(dP4 h j).2 hj]; exact sc_C_le _
    · rw [(dP4 h j).1 hj, hcB j hj]
  have hm' := mono_of_step hm hs
  by_cases hch : ∃ j, col' j ≠ col j
  · have := mu_lt_W (pos := pos) (pos' := pos') hm' hch
    exact ⟨fun _ => this, Or.inr this⟩
  push Not at hch
  have hcol : col' = col := funext hch
  subst hcol
  have hpx : ∀ j, pos' j = x → pos j = x := by
    intro j hj
    by_cases ha : j ∈ act
    · exfalso
      rw [(step_a hs ha).1] at hj
      by_cases hy : pos j = y
      · rw [(dP4 h j).2 hy] at hj; exact hxy hj.symm
      · rw [(dP4 h j).1 hy] at hj; exact mid_ne_left hxy hj
    · rw [(step_n hs ha).1] at hj; exact hj
  have hB' : ∀ j, col' j = colB → pos' j = x ∨ pos' j = _root_.midpoint ℝ x y := by
    intro j hjB
    have hy : pos j ≠ y := by
      intro hy
      rcases hall j with ⟨h', -⟩ | ⟨-, h'⟩
      · rcases h' with h' | h'
        · exact hxy (h'.symm.trans hy)
        · exact mid_ne_right hxy (h'.symm.trans hy)
      · exact h' hjB
    by_cases ha : j ∈ act
    · rw [(step_a hs ha).1, (dP4 h j).1 hy]; exact Or.inr rfl
    · rw [(step_n hs ha).1]
      rcases hall j with ⟨h', -⟩ | ⟨h', -⟩
      · exact h'
      · exact absurd h' hy
  have hC' : ∀ l, col' l = colC → pos' l = y := by
    intro l hl
    have hy : pos l = y := by
      rcases hall l with ⟨-, h'⟩ | ⟨h', -⟩
      · exact absurd (h'.symm.trans hl) hBC
      · exact h'
    by_cases ha : l ∈ act
    · rw [(step_a hs ha).1, (dP4 h l).2 hy]
    · rw [(step_n hs ha).1, hy]
  have hF := F_P4 h hC
  have hF' : F pos' col' ≤ (Finset.univ.filter (fun i => pos' i = x)).card := by
    unfold F
    apply Finset.card_le_card
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact far_imp hxy hB' hC'
  have strict : ∀ j1, j1 ∈ act → pos j1 = x → mu k pos' col' < mu k pos col' := by
    intro j1 ha hj1
    have hlt : (Finset.univ.filter (fun i => pos' i = x)).card
        < (Finset.univ.filter (fun i => pos i = x)).card := by
      refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsup => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hpx i hi
      · have := hsup (by simp [hj1] : j1 ∈ Finset.univ.filter (fun i => pos i = x))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        rw [(step_a hs ha).1, (dP4 h j1).1 (by rw [hj1]; exact hxy)] at this
        exact mid_ne_left hxy this
    have : F pos' col' < F pos col' := by rw [hF]; exact lt_of_le_of_lt hF' hlt
    unfold mu
    exact Nat.add_lt_add_left this _
  refine ⟨fun ha => strict j0 ha hj0, ?_⟩
  by_cases hx : ∃ j1, j1 ∈ act ∧ pos j1 = x
  · obtain ⟨j1, ha, hj1⟩ := hx
    exact Or.inr (strict j1 ha hj1)
  · push Not at hx
    refine Or.inl ⟨funext fun j => ?_, rfl⟩
    by_cases ha : j ∈ act
    · rw [(step_a hs ha).1]
      by_cases hy : pos j = y
      · rw [(dP4 h j).2 hy, hy]
      · rw [(dP4 h j).1 hy]
        rcases hall j with ⟨h' | h', -⟩ | ⟨h', -⟩
        · exact absurd h' (hx j ha)
        · exact h'.symm
        · exact absurd h' hy
    · exact (step_n hs ha).1

/-- The halving phase: `y` carries only colour A, the B robots halve their distance to `y`. -/
def YA {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3) (y : P) (j0 : Fin k) : Prop :=
  (∃ x, P3 pos col x y ∨ P4 pos col x y) ∧ (∀ j, pos j = y → col j = colA) ∧ pos j0 = y

theorem prog_YA {k : ℕ} {act : Set (Fin k)} {pos pos' : Fin k → P}
    {col col' : Fin k → Fin 3} {y : P} {j0 : Fin k} (h : YA pos col y j0)
    (hs : Step act pos col pos' col') :
    (j0 ∈ act → mu k pos' col' < mu k pos col) ∧
      ((YA pos' col' y j0 ∧ mu k pos' col' = mu k pos col) ∨ mu k pos' col' < mu k pos col) := by
  obtain ⟨⟨x, hP⟩, hyA, hj0⟩ := h
  have hd := dec_BBAC hP
  have hall := all_BBAC hP
  have hxy : x ≠ y := by rcases hP with h | h; exacts [h.1, h.1]
  have hd' : ∀ j, pos j ≠ y → dec pos col j = (colB, _root_.midpoint ℝ x y) := by
    intro j hj
    rcases hP with h | h
    · have hx : pos j = x := by
        rcases h.2.2.2 j with ⟨h', -⟩ | ⟨h', -⟩
        · exact h'
        · exact absurd h' hj
      rw [dP3_x h hx, ite_eq_right]
      rintro ⟨l, hl, hlC⟩
      exact hAC ((hyA l hl).symm.trans hlC)
    · exact (dP4 h j).1 hj
  have hcB : ∀ j, pos j ≠ y → col j = colB := fun j hj =>
    (hall j).elim (fun h => h.2) (fun h => absurd h.1 hj)
  have hm : ∀ j, sc (dec pos col j).1 ≤ sc (col j) := by
    intro j
    by_cases hj : pos j = y
    · rw [(hd j).1 hj]; exact sc_C_le _
    · rw [hd' j hj]; exact le_of_eq (by rw [hcB j hj])
  have hm' := mono_of_step hm hs
  have hpend : j0 ∈ act → col' j0 ≠ col j0 := fun ha => by
    rw [(step_a hs ha).2, (hd j0).1 hj0, hyA j0 hj0]; exact hAC.symm
  by_cases hch : ∃ j, col' j ≠ col j
  · have := mu_lt_W (pos := pos) (pos' := pos') hm' hch
    exact ⟨fun _ => this, Or.inr this⟩
  push Not at hch
  have hny : ∀ j, pos j = y → j ∉ act := fun j hj ha => by
    have e := (step_a hs ha).2
    rw [hch j, (hd j).1 hj, hyA j hj] at e
    exact hAC e
  obtain ⟨hy', hall'⟩ := next_BBAC hP hs
  obtain ⟨i1, hi1⟩ : ∃ i, pos i ≠ y := by
    rcases hP with h | h <;> obtain ⟨i, hi⟩ := h.2.1 <;> exact ⟨i, by rw [hi]; exact hxy⟩
  have hi1' : pos' i1 ≠ y := by
    by_cases ha : i1 ∈ act
    · rw [(step_a hs ha).1, hd' i1 hi1]; exact mid_ne_right hxy
    · rw [(step_n hs ha).1]; exact hi1
  have hnoC : ∀ j, col j ≠ colC := fun j => by
    by_cases hj : pos j = y
    · rw [hyA j hj]; exact hAC
    · rw [hcB j hj]; exact hBC
  refine ⟨fun ha => absurd (hch j0) (hpend ha), Or.inl ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rcases N4 hxy hy' hall' with h' | h' | h' | h'
    · exact ⟨x, Or.inr h'⟩
    · exact ⟨_, Or.inl h'⟩
    · exact ⟨x, Or.inl h'⟩
    · exact absurd (h' i1) hi1'
  · intro j hj
    by_cases ha : j ∈ act
    · exfalso
      by_cases hjy : pos j = y
      · exact hny j hjy ha
      · rw [(step_a hs ha).1, hd' j hjy] at hj; exact mid_ne_right hxy hj
    · rw [(step_n hs ha).2]; rw [(step_n hs ha).1] at hj; exact hyA j hj
  · rw [(step_n hs (hny j0 hj0)).1]; exact hj0
  · have hcol : col' = col := funext hch
    unfold mu
    rw [hcol, F_zero hnoC, F_zero hnoC]

theorem fair_lemma {k : ℕ} (act : ℕ → Set (Fin k)) (j0 : Fin k)
    (hf : ∀ t, ∃ t' ≥ t, j0 ∈ act t') (Q R : ℕ → Prop)
    (h : ∀ s, Q s → (j0 ∈ act s → R (s + 1)) ∧ (Q (s + 1) ∨ R (s + 1))) (t : ℕ) (hQ : Q t) :
    ∃ s, R s := by
  obtain ⟨t', ht', ha⟩ := hf t
  have key : ∀ d, Q (t + d) ∨ ∃ s, R s := by
    intro d
    induction d with
    | zero => exact Or.inl hQ
    | succ d ih =>
      rcases ih with hq | hr
      · rcases (h _ hq).2 with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨_, h'⟩
      · exact Or.inr hr
  rcases key (t' - t) with hq | hr
  · rw [Nat.add_sub_cancel' ht'] at hq
    exact ⟨_, (h _ hq).1 ha⟩
  · exact hr

open Classical in
theorem Inv_init {k : ℕ} (pos : Fin k → P) (col : Fin k → Fin 3)
    (h0 : Form (Finset.univ.image pos)) (hA : ∀ i, col i = colA) : Inv pos col := by
  have hmem : ∀ z, z ∈ Finset.univ.image pos ↔ ∃ i, pos i = z := by simp
  rcases h0 with h | ⟨a, b, hab, he⟩
  · by_cases h2 : (Finset.univ.image pos).card = 2
    · obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp h2
      refine Or.inr ⟨x, y, Or.inl ⟨hxy, (hmem x).1 (by rw [he]; simp),
        (hmem y).1 (by rw [he]; simp), fun i => ⟨?_, hA i⟩⟩⟩
      have := (hmem (pos i)).2 ⟨i, rfl⟩
      rw [he] at this
      simpa using this
    · left
      have h1 : (Finset.univ.image pos).card ≤ 1 := by omega
      by_cases hk : ∃ _ : Fin k, True
      · obtain ⟨i0, -⟩ := hk
        exact ⟨pos i0, fun i => Finset.card_le_one.1 h1 _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      · exact ⟨0, fun i => absurd ⟨i, trivial⟩ hk⟩
  · refine Or.inr ⟨a, b, Or.inr (Or.inl ⟨hab, (hmem a).1 (by rw [he]; simp),
      (hmem _).1 (by rw [he]; simp), (hmem b).1 (by rw [he]; simp), fun i => ?_⟩)⟩
    have := (hmem (pos i)).2 ⟨i, rfl⟩
    rw [he] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact Or.inl ⟨Or.inl h, hA i⟩
    · exact Or.inr ⟨h, by rw [hA i]; exact hAC⟩
    · exact Or.inl ⟨Or.inr h, hA i⟩

/-- The forms do not depend on the frame. -/
theorem form_image_toLocal (fr : Frame) (S : Finset P) :
    Form (S.image fr.toLocal) ↔ Form S := by
  constructor
  · intro h
    have h2 := form_image fr.toGlobal
      (fun a b e => by rw [← fr.toLocal_toGlobal a, e, fr.toLocal_toGlobal])
      (toGlobal_mid fr) _ h
    rwa [Finset.image_image, show fr.toGlobal ∘ fr.toLocal = id from
      funext fr.toGlobal_toLocal, Finset.image_id] at h2
  · exact form_image fr.toLocal (toLocal_inj fr) (toLocal_mid fr) S

/-- **[Terai2023Gathering] Lemmas 15-20 (Theorem 6, phase on the forms).** Every fair SSYNC run
(rigid moves, any frames each round) of Algorithm 2 that starts from a form with all robots of
colour A gathers: from some round on all robots are at one point. The step hypothesis is only
required while the configuration is a form (part of the claim is that it stays one). -/
theorem alg2_gathers (k : ℕ) (pos : ℕ → Fin k → P) (col : ℕ → Fin k → Fin 3)
    (act : ℕ → Set (Fin k)) (fr : ℕ → Fin k → Frame)
    (hne : ∀ t, (act t).Nonempty) (hfair : ∀ i t, ∃ t' ≥ t, i ∈ act t')
    (h0 : Form (Finset.univ.image (pos 0))) (hA : ∀ i, col 0 i = colA)
    (hstep : ∀ t, Form (Finset.univ.image (pos t)) →
      (pos (t + 1), col (t + 1)) = ruleStep alg2 (act t) (fr t) (pos t) (col t)) :
    ∃ T p, ∀ t ≥ T, ∀ i, pos t i = p := by
  have hst : ∀ t, Inv (pos t) (col t) →
      Step (act t) (pos t) (col t) (pos (t + 1)) (col (t + 1)) := by
    intro t hI j
    have e := hstep t (Inv_form hI)
    rw [ruleStep_eq _ _ _ _ (Inv_form hI)] at e
    simp only [Prod.mk.injEq] at e
    exact ⟨congrFun e.1 j, congrFun e.2 j⟩
  have hinv : ∀ t, Inv (pos t) (col t) := by
    intro t
    induction t with
    | zero => exact Inv_init _ _ h0 hA
    | succ t ih => exact Inv_step ih (hst t ih)
  have hprog : ∀ t, ¬ PG (pos t) →
      ∃ s, mu k (pos s) (col s) < mu k (pos t) (col t) := by
    intro t hng
    have ident : ∀ j0 : Fin k, (∀ (act' : Set (Fin k)) (pos' : Fin k → P) (col' : Fin k → Fin 3),
        Step act' (pos t) (col t) pos' col' →
        (j0 ∈ act' → mu k pos' col' < mu k (pos t) (col t)) ∧
        ((pos' = pos t ∧ col' = col t) ∨ mu k pos' col' < mu k (pos t) (col t))) →
        ∃ s, mu k (pos s) (col s) < mu k (pos t) (col t) := by
      intro j0 hj0
      refine fair_lemma act j0 (hfair j0) (fun s => pos s = pos t ∧ col s = col t)
        (fun s => mu k (pos s) (col s) < mu k (pos t) (col t)) (fun s hQ => ?_) t ⟨rfl, rfl⟩
      have hs := hst s (by rw [hQ.1, hQ.2]; exact hinv t)
      rw [hQ.1, hQ.2] at hs
      exact hj0 _ _ _ hs
    have ya : ∀ y j0, YA (pos t) (col t) y j0 →
        ∃ s, mu k (pos s) (col s) < mu k (pos t) (col t) := by
      intro y j0 hY
      refine fair_lemma act j0 (hfair j0)
        (fun s => mu k (pos s) (col s) = mu k (pos t) (col t) ∧ YA (pos s) (col s) y j0)
        (fun s => mu k (pos s) (col s) < mu k (pos t) (col t)) (fun s hQ => ?_) t ⟨rfl, hY⟩
      have r := prog_YA hQ.2 (hst s (hinv s))
      rw [hQ.1] at r
      exact ⟨r.1, r.2.imp (fun h => ⟨h.2, h.1⟩) id⟩
    rcases hinv t with hg | ⟨x, y, h | h | h | h⟩
    · exact absurd hg hng
    · obtain ⟨j, hj⟩ := hne t
      have hs := hst t (hinv t)
      refine ⟨t + 1, mu_lt_W (mono_of_step (fun l => ?_) hs) ⟨j, ?_⟩⟩
      · rw [dP1 h l, (h.2.2.2 l).2]; exact sc_BA
      · rw [(step_a hs hj).2, dP1 h j, (h.2.2.2 j).2]; exact hAB.symm
    · by_cases hmB : ∀ l, pos t l = _root_.midpoint ℝ x y → col t l = colB
      · obtain ⟨j0, hj0⟩ := h.2.1
        exact ident j0 (fun _ _ _ hs => prog_P2b h hmB hj0 hs)
      · push Not at hmB
        obtain ⟨j0, hj0, hc⟩ := hmB
        have hA0 : col t j0 = colA := by
          rcases h.2.2.2.2 j0 with ⟨hj | hj, -⟩ | ⟨-, hc'⟩
          · exact absurd (hj.symm.trans hj0) (mid_ne_left h.1).symm
          · exact absurd (hj.symm.trans hj0) (mid_ne_right h.1).symm
          · rcases col_ne_C hc' with e | e
            · exact e
            · exact absurd e hc
        exact ident j0 (fun _ _ _ hs => prog_P2a h hj0 hA0 hs)
    · by_cases hC : ∃ l, pos t l = y ∧ col t l = colC
      · obtain ⟨j0, hj0⟩ := h.2.1
        exact ident j0 (fun _ _ _ hs => prog_P3C h hC hj0 hs)
      · obtain ⟨j0, hj0⟩ := h.2.2.1
        refine ya y j0 ⟨⟨x, Or.inl h⟩, fun j hj => ?_, hj0⟩
        rcases h.2.2.2 j with ⟨hj', -⟩ | ⟨-, hc⟩
        · exact absurd (hj'.symm.trans hj) h.1
        · rcases col_ne_B hc with e | e
          · exact e
          · exact absurd ⟨j, hj, e⟩ hC
    · by_cases hC : ∃ l, col t l = colC
      · obtain ⟨j0, hj0⟩ := h.2.1
        exact ident j0 (fun _ _ _ hs => prog_P4C h hC hj0 hs)
      · obtain ⟨j0, hj0⟩ := h.2.2.2.1
        refine ya y j0 ⟨⟨x, Or.inr h⟩, fun j hj => ?_, hj0⟩
        rcases h.2.2.2.2 j with ⟨hj' | hj', -⟩ | ⟨-, hc⟩
        · exact absurd (hj'.symm.trans hj) h.1
        · exact absurd (hj'.symm.trans hj) (mid_ne_right h.1)
        · rcases col_ne_B hc with e | e
          · exact e
          · exact absurd ⟨j, e⟩ hC
  have key : ∀ n t, mu k (pos t) (col t) = n → ∃ T, PG (pos T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht
      by_cases hg : PG (pos t)
      · exact ⟨t, hg⟩
      · obtain ⟨s, hs⟩ := hprog t hg
        exact ih _ (ht ▸ hs) s rfl
  obtain ⟨T, p, hp⟩ := key _ 0 rfl
  have stay : ∀ d, ∀ i, pos (T + d) i = p := by
    intro d
    induction d with
    | zero => exact hp
    | succ d ih => exact step_PG ih (hst _ (hinv _))
  refine ⟨T, p, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact stay d

end MobilityMatters.Survey.Gathering.FcomSsyncTeraiAlg2
