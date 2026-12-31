module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCyc

@[expose] public section

/-!
# GATHERRING, part 4b: the rule (12 Nov 2026)

[Navarra2025Oblivious] Algorithm GATHERRING as a rule of the engine (`gatherRing`): from its view
a robot reads the occupancy (`occV`), decides the task by the predicates of Table I in the order
of Table II (`o1`, `o2`, `o3`, `p`, `h`, `b5`, `b4 ∨ f`, else task T1), and makes the move of
Table III (`mT4`, `mT3`, `mT2`, `mT1`, and the moves of the final tasks inline).  `fwd` is the
direction `+1` of the frame; when the view is symmetric the adversary's choice of the frame
chooses the direction.

The view of a robot is the configuration's occupancy read in its frame (`occV_view`), so by
`RingRRCyc.affine_iff` every global predicate the rule tests is the configuration's own.

**Windows** (`occ_win`, `win_rep`, `hole_win`): a configuration given by integer offsets `D` from a
node `g`, with occupied offsets `S` inside a window `[L, L + n)` whose first node is occupied, has
its holes exactly at the gaps of `S` in the window — no hole wraps around.  This is how the
predicates are evaluated on the shapes of parts 1–3.

The first check: `finalRule_gatherRing` (the answers of tasks T5–T8 assumed in part 1).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRRule

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCyc
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC (count_eq_zero_iff cap_none_eq)

/-! ## 1. The rule -/

/-- The occupancy of a view. -/
def occV {n : ℕ} (v : ZMod n → ℕ) : ZMod n → Prop := fun z => v z ≠ 0

open Classical in
/-- **Move `m4`** (task T4): a robot next to the big hole and to a robot steps toward the robot. -/
noncomputable def mT4 {n : ℕ} (A : ZMod n → Prop) : Move :=
  if (∃ len, HoleA A 1 len ∧ 2 ≤ len) ∧ A (-1) then .bwd
  else if (∃ x len, HoleA A x len ∧ 2 ≤ len ∧ x + (len : ZMod n) = 0) ∧ A 1 then .fwd
  else .stay

open Classical in
/-- **Move `m3`** (task T3): a robot with an empty neighbour steps onto it. -/
noncomputable def mT3 {n : ℕ} (A : ZMod n → Prop) : Move :=
  if ¬ A 1 then .fwd else if ¬ A (-1) then .bwd else .stay

open Classical in
/-- **Move `m2`** (task T2): a robot between two occupied nodes steps toward the hole along the
shorter way (either way at the middle, or with no hole); on the 6-ring with a hole of one node,
away from it, except on the farthest node. -/
noncomputable def mT2 (n : ℕ) (A : ZMod n → Prop) : Move :=
  if A 1 ∧ A (-1) then
    if NoHoleA A then .fwd
    else
      let F := ∃ x len, HoleA A x len ∧ 2 * x.val + len < n + 1
      let B := ∃ x len, HoleA A x len ∧ n + 1 < 2 * x.val + len
      if n = 6 ∧ OneHoleA A (fun l => l = 1) then
        (if F then .bwd else if B then .fwd else .stay)
      else (if B then .bwd else .fwd)
  else .stay

open Classical in
/-- **Move `m1`** (task T1). -/
noncomputable def mT1 {n : ℕ} (A : ZMod n → Prop) : Move :=
  let nbR := ∃ len, BigA A 1 len
  let nbL := ∃ x len, BigA A x len ∧ x + (len : ZMod n) = 0
  if nbR ∨ nbL then
    if AllTwoA A then
      (if UniqueBigA A then (if A 1 then .fwd else .bwd) else (if ¬ A 1 then .fwd else .bwd))
    else if TwoHolesA A (fun l₁ l₂ => l₁ = 1 ∧ l₂ = 1) then
      (if A 1 ∧ ¬ A (-1) then .fwd else if ¬ A 1 ∧ A (-1) then .bwd else .stay)
    else (if nbL then .fwd else .bwd)
  else .stay

open Classical in
/-- **GATHERRING**: the task by Table II, the move by Table III. -/
noncomputable def grMove (n : ℕ) (v : ZMod n → ℕ) : Move :=
  let A := occV v
  if O1A A then .stay
  else if O2A A then (if A 1 then .fwd else .bwd)
  else if O3A A then (if A 1 ∧ ¬ A (-1) then .fwd else if ¬ A 1 ∧ A (-1) then .bwd else .stay)
  else if PA A then (if A 2 then .fwd else .bwd)
  else if TwoHolesA A (fun l₁ l₂ => l₁ = 1 ∧ 2 ≤ l₂) then mT4 A
  else if OneHoleA A (fun l => 5 ≤ l) then mT3 A
  else if NoHoleA A ∨ OneHoleA A (fun l => l ≤ 4) then mT2 n A
  else mT1 A

/-- **The rule GATHERRING** ([Navarra2025Oblivious] Section IV). -/
noncomputable def gatherRing : UniformRingProgram := ⟨grMove⟩

/-! ## 2. Views are frames of the configuration -/

/-- A node is occupied. -/
def OccC {n k : ℕ} (c : Fin k → ZMod n) (x : ZMod n) : Prop := ∃ l, c l = x

/-- **The occupancy of a view is the configuration read in the robot's frame.** For any configuration `c`, node `p` and orientation bit `o`, the occupancy `occV` of the view `view .none c p o` (no multiplicity detection) is the function `z ↦ OccC c (p + sign o * z)`: offset `z` is occupied exactly when the node `p ± z` holds a robot. -/
theorem occV_view {n k : ℕ} (c : Fin k → ZMod n) (p : ZMod n) (o : Bool) :
    occV (view .none c p o) = fun z => OccC c (p + sign o * z) := by
  funext z
  apply propext
  simp only [occV, view, cap_none_eq, OccC]
  by_cases h : count c (p + sign o * z) = 0
  · rw [if_pos h]
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
    exact (count_eq_zero_iff _ _).1 h
  · rw [if_neg h]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    by_contra hc
    push Not at hc
    exact h ((count_eq_zero_iff _ _).2 hc)

/-! ## 3. Windows -/

section window

variable {n k : ℕ} (c : Fin k → ZMod n) (g : ZMod n) (D : Fin k → ℤ) (S : ℤ → Prop) (L : ℤ)

/-- **Occupancy inside a window.** Let the robots sit at `g + D i`, let `S` be exactly the set of offsets `D i` (`hmem`, `hcov`), and let all of `S` lie in the window `[L, L + n)` (`hS`). Then for every integer `x` in the window the node `g + x` is occupied iff `S x`; no two window offsets collide modulo `n`. -/
theorem occ_win (hD : ∀ i, c i = g + (D i : ZMod n)) (hmem : ∀ i, S (D i))
    (hcov : ∀ y, S y → ∃ i, D i = y) (hS : ∀ y, S y → L ≤ y ∧ y < L + n) (x : ℤ)
    (h1 : L ≤ x) (h2 : x < L + n) : OccC c (g + (x : ZMod n)) ↔ S x := by
  constructor
  · rintro ⟨i, hi⟩
    rw [hD i] at hi
    have hb := hS _ (hmem i)
    have := off_unique g (D i) x (-L) (L + n - 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) hi
    rw [← this]; exact hmem i
  · intro hx
    obtain ⟨i, hi⟩ := hcov x hx
    exact ⟨i, by rw [hD i, hi]⟩

/-- **Window representatives.** On a ring with `n ≠ 0` nodes, every node `y` equals `g + x` for some integer offset `x` in the window `[L, L + n)`. -/
theorem win_rep [NeZero n] (y : ZMod n) : ∃ x : ℤ, L ≤ x ∧ x < L + n ∧ y = g + (x : ZMod n) := by
  refine ⟨L + ((y - g - L).val : ℤ), by omega, by have := ZMod.val_lt (y - g - (L : ZMod n)); omega, ?_⟩
  push_cast; rw [ZMod.natCast_zmod_val]; ring

/-- **Holes in a window**: with the first node of the window occupied, a hole is a gap of `S`. -/
theorem hole_win (hD : ∀ i, c i = g + (D i : ZMod n)) (hmem : ∀ i, S (D i))
    (hcov : ∀ y, S y → ∃ i, D i = y) (hS : ∀ y, S y → L ≤ y ∧ y < L + n) (hL : S L)
    (y₀ : ℤ) (hy1 : L ≤ y₀) (hy2 : y₀ < L + n) (len : ℕ) :
    HoleA (OccC c) (g + (y₀ : ZMod n)) len ↔
      (1 ≤ len ∧ L < y₀ ∧ y₀ + len ≤ L + n ∧ S (y₀ - 1) ∧ (y₀ + len = L + n ∨ S (y₀ + len)) ∧
        ∀ m : ℕ, m < len → ¬ S (y₀ + m)) := by
  have hocc := occ_win c g D S L hD hmem hcov hS
  have hLn : OccC c (g + ((L + n : ℤ) : ZMod n)) := by
    rw [show ((L + n : ℤ) : ZMod n) = (L : ZMod n) by push_cast; rw [ZMod.natCast_self]; ring]
    exact (hocc L le_rfl (by omega)).2 hL
  have cast_add : ∀ a : ℤ, ∀ m : ℕ, g + (a : ZMod n) + (m : ZMod n) = g + ((a + m : ℤ) : ZMod n) :=
    fun a m => by push_cast; ring
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hne : y₀ ≠ L := by
      intro he; apply h5 0 (by omega)
      rw [cast_add, he]; simpa using (hocc L le_rfl (by omega)).2 hL
    have hfit : y₀ + len ≤ L + n := by
      by_contra hc
      apply h5 (L + n - y₀).toNat (by omega)
      rw [cast_add, show y₀ + ((L + n - y₀).toNat : ℕ) = L + n by omega]; exact hLn
    refine ⟨h1, by omega, hfit, ?_, ?_, fun m hm => ?_⟩
    · rw [← hocc (y₀ - 1) (by omega) (by omega)]
      convert h3 using 2; push_cast; ring
    · by_cases he : y₀ + len = L + n
      · left; exact he
      · right; rw [← hocc (y₀ + len) (by omega) (by omega)]; rw [← cast_add]; exact h4
    · rw [← hocc (y₀ + m) (by omega) (by omega), ← cast_add]; exact h5 m hm
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, by omega, ?_, ?_, fun m hm => ?_⟩
    · have := (hocc (y₀ - 1) (by omega) (by omega)).2 h4
      convert this using 2; push_cast; ring
    · rw [cast_add]
      rcases h5 with he | he
      · rw [he]; exact hLn
      · exact (hocc (y₀ + len) (by omega) (by have := hS _ he; omega)).2 he
    · rw [cast_add, hocc (y₀ + m) (by omega) (by omega)]; exact h6 m hm

end window

/-! ## 4. Tasks T5–T8: `FinalRule` -/

/-- **Small offsets are distinct.** On a ring of at least five nodes, two integers `a`, `b` in `[-2, 2]` that are equal as elements of `ZMod n` are equal as integers. -/
theorem two_ne {n : ℕ} (hn : 5 ≤ n) (a b : ℤ) (h1 : -2 ≤ a) (h2 : a ≤ 2) (h3 : -2 ≤ b) (h4 : b ≤ 2)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have := off_unique (0 : ZMod n) a b 2 2 (by omega) (by omega) h2 (by omega) h4 (by simpa using h)
  exact this

/-- The view `W s b c` is the pattern `{0, 1 if b, 2 if c}` read in the frame of sign `s`. -/
theorem occV_W {n : ℕ} (s b c : Bool) :
    occV (W (n := n) s b c) = fun z => (fun y : ZMod n => y = 0 ∨ (y = 1 ∧ b = true) ∨
      (y = 2 ∧ c = true)) (0 + sign s * z) := by
  funext z
  simp only [occV, W, zero_add]
  have hs := sign_mul_self (n := n) s
  have e1 : z = sign s ↔ sign s * z = 1 := by
    constructor
    · intro h; rw [h, hs]
    · intro h; rw [← one_mul z, ← hs, mul_assoc, h, mul_one]
  have e2 : z = 2 * sign s ↔ sign s * z = 2 := by
    constructor
    · intro h; rw [h, mul_left_comm, hs, mul_one]
    · intro h; rw [← one_mul z, ← hs, mul_assoc, h]; ring
  have e0 : z = 0 ↔ sign s * z = 0 := by
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; rw [← one_mul z, ← hs, mul_assoc, h, mul_zero]
  simp only [e0, e1, e2]
  split_ifs <;> simp_all

/-! ## 5. The predicates in a frame -/

/-- **Task predicate `O1A` is frame invariant.** Reading the occupancy `A` in the frame `z ↦ A (p + sign s * z)` of a robot at `p` with orientation `s` does not change whether `O1A` holds; this follows from `affine_iff` and `o1_of_affine`. -/
theorem o1_iff {n : ℕ} (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    O1A (fun z => A (p + sign s * z)) ↔ O1A A := affine_iff (fun A p s h => o1_of_affine A p s h) A p s
theorem o2_iff {n : ℕ} (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    O2A (fun z => A (p + sign s * z)) ↔ O2A A := affine_iff (fun A p s h => o2_of_affine A p s h) A p s
theorem o3_iff {n : ℕ} (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    O3A (fun z => A (p + sign s * z)) ↔ O3A A := affine_iff (fun A p s h => o3_of_affine A p s h) A p s
theorem p_iff {n : ℕ} (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    PA (fun z => A (p + sign s * z)) ↔ PA A := affine_iff (fun A p s h => p_of_affine A p s h) A p s
theorem twoHoles_iff {n : ℕ} (P : ℕ → ℕ → Prop) (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    TwoHolesA (fun z => A (p + sign s * z)) P ↔ TwoHolesA A P :=
  affine_iff (P := fun A => TwoHolesA A P) (fun A p s h => twoHoles_of_affine A p s P h) A p s
theorem oneHole_iff {n : ℕ} (P : ℕ → Prop) (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    OneHoleA (fun z => A (p + sign s * z)) P ↔ OneHoleA A P :=
  affine_iff (P := fun A => OneHoleA A P) (fun A p s h => oneHole_of_affine A p s P h) A p s
theorem noHole_iff {n : ℕ} (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    NoHoleA (fun z => A (p + sign s * z)) ↔ NoHoleA A :=
  affine_iff (fun A p s h => noHole_of_affine A p s h) A p s
theorem allTwo_iff {n : ℕ} (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    AllTwoA (fun z => A (p + sign s * z)) ↔ AllTwoA A :=
  affine_iff (fun A p s h => allTwo_of_affine A p s h) A p s
theorem uniqueBig_iff {n : ℕ} (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    UniqueBigA (fun z => A (p + sign s * z)) ↔ UniqueBigA A :=
  affine_iff (fun A p s h => uniqueBig_of_affine A p s h) A p s

/-- Small constants are distinct on a ring of at least five nodes. -/
theorem zne {n : ℕ} (hn : 5 ≤ n) (a b : ℤ) (h1 : -2 ≤ a ∧ a ≤ 2) (h2 : -2 ≤ b ∧ b ≤ 2)
    (hab : a ≠ b) : ((a : ℤ) : ZMod n) ≠ ((b : ℤ) : ZMod n) :=
  fun h => hab (two_ne hn a b h1.1 h1.2 h2.1 h2.2 h)

/-- **Tasks T5–T8: GATHERRING answers as `FinalRule` asks** (`n ≥ 5`). -/
theorem finalRule_gatherRing (n : ℕ) (hn : 5 ≤ n) : FinalRule (grMove n) := by
  have d : ∀ a b : ℤ, -2 ≤ a ∧ a ≤ 2 → -2 ≤ b ∧ b ≤ 2 → a ≠ b →
      ((a : ℤ) : ZMod n) ≠ ((b : ℤ) : ZMod n) := zne hn
  have n01 : (0 : ZMod n) ≠ 1 := by simpa using d 0 1 (by norm_num) (by norm_num) (by norm_num)
  have n02 : (0 : ZMod n) ≠ 2 := by simpa using d 0 2 (by norm_num) (by norm_num) (by norm_num)
  have n12 : (1 : ZMod n) ≠ 2 := by simpa using d 1 2 (by norm_num) (by norm_num) (by norm_num)
  have nm10 : (-1 : ZMod n) ≠ 0 := by simpa using d (-1) 0 (by norm_num) (by norm_num) (by norm_num)
  have nm11 : (-1 : ZMod n) ≠ 1 := by simpa using d (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  have nm12 : (-1 : ZMod n) ≠ 2 := by simpa using d (-1) 2 (by norm_num) (by norm_num) (by norm_num)
  have nm20 : (-2 : ZMod n) ≠ 0 := by simpa using d (-2) 0 (by norm_num) (by norm_num) (by norm_num)
  have nm21 : (-2 : ZMod n) ≠ 1 := by simpa using d (-2) 1 (by norm_num) (by norm_num) (by norm_num)
  have nm22 : (-2 : ZMod n) ≠ 2 := by simpa using d (-2) 2 (by norm_num) (by norm_num) (by norm_num)
  have n21 : (2 : ZMod n) ≠ 1 := fun h => n12 h.symm
  -- the pattern `{0, 1 if b, 2 if c}`
  let B : Bool → Bool → ZMod n → Prop := fun b c y => y = 0 ∨ (y = 1 ∧ b = true) ∨ (y = 2 ∧ c = true)
  have hW : ∀ s b c, occV (W (n := n) s b c) = fun z => B b c (0 + sign s * z) := fun s b c =>
    occV_W s b c
  have notO1 : ∀ b c, (b = true ∨ c = true) → ¬ O1A (B b c) := by
    rintro b c hbc ⟨x, hx⟩
    have h0 := (hx 0).1 (Or.inl rfl)
    rcases hbc with rfl | rfl
    · exact n01 (h0.trans ((hx 1).1 (Or.inr (Or.inl ⟨rfl, rfl⟩))).symm)
    · exact n02 (h0.trans ((hx 2).1 (Or.inr (Or.inr ⟨rfl, rfl⟩))).symm)
  have notO2 : ∀ b, ¬ O2A (B b true) := by
    rintro b ⟨x, hx⟩
    have h0 := (hx 0).1 (Or.inl rfl)
    have h2 := (hx 2).1 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
    · exact n02 (h0.trans h2.symm)
    · exact n21 (by linear_combination h2 - h0)
    · exact nm21 (by linear_combination h0 - h2)
    · exact n02 (by linear_combination h0 - h2)
  have notO3 : ¬ O3A (B false true) := by
    rintro ⟨x, hx⟩
    have hm := (hx (x - 1)).2 (Or.inl rfl)
    have h0 := (hx x).2 (Or.inr (Or.inl rfl))
    simp only [B, Bool.false_eq_true, and_false, false_or, and_true] at hm h0
    rcases hm with hm | hm <;> rcases h0 with h0 | h0
    · exact n01 (by linear_combination hm - h0)
    · exact n12 (by linear_combination h0 - hm)
    · exact nm21 (by linear_combination hm - h0)
    · exact n01 (by linear_combination hm - h0)
  have pB : PA (B false true) := ⟨1, fun y => by
    simp only [B, Bool.false_eq_true, and_false, false_or, and_true, sub_self, one_add_one_eq_two]⟩
  have o2B : O2A (B true false) := ⟨0, fun y => by
    simp only [B, Bool.false_eq_true, and_false, or_false, and_true, zero_add]⟩
  have o3B : O3A (B true true) := ⟨1, fun y => by
    simp only [B, and_true, sub_self, one_add_one_eq_two]⟩
  have o1B : O1A (B false false) := ⟨0, fun y => by
    simp only [B, Bool.false_eq_true, and_false, or_false]⟩
  refine ⟨fun s b c hbc => ?_, fun s => ?_⟩
  · unfold grMove
    dsimp only
    rw [hW]
    have h1 : ¬ O1A (fun z => B b c (0 + sign s * z)) := by rw [o1_iff]; exact notO1 b c hbc
    rw [if_neg h1]
    cases b <;> cases c
    · simp at hbc
    · have h2 : ¬ O2A (fun z => B false true (0 + sign s * z)) := by rw [o2_iff]; exact notO2 false
      have h3 : ¬ O3A (fun z => B false true (0 + sign s * z)) := by rw [o3_iff]; exact notO3
      have h4 : PA (fun z => B false true (0 + sign s * z)) := by rw [p_iff]; exact pB
      rw [if_neg h2, if_neg h3, if_pos h4]
      cases s
      · have h5 : ¬ B false true (0 + sign false * 2) := by
          simp only [B, sign, Bool.false_eq_true, ite_false, zero_add, and_false, false_or,
            and_true, neg_one_mul]
          rintro (h | h)
          · exact nm20 h
          · exact nm22 h
        rw [if_neg h5]; rfl
      · have h5 : B false true (0 + sign true * 2) := by
          simp only [B, sign, ite_true, zero_add, one_mul]; simp
        rw [if_pos h5]; rfl
    · have h2 : O2A (fun z => B true false (0 + sign s * z)) := by rw [o2_iff]; exact o2B
      rw [if_pos h2]
      cases s
      · have h5 : ¬ B true false (0 + sign false * 1) := by
          simp only [B, sign, Bool.false_eq_true, ite_false, zero_add, and_false, or_false,
            and_true, neg_one_mul]
          rintro (h | h)
          · exact nm10 h
          · exact nm11 h
        rw [if_neg h5]; rfl
      · have h5 : B true false (0 + sign true * 1) := by
          simp only [B, sign, ite_true, zero_add, one_mul]; simp
        rw [if_pos h5]; rfl
    · have h2 : ¬ O2A (fun z => B true true (0 + sign s * z)) := by rw [o2_iff]; exact notO2 true
      have h3 : O3A (fun z => B true true (0 + sign s * z)) := by rw [o3_iff]; exact o3B
      rw [if_neg h2, if_pos h3]
      have nB : ∀ y : ZMod n, y = -1 → ¬ B true true y := by
        rintro y rfl (h | ⟨h, -⟩ | ⟨h, -⟩)
        · exact nm10 h
        · exact nm11 h
        · exact nm12 h
      cases s
      · have hA1 : ¬ B true true (0 + sign false * 1) := nB _ (by simp [sign])
        have hA2 : B true true (0 + sign false * -1) := by
          simp only [sign, Bool.false_eq_true, ite_false, zero_add, mul_neg, mul_one, neg_neg]
          simp [B]
        rw [if_neg (fun h => hA1 h.1), if_pos ⟨hA1, hA2⟩]; rfl
      · have hA1 : B true true (0 + sign true * 1) := by
          simp only [sign, ite_true, zero_add, one_mul]; simp [B]
        have hA2 : ¬ B true true (0 + sign true * -1) := nB _ (by simp [sign])
        rw [if_pos ⟨hA1, hA2⟩]; rfl
  · unfold grMove
    dsimp only
    rw [hW]
    have h1 : O1A (fun z => B false false (0 + sign s * z)) := by rw [o1_iff]; exact o1B
    rw [if_pos h1]

#print axioms finalRule_gatherRing

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRRule
