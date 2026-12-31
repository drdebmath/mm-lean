module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRPair

@[expose] public section

/-!
# GATHERRING, part 4a: islands and holes of an occupancy on the ring (12 Nov 2026)

The predicates of [Navarra2025Oblivious] Table I, on an arbitrary occupancy `A : ZMod n → Prop`
of the ring (a configuration's occupied nodes, or a robot's view of them):

* a **hole** `HoleA A x len`: the nodes `x, …, x + len − 1` are empty, `x − 1` and `x + len` are
  occupied (`1 ≤ len < n`); a hole is determined by its first node (`holeA_len_unique`);
* no hole, exactly one hole, exactly two holes (with conditions on their sizes), a biggest hole,
  a unique biggest hole; every island of two nodes; the shapes `o1`, `o2`, `o3`, `p`.

**Invariance** (`*_affine`): every predicate is the same for `A` and for `z ↦ A (p ± z)`, the
occupancy read in a robot's frame (a rotation, and a reflection when the frame's orientation is
`−`).  So the rule, which reads its view, decides on the configuration's own islands and holes.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCyc

open MobilityMatters.Assemble.ObliviousGraphGathering

variable {n : ℕ}

/-! ## 1. Holes -/

/-- **A hole**: `len` empty nodes from `x` on, between two occupied nodes. -/
def HoleA (A : ZMod n → Prop) (x : ZMod n) (len : ℕ) : Prop :=
  1 ≤ len ∧ len < n ∧ A (x - 1) ∧ A (x + len) ∧ ∀ m : ℕ, m < len → ¬ A (x + m)

theorem holeA_len_unique {A : ZMod n → Prop} {x : ZMod n} {l₁ l₂ : ℕ} (h₁ : HoleA A x l₁)
    (h₂ : HoleA A x l₂) : l₁ = l₂ := by
  rcases lt_trichotomy l₁ l₂ with h | h | h
  · exact absurd h₁.2.2.2.1 (h₂.2.2.2.2 l₁ h)
  · exact h
  · exact absurd h₂.2.2.2.1 (h₁.2.2.2.2 l₂ h)

/-- Where the hole `(x, len)` of the frame `z ↦ p + sign s · z` starts on the ring. -/
def holeMap (p : ZMod n) (s : Bool) (x : ZMod n) (len : ℕ) : ZMod n :=
  if s then p + x else p - (x + len - 1)

theorem holeMap_inj (p : ZMod n) (s : Bool) (x x' : ZMod n) (len : ℕ)
    (h : holeMap p s x len = holeMap p s x' len) : x = x' := by
  cases s <;> simp only [holeMap, Bool.false_eq_true, ite_false, ite_true] at h
  · linear_combination -h
  · linear_combination h

theorem holeMap_surj (p : ZMod n) (s : Bool) (y : ZMod n) (len : ℕ) :
    ∃ x, holeMap p s x len = y := by
  cases s
  · exact ⟨p - y - len + 1, by simp only [holeMap, Bool.false_eq_true, ite_false]; ring⟩
  · exact ⟨y - p, by simp [holeMap]⟩

/-- **A hole of the frame is a hole of the ring.** -/
theorem holeA_affine (A : ZMod n → Prop) (p : ZMod n) (s : Bool) (x : ZMod n) (len : ℕ) :
    HoleA (fun z => A (p + sign s * z)) x len ↔ HoleA A (holeMap p s x len) len := by
  cases s
  · simp only [HoleA, holeMap, sign, Bool.false_eq_true, ite_false, neg_one_mul]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, by convert h4 using 1; ring, by convert h3 using 1; ring, fun m hm => ?_⟩
      have := h5 (len - 1 - m) (by omega)
      convert this using 2
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, by convert h4 using 1; ring, by convert h3 using 1; ring, fun m hm => ?_⟩
      have := h5 (len - 1 - m) (by omega)
      convert this using 2
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  · simp only [HoleA, holeMap, sign, ite_true, one_mul]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, by convert h3 using 1; ring, by convert h4 using 1; ring,
        fun m hm => by have := h5 m hm; convert this using 2; ring⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, by convert h3 using 1; ring, by convert h4 using 1; ring,
        fun m hm => by have := h5 m hm; convert this using 2; ring⟩

/-- The inverse of a frame is a frame. -/
theorem affine_inv (A : ZMod n → Prop) (p : ZMod n) (s : Bool) :
    A = fun z => (fun w => A (p + sign s * w)) (-(sign s * p) + sign s * z) := by
  funext z
  congr 1
  have := sign_mul_self (n := n) s
  linear_combination (p - z) * this

/-! ## 2. The predicates of Table I -/

def NoHoleA (A : ZMod n → Prop) : Prop := ∀ x len, ¬ HoleA A x len

def OneHoleA (A : ZMod n → Prop) (P : ℕ → Prop) : Prop :=
  ∃ x len, HoleA A x len ∧ P len ∧ ∀ y l, HoleA A y l → y = x

def TwoHolesA (A : ZMod n → Prop) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ x₁ l₁ x₂ l₂, HoleA A x₁ l₁ ∧ HoleA A x₂ l₂ ∧ x₁ ≠ x₂ ∧ P l₁ l₂ ∧
    ∀ y l, HoleA A y l → y = x₁ ∨ y = x₂

def BigA (A : ZMod n → Prop) (x : ZMod n) (len : ℕ) : Prop :=
  HoleA A x len ∧ ∀ y l, HoleA A y l → l ≤ len

def UniqueBigA (A : ZMod n → Prop) : Prop :=
  ∃ x len, BigA A x len ∧ ∀ y, HoleA A y len → y = x

/-- Every island has two nodes: every occupied node has exactly one occupied neighbour. -/
def AllTwoA (A : ZMod n → Prop) : Prop :=
  ∀ x, A x → (A (x + 1) ∧ ¬ A (x - 1)) ∨ (¬ A (x + 1) ∧ A (x - 1))

def O1A (A : ZMod n → Prop) : Prop := ∃ x, ∀ y, A y ↔ y = x
def O2A (A : ZMod n → Prop) : Prop := ∃ x, ∀ y, A y ↔ (y = x ∨ y = x + 1)
def O3A (A : ZMod n → Prop) : Prop := ∃ x, ∀ y, A y ↔ (y = x - 1 ∨ y = x ∨ y = x + 1)
def PA (A : ZMod n → Prop) : Prop := ∃ x, ∀ y, A y ↔ (y = x - 1 ∨ y = x + 1)

/-! ## 3. Invariance under the frames -/

section inv

variable (A : ZMod n → Prop) (p : ZMod n) (s : Bool)

/-- One direction for every predicate: from the frame to the ring. -/
theorem noHole_of_affine (h : NoHoleA (fun z => A (p + sign s * z))) : NoHoleA A := by
  intro y len hy
  obtain ⟨x, hx⟩ := holeMap_surj p s y len
  exact h x len ((holeA_affine A p s x len).2 (hx ▸ hy))

theorem oneHole_of_affine (P : ℕ → Prop) (h : OneHoleA (fun z => A (p + sign s * z)) P) :
    OneHoleA A P := by
  obtain ⟨x, len, hx, hP, hu⟩ := h
  refine ⟨holeMap p s x len, len, (holeA_affine A p s x len).1 hx, hP, fun y l hy => ?_⟩
  obtain ⟨x', hx'⟩ := holeMap_surj p s y l
  have hB : HoleA (fun z => A (p + sign s * z)) x' l := (holeA_affine A p s x' l).2 (hx' ▸ hy)
  have := hu x' l hB
  subst this
  rw [← hx', holeA_len_unique hB hx]

theorem twoHoles_of_affine (P : ℕ → ℕ → Prop) (h : TwoHolesA (fun z => A (p + sign s * z)) P) :
    TwoHolesA A P := by
  obtain ⟨x₁, l₁, x₂, l₂, h₁, h₂, hne, hP, hu⟩ := h
  refine ⟨holeMap p s x₁ l₁, l₁, holeMap p s x₂ l₂, l₂, (holeA_affine A p s _ _).1 h₁,
    (holeA_affine A p s _ _).1 h₂, fun he => ?_, hP, fun y l hy => ?_⟩
  · have e1 := (holeA_affine A p s _ _).1 h₁
    have e2 := (holeA_affine A p s _ _).1 h₂
    rw [he] at e1
    have hl := holeA_len_unique e1 e2
    subst hl
    exact hne (holeMap_inj p s _ _ _ he)
  · obtain ⟨x', hx'⟩ := holeMap_surj p s y l
    have hB : HoleA (fun z => A (p + sign s * z)) x' l := (holeA_affine A p s x' l).2 (hx' ▸ hy)
    rcases hu x' l hB with h | h
    · subst h; left; rw [← hx', holeA_len_unique hB h₁]
    · subst h; right; rw [← hx', holeA_len_unique hB h₂]

theorem big_of_affine (x : ZMod n) (len : ℕ) (h : BigA (fun z => A (p + sign s * z)) x len) :
    BigA A (holeMap p s x len) len := by
  refine ⟨(holeA_affine A p s x len).1 h.1, fun y l hy => ?_⟩
  obtain ⟨x', hx'⟩ := holeMap_surj p s y l
  exact h.2 x' l ((holeA_affine A p s x' l).2 (hx' ▸ hy))

theorem big_to_affine (x : ZMod n) (len : ℕ) (h : BigA A (holeMap p s x len) len) :
    BigA (fun z => A (p + sign s * z)) x len :=
  ⟨(holeA_affine A p s x len).2 h.1, fun y l hy => h.2 _ l ((holeA_affine A p s y l).1 hy)⟩

theorem uniqueBig_of_affine (h : UniqueBigA (fun z => A (p + sign s * z))) : UniqueBigA A := by
  obtain ⟨x, len, hb, hu⟩ := h
  refine ⟨holeMap p s x len, len, big_of_affine A p s x len hb, fun y hy => ?_⟩
  obtain ⟨x', hx'⟩ := holeMap_surj p s y len
  have := hu x' ((holeA_affine A p s x' len).2 (hx' ▸ hy))
  subst this; exact hx'.symm

theorem allTwo_of_affine (h : AllTwoA (fun z => A (p + sign s * z))) : AllTwoA A := by
  intro y hy
  have hs2 := sign_mul_self (n := n) s
  have hx : p + sign s * (sign s * (y - p)) = y := by rw [← mul_assoc, hs2]; ring
  have hplus : p + sign s * (sign s * (y - p) + 1) = y + sign s := by
    rw [mul_add, ← mul_assoc, hs2]; ring
  have hminus : p + sign s * (sign s * (y - p) - 1) = y - sign s := by
    rw [mul_sub, ← mul_assoc, hs2]; ring
  have := h (sign s * (y - p)) (by beta_reduce; rw [hx]; exact hy)
  beta_reduce at this
  rw [hplus, hminus] at this
  cases s
  · simp only [sign, Bool.false_eq_true, ite_false, sub_neg_eq_add, ← sub_eq_add_neg] at this
    tauto
  · simp only [sign, ite_true] at this
    exact this

theorem o1_of_affine (h : O1A (fun z => A (p + sign s * z))) : O1A A := by
  obtain ⟨x, hx⟩ := h
  refine ⟨p + sign s * x, fun y => ?_⟩
  have := hx (sign s * (y - p))
  beta_reduce at this
  rw [show p + sign s * (sign s * (y - p)) = y by rw [← mul_assoc, sign_mul_self]; ring] at this
  rw [this]; constructor
  · intro h; rw [← h, ← mul_assoc, sign_mul_self]; ring
  · intro h; rw [h, add_sub_cancel_left, ← mul_assoc, sign_mul_self, one_mul]

theorem o2_of_affine (h : O2A (fun z => A (p + sign s * z))) : O2A A := by
  obtain ⟨x, hx⟩ := h
  have hs2 := sign_mul_self (n := n) s
  have key : ∀ y, A y ↔ (sign s * (y - p) = x ∨ sign s * (y - p) = x + 1) := fun y => by
    have := hx (sign s * (y - p))
    beta_reduce at this
    rwa [show p + sign s * (sign s * (y - p)) = y by rw [← mul_assoc, hs2]; ring] at this
  cases s
  · refine ⟨p - x - 1, fun y => ?_⟩
    rw [key]; simp only [sign, Bool.false_eq_true, ite_false]
    constructor
    · rintro (h | h) <;> [right; left] <;> linear_combination -h
    · rintro (h | h) <;> [right; left] <;> linear_combination -h
  · refine ⟨p + x, fun y => ?_⟩
    rw [key]; simp only [sign, ite_true, one_mul]
    constructor
    · rintro (h | h) <;> [left; right] <;> linear_combination h
    · rintro (h | h) <;> [left; right] <;> linear_combination h

theorem o3_of_affine (h : O3A (fun z => A (p + sign s * z))) : O3A A := by
  obtain ⟨x, hx⟩ := h
  have hs2 := sign_mul_self (n := n) s
  have key : ∀ y, A y ↔ (sign s * (y - p) = x - 1 ∨ sign s * (y - p) = x ∨
      sign s * (y - p) = x + 1) := fun y => by
    have := hx (sign s * (y - p))
    beta_reduce at this
    rwa [show p + sign s * (sign s * (y - p)) = y by rw [← mul_assoc, hs2]; ring] at this
  cases s
  · refine ⟨p - x, fun y => ?_⟩
    rw [key]; simp only [sign, Bool.false_eq_true, ite_false]
    constructor
    · rintro (h | h | h) <;> [(right; right); (right; left); left] <;> linear_combination -h
    · rintro (h | h | h) <;> [(right; right); (right; left); left] <;> linear_combination -h
  · refine ⟨p + x, fun y => ?_⟩
    rw [key]; simp only [sign, ite_true, one_mul]
    constructor
    · rintro (h | h | h) <;> [left; (right; left); (right; right)] <;> linear_combination h
    · rintro (h | h | h) <;> [left; (right; left); (right; right)] <;> linear_combination h

theorem p_of_affine (h : PA (fun z => A (p + sign s * z))) : PA A := by
  obtain ⟨x, hx⟩ := h
  have hs2 := sign_mul_self (n := n) s
  have key : ∀ y, A y ↔ (sign s * (y - p) = x - 1 ∨ sign s * (y - p) = x + 1) := fun y => by
    have := hx (sign s * (y - p))
    beta_reduce at this
    rwa [show p + sign s * (sign s * (y - p)) = y by rw [← mul_assoc, hs2]; ring] at this
  cases s
  · refine ⟨p - x, fun y => ?_⟩
    rw [key]; simp only [sign, Bool.false_eq_true, ite_false]
    constructor
    · rintro (h | h) <;> [right; left] <;> linear_combination -h
    · rintro (h | h) <;> [right; left] <;> linear_combination -h
  · refine ⟨p + x, fun y => ?_⟩
    rw [key]; simp only [sign, ite_true, one_mul]
    constructor
    · rintro (h | h) <;> [left; right] <;> linear_combination h
    · rintro (h | h) <;> [left; right] <;> linear_combination h

end inv

/-- **Both directions**, from the one direction and the inverse frame. -/
theorem affine_iff {P : (ZMod n → Prop) → Prop}
    (h : ∀ (A : ZMod n → Prop) (p : ZMod n) (s : Bool), P (fun z => A (p + sign s * z)) → P A)
    (A : ZMod n → Prop) (p : ZMod n) (s : Bool) : P (fun z => A (p + sign s * z)) ↔ P A := by
  refine ⟨h A p s, fun hA => ?_⟩
  have := affine_inv A p s
  apply h (fun z => A (p + sign s * z)) (-(sign s * p)) s
  rw [← this]; exact hA

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCyc
