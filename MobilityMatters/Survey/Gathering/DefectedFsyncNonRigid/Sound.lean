module

public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.Geometry
public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.Check
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Soundness of the certificate checker (hub task 6082): forms and leaves
-/

namespace MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

open MobilityMatters.Plane (P)

/-! ## Packed forms -/

/-- The packed number of six integers. -/
def pack (a : ℕ → ℤ) : ℤ :=
  a 0 + X * (a 1 + X * (a 2 + X * (a 3 + X * (a 4 + X * a 5))))

/-- The value of the form with the coefficients `a`. -/
def ev (a : ℕ → ℤ) (x : ℕ → ℝ) : ℝ :=
  a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + a 4 * x 4 + a 5 * x 5

/-- `n` packs a form with coefficients at most `b` and with the value `y` at `x`. -/
def RepG (n b : ℕ) (x : ℕ → ℝ) (y : ℝ) : Prop :=
  ∃ a : ℕ → ℤ, (n : ℤ) ≡ pack a [ZMOD (M6 : ℤ)] ∧ (∀ i, |a i| ≤ b) ∧ y = ev a x

def Rep (v : V) (x : ℕ → ℝ) (y : ℝ) : Prop := v.1 ≤ M6 ∧ RepG v.1 v.2 x y

theorem two_pow_pos' (n : ℕ) : 0 < 2 ^ n := Nat.pow_pos Nat.two_pos

set_option exponentiation.threshold 10000 in
theorem X_pos : (0 : ℤ) < (X : ℤ) := by
  have : 0 < X := by unfold X; exact two_pow_pos' _
  exact_mod_cast this

set_option exponentiation.threshold 10000 in
theorem M6_eq : (M6 : ℤ) = (X : ℤ) ^ 6 := by
  have : M6 = X ^ 6 := by unfold M6 X; rw [← pow_mul]
  exact_mod_cast this

set_option exponentiation.threshold 10000 in
theorem M6_pos : 0 < M6 := by unfold M6; exact two_pow_pos' _

theorem M6_mod : (M6 : ℤ) ≡ 0 [ZMOD (M6 : ℤ)] := Int.modEq_zero_iff_dvd.2 dvd_rfl

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := Iff.of_eq Nat.ble_eq

theorem RepG.add {n b m c : ℕ} {x : ℕ → ℝ} {y z : ℝ} (h : RepG n b x y) (h' : RepG m c x z) :
    RepG (n + m) (b + c) x (y + z) := by
  obtain ⟨a, h1, h2, rfl⟩ := h
  obtain ⟨a', h1', h2', rfl⟩ := h'
  refine ⟨fun i => a i + a' i, ?_, fun i => ?_, ?_⟩
  · have : pack (fun i => a i + a' i) = pack a + pack a' := by unfold pack; ring
    rw [this]; push_cast; exact h1.add h1'
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (h2 i) (h2' i))
  · unfold ev; push_cast; ring

theorem RepG.smul {n b : ℕ} {x : ℕ → ℝ} {y : ℝ} (p : ℕ) (h : RepG n b x y) :
    RepG (p * n) (p * b) x (p * y) := by
  obtain ⟨a, h1, h2, rfl⟩ := h
  refine ⟨fun i => p * a i, ?_, fun i => ?_, ?_⟩
  · have : pack (fun i => p * a i) = p * pack a := by unfold pack; ring
    rw [this]; push_cast; exact h1.mul_left _
  · push_cast; rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h2 i) (Int.natCast_nonneg _)
  · unfold ev; push_cast; ring

theorem RepG.neg {n b : ℕ} {x : ℕ → ℝ} {y : ℝ} (hn : n ≤ M6) (h : RepG n b x y) :
    RepG (M6 - n) b x (-y) := by
  obtain ⟨a, h1, h2, rfl⟩ := h
  refine ⟨fun i => - a i, ?_, fun i => by rw [abs_neg]; exact h2 i, ?_⟩
  · have : pack (fun i => - a i) = - pack a := by unfold pack; ring
    rw [this, Nat.cast_sub hn]
    have h3 : (M6 : ℤ) - n ≡ 0 - pack a [ZMOD (M6 : ℤ)] :=
      Int.ModEq.sub M6_mod h1
    rwa [zero_sub] at h3
  · unfold ev; push_cast; ring

theorem RepG.mod {n b : ℕ} {x : ℕ → ℝ} {y : ℝ} (h : RepG n b x y) :
    Rep (n % M6, b) x y := by
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨(Nat.mod_lt _ M6_pos).le, a, ?_, h2, h3⟩
  push_cast; exact (Int.mod_modEq _ _).trans h1

theorem rep_vma (p q : ℕ) {v w : V} {x : ℕ → ℝ} {y z : ℝ} (hv : Rep v x y) (hw : Rep w x z) :
    Rep (vma p q v w) x (((p : ℝ) - q) * y + z) := by
  have h := ((hv.2.smul p).add ((hv.2.neg hv.1).smul q)).add hw.2
  have e : p * v.2 + q * v.2 + w.2 = (p + q) * v.2 + w.2 := by ring
  rw [e] at h
  have := h.mod
  unfold vma
  convert this using 1
  ring

theorem rep_sub {v w : V} {x : ℕ → ℝ} {y z : ℝ} (hv : Rep v x y) (hw : Rep w x z) :
    Rep (vsub v w) x (y - z) := by
  have := rep_vma 0 1 hw hv
  unfold vsub
  convert this using 1
  push_cast; ring

theorem rep_zero (x : ℕ → ℝ) : Rep (0, 0) x 0 :=
  ⟨Nat.zero_le _, fun _ => 0, by
    have : pack (fun _ => 0) = 0 := by unfold pack; ring
    rw [this]; exact Int.ModEq.refl _, fun i => by simp, by simp [ev]⟩

theorem rep_pk {a b c d e f : ℕ} (x : ℕ → ℝ) (h : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2 ∧ e ≤ 2 ∧ f ≤ 2) :
    Rep (pk a b c d e f) x (((a : ℝ) - 1) * x 0 + ((b : ℝ) - 1) * x 1 + ((c : ℝ) - 1) * x 2 +
      ((d : ℝ) - 1) * x 3 + ((e : ℝ) - 1) * x 4 + ((f : ℝ) - 1) * x 5) := by
  have hO : 1 + X * (1 + X * (1 + X * (1 + X * (1 + X)))) ≤ M6 := by decide +kernel
  have hn : ∀ (n : ℕ), n ≤ 2 → |(n : ℤ) - 1| ≤ ((1 : ℕ) : ℤ) := by
    intro n hn; interval_cases n <;> simp
  have key : RepG (a + X * (b + X * (c + X * (d + X * (e + X * f)))) +
      (M6 - (1 + X * (1 + X * (1 + X * (1 + X * (1 + X))))))) 1 x
      (((a : ℝ) - 1) * x 0 + ((b : ℝ) - 1) * x 1 + ((c : ℝ) - 1) * x 2 +
      ((d : ℝ) - 1) * x 3 + ((e : ℝ) - 1) * x 4 + ((f : ℝ) - 1) * x 5) := by
    refine ⟨fun i => match i with
      | 0 => (a : ℤ) - 1 | 1 => (b : ℤ) - 1 | 2 => (c : ℤ) - 1 | 3 => (d : ℤ) - 1
      | 4 => (e : ℤ) - 1 | 5 => (f : ℤ) - 1 | _ => 0, ?_, fun i => ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_sub hO]
      have := (Int.ModEq.refl (((a + X * (b + X * (c + X * (d + X * (e + X * f)))) : ℕ) : ℤ) -
        ((1 + X * (1 + X * (1 + X * (1 + X * (1 + X)))) : ℕ) : ℤ))).add M6_mod
      rw [add_zero] at this
      convert this using 1
      · ring
      · unfold pack; push_cast; ring
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      match i with
      | 0 => exact hn a h1
      | 1 => exact hn b h2
      | 2 => exact hn c h3
      | 3 => exact hn d h4
      | 4 => exact hn e h5
      | 5 => exact hn f h6
      | _ + 6 => simp
    · unfold ev; push_cast; ring
  exact key.mod

theorem digit_zero {a r : ℤ} {k : ℕ} (h : (X : ℤ) ^ (k + 1) ∣ a + X * r) (ha : 2 * |a| < X) :
    a = 0 ∧ (X : ℤ) ^ k ∣ r := by
  have h0 : a = 0 := by
    have h1 : (X : ℤ) ∣ a := by
      have := (dvd_pow_self (X : ℤ) (Nat.succ_ne_zero k)).trans h
      exact (Int.dvd_add_left (Dvd.intro _ rfl)).1 this
    refine Int.eq_zero_of_abs_lt_dvd h1 ?_
    have := abs_nonneg a
    linarith
  refine ⟨h0, ?_⟩
  rw [h0, zero_add, pow_succ', ] at h
  exact Int.dvd_of_mul_dvd_mul_left X_pos.ne' h

/-- A packed form that is `0` and has small coefficients is the zero form. -/
theorem RepG.zero {n b : ℕ} {x : ℕ → ℝ} {y : ℝ} (h : RepG n b x y) (hn : n % M6 = 0)
    (hb : 2 * b < X) : y = 0 := by
  obtain ⟨a, h1, h2, rfl⟩ := h
  have hd : (X : ℤ) ^ 6 ∣ pack a := by
    rw [← M6_eq]
    have h3 : (n : ℤ) ≡ 0 [ZMOD (M6 : ℤ)] := by
      unfold Int.ModEq; rw [Int.zero_emod]; exact_mod_cast hn
    exact Int.modEq_zero_iff_dvd.1 (h1.symm.trans h3)
  have hs : ∀ i, 2 * |a i| < X := fun i => by
    have := h2 i
    have hb' : (2 * b : ℤ) < X := by exact_mod_cast hb
    linarith
  unfold pack at hd
  obtain ⟨e0, hd⟩ := digit_zero hd (hs 0)
  obtain ⟨e1, hd⟩ := digit_zero hd (hs 1)
  obtain ⟨e2, hd⟩ := digit_zero hd (hs 2)
  obtain ⟨e3, hd⟩ := digit_zero hd (hs 3)
  obtain ⟨e4, hd⟩ := digit_zero hd (hs 4)
  have e5 : a 5 = 0 := by
    rw [pow_one] at hd
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    have := hs 5; have := abs_nonneg (a 5); linarith
  simp [ev, e0, e1, e2, e3, e4, e5]

/-! ## Constraints and leaves -/

def TagR : ℕ → ℝ → Prop
  | 0, y => y = 0
  | 1, y => 0 ≤ y
  | _, y => 0 < y

/-- `x` satisfies the constraints. -/
def Sat (C : Cs) (x : ℕ → ℝ) : Prop := ∀ c ∈ C, ∃ y, Rep c.2 x y ∧ TagR c.1 y

theorem TagR.nonneg {t : ℕ} {y : ℝ} (h : TagR t y) : 0 ≤ y := by
  match t, h with
  | 0, h => exact le_of_eq (Eq.symm h)
  | 1, h => exact h
  | _ + 2, h => exact le_of_lt h

theorem Sat.cons {c : ℕ × V} {C : Cs} {x : ℕ → ℝ} {y : ℝ} (h1 : Rep c.2 x y) (h2 : TagR c.1 y)
    (h : Sat C x) : Sat (c :: C) x := fun d hd => by
  rcases List.mem_cons.1 hd with rfl | hd
  · exact ⟨y, h1, h2⟩
  · exact h d hd

theorem Sat.append {C D : Cs} {x : ℕ → ℝ} (h : Sat C x) (h' : Sat D x) : Sat (C ++ D) x :=
  fun d hd => (List.mem_append.1 hd).elim (h d) (h' d)

theorem good_sound {x : ℕ → ℝ} (g : Bool) : ∀ (e : List (Bool × ℕ)) (l : Cs) (a b : ℕ) (st : Bool)
    (y : ℝ), good g e l a b st = true → Sat l x → RepG a b x y → 0 ≤ y → (st = true → 0 < y) →
    False := by
  have fin : ∀ (a b : ℕ) (st : Bool) (y : ℝ),
      (st && (Nat.beq (a % M6) 0 && Nat.blt (2 * b) X)) = true → RepG a b x y → 0 ≤ y →
      (st = true → 0 < y) → False := by
    intro a b st y h hr _ hs
    simp only [Bool.and_eq_true] at h
    have := hr.zero (Nat.eq_of_beq_eq_true h.2.1) (blt_iff.1 h.2.2)
    exact (hs h.1).ne' this
  intro e
  induction e with
  | nil => intro l a b st y h _ hr hy hs; exact fin a b st y (by simpa only [good] using h) hr hy hs
  | cons p e ih =>
    obtain ⟨n, m⟩ := p
    intro l a b st y h hl hr hy hs
    cases l with
    | nil => exact fin a b st y (by simpa only [good] using h) hr hy hs
    | cons c l =>
      obtain ⟨t, v⟩ := c
      obtain ⟨z, hz, ht⟩ := hl (t, v) (List.mem_cons_self)
      have hl' : Sat l x := fun d hd => hl d (List.mem_cons_of_mem _ hd)
      rw [good, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      cases hng : xor n g with
      | false =>
        rw [hng] at h2
        refine ih l _ _ _ _ h2 hl' (hr.add (hz.2.smul m)) ?_ ?_
        · have := ht.nonneg; positivity
        · intro hst
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hst
          have h0 : 0 ≤ (m : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) ht.nonneg
          rcases hst with h' | ⟨h3, h4⟩
          · linarith [hs h']
          · have h3 : 1 < t := blt_iff.1 h3
            have h4 : 0 < m := blt_iff.1 h4
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h3
            have : 0 < z := ht
            have : 0 < (m : ℝ) * z := mul_pos (by exact_mod_cast h4) this
            linarith
      | true =>
        rw [hng] at h1 h2
        have h0 : (m : ℝ) * (-z) = 0 := by
          simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true] at h1
          rcases h1 with h1 | h1
          · obtain rfl := Nat.eq_of_beq_eq_true h1
            have : z = 0 := ht
            rw [this]; simp
          · obtain rfl := Nat.eq_of_beq_eq_true h1
            simp
        refine ih l _ _ _ _ h2 hl' (hr.add ((hz.2.neg hz.1).smul m)) (by rw [h0]; linarith) ?_
        intro hst
        rw [h0, add_zero]
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hst
        rcases hst with h' | ⟨h3, h4⟩
        · exact hs h'
        · exfalso
          have h3 : 1 < t := blt_iff.1 h3
          have h4 : 0 < m := blt_iff.1 h4
          simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true] at h1
          rcases h1 with h1 | h1 <;> have := Nat.eq_of_beq_eq_true h1 <;> omega

theorem nth_mem {α : Type} : ∀ (l : List α) (i : ℕ) (a : α), nth l i = some a → a ∈ l
  | [], _, _, h => by simp [nth] at h
  | b :: l, 0, a, h => by simp only [nth, Option.some.injEq] at h; simp [h]
  | b :: l, i + 1, a, h => List.mem_cons_of_mem _ (nth_mem l i a h)

theorem rd_sound {C : Cs} {x : ℕ → ℝ} (hC : Sat C x) (hc : Sat cuts x) :
    ∀ (n s : ℕ) (l : Cs) (s' : ℕ), rd C n s = some (l, s') → Sat l x := by
  intro n
  induction n with
  | zero => intro s l s' h; simp only [rd, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1]; intro d hd; simp at hd
  | succ n ih =>
    intro s l s' h
    rw [rd] at h
    split at h
    · simp at h
    · rename_i c hs
      split at h
      · simp at h
      · rename_i l₁ s₁ h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · unfold sel at hs
          cases hb : Nat.blt (s % 256) 240 with
          | true => rw [hb, Bool.cond_true] at hs; exact hC _ (nth_mem _ _ _ hs)
          | false => rw [hb, Bool.cond_false] at hs; exact hc _ (nth_mem _ _ _ hs)
        · exact ih _ _ _ h1 d hd

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

theorem forceF_eq {α : Type} : ∀ (F : Fm) (k : Fm → α), forceF F k = k F
  | [], _ => rfl
  | v :: F, k => by rw [forceF, force_eq, force_eq, forceF_eq F]

theorem leaf_sound {C : Cs} {x : ℕ → ℝ} {s s' : ℕ} (h : leaf C s = some s') (hC : Sat C x)
    (hc : Sat cuts x) : False := by
  unfold leaf at h
  split at h
  · simp at h
  · rename_i l s₁ h1
    rw [rdR_eq] at h1
    have hl := rd_sound hC hc _ _ _ _ h1
    have h0 : RepG 0 0 x 0 := (rep_zero x).2
    simp only at h
    rw [goodR_eq, goodR_eq] at h
    generalize solve (Nat.mod s 8) l = e at h
    cases hg : good false e l 0 0 false || good true e l 0 0 false with
    | false => rw [hg] at h; simp at h
    | true =>
      rcases (Iff.of_eq (Bool.or_eq_true _ _)).1 hg with hg | hg
      · exact good_sound _ _ _ _ _ _ _ hg hl h0 le_rfl (by simp)
      · exact good_sound _ _ _ _ _ _ _ hg hl h0 le_rfl (by simp)

end MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid
