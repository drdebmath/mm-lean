module

public import MobilityMatters.Survey.PartitioningPlane.Rows.KEpf.Solver.Rule
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# The side stage: one side fills its targets (hub task #7084)

A set `I` of `g * m` robots runs `SideRule` on `m` targets of depth at least `2`.  At most one of
them is under way by the rule, and it stays the one named wherever it is on its way (`FillK`,
`PullK`).  One more robot may still be on its way out from the axis (`ExtK`): it stays less deep
than every other.  No hypothesis is left open: the side stage is used for both sides of symmetric
fixed points and for the whole team when the fixed points are symmetric about no vertical line.

| content | Lean name | status |
|---|---|---|
| the current target is read correctly from the occupied points | `FillCfg.idx_eq` | PROVED |
| moves keep the invariant, no target gets more than `g` robots | `fill_move` | PROVED |
| a Look keeps the invariant and lowers the measure | `fill_look` | PROVED |
| when no robot is named, every target has `g` robots | `fill_final` | PROVED |
| the stage starts from robots that stand apart | `fill_init` | PROVED |
-/

namespace MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver

open Classical
open MobilityMatters.Plane

noncomputable section

/-! ## Depth along a way -/

theorem seg_between {s : ℝ} {x y q : P} (hq : q ∈ segment ℝ x y) (h : s * x 0 ≤ s * y 0) :
    s * x 0 ≤ s * q 0 ∧ s * q 0 ≤ s * y 0 := by
  obtain ⟨t, h0, h1, h2, -⟩ := mem_seg.1 hq
  have e : s * q 0 = s * x 0 + t * (s * y 0 - s * x 0) := by rw [h2]; ring
  constructor <;> nlinarith

theorem seg_strict {s : ℝ} {x y q : P} (hq : q ∈ segment ℝ x y) (h : s * x 0 < s * y 0) :
    (q = x ∨ s * x 0 < s * q 0) ∧ (q = y ∨ s * q 0 < s * y 0) := by
  obtain ⟨t, h0, h1, h2, h3⟩ := mem_seg.1 hq
  have e : s * q 0 = s * x 0 + t * (s * y 0 - s * x 0) := by rw [h2]; ring
  constructor
  · rcases h0.eq_or_lt with rfl | h4
    · exact Or.inl (pt_ext (by rw [h2]; ring) (by rw [h3]; ring))
    · right; rw [e]; nlinarith
  · rcases h1.eq_or_lt with rfl | h4
    · exact Or.inl (pt_ext (by rw [h2]; ring) (by rw [h3]; ring))
    · right; rw [e]; nlinarith

theorem seg_symm' {x y q : P} (hq : q ∈ segment ℝ x y) : q ∈ segment ℝ y x := by
  rwa [segment_symm]

/-- A stop at the destination of a longer way means that the way was complete. -/
theorem seg_reach {s : ℝ} {x w z : P} (hw : w ∈ segment ℝ x z) (h : s * x 0 < s * z 0)
    (hz : z ∈ segment ℝ x w) : w = z := by
  rcases (seg_strict hw h).2 with h1 | h1
  · exact h1
  · have h2 := (seg_between hw h.le).1
    have := (seg_between hz h2).2
    linarith

/-- The distance is at most the sum of the differences of the coordinates. -/
theorem dist_le_coord (x y : P) : dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]

/-- On a way of slope at most one, a move of length `δ` changes the abscissa by `δ / 2`. -/
theorem slope_step {x z w : P} (hs : |z 1 - x 1| ≤ |z 0 - x 0|) (hw : w ∈ segment ℝ x z)
    {δ : ℝ} (hd : δ ≤ dist x w) : δ ≤ 2 * |w 0 - x 0| := by
  obtain ⟨t, h0, h1, h2, h3⟩ := mem_seg.1 hw
  have e0 : |w 0 - x 0| = t * |z 0 - x 0| := by
    rw [h2, add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
  have e1 : |w 1 - x 1| = t * |z 1 - x 1| := by
    rw [h3, add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
  have h4 := dist_le_coord x w
  rw [abs_sub_comm (x 0), abs_sub_comm (x 1), e1] at h4
  have : t * |z 1 - x 1| ≤ t * |z 0 - x 0| := mul_le_mul_of_nonneg_left hs h0
  linarith

/-- A quantity that falls by `δ` has a smaller number of steps left. -/
theorem ceil_step {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (h : a + δ ≤ b) :
    ⌈a / δ⌉₊ < ⌈b / δ⌉₊ := by
  have h1 : a / δ + 1 ≤ b / δ := by
    rw [div_add_one hδ.ne']; exact div_le_div_of_nonneg_right h hδ.le
  have h2 : (⌈a / δ⌉₊ : ℝ) < a / δ + 1 := Nat.ceil_lt_add_one (div_nonneg ha hδ.le)
  exact_mod_cast lt_of_lt_of_le h2 (h1.trans (Nat.le_ceil _))

/-- The sum over a team after one member changed. -/
theorem sum_update {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) (t : Fin n → P) (w : P)
    (f : P → ℝ) : ∑ k ∈ I, f (Function.update t i w k) = ∑ k ∈ I, f (t k) - f (t i) + f w := by
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase I (fun k => f (t k)) hi,
    Function.update_self]
  have : ∑ k ∈ I.erase i, f (Function.update t i w k) = ∑ k ∈ I.erase i, f (t k) :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this]; ring

/-! ## Configurations of a side -/

variable {n : ℕ}

/-- The targets of a side: distinct, of depth at least `2`, the deepest first. -/
structure TgOK (tg : ℕ → P) (m : ℕ) (s : ℝ) : Prop where
  inj : ∀ i < m, ∀ j < m, tg i = tg j → i = j
  deep : ∀ i < m, 2 ≤ s * tg i 0
  anti : ∀ i j, i ≤ j → j < m → s * tg j 0 ≤ s * tg i 0

/-- The number of robots of `I` at the point `q`. -/
def cntAt (I : Finset (Fin n)) (p : Fin n → P) (q : P) : ℕ := (I.filter fun k => p k = q).card

/-- The robots of `I` that are not on the first `j + 1` targets. -/
def Free (I : Finset (Fin n)) (p : Fin n → P) (tg : ℕ → P) (j : ℕ) : Finset (Fin n) :=
  I.filter fun k => p k ∉ front tg j

theorem mem_Free {I : Finset (Fin n)} {p : Fin n → P} {tg : ℕ → P} {j : ℕ} {k : Fin n} :
    k ∈ Free I p tg j ↔ k ∈ I ∧ p k ∉ front tg j := by simp [Free]

/-- The first `j` targets are full, target `j` is not, and the other robots are apart. -/
structure FillCfg (I : Finset (Fin n)) (p : Fin n → P) (tg : ℕ → P) (m g j : ℕ) : Prop where
  le : j ≤ m
  full : ∀ i < j, cntAt I p (tg i) = g
  part : j < m → cntAt I p (tg j) < g
  apart : ∀ k ∈ I, ∀ l ∈ I, p k ∉ front tg j → p l ∉ front tg j → p k = p l → k = l

theorem front_mono (tg : ℕ → P) {i j : ℕ} (h : i ≤ j) : front tg i ⊆ front tg j := fun p hp => by
  obtain ⟨r, hr, e⟩ := mem_front.1 hp
  exact mem_front.2 ⟨r, hr.trans h, e⟩

theorem card_split {I : Finset (Fin n)} (p : Fin n → P) {tg : ℕ → P} {m : ℕ}
    (hinj : ∀ i < m, ∀ j < m, tg i = tg j → i = j) {j : ℕ} (hj : j < m) :
    ∑ i ∈ Finset.range (j + 1), cntAt I p (tg i) + (Free I p tg j).card = I.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := I) (fun k => p k ∈ front tg j)]
  congr 1
  have h0 := Finset.card_eq_sum_card_fiberwise (s := I.filter fun k => p k ∈ front tg j)
    (f := p) (t := front tg j) (fun k hk => (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2)
  rw [h0, front, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi => ?_
    unfold cntAt
    congr 1
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact Finset.mem_image_of_mem _ hi⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · intro i hi l hl h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hl
    exact hinj i (by omega) l (by omega) h

theorem image_sdiff_front (I : Finset (Fin n)) (p : Fin n → P) (tg : ℕ → P) (j : ℕ) :
    I.image p \ front tg j = (Free I p tg j).image p := by
  ext q
  simp only [Finset.mem_sdiff, Finset.mem_image, mem_Free]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h⟩; exact ⟨k, ⟨hk, h⟩, rfl⟩
  · rintro ⟨k, ⟨hk, h⟩, rfl⟩; exact ⟨⟨k, hk, rfl⟩, h⟩

section
variable {I : Finset (Fin n)} {p tgt : Fin n → P} {tg : ℕ → P} {m g j : ℕ} {s δ : ℝ}

theorem FillCfg.sum (h : FillCfg I p tg m g j) (hT : TgOK tg m s) (hI : I.card = g * m)
    (hj : j < m) : j * g + cntAt I p (tg j) + (Free I p tg j).card = g * m := by
  have h3 := card_split p hT.inj (I := I) hj
  rw [Finset.sum_range_succ,
    Finset.sum_congr rfl fun i hi => h.full i (Finset.mem_range.1 hi), hI] at h3
  simpa using h3

/-- **The first target that is not full is read correctly from the occupied points.** -/
theorem FillCfg.idx (h : FillCfg I p tg m g j) (hT : TgOK tg m s) (hI : I.card = g * m)
    (hj : j < m) : Idx tg m g (I.image p) j := by
  have h1 := h.sum hT hI hj
  have h2 := h.part hj
  refine ⟨hj, ?_, fun i hi => ?_⟩
  · rw [image_sdiff_front, Finset.card_image_of_injOn]
    · rw [Nat.succ_mul]; omega
    · intro k hk l hl e
      rw [Finset.mem_coe, mem_Free] at hk hl
      exact h.apart k hk.1 l hl.1 hk.2 hl.2 e
  · have h3 := card_split p hT.inj (I := I) (hi.trans hj)
    rw [Finset.sum_congr rfl fun r hr => h.full r (by have := Finset.mem_range.1 hr; omega),
      hI] at h3
    have h4 : (I.image p \ front tg i).card ≤ (Free I p tg i).card := by
      rw [image_sdiff_front]; exact Finset.card_image_le
    simp at h3
    omega

theorem FillCfg.idx_lt (h : FillCfg I p tg m g j) (hT : TgOK tg m s) (hI : I.card = g * m)
    {i : ℕ} (hi : i < j) : (i + 1) * g + (I.image p \ front tg i).card ≤ g * m := by
  have h3 := card_split p hT.inj (I := I) (hi.trans_le h.le)
  rw [Finset.sum_congr rfl fun r hr => h.full r (by have := Finset.mem_range.1 hr; omega),
    hI] at h3
  have h4 : (I.image p \ front tg i).card ≤ (Free I p tg i).card := by
    rw [image_sdiff_front]; exact Finset.card_image_le
  simp at h3
  omega

/-- The current target read by a robot is the real one. -/
theorem FillCfg.idx_eq (h : FillCfg I p tg m g j) (hT : TgOK tg m s) (hI : I.card = g * m)
    {i : ℕ} (hi : Idx tg m g (I.image p) i) : i = j := by
  rcases lt_or_ge i j with h1 | h1
  · have := h.idx_lt hT hI h1; have := hi.2.1; omega
  · exact hi.unique (h.idx hT hI (h1.trans_lt hi.1))

/-- When every target is full, every robot is on a target. -/
theorem FillCfg.done (h : FillCfg I p tg m g m) (hT : TgOK tg m s) (hI : I.card = g * m)
    {k : Fin n} (hk : k ∈ I) : ∃ i < m, tg i = p k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [mul_zero, Finset.card_eq_zero] at hI; rw [hI] at hk; simp at hk
  · have h3 := card_split p hT.inj (I := I) (j := m - 1) (by omega)
    rw [Finset.sum_congr rfl fun r hr => h.full r (by have := Finset.mem_range.1 hr; omega),
      hI, Nat.sub_add_cancel hm] at h3
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
    have h4 : (Free I p tg (m - 1)).card = 0 := by rw [mul_comm] at h3; omega
    by_contra hne
    have : k ∈ Free I p tg (m - 1) := mem_Free.2 ⟨hk, fun hf => by
      obtain ⟨i, hi, e⟩ := mem_front.1 hf
      exact hne ⟨i, by omega, e⟩⟩
    rw [Finset.card_eq_zero.1 h4] at this; simp at this

/-- After one more robot has reached target `j`, some later index is the current one. -/
theorem exists_cfg (hT : TgOK tg m s) (hg : 0 < g) :
    ∀ r j, m - j = r → j < m → (∀ i < j, cntAt I p (tg i) = g) → cntAt I p (tg j) ≤ g →
      (∀ k ∈ I, ∀ l ∈ I, p k ∉ front tg j → p l ∉ front tg j → p k = p l → k = l) →
      ∃ j', j ≤ j' ∧ FillCfg I p tg m g j' := by
  intro r
  induction r with
  | zero => intro j h1 h2; omega
  | succ r ih =>
    intro j h1 h2 h3 h4 h5
    rcases h4.lt_or_eq with h6 | h6
    · exact ⟨j, le_rfl, h2.le, h3, fun _ => h6, h5⟩
    · have h3' : ∀ i < j + 1, cntAt I p (tg i) = g := fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact h3 i h
        · exact h6
      have h5' : ∀ k ∈ I, ∀ l ∈ I, p k ∉ front tg (j + 1) → p l ∉ front tg (j + 1) →
          p k = p l → k = l := fun k hk l hl hk' hl' =>
        h5 k hk l hl (fun h => hk' (front_mono tg (Nat.le_succ j) h))
          (fun h => hl' (front_mono tg (Nat.le_succ j) h))
      rcases (Nat.succ_le_iff.2 h2).lt_or_eq with h7 | h7
      · have h8 : cntAt I p (tg (j + 1)) ≤ g := by
          refine le_trans (Finset.card_le_one.2 ?_) hg
          intro k hk l hl
          rw [Finset.mem_filter] at hk hl
          have hn : tg (j + 1) ∉ front tg j := fun h => by
            obtain ⟨i, hi, e⟩ := mem_front.1 h
            have := hT.inj i (by omega) (j + 1) h7 e
            omega
          exact h5 k hk.1 l hl.1 (by rw [hk.2]; exact hn) (by rw [hl.2]; exact hn)
            (hk.2.trans hl.2.symm)
        obtain ⟨j', h9, h10⟩ := ih (j + 1) (by omega) h7 h3' h8 h5'
        exact ⟨j', by omega, h10⟩
      · exact ⟨j + 1, Nat.le_succ j, h7.le, h3', fun h => by omega, h5'⟩

/-! ## Robots under way -/

variable (I p tgt tg s)

/-- Robot `k` is on its straight way to target `j`; it is the greatest free robot. -/
def FillK (j : ℕ) (k : Fin n) : Prop :=
  p k ∉ front tg j ∧ tgt k ∈ segment ℝ (p k) (tg j) ∧ s * p k 0 < s * tg j 0 ∧
    ∀ l ∈ I, p l ∉ front tg j → l ≠ k → s * p l 0 ≤ 1 ∧ KLt s (p l) (p k)

/-- Robot `k` is on a clear way back to depth `1`; it is the least free robot beyond it. -/
def PullK (j : ℕ) (k : Fin n) : Prop :=
  p k ∉ front tg j ∧ 1 < s * p k 0 ∧ 1 ≤ s * tgt k 0 ∧ s * tgt k 0 < s * p k 0 ∧
    (∀ l ∈ I, p l ∉ front tg j → l ≠ k → 1 < s * p l 0 → KLt s (p k) (p l)) ∧
    (∀ l ∈ I, p l ∉ front tg j → l ≠ k → p l ∉ segment ℝ (p k) (tgt k)) ∧
    ∀ i ≤ j, tg i ∉ segment ℝ (p k) (tgt k)

/-- Robot `k` is still on its way out from the axis, closer to it than every other. -/
def ExtK (k : Fin n) : Prop :=
  0 < s * p k 0 ∧ s * p k 0 ≤ s * tgt k 0 ∧ tgt k 1 = p k 1 ∧ s * tgt k 0 ≤ 1 / 2 ∧
    ∀ l ∈ I, l ≠ k → s * tgt k 0 < s * p l 0

/-- The free robots whose stop point is not target `j`. -/
def Rem (j : ℕ) : Finset (Fin n) := I.filter fun k => p k ∉ front tg j ∧ tgt k ≠ tg j

/-- Those of them that will stand beyond depth `1`. -/
def Outs (j : ℕ) : Finset (Fin n) := (Rem I p tgt tg j).filter fun k => 1 < s * tgt k 0

/-- At most one free robot is beyond depth `1`, and it can go straight on. -/
def LG (j : ℕ) : Prop :=
  (Outs I p tgt tg s j).card ≤ 1 ∧ ∀ k ∈ Outs I p tgt tg s j, s * tgt k 0 < s * tg j 0

/-- The type of the measures. -/
abbrev MM := ℕ ×ₗ ℕ ×ₗ ℕ

/-- The measure of the side stage: free robots, robots to bring back, length of the way. -/
def fillM (m : ℕ) (δ : ℝ) (j : ℕ) : MM :=
  toLex (m - j + (Rem I p tgt tg j).card, toLex
    (if LG I p tgt tg s j then 0 else (Outs I p tgt tg s j).card,
     if LG I p tgt tg s j then ⌈(∑ k ∈ I, dist (tgt k) (tg j)) / δ⌉₊
      else ⌈(∑ k ∈ I, 2 * |tgt k 0|) / δ⌉₊))

/-- **The invariant of the side stage** for the robots `I`, with the measure `M`. -/
def FillInv (m g : ℕ) (δ : ℝ) (Rg : ℝ → Prop) (M : MM) : Prop :=
  (∀ k ∈ I, Rg (s * p k 0)) ∧ ∃ j, FillCfg I p tg m g j ∧ M = fillM I p tgt tg s m δ j ∧
    ∀ k ∈ I, p k = tgt k ∨ (j < m ∧ (FillK I p tgt tg s j k ∨ PullK I p tgt tg s j k)) ∨
      ExtK I p tgt s k

variable {I p tgt tg s}

/-- A robot at depth below `2` is on no target. -/
theorem TgOK.not_front (hT : TgOK tg m s) (hj : j < m) {q : P} (h : s * q 0 < 2) :
    q ∉ front tg j := fun hq => by
  obtain ⟨i, hi, rfl⟩ := mem_front.1 hq
  have := hT.deep i (by omega); linarith

/-- A robot less deep than target `j` is on none of the first `j + 1` targets. -/
theorem TgOK.not_front' (hT : TgOK tg m s) (hj : j < m) {q : P} (h : s * q 0 < s * tg j 0) :
    q ∉ front tg j := fun hq => by
  obtain ⟨i, hi, rfl⟩ := mem_front.1 hq
  have := hT.anti i j hi hj; linarith

theorem FillK.eq {k l : Fin n} (hk : FillK I p tgt tg s j k) (hkI : k ∈ I) (hlI : l ∈ I)
    (hl : FillK I p tgt tg s j l ∨ PullK I p tgt tg s j l) : l = k := by
  by_contra hne
  rcases hl with hl | hl
  · exact (hk.2.2.2 l hlI hl.1 hne).2.asymm (hl.2.2.2 k hkI hk.1 (Ne.symm hne)).2
  · have := (hk.2.2.2 l hlI hl.1 hne).1
    linarith [hl.2.1]

theorem PullK.eq {k l : Fin n} (hk : PullK I p tgt tg s j k) (hkI : k ∈ I) (hlI : l ∈ I)
    (hl : FillK I p tgt tg s j l ∨ PullK I p tgt tg s j l) : l = k := by
  by_contra hne
  rcases hl with hl | hl
  · have := (hl.2.2.2 k hkI hk.1 (Ne.symm hne)).1
    linarith [hk.2.1]
  · exact (hk.2.2.2.2.1 l hlI hl.1 hne hl.2.1).asymm
      (hl.2.2.2.2.1 k hkI hk.1 (Ne.symm hne) hk.2.1)

/-- A move of a free robot to another free point changes neither the current target nor the
measure. -/
theorem fill_same {k : Fin n} {q : P} (hc : FillCfg I p tg m g j)
    (h1 : p k ∉ front tg j) (h2 : q ∉ front tg j)
    (h3 : ∀ l ∈ I, p l ∉ front tg j → l ≠ k → p l ≠ q) :
    FillCfg I (Function.update p k q) tg m g j ∧
      fillM I (Function.update p k q) tgt tg s m δ j = fillM I p tgt tg s m δ j := by
  have hiff : ∀ l, Function.update p k q l ∉ front tg j ↔ p l ∉ front tg j := fun l => by
    by_cases h : l = k
    · subst h; rw [Function.update_self]; exact ⟨fun _ => h1, fun _ => h2⟩
    · rw [Function.update_of_ne h]
  have hcnt : ∀ i ≤ j, cntAt I (Function.update p k q) (tg i) = cntAt I p (tg i) := fun i hi => by
    unfold cntAt
    congr 1
    refine Finset.filter_congr fun l _ => ?_
    by_cases h : l = k
    · subst h; rw [Function.update_self]
      exact ⟨fun h => absurd (mem_front.2 ⟨i, hi, h.symm⟩) h2,
        fun h => absurd (mem_front.2 ⟨i, hi, h.symm⟩) h1⟩
    · rw [Function.update_of_ne h]
  refine ⟨⟨hc.le, fun i hi => (hcnt i hi.le).trans (hc.full i hi),
    fun hj => (hcnt j le_rfl).trans_lt (hc.part hj), ?_⟩, ?_⟩
  · intro a ha b hb ha' hb' e
    rw [hiff] at ha' hb'
    by_cases h : a = k <;> by_cases h' : b = k
    · rw [h, h']
    · subst h; rw [Function.update_self, Function.update_of_ne h'] at e
      exact absurd e.symm (h3 b hb hb' h')
    · subst h'; rw [Function.update_self, Function.update_of_ne h] at e
      exact absurd e (h3 a ha ha' h)
    · rw [Function.update_of_ne h, Function.update_of_ne h'] at e
      exact hc.apart a ha b hb ha' hb' e
  · have hR : Rem I (Function.update p k q) tgt tg j = Rem I p tgt tg j :=
      Finset.filter_congr fun l _ => by rw [hiff]
    simp only [fillM, LG, Outs, hR]

/-- **Moves keep the invariant of the side stage**, wherever the robot is on its way. -/
theorem fill_move (hT : TgOK tg m s) (hg : 0 < g) {Rg : ℝ → Prop}
    (hR1 : Rg 1) (hRm : ∀ a b, a ≤ b → Rg a → Rg b) {M : MM}
    (h : FillInv I p tgt tg s m g δ Rg M) (hI : I.card = g * m) {k : Fin n} (hk : k ∈ I) {q : P}
    (hq : q ∈ segment ℝ (p k) (tgt k)) :
    ∃ M' ≤ M, FillInv I (Function.update p k q) tgt tg s m g δ Rg M' := by
  obtain ⟨hR, j, hc, hM, hp⟩ := h
  have hRup : ∀ {x : ℝ}, Rg x → x = s * q 0 →
      ∀ l ∈ I, Rg (s * Function.update p k q l 0) := fun hx e l hl => by
    by_cases h : l = k
    · subst h; rw [Function.update_self, ← e]; exact hx
    · rw [Function.update_of_ne h]; exact hR l hl
  rcases hp k hk with h0 | ⟨hj, h0 | h0⟩ | h0
  · have : q = p k := by rw [← h0] at hq; exact seg_self hq
    rw [this, Function.update_eq_self]
    exact ⟨M, le_rfl, hR, j, hc, hM, hp⟩
  · -- a straight way to target `j`
    obtain ⟨h1, h2, h3, h4⟩ := id h0
    have hq' : q ∈ segment ℝ (p k) (tg j) := seg_sub_left h2 hq
    have hb := seg_between hq' h3.le
    have hRq := hRup (hRm _ _ hb.1 (hR k hk)) rfl
    have hoth : ∀ l ∈ I, l ≠ k → p l = tgt l ∨ ExtK I p tgt s l := fun l hl hlk => by
      rcases hp l hl with h | ⟨-, h⟩ | h
      · exact Or.inl h
      · exact absurd (h0.eq hk hl h) hlk
      · exact Or.inr h
    by_cases hqj : q = tg j
    · -- the robot reaches the target
      have ht : tgt k = tg j := seg_reach h2 h3 (hqj ▸ hq)
      have hcnt : ∀ i < j, cntAt I (Function.update p k q) (tg i) = g := fun i hi => by
        rw [← hc.full i hi]
        unfold cntAt
        congr 1
        refine Finset.filter_congr fun l _ => ?_
        by_cases h : l = k
        · subst h; rw [Function.update_self, hqj]
          exact ⟨fun h => absurd (hT.inj j hj i (hi.trans hj) h) (by omega),
            fun h => absurd (mem_front.2 ⟨i, hi.le, h.symm⟩) h1⟩
        · rw [Function.update_of_ne h]
      have hcj : cntAt I (Function.update p k q) (tg j) ≤ g := by
        refine le_trans ?_ (hc.part hj)
        unfold cntAt
        refine (Finset.card_le_card (t := insert k (I.filter fun l => p l = tg j)) ?_).trans
          (Finset.card_insert_le _ _)
        intro l hl
        rw [Finset.mem_filter] at hl
        by_cases h : l = k
        · rw [h]; exact Finset.mem_insert_self _ _
        · rw [Function.update_of_ne h] at hl
          exact Finset.mem_insert_of_mem (Finset.mem_filter.2 hl)
      have hfr : ∀ l, Function.update p k q l ∉ front tg j → l ≠ k ∧ p l ∉ front tg j :=
        fun l hl => by
          have : l ≠ k := by
            rintro rfl
            rw [Function.update_self, hqj] at hl
            exact hl (mem_front.2 ⟨j, le_rfl, rfl⟩)
          rw [Function.update_of_ne this] at hl
          exact ⟨this, hl⟩
      obtain ⟨j', hjj, hc'⟩ := exists_cfg hT hg _ j rfl hj hcnt hcj
        (fun a ha b hb ha' hb' e => by
          rw [Function.update_of_ne (hfr a ha').1, Function.update_of_ne (hfr b hb').1] at e
          exact hc.apart a ha b hb (hfr a ha').2 (hfr b hb').2 e)
      refine ⟨_, ?_, hRq, j', hc', rfl, ?_⟩
      · have hsub : Rem I (Function.update p k q) tgt tg j' ⊆ Rem I p tgt tg j := fun l hl => by
          simp only [Rem, Finset.mem_filter] at hl ⊢
          have h5 := hfr l fun h => hl.2.1 (front_mono tg hjj h)
          refine ⟨hl.1, h5.2, fun h => ?_⟩
          rcases hoth l hl.1 h5.1 with h6 | h6
          · exact h5.2 (h6 ▸ mem_front.2 ⟨j, le_rfl, h.symm⟩)
          · have := h6.2.2.2.1; rw [h] at this; linarith [hT.deep j hj]
        rcases hjj.eq_or_lt with rfl | h5
        · have hRe : Rem I (Function.update p k q) tgt tg j = Rem I p tgt tg j := by
            refine subset_antisymm hsub fun l hl => ?_
            simp only [Rem, Finset.mem_filter] at hl ⊢
            have : l ≠ k := by rintro rfl; exact hl.2.2 ht
            rw [Function.update_of_ne this]; exact hl
          rw [hM]
          simp only [fillM, LG, Outs, hRe]; exact le_rfl
        · rw [hM]
          refine le_of_lt (Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_))
          have := Finset.card_le_card hsub
          show m - j' + _ < m - j + _
          omega
      · intro l hl
        by_cases h : l = k
        · subst h; left; rw [Function.update_self, hqj, ht]
        · rcases hoth l hl h with h6 | h6
          · left; rw [Function.update_of_ne h]; exact h6
          · right; right
            refine ⟨?_, ?_, ?_, h6.2.2.2.1, fun a ha hal => ?_⟩
            · rw [Function.update_of_ne h]; exact h6.1
            · rw [Function.update_of_ne h]; exact h6.2.1
            · rw [Function.update_of_ne h]; exact h6.2.2.1
            · by_cases h7 : a = k
              · subst h7; rw [Function.update_self]
                exact (h6.2.2.2.2 a ha hal).trans_le hb.1
              · rw [Function.update_of_ne h7]; exact h6.2.2.2.2 a ha hal
    · -- the robot is still on its way
      have hlt : s * q 0 < s * tg j 0 := ((seg_strict hq' h3).2).resolve_left hqj
      have hkl : ∀ l ∈ I, p l ∉ front tg j → l ≠ k → s * p l 0 ≤ 1 ∧ KLt s (p l) q := by
        intro l hl hl' hlk
        obtain ⟨h5, h6⟩ := h4 l hl hl' hlk
        refine ⟨h5, ?_⟩
        rcases (seg_strict hq' h3).1 with h7 | h7
        · rw [h7]; exact h6
        · rcases h6 with h6 | h6
          · exact Or.inl (h6.trans h7)
          · exact Or.inl (by rw [h6.1]; exact h7)
      obtain ⟨hc', hM'⟩ := fill_same (tgt := tgt) (s := s) (δ := δ) hc h1 (hT.not_front' hj hlt)
        fun l hl hl' hlk e => by
          have := (hkl l hl hl' hlk).2; rw [e] at this; exact this.asymm this
      refine ⟨M, le_rfl, hRq, j, hc', by rw [hM, hM'], fun l hl => ?_⟩
      by_cases h : l = k
      · subst h
        refine Or.inr (Or.inl ⟨hj, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩)
        · rw [Function.update_self]; exact hT.not_front' hj hlt
        · rw [Function.update_self]; exact seg_rest h2 hq
        · rw [Function.update_self]; exact hlt
        · intro a ha ha' hal
          rw [Function.update_of_ne hal] at ha' ⊢
          rw [Function.update_self]; exact hkl a ha ha' hal
      · rcases hoth l hl h with h6 | h6
        · left; rw [Function.update_of_ne h]; exact h6
        · right; right
          refine ⟨?_, ?_, ?_, h6.2.2.2.1, fun a ha hal => ?_⟩
          · rw [Function.update_of_ne h]; exact h6.1
          · rw [Function.update_of_ne h]; exact h6.2.1
          · rw [Function.update_of_ne h]; exact h6.2.2.1
          · by_cases h7 : a = k
            · subst h7; rw [Function.update_self]
              exact (h6.2.2.2.2 a ha hal).trans_le hb.1
            · rw [Function.update_of_ne h7]; exact h6.2.2.2.2 a ha hal
  · -- a way back to depth `1`
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := id h0
    have hb := seg_between (seg_symm' hq) h4.le
    have hoth : ∀ l ∈ I, l ≠ k → p l = tgt l ∨ ExtK I p tgt s l := fun l hl hlk => by
      rcases hp l hl with h | ⟨-, h⟩ | h
      · exact Or.inl h
      · exact absurd (h0.eq hk hl h) hlk
      · exact Or.inr h
    have hqf : q ∉ front tg j := fun h => by
      obtain ⟨i, hi, e⟩ := mem_front.1 h
      exact h7 i hi (e ▸ hq)
    obtain ⟨hc', hM'⟩ := fill_same (tgt := tgt) (s := s) (δ := δ) hc h1 hqf
      fun l hl hl' hlk e => h6 l hl hl' hlk (e ▸ hq)
    refine ⟨M, le_rfl, hRup (hRm _ _ (h3.trans hb.1) hR1) rfl, j, hc', by rw [hM, hM'],
      fun l hl => ?_⟩
    by_cases h : l = k
    · subst h
      by_cases hqt : q = tgt l
      · left; rw [Function.update_self, hqt]
      · have hq1 : s * tgt l 0 < s * q 0 :=
          ((seg_strict (seg_symm' hq) h4).1).resolve_left hqt
        have h1q : 1 < s * q 0 := h3.trans_lt hq1
        refine Or.inr (Or.inl ⟨hj, Or.inr ⟨?_, ?_, h3, ?_, ?_, ?_, ?_⟩⟩)
        · rw [Function.update_self]; exact hqf
        · rw [Function.update_self]; exact h1q
        · rw [Function.update_self]; exact hq1
        · intro a ha ha' hal h8
          rw [Function.update_of_ne hal] at ha' h8 ⊢
          rw [Function.update_self]
          have h9 := h5 a ha ha' hal h8
          rcases (seg_strict (seg_symm' hq) h4).2 with h11 | h11
          · rw [h11]; exact h9
          · rcases h9 with h9 | h9
            · exact Or.inl (h11.trans h9)
            · exact Or.inl (h11.trans_eq h9.1)
        · intro a ha ha' hal
          rw [Function.update_of_ne hal] at ha' ⊢
          rw [Function.update_self]
          exact fun h => h6 a ha ha' hal (seg_sub hq h)
        · intro i hi
          rw [Function.update_self]
          exact fun h => h7 i hi (seg_sub hq h)
    · rcases hoth l hl h with h8 | h8
      · left; rw [Function.update_of_ne h]; exact h8
      · right; right
        refine ⟨?_, ?_, ?_, h8.2.2.2.1, fun a ha hal => ?_⟩
        · rw [Function.update_of_ne h]; exact h8.1
        · rw [Function.update_of_ne h]; exact h8.2.1
        · rw [Function.update_of_ne h]; exact h8.2.2.1
        · by_cases h9 : a = k
          · subst h9; rw [Function.update_self]; linarith [h8.2.2.2.1, hb.1]
          · rw [Function.update_of_ne h9]; exact h8.2.2.2.2 a ha hal
  · -- the way out from the axis
    obtain ⟨h1, h2, h3, h4, h5⟩ := id h0
    have hb := seg_between hq h2
    have hy : q 1 = p k 1 := by
      obtain ⟨t, -, -, -, h6⟩ := mem_seg.1 hq; rw [h6, h3]; ring
    have hj : j < m := by
      rcases hc.le.lt_or_eq with h | h
      · exact h
      · subst h
        obtain ⟨i, hi, e⟩ := hc.done hT hI hk
        have := hT.deep i hi; rw [e] at this; linarith
    obtain ⟨hc', hM'⟩ := fill_same (tgt := tgt) (s := s) (δ := δ) hc
      (hT.not_front hj (by linarith)) (hT.not_front hj (q := q) (by linarith))
      fun l hl _ hlk e => by have := h5 l hl hlk; rw [e] at this; linarith [hb.2]
    refine ⟨M, le_rfl, hRup (hRm _ _ hb.1 (hR k hk)) rfl, j, hc', by rw [hM, hM'],
      fun l hl => ?_⟩
    by_cases h : l = k
    · subst h
      refine Or.inr (Or.inr ⟨?_, ?_, ?_, h4, fun a ha hal => ?_⟩)
      · rw [Function.update_self]; linarith [hb.1]
      · rw [Function.update_self]; exact hb.2
      · rw [Function.update_self, hy]; exact h3
      · rw [Function.update_of_ne hal]; exact h5 a ha hal
    · rcases hp l hl with h6 | ⟨-, h6 | h6⟩ | h6
      · left; rw [Function.update_of_ne h]; exact h6
      · refine Or.inr (Or.inl ⟨hj, Or.inl ⟨?_, ?_, ?_, fun a ha ha' hal => ?_⟩⟩)
        · rw [Function.update_of_ne h]; exact h6.1
        · rw [Function.update_of_ne h]; exact h6.2.1
        · rw [Function.update_of_ne h]; exact h6.2.2.1
        · rw [Function.update_of_ne h]
          by_cases h7 : a = k
          · subst h7; rw [Function.update_self]
            exact ⟨by linarith [hb.2], Or.inl (hb.2.trans_lt (h5 l hl h))⟩
          · rw [Function.update_of_ne h7] at ha' ⊢; exact h6.2.2.2 a ha ha' hal
      · refine Or.inr (Or.inl ⟨hj, Or.inr ⟨?_, ?_, h6.2.2.1, ?_, fun a ha ha' hal h8 => ?_,
          fun a ha ha' hal => ?_, fun i hi => ?_⟩⟩)
        · rw [Function.update_of_ne h]; exact h6.1
        · rw [Function.update_of_ne h]; exact h6.2.1
        · rw [Function.update_of_ne h]; exact h6.2.2.2.1
        · rw [Function.update_of_ne h]
          by_cases h7 : a = k
          · subst h7; rw [Function.update_self] at h8; linarith [hb.2]
          · rw [Function.update_of_ne h7] at ha' h8 ⊢; exact h6.2.2.2.2.1 a ha ha' hal h8
        · rw [Function.update_of_ne h]
          by_cases h7 : a = k
          · subst h7; rw [Function.update_self]
            intro h9
            have := (seg_between (seg_symm' h9) h6.2.2.2.1.le).1
            linarith [hb.2, h6.2.2.1]
          · rw [Function.update_of_ne h7] at ha' ⊢; exact h6.2.2.2.2.2.1 a ha ha' hal
        · rw [Function.update_of_ne h]; exact h6.2.2.2.2.2.2 i hi
      · have h7 := h6.2.2.2.2 k hk (Ne.symm h)
        have h8 := h5 l hl h
        linarith [h6.2.1]

/-- **A Look of a robot named by the rule** gives it a way that keeps the invariant, and the
measure falls. -/
theorem fill_look (hT : TgOK tg m s) (hs : Sgn s) (hδ : 0 < δ) {Rg : ℝ → Prop} {M : MM}
    (h : FillInv I p tgt tg s m g δ Rg M) (hI : I.card = g * m) {i : Fin n} (hi : i ∈ I)
    (hidle : p i = tgt i) {z w : P} (hr : SideRule tg m g s (I.image p) (p i) z)
    (hw : w ∈ segment ℝ (p i) z) (hwz : w = z ∨ δ ≤ dist (p i) w) :
    ∃ M' < M, FillInv I p (Function.update tgt i w) tg s m g δ Rg M' := by
  obtain ⟨hR, j, hc, hM, hp⟩ := h
  obtain ⟨j', hj', hx, hr⟩ := hr
  obtain rfl := hc.idx_eq hT hI hj'
  have hj := hj'.1
  have hif : p i ∉ front tg j' := (Finset.mem_sdiff.1 hx).2
  have hmem : ∀ l ∈ I, p l ∉ front tg j' → p l ∈ I.image p \ front tg j' := fun l hl hl' =>
    Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ hl, hl'⟩
  have hne : ∀ l ∈ I, p l ∉ front tg j' → l ≠ i → p l ≠ p i := fun l hl hl' hli e =>
    hli (hc.apart l hl i hi hl' hif e)
  have hoth : ∀ l ∈ I, l ≠ i → p l = tgt l ∨ ExtK I p tgt s l := fun l hl hli => by
    rcases hp l hl with h | ⟨-, h | h⟩ | h
    · exact Or.inl h
    · have h1 := h.2.2.2 i hi hif (Ne.symm hli)
      rcases hr with ⟨-, h2, -⟩ | ⟨h2, -⟩
      · exact (h1.2.asymm (h2 _ (hmem l hl h.1) (hne l hl h.1 hli))).elim
      · linarith [h1.1]
    · rcases hr with ⟨h2, -⟩ | ⟨h2, h3, -⟩
      · linarith [h2 _ (hmem l hl h.1), h.2.1]
      · exact ((h3 _ (hmem l hl h.1) h.2.1 (hne l hl h.1 hli)).asymm
          (h.2.2.2.2.1 i hi hif (Ne.symm hli) h2)).elim
    · exact Or.inr h
  -- the ways of the others are not changed
  have hpend : ∀ l ∈ I, l ≠ i → p l = Function.update tgt i w l ∨
      ExtK I p (Function.update tgt i w) s l := fun l hl hli => by
    unfold ExtK; rw [Function.update_of_ne hli]; exact hoth l hl hli
  have hiR : i ∈ Rem I p tgt tg j' := Finset.mem_filter.2
    ⟨hi, hif, fun e => hif (mem_front.2 ⟨j', le_rfl, by rw [hidle, e]⟩)⟩
  have hout : ∀ l ∈ Outs I p tgt tg s j', l ≠ i → l ∈ I ∧ p l ∉ front tg j' ∧ 1 < s * p l 0 :=
    fun l hl hli => by
      simp only [Outs, Rem, Finset.mem_filter] at hl
      rcases hoth l hl.1.1 hli with h | h
      · exact ⟨hl.1.1, hl.1.2.1, h ▸ hl.2⟩
      · linarith [h.2.2.2.1, hl.2]
  have hRem : w ≠ tg j' → Rem I p (Function.update tgt i w) tg j' = Rem I p tgt tg j' :=
    fun hwj => Finset.filter_congr fun l _ => by
      by_cases hli : l = i
      · subst hli; rw [Function.update_self]
        exact ⟨fun _ => (Finset.mem_filter.1 hiR).2, fun h => ⟨h.1, hwj⟩⟩
      · rw [Function.update_of_ne hli]
  have hcase : (z = tg j' ∧ s * p i 0 < s * tg j' 0 ∧ ∀ l ∈ I, p l ∉ front tg j' → l ≠ i →
        s * p l 0 ≤ 1 ∧ KLt s (p l) (p i)) ∨
      (1 < s * p i 0 ∧ (∀ l ∈ I, p l ∉ front tg j' → l ≠ i → 1 < s * p l 0 →
          KLt s (p i) (p l)) ∧
        ¬ (s * p i 0 < s * tg j' 0 ∧
          ∀ w ∈ I.image p \ front tg j', w ≠ p i → s * w 0 ≤ 1) ∧
        Clear (I.image p ∪ front tg j') (p i) z ∧ s * z 0 = 1 ∧
        |z 1 - p i 1| ≤ |z 0 - p i 0|) := by
    rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2, ⟨h3, h4, h5⟩ | ⟨h3, h4⟩⟩
    · exact Or.inl ⟨h3, by linarith [h1 _ hx, hT.deep j' hj], fun l hl hl' hli =>
        ⟨h1 _ (hmem l hl hl'), h2 _ (hmem l hl hl') (hne l hl hl' hli)⟩⟩
    · refine Or.inl ⟨h5, h3, fun l hl hl' hli => ?_⟩
      have := h4 _ (hmem l hl hl') (hne l hl hl' hli)
      exact ⟨this, Or.inl (by linarith)⟩
    · exact Or.inr ⟨h1, fun l hl hl' hli h5 => h2 _ (hmem l hl hl') h5 (hne l hl hl' hli), h3, h4⟩
  rcases hcase with ⟨rfl, h1, h2⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · -- straight to the current target
    have hLG : LG I p tgt tg s j' := by
      have hsub : Outs I p tgt tg s j' ⊆ {i} := fun l hl => by
        by_contra hli
        rw [Finset.mem_singleton] at hli
        obtain ⟨a, b, c⟩ := hout l hl hli
        linarith [(h2 l a b hli).1]
      refine ⟨(Finset.card_le_card hsub).trans (by simp), fun k hk => ?_⟩
      rw [Finset.mem_singleton.1 (hsub hk), ← hidle]; exact h1
    refine ⟨_, ?_, hR, j', hc, rfl, fun l hl => ?_⟩
    · rw [hM]
      by_cases hwt : w = tg j'
      · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
        have : Rem I p (Function.update tgt i w) tg j' = (Rem I p tgt tg j').erase i := by
          ext l
          simp only [Rem, Finset.mem_filter, Finset.mem_erase]
          by_cases hli : l = i
          · subst hli; simp [hwt]
          · rw [Function.update_of_ne hli]; simp [hli]
        show m - j' + _ < m - j' + _
        rw [this]
        exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hiR) _
      · have hsub : Outs I p (Function.update tgt i w) tg s j' ⊆ {i} := fun l hl => by
          by_contra hli
          rw [Finset.mem_singleton] at hli
          have hl' : l ∈ Outs I p tgt tg s j' := by
            unfold Outs at hl ⊢
            rw [hRem hwt, Finset.mem_filter, Function.update_of_ne hli] at hl
            exact Finset.mem_filter.2 hl
          obtain ⟨a, b, c⟩ := hout l hl' hli
          linarith [(h2 l a b hli).1]
        have hLG' : LG I p (Function.update tgt i w) tg s j' := by
          refine ⟨(Finset.card_le_card hsub).trans (by simp), fun k hk => ?_⟩
          rw [Finset.mem_singleton.1 (hsub hk), Function.update_self]
          exact ((seg_strict hw h1).2).resolve_left hwt
        unfold fillM
        rw [hRem hwt, ite_eq_left hLG, ite_eq_left hLG', ite_eq_left hLG, ite_eq_left hLG']
        refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2
          (Or.inr ⟨rfl, ?_⟩)⟩)
        refine ceil_step hδ (Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
        rw [sum_update hi tgt w (fun q => dist q (tg j')), ← hidle]
        have := dist_add_dist_of_mem_segment hw
        have := hwz.resolve_left hwt
        linarith
    · by_cases hli : l = i
      · subst hli
        refine Or.inr (Or.inl ⟨hj, Or.inl ⟨hif, ?_, h1, h2⟩⟩)
        rw [Function.update_self]; exact hw
      · exact (hpend l hl hli).imp id Or.inr
  · -- back to depth `1`
    have hzp : s * z 0 < s * p i 0 := by rw [h5]; exact h1
    have hwp : w ≠ p i := by
      rintro rfl
      rcases hwz with h | h
      · rw [h] at hzp; exact lt_irrefl _ hzp
      · rw [dist_self] at h; linarith
    have hwb := seg_between (seg_symm' hw) hzp.le
    have hwlt : s * w 0 < s * p i 0 :=
      ((seg_strict (seg_symm' hw) hzp).2).resolve_left hwp
    have h1w : 1 ≤ s * w 0 := by rw [← h5]; exact hwb.1
    have hfr : ∀ r ≤ j', tg r ∉ segment ℝ (p i) w := fun r hr h =>
      h4 _ (Finset.mem_union_right _ (mem_front.2 ⟨r, hr, rfl⟩))
        (fun e => hif (mem_front.2 ⟨r, hr, e⟩)) (seg_sub_left hw h)
    have hwt : w ≠ tg j' := fun h => hfr j' le_rfl (h ▸ right_mem_segment ℝ _ _)
    have hiO : i ∈ Outs I p tgt tg s j' := Finset.mem_filter.2 ⟨hiR, hidle ▸ h1⟩
    have hnLG : ¬ LG I p tgt tg s j' := fun hLG => h3
      ⟨by have := hLG.2 i hiO; rwa [← hidle] at this, fun q hq hqi => by
        obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.1 hq
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq1
        have hli : l ≠ i := by rintro rfl; exact hqi rfl
        by_contra hgt
        push Not at hgt
        have hlt : p l = tgt l := (hoth l hl hli).resolve_right fun h => by
          linarith [h.2.1, h.2.2.2.1]
        have hlO : l ∈ Outs I p tgt tg s j' := Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨hl, hq2, fun e => hq2 (mem_front.2 ⟨j', le_rfl, by
            rw [hlt, e]⟩)⟩, hlt ▸ hgt⟩
        exact hli (Finset.card_le_one.1 hLG.1 l hlO i hiO)⟩
    refine ⟨_, ?_, hR, j', hc, rfl, fun l hl => ?_⟩
    · rw [hM]
      unfold fillM
      rw [hRem hwt, ite_eq_right hnLG, ite_eq_right hnLG]
      refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 ?_⟩)
      by_cases hLG' : LG I p (Function.update tgt i w) tg s j'
      · rw [ite_eq_left hLG', ite_eq_left hLG']
        exact Or.inl (Finset.card_pos.2 ⟨i, hiO⟩)
      · rw [ite_eq_right hLG', ite_eq_right hLG']
        rcases h1w.eq_or_lt with h7 | h7
        · left
          have : Outs I p (Function.update tgt i w) tg s j' ⊆ (Outs I p tgt tg s j').erase i := by
            intro l hl
            unfold Outs at hl ⊢
            rw [hRem hwt, Finset.mem_filter] at hl
            have hli : l ≠ i := by
              rintro rfl; rw [Function.update_self, ← h7] at hl; exact lt_irrefl _ hl.2
            rw [Function.update_of_ne hli] at hl
            exact Finset.mem_erase.2 ⟨hli, Finset.mem_filter.2 hl⟩
          exact (Finset.card_le_card this).trans_lt (Finset.card_erase_lt_of_mem hiO)
        · right
          constructor
          · change Finset.card _ = Finset.card _
            congr 1
            unfold Outs
            rw [hRem hwt]
            refine Finset.filter_congr fun l _ => ?_
            by_cases hli : l = i
            · subst hli; rw [Function.update_self, ← hidle]; exact ⟨fun _ => h1, fun _ => h7⟩
            · rw [Function.update_of_ne hli]
          · refine ceil_step hδ (Finset.sum_nonneg fun _ _ => by positivity) ?_
            rw [sum_update hi tgt w (fun q => 2 * |q 0|), ← hidle]
            have hd : δ ≤ dist (p i) w := hwz.resolve_left fun e => by rw [e, h5] at h7; linarith
            have h8 := slope_step h6 hw hd
            have e1 : |p i 0| = s * p i 0 := hs.abs (by linarith)
            have e2 : |w 0| = s * w 0 := hs.abs (by linarith)
            have e3 : |w 0 - p i 0| = s * p i 0 - s * w 0 := by
              rw [abs_sub_comm, hs.abs (t := p i 0 - w 0) (by rw [mul_sub]; linarith), mul_sub]
            rw [e3] at h8; rw [e1, e2]; linarith
    · by_cases hli : l = i
      · subst hli
        refine Or.inr (Or.inl ⟨hj, Or.inr ⟨hif, h1, ?_, ?_, h2, ?_, ?_⟩⟩)
        · rw [Function.update_self]; exact h1w
        · rw [Function.update_self]; exact hwlt
        · intro a ha ha' hal
          rw [Function.update_self]
          exact fun h => h4 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
            (hne a ha ha' hal) (seg_sub_left hw h)
        · rw [Function.update_self]; exact hfr
      · exact (hpend l hl hli).imp id Or.inr

/-- **When no robot is named, every target is full.** -/
theorem fill_final (hT : TgOK tg m s) (hs : Sgn s) {Rg : ℝ → Prop} {M : MM}
    (h : FillInv I p tgt tg s m g δ Rg M) (hI : I.card = g * m)
    (hno : ∀ i ∈ I, ∀ z, ¬ SideRule tg m g s (I.image p) (p i) z) :
    (∀ i < m, cntAt I p (tg i) = g) ∧ ∀ k ∈ I, ∃ i < m, tg i = p k := by
  obtain ⟨-, j, hc, -, -⟩ := h
  rcases hc.le.lt_or_eq with hj | rfl
  · exfalso
    have h1 := hc.sum hT hI hj
    have h2 := hc.part hj
    have h3 : (j + 1) * g ≤ g * m := by rw [mul_comm g]; exact Nat.mul_le_mul_right _ hj
    have hF : (I.image p \ front tg j).Nonempty := by
      rw [image_sdiff_front, Finset.image_nonempty, ← Finset.card_pos]
      rw [Nat.succ_mul] at h3; omega
    have hidx := hc.idx hT hI hj
    have hall : ∀ x ∈ I.image p \ front tg j, ∀ z, ¬ SideRule tg m g s (I.image p) x z := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hx).1
      exact hno k hk
    rcases ((I.image p \ front tg j).filter fun q => 1 < s * q 0).eq_empty_or_nonempty
      with h4 | h4
    · obtain ⟨x, hx, h5⟩ := exists_kmax hs.ne hF
      refine hall x hx (tg j) ⟨j, hidx, hx, Or.inl ⟨fun w hw => ?_, h5, rfl⟩⟩
      by_contra h6
      have := Finset.mem_filter (p := fun q : P => 1 < s * q 0).2 ⟨hw, lt_of_not_ge h6⟩
      rw [h4] at this; simp at this
    · obtain ⟨x, hx, h5⟩ := exists_kmin hs.ne h4
      obtain ⟨hx, h6⟩ := Finset.mem_filter.1 hx
      have h7 : ∀ w ∈ I.image p \ front tg j, 1 < s * w 0 → w ≠ x → KLt s x w := fun w hw h8 =>
        h5 w (Finset.mem_filter.2 ⟨hw, h8⟩)
      by_cases h8 : s * x 0 < s * tg j 0 ∧ ∀ w ∈ I.image p \ front tg j, w ≠ x → s * w 0 ≤ 1
      · exact hall x hx (tg j) ⟨j, hidx, hx, Or.inr ⟨h6, h7, Or.inl ⟨h8.1, h8.2, rfl⟩⟩⟩
      · have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        obtain ⟨z, hz0, hz1, hz2⟩ := exists_clear (I.image p ∪ front tg j) x (v := s)
          (fun e => by rw [← e, hss] at h6; exact lt_irrefl _ h6)
        exact hall x hx z ⟨j, hidx, hx, Or.inr ⟨h6, h7, Or.inr ⟨h8, hz2, by rw [hz0, hss], hz1⟩⟩⟩
  · exact ⟨hc.full, fun k hk => hc.done hT hI hk⟩

/-- **The side stage starts** from robots that are apart and wait, except for one that is still
on its way out from the axis. -/
theorem fill_init (hT : TgOK tg m s) (hg : 0 < g) {Rg : ℝ → Prop} (hI : I.card = g * m)
    (hR : ∀ k ∈ I, Rg (s * p k 0)) (hinj : ∀ k ∈ I, ∀ l ∈ I, p k = p l → k = l)
    (hp : ∀ k ∈ I, p k = tgt k ∨ ExtK I p tgt s k) :
    ∃ M, FillInv I p tgt tg s m g δ Rg M := by
  have : ∃ j, FillCfg I p tg m g j := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, le_rfl, fun i hi => by omega, fun h => by omega,
        fun k hk l hl _ _ => hinj k hk l hl⟩
    · obtain ⟨j, -, hj⟩ := exists_cfg (p := p) hT hg _ 0 rfl hm (fun i hi => by omega)
        (le_trans (Finset.card_le_one.2 fun k hk l hl => by
          rw [Finset.mem_filter] at hk hl
          exact hinj k hk.1 l hl.1 (hk.2.trans hl.2.symm)) hg)
        fun k hk l hl _ _ => hinj k hk l hl
      exact ⟨j, hj⟩
  obtain ⟨j, hj⟩ := this
  exact ⟨_, hR, j, hj, rfl, fun k hk => (hp k hk).imp id Or.inr⟩

/-- The invariant reads the positions and the stop points of the robots of `I` only. -/
theorem FillInv.congr {Rg : ℝ → Prop} {M : MM} (h : FillInv I p tgt tg s m g δ Rg M)
    {p' tgt' : Fin n → P} (hp : ∀ k ∈ I, p' k = p k) (ht : ∀ k ∈ I, tgt' k = tgt k) :
    FillInv I p' tgt' tg s m g δ Rg M := by
  obtain ⟨hR, j, hc, hM, hk⟩ := h
  have hcnt : ∀ q, cntAt I p' q = cntAt I p q := fun q => by
    unfold cntAt; congr 1; exact Finset.filter_congr fun k hk => by rw [hp k hk]
  have hRem : Rem I p' tgt' tg j = Rem I p tgt tg j :=
    Finset.filter_congr fun k hk => by rw [hp k hk, ht k hk]
  have hO : Outs I p' tgt' tg s j = Outs I p tgt tg s j := by
    unfold Outs; rw [hRem]
    exact Finset.filter_congr fun k hk => by rw [ht k (Finset.mem_filter.1 hk).1]
  have hLG : LG I p' tgt' tg s j ↔ LG I p tgt tg s j := by
    unfold LG; rw [hO]
    refine and_congr Iff.rfl (forall₂_congr fun k hk => ?_)
    rw [ht k (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1]
  refine ⟨fun k hk => by rw [hp k hk]; exact hR k hk, j,
    ⟨hc.le, fun i hi => by rw [hcnt]; exact hc.full i hi, fun h => by rw [hcnt]; exact hc.part h,
      fun k hk l hl => by rw [hp k hk, hp l hl]; exact hc.apart k hk l hl⟩, ?_, fun k hkI => ?_⟩
  · rw [hM]
    unfold fillM
    have e1 : ∑ k ∈ I, dist (tgt' k) (tg j) = ∑ k ∈ I, dist (tgt k) (tg j) :=
      Finset.sum_congr rfl fun k hk => by rw [ht k hk]
    have e2 : ∑ k ∈ I, 2 * |tgt' k 0| = ∑ k ∈ I, 2 * |tgt k 0| :=
      Finset.sum_congr rfl fun k hk => by rw [ht k hk]
    rw [hRem, hO, e1, e2]
    simp only [hLG]
  · have hF : FillK I p tgt tg s j k → FillK I p' tgt' tg s j k := fun h => by
      unfold FillK at *
      rw [hp k hkI, ht k hkI]
      exact ⟨h.1, h.2.1, h.2.2.1, fun l hl => by rw [hp l hl]; exact h.2.2.2 l hl⟩
    have hP : PullK I p tgt tg s j k → PullK I p' tgt' tg s j k := fun h => by
      unfold PullK at *
      rw [hp k hkI, ht k hkI]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun l hl => by
        rw [hp l hl]; exact h.2.2.2.2.1 l hl, fun l hl => by
        rw [hp l hl]; exact h.2.2.2.2.2.1 l hl, h.2.2.2.2.2.2⟩
    have hE : ExtK I p tgt s k → ExtK I p' tgt' s k := fun h => by
      unfold ExtK at *
      rw [hp k hkI, ht k hkI]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun l hl => by
        rw [hp l hl]; exact h.2.2.2.2 l hl⟩
    rw [hp k hkI, ht k hkI]
    exact (hk k hkI).imp id (Or.imp (And.imp id (Or.imp hF hP)) hE)

end

end

end MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver
