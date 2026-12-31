module

public import MobilityMatters.Survey.PartitioningPlane.Rows.KEpf.Solver.Fill
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The axis stage, and the side stage of the whole team (hub task #7084)

In the axis stage (`TInv`) each side sends robots to the axis targets.  The number of robots still
on a side tells how many have gone, so the robots at one point need not be counted.  Each target
takes `g / 2` robots of each side if `g` is even, and `g` robots of the larger side if `g` is odd
(`kap`).  When both sides are down to `g * m` robots the side stage starts (`SInv`).

| content | Lean name | status |
|---|---|---|
| the pictures of the two stages are seen correctly | `SInv.see`, `TInv.see` | PROVED |
| moves keep the invariant or start the side stage | `SInv.move`, `TInv.move` | PROVED |
| a Look lowers the measure | `SInv.look`, `TInv.look` | PROVED |
| the side stage ends with `g` robots at every fixed point | `SInv.final` | PROVED |
| in the axis stage some robot is named | `TInv.final` | PROVED |
| both stages start from a team that stands apart, when their picture is seen | `S_init`, `T_init` | PROVED |
-/

namespace MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver

open Classical
open MobilityMatters.Plane

noncomputable section

/-! ## Pairs of measures, one for each side -/

/-- The measure of the side `s`. -/
def pr (M : MM × MM) (s : ℝ) : MM := if 0 < s then M.1 else M.2

/-- The pair with the measure of the side `s` replaced. -/
def upd (M : MM × MM) (s : ℝ) (m : MM) : MM × MM := if 0 < s then (m, M.2) else (M.1, m)

theorem pr_upd {s : ℝ} (M : MM × MM) (m : MM) : pr (upd M s m) s = m := by
  unfold pr upd; split_ifs <;> rfl

theorem pr_upd_neg {s : ℝ} (hs : Sgn s) (M : MM × MM) (m : MM) :
    pr (upd M s m) (-s) = pr M (-s) := by
  rcases hs with rfl | rfl <;> norm_num [pr, upd]

theorem upd_le {s : ℝ} {M : MM × MM} {m : MM} (h : m ≤ pr M s) : upd M s m ≤ M := by
  unfold pr at h; unfold upd
  split_ifs at h ⊢
  · exact Prod.mk_le_mk.2 ⟨h, le_rfl⟩
  · exact Prod.mk_le_mk.2 ⟨le_rfl, h⟩

theorem upd_lt {s : ℝ} {M : MM × MM} {m : MM} (h : m < pr M s) : upd M s m < M := by
  unfold pr at h; unfold upd
  split_ifs at h ⊢
  · exact Prod.mk_lt_mk.2 (Or.inl ⟨h, le_rfl⟩)
  · exact Prod.mk_lt_mk.2 (Or.inr ⟨le_rfl, h⟩)

/-! ## The robots of a side -/

variable {n : ℕ}

/-- The robots strictly on the side `s`. -/
def IS (s : ℝ) (p : Fin n → P) : Finset (Fin n) := Finset.univ.filter fun k => 0 < s * p k 0

theorem mem_IS {s : ℝ} {p : Fin n → P} {k : Fin n} : k ∈ IS s p ↔ 0 < s * p k 0 := by simp [IS]

theorem not_both {s t : ℝ} (h : 0 < s * t) : ¬ 0 < (-s) * t := by
  rw [neg_mul]; linarith

theorem side_image (p : Fin n → P) (s : ℝ) :
    side (Finset.univ.image p) s = (IS s p).image p := by
  ext q
  simp only [mem_side, Finset.mem_image, Finset.mem_univ, true_and, mem_IS]
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩; exact ⟨k, h, rfl⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨⟨k, rfl⟩, h⟩

/-- A move within the side changes the set of robots of no side. -/
theorem IS_stay {s : ℝ} (hs : Sgn s) {p : Fin n → P} {k : Fin n} {q : P} (h : 0 < s * p k 0)
    (hq : 0 < s * q 0) {r : ℝ} (hr : Sgn r) : IS r (Function.update p k q) = IS r p := by
  ext l
  rw [mem_IS, mem_IS]
  by_cases hl : l = k
  · subst hl; rw [Function.update_self]
    rcases hs.eq_or hr with rfl | rfl
    · exact ⟨fun _ => h, fun _ => hq⟩
    · exact ⟨fun h' => absurd h' (not_both hq), fun h' => absurd h' (not_both h)⟩
  · rw [Function.update_of_ne hl]

/-- A move of a robot of the side `s` onto the axis takes it off its side. -/
theorem IS_leave {p : Fin n → P} {k : Fin n} {q : P} (hq : q 0 = 0) (r : ℝ) :
    IS r (Function.update p k q) = (IS r p).erase k := by
  ext l
  rw [mem_IS, Finset.mem_erase, mem_IS]
  by_cases hl : l = k
  · subst hl; rw [Function.update_self, hq]; simp
  · rw [Function.update_of_ne hl]; simp [hl]

theorem card_three (p : Fin n → P) :
    (IS 1 p).card + (IS (-1) p).card + (Finset.univ.filter fun k => p k 0 = 0).card = n := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun k => p k 0 = 0)
  have h2 : (Finset.univ.filter fun k => ¬ p k 0 = 0) = IS 1 p ∪ IS (-1) p := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_IS, one_mul,
      neg_one_mul]
    constructor
    · intro h; rcases lt_or_gt_of_ne h with h | h
      · right; linarith
      · left; exact h
    · rintro (h | h) h0 <;> linarith
  have h3 : Disjoint (IS 1 p) (IS (-1) p) := Finset.disjoint_left.2 fun k h h' => by
    rw [mem_IS] at h h'; linarith
  rw [h2, Finset.card_union_of_disjoint h3, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- Fixed points as the rule needs them. -/
structure FixOK (T : Fix) : Prop where
  tg : TgOK T.tg T.m 1
  axis0 : ∀ i, T.ax i 0 = 0
  axinj : ∀ i < T.a, ∀ j < T.a, T.ax i = T.ax j → i = j

theorem FixOK.side {T : Fix} (hT : FixOK T) {s : ℝ} (hs : Sgn s) : TgOK (T.tgs s) T.m s := by
  rcases hs with rfl | rfl
  · have : T.tgs 1 = T.tg := by funext i; simp [Fix.tgs]
    rw [this]; exact hT.tg
  · have : T.tgs (-1) = fun i => mu (T.tg i) := by
      funext i; simp only [Fix.tgs]; rw [ite_eq_right (by norm_num)]
    rw [this]
    refine ⟨fun i hi j hj h => hT.tg.inj i hi j hj (mu_inj h), fun i hi => ?_,
      fun i j h hj => ?_⟩
    · have := hT.tg.deep i hi
      rw [mu_zero]; linarith
    · have := hT.tg.anti i j h hj
      simp only [mu_zero]; linarith

section
variable {T : Fix} {g : ℕ} {p tgt : Fin n → P} {δ : ℝ}

/-! ## The side stage of the whole team -/

variable (T g p tgt δ) in
/-- **The invariant of the side stage**: `g` robots wait at every fixed point of the axis, and
each side has as many robots as its targets take. -/
structure SInv (M : MM × MM) : Prop where
  axis : ∀ k, p k 0 = 0 → p k = tgt k ∧ ∃ i < T.a, p k = T.ax i
  cnt : ∀ i < T.a, cntAt Finset.univ p (T.ax i) = g
  card : ∀ s, Sgn s → (IS s p).card = g * T.m
  fill : ∀ s, Sgn s → FillInv (IS s p) p tgt (T.tgs s) s T.m g δ (0 < ·) (pr M s)

/-- Every fixed point has its `g` robots. -/
structure Good (T : Fix) (g : ℕ) (p : Fin n → P) : Prop where
  axis : ∀ i < T.a, cntAt Finset.univ p (T.ax i) = g
  sides : ∀ s, Sgn s → ∀ i < T.m, cntAt Finset.univ p (T.tgs s i) = g
  all : ∀ k, (∃ i < T.a, T.ax i = p k) ∨ ∃ s, Sgn s ∧ ∃ i < T.m, T.tgs s i = p k

theorem mem_ctr_image {p : Fin n → P} {q : P} :
    q ∈ ctr (Finset.univ.image p) ↔ ∃ k, p k = q ∧ q 0 = 0 := by
  simp only [mem_ctr, Finset.mem_image, Finset.mem_univ, true_and, exists_and_right]

theorem SInv.see (hT : FixOK T) (hg : 0 < g) {M : MM × MM} (h : SInv T g p tgt δ M) :
    SSee T g (Finset.univ.image p) := by
  refine ⟨?_, ?_, ?_⟩
  · ext q
    rw [mem_ctr_image]
    constructor
    · rintro ⟨k, rfl, h0⟩
      obtain ⟨-, i, hi, e⟩ := h.axis k h0
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e.symm⟩
    · intro hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
      have := h.cnt i (Finset.mem_range.1 hi)
      obtain ⟨k, hk⟩ := Finset.card_pos.1 (this ▸ hg : 0 < cntAt Finset.univ p (T.ax i))
      exact ⟨k, (Finset.mem_filter.1 hk).2, hT.axis0 i⟩
  · rw [side_image, ← h.card 1 (Or.inl rfl)]; exact Finset.card_image_le
  · rw [side_image, ← h.card (-1) (Or.inr rfl)]; exact Finset.card_image_le

theorem SInv.move (hT : FixOK T) (hg : 0 < g) {M : MM × MM} (h : SInv T g p tgt δ M)
    {k : Fin n} {q : P} (hq : q ∈ segment ℝ (p k) (tgt k)) :
    ∃ M' ≤ M, SInv T g (Function.update p k q) tgt δ M' := by
  by_cases h0 : p k 0 = 0
  · have : q = p k := by rw [← (h.axis k h0).1] at hq; exact seg_self hq
    rw [this, Function.update_eq_self]; exact ⟨M, le_rfl, h⟩
  · obtain ⟨s, hs, hk⟩ := exists_sgn h0
    obtain ⟨m', hm', hF⟩ := fill_move (hT.side hs) hg one_pos (fun a b h h' => h'.trans_le h)
      (h.fill s hs) (h.card s hs) (mem_IS.2 hk) hq
    have hq0 : 0 < s * q 0 := by
      have := hF.1 k (mem_IS.2 hk); rwa [Function.update_self] at this
    have hI : ∀ r, Sgn r → IS r (Function.update p k q) = IS r p := fun r hr => IS_stay hs hk hq0 hr
    refine ⟨upd M s m', upd_le hm', ⟨fun l hl => ?_, fun i hi => ?_, fun r hr => ?_,
      fun r hr => ?_⟩⟩
    · by_cases hlk : l = k
      · subst hlk; rw [Function.update_self] at hl; rw [hl, mul_zero] at hq0
        exact absurd hq0 (lt_irrefl _)
      · rw [Function.update_of_ne hlk] at hl ⊢; exact h.axis l hl
    · rw [← h.cnt i hi]
      unfold cntAt
      congr 1
      refine Finset.filter_congr fun l _ => ?_
      by_cases hlk : l = k
      · subst hlk; rw [Function.update_self]
        constructor
        · rintro rfl; rw [hT.axis0, mul_zero] at hq0; exact absurd hq0 (lt_irrefl _)
        · intro e; rw [e, hT.axis0] at h0; exact absurd rfl h0
      · rw [Function.update_of_ne hlk]
    · rw [hI r hr]; exact h.card r hr
    · rw [hI r hr]
      rcases hs.eq_or hr with rfl | rfl
      · rw [pr_upd]; exact hF
      · rw [pr_upd_neg hs]
        refine (h.fill _ hr).congr (fun l hl => ?_) fun _ _ => rfl
        refine Function.update_of_ne ?_ _ _
        rintro rfl; exact not_both hk (mem_IS.1 hl)

theorem SInv.look (hT : FixOK T) (hg : 0 < g) (hδ : 0 < δ) {M : MM × MM}
    (h : SInv T g p tgt δ M) {i : Fin n} (hidle : p i = tgt i) {z w : P}
    (hr : SymRule T g (Finset.univ.image p) (p i) z)
    (hw : w ∈ segment ℝ (p i) z) (hwz : w = z ∨ δ ≤ dist (p i) w) :
    ∃ M' < M, SInv T g p (Function.update tgt i w) δ M' := by
  have hS := h.see hT hg
  rcases hr with ⟨-, s, hs, hx, hr⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · have hi : 0 < s * p i 0 := (mem_side.1 hx).2
    rw [side_image] at hr
    obtain ⟨m', hm', hF⟩ := fill_look (hT.side hs) hs hδ (h.fill s hs) (h.card s hs)
      (mem_IS.2 hi) hidle hr hw hwz
    refine ⟨upd M s m', upd_lt hm', ⟨fun l hl => ?_, h.cnt, h.card, fun r hr => ?_⟩⟩
    · have : l ≠ i := by rintro rfl; rw [hl, mul_zero] at hi; exact lt_irrefl _ hi
      rw [Function.update_of_ne this]; exact h.axis l hl
    · rcases hs.eq_or hr with rfl | rfl
      · rw [pr_upd]; exact hF
      · rw [pr_upd_neg hs]
        refine (h.fill _ hr).congr (fun _ _ => rfl) fun l hl => ?_
        refine Function.update_of_ne ?_ _ _
        rintro rfl; exact not_both hi (mem_IS.1 hl)
  · exact absurd hS h1
  · exact absurd hS h1

theorem SInv.final (hT : FixOK T) (hg : 0 < g) {M : MM × MM} (h : SInv T g p tgt δ M)
    (hno : ∀ i z, ¬ SymRule T g (Finset.univ.image p) (p i) z) : Good T g p := by
  have hF : ∀ s, Sgn s → _ := fun s hs => fill_final (hT.side hs) hs (h.fill s hs) (h.card s hs)
    fun i hi z hr => hno i z (Or.inl ⟨h.see hT hg, s, hs, by
      rw [side_image]; exact Finset.mem_image_of_mem _ hi, by rw [side_image]; exact hr⟩)
  refine ⟨h.cnt, fun s hs i hi => ?_, fun k => ?_⟩
  · rw [← (hF s hs).1 i hi]
    unfold cntAt
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_IS]
    refine ⟨fun e => ⟨?_, e⟩, fun e => e.2⟩
    rw [e]; linarith [(hT.side hs).deep i hi]
  · by_cases h0 : p k 0 = 0
    · obtain ⟨-, i, hi, e⟩ := h.axis k h0; exact Or.inl ⟨i, hi, e.symm⟩
    · obtain ⟨s, hs, hk⟩ := exists_sgn h0
      exact Or.inr ⟨s, hs, (hF s hs).2 k (mem_IS.2 hk)⟩

/-! ## Arithmetic of the axis stage -/

/-- The robots of a side on axis target `i`, when `G` have gone to the axis and each target takes
`κ` of them. -/
def share (κ G i : ℕ) : ℕ := min κ (G - i * κ)

theorem share_step {κ G : ℕ} (hκ : 0 < κ) (i : ℕ) :
    share κ (G + 1) i = share κ G i + if i = G / κ then 1 else 0 := by
  have h1 : G / κ * κ ≤ G := Nat.div_mul_le_self G κ
  have h2 : G < (G / κ + 1) * κ := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ G hκ
  unfold share
  generalize G / κ = r at h1 h2
  rcases lt_trichotomy i r with h | rfl | h
  · rw [ite_eq_right h.ne]
    have : (i + 1) * κ ≤ r * κ := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this
    generalize i * κ = u at *; generalize r * κ = v at *
    omega
  · rw [ite_eq_left rfl]
    rw [Nat.succ_mul] at h2
    generalize i * κ = u at *
    omega
  · rw [ite_eq_right h.ne']
    have : (r + 1) * κ ≤ i * κ := Nat.mul_le_mul_right _ h
    generalize i * κ = u at *; generalize (r + 1) * κ = v at *
    omega

theorem share_full {κ a i : ℕ} (h : i < a) : share κ (a * κ) i = κ := by
  have : (i + 1) * κ ≤ a * κ := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  unfold share; generalize i * κ = u at *; generalize a * κ = v at *; omega

theorem sum_share (κ : ℕ) : ∀ a G, G ≤ a * κ → ∑ i ∈ Finset.range a, share κ G i = G := by
  intro a
  induction a with
  | zero => intro G h; simp at h; simp [h]
  | succ a ih =>
    intro G h
    rw [Finset.sum_range_succ]
    rcases le_total G (a * κ) with h1 | h1
    · rw [ih G h1]; unfold share; omega
    · have : ∑ i ∈ Finset.range a, share κ G i = a * κ := by
        rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, Finset.card_range, smul_eq_mul]
        have : (i + 1) * κ ≤ a * κ := Nat.mul_le_mul_right _ (Finset.mem_range.1 hi)
        rw [Nat.succ_mul] at this
        unfold share; generalize i * κ = u at *; generalize a * κ = v at *; omega
      rw [this]; unfold share
      rw [Nat.succ_mul] at h
      generalize a * κ = v at *; omega

theorem share_pos {κ G i : ℕ} (h : κ = 0 → G = 0) : 0 < share κ G i ↔ i * κ < G := by
  unfold share
  rcases Nat.eq_zero_or_pos κ with h0 | h0
  · have := h h0; subst h0; subst this; simp
  · generalize i * κ = u; omega

/-- The numbers of the axis stage. -/
structure Nums (T : Fix) (g c₁ c₂ : ℕ) : Prop where
  sum : kap T g c₁ + kap T g c₂ = g
  lo₁ : g * T.m ≤ c₁
  hi₁ : c₁ ≤ g * T.m + T.a * kap T g c₁
  lo₂ : g * T.m ≤ c₂
  hi₂ : c₂ ≤ g * T.m + T.a * kap T g c₂

theorem Nums.symm {c₁ c₂ : ℕ} (h : Nums T g c₁ c₂) : Nums T g c₂ c₁ :=
  ⟨by rw [add_comm]; exact h.sum, h.lo₂, h.hi₂, h.lo₁, h.hi₁⟩

theorem Nums.zero {c₁ c₂ : ℕ} (h : Nums T g c₁ c₂) (h0 : kap T g c₁ = 0) :
    gone T g c₁ = 0 := by
  have := h.hi₁; have := h.lo₁; unfold gone; rw [h0] at *; simp at *; omega

/-- One robot of a side arrives at the axis: the other numbers do not change, unless both sides
are now down to what their targets take. -/
theorem Nums.step {c₁ c₂ : ℕ} (h : Nums T g c₁ c₂) (hc : g * T.m < c₁) :
    0 < kap T g c₁ ∧ gone T g c₁ < T.a * kap T g c₁ ∧
      ((c₁ - 1 = g * T.m ∧ c₂ = g * T.m ∧ gone T g c₁ + 1 = T.a * kap T g c₁ ∧
          gone T g c₂ = T.a * kap T g c₂) ∨
        (¬ (c₁ - 1 = g * T.m ∧ c₂ = g * T.m) ∧ Nums T g (c₁ - 1) c₂ ∧
          kap T g (c₁ - 1) = kap T g c₁ ∧ gone T g (c₁ - 1) = gone T g c₁ + 1)) := by
  have h1 := h.hi₁
  have hk : 0 < kap T g c₁ := by
    rcases Nat.eq_zero_or_pos (kap T g c₁) with h0 | h0
    · rw [h0] at h1; simp at h1; omega
    · exact h0
  refine ⟨hk, by unfold gone; omega, ?_⟩
  by_cases hb : c₁ - 1 = g * T.m ∧ c₂ = g * T.m
  · left; refine ⟨hb.1, hb.2, ?_, ?_⟩ <;> unfold gone <;> omega
  · right
    have hkk : kap T g (c₁ - 1) = kap T g c₁ := by
      by_cases he : Even g
      · simp [kap, he]
      · have h2 : kap T g c₁ = g := by
          simp only [kap, he, ite_false]; exact ite_eq_right (by omega)
        have h3 : kap T g c₂ = 0 := by have := h.sum; omega
        have h4 := h.hi₂; rw [h3] at h4
        have h5 := h.lo₂
        have h6 : c₁ - 1 ≠ g * T.m := fun e => hb ⟨e, by simp at h4; omega⟩
        rw [h2]; simp only [kap, he, ite_false]; exact ite_eq_right (by omega)
    refine ⟨hb, ⟨by rw [hkk]; exact h.sum, by omega, by rw [hkk]; omega, h.lo₂, h.hi₂⟩, hkk, ?_⟩
    unfold gone; rw [hkk]; omega

/-! ## The invariant of the axis stage -/

variable (T g p tgt) in
/-- Robot `k` is on its straight way to the current axis target of the side `s`; it is the robot
of the side closest to the axis. -/
def ToT (s : ℝ) (k : Fin n) : Prop :=
  g * T.m < (IS s p).card ∧ (∀ l ∈ IS s p, l ≠ k → ALt (p k) (p l)) ∧
    tgt k ∈ segment ℝ (p k) (T.ax (gone T g (IS s p).card / kap T g (IS s p).card))

variable (T g δ) in
/-- The measure of a side in the axis stage. -/
def axisM (tgt : Fin n → P) (s : ℝ) : MM :=
  toLex ((IS s tgt).card, toLex (⌈(∑ k ∈ IS s tgt,
    dist (tgt k) (T.ax (gone T g (IS s tgt).card / kap T g (IS s tgt).card))) / δ⌉₊, 0))

variable (T g p tgt δ) in
/-- **The invariant of the axis stage.** -/
structure TInv (M : MM × MM) : Prop where
  nums : Nums T g (IS 1 p).card (IS (-1) p).card
  more : ¬ ((IS 1 p).card = g * T.m ∧ (IS (-1) p).card = g * T.m)
  axis : ∀ k, p k 0 = 0 → p k = tgt k ∧ ∃ i < T.a, p k = T.ax i
  cnt : ∀ i < T.a, cntAt Finset.univ p (T.ax i) =
    share (kap T g (IS 1 p).card) (gone T g (IS 1 p).card) i +
      share (kap T g (IS (-1) p).card) (gone T g (IS (-1) p).card) i
  apart : ∀ k l, p k 0 ≠ 0 → p k = p l → k = l
  pend : ∀ s, Sgn s → ∀ k ∈ IS s p, p k = tgt k ∨ ToT T g p tgt s k ∨ ExtK (IS s p) p tgt s k
  meas : M = (axisM T g δ tgt 1, axisM T g δ tgt (-1))

theorem ExtK.min {s : ℝ} (hs : Sgn s) {k : Fin n} (h : ExtK (IS s p) p tgt s k) :
    ∀ l ∈ IS s p, l ≠ k → ALt (p k) (p l) := fun l hl hlk => by
  have h1 := h.2.2.2.2 l hl hlk
  have h2 := mem_IS.1 hl
  left; rw [hs.abs h.1.le, hs.abs h2.le]; linarith [h.2.1]

variable (T g p tgt) in
/-- The part of the invariant that does not read the measure, on the side `s` and its opposite. -/
theorem TInv.side_nums {M : MM × MM} (h : TInv T g p tgt δ M) {s : ℝ} (hs : Sgn s) :
    Nums T g (IS s p).card (IS (-s) p).card ∧
      ¬ ((IS s p).card = g * T.m ∧ (IS (-s) p).card = g * T.m) ∧
      ∀ i < T.a, cntAt Finset.univ p (T.ax i) =
        share (kap T g (IS s p).card) (gone T g (IS s p).card) i +
          share (kap T g (IS (-s) p).card) (gone T g (IS (-s) p).card) i := by
  rcases hs with rfl | rfl
  · exact ⟨h.nums, h.more, h.cnt⟩
  · rw [neg_neg]
    exact ⟨h.nums.symm, fun h' => h.more h'.symm, fun i hi => by rw [h.cnt i hi, add_comm]⟩

/-- The occupied axis targets are seen as the rule expects them. -/
theorem TInv.see (hT : FixOK T) {M : MM × MM} (h : TInv T g p tgt δ M) :
    TSee T g (Finset.univ.image p) ∧ ¬ SSee T g (Finset.univ.image p) ∧
      ∀ s, Sgn s → (side (Finset.univ.image p) s).card = (IS s p).card := by
  have hc : ∀ s, Sgn s → (side (Finset.univ.image p) s).card = (IS s p).card := fun s hs => by
    rw [side_image]
    refine Finset.card_image_of_injOn fun k hk l _ e => h.apart k l (fun h0 => ?_) e
    have := mem_IS.1 (Finset.mem_coe.1 hk); rw [h0, mul_zero] at this; exact lt_irrefl _ this
  have h1 := hc 1 (Or.inl rfl); have h2 := hc (-1) (Or.inr rfl)
  refine ⟨?_, ?_, hc⟩
  · unfold TSee
    rw [h1, h2]
    refine ⟨h.nums.sum, ⟨h.nums.lo₁, h.nums.hi₁⟩, ⟨h.nums.lo₂, h.nums.hi₂⟩, ?_⟩
    have hpos : ∀ i < T.a, (0 < cntAt Finset.univ p (T.ax i) ↔
        (i * kap T g (IS 1 p).card < gone T g (IS 1 p).card ∨
          i * kap T g (IS (-1) p).card < gone T g (IS (-1) p).card)) := fun i hi => by
      rw [h.cnt i hi, Nat.add_pos_iff_pos_or_pos, share_pos h.nums.zero, share_pos h.nums.symm.zero]
    ext q
    rw [mem_ctr_image, Finset.mem_image]
    constructor
    · rintro ⟨k, rfl, h0⟩
      obtain ⟨-, i, hi, e⟩ := h.axis k h0
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, (hpos i hi).1 ?_⟩, e.symm⟩
      exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hi, h3⟩ := Finset.mem_filter.1 hi
      obtain ⟨k, hk⟩ := Finset.card_pos.1 ((hpos i (Finset.mem_range.1 hi)).2 h3)
      exact ⟨k, (Finset.mem_filter.1 hk).2, hT.axis0 i⟩
  · rintro ⟨-, h3, h4⟩
    rw [h1] at h3; rw [h2] at h4
    exact h.more ⟨le_antisymm h3 h.nums.lo₁, le_antisymm h4 h.nums.lo₂⟩

/-- Only the robot closest to the axis is under way on a side. -/
theorem TInv.others {M : MM × MM} (h : TInv T g p tgt δ M) {s : ℝ} (hs : Sgn s) {k : Fin n}
    (hk : k ∈ IS s p) (hmin : ∀ l ∈ IS s p, l ≠ k → ALt (p k) (p l)) :
    ∀ l ∈ IS s p, l ≠ k → p l = tgt l := fun l hl hlk => by
  rcases h.pend s hs l hl with h1 | h1 | h1
  · exact h1
  · exact ((hmin l hl hlk).asymm (h1.2.1 k hk (Ne.symm hlk))).elim
  · exact ((hmin l hl hlk).asymm (h1.min hs k hk (Ne.symm hlk))).elim

/-- A move within its side of the robot closest to the axis. -/
theorem TInv.stay (hT : FixOK T) {M : MM × MM} (h : TInv T g p tgt δ M) {s : ℝ} (hs : Sgn s)
    {k : Fin n} (hk : 0 < s * p k 0) {q : P} (hq : 0 < s * q 0)
    (hmin : ∀ l ∈ IS s p, l ≠ k → ALt (p k) (p l))
    (hmin' : ∀ l ∈ IS s p, l ≠ k → ALt q (p l))
    (hpk : ToT T g (Function.update p k q) tgt s k ∨
      ExtK (IS s p) (Function.update p k q) tgt s k) :
    TInv T g (Function.update p k q) tgt δ M := by
  have hI : ∀ r, Sgn r → IS r (Function.update p k q) = IS r p := fun r hr => IS_stay hs hk hq hr
  have h1 := hI 1 (Or.inl rfl); have h2 := hI (-1) (Or.inr rfl)
  have hoth := h.others hs (mem_IS.2 hk) hmin
  have hq0 : q 0 ≠ 0 := fun e => by rw [e, mul_zero] at hq; exact lt_irrefl _ hq
  have hk0 : p k 0 ≠ 0 := fun e => by rw [e, mul_zero] at hk; exact lt_irrefl _ hk
  have hneq : ∀ l, l ≠ k → p l ≠ q := fun l hl e => by
    have := hmin' l (mem_IS.2 (by rw [e]; exact hq)) hl
    rw [e] at this; exact this.asymm this
  refine ⟨by rw [h1, h2]; exact h.nums, by rw [h1, h2]; exact h.more, fun l hl => ?_,
    fun i hi => ?_, fun a b ha e => ?_, fun r hr l hl => ?_, h.meas⟩
  · by_cases hlk : l = k
    · subst hlk; rw [Function.update_self] at hl; exact absurd hl hq0
    · rw [Function.update_of_ne hlk] at hl ⊢; exact h.axis l hl
  · rw [h1, h2, ← h.cnt i hi]
    unfold cntAt
    congr 1
    refine Finset.filter_congr fun l _ => ?_
    by_cases hlk : l = k
    · subst hlk; rw [Function.update_self]
      exact ⟨fun e => absurd (by rw [e]; exact hT.axis0 i) hq0,
        fun e => absurd (by rw [e]; exact hT.axis0 i) hk0⟩
    · rw [Function.update_of_ne hlk]
  · by_cases hak : a = k <;> by_cases hbk : b = k
    · rw [hak, hbk]
    · subst hak; rw [Function.update_self, Function.update_of_ne hbk] at e
      exact absurd e.symm (hneq b hbk)
    · subst hbk; rw [Function.update_self, Function.update_of_ne hak] at e
      exact absurd e (hneq a hak)
    · rw [Function.update_of_ne hak] at ha e; rw [Function.update_of_ne hbk] at e
      exact h.apart a b ha e
  · rw [hI r hr] at hl ⊢
    by_cases hlk : l = k
    · subst hlk
      have : r = s := (hs.eq_or hr).resolve_right fun e => by
        rw [e] at hl; exact not_both hk (mem_IS.1 hl)
      subst this; exact Or.inr hpk
    · rcases hs.eq_or hr with rfl | rfl
      · left; rw [Function.update_of_ne hlk]; exact hoth l hl hlk
      · have hkn : k ∉ IS (-s) p := fun h' => not_both hk (mem_IS.1 h')
        have hu : ∀ a ∈ IS (-s) p, Function.update p k q a = p a := fun a ha =>
          Function.update_of_ne (by rintro rfl; exact hkn ha) _ _
        rcases h.pend _ hr l hl with h3 | h3 | h3
        · left; rw [hu l hl]; exact h3
        · right; left
          unfold ToT; rw [hI _ hr, hu l hl]
          exact ⟨h3.1, fun a ha => by rw [hu a ha]; exact h3.2.1 a ha, h3.2.2⟩
        · right; right
          unfold ExtK; rw [hu l hl]
          exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, fun a ha => by
            rw [hu a ha]; exact h3.2.2.2.2 a ha⟩

/-- The side stage starts from a team with the right numbers. -/
theorem SInv.start (hT : FixOK T) (hg : 0 < g)
    (haxis : ∀ k, p k 0 = 0 → p k = tgt k ∧ ∃ i < T.a, p k = T.ax i)
    (hcnt : ∀ i < T.a, cntAt Finset.univ p (T.ax i) = g)
    (hcard : ∀ s, Sgn s → (IS s p).card = g * T.m)
    (hap : ∀ k l, p k 0 ≠ 0 → p k = p l → k = l)
    (hp : ∀ s, Sgn s → ∀ k ∈ IS s p, p k = tgt k ∨ ExtK (IS s p) p tgt s k) :
    ∃ M, SInv T g p tgt δ M := by
  have hF : ∀ s, Sgn s → ∃ M, FillInv (IS s p) p tgt (T.tgs s) s T.m g δ (0 < ·) M := fun s hs =>
    fill_init (hT.side hs) hg (hcard s hs) (fun k hk => mem_IS.1 hk)
      (fun k hk l _ e => hap k l (fun h0 => by
        have := mem_IS.1 hk; rw [h0, mul_zero] at this; exact lt_irrefl _ this) e) (hp s hs)
  obtain ⟨M₁, h1⟩ := hF 1 (Or.inl rfl)
  obtain ⟨M₂, h2⟩ := hF (-1) (Or.inr rfl)
  refine ⟨(M₁, M₂), haxis, hcnt, hcard, fun s hs => ?_⟩
  rcases hs with rfl | rfl
  · simpa [pr] using h1
  · have : pr (M₁, M₂) (-1) = M₂ := by unfold pr; exact ite_eq_right (by norm_num)
    rw [this]; exact h2

/-- **Moves keep the invariant of the axis stage, or start the side stage.** -/
theorem TInv.move (hT : FixOK T) (hg : 0 < g) {M : MM × MM} (h : TInv T g p tgt δ M)
    {k : Fin n} {q : P} (hq : q ∈ segment ℝ (p k) (tgt k)) :
    TInv T g (Function.update p k q) tgt δ M ∨
      ∃ M', SInv T g (Function.update p k q) tgt δ M' := by
  by_cases h0 : p k 0 = 0
  · have : q = p k := by rw [← (h.axis k h0).1] at hq; exact seg_self hq
    rw [this, Function.update_eq_self]; exact Or.inl h
  obtain ⟨s, hs, hk⟩ := exists_sgn h0
  rcases h.pend s hs k (mem_IS.2 hk) with h1 | h1 | h1
  · have : q = p k := by rw [← h1] at hq; exact seg_self hq
    rw [this, Function.update_eq_self]; exact Or.inl h
  · obtain ⟨h2, h3, h4⟩ := id h1
    have hq' := seg_sub_left h4 hq
    have hax := hT.axis0 (gone T g (IS s p).card / kap T g (IS s p).card)
    have hd : s * T.ax (gone T g (IS s p).card / kap T g (IS s p).card) 0 < s * p k 0 := by
      rw [hax, mul_zero]; exact hk
    have hb := seg_strict (seg_symm' hq') hd
    rcases hb.1 with h5 | h5
    · -- the robot reaches its target
      have ht : tgt k = q := by
        have := seg_reach (s := -s) h4 (by simp only [neg_mul]; linarith) (h5 ▸ hq)
        rw [this, h5]
      have hq0 : q 0 = 0 := by rw [h5]; exact hax
      obtain ⟨n1, n2, n3⟩ := h.side_nums T g p tgt hs
      have hoth := h.others hs (mem_IS.2 hk) h3
      have hIs : (IS s (Function.update p k q)).card = (IS s p).card - 1 := by
        rw [IS_leave hq0, Finset.card_erase_of_mem (mem_IS.2 hk)]
      have hkn : k ∉ IS (-s) p := fun h' => not_both hk (mem_IS.1 h')
      have hIn : IS (-s) (Function.update p k q) = IS (-s) p := by
        rw [IS_leave hq0, Finset.erase_eq_of_notMem hkn]
      obtain ⟨m1, m2, m3⟩ := n1.step h2
      have hr : gone T g (IS s p).card / kap T g (IS s p).card < T.a :=
        (Nat.div_lt_iff_lt_mul m1).2 m2
      have hcnt : ∀ i < T.a, cntAt Finset.univ (Function.update p k q) (T.ax i) =
          share (kap T g (IS s p).card) (gone T g (IS s p).card + 1) i +
            share (kap T g (IS (-s) p).card) (gone T g (IS (-s) p).card) i := fun i hi => by
        rw [share_step m1, add_right_comm, ← n3 i hi]
        unfold cntAt
        by_cases hir : i = gone T g (IS s p).card / kap T g (IS s p).card
        · rw [ite_eq_left hir]
          have : (Finset.univ.filter fun l => Function.update p k q l = T.ax i) =
              insert k (Finset.univ.filter fun l => p l = T.ax i) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hlk : l = k
            · subst hlk; rw [Function.update_self, h5, hir]; simp
            · rw [Function.update_of_ne hlk]; simp [hlk]
          rw [this, Finset.card_insert_of_notMem]
          intro h'
          exact h0 (by rw [(Finset.mem_filter.1 h').2]; exact hT.axis0 i)
        · rw [ite_eq_right hir, add_zero]
          congr 1
          refine Finset.filter_congr fun l _ => ?_
          by_cases hlk : l = k
          · subst hlk; rw [Function.update_self, h5]
            exact ⟨fun e => absurd (hT.axinj _ hr i hi e).symm hir,
              fun e => absurd (by rw [e]; exact hT.axis0 i) h0⟩
          · rw [Function.update_of_ne hlk]
      have haxis : ∀ l, Function.update p k q l 0 = 0 →
          Function.update p k q l = tgt l ∧ ∃ i < T.a, Function.update p k q l = T.ax i :=
        fun l hl => by
          by_cases hlk : l = k
          · subst hlk; rw [Function.update_self]; exact ⟨ht.symm, _, hr, h5⟩
          · rw [Function.update_of_ne hlk] at hl ⊢; exact h.axis l hl
      have hap : ∀ a b, Function.update p k q a 0 ≠ 0 →
          Function.update p k q a = Function.update p k q b → a = b := fun a b ha e => by
        have hak : a ≠ k := by rintro rfl; rw [Function.update_self] at ha; exact ha hq0
        have hbk : b ≠ k := by rintro rfl; rw [e, Function.update_self] at ha; exact ha hq0
        rw [Function.update_of_ne hak] at ha e; rw [Function.update_of_ne hbk] at e
        exact h.apart a b ha e
      have hpend : ∀ r, Sgn r → ∀ l ∈ IS r (Function.update p k q),
          Function.update p k q l = tgt l ∨
            (r = -s ∧ ToT T g (Function.update p k q) tgt r l) ∨
            ExtK (IS r (Function.update p k q)) (Function.update p k q) tgt r l :=
        fun r hr l hl => by
          rcases hs.eq_or hr with rfl | rfl
          · rw [IS_leave hq0] at hl
            obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hl
            left; rw [Function.update_of_ne h6]; exact hoth l h7 h6
          · rw [hIn] at hl ⊢
            have hu : ∀ a ∈ IS (-s) p, Function.update p k q a = p a := fun a ha =>
              Function.update_of_ne (by rintro rfl; exact hkn ha) _ _
            rcases h.pend _ hr l hl with h6 | h6 | h6
            · left; rw [hu l hl]; exact h6
            · right; left
              unfold ToT; rw [hIn, hu l hl]
              exact ⟨rfl, h6.1, fun a ha => by rw [hu a ha]; exact h6.2.1 a ha, h6.2.2⟩
            · right; right
              unfold ExtK; rw [hu l hl]
              exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, fun a ha => by
                rw [hu a ha]; exact h6.2.2.2.2 a ha⟩
      rcases m3 with ⟨m4, m5, m6, m7⟩ | ⟨m4, m5, m6, m7⟩
      · right
        have hcard : ∀ r, Sgn r → (IS r (Function.update p k q)).card = g * T.m := fun r hr => by
          rcases hs.eq_or hr with rfl | rfl
          · rw [hIs]; exact m4
          · rw [hIn]; exact m5
        refine SInv.start hT hg haxis (fun i hi => ?_) hcard hap fun r hr l hl => ?_
        · rw [hcnt i hi, m6, m7, share_full hi, share_full hi]; exact n1.sum
        · rcases hpend r hr l hl with h6 | ⟨-, h6⟩ | h6
          · exact Or.inl h6
          · have := h6.1; rw [hcard r hr] at this; exact absurd this (lt_irrefl _)
          · exact Or.inr h6
      · left
        have hN : Nums T g (IS s (Function.update p k q)).card
            (IS (-s) (Function.update p k q)).card := by rw [hIs, hIn]; exact m5
        have hB : ¬ ((IS s (Function.update p k q)).card = g * T.m ∧
            (IS (-s) (Function.update p k q)).card = g * T.m) := by rw [hIs, hIn]; exact m4
        have hC : ∀ i < T.a, cntAt Finset.univ (Function.update p k q) (T.ax i) =
            share (kap T g (IS s (Function.update p k q)).card)
                (gone T g (IS s (Function.update p k q)).card) i +
              share (kap T g (IS (-s) (Function.update p k q)).card)
                (gone T g (IS (-s) (Function.update p k q)).card) i := fun i hi => by
          rw [hcnt i hi, hIs, hIn, m6, m7]
        have hP : ∀ r, Sgn r → ∀ l ∈ IS r (Function.update p k q),
            Function.update p k q l = tgt l ∨ ToT T g (Function.update p k q) tgt r l ∨
              ExtK (IS r (Function.update p k q)) (Function.update p k q) tgt r l :=
          fun r hr l hl => (hpend r hr l hl).imp id (Or.imp And.right id)
        rcases hs with rfl | rfl
        · exact ⟨hN, hB, haxis, hC, hap, hP, h.meas⟩
        · rw [neg_neg] at hN hB
          refine ⟨hN.symm, fun h' => hB h'.symm, haxis, fun i hi => ?_, hap, hP, h.meas⟩
          have := hC i hi; rw [neg_neg] at this; rw [this, add_comm]
    · -- the robot is still on its side
      left
      rw [hax, mul_zero] at h5
      have hmin' : ∀ l ∈ IS s p, l ≠ k → ALt q (p l) := fun l hl hlk => by
        rcases hb.2 with h6 | h6
        · rw [h6]; exact h3 l hl hlk
        · rcases h3 l hl hlk with h7 | h7
          · left; rw [hs.abs h5.le]; rw [hs.abs hk.le] at h7; exact h6.trans h7
          · left; rw [hs.abs h5.le, ← h7.1, hs.abs hk.le]; exact h6
      refine h.stay hT hs hk h5 h3 hmin' (Or.inl ⟨?_, ?_, ?_⟩)
      · rw [IS_stay hs hk h5 hs]; exact h2
      · rw [IS_stay hs hk h5 hs]
        intro l hl hlk
        rw [Function.update_self, Function.update_of_ne hlk]; exact hmin' l hl hlk
      · rw [IS_stay hs hk h5 hs, Function.update_self]; exact seg_rest h4 hq
  · -- on its way out from the axis
    left
    obtain ⟨h2, h3, h4, h5, h6⟩ := id h1
    have hb := seg_between hq h3
    have hq0 : 0 < s * q 0 := h2.trans_le hb.1
    have hy : q 1 = p k 1 := by
      obtain ⟨t, -, -, -, h7⟩ := mem_seg.1 hq; rw [h7, h4]; ring
    refine h.stay hT hs hk hq0 (h1.min hs) (fun l hl hlk => ?_) (Or.inr ⟨?_, ?_, ?_, h5, ?_⟩)
    · left; rw [hs.abs hq0.le, hs.abs (mem_IS.1 hl).le]; linarith [h6 l hl hlk, hb.2]
    · rw [Function.update_self]; exact hq0
    · rw [Function.update_self]; exact hb.2
    · rw [Function.update_self, hy]; exact h4
    · intro l hl hlk; rw [Function.update_of_ne hlk]; exact h6 l hl hlk

/-- The robots that will stand on a side are those that stand there and are not under way to the
axis. -/
theorem TInv.tgt_side (hT : FixOK T) {M : MM × MM} (h : TInv T g p tgt δ M) {s : ℝ}
    (hs : Sgn s) {l : Fin n} (hl : 0 < s * tgt l 0) : 0 < s * p l 0 := by
  by_cases h0 : p l 0 = 0
  · rwa [(h.axis l h0).1]
  · obtain ⟨r, hr, hk⟩ := exists_sgn h0
    rcases hs.eq_or hr with rfl | rfl
    · exact hk
    · exfalso
      have : 0 ≤ (-s) * tgt l 0 := by
        rcases h.pend _ hr l (mem_IS.2 hk) with h1 | h1 | h1
        · rw [← h1]; exact hk.le
        · have := (seg_between (s := -s) (seg_symm' h1.2.2)
            (by rw [hT.axis0, mul_zero]; exact hk.le)).1
          rwa [hT.axis0, mul_zero] at this
        · linarith [h1.2.1]
      rw [neg_mul] at this; linarith

/-- **A Look in the axis stage**: the measure falls. -/
theorem TInv.look (hT : FixOK T) (hδ : 0 < δ) {M : MM × MM} (h : TInv T g p tgt δ M)
    {i : Fin n} (hidle : p i = tgt i) {z w : P}
    (hr : SymRule T g (Finset.univ.image p) (p i) z)
    (hw : w ∈ segment ℝ (p i) z) (hwz : w = z ∨ δ ≤ dist (p i) w) :
    ∃ M' < M, TInv T g p (Function.update tgt i w) δ M' := by
  obtain ⟨hs1, hs2, hsc⟩ := h.see hT
  rcases hr with ⟨h1, -⟩ | ⟨-, -, s, hs, hx, hc, hmin, hz⟩ | ⟨-, h1, -⟩
  · exact absurd h1 hs2
  · rw [hsc s hs] at hc hz
    have hi : 0 < s * p i 0 := (mem_side.1 hx).2
    have hmin' : ∀ l ∈ IS s p, l ≠ i → ALt (p i) (p l) := fun l hl hli =>
      hmin _ (by rw [side_image]; exact Finset.mem_image_of_mem _ hl)
        fun e => hli (h.apart l i (fun h0 => by
          have := mem_IS.1 hl; rw [h0, mul_zero] at this; exact lt_irrefl _ this) e)
    have hoth := h.others hs (mem_IS.2 hi) hmin'
    have hz0 : z 0 = 0 := by rw [hz]; exact hT.axis0 _
    have hwb := seg_strict (s := s) (seg_symm' hw) (by rw [hz0, mul_zero]; exact hi)
    have hw0 : 0 ≤ s * w 0 := by
      rcases hwb.1 with h1 | h1
      · rw [h1, hz0, mul_zero]
      · rw [hz0, mul_zero] at h1; exact h1.le
    have hIt : IS s tgt = IS s p := by
      ext l; rw [mem_IS, mem_IS]
      refine ⟨h.tgt_side hT hs, fun hl => ?_⟩
      by_cases hli : l = i
      · rw [hli, ← hidle]; exact hi
      · rw [← hoth l (mem_IS.2 hl) hli]; exact hl
    have hneg : axisM T g δ (Function.update tgt i w) (-s) = axisM T g δ tgt (-s) := by
      have hIn : IS (-s) (Function.update tgt i w) = IS (-s) tgt := by
        ext l; rw [mem_IS, mem_IS]
        by_cases hli : l = i
        · subst hli; rw [Function.update_self, ← hidle]
          exact ⟨fun h' => by rw [neg_mul] at h'; linarith, fun h' => absurd h' (not_both hi)⟩
        · rw [Function.update_of_ne hli]
      unfold axisM
      rw [hIn, Finset.sum_congr rfl fun l hl => ?_]
      rw [Function.update_of_ne]
      rintro rfl; exact not_both hi (by have := mem_IS.1 hl; rwa [← hidle] at this)
    have hlt : axisM T g δ (Function.update tgt i w) s < axisM T g δ tgt s := by
      unfold axisM
      rcases hw0.eq_or_lt with h1 | h1
      · have hw00 : w 0 = 0 := by
          rcases mul_eq_zero.1 h1.symm with h2 | h2
          · exact absurd h2 hs.ne
          · exact h2
        refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
        show (IS s (Function.update tgt i w)).card < (IS s tgt).card
        rw [IS_leave hw00]
        exact Finset.card_erase_lt_of_mem (by rw [hIt]; exact mem_IS.2 hi)
      · rw [IS_stay hs (by rw [← hidle]; exact hi) h1 hs]
        refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)⟩)
        refine ceil_step hδ (Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
        rw [sum_update (by rw [hIt]; exact mem_IS.2 hi) tgt w (fun q => dist q (T.ax _)), ← hidle,
          hIt, ← hz]
        have := dist_add_dist_of_mem_segment hw
        have := hwz.resolve_left fun e => by rw [e, hz0, mul_zero] at h1; exact lt_irrefl _ h1
        linarith
    refine ⟨(axisM T g δ (Function.update tgt i w) 1, axisM T g δ (Function.update tgt i w) (-1)),
      ?_, h.nums, h.more, fun l hl => ?_, h.cnt, h.apart, fun r hr l hl => ?_, rfl⟩
    · rw [h.meas]
      rcases hs with rfl | rfl
      · exact Prod.mk_lt_mk.2 (Or.inl ⟨hlt, hneg.le⟩)
      · rw [neg_neg] at hneg; exact Prod.mk_lt_mk.2 (Or.inr ⟨hneg.le, hlt⟩)
    · have : l ≠ i := by rintro rfl; rw [hl, mul_zero] at hi; exact lt_irrefl _ hi
      rw [Function.update_of_ne this]; exact h.axis l hl
    · by_cases hli : l = i
      · subst hli
        have : r = s := (hs.eq_or hr).resolve_right fun e => by
          rw [e] at hl; exact not_both hi (mem_IS.1 hl)
        subst this
        right; left
        refine ⟨hc, hmin', ?_⟩
        rw [Function.update_self, ← hz]; exact hw
      · unfold ToT ExtK
        rw [Function.update_of_ne hli]; exact h.pend r hr l hl
  · exact absurd hs1 h1

/-- In the axis stage some robot is named. -/
theorem TInv.final (hT : FixOK T) {M : MM × MM} (h : TInv T g p tgt δ M)
    (hno : ∀ i z, ¬ SymRule T g (Finset.univ.image p) (p i) z) : False := by
  obtain ⟨hs1, hs2, hsc⟩ := h.see hT
  have : ∃ s, Sgn s ∧ g * T.m < (IS s p).card := by
    by_contra hne
    push Not at hne
    exact h.more ⟨le_antisymm (hne 1 (Or.inl rfl)) h.nums.lo₁,
      le_antisymm (hne (-1) (Or.inr rfl)) h.nums.lo₂⟩
  obtain ⟨s, hs, hc⟩ := this
  obtain ⟨x, hx, hmin⟩ := exists_amin (V := side (Finset.univ.image p) s)
    (Finset.card_pos.1 (by rw [hsc s hs]; omega)) fun a ha b hb e => by
      have h1 := (mem_side.1 ha).2; have h2 := (mem_side.1 hb).2
      rw [e, mu_zero, mul_neg] at h2; linarith
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (mem_side.1 hx).1
  exact hno k _ (Or.inr (Or.inl ⟨hs2, hs1, s, hs, hx, by rw [hsc s hs]; exact hc, hmin, rfl⟩))

/-! ## Entering the two stages from a team that stands apart -/

theorem card_side_inj (hinj : Function.Injective p) (s : ℝ) :
    (side (Finset.univ.image p) s).card = (IS s p).card := by
  rw [side_image, Finset.card_image_of_injective _ hinj]

theorem card_ctr_inj (hinj : Function.Injective p) :
    (ctr (Finset.univ.image p)).card = (Finset.univ.filter fun k => p k 0 = 0).card := by
  have : ctr (Finset.univ.image p) = (Finset.univ.filter fun k => p k 0 = 0).image p := by
    ext q
    simp only [mem_ctr_image, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl, h⟩; exact ⟨k, h, rfl⟩
    · rintro ⟨k, h, rfl⟩; exact ⟨k, rfl, h⟩
  rw [this, Finset.card_image_of_injective _ hinj]

theorem cnt_inj (hinj : Function.Injective p) (q : P) :
    cntAt Finset.univ p q = if q ∈ Finset.univ.image p then 1 else 0 := by
  unfold cntAt
  split_ifs with h
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
    refine Finset.card_eq_one.2 ⟨k, ?_⟩
    ext l; simp [hinj.eq_iff]
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ e => h ?_)
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, e⟩

/-- **The side stage starts** when its picture is seen and the robots stand apart. -/
theorem S_init (hT : FixOK T) (hg : 0 < g) (hn : n = g * (2 * T.m + T.a))
    (hinj : Function.Injective p) (hsee : SSee T g (Finset.univ.image p))
    (hax : ∀ k, p k 0 = 0 → p k = tgt k)
    (hp : ∀ s, Sgn s → ∀ k ∈ IS s p, p k = tgt k ∨ ExtK (IS s p) p tgt s k) :
    ∃ M, SInv T g p tgt δ M := by
  obtain ⟨h1, h2, h3⟩ := hsee
  have hO : (ctr (Finset.univ.image p)).card = T.a := by
    rw [h1, Fix.axis, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact hT.axinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e
  rw [card_side_inj hinj] at h2 h3
  have h4 := card_three p
  rw [← card_ctr_inj hinj, hO] at h4
  have h5 : T.a ≤ g * T.a := Nat.le_mul_of_pos_left _ hg
  have h6 : n = 2 * (g * T.m) + g * T.a := by rw [hn]; ring
  have hc1 : (IS 1 p).card = g * T.m := by omega
  have hc2 : (IS (-1) p).card = g * T.m := by omega
  have ha : g * T.a = T.a := by omega
  refine SInv.start hT hg (fun k h0 => ⟨hax k h0, ?_⟩) (fun i hi => ?_) (fun s hs => ?_)
    (fun k l _ e => hinj e) hp
  · have : p k ∈ T.axis := h1 ▸ mem_ctr_image.2 ⟨k, rfl, h0⟩
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
    exact ⟨i, Finset.mem_range.1 hi, e.symm⟩
  · have : T.ax i ∈ ctr (Finset.univ.image p) :=
      h1 ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
    rw [cnt_inj hinj, ite_eq_left (mem_ctr.1 this).1]
    exact (Nat.eq_of_mul_eq_mul_right (m := T.a) (by omega) (by rw [ha, one_mul])).symm
  · rcases hs with rfl | rfl
    · exact hc1
    · exact hc2

/-- **The axis stage starts** when its picture is seen and the robots stand apart. -/
theorem T_init (hT : FixOK T) (hg : 0 < g) (hn : n = g * (2 * T.m + T.a))
    (hinj : Function.Injective p) (hsee : TSee T g (Finset.univ.image p))
    (hns : ¬ SSee T g (Finset.univ.image p))
    (hax : ∀ k, p k 0 = 0 → p k = tgt k)
    (hp : ∀ s, Sgn s → ∀ k ∈ IS s p, p k = tgt k ∨ ExtK (IS s p) p tgt s k) :
    ∃ M, TInv T g p tgt δ M := by
  unfold TSee at hsee
  unfold SSee at hns
  rw [card_side_inj hinj, card_side_inj hinj] at hsee hns
  obtain ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hsee
  have hN : Nums T g (IS 1 p).card (IS (-1) p).card := ⟨h1, h2, h3, h4, h5⟩
  have hinjOn : ∀ J : Finset ℕ, J ⊆ Finset.range T.a → Set.InjOn T.ax J := fun J hJ i hi j hj e =>
    hT.axinj i (Finset.mem_range.1 (hJ hi)) j (Finset.mem_range.1 (hJ hj)) e
  have hcnt : ∀ i ∈ Finset.range T.a, cntAt Finset.univ p (T.ax i) ≤
      share (kap T g (IS 1 p).card) (gone T g (IS 1 p).card) i +
        share (kap T g (IS (-1) p).card) (gone T g (IS (-1) p).card) i := fun i hi => by
    rw [cnt_inj hinj]
    split_ifs with h
    · have : T.ax i ∈ ctr (Finset.univ.image p) := mem_ctr.2 ⟨h, hT.axis0 i⟩
      rw [h6] at this
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 this
      obtain ⟨hj, h7⟩ := Finset.mem_filter.1 hj
      rw [hT.axinj j (Finset.mem_range.1 hj) i (Finset.mem_range.1 hi) e] at h7
      rw [← share_pos hN.zero, ← share_pos hN.symm.zero, ← Nat.add_pos_iff_pos_or_pos] at h7
      exact h7
    · exact Nat.zero_le _
  have hsum : ∑ i ∈ Finset.range T.a, cntAt Finset.univ p (T.ax i) =
      ∑ i ∈ Finset.range T.a, (share (kap T g (IS 1 p).card) (gone T g (IS 1 p).card) i +
        share (kap T g (IS (-1) p).card) (gone T g (IS (-1) p).card) i) := by
    rw [Finset.sum_add_distrib, sum_share _ _ _ (by unfold gone; omega),
      sum_share _ _ _ (by unfold gone; omega)]
    have h7 : ∑ i ∈ Finset.range T.a, cntAt Finset.univ p (T.ax i) =
        (ctr (Finset.univ.image p)).card := by
      simp only [cnt_inj hinj]
      rw [← Finset.card_filter, ← Finset.card_image_of_injOn (hinjOn _ (Finset.filter_subset _ _))]
      congr 1
      ext q
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact mem_ctr.2 ⟨(Finset.mem_filter.1 hi).2, hT.axis0 i⟩
      · intro hq
        have hq' := hq
        rw [h6] at hq'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq'
        exact ⟨i, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, (mem_ctr.1 hq).1⟩, rfl⟩
    have h8 := card_three p
    have h9 : n = 2 * (g * T.m) + T.a * g := by rw [hn]; ring
    have h10 : T.a * kap T g (IS 1 p).card + T.a * kap T g (IS (-1) p).card = T.a * g := by
      rw [← mul_add, h1]
    rw [h7, card_ctr_inj hinj]
    unfold gone; omega
  have heq := (Finset.sum_eq_sum_iff_of_le hcnt).1 hsum
  refine ⟨_, hN, fun h => ?_, fun k h0 => ⟨hax k h0, ?_⟩, fun i hi => heq i (Finset.mem_range.2 hi),
    fun k l _ e => hinj e, fun s hs k hk => (hp s hs k hk).imp id Or.inr, rfl⟩
  · refine hns ⟨?_, h.1.le, h.2.le⟩
    rw [h6, Fix.axis]
    congr 1
    refine Finset.filter_eq_self.2 fun i hi => ?_
    have h7 : i + 1 ≤ T.a := Finset.mem_range.1 hi
    have hk : 0 < kap T g (IS 1 p).card ∨ 0 < kap T g (IS (-1) p).card := by omega
    have h8 : ∀ c, c = g * T.m → 0 < kap T g c → i * kap T g c < gone T g c := fun c hc h9 => by
      have := Nat.mul_le_mul_right (kap T g c) h7
      rw [Nat.succ_mul] at this
      unfold gone; omega
    exact hk.imp (h8 _ h.1) (h8 _ h.2)
  · have : p k ∈ ctr (Finset.univ.image p) := mem_ctr_image.2 ⟨k, rfl, h0⟩
    rw [h6] at this
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
    exact ⟨i, Finset.mem_range.1 (Finset.mem_filter.1 hi).1, e.symm⟩

end

end

end MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver
