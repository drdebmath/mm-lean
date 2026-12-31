module

public import MobilityMatters.Survey.PartitioningPlane.Rows.KEpf.Solver.Axis

@[expose] public section

/-!
# The balance stage: one robot under way (hub task #7084)

The robots stand apart, and at most one is under way.  **Wherever it is on its way, it is the robot
that the rule names** (`JInv.move`): a robot going out stays a straggler, a robot going in stays
the one closest to the axis on its side, and in the case of equal sides the points without a mirror
image stay the same but for the robot itself.  A way in is clear of all robots, a way out ends
closer to the axis than every other robot, so two robots never meet.

| content | Lean name | status |
|---|---|---|
| the rule names one robot | `BRule.unique` | PROVED |
| some robot is named, unless the picture is symmetric with an empty axis | `exists_named` | PROVED |
| the one-mover invariant along the whole way, or a later stage starts | `JInv.move` | PROVED |
| a Look lowers the measure, or a later stage starts | `JInv.look` | PROVED |
| when no robot is named the team is in place | `JInv.final` | PROVED |
-/

namespace MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver

open Classical
open MobilityMatters.Plane

noncomputable section

/-! ## The rule of the balance stage names one robot -/

theorem Strag.unique {S : Finset P} {v w : P} (hv : Strag S v) (hw : Strag S w) : v = w := by
  by_contra h
  have h1 := hv.2.2.2 w hw.1 hw.2.1 (Ne.symm h)
  have h2 := hw.2.2.2 v hv.1 hv.2.1 h
  linarith [abs_nonneg (v 0), abs_nonneg (w 0)]

theorem Sender.unique {T : Fix} {g : ℕ} {S : Finset P} {s r : ℝ} (hs : Sgn s) (hr : Sgn r)
    (h : Sender (low T g) (side S s).card (side S (-s)).card)
    (h' : Sender (low T g) (side S r).card (side S (-r)).card) : r = s := by
  rcases hs.eq_or hr with rfl | rfl
  · rfl
  · rw [neg_neg] at h'; unfold Sender at h h'; omega

/-- **The balance stage names one robot.** -/
theorem BRule.unique {T : Fix} {g : ℕ} {S : Finset P} {x x' z z' : P} (h : BRule T g S x z)
    (h' : BRule T g S x' z') : x = x' := by
  have heq : ∀ s, Sgn s → (side S 1).card = (side S (-1)).card →
      ¬ Sender (low T g) (side S s).card (side S (-s)).card := fun s hs he hS => by
    rcases hs with rfl | rfl
    · unfold Sender at hS; omega
    · rw [neg_neg] at hS; unfold Sender at hS; omega
  by_contra hne
  rcases h with ⟨h0, h1, h2, h3, -⟩ | ⟨h0, s, hs, h1, h2⟩ | ⟨h0, h2⟩ <;>
    rcases h' with ⟨k0, k1, k2, k3, -⟩ | ⟨k0, r, hr, k1, k2⟩ | ⟨k0, k2⟩
  · exact (h3 _ k2 (Ne.symm hne)).asymm (k3 _ h2 hne)
  · exact heq r hr h1 k1
  · exact k0 h0
  · exact heq s hs k1 h1
  · obtain rfl := Sender.unique hs hr h1 k1
    rcases h2 with ⟨a1, a2, a3, -⟩ | ⟨a1, a2, -⟩ <;> rcases k2 with ⟨b1, b2, b3, -⟩ | ⟨b1, b2, -⟩
    · exact (a3 _ b2 (Ne.symm hne)).asymm (b3 _ a2 hne)
    · exact not_both (a1 _ b1) b2
    · exact not_both (b1 _ a1) a2
    · exact hne (a1.unique b1)
  · exact k0 h0
  · exact h0 k0
  · exact h0 k0
  · rcases h2 with ⟨a1, -⟩ | ⟨a1, a2, a3, -⟩ <;> rcases k2 with ⟨b1, -⟩ | ⟨b1, b2, b3, -⟩
    · exact hne (a1.unique b1)
    · exact b1 _ a1
    · exact a1 _ b1
    · exact hne (pt_ext (by rw [(mem_ctr.1 a2).2, (mem_ctr.1 b2).2])
        (le_antisymm (b3 _ a2) (a3 _ b2)))

/-- A move out exists. -/
theorem exists_out (S : Finset P) {s : ℝ} (hs : Sgn s) (x : P) : ∃ z, OutTo S s x z := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have key : ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → (∀ w ∈ S, w 0 ≠ 0 → w ≠ x → 2 * d ≤ |w 0|) →
      (d = 1 / 2 ∨ ∃ w ∈ S, w 0 ≠ 0 ∧ w ≠ x ∧ 2 * d = |w 0|) → ∃ z, OutTo S s x z := by
    intro d h0 h1 h2 h3
    have hz : (!₂[s * d, x 1] : P) 0 = s * d := by simp
    have hd : s * (s * d) = d := by rw [← mul_assoc, hss, one_mul]
    have ha : |(!₂[s * d, x 1] : P) 0| = d := by
      rw [hz, hs.abs (by rw [hd]; exact h0.le), hd]
    exact ⟨!₂[s * d, x 1], by simp, by rw [hz, hd]; exact h0, by rw [ha]; exact h1,
      by rw [ha]; exact h2, by rw [ha]; exact h3⟩
  rcases (S.filter fun w => w 0 ≠ 0 ∧ w ≠ x).eq_empty_or_nonempty with h | h
  · refine key (1 / 2) (by norm_num) le_rfl (fun w hw h0 hx => ?_) (Or.inl rfl)
    have : w ∈ S.filter fun w => w 0 ≠ 0 ∧ w ≠ x := Finset.mem_filter.2 ⟨hw, h0, hx⟩
    rw [h] at this; simp at this
  · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (fun w : P => |w 0|) h
    obtain ⟨hu, hu0, hux⟩ := Finset.mem_filter.1 hu
    have hmin' : ∀ w ∈ S, w 0 ≠ 0 → w ≠ x → |u 0| ≤ |w 0| := fun w hw h0 hx =>
      hmin w (Finset.mem_filter.2 ⟨hw, h0, hx⟩)
    rcases le_total 1 |u 0| with h1 | h1
    · exact key (1 / 2) (by norm_num) le_rfl (fun w hw h0 hx => by
        linarith [hmin' w hw h0 hx]) (Or.inl rfl)
    · exact key (|u 0| / 2) (by linarith [abs_pos.2 hu0]) (by linarith) (fun w hw h0 hx => by
        linarith [hmin' w hw h0 hx]) (Or.inr ⟨u, hu, hu0, hux, by ring⟩)

theorem exists_in (T : Fix) (S : Finset P) {x : P} (hx : x 0 ≠ 0) : ∃ z, InTo T S x z :=
  exists_clear _ x (Ne.symm hx)

theorem exists_sender {h c₁ c₂ : ℕ} (hne : c₁ ≠ c₂) : Sender h c₁ c₂ ∨ Sender h c₂ c₁ := by
  unfold Sender; omega

theorem exists_sender' {T : Fix} {g : ℕ} {S : Finset P}
    (hne : (side S 1).card ≠ (side S (-1)).card) :
    ∃ s, Sgn s ∧ Sender (low T g) (side S s).card (side S (-s)).card := by
  rcases exists_sender (h := low T g) hne with h | h
  · exact ⟨1, Or.inl rfl, h⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_neg]; exact h⟩

theorem Strag.min {S : Finset P} {v : P} (h : Strag S v) :
    ∀ w ∈ S, w 0 ≠ 0 → w ≠ v → ALt v w := fun w hw h0 hne => by
  left; linarith [h.2.2.2 w hw h0 hne, abs_nonneg (v 0)]

theorem side_ne {S : Finset P} {s : ℝ} {p : P} (h : p ∈ side S s) : p 0 ≠ 0 := fun h0 => by
  have := (mem_side.1 h).2; rw [h0, mul_zero] at this; exact lt_irrefl _ this

/-- **A straggler is named**, unless the sides are equal and the axis is empty. -/
theorem Strag.named {T : Fix} {g : ℕ} {S : Finset P} {v : P} (h : Strag S v)
    (hne : ¬ (ctr S = ∅ ∧ (side S 1).card = (side S (-1)).card)) : ∃ z, BRule T g S v z := by
  by_cases h0 : ctr S = ∅
  · obtain ⟨s, hs, hS⟩ := exists_sender' (T := T) (g := g) fun h1 => hne ⟨h0, h1⟩
    obtain ⟨r, hr, hv⟩ := exists_sgn h.2.1
    rcases hs.eq_or hr with rfl | rfl
    · obtain ⟨z, hz⟩ := exists_in T S h.2.1
      exact ⟨z, Or.inr (Or.inl ⟨h0, r, hr, hS, Or.inl ⟨fun w hw => by rw [hw.unique h]; exact hv,
        mem_side.2 ⟨h.1, hv⟩, fun w hw hwv => h.min w (mem_side.1 hw).1 (side_ne hw) hwv, hz⟩⟩)⟩
    · obtain ⟨z, hz⟩ := exists_out S hr v
      exact ⟨z, Or.inr (Or.inl ⟨h0, s, hs, hS, Or.inr ⟨h, hv, hz⟩⟩)⟩
  · obtain ⟨r, hr, hv⟩ := exists_sgn h.2.1
    obtain ⟨z, hz⟩ := exists_out S hr v
    exact ⟨z, Or.inr (Or.inr ⟨h0, Or.inl ⟨h, r, hr, hv, hz⟩⟩)⟩

/-- **Some robot is named**, unless the picture is symmetric with an empty axis. -/
theorem exists_named {T : Fix} {g : ℕ} {S : Finset P}
    (h : ctr S = ∅ → (side S 1).card = (side S (-1)).card → (Asy S).Nonempty) :
    ∃ x ∈ S, ∃ z, BRule T g S x z := by
  by_cases h0 : ctr S = ∅
  · by_cases h1 : (side S 1).card = (side S (-1)).card
    · obtain ⟨x, hx, hmin⟩ := exists_amin (h h0 h1) fun p hp q hq e => by
        rw [e] at hq
        exact absurd (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hp).2.2
      obtain ⟨z, hz⟩ := exists_in T S (Finset.mem_filter.1 hx).2.1
      exact ⟨x, (Finset.mem_filter.1 hx).1, z, Or.inl ⟨h0, h1, hx, hmin, hz⟩⟩
    · by_cases h2 : ∃ v, Strag S v
      · obtain ⟨v, hv⟩ := h2
        exact ⟨v, hv.1, hv.named fun h' => h1 h'.2⟩
      · obtain ⟨s, hs, hS⟩ := exists_sender' (T := T) (g := g) h1
        have hpos : 0 < (side S s).card := by unfold Sender at hS; omega
        obtain ⟨x, hx, hmin⟩ := exists_amin (Finset.card_pos.1 hpos) fun a ha b hb e => by
          have h1 := (mem_side.1 ha).2; have h2 := (mem_side.1 hb).2
          rw [e, mu_zero, mul_neg] at h2; linarith
        obtain ⟨z, hz⟩ := exists_in T S (side_ne hx)
        exact ⟨x, (mem_side.1 hx).1, z, Or.inr (Or.inl ⟨h0, s, hs, hS,
          Or.inl ⟨fun v hv => absurd ⟨v, hv⟩ h2, hx, hmin, hz⟩⟩)⟩
  · by_cases h2 : ∃ v, Strag S v
    · obtain ⟨v, hv⟩ := h2
      exact ⟨v, hv.1, hv.named fun h' => h0 h'.1⟩
    · obtain ⟨x, hx, hmax⟩ := (ctr S).exists_max_image (fun p => p 1)
        (Finset.nonempty_iff_ne_empty.2 h0)
      have : ∃ s, Sgn s ∧ Recv (low T g) (side S s).card (side S (-s)).card := by
        have : Recv (low T g) (side S 1).card (side S (-1)).card ∨
            Recv (low T g) (side S (-1)).card (side S 1).card := by unfold Recv; omega
        rcases this with h | h
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨-1, Or.inr rfl, by rw [neg_neg]; exact h⟩
      obtain ⟨s, hs, hR⟩ := this
      obtain ⟨z, hz⟩ := exists_out S hs x
      exact ⟨x, (mem_ctr.1 hx).1, z, Or.inr (Or.inr ⟨h0, Or.inr
        ⟨fun v hv => h2 ⟨v, hv⟩, hx, hmax, s, hs, hR, hz⟩⟩)⟩

/-! ## Numbers of the balance stage -/

theorem low_n {T : Fix} {g n : ℕ} (hn : n = g * (2 * T.m + T.a)) : 2 * low T g ≤ n := by
  have h1 : n = 2 * (g * T.m) + T.a * g := by rw [hn]; ring
  unfold low
  split_ifs with h
  · have h2 : T.a * g = T.a * (g / 2) + T.a * (g / 2) := by
      rw [← mul_add]; congr 1; obtain ⟨r, rfl⟩ := h; omega
    omega
  · simp; omega

/-- With an empty axis and the two numbers that the balance stage aims at, a later stage is
seen. -/
theorem ready {T : Fix} {g n c₁ c₂ : ℕ} (hg : 0 < g) (hn : n = g * (2 * T.m + T.a))
    (h1 : c₁ = low T g) (h2 : c₁ + c₂ = n) : SF T g ∅ c₁ c₂ ∨ TF T g ∅ c₁ c₂ := by
  have h3 : n = 2 * (g * T.m) + T.a * g := by rw [hn]; ring
  by_cases he : Even g
  · right
    have h4 : T.a * g = T.a * (g / 2) + T.a * (g / 2) := by
      rw [← mul_add]; congr 1; obtain ⟨r, rfl⟩ := he; omega
    have hk : ∀ c, kap T g c = g / 2 := fun c => by simp [kap, he]
    have hl : low T g = g * T.m + T.a * (g / 2) := by simp [low, he]
    refine ⟨by rw [hk, hk]; obtain ⟨r, rfl⟩ := he; omega, ?_, ?_, ?_⟩
    · rw [hk]; omega
    · rw [hk]; omega
    · symm; rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
      intro i _; unfold gone; rw [hk, hk]; omega
  · have hl : low T g = g * T.m := by simp [low, he]
    rcases Nat.eq_zero_or_pos T.a with ha | ha
    · left
      rw [ha] at h3
      exact ⟨by simp [Fix.axis, ha], by omega, by omega⟩
    · right
      have h5 : 0 < T.a * g := Nat.mul_pos ha hg
      have hk1 : kap T g c₁ = 0 := by
        simp only [kap, he, ite_false]; exact ite_eq_left (by omega)
      have hk2 : kap T g c₂ = g := by
        simp only [kap, he, ite_false]; exact ite_eq_right (by omega)
      refine ⟨by rw [hk1, hk2, zero_add], ?_, ?_, ?_⟩
      · rw [hk1]; omega
      · rw [hk2]; omega
      · symm; rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
        intro i _; unfold gone; rw [hk1, hk2]; omega

section
variable {n : ℕ} {T : Fix} {g : ℕ} {p tgt : Fin n → P} {δ : ℝ}

/-- The robots on the axis. -/
def AX (p : Fin n → P) : Finset (Fin n) := Finset.univ.filter fun k => p k 0 = 0

theorem mem_AX {p : Fin n → P} {k : Fin n} : k ∈ AX p ↔ p k 0 = 0 := by simp [AX]

theorem card_sides (p : Fin n → P) {s : ℝ} (hs : Sgn s) :
    (IS s p).card + (IS (-s) p).card + (AX p).card = n := by
  have := card_three p
  rcases hs with rfl | rfl
  · exact this
  · rw [neg_neg, add_comm (IS (-1) p).card]; exact this

theorem ctr_empty : ctr (Finset.univ.image p) = ∅ ↔ (AX p).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h k hk; exact h (p k) (mem_ctr_image.2 ⟨k, rfl, mem_AX.1 hk⟩)
  · intro h q hq
    obtain ⟨k, rfl, h0⟩ := mem_ctr_image.1 hq
    exact h k (mem_AX.2 h0)

variable (T g p) in
/-- The balance stage is seen. -/
def BSee : Prop := ¬ SSee T g (Finset.univ.image p) ∧ ¬ TSee T g (Finset.univ.image p)

variable (p) in
/-- The axis is empty and the sides have equal numbers. -/
def Eqv : Prop := (AX p).card = 0 ∧ (IS 1 p).card = (IS (-1) p).card

theorem Eqv.sgn (h : Eqv p) {s : ℝ} (hs : Sgn s) : (IS s p).card = (IS (-s) p).card := by
  rcases hs with rfl | rfl
  · exact h.2
  · rw [neg_neg]; exact h.2.symm

/-- In the balance stage the numbers are not yet the wanted ones. -/
theorem BSee.not_ready (hg : 0 < g) (hn : n = g * (2 * T.m + T.a)) (hinj : Function.Injective p)
    (h : BSee T g p) (h0 : (AX p).card = 0) {s : ℝ} (hs : Sgn s) :
    (IS s p).card ≠ low T g := fun h1 => by
  have h2 := card_sides p hs
  have h3 := ready (T := T) (c₂ := (IS (-s) p).card) hg hn h1 (by omega)
  unfold BSee SSee TSee at h
  rw [card_side_inj hinj, card_side_inj hinj, ctr_empty.2 h0] at h
  rcases hs with rfl | rfl
  · exact h3.elim h.1 h.2
  · rw [neg_neg] at h3
    exact h3.elim (fun h' => h.1 h'.symm) fun h' => h.2 h'.symm

/-- The stage that is seen depends on the numbers of the sides and the points of the axis only. -/
theorem BSee.congr {p' : Fin n → P} (hi : Function.Injective p) (hi' : Function.Injective p')
    (hI : ∀ r, Sgn r → IS r p' = IS r p)
    (hc : ctr (Finset.univ.image p') = ctr (Finset.univ.image p)) (h : BSee T g p) :
    BSee T g p' := by
  unfold BSee SSee TSee at *
  rw [card_side_inj hi', card_side_inj hi', hc, hI 1 (Or.inl rfl), hI (-1) (Or.inr rfl)]
  rwa [card_side_inj hi, card_side_inj hi] at h

theorem AX_stay {k : Fin n} {q : P} (h : p k 0 ≠ 0) (hq : q 0 ≠ 0) :
    AX (Function.update p k q) = AX p := by
  ext l; rw [mem_AX, mem_AX]
  by_cases hl : l = k
  · subst hl; rw [Function.update_self]; exact ⟨fun h' => absurd h' hq, fun h' => absurd h' h⟩
  · rw [Function.update_of_ne hl]

theorem ctr_stay {k : Fin n} {q : P} (h : p k 0 ≠ 0) (hq : q 0 ≠ 0) :
    ctr (Finset.univ.image (Function.update p k q)) = ctr (Finset.univ.image p) := by
  ext a; rw [mem_ctr_image, mem_ctr_image]
  constructor
  · rintro ⟨l, rfl, h0⟩
    have hl : l ≠ k := by rintro rfl; rw [Function.update_self] at h0; exact hq h0
    rw [Function.update_of_ne hl] at h0 ⊢; exact ⟨l, rfl, h0⟩
  · rintro ⟨l, rfl, h0⟩
    have hl : l ≠ k := by rintro rfl; exact h h0
    exact ⟨l, Function.update_of_ne hl _ _, h0⟩

theorem inj_update {k : Fin n} {q : P} (hinj : Function.Injective p) (h : ∀ l, l ≠ k → p l ≠ q) :
    Function.Injective (Function.update p k q) := by
  intro a b e
  by_cases ha : a = k <;> by_cases hb : b = k
  · rw [ha, hb]
  · subst ha; rw [Function.update_self, Function.update_of_ne hb] at e
    exact absurd e.symm (h b hb)
  · subst hb; rw [Function.update_self, Function.update_of_ne ha] at e
    exact absurd e (h a ha)
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at e; exact hinj e

variable (p) in
/-- Robot `v` is a straggler. -/
def StragR (v : Fin n) : Prop :=
  p v 0 ≠ 0 ∧ |p v 0| < 1 / 2 ∧ ∀ l, l ≠ v → p l 0 ≠ 0 → 2 * |p v 0| < |p l 0|

theorem strag_iff (hinj : Function.Injective p) {v : Fin n} :
    Strag (Finset.univ.image p) (p v) ↔ StragR p v := by
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨h1, h2, fun l hl h0 =>
      h3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) h0 fun e => hl (hinj e)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), h1, h2, fun w hw h0 hwv => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hw
    exact h3 l (fun e => hwv (e ▸ rfl)) h0

/-! ## The invariant of the balance stage -/

variable (T g p) in
/-- Robot `u` is the one named now. -/
def Nm (u : Fin n) : Prop := BSee T g p ∧ ∃ z, BRule T g (Finset.univ.image p) (p u) z

variable (T g p tgt) in
/-- Robot `u` is on its way out to the side `s`; its stop point is less than half as far from the
axis as any other robot. -/
def OutK (s : ℝ) (u : Fin n) : Prop :=
  tgt u 1 = p u 1 ∧ 0 ≤ s * p u 0 ∧ s * p u 0 < s * tgt u 0 ∧ s * tgt u 0 ≤ 1 / 2 ∧
    (∀ l, l ≠ u → p l 0 ≠ 0 → 2 * (s * tgt u 0) ≤ |p l 0|) ∧
    (p u 0 = 0 → Recv (low T g) (IS s p).card (IS (-s) p).card) ∧ (p u 0 ≠ 0 → ¬ Eqv p)

variable (p tgt) in
/-- Robot `u` is on its way in to the axis, which is empty; no robot is on its way, and no mirror
image of a robot if the sides are equal. -/
def InK (s : ℝ) (u : Fin n) : Prop :=
  (AX p).card = 0 ∧ 0 < s * p u 0 ∧ 0 ≤ s * tgt u 0 ∧ s * tgt u 0 < s * p u 0 ∧
    (∀ l, l ≠ u → p l ∉ segment ℝ (p u) (tgt u)) ∧
    (Eqv p → ∀ l, l ≠ u → mu (p l) ∉ segment ℝ (p u) (tgt u))

variable (T g) in
/-- The number of robots too many on the two sides. -/
def exc (q : Fin n → P) : ℕ :=
  (min (IS 1 q).card (IS (-1) q).card - low T g) +
    (max (IS 1 q).card (IS (-1) q).card - (n - low T g))

variable (T g) in
/-- A straggler has to go out. -/
def Flag (q : Fin n → P) : Prop := ∃ v, StragR q v ∧ ((AX q).card ≠ 0 ∨
  ∃ s, Sgn s ∧ Sender (low T g) (IS s q).card (IS (-s) q).card ∧ 0 < (-s) * q v 0)

variable (T g δ) in
/-- The measure of the balance stage. -/
def balM (q : Fin n → P) : MM :=
  toLex (2 * (2 * exc T g q + (AX q).card) + (if Flag T g q then 1 else 0), toLex
    (if Flag T g q then ⌈(∑ k, max 0 (1 / 2 - |q k 0|)) / δ⌉₊ else ⌈(∑ k, 2 * |q k 0|) / δ⌉₊, 0))

variable (T g p tgt) in
/-- **The invariant of the balance stage**: the robots stand apart, and at most one robot is under
way, the one that is named now. -/
structure JInv : Prop where
  inj : Function.Injective p
  asy : BSee T g p → Eqv p → (Asy (Finset.univ.image p)).Nonempty
  pend : (∀ k, p k = tgt k) ∨ ∃ u, (∀ k, k ≠ u → p k = tgt k) ∧ Nm T g p u ∧
    ∃ s, Sgn s ∧ (OutK T g p tgt s u ∨ InK p tgt s u)

theorem Nm.unique (hinj : Function.Injective p) {u v : Fin n} (hu : Nm T g p u)
    (hv : Nm T g p v) : u = v := by
  obtain ⟨-, z, hz⟩ := hu; obtain ⟨-, z', hz'⟩ := hv
  exact hinj (hz.unique hz')

theorem StragR.named (hinj : Function.Injective p) (hb : BSee T g p) (hne : ¬ Eqv p) {u : Fin n}
    (h : StragR p u) : Nm T g p u := by
  refine ⟨hb, ((strag_iff hinj).2 h).named fun h' => hne ⟨ctr_empty.1 h'.1, ?_⟩⟩
  rw [← card_side_inj hinj, ← card_side_inj hinj]; exact h'.2

/-- The counts after a robot has left the axis for the side `s`. -/
theorem IS_enter {s : ℝ} (hs : Sgn s) {k : Fin n} {q : P} (h0 : p k 0 = 0) (hq : 0 < s * q 0) :
    (IS s (Function.update p k q)).card = (IS s p).card + 1 ∧
      IS (-s) (Function.update p k q) = IS (-s) p ∧
      (AX (Function.update p k q)).card + 1 = (AX p).card := by
  have h1 : IS s (Function.update p k q) = insert k (IS s p) := by
    ext l; rw [Finset.mem_insert, mem_IS, mem_IS]
    by_cases hl : l = k
    · subst hl; rw [Function.update_self]; simp [hq]
    · rw [Function.update_of_ne hl]; simp [hl]
  have h2 : IS (-s) (Function.update p k q) = IS (-s) p := by
    ext l; rw [mem_IS, mem_IS]
    by_cases hl : l = k
    · subst hl; rw [Function.update_self, h0, mul_zero]
      exact ⟨fun h => absurd h (not_both hq), fun h => absurd h (lt_irrefl _)⟩
    · rw [Function.update_of_ne hl]
  have h3 : (IS s (Function.update p k q)).card = (IS s p).card + 1 := by
    rw [h1, Finset.card_insert_of_notMem]
    rw [mem_IS, h0, mul_zero]; exact lt_irrefl _
  have h4 := card_sides p hs
  have h5 := card_sides (Function.update p k q) hs
  rw [h2, h3] at h5
  exact ⟨h3, h2, by omega⟩

/-- **Moves keep the invariant of the balance stage, or start a later stage.**  Wherever robot `u`
is on its way, it stays the one that is named. -/
theorem JInv.move (hT : FixOK T) (hg : 0 < g) (hn : n = g * (2 * T.m + T.a))
    (h : JInv T g p tgt) {k : Fin n} {q : P} (hq : q ∈ segment ℝ (p k) (tgt k)) :
    JInv T g (Function.update p k q) tgt ∨
      (∃ M, SInv T g (Function.update p k q) tgt δ M) ∨
      ∃ M, TInv T g (Function.update p k q) tgt δ M := by
  by_cases hqp : q = p k
  · rw [hqp, Function.update_eq_self]; exact Or.inl h
  have hnt : p k ≠ tgt k := fun e => hqp (by rw [← e] at hq; exact seg_self hq)
  rcases h.pend with h1 | ⟨u, h1, hnm, s, hs, h2⟩
  · exact absurd (h1 k) hnt
  obtain rfl : k = u := by by_contra hne; exact hnt (h1 k hne)
  have hidle : ∀ l, l ≠ k → Function.update p k q l = tgt l := fun l hl => by
    rw [Function.update_of_ne hl]; exact h1 l hl
  rcases h2 with ⟨a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
  · -- the way out
    have hb := seg_strict hq a3
    have hq0 : 0 < s * q 0 := a2.trans_lt (hb.1.resolve_left hqp)
    have hq0' : q 0 ≠ 0 := fun e => by rw [e, mul_zero] at hq0; exact lt_irrefl _ hq0
    have hqt : s * q 0 ≤ s * tgt k 0 := (seg_between hq a3.le).2
    have hy : q 1 = p k 1 := by
      obtain ⟨t, -, -, -, h7⟩ := mem_seg.1 hq; rw [h7, a1]; ring
    have hqa : |q 0| = s * q 0 := hs.abs hq0.le
    have hinj : Function.Injective (Function.update p k q) := inj_update h.inj fun l hl e => by
      have := a5 l hl (by rw [e]; exact hq0'); rw [e, hqa] at this; linarith
    have hne : BSee T g (Function.update p k q) → ¬ Eqv (Function.update p k q) := by
      intro hB hE
      by_cases h0 : p k 0 = 0
      · obtain ⟨c1, c2, c3⟩ := IS_enter hs h0 hq0
        have c4 := a6 h0
        have c5 := hE.sgn hs
        rw [c1, c2] at c5
        have c6 := card_sides p hs
        have c7 := hE.1
        have c8 := low_n (T := T) hn
        refine hB.not_ready hg hn hinj hE.1 hs.neg ?_
        rw [c2]; unfold Recv at c4; omega
      · obtain ⟨r, hr, hk⟩ := exists_sgn h0
        have hrs : r = s := (hs.eq_or hr).resolve_right fun e => by
          rw [e] at hk; have := not_both hk; rw [neg_neg] at this
          rcases a2.eq_or_lt with h' | h'
          · rw [neg_mul] at hk; linarith
          · exact this h'
        subst hrs
        refine a7 h0 ⟨?_, ?_⟩
        · have := hE.1; rwa [AX_stay h0 hq0'] at this
        · have := hE.2
          rwa [IS_stay hr hk hq0 (Or.inl rfl), IS_stay hr hk hq0 (Or.inr rfl)] at this
    by_cases hqe : q = tgt k
    · left
      refine ⟨hinj, fun hB hE => absurd hE (hne hB), Or.inl fun l => ?_⟩
      by_cases hl : l = k
      · subst hl; rw [Function.update_self, hqe]
      · exact hidle l hl
    · have hlt := hb.2.resolve_left hqe
      have hext : ∀ r, Sgn r → ∀ l ∈ IS r (Function.update p k q),
          Function.update p k q l = tgt l ∨
            ExtK (IS r (Function.update p k q)) (Function.update p k q) tgt r l :=
        fun r hr l hl => by
          by_cases hlk : l = k
          · subst hlk
            rw [mem_IS, Function.update_self] at hl
            have hrs : r = s := (hs.eq_or hr).resolve_right fun e => by
              rw [e] at hl; exact not_both hq0 hl
            subst hrs
            right
            refine ⟨?_, ?_, ?_, a4, fun a ha hal => ?_⟩
            · rw [Function.update_self]; exact hq0
            · rw [Function.update_self]; exact hqt
            · rw [Function.update_self, hy]; exact a1
            · rw [mem_IS, Function.update_of_ne hal] at ha
              rw [Function.update_of_ne hal]
              have h3 := a5 a hal fun e => by rw [e, mul_zero] at ha; exact lt_irrefl _ ha
              rw [hr.abs ha.le] at h3; linarith
          · exact Or.inl (hidle l hlk)
      have hax : ∀ l, Function.update p k q l 0 = 0 → Function.update p k q l = tgt l :=
        fun l hl => hidle l fun e => by subst e; rw [Function.update_self] at hl; exact hq0' hl
      by_cases hS : SSee T g (Finset.univ.image (Function.update p k q))
      · exact Or.inr (Or.inl (S_init hT hg hn hinj hS hax hext))
      by_cases hTs : TSee T g (Finset.univ.image (Function.update p k q))
      · exact Or.inr (Or.inr (T_init hT hg hn hinj hTs hS hax hext))
      left
      have hB : BSee T g (Function.update p k q) := ⟨hS, hTs⟩
      refine ⟨hinj, fun hB hE => absurd hE (hne hB), Or.inr ⟨k, hidle, ?_, s, hs, Or.inl
        ⟨?_, ?_, ?_, a4, fun l hl h0 => ?_, fun e => ?_, fun _ => hne hB⟩⟩⟩
      · refine StragR.named hinj hB (hne hB) ⟨?_, ?_, fun l hl h0 => ?_⟩
        · rw [Function.update_self]; exact hq0'
        · rw [Function.update_self, hqa]; linarith
        · rw [Function.update_of_ne hl] at h0 ⊢
          rw [Function.update_self, hqa]; linarith [a5 l hl h0]
      · rw [Function.update_self, hy]; exact a1
      · rw [Function.update_self]; exact hq0.le
      · rw [Function.update_self]; exact hlt
      · rw [Function.update_of_ne hl] at h0 ⊢; exact a5 l hl h0
      · rw [Function.update_self] at e; exact absurd e hq0'
  · -- the way in
    left
    have hb := seg_strict (seg_symm' hq) a4
    have hqk : s * q 0 < s * p k 0 := hb.2.resolve_left hqp
    have hk0 : p k 0 ≠ 0 := fun e => by rw [e, mul_zero] at a2; exact lt_irrefl _ a2
    have hinj : Function.Injective (Function.update p k q) :=
      inj_update h.inj fun l hl e => a5 l hl (e ▸ hq)
    have hq00 : 0 ≤ s * q 0 := a3.trans (seg_between (seg_symm' hq) a4.le).1
    -- what the picture shows when the robot is still off the axis
    have hoff : 0 < s * q 0 → (∀ r, Sgn r → IS r (Function.update p k q) = IS r p) ∧
        AX (Function.update p k q) = AX p ∧
        ctr (Finset.univ.image (Function.update p k q)) = ctr (Finset.univ.image p) ∧
        (Eqv (Function.update p k q) → Eqv p) ∧
        (Eqv p → q ∈ Asy (Finset.univ.image (Function.update p k q))) := fun hq0 => by
      have hq0' : q 0 ≠ 0 := fun e => by rw [e, mul_zero] at hq0; exact lt_irrefl _ hq0
      have hI : ∀ r, Sgn r → IS r (Function.update p k q) = IS r p := fun r hr =>
        IS_stay hs a2 hq0 hr
      refine ⟨hI, AX_stay hk0 hq0', ctr_stay hk0 hq0', fun hE => ?_, fun hE => ?_⟩
      · unfold Eqv at *
        rwa [AX_stay hk0 hq0', hI 1 (Or.inl rfl), hI (-1) (Or.inr rfl)] at hE
      · refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_univ _,
          Function.update_self _ _ _⟩, hq0', fun hm => ?_⟩
        obtain ⟨l, -, e⟩ := Finset.mem_image.1 hm
        by_cases hl : l = k
        · subst hl; rw [Function.update_self] at e
          have := congrArg (fun x : P => x 0) e
          simp only [mu_zero] at this
          exact hq0' (by linarith)
        · rw [Function.update_of_ne hl] at e
          exact a6 hE l hl (by rw [e, mu_mu]; exact hq)
    have hasy : BSee T g (Function.update p k q) → Eqv (Function.update p k q) →
        (Asy (Finset.univ.image (Function.update p k q))).Nonempty := fun _ hE => by
      rcases hq00.eq_or_lt with h0 | h0
      · exfalso
        have h0' : q 0 = 0 := by
          rcases mul_eq_zero.1 h0.symm with h2 | h2
          · exact absurd h2 hs.ne
          · exact h2
        have : k ∈ AX (Function.update p k q) := mem_AX.2 (by rw [Function.update_self]; exact h0')
        rw [Finset.card_eq_zero.1 hE.1] at this; simp at this
      · obtain ⟨-, -, -, e1, e2⟩ := hoff h0
        exact ⟨q, e2 (e1 hE)⟩
    by_cases hqe : q = tgt k
    · refine ⟨hinj, hasy, Or.inl fun l => ?_⟩
      by_cases hl : l = k
      · subst hl; rw [Function.update_self, hqe]
      · exact hidle l hl
    · have hlt := hb.1.resolve_left hqe
      have hq0 : 0 < s * q 0 := a3.trans_lt hlt
      have hq0' : q 0 ≠ 0 := fun e => by rw [e, mul_zero] at hq0; exact lt_irrefl _ hq0
      obtain ⟨hI, hA, hc, e1, e2⟩ := hoff hq0
      have hB : BSee T g (Function.update p k q) := hnm.1.congr h.inj hinj hI hc
      have hqa : |q 0| = s * q 0 := hs.abs hq0.le
      have hka : |p k 0| = s * p k 0 := hs.abs a2.le
      have hALt : ∀ w, ALt (p k) w → ALt q w := fun w hw => by
        left; rw [hqa]; rcases hw with hw | ⟨hw, -⟩
        · rw [hka] at hw; exact hqk.trans hw
        · rw [← hw, hka]; exact hqk
      have hcd : ∀ r, Sgn r → (side (Finset.univ.image (Function.update p k q)) r).card =
          (side (Finset.univ.image p) r).card := fun r hr => by
        rw [card_side_inj hinj, card_side_inj h.inj, hI r hr]
      have hmem : ∀ w ∈ Finset.univ.image (Function.update p k q), w ≠ q →
          ∃ l, l ≠ k ∧ p l = w := fun w hw hwq => by
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hw
        have hl : l ≠ k := by rintro rfl; rw [Function.update_self] at hwq; exact hwq rfl
        exact ⟨l, hl, (Function.update_of_ne hl _ _).symm⟩
      have hstr : ∀ v, StragR (Function.update p k q) v → v ≠ k → StragR p v := fun v hv hvk => by
        obtain ⟨b1, b2, b3⟩ := hv
        rw [Function.update_of_ne hvk] at b1 b2 b3
        refine ⟨b1, b2, fun l hl h0 => ?_⟩
        have := b3 l hl
        by_cases hlk : l = k
        · subst hlk; rw [Function.update_self, hqa] at this
          rw [hka]; exact (this hq0').trans hqk
        · rw [Function.update_of_ne hlk] at this; exact this h0
      have hnamed : ∃ z, BRule T g (Finset.univ.image (Function.update p k q)) q z := by
        have hc0 : ctr (Finset.univ.image p) = ∅ := ctr_empty.2 a1
        obtain ⟨-, z, hz⟩ := hnm
        obtain ⟨z', hz'⟩ := exists_in T (Finset.univ.image (Function.update p k q)) hq0'
        rcases hz with ⟨b0, b1, b2, b3, -⟩ | ⟨b0, r, hr, b1, b2⟩ | ⟨b0, -⟩
        · have hE : Eqv p := ⟨a1, by
            rw [← card_side_inj h.inj, ← card_side_inj h.inj]; exact b1⟩
          refine ⟨z', Or.inl ⟨by rw [hc]; exact b0, ?_, e2 hE, fun w hw hwq => ?_, hz'⟩⟩
          · rw [hcd 1 (Or.inl rfl), hcd (-1) (Or.inr rfl)]; exact b1
          · obtain ⟨hw1, hw2, hw3⟩ := Finset.mem_filter.1 hw
            obtain ⟨l, hl, rfl⟩ := hmem w hw1 hwq
            refine hALt _ (b3 _ (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _
              (Finset.mem_univ l), hw2, fun hm => ?_⟩) fun e => hl (h.inj e))
            obtain ⟨a, -, e⟩ := Finset.mem_image.1 hm
            by_cases hak : a = k
            · subst hak
              refine (Finset.mem_filter.1 b2).2.2 ?_
              rw [e, mu_mu]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
            · exact hw3 (Finset.mem_image.2 ⟨a, Finset.mem_univ _, by
                rw [Function.update_of_ne hak]; exact e⟩)
        · rcases b2 with ⟨c1, c2, c3, -⟩ | ⟨c1, c2, -⟩
          · have hrs : r = s := (hs.eq_or hr).resolve_right fun e => by
              rw [e] at c2; exact not_both a2 (mem_side.1 c2).2
            subst hrs
            refine ⟨z', Or.inr (Or.inl ⟨by rw [hc]; exact b0, r, hr, ?_, Or.inl
              ⟨fun v hv => ?_, mem_side.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_univ _,
                Function.update_self _ _ _⟩, hq0⟩, fun w hw hwq => ?_, hz'⟩⟩)⟩
            · rw [hcd r hr, hcd _ hr.neg]; exact b1
            · by_cases hvq : v = q
              · rw [hvq]; exact hq0
              · obtain ⟨l, hl, rfl⟩ := hmem v hv.1 hvq
                refine c1 _ ((strag_iff h.inj).2 (hstr l ((strag_iff hinj).1 ?_) hl))
                rw [Function.update_of_ne hl]; exact hv
            · obtain ⟨l, hl, rfl⟩ := hmem w (mem_side.1 hw).1 hwq
              exact hALt _ (c3 _ (mem_side.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ l),
                (mem_side.1 hw).2⟩) fun e => hl (h.inj e))
          · have c4 := (strag_iff h.inj).1 c1
            have : Strag (Finset.univ.image (Function.update p k q)) q := by
              have := (strag_iff hinj (v := k)).2 ⟨by rw [Function.update_self]; exact hq0', by
                rw [Function.update_self, hqa]; have := c4.2.1; rw [hka] at this; linarith,
                fun l hl h0 => by
                  rw [Function.update_of_ne hl] at h0 ⊢
                  rw [Function.update_self, hqa]
                  have := c4.2.2 l hl h0; rw [hka] at this; linarith⟩
              rwa [Function.update_self] at this
            refine this.named fun h' => ?_
            rw [hcd 1 (Or.inl rfl), hcd (-1) (Or.inr rfl)] at h'
            unfold Sender at b1
            rcases hr with rfl | rfl
            · have := h'.2; omega
            · rw [neg_neg] at b1; have := h'.2; omega
        · exact absurd hc0 b0
      refine ⟨hinj, hasy, Or.inr ⟨k, hidle, ⟨hB, by rw [Function.update_self]; exact hnamed⟩, s, hs,
        Or.inr ⟨by rw [hA]; exact a1, ?_, a3, ?_, fun l hl => ?_, fun hE l hl => ?_⟩⟩⟩
      · rw [Function.update_self]; exact hq0
      · rw [Function.update_self]; exact hlt
      · rw [Function.update_of_ne hl, Function.update_self]
        exact fun h' => a5 l hl (seg_sub hq h')
      · rw [Function.update_of_ne hl, Function.update_self]
        exact fun h' => a6 (e1 hE) l hl (seg_sub hq h')

/-! ## The Look of the balance stage -/

theorem exc_sgn {s : ℝ} (hs : Sgn s) (q : Fin n → P) :
    exc T g q = (min (IS s q).card (IS (-s) q).card - low T g) +
      (max (IS s q).card (IS (-s) q).card - (n - low T g)) := by
  rcases hs with rfl | rfl
  · rfl
  · rw [neg_neg, min_comm, max_comm]; rfl

/-- The robot goes in and reaches the axis. -/
theorem balM_in (hn : n = g * (2 * T.m + T.a)) {i : Fin n} {w : P} {s : ℝ} (hs : Sgn s)
    (h0 : (AX p).card = 0) (hi : 0 < s * p i 0) (hw : w 0 = 0) (hlow : low T g < (IS s p).card)
    (hc : (IS s p).card ≤ (IS (-s) p).card ∨ (IS (-s) p).card < low T g) :
    balM T g δ (Function.update p i w) < balM T g δ p := by
  have hin : i ∉ IS (-s) p := fun h => not_both hi (mem_IS.1 h)
  have h1 : (IS s (Function.update p i w)).card + 1 = (IS s p).card := by
    rw [IS_leave hw]; exact Finset.card_erase_add_one (mem_IS.2 hi)
  have h2 : IS (-s) (Function.update p i w) = IS (-s) p := by
    rw [IS_leave hw, Finset.erase_eq_of_notMem hin]
  have h3 := card_sides p hs
  have h4 := card_sides (Function.update p i w) hs
  rw [h2] at h4
  have h5 := low_n (T := T) hn
  refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
  show 2 * (2 * exc T g (Function.update p i w) + (AX (Function.update p i w)).card) + _ <
    2 * (2 * exc T g p + (AX p).card) + _
  rw [exc_sgn hs, exc_sgn hs, h2]
  split_ifs <;> omega

/-- The robot at the top of the axis goes out. -/
theorem balM_off (hn : n = g * (2 * T.m + T.a)) {i : Fin n} {w : P} {s : ℝ} (hs : Sgn s)
    (hi : p i 0 = 0) (hw : 0 < s * w 0)
    (hR : Recv (low T g) (IS s p).card (IS (-s) p).card) :
    balM T g δ (Function.update p i w) < balM T g δ p := by
  obtain ⟨h1, h2, h3⟩ := IS_enter hs hi hw
  have h4 := card_sides p hs
  have h5 := low_n (T := T) hn
  refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
  show 2 * (2 * exc T g (Function.update p i w) + (AX (Function.update p i w)).card) + _ <
    2 * (2 * exc T g p + (AX p).card) + _
  rw [exc_sgn hs, exc_sgn hs, h2, h1]
  unfold Recv at hR
  split_ifs <;> omega

theorem exc_congr {p' : Fin n → P} (hI : ∀ r, Sgn r → IS r p' = IS r p) :
    exc T g p' = exc T g p := by
  unfold exc; rw [hI 1 (Or.inl rfl), hI (-1) (Or.inr rfl)]

/-- The robot goes in and stops before the axis. -/
theorem balM_part (hδ : 0 < δ) {i : Fin n} {w : P} {s : ℝ} (hs : Sgn s)
    (h0 : (AX p).card = 0) (hi : 0 < s * p i 0) (hw : 0 < s * w 0)
    (hd : δ ≤ 2 * |w 0 - p i 0|) (hlt : s * w 0 ≤ s * p i 0)
    (hF : ∀ r, Sgn r → Sender (low T g) (IS r p).card (IS (-r) p).card →
      r = s ∧ ∀ v, StragR p v → 0 < s * p v 0) :
    balM T g δ (Function.update p i w) < balM T g δ p := by
  have hi0 : p i 0 ≠ 0 := fun e => by rw [e, mul_zero] at hi; exact lt_irrefl _ hi
  have hw0 : w 0 ≠ 0 := fun e => by rw [e, mul_zero] at hw; exact lt_irrefl _ hw
  have hI : ∀ r, Sgn r → IS r (Function.update p i w) = IS r p := fun r hr => IS_stay hs hi hw hr
  have hA : AX (Function.update p i w) = AX p := AX_stay hi0 hw0
  have hwa : |w 0| = s * w 0 := hs.abs hw.le
  have hpa : |p i 0| = s * p i 0 := hs.abs hi.le
  have hf : ¬ Flag T g p := by
    rintro ⟨v, hv, h | ⟨r, hr, hS, h⟩⟩
    · exact h h0
    · obtain ⟨rfl, h1⟩ := hF r hr hS
      exact not_both (h1 v hv) h
  have hf' : ¬ Flag T g (Function.update p i w) := by
    rintro ⟨v, hv, h | ⟨r, hr, hS, h⟩⟩
    · rw [hA] at h; exact h h0
    · rw [hI r hr, hI _ hr.neg] at hS
      obtain ⟨rfl, h1⟩ := hF r hr hS
      by_cases hvi : v = i
      · subst hvi; rw [Function.update_self] at h; exact not_both hw h
      · obtain ⟨b1, b2, b3⟩ := hv
        rw [Function.update_of_ne hvi] at b1 b2 b3 h
        refine not_both (h1 v ⟨b1, b2, fun l hl hl0 => ?_⟩) h
        have := b3 l hl
        by_cases hli : l = i
        · subst hli; rw [Function.update_self, hwa] at this
          rw [hpa]; exact (this hw0).trans_le hlt
        · rw [Function.update_of_ne hli] at this; exact this hl0
  unfold balM
  rw [ite_eq_right hf, ite_eq_right hf, ite_eq_right hf', ite_eq_right hf', exc_congr hI, hA]
  refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)⟩)
  refine ceil_step hδ (Finset.sum_nonneg fun _ _ => by positivity) ?_
  rw [sum_update (Finset.mem_univ i) p w (fun q => 2 * |q 0|)]
  have e : |w 0 - p i 0| = s * p i 0 - s * w 0 := by
    rw [abs_sub_comm, hs.abs (t := p i 0 - w 0) (by rw [mul_sub]; linarith), mul_sub]
  rw [e] at hd
  show ∑ k, 2 * |p k 0| - 2 * |p i 0| + 2 * |w 0| + δ ≤ _
  rw [hwa, hpa]; linarith

/-- A straggler goes out. -/
theorem balM_strag (hinj : Function.Injective p) (hδ : 0 < δ) {i : Fin n} {w z : P} {s : ℝ} (hs : Sgn s)
    (hi : 0 < s * p i 0) (hf : Flag T g p) (hz : OutTo (Finset.univ.image p) s (p i) z)
    (hw : s * p i 0 < s * w 0) (hwz' : s * w 0 ≤ s * z 0) (hwz : w = z ∨ δ ≤ |w 0 - p i 0|) :
    balM T g δ (Function.update p i w) < balM T g δ p := by
  have hw' := hi.trans hw
  have hi0 : p i 0 ≠ 0 := fun e => by rw [e, mul_zero] at hi; exact lt_irrefl _ hi
  have hw0 : w 0 ≠ 0 := fun e => by rw [e, mul_zero] at hw'; exact lt_irrefl _ hw'
  have hI : ∀ r, Sgn r → IS r (Function.update p i w) = IS r p := fun r hr =>
    IS_stay hs hi hw' hr
  have hA : AX (Function.update p i w) = AX p := AX_stay hi0 hw0
  have hwa : |w 0| = s * w 0 := hs.abs hw'.le
  have hpa : |p i 0| = s * p i 0 := hs.abs hi.le
  obtain ⟨-, z1, z2, z3, z4⟩ := hz
  have hza : |z 0| = s * z 0 := hs.abs z1.le
  by_cases hf' : Flag T g (Function.update p i w)
  · have hne : w ≠ z := by
      rintro rfl
      obtain ⟨v, ⟨b1, b2, b3⟩, -⟩ := hf'
      by_cases hvi : v = i
      · subst hvi
        rw [Function.update_self] at b1 b2 b3
        rcases z4 with z4 | ⟨a, ha, ha0, hai, z4⟩
        · linarith
        · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
          have hl : l ≠ v := by rintro rfl; exact hai rfl
          have := b3 l hl
          rw [Function.update_of_ne hl] at this
          linarith [this ha0]
      · have h1 := b3 i (Ne.symm hvi)
        rw [Function.update_self, Function.update_of_ne hvi] at h1
        rw [Function.update_of_ne hvi] at b1 b2
        have h2 := z3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)) b1 fun e => hvi (hinj e)
        linarith [h1 hw0, abs_nonneg (w 0), abs_nonneg (p v 0)]
    have hd := hwz.resolve_left hne
    unfold balM
    rw [ite_eq_left hf, ite_eq_left hf, ite_eq_left hf', ite_eq_left hf', exc_congr hI, hA]
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)⟩)
    refine ceil_step hδ (Finset.sum_nonneg fun _ _ => le_max_left _ _) ?_
    rw [sum_update (Finset.mem_univ i) p w (fun q => max 0 (1 / 2 - |q 0|))]
    have e : |w 0 - p i 0| = s * w 0 - s * p i 0 := by
      rw [hs.abs (t := w 0 - p i 0) (by rw [mul_sub]; linarith), mul_sub]
    rw [e] at hd
    show ∑ k, max 0 (1 / 2 - |p k 0|) - max 0 (1 / 2 - |p i 0|) + max 0 (1 / 2 - |w 0|) + δ ≤ _
    rw [hwa, hpa, max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  · unfold balM
    rw [ite_eq_left hf, ite_eq_right hf', exc_congr hI, hA]
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (Nat.lt_succ_self _))

/-- The invariant after a robot went out: what the Look gives. -/
theorem out_kind {i : Fin n} {w z : P} {s : ℝ} (hs : Sgn s) (hinj : Function.Injective p)
    (hi : 0 ≤ s * p i 0) (hz : OutTo (Finset.univ.image p) s (p i) z)
    (hlt : s * p i 0 < s * z 0) (hw : w ∈ segment ℝ (p i) z) (hwp : w ≠ p i)
    (hR : p i 0 = 0 → Recv (low T g) (IS s p).card (IS (-s) p).card)
    (hE : p i 0 ≠ 0 → ¬ Eqv p) :
    OutK T g p (Function.update p i w) s i ∧ s * p i 0 < s * w 0 ∧ s * w 0 ≤ s * z 0 := by
  obtain ⟨z0, z1, z2, z3, -⟩ := hz
  have hza : |z 0| = s * z 0 := hs.abs z1.le
  have h1 := (seg_strict hw hlt).1.resolve_left hwp
  have h2 := (seg_between hw hlt.le).2
  have hy : w 1 = p i 1 := by
    obtain ⟨t, -, -, -, h7⟩ := mem_seg.1 hw; rw [h7, z0]; ring
  refine ⟨⟨by rw [Function.update_self]; exact hy, hi, by rw [Function.update_self]; exact h1,
    by rw [Function.update_self]; linarith, fun l hl h0 => ?_, hR, hE⟩, h1, h2⟩
  rw [Function.update_self]
  have := z3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) h0 fun e => hl (hinj e)
  linarith

/-- The invariant after a robot went in: what the Look gives. -/
theorem in_kind {i : Fin n} {w z : P} {s : ℝ} (hinj : Function.Injective p)
    (h0 : (AX p).card = 0) (hi : 0 < s * p i 0)
    (hz : InTo T (Finset.univ.image p) (p i) z) (hw : w ∈ segment ℝ (p i) z) (hwp : w ≠ p i)
    (hE : Eqv p → p i ∈ Asy (Finset.univ.image p)) :
    InK p (Function.update p i w) s i := by
  obtain ⟨z0, -, z2⟩ := hz
  have hlt : s * z 0 < s * p i 0 := by rw [z0, mul_zero]; exact hi
  have h1 := (seg_strict (seg_symm' hw) hlt).2.resolve_left hwp
  have h2 := (seg_between (seg_symm' hw) hlt.le).1
  rw [z0, mul_zero] at h2
  refine ⟨h0, hi, by rw [Function.update_self]; exact h2, by rw [Function.update_self]; exact h1,
    fun l hl => ?_, fun he l hl => ?_⟩
  · rw [Function.update_self]
    exact fun h => z2 _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ l)))) (fun e => hl (hinj e)) (seg_sub_left hw h)
  · rw [Function.update_self]
    refine fun h => z2 _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
      (fun e => ?_) (seg_sub_left hw h)
    refine (Finset.mem_filter.1 (hE he)).2.2 ?_
    rw [← e, mu_mu]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)

/-- **A Look in the balance stage**: the measure falls, or a later stage starts. -/
theorem JInv.look (hT : FixOK T) (hg : 0 < g) (hδ : 0 < δ) (hn : n = g * (2 * T.m + T.a))
    (h : JInv T g p tgt) {i : Fin n} (hidle : p i = tgt i) {z w : P}
    (hr : SymRule T g (Finset.univ.image p) (p i) z)
    (hw : w ∈ segment ℝ (p i) z) (hwz : w = z ∨ δ ≤ dist (p i) w) :
    (JInv T g p (Function.update tgt i w) ∧
        balM T g δ (Function.update tgt i w) < balM T g δ tgt) ∨
      (∃ M, SInv T g p (Function.update tgt i w) δ M) ∨
      ∃ M, TInv T g p (Function.update tgt i w) δ M := by
  have hall : ∀ k, p k = tgt k := by
    rcases h.pend with h1 | ⟨u, -, hnm, s, -, h2⟩
    · exact h1
    · exfalso
      have hB : ∃ z, BRule T g (Finset.univ.image p) (p i) z := by
        rcases hr with ⟨h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, -, h3⟩
        · exact absurd h3 hnm.1.1
        · exact absurd h3 hnm.1.2
        · exact ⟨z, h3⟩
      obtain rfl := Nm.unique h.inj hnm ⟨hnm.1, hB⟩
      rcases h2 with h2 | h2
      · have := h2.2.2.1; rw [hidle] at this; exact lt_irrefl _ this
      · have := h2.2.2.2.1; rw [hidle] at this; exact lt_irrefl _ this
  obtain rfl : p = tgt := funext hall
  have hax : ∀ k, p k 0 = 0 → p k = p k := fun _ _ => rfl
  have hp : ∀ s, Sgn s → ∀ k ∈ IS s p, p k = p k ∨ ExtK (IS s p) p p s k :=
    fun _ _ _ _ => Or.inl rfl
  rcases id hr with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, hB⟩
  · obtain ⟨M, hM⟩ := S_init (δ := δ) hT hg hn h.inj h1 hax hp
    obtain ⟨M', -, hM'⟩ := hM.look hT hg hδ rfl hr hw hwz
    exact Or.inr (Or.inl ⟨M', hM'⟩)
  · obtain ⟨M, hM⟩ := T_init (δ := δ) hT hg hn h.inj h2 h1 hax hp
    obtain ⟨M', -, hM'⟩ := hM.look hT hδ rfl hr hw hwz
    exact Or.inr (Or.inr ⟨M', hM'⟩)
  · left
    have hBS : BSee T g p := ⟨h1, h2⟩
    have hwp : z ≠ p i → w ≠ p i := fun hne => by
      rcases hwz with rfl | h3
      · exact hne
      · rintro rfl; rw [dist_self] at h3; linarith
    have hnew : ∀ s, Sgn s → (OutK T g p (Function.update p i w) s i ∨
        InK p (Function.update p i w) s i) → JInv T g p (Function.update p i w) :=
      fun s hs hk => ⟨h.inj, h.asy, Or.inr ⟨i, fun k hk => (Function.update_of_ne hk _ _).symm,
        ⟨hBS, z, hB⟩, s, hs, hk⟩⟩
    have hcs : ∀ r, (side (Finset.univ.image p) r).card = (IS r p).card := card_side_inj h.inj
    -- a move in, from either of the two cases
    have hin : ∀ s, Sgn s → (AX p).card = 0 → 0 < s * p i 0 →
        InTo T (Finset.univ.image p) (p i) z →
        (Eqv p → p i ∈ Asy (Finset.univ.image p)) → low T g < (IS s p).card →
        ((IS s p).card ≤ (IS (-s) p).card ∨ (IS (-s) p).card < low T g) →
        (∀ r, Sgn r → Sender (low T g) (IS r p).card (IS (-r) p).card →
          r = s ∧ ∀ v, StragR p v → 0 < s * p v 0) →
        JInv T g p (Function.update p i w) ∧
          balM T g δ (Function.update p i w) < balM T g δ p := by
      intro s hs h0 hi hz hE hlow hc hF
      have hwp' := hwp fun e => by
        have := hz.1; rw [e] at this; rw [this, mul_zero] at hi; exact lt_irrefl _ hi
      have hk := in_kind (T := T) h.inj h0 hi hz hw hwp' hE
      refine ⟨hnew s hs (Or.inr hk), ?_⟩
      have h3 := hk.2.2.1; have h4 := hk.2.2.2.1
      rw [Function.update_self] at h3 h4
      rcases h3.eq_or_lt with h5 | h5
      · have : w 0 = 0 := by
          rcases mul_eq_zero.1 h5.symm with h6 | h6
          · exact absurd h6 hs.ne
          · exact h6
        exact balM_in hn hs h0 hi this hlow hc
      · refine balM_part hδ hs h0 hi h5 (slope_step hz.2.1 hw (hwz.resolve_left fun e => ?_))
          h4.le hF
        rw [e, hz.1, mul_zero] at h5; exact lt_irrefl _ h5
    -- a straggler goes out
    have hout : ∀ s, Sgn s → 0 < s * p i 0 → Strag (Finset.univ.image p) (p i) →
        OutTo (Finset.univ.image p) s (p i) z → ¬ Eqv p → Flag T g p →
        JInv T g p (Function.update p i w) ∧
          balM T g δ (Function.update p i w) < balM T g δ p := by
      intro s hs hi hst hz hE hf
      have hpa : |p i 0| = s * p i 0 := hs.abs hi.le
      have hza : |z 0| = s * z 0 := hs.abs hz.2.1.le
      have hlt : s * p i 0 < s * z 0 := by
        rw [← hpa, ← hza]
        rcases hz.2.2.2.2 with h3 | ⟨a, ha, ha0, hai, h3⟩
        · rw [h3]; exact hst.2.2.1
        · linarith [hst.2.2.2 a ha ha0 hai]
      have hwp' := hwp fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      obtain ⟨hk, h3, h4⟩ := out_kind (T := T) (g := g) hs h.inj hi.le hz hlt hw hwp'
        (fun e => by rw [e, mul_zero] at hi; exact absurd hi (lt_irrefl _)) fun _ => hE
      refine ⟨hnew s hs (Or.inl hk), balM_strag h.inj hδ hs hi hf hz h3 h4 (hwz.imp id fun h5 => ?_)⟩
      have hy := hk.1; rw [Function.update_self] at hy
      have := dist_le_coord (p i) w
      rw [hy, sub_self, abs_zero, add_zero, abs_sub_comm] at this; linarith
    rcases hB with ⟨b0, b1, b2, b3, b4⟩ | ⟨b0, s, hs, b1, b2⟩ | ⟨b0, b2⟩
    · rw [hcs, hcs] at b1
      have hE : Eqv p := ⟨ctr_empty.1 b0, b1⟩
      obtain ⟨s, hs, hi⟩ := exists_sgn (Finset.mem_filter.1 b2).2.1
      have c1 := hE.sgn hs
      have c2 := card_sides p hs
      have c3 := low_n (T := T) hn
      have c4 := hBS.not_ready hg hn h.inj hE.1 hs
      have c5 := hE.1
      refine hin s hs hE.1 hi b4 (fun _ => b2) (by omega) (Or.inl c1.le) fun r hr hS => ?_
      have := hE.sgn hr
      unfold Sender at hS; omega
    · rw [hcs, hcs] at b1
      have hA := ctr_empty.1 b0
      have c2 := card_sides p hs
      have c3 := low_n (T := T) hn
      have c4 := hBS.not_ready hg hn h.inj hA hs
      have c5 := hBS.not_ready hg hn h.inj hA hs.neg
      have hne : ¬ Eqv p := fun hE => by have := hE.sgn hs; unfold Sender at b1; omega
      rcases b2 with ⟨d1, d2, d3, d4⟩ | ⟨d1, d2, d3⟩
      · refine hin s hs hA (mem_side.1 d2).2 d4 (fun hE => absurd hE hne)
          (by unfold Sender at b1; omega) (by unfold Sender at b1; omega) fun r hr hS => ?_
        refine ⟨Sender.unique (S := Finset.univ.image p) hs hr (by rw [hcs, hcs]; exact b1)
          (by rw [hcs, hcs]; exact hS), fun v hv => d1 _ ((strag_iff h.inj).2 hv)⟩
      · exact hout (-s) hs.neg d2 d1 d3 hne ⟨i, (strag_iff h.inj).1 d1, Or.inr ⟨s, hs, b1, d2⟩⟩
    · have hA : (AX p).card ≠ 0 := fun e => b0 (ctr_empty.2 e)
      rcases b2 with ⟨d1, s, hs, d2, d3⟩ | ⟨d1, d2, d3, s, hs, d4, d5⟩
      · exact hout s hs d2 d1 d3 (fun hE => hA hE.1) ⟨i, (strag_iff h.inj).1 d1, Or.inl hA⟩
      · rw [hcs, hcs] at d4
        have hi := (mem_ctr.1 d2).2
        have hlt : s * p i 0 < s * z 0 := by rw [hi, mul_zero]; exact d5.2.1
        have hwp' := hwp fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
        obtain ⟨hk, h3, -⟩ := out_kind (T := T) (g := g) hs h.inj (by rw [hi, mul_zero]) d5 hlt hw
          hwp' (fun _ => d4) fun e => absurd hi e
        rw [hi, mul_zero] at h3
        exact ⟨hnew s hs (Or.inl hk), balM_off hn hs hi h3 d4⟩

/-- **When no robot is named, the team is in place.** -/
theorem JInv.final (hT : FixOK T) (hg : 0 < g) (hn : n = g * (2 * T.m + T.a))
    (h : JInv T g p tgt) (hno : ∀ i z, ¬ SymRule T g (Finset.univ.image p) (p i) z) :
    Good T g p := by
  have hax : ∀ k, p k 0 = 0 → p k = p k := fun _ _ => rfl
  have hp : ∀ s, Sgn s → ∀ k ∈ IS s p, p k = p k ∨ ExtK (IS s p) p p s k :=
    fun _ _ _ _ => Or.inl rfl
  by_cases h1 : SSee T g (Finset.univ.image p)
  · obtain ⟨M, hM⟩ := S_init (δ := 1) hT hg hn h.inj h1 hax hp
    exact hM.final hT hg hno
  by_cases h2 : TSee T g (Finset.univ.image p)
  · obtain ⟨M, hM⟩ := T_init (δ := 1) hT hg hn h.inj h2 h1 hax hp
    exact (hM.final hT hno).elim
  · exfalso
    obtain ⟨x, hx, z, hz⟩ := exists_named (T := T) (g := g) (S := Finset.univ.image p)
      fun h3 h4 => h.asy ⟨h1, h2⟩ ⟨ctr_empty.1 h3, by
        rw [← card_side_inj h.inj, ← card_side_inj h.inj]; exact h4⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact hno k z (Or.inr (Or.inr ⟨h1, h2, hz⟩))

end

end

end MobilityMatters.Survey.PartitioningPlane.RowsKEpf.Solver
