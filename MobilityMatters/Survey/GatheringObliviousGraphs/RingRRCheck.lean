module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRRule

@[expose] public section

/-!
# GATHERRING, part 4c: the rule against the answers of parts 1–3 (12 Nov 2026)

Each check evaluates the rule `RingRRRule.grMove` on the configurations of one hypothesis: the
global predicates once, on the configuration's occupancy (they do not depend on the robot or its
frame, `RingRRRule.*_iff`), and the move from the robot's neighbourhood.

* generic: holes from a list (`two_char`, `one_char`, `none_char`), the shapes `o1`, `o2`, `p`
  refuted by distinct occupied nodes and `o3` by a gap between two occupied nodes (`notO1_of`,
  `notO2_of`, `notP_of`, `notO3_gap`), occupancy near a window (`occ_near`);
* `contractRule_gatherRing` (task T4, `RingRRContract.ContractRule`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCheck

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCyc
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRRule
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRGather
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRContract
open MobilityMatters.Survey.GatheringObliviousGraphs.RingRRFull (natCast_ne_zero_of_lt)

/-! ## 1. Generic -/

section generic

variable {n : ℕ} (A : ZMod n → Prop)

theorem two_char {y₁ y₂ : ZMod n} {l₁ l₂ : ℕ} (hne : y₁ ≠ y₂)
    (h : ∀ y len, HoleA A y len ↔ (y = y₁ ∧ len = l₁) ∨ (y = y₂ ∧ len = l₂)) :
    (∀ P : ℕ → ℕ → Prop, P l₁ l₂ → TwoHolesA A P) ∧
    (∀ P : ℕ → ℕ → Prop, TwoHolesA A P → P l₁ l₂ ∨ P l₂ l₁) ∧
    (∀ Q : ℕ → Prop, ¬ OneHoleA A Q) ∧ ¬ NoHoleA A := by
  have h1 : HoleA A y₁ l₁ := (h _ _).2 (Or.inl ⟨rfl, rfl⟩)
  have h2 : HoleA A y₂ l₂ := (h _ _).2 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨fun P hP => ⟨y₁, l₁, y₂, l₂, h1, h2, hne, hP, fun y l hy => ?_⟩, fun P hP => ?_,
    fun Q hQ => ?_, fun hn => hn _ _ h1⟩
  · rcases (h y l).1 hy with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  · obtain ⟨x₁, m₁, x₂, m₂, g₁, g₂, hne', hP', -⟩ := hP
    rcases (h _ _).1 g₁ with ⟨e₁, f₁⟩ | ⟨e₁, f₁⟩ <;> rcases (h _ _).1 g₂ with ⟨e₂, f₂⟩ | ⟨e₂, f₂⟩
    · exact absurd (e₁.trans e₂.symm) hne'
    · left; rw [← f₁, ← f₂]; exact hP'
    · right; rw [← f₁, ← f₂]; exact hP'
    · exact absurd (e₁.trans e₂.symm) hne'
  · obtain ⟨x, len, -, -, hu⟩ := hQ
    exact hne ((hu _ _ h1).trans (hu _ _ h2).symm)

theorem one_char {y₁ : ZMod n} {l₁ : ℕ} (h : ∀ y len, HoleA A y len ↔ (y = y₁ ∧ len = l₁)) :
    (∀ Q : ℕ → Prop, OneHoleA A Q ↔ Q l₁) ∧ (∀ P : ℕ → ℕ → Prop, ¬ TwoHolesA A P) ∧
    ¬ NoHoleA A := by
  have h1 : HoleA A y₁ l₁ := (h _ _).2 ⟨rfl, rfl⟩
  refine ⟨fun Q => ⟨fun hQ => ?_, fun hQ => ⟨y₁, l₁, h1, hQ, fun y l hy => ((h _ _).1 hy).1⟩⟩,
    fun P hP => ?_, fun hn => hn _ _ h1⟩
  · obtain ⟨x, len, hx, hQ, -⟩ := hQ
    rw [((h _ _).1 hx).2] at hQ; exact hQ
  · obtain ⟨x₁, m₁, x₂, m₂, g₁, g₂, hne, -, -⟩ := hP
    exact hne (((h _ _).1 g₁).1.trans ((h _ _).1 g₂).1.symm)

theorem none_char (h : ∀ y len, ¬ HoleA A y len) :
    NoHoleA A ∧ (∀ Q : ℕ → Prop, ¬ OneHoleA A Q) ∧ (∀ P : ℕ → ℕ → Prop, ¬ TwoHolesA A P) := by
  refine ⟨h, fun Q hQ => ?_, fun P hP => ?_⟩
  · obtain ⟨x, len, hx, -⟩ := hQ; exact h _ _ hx
  · obtain ⟨x₁, m₁, x₂, m₂, g₁, -⟩ := hP; exact h _ _ g₁

theorem notO1_of {y₁ y₂ : ZMod n} (h₁ : A y₁) (h₂ : A y₂) (hne : y₁ ≠ y₂) : ¬ O1A A :=
  fun ⟨x, hx⟩ => hne (((hx _).1 h₁).trans ((hx _).1 h₂).symm)

theorem notO2_of {y₁ y₂ y₃ : ZMod n} (h₁ : A y₁) (h₂ : A y₂) (h₃ : A y₃) (h12 : y₁ ≠ y₂)
    (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : ¬ O2A A := by
  rintro ⟨x, hx⟩
  rcases (hx _).1 h₁ with e₁ | e₁ <;> rcases (hx _).1 h₂ with e₂ | e₂ <;>
    rcases (hx _).1 h₃ with e₃ | e₃
  all_goals first
    | exact h12 (e₁.trans e₂.symm) | exact h13 (e₁.trans e₃.symm) | exact h23 (e₂.trans e₃.symm)

theorem notP_of {y₁ y₂ y₃ : ZMod n} (h₁ : A y₁) (h₂ : A y₂) (h₃ : A y₃) (h12 : y₁ ≠ y₂)
    (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : ¬ PA A := by
  rintro ⟨x, hx⟩
  rcases (hx _).1 h₁ with e₁ | e₁ <;> rcases (hx _).1 h₂ with e₂ | e₂ <;>
    rcases (hx _).1 h₃ with e₃ | e₃
  all_goals first
    | exact h12 (e₁.trans e₂.symm) | exact h13 (e₁.trans e₃.symm) | exact h23 (e₂.trans e₃.symm)

/-- **Three consecutive nodes have no gap.** -/
theorem notO3_gap (hn : 5 ≤ n) {y : ZMod n} (h₁ : A y) (h₂ : A (y + 2)) (h₃ : ¬ A (y + 1)) :
    ¬ O3A A := by
  rintro ⟨x, hx⟩
  have c2 : (2 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt (n := n) (d := 2) (by norm_num) (by omega)
  have c3 : (3 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt (n := n) (d := 3) (by norm_num) (by omega)
  have c4 : (4 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt (n := n) (d := 4) (by norm_num) (by omega)
  have c1 : (1 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt (n := n) (d := 1) (by norm_num) (by omega)
  rcases (hx _).1 h₁ with e₁ | e₁ | e₁ <;> rcases (hx _).1 h₂ with e₂ | e₂ | e₂
  · exact c2 (by linear_combination e₂ - e₁)
  · exact c1 (by linear_combination e₂ - e₁)
  · exact h₃ ((hx _).2 (Or.inr (Or.inl (by linear_combination e₁))))
  · exact c3 (by linear_combination e₂ - e₁)
  · exact c2 (by linear_combination e₂ - e₁)
  · exact c1 (by linear_combination e₂ - e₁)
  · exact c4 (by linear_combination e₂ - e₁)
  · exact c3 (by linear_combination e₂ - e₁)
  · exact c2 (by linear_combination e₂ - e₁)

end generic

/-! ## 2. Windows, near their ends -/

section near

variable {n k : ℕ} (c : Fin k → ZMod n) (g : ZMod n) (D : Fin k → ℤ) (S : ℤ → Prop) (L : ℤ)

theorem eq_win (u w : ℤ) (h1 : L ≤ u) (h2 : u < L + n) (h3 : L ≤ w) (h4 : w < L + n)
    (h : g + (u : ZMod n) = g + (w : ZMod n)) : u = w :=
  off_unique g u w (-L) (L + n - 1) (by omega) (by omega) (by omega) (by omega) (by omega) h

/-- Occupancy one ring length around the window. -/
theorem occ_near (hD : ∀ i, c i = g + (D i : ZMod n)) (hmem : ∀ i, S (D i))
    (hcov : ∀ y, S y → ∃ i, D i = y) (hS : ∀ y, S y → L ≤ y ∧ y < L + n) (x : ℤ)
    (h1 : L - n ≤ x) (h2 : x < L + 2 * n) :
    OccC c (g + (x : ZMod n)) ↔ (S x ∨ S (x - n) ∨ S (x + n)) := by
  have hocc := occ_win c g D S L hD hmem hcov hS
  have shift : ∀ q : ℤ, (g + ((x + q * n : ℤ) : ZMod n)) = g + (x : ZMod n) := fun q => by
    push_cast; rw [ZMod.natCast_self]; ring
  by_cases ha : x < L
  · rw [← shift 1, hocc _ (by omega) (by omega)]
    constructor
    · intro h; right; right; simpa using h
    · rintro (h | h | h)
      · exact absurd (hS _ h).1 (by omega)
      · exact absurd (hS _ h).1 (by omega)
      · simpa using h
  · by_cases hb : x < L + n
    · rw [hocc x (by omega) hb]
      constructor
      · intro h; left; exact h
      · rintro (h | h | h)
        · exact h
        · exact absurd (hS _ h).1 (by omega)
        · exact absurd (hS _ h).2 (by omega)
    · rw [← shift (-1), hocc _ (by omega) (by omega)]
      constructor
      · intro h; right; left; simpa [sub_eq_add_neg] using h
      · rintro (h | h | h)
        · exact absurd (hS _ h).2 (by omega)
        · simpa [sub_eq_add_neg] using h
        · exact absurd (hS _ h).2 (by omega)

end near

/-! ## 3. Task T4: `ContractRule` -/

section contract

variable {n k : ℕ} (c : Fin k → ZMod n) (g : ZMod n) (D : Fin k → ℤ) (a b : ℤ)

/-- **The holes of the shape of task T4**: `g`, and the big hole after the right island. -/
theorem holes_T4 [NeZero n] (hD : ∀ i, c i = g + (D i : ZMod n)) (hSH : SH D a b)
    (hab : a + b + 3 ≤ (n : ℤ)) (y : ZMod n) (len : ℕ) :
    HoleA (OccC c) y len ↔ (y = g ∧ len = 1) ∨
      (y = g + ((b + 1 : ℤ) : ZMod n) ∧ (len : ℤ) = n - a - b - 1) := by
  have ha := hSH.ha; have hb := hSH.hb
  have hS : ∀ y, InShape a b y → -a ≤ y ∧ y < -a + n := fun y hy => by unfold InShape at hy; omega
  have hL : InShape a b (-a) := by unfold InShape; left; omega
  have hw := hole_win c g D (InShape a b) (-a) hD hSH.mem hSH.cover hS hL
  obtain ⟨y₀, h1, h2, rfl⟩ := win_rep g (-a) y
  rw [hw y₀ h1 h2 len]
  constructor
  · rintro ⟨l1, l2, l3, l4, l5, l6⟩
    have h0 := l6 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at h0
    unfold InShape at l4 h0
    by_cases hy : y₀ = 0
    · left
      refine ⟨by rw [hy]; simp, ?_⟩
      by_contra hl
      have := l6 1 (by omega)
      unfold InShape at this; omega
    · right
      have hy' : y₀ = b + 1 := by omega
      refine ⟨by rw [hy'], ?_⟩
      rcases l5 with l5 | l5
      · omega
      · unfold InShape at l5
        have hm : ∀ m : ℕ, m < len → ¬ InShape a b (y₀ + m) := l6
        omega
  · rintro (⟨hy, rfl⟩ | ⟨hy, hl⟩)
    · have hy0 : y₀ = 0 := eq_win g (-a) y₀ 0 h1 h2 (by omega) (by omega) (by simpa using hy)
      subst hy0
      refine ⟨le_rfl, by omega, by omega, ?_, Or.inr ?_, fun m hm => ?_⟩
      · unfold InShape; left; omega
      · unfold InShape; right; constructor <;> push_cast <;> omega
      · have hm0 : m = 0 := by omega
        subst hm0
        intro h; unfold InShape at h; push_cast at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    · have hy0 : y₀ = b + 1 := eq_win g (-a) y₀ (b + 1) h1 h2 (by omega) (by omega) hy
      subst hy0
      refine ⟨by omega, by omega, by omega, by unfold InShape; right; omega, Or.inl (by omega),
        fun m hm => ?_⟩
      unfold InShape; omega

end contract

/-- **Task T4: GATHERRING answers as `ContractRule` asks.** -/
theorem contractRule_gatherRing (n : ℕ) : ContractRule (grMove n) := by
  intro k c g D a b hD hSH hab hne j o
  have ha := hSH.ha; have hb := hSH.hb
  have hn6 : 6 ≤ n := by omega
  haveI : NeZero n := ⟨by omega⟩
  set A := OccC c with hAdef
  have hS : ∀ y, InShape a b y → -a ≤ y ∧ y < -a + n := fun y hy => by unfold InShape at hy; omega
  have hchar := holes_T4 c g D a b hD hSH hab
  have hocc := occ_near c g D (InShape a b) (-a) hD hSH.mem hSH.cover hS
  have hw := eq_win (n := n) g (-a)
  set lb : ℕ := (n - a - b - 1 : ℤ).toNat with hlb
  have hlbz : (lb : ℤ) = n - a - b - 1 := by omega
  have hchar' : ∀ y len, HoleA A y len ↔ (y = g ∧ len = 1) ∨
      (y = g + ((b + 1 : ℤ) : ZMod n) ∧ len = lb) := fun y len => by
    rw [hchar]; constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, by rw [h2]; omega⟩
  have hne' : g ≠ g + ((b + 1 : ℤ) : ZMod n) := by
    intro h
    have := hw 0 (b + 1) (by omega) (by omega) (by omega) (by omega) (by simpa using h)
    omega
  obtain ⟨hT, -, hO, hN⟩ := two_char A hne' hchar'
  -- occupied nodes
  have occ : ∀ x : ℤ, -a - n ≤ x → x < -a + 2 * n →
      (A (g + (x : ZMod n)) ↔ (InShape a b x ∨ InShape a b (x - n) ∨ InShape a b (x + n))) :=
    fun x h1 h2 => hocc x h1 h2
  have om1 : A (g + ((-1 : ℤ) : ZMod n)) := (occ (-1) (by omega) (by omega)).2
    (Or.inl (by unfold InShape; left; omega))
  have op1 : A (g + ((1 : ℤ) : ZMod n)) := (occ 1 (by omega) (by omega)).2
    (Or.inl (by unfold InShape; right; omega))
  have n0 : ¬ A (g + ((0 : ℤ) : ZMod n)) := by
    rw [occ 0 (by omega) (by omega)]; unfold InShape; omega
  have dne : ∀ u w : ℤ, -a ≤ u → u < -a + n → -a ≤ w → w < -a + n → u ≠ w →
      g + (u : ZMod n) ≠ g + (w : ZMod n) := fun u w h1 h2 h3 h4 huw h =>
    huw (hw u w h1 h2 h3 h4 h)
  obtain ⟨x₃, hx3, hA3, hd3⟩ : ∃ x₃ : ℤ, (x₃ = -2 ∨ x₃ = 2) ∧ A (g + (x₃ : ZMod n)) ∧
      (-a ≤ x₃ ∧ x₃ < -a + n) := by
    rcases hne with h | h
    · exact ⟨-2, Or.inl rfl, (occ (-2) (by omega) (by omega)).2
        (Or.inl (by unfold InShape; left; omega)), by omega, by omega⟩
    · exact ⟨2, Or.inr rfl, (occ 2 (by omega) (by omega)).2
        (Or.inl (by unfold InShape; right; omega)), by omega, by omega⟩
  have nO1 : ¬ O1A A := notO1_of A om1 op1 (dne _ _ (by omega) (by omega) (by omega) (by omega)
    (by norm_num))
  have nO2 : ¬ O2A A := notO2_of A om1 op1 hA3
    (dne _ _ (by omega) (by omega) (by omega) (by omega) (by norm_num))
    (dne _ _ (by omega) (by omega) hd3.1 hd3.2 (by omega))
    (dne _ _ (by omega) (by omega) hd3.1 hd3.2 (by omega))
  have nP : ¬ PA A := notP_of A om1 op1 hA3
    (dne _ _ (by omega) (by omega) (by omega) (by omega) (by norm_num))
    (dne _ _ (by omega) (by omega) hd3.1 hd3.2 (by omega))
    (dne _ _ (by omega) (by omega) hd3.1 hd3.2 (by omega))
  have nO3 : ¬ O3A A := by
    apply notO3_gap A (by omega) (y := g + ((-1 : ℤ) : ZMod n)) om1
    · rw [show g + ((-1 : ℤ) : ZMod n) + 2 = g + ((1 : ℤ) : ZMod n) by push_cast; ring]; exact op1
    · rw [show g + ((-1 : ℤ) : ZMod n) + 1 = g + ((0 : ℤ) : ZMod n) by push_cast; ring]; exact n0
  -- the robot
  obtain ⟨hdl, hdr⟩ := hS _ (hSH.mem j)
  have hcj : c j = g + ((D j : ℤ) : ZMod n) := hD j
  -- the big hole next to the robot
  have F1 : (∃ len, HoleA A (c j + 1) len ∧ 2 ≤ len) ↔ D j = b := by
    constructor
    · rintro ⟨len, hh, h2⟩
      rcases (hchar' _ _).1 hh with ⟨_, h⟩ | ⟨h, -⟩
      · omega
      · rw [hcj] at h
        have := hw (D j + 1) (b + 1) (by omega) (by have := hSH.mem j; unfold InShape at this; omega)
          (by omega) (by omega) (by rw [← h]; push_cast; ring)
        omega
    · intro h
      refine ⟨lb, (hchar' _ _).2 (Or.inr ⟨by rw [hcj, h]; push_cast; ring, rfl⟩), by omega⟩
  have F2 : (∃ len : ℕ, HoleA A (c j - (len : ZMod n)) len ∧ 2 ≤ len) ↔ D j = -a := by
    have key : c j - (lb : ZMod n) = g + ((D j + a + b + 1 : ℤ) : ZMod n) := by
      rw [hcj]
      have : ((lb : ℕ) : ZMod n) = ((n - a - b - 1 : ℤ) : ZMod n) := by
        rw [← hlbz]; push_cast; ring
      rw [this]; push_cast; rw [ZMod.natCast_self]; ring
    constructor
    · rintro ⟨len, hh, h2⟩
      rcases (hchar' _ _).1 hh with ⟨_, h⟩ | ⟨h, hl⟩
      · omega
      · subst hl
        rw [key] at h
        have := hw (D j + a + b + 1) (b + 1) (by omega) ?_ (by omega) (by omega) h
        · omega
        · by_contra hc
          -- `D j + a + b + 1 ≥ n − a` is not in the window: use the shifted value
          have h' : g + ((D j + a + b + 1 - n : ℤ) : ZMod n) = g + ((b + 1 : ℤ) : ZMod n) := by
            rw [← h]; push_cast; rw [ZMod.natCast_self]; ring
          have := hw (D j + a + b + 1 - n) (b + 1) (by omega) (by omega) (by omega) (by omega) h'
          have := hSH.mem j; unfold InShape at this; omega
    · intro h
      refine ⟨lb, (hchar' _ _).2 (Or.inr ⟨?_, rfl⟩), by omega⟩
      rw [key, h]
      have : ((-a + a + b + 1 : ℤ) : ZMod n) = ((b + 1 : ℤ) : ZMod n) := by congr 1; ring
      rw [this]
  have Am : A (c j - 1) ↔ InShape a b (D j - 1) := by
    rw [hcj, show g + ((D j : ℤ) : ZMod n) - 1 = g + ((D j - 1 : ℤ) : ZMod n) by push_cast; ring,
      occ _ (by omega) (by omega)]
    have := hSH.mem j; unfold InShape at this ⊢; constructor
    · rintro (h | h | h) <;> omega
    · intro h; exact Or.inl h
  have Ap : A (c j + 1) ↔ InShape a b (D j + 1) := by
    rw [hcj, show g + ((D j : ℤ) : ZMod n) + 1 = g + ((D j + 1 : ℤ) : ZMod n) by push_cast; ring,
      occ _ (by omega) (by omega)]
    have := hSH.mem j; unfold InShape at this ⊢; constructor
    · rintro (h | h | h) <;> omega
    · intro h; exact Or.inl h
  -- the frame conditions of `m4`
  have hv := occV_view c (c j) o
  have cond1 : ((∃ len, HoleA (fun z => A (c j + sign o * z)) 1 len ∧ 2 ≤ len) ∧
      (fun z => A (c j + sign o * z)) (-1)) ↔
      (if o then (D j = b ∧ A (c j - 1)) else (D j = -a ∧ A (c j + 1))) := by
    simp only [holeA_affine]
    cases o
    · simp only [holeMap, sign, Bool.false_eq_true, ite_false, mul_neg, mul_one, neg_neg,
        neg_one_mul]
      rw [← F2]
      constructor
      · rintro ⟨⟨len, h1, h2⟩, h3⟩; exact ⟨⟨len, by convert h1 using 2; ring, h2⟩, h3⟩
      · rintro ⟨⟨len, h1, h2⟩, h3⟩; exact ⟨⟨len, by convert h1 using 2; ring, h2⟩, h3⟩
    · simp only [holeMap, sign, ite_true, one_mul]
      rw [← F1]
      constructor
      · rintro ⟨⟨len, h1, h2⟩, h3⟩; exact ⟨⟨len, h1, h2⟩, by convert h3 using 2; ring⟩
      · rintro ⟨⟨len, h1, h2⟩, h3⟩; exact ⟨⟨len, h1, h2⟩, by convert h3 using 2; ring⟩
  have cond2 : ((∃ x len, HoleA (fun z => A (c j + sign o * z)) x len ∧ 2 ≤ len ∧
      x + (len : ZMod n) = 0) ∧ (fun z => A (c j + sign o * z)) 1) ↔
      (if o then (D j = -a ∧ A (c j + 1)) else (D j = b ∧ A (c j - 1))) := by
    have ex : ∀ (P : ZMod n → ℕ → Prop), (∃ x, ∃ len : ℕ, P x len ∧ x + (len : ZMod n) = 0) ↔
        ∃ len : ℕ, P (-(len : ZMod n)) len := fun P => by
      constructor
      · rintro ⟨x, len, h, hx⟩
        exact ⟨len, by rw [show -(len : ZMod n) = x by linear_combination -hx]; exact h⟩
      · rintro ⟨len, h⟩; exact ⟨_, len, h, by ring⟩
    simp only [holeA_affine]
    cases o
    · simp only [holeMap, sign, Bool.false_eq_true, ite_false, mul_one, neg_one_mul]
      rw [← F1]
      have := ex (fun x len => HoleA A (c j - (x + len - 1)) len ∧ 2 ≤ len)
      simp only [and_assoc] at this
      rw [this]
      constructor
      · rintro ⟨⟨len, h1, h2⟩, h3⟩
        exact ⟨⟨len, by convert h1 using 2; ring, h2⟩, by convert h3 using 2; ring⟩
      · rintro ⟨⟨len, h1, h2⟩, h3⟩
        exact ⟨⟨len, by convert h1 using 2; ring, h2⟩, by convert h3 using 2; ring⟩
    · simp only [holeMap, sign, ite_true, one_mul]
      rw [← F2]
      have := ex (fun x len => HoleA A (c j + x) len ∧ 2 ≤ len)
      simp only [and_assoc] at this
      rw [this]
      constructor
      · rintro ⟨⟨len, h1, h2⟩, h3⟩
        exact ⟨⟨len, by convert h1 using 2; ring, h2⟩, h3⟩
      · rintro ⟨⟨len, h1, h2⟩, h3⟩
        exact ⟨⟨len, by convert h1 using 2; ring, h2⟩, h3⟩
  -- the move
  unfold grMove
  dsimp only
  rw [hv, if_neg (by rw [o1_iff]; exact nO1), if_neg (by rw [o2_iff]; exact nO2),
    if_neg (by rw [o3_iff]; exact nO3), if_neg (by rw [p_iff]; exact nP),
    if_pos (by rw [twoHoles_iff]; exact hT _ ⟨rfl, by omega⟩)]
  unfold mT4
  have hmem := hSH.mem j
  unfold InShape at hmem
  by_cases hL : D j = -a ∧ 2 ≤ a
  · have hs : stepZ a b (D j) = 1 := by unfold stepZ; rw [if_pos hL]
    rw [hs]
    have hAp : A (c j + 1) := Ap.2 (by unfold InShape; left; omega)
    cases o
    · rw [if_pos (cond1.2 ⟨hL.1, hAp⟩)]
      rw [hcj]; simp only [Move.delta, sign, Bool.false_eq_true, ite_false]; push_cast; ring
    · rw [if_neg (fun h => by have := (cond1.1 h).1; omega), if_pos (cond2.2 ⟨hL.1, hAp⟩)]
      rw [hcj]; simp only [Move.delta, sign, ite_true]; push_cast; ring
  · by_cases hR : D j = b ∧ 2 ≤ b
    · have hs : stepZ a b (D j) = -1 := by unfold stepZ; rw [if_neg hL, if_pos hR]
      rw [hs]
      have hAm : A (c j - 1) := Am.2 (by unfold InShape; right; omega)
      cases o
      · rw [if_neg (fun h => by have := (cond1.1 h).1; omega), if_pos (cond2.2 ⟨hR.1, hAm⟩)]
        rw [hcj]; simp only [Move.delta, sign, Bool.false_eq_true, ite_false]; push_cast; ring
      · rw [if_pos (cond1.2 ⟨hR.1, hAm⟩)]
        rw [hcj]; simp only [Move.delta, sign, ite_true]; push_cast; ring
    · have hs : stepZ a b (D j) = 0 := by unfold stepZ; rw [if_neg hL, if_neg hR]
      rw [hs]
      have nc : ∀ o' : Bool, ¬ (if o' then (D j = b ∧ A (c j - 1)) else (D j = -a ∧ A (c j + 1))) ∧
          ¬ (if o' then (D j = -a ∧ A (c j + 1)) else (D j = b ∧ A (c j - 1))) := by
        intro o'
        have n1 : ¬ (D j = b ∧ A (c j - 1)) := fun ⟨h1, h2⟩ => by
          have := Am.1 h2; unfold InShape at this; omega
        have n2 : ¬ (D j = -a ∧ A (c j + 1)) := fun ⟨h1, h2⟩ => by
          have := Ap.1 h2; unfold InShape at this; omega
        cases o' <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> exact ⟨by tauto, by tauto⟩
      rw [if_neg (fun h => (nc o).1 (cond1.1 h)), if_neg (fun h => (nc o).2 (cond2.1 h)), hcj]
      simp [Move.delta]

#print axioms contractRule_gatherRing

/-! ## 4. One island -/

theorem notO3_four {n : ℕ} (A : ZMod n → Prop) {y₁ y₂ y₃ y₄ : ZMod n} (h₁ : A y₁) (h₂ : A y₂)
    (h₃ : A y₃) (h₄ : A y₄) (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h14 : y₁ ≠ y₄) (h23 : y₂ ≠ y₃)
    (h24 : y₂ ≠ y₄) (h34 : y₃ ≠ y₄) : ¬ O3A A := by
  rintro ⟨x, hx⟩
  rcases (hx _).1 h₁ with e₁ | e₁ | e₁ <;> rcases (hx _).1 h₂ with e₂ | e₂ | e₂ <;>
    rcases (hx _).1 h₃ with e₃ | e₃ | e₃ <;> rcases (hx _).1 h₄ with e₄ | e₄ | e₄
  all_goals first
    | exact h12 (e₁.trans e₂.symm) | exact h13 (e₁.trans e₃.symm) | exact h14 (e₁.trans e₄.symm)
    | exact h23 (e₂.trans e₃.symm) | exact h24 (e₂.trans e₄.symm) | exact h34 (e₃.trans e₄.symm)

section island

variable {n k : ℕ} (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ) (l r : ℤ)

/-- **The hole of one island `[l, r]`**: the nodes after `r`. -/
theorem holes_island [NeZero n] (hD : ∀ i, c i = b₀ + (D i : ZMod n)) (hIs : RingRRIsland.IslI D l r)
    (hlr : l ≤ r) (h2 : r - l + 2 ≤ (n : ℤ)) (y : ZMod n) (len : ℕ) :
    HoleA (OccC c) y len ↔ (y = b₀ + ((r + 1 : ℤ) : ZMod n) ∧ (len : ℤ) = n - (r - l + 1)) := by
  have hS : ∀ y, (l ≤ y ∧ y ≤ r) → l ≤ y ∧ y < l + n := fun y hy => by omega
  have hw := hole_win c b₀ D (fun x => l ≤ x ∧ x ≤ r) l hD hIs.mem
    (fun y hy => hIs.cover y hy.1 hy.2) hS ⟨le_rfl, hlr⟩
  obtain ⟨y₀, h1, h3, rfl⟩ := win_rep b₀ l y
  rw [hw y₀ h1 h3 len]
  constructor
  · rintro ⟨l1, l2, l3, l4, l5, l6⟩
    have h0 := l6 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at h0
    have hy : y₀ = r + 1 := by omega
    refine ⟨by rw [hy], ?_⟩
    rcases l5 with l5 | l5 <;> omega
  · rintro ⟨hy, hl⟩
    have hy0 := eq_win b₀ l y₀ (r + 1) h1 h3 (by omega) (by omega) hy
    subst hy0
    refine ⟨by omega, by omega, by omega, ⟨by omega, by omega⟩, Or.inl (by omega),
      fun m hm => by omega⟩

end island

/-- **Task T3: GATHERRING answers as `IslandRule` asks.** -/
theorem islandRule_gatherRing (n : ℕ) : RingRRIsland.IslandRule (grMove n) := by
  intro k c b₀ D l r hD hIs hlr hn j o
  haveI : NeZero n := ⟨by omega⟩
  have hS : ∀ y, (l ≤ y ∧ y ≤ r) → l ≤ y ∧ y < l + n := fun y hy => by omega
  have hocc := occ_near c b₀ D (fun x => l ≤ x ∧ x ≤ r) l hD hIs.mem
    (fun y hy => hIs.cover y hy.1 hy.2) hS
  have occ : ∀ x : ℤ, l - 1 ≤ x → x ≤ r + 1 → (OccC c (b₀ + (x : ZMod n)) ↔ (l ≤ x ∧ x ≤ r)) := by
    intro x h1 h2
    rw [hocc x (by omega) (by omega)]
    constructor
    · rintro (h | h | h) <;> omega
    · intro h; exact Or.inl h
  set h : ℕ := ((n : ℤ) - (r - l + 1)).toNat with hhdef
  have hchar : ∀ y len, HoleA (OccC c) y len ↔ (y = b₀ + ((r + 1 : ℤ) : ZMod n) ∧ len = h) := by
    intro y len
    rw [holes_island c b₀ D l r hD hIs (by omega) (by omega)]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; omega⟩
  obtain ⟨hOne, hTwo, -⟩ := one_char (OccC c) hchar
  have hw := eq_win (n := n) b₀ l
  have dne : ∀ u w : ℤ, l ≤ u → u < l + n → l ≤ w → w < l + n → u ≠ w →
      b₀ + (u : ZMod n) ≠ b₀ + (w : ZMod n) := fun u w h1 h2 h3 h4 huw he =>
    huw (hw u w h1 h2 h3 h4 he)
  have o0 := (occ l (by omega) (by omega)).2 ⟨le_rfl, by omega⟩
  have o1 := (occ (l + 1) (by omega) (by omega)).2 ⟨by omega, by omega⟩
  have o2 := (occ (l + 2) (by omega) (by omega)).2 ⟨by omega, by omega⟩
  have o3 := (occ (l + 3) (by omega) (by omega)).2 ⟨by omega, by omega⟩
  have d01 := dne l (l + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d02 := dne l (l + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d03 := dne l (l + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d12 := dne (l + 1) (l + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d13 := dne (l + 1) (l + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d23 := dne (l + 2) (l + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  have nO1 := notO1_of (OccC c) o0 o1 d01
  have nO2 := notO2_of (OccC c) o0 o1 o2 d01 d02 d12
  have nP := notP_of (OccC c) o0 o1 o2 d01 d02 d12
  have nO3 := notO3_four (OccC c) o0 o1 o2 o3 d01 d02 d03 d12 d13 d23
  have hcj : c j = b₀ + ((D j : ℤ) : ZMod n) := hD j
  have hmj := hIs.mem j
  have Ap : OccC c (c j + 1) ↔ D j + 1 ≤ r := by
    rw [hcj, show b₀ + ((D j : ℤ) : ZMod n) + 1 = b₀ + ((D j + 1 : ℤ) : ZMod n) by push_cast; ring,
      occ _ (by omega) (by omega)]; omega
  have Am : OccC c (c j - 1) ↔ l ≤ D j - 1 := by
    rw [hcj, show b₀ + ((D j : ℤ) : ZMod n) - 1 = b₀ + ((D j - 1 : ℤ) : ZMod n) by push_cast; ring,
      occ _ (by omega) (by omega)]; omega
  unfold grMove
  dsimp only
  rw [occV_view, if_neg (by rw [o1_iff]; exact nO1), if_neg (by rw [o2_iff]; exact nO2),
    if_neg (by rw [o3_iff]; exact nO3), if_neg (by rw [p_iff]; exact nP),
    if_neg (by rw [twoHoles_iff]; exact hTwo _),
    if_pos (by rw [oneHole_iff, hOne]; omega)]
  unfold mT3 RingRRIsland.outZ
  beta_reduce
  have spT : c j + sign true * 1 = c j + 1 := by simp [sign]
  have spF : c j + sign false * 1 = c j - 1 := by simp [sign]; ring
  have smT : c j + sign true * -1 = c j - 1 := by simp [sign]; ring
  have smF : c j + sign false * -1 = c j + 1 := by simp [sign]
  have fin : ∀ (o : Bool) (M : Move), sign o * M.delta = ((D j + RingRRIsland.outZ l r (D j) : ℤ) : ZMod n) - (D j : ZMod n) →
      c j + sign o * M.delta = b₀ + ((D j + RingRRIsland.outZ l r (D j) : ℤ) : ZMod n) := by
    intro o M h; rw [h, hcj]; ring
  unfold RingRRIsland.outZ at fin
  cases o
  · rw [spF, smF]
    by_cases hl : D j = l
    · rw [if_pos (by rw [Am]; omega)]
      apply fin; rw [if_pos hl]; simp [sign, Move.delta]
    · rw [if_neg (by rw [Am]; omega)]
      by_cases hr : D j = r
      · rw [if_pos (by rw [Ap]; omega)]
        apply fin; rw [if_neg hl, if_pos hr]; simp [sign, Move.delta]
      · rw [if_neg (by rw [Ap]; omega)]
        apply fin; rw [if_neg hl, if_neg hr]; simp [sign, Move.delta]
  · rw [spT, smT]
    by_cases hr : D j = r
    · rw [if_pos (by rw [Ap]; omega)]
      apply fin; rw [if_neg (by omega), if_pos hr]; simp [sign, Move.delta]
    · rw [if_neg (by rw [Ap]; omega)]
      by_cases hl : D j = l
      · rw [if_pos (by rw [Am]; omega)]
        apply fin; rw [if_pos hl]; simp [sign, Move.delta]
      · rw [if_neg (by rw [Am]; omega)]
        apply fin; rw [if_neg hl, if_neg hr]; simp [sign, Move.delta]

#print axioms islandRule_gatherRing

/-! ## 5. Task T2: `HoleRule`, `Hole6Rule`, `FullRule` -/

/-- The value of a cast integer of `[0, n)`. -/
theorem val_int {n : ℕ} [NeZero n] (v : ℤ) (h1 : 0 ≤ v) (h2 : v < n) : (((v : ZMod n).val : ℕ) : ℤ) = v := by
  rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h1 h2

/-- **Where the hole of one island lies in a robot's frame**: `r + 1 − d` ahead (frame `+`) or
`d − l + 1` (frame `−`). -/
theorem frame_hole_island {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (b₀ : ZMod n) (l r d H : ℤ)
    (hH : H = n - (r - l + 1)) (hd1 : l ≤ d) (hd2 : d ≤ r) (hH1 : 1 ≤ H)
    (hchar : ∀ y len, HoleA (OccC c) y len ↔ (y = b₀ + ((r + 1 : ℤ) : ZMod n) ∧ (len : ℤ) = H))
    (o : Bool) (P : ℕ → ℕ → Prop) :
    (∃ x len, HoleA (fun z => OccC c ((b₀ + (d : ZMod n)) + sign o * z)) x len ∧ P x.val len) ↔
      P (if o then (r + 1 - d).toNat else (d - l + 1).toNat) H.toNat := by
  simp only [holeA_affine, hchar]
  cases o
  · simp only [holeMap, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨x, len, ⟨hx, hl⟩, hP⟩
      have hl' : len = H.toNat := by omega
      subst hl'
      have hxv : x = ((d - r - H : ℤ) : ZMod n) := by
        rw [show ((H.toNat : ℕ) : ZMod n) = ((H : ℤ) : ZMod n) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]] at hx
        push_cast at hx ⊢; linear_combination -hx
      have hv : x.val = (d - l + 1).toNat := by
        have := val_int (n := n) (d - l + 1) (by omega) (by omega)
        rw [hxv]
        have e : ((d - r - H : ℤ) : ZMod n) = ((d - l + 1 : ℤ) : ZMod n) := by
          rw [show d - r - H = d - l + 1 - n by omega]; push_cast; rw [ZMod.natCast_self]; ring
        rw [e]; omega
      rw [hv] at hP; exact hP
    · intro hP
      refine ⟨((d - l + 1 : ℤ) : ZMod n), H.toNat, ⟨?_, by omega⟩, ?_⟩
      · rw [show ((H.toNat : ℕ) : ZMod n) = ((H : ℤ) : ZMod n) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
        rw [hH]; push_cast; rw [ZMod.natCast_self]; ring
      · have := val_int (n := n) (d - l + 1) (by omega) (by omega)
        rw [show ((d - l + 1 : ℤ) : ZMod n).val = (d - l + 1).toNat by omega]; exact hP
  · simp only [holeMap, ite_true]
    constructor
    · rintro ⟨x, len, ⟨hx, hl⟩, hP⟩
      have hl' : len = H.toNat := by omega
      subst hl'
      have hxv : x = ((r + 1 - d : ℤ) : ZMod n) := by push_cast at hx ⊢; linear_combination hx
      have hv : x.val = (r + 1 - d).toNat := by
        have := val_int (n := n) (r + 1 - d) (by omega) (by omega)
        rw [hxv]; omega
      rw [hv] at hP; exact hP
    · intro hP
      refine ⟨((r + 1 - d : ℤ) : ZMod n), H.toNat, ⟨by push_cast; ring_nf, by omega⟩, ?_⟩
      have := val_int (n := n) (r + 1 - d) (by omega) (by omega)
      rw [show ((r + 1 - d : ℤ) : ZMod n).val = (r + 1 - d).toNat by omega]; exact hP

/-- **The facts of one island of at least four nodes.** -/
theorem island_facts {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ)
    (l r : ℤ) (hD : ∀ i, c i = b₀ + (D i : ZMod n)) (hIs : RingRRIsland.IslI D l r)
    (hlr : l + 3 ≤ r) (h2 : r - l + 2 ≤ (n : ℤ)) :
    ¬ O1A (OccC c) ∧ ¬ O2A (OccC c) ∧ ¬ O3A (OccC c) ∧ ¬ PA (OccC c) ∧
    (∀ y len, HoleA (OccC c) y len ↔ (y = b₀ + ((r + 1 : ℤ) : ZMod n) ∧ (len : ℤ) = n - (r - l + 1))) ∧
    (∀ j, (OccC c (c j + 1) ↔ D j + 1 ≤ r) ∧ (OccC c (c j - 1) ↔ l ≤ D j - 1)) := by
  have hS : ∀ y, (l ≤ y ∧ y ≤ r) → l ≤ y ∧ y < l + n := fun y hy => by omega
  have hocc := occ_near c b₀ D (fun x => l ≤ x ∧ x ≤ r) l hD hIs.mem
    (fun y hy => hIs.cover y hy.1 hy.2) hS
  have occ : ∀ x : ℤ, l - 1 ≤ x → x ≤ r + 1 → (OccC c (b₀ + (x : ZMod n)) ↔ (l ≤ x ∧ x ≤ r)) := by
    intro x h1 h3
    rw [hocc x (by omega) (by omega)]
    constructor
    · rintro (h | h | h) <;> omega
    · intro h; exact Or.inl h
  have hw := eq_win (n := n) b₀ l
  have dne : ∀ u w : ℤ, l ≤ u → u < l + n → l ≤ w → w < l + n → u ≠ w →
      b₀ + (u : ZMod n) ≠ b₀ + (w : ZMod n) := fun u w h1 h3 h4 h5 huw he =>
    huw (hw u w h1 h3 h4 h5 he)
  have o0 := (occ l (by omega) (by omega)).2 ⟨le_rfl, by omega⟩
  have o1 := (occ (l + 1) (by omega) (by omega)).2 ⟨by omega, by omega⟩
  have o2 := (occ (l + 2) (by omega) (by omega)).2 ⟨by omega, by omega⟩
  have o3 := (occ (l + 3) (by omega) (by omega)).2 ⟨by omega, by omega⟩
  have d01 := dne l (l + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d02 := dne l (l + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d03 := dne l (l + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d12 := dne (l + 1) (l + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d13 := dne (l + 1) (l + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  have d23 := dne (l + 2) (l + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨notO1_of _ o0 o1 d01, notO2_of _ o0 o1 o2 d01 d02 d12,
    notO3_four _ o0 o1 o2 o3 d01 d02 d03 d12 d13 d23, notP_of _ o0 o1 o2 d01 d02 d12,
    holes_island c b₀ D l r hD hIs (by omega) h2, fun j => ⟨?_, ?_⟩⟩
  · have hmj := hIs.mem j
    rw [hD j, show b₀ + ((D j : ℤ) : ZMod n) + 1 = b₀ + ((D j + 1 : ℤ) : ZMod n) by push_cast; ring,
      occ _ (by omega) (by omega)]; omega
  · have hmj := hIs.mem j
    rw [hD j, show b₀ + ((D j : ℤ) : ZMod n) - 1 = b₀ + ((D j - 1 : ℤ) : ZMod n) by push_cast; ring,
      occ _ (by omega) (by omega)]; omega

theorem sign_pm {n : ℕ} (p : ZMod n) :
    p + sign true * 1 = p + 1 ∧ p + sign false * 1 = p - 1 ∧ p + sign true * -1 = p - 1 ∧
      p + sign false * -1 = p + 1 := by
  refine ⟨by simp [sign], by simp [sign]; ring, by simp [sign]; ring, by simp [sign]⟩

/-- **Task T2 with a hole of one to four nodes: GATHERRING answers as `HoleRule` asks.** -/
theorem holeRule_gatherRing (n : ℕ) : RingRRSplit.HoleRule (grMove n) := by
  intro h6n k c b₀ D l r hD hIs hl3 h2 h5 hsp j o
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨nO1, nO2, nO3, nP, hchar0, hnb⟩ := island_facts c b₀ D l r hD hIs hl3 h2
  set H : ℤ := n - (r - l + 1) with hHdef
  have hchar : ∀ y len, HoleA (OccC c) y len ↔ (y = b₀ + ((r + 1 : ℤ) : ZMod n) ∧ len = H.toNat) :=
    fun y len => by rw [hchar0]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  obtain ⟨hOne, hTwo, hNo⟩ := one_char (OccC c) hchar
  obtain ⟨Ap, Am⟩ := hnb j
  have hmj := hIs.mem j
  have hcj := hD j
  obtain ⟨spT, spF, smT, smF⟩ := sign_pm (c j)
  have hB := frame_hole_island c b₀ l r (D j) H hHdef hmj.1 hmj.2 (by omega)
    (fun y len => by rw [hchar0]) o (fun xv len => n + 1 < 2 * xv + len)
  rw [← hcj] at hB
  unfold grMove
  dsimp only
  rw [occV_view, if_neg (by rw [o1_iff]; exact nO1), if_neg (by rw [o2_iff]; exact nO2),
    if_neg (by rw [o3_iff]; exact nO3), if_neg (by rw [p_iff]; exact nP),
    if_neg (by rw [twoHoles_iff]; exact hTwo _),
    if_neg (by rw [oneHole_iff, hOne]; omega),
    if_pos (Or.inr (by rw [oneHole_iff, hOne]; omega))]
  unfold mT2
  dsimp only
  have h6 : ¬ (n = 6 ∧ OneHoleA (fun z => OccC c (c j + sign o * z)) fun l => l = 1) := by
    rintro ⟨h6, h1⟩
    rw [oneHole_iff, hOne] at h1
    rcases hsp with h | h <;> omega
  by_cases hin : l < D j ∧ D j < r
  · have hboth : OccC c (c j + sign o * 1) ∧ OccC c (c j + sign o * -1) := by
      cases o
      · rw [spF, smF]; exact ⟨Am.2 (by omega), Ap.2 (by omega)⟩
      · rw [spT, smT]; exact ⟨Ap.2 (by omega), Am.2 (by omega)⟩
    rw [if_pos hboth, if_neg (by rw [noHole_iff]; exact hNo), if_neg h6]
    by_cases hb : ∃ x len, HoleA (fun z => OccC c (c j + sign o * z)) x len ∧
        n + 1 < 2 * x.val + len
    · rw [if_pos hb]
      have hb' := hB.1 hb
      cases o
      · change n + 1 < 2 * (D j - l + 1).toNat + H.toNat at hb'
        refine ⟨1, Or.inr ⟨hin.1, hin.2, fun h => by omega, fun _ => rfl, Or.inl rfl⟩, ?_⟩
        rw [hcj]; simp [sign, Move.delta]; ring
      · change n + 1 < 2 * (r + 1 - D j).toNat + H.toNat at hb'
        refine ⟨-1, Or.inr ⟨hin.1, hin.2, fun _ => rfl, fun h => by omega, Or.inr rfl⟩, ?_⟩
        rw [hcj]; simp [sign, Move.delta]; ring
    · rw [if_neg hb]
      have hb' : ¬ _ := fun h => hb (hB.2 h)
      cases o
      · change ¬ (n + 1 < 2 * (D j - l + 1).toNat + H.toNat) at hb'
        refine ⟨-1, Or.inr ⟨hin.1, hin.2, fun _ => rfl, fun h => by omega, Or.inr rfl⟩, ?_⟩
        rw [hcj]; simp [sign, Move.delta]; ring
      · change ¬ (n + 1 < 2 * (r + 1 - D j).toNat + H.toNat) at hb'
        refine ⟨1, Or.inr ⟨hin.1, hin.2, fun h => by omega, fun _ => rfl, Or.inl rfl⟩, ?_⟩
        rw [hcj]; simp [sign, Move.delta]; ring
  · clear hB
    have hnot : ¬ (OccC c (c j + sign o * 1) ∧ OccC c (c j + sign o * -1)) := by
      cases o
      · rw [spF, smF]; rintro ⟨h1, h3⟩; have := Am.1 h1; have := Ap.1 h3; omega
      · rw [spT, smT]; rintro ⟨h1, h3⟩; have := Ap.1 h1; have := Am.1 h3; omega
    rw [if_neg hnot]
    refine ⟨0, Or.inl ⟨by omega, rfl⟩, ?_⟩
    rw [hcj]; simp [Move.delta]

#print axioms holeRule_gatherRing

/-- **The full ring: GATHERRING answers as `FullRule` asks** (`n ≥ 7`). -/
theorem fullRule_gatherRing (n : ℕ) (h7 : 7 ≤ n) : RingRRFull.FullRule (grMove n) := by
  intro k c hsurj j o
  haveI : NeZero n := ⟨by omega⟩
  have hall : ∀ x, OccC c x := hsurj
  have hno : ∀ y len, ¬ HoleA (OccC c) y len := fun y len h => h.2.2.2.2 0 h.1 (by simpa using hall _)
  obtain ⟨hNo, hOne, hTwo⟩ := none_char (OccC c) hno
  have dne : ∀ u w : ℤ, 0 ≤ u → u < n → 0 ≤ w → w < n → u ≠ w →
      (0 : ZMod n) + (u : ZMod n) ≠ 0 + (w : ZMod n) := fun u w h1 h3 h4 h5 huw he =>
    huw (eq_win (0 : ZMod n) 0 u w h1 (by omega) h4 (by omega) he)
  have nO1 := notO1_of _ (hall ((0 : ZMod n) + ((0 : ℤ) : ZMod n))) (hall (0 + ((1 : ℤ) : ZMod n)))
    (dne 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  have nO2 := notO2_of _ (hall ((0 : ZMod n) + ((0 : ℤ) : ZMod n))) (hall (0 + ((1 : ℤ) : ZMod n)))
    (hall (0 + ((2 : ℤ) : ZMod n))) (dne 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
    (dne 0 2 (by omega) (by omega) (by omega) (by omega) (by omega))
    (dne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))
  have nP := notP_of _ (hall ((0 : ZMod n) + ((0 : ℤ) : ZMod n))) (hall (0 + ((1 : ℤ) : ZMod n)))
    (hall (0 + ((2 : ℤ) : ZMod n))) (dne 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
    (dne 0 2 (by omega) (by omega) (by omega) (by omega) (by omega))
    (dne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))
  have nO3 := notO3_four _ (hall ((0 : ZMod n) + ((0 : ℤ) : ZMod n))) (hall (0 + ((1 : ℤ) : ZMod n)))
    (hall (0 + ((2 : ℤ) : ZMod n))) (hall (0 + ((3 : ℤ) : ZMod n)))
    (dne 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
    (dne 0 2 (by omega) (by omega) (by omega) (by omega) (by omega))
    (dne 0 3 (by omega) (by omega) (by omega) (by omega) (by omega))
    (dne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))
    (dne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega))
    (dne 2 3 (by omega) (by omega) (by omega) (by omega) (by omega))
  unfold grMove
  dsimp only
  rw [occV_view, if_neg (by rw [o1_iff]; exact nO1), if_neg (by rw [o2_iff]; exact nO2),
    if_neg (by rw [o3_iff]; exact nO3), if_neg (by rw [p_iff]; exact nP),
    if_neg (by rw [twoHoles_iff]; exact hTwo _),
    if_neg (by rw [oneHole_iff]; exact hOne _),
    if_pos (Or.inl (by rw [noHole_iff]; exact hNo))]
  unfold mT2
  dsimp only
  rw [if_pos ⟨hall _, hall _⟩, if_pos (by rw [noHole_iff]; exact hNo)]
  refine ⟨if o then 1 else -1, by cases o <;> simp, ?_⟩
  cases o <;> simp [sign, Move.delta]

#print axioms fullRule_gatherRing

/-- **The 6-ring with a hole of one node: GATHERRING answers as `Hole6Rule` asks.** -/
theorem hole6Rule_gatherRing (n : ℕ) : RingRRFull.Hole6Rule (grMove n) := by
  intro h6 k c b₀ D l hD hIs j o
  subst h6
  obtain ⟨nO1, nO2, nO3, nP, hchar0, hnb⟩ :=
    island_facts c b₀ D l (l + 4) hD hIs (by omega) (by push_cast; omega)
  have hchar : ∀ y len, HoleA (OccC c) y len ↔ (y = b₀ + ((l + 4 + 1 : ℤ) : ZMod 6) ∧ len = 1) :=
    fun y len => by
      rw [hchar0]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by push_cast at h2 ⊢; omega⟩
  obtain ⟨hOne, hTwo, hNo⟩ := one_char (OccC c) hchar
  obtain ⟨Ap, Am⟩ := hnb j
  have hmj := hIs.mem j
  have hcj := hD j
  obtain ⟨spT, spF, smT, smF⟩ := sign_pm (c j)
  have hc1 : ∀ y len, HoleA (OccC c) y len ↔ (y = b₀ + ((l + 4 + 1 : ℤ) : ZMod 6) ∧ (len : ℤ) = 1) :=
    fun y len => by
      rw [hchar0]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by push_cast at h2 ⊢; omega⟩
  have hF := frame_hole_island c b₀ l (l + 4) (D j) 1 (by push_cast; ring) hmj.1 hmj.2 le_rfl
    hc1 o (fun xv len => 2 * xv + len < 6 + 1)
  have hB := frame_hole_island c b₀ l (l + 4) (D j) 1 (by push_cast; ring) hmj.1 hmj.2 le_rfl
    hc1 o (fun xv len => 6 + 1 < 2 * xv + len)
  rw [← hcj] at hF hB
  unfold grMove
  dsimp only
  rw [occV_view, if_neg (by rw [o1_iff]; exact nO1), if_neg (by rw [o2_iff]; exact nO2),
    if_neg (by rw [o3_iff]; exact nO3), if_neg (by rw [p_iff]; exact nP),
    if_neg (by rw [twoHoles_iff]; exact hTwo _),
    if_neg (by rw [oneHole_iff, hOne]; omega),
    if_pos (Or.inr (by rw [oneHole_iff, hOne]; omega))]
  unfold mT2 RingRRFull.sixZ
  dsimp only
  by_cases hin : l < D j ∧ D j < l + 4
  · have hboth : OccC c (c j + sign o * 1) ∧ OccC c (c j + sign o * -1) := by
      cases o
      · rw [spF, smF]; exact ⟨Am.2 (by omega), Ap.2 (by omega)⟩
      · rw [spT, smT]; exact ⟨Ap.2 (by omega), Am.2 (by omega)⟩
    rw [if_pos hboth, if_neg (by rw [noHole_iff]; exact hNo),
      if_pos ⟨rfl, by rw [oneHole_iff, hOne]⟩]
    have hd : D j = l + 1 ∨ D j = l + 2 ∨ D j = l + 3 := by omega
    cases o
    · rcases hd with hd | hd | hd
      · rw [if_pos (hF.2 (by show 2 * (D j - l + 1).toNat + Int.toNat 1 < 6 + 1; omega)), if_pos hd, hcj]
        simp [sign, Move.delta]; push_cast; ring
      · rw [if_neg (fun h => by have := hF.1 h; change 2 * (D j - l + 1).toNat + Int.toNat 1 < 6 + 1 at this; omega),
          if_neg (fun h => by have := hB.1 h; change 6 + 1 < 2 * (D j - l + 1).toNat + Int.toNat 1 at this; omega),
          if_neg (by omega), if_neg (by omega), hcj]
        simp [Move.delta]
      · rw [if_neg (fun h => by have := hF.1 h; change 2 * (D j - l + 1).toNat + Int.toNat 1 < 6 + 1 at this; omega),
          if_pos (hB.2 (by show 6 + 1 < 2 * (D j - l + 1).toNat + Int.toNat 1; omega)), if_neg (by omega),
          if_pos hd, hcj]
        simp [sign, Move.delta]; push_cast; ring
    · rcases hd with hd | hd | hd
      · rw [if_neg (fun h => by have := hF.1 h; change 2 * (l + 4 + 1 - D j).toNat + Int.toNat 1 < 6 + 1 at this; omega),
          if_pos (hB.2 (by show 6 + 1 < 2 * (l + 4 + 1 - D j).toNat + Int.toNat 1; omega)), if_pos hd, hcj]
        simp [sign, Move.delta]; push_cast; ring
      · rw [if_neg (fun h => by have := hF.1 h; change 2 * (l + 4 + 1 - D j).toNat + Int.toNat 1 < 6 + 1 at this; omega),
          if_neg (fun h => by have := hB.1 h; change 6 + 1 < 2 * (l + 4 + 1 - D j).toNat + Int.toNat 1 at this; omega),
          if_neg (by omega), if_neg (by omega), hcj]
        simp [Move.delta]
      · rw [if_pos (hF.2 (by show 2 * (l + 4 + 1 - D j).toNat + Int.toNat 1 < 6 + 1; omega)), if_neg (by omega), if_pos hd, hcj]
        simp [sign, Move.delta]; push_cast; ring
  · clear hF hB
    have hnot : ¬ (OccC c (c j + sign o * 1) ∧ OccC c (c j + sign o * -1)) := by
      cases o
      · rw [spF, smF]; rintro ⟨h1, h3⟩; have := Am.1 h1; have := Ap.1 h3; omega
      · rw [spT, smT]; rintro ⟨h1, h3⟩; have := Ap.1 h1; have := Am.1 h3; omega
    rw [if_neg hnot, if_neg (by omega), if_neg (by omega), hcj]
    simp [Move.delta]

#print axioms hole6Rule_gatherRing

/-! ## 6. Task T1, two holes of one node: `PairRule`, `AllTwoRule` -/

/-- **The facts of two holes of one node** (`d₀` inside `[l, r]`, `r − l + 2 = n`, `n ≥ 5`). -/
theorem twoOnes_facts {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ)
    (l r d₀ : ℤ) (hD : ∀ i, c i = b₀ + (D i : ZMod n)) (hT : RingRRPair.TO D l r d₀)
    (hn : r - l + 2 = (n : ℤ)) (h5 : 5 ≤ n) :
    ¬ O1A (OccC c) ∧ ¬ O2A (OccC c) ∧ ¬ O3A (OccC c) ∧ ¬ PA (OccC c) ∧
    (∀ y len, HoleA (OccC c) y len ↔ (y = b₀ + ((d₀ : ℤ) : ZMod n) ∧ len = 1) ∨
      (y = b₀ + ((r + 1 : ℤ) : ZMod n) ∧ len = 1)) ∧
    b₀ + ((d₀ : ℤ) : ZMod n) ≠ b₀ + ((r + 1 : ℤ) : ZMod n) ∧
    (∀ x : ℤ, l - 1 ≤ x → x ≤ r + 1 → (OccC c (b₀ + (x : ZMod n)) ↔ (l ≤ x ∧ x ≤ r ∧ x ≠ d₀))) := by
  have hl := hT.hl; have hr := hT.hr
  have hS : ∀ y, (l ≤ y ∧ y ≤ r ∧ y ≠ d₀) → l ≤ y ∧ y < l + n := fun y hy => by omega
  have hocc := occ_near c b₀ D (fun x => l ≤ x ∧ x ≤ r ∧ x ≠ d₀) l hD hT.mem
    (fun y hy => hT.cover y hy.1 hy.2.1 hy.2.2) hS
  have occ : ∀ x : ℤ, l - 1 ≤ x → x ≤ r + 1 →
      (OccC c (b₀ + (x : ZMod n)) ↔ (l ≤ x ∧ x ≤ r ∧ x ≠ d₀)) := by
    intro x h1 h3
    rw [hocc x (by omega) (by omega)]
    constructor
    · rintro (h | h | h) <;> omega
    · intro h; exact Or.inl h
  have hw := eq_win (n := n) b₀ l
  have dne : ∀ u w : ℤ, l ≤ u → u < l + n → l ≤ w → w < l + n → u ≠ w →
      b₀ + (u : ZMod n) ≠ b₀ + (w : ZMod n) := fun u w h1 h3 h4 h5 huw he =>
    huw (hw u w h1 h3 h4 h5 he)
  -- three occupied nodes, and the gap at `d₀`
  obtain ⟨u₁, u₂, u₃, hu⟩ : ∃ u₁ u₂ u₃ : ℤ, (l ≤ u₁ ∧ u₁ ≤ r ∧ u₁ ≠ d₀) ∧
      (l ≤ u₂ ∧ u₂ ≤ r ∧ u₂ ≠ d₀) ∧ (l ≤ u₃ ∧ u₃ ≤ r ∧ u₃ ≠ d₀) ∧ u₁ < u₂ ∧ u₂ < u₃ := by
    by_cases h1 : d₀ = l + 1
    · exact ⟨l, l + 2, l + 3, by omega⟩
    · by_cases h2 : d₀ = l + 2
      · exact ⟨l, l + 1, l + 3, by omega⟩
      · exact ⟨l, l + 1, l + 2, by omega⟩
  obtain ⟨h1, h2, h3, h12, h23⟩ := hu
  have o1 := (occ u₁ (by omega) (by omega)).2 h1
  have o2 := (occ u₂ (by omega) (by omega)).2 h2
  have o3 := (occ u₃ (by omega) (by omega)).2 h3
  have e12 := dne u₁ u₂ (by omega) (by omega) (by omega) (by omega) (by omega)
  have e13 := dne u₁ u₃ (by omega) (by omega) (by omega) (by omega) (by omega)
  have e23 := dne u₂ u₃ (by omega) (by omega) (by omega) (by omega) (by omega)
  have nO3 : ¬ O3A (OccC c) := by
    have g1 := (occ (d₀ - 1) (by omega) (by omega)).2 ⟨by omega, by omega, by omega⟩
    have g2 := (occ (d₀ + 1) (by omega) (by omega)).2 ⟨by omega, by omega, by omega⟩
    have g3 : ¬ OccC c (b₀ + ((d₀ : ℤ) : ZMod n)) := fun h => by
      have := (occ d₀ (by omega) (by omega)).1 h; omega
    refine notO3_gap _ h5 g1 ?_ ?_
    · convert g2 using 1; push_cast; ring
    · intro h; apply g3; convert h using 1; push_cast; ring
  refine ⟨notO1_of _ o1 o2 e12, notO2_of _ o1 o2 o3 e12 e13 e23, nO3,
    notP_of _ o1 o2 o3 e12 e13 e23,
    fun y len => ?_, dne _ _ (by omega) (by omega) (by omega) (by omega) (by omega), occ⟩
  -- the holes
  have hw' := hole_win c b₀ D (fun x => l ≤ x ∧ x ≤ r ∧ x ≠ d₀) l hD hT.mem
    (fun y hy => hT.cover y hy.1 hy.2.1 hy.2.2) hS ⟨le_rfl, by omega, by omega⟩
  obtain ⟨y₀, g1, g2, rfl⟩ := win_rep b₀ l y
  rw [hw' y₀ g1 g2 len]
  constructor
  · rintro ⟨l1, l2, l3, l4, l5, l6⟩
    have h0 := l6 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at h0
    by_cases hy : y₀ = d₀
    · left
      refine ⟨by rw [hy], ?_⟩
      by_contra hl1
      have := l6 1 (by omega)
      omega
    · right
      have hy' : y₀ = r + 1 := by omega
      refine ⟨by rw [hy'], ?_⟩
      rcases l5 with l5 | l5 <;> omega
  · rintro (⟨hy, rfl⟩ | ⟨hy, rfl⟩)
    · have := eq_win b₀ l y₀ d₀ g1 g2 (by omega) (by omega) hy
      subst this
      refine ⟨le_rfl, by omega, by omega, ⟨by omega, by omega, by omega⟩, Or.inr ⟨by omega, by omega,
        by omega⟩, fun m hm => ?_⟩
      have : m = 0 := by omega
      subst this; simp
    · have := eq_win b₀ l y₀ (r + 1) g1 g2 (by omega) (by omega) hy
      subst this
      refine ⟨le_rfl, by omega, by omega, ⟨by omega, by omega, by omega⟩, Or.inl (by omega),
        fun m hm => ?_⟩
      have : m = 0 := by omega
      subst this; simp only [Nat.cast_zero, add_zero]; omega

section twoOnes

variable {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (b₀ : ZMod n) (D : Fin k → ℤ) (l r d₀ : ℤ)

/-- With two holes of one node, a biggest hole is an empty node. -/
theorem big_twoOnes (hchar : ∀ y len, HoleA (OccC c) y len ↔ (y = b₀ + ((d₀ : ℤ) : ZMod n) ∧ len = 1) ∨
      (y = b₀ + ((r + 1 : ℤ) : ZMod n) ∧ len = 1))
    (hempty : ∀ y, ¬ OccC c y → y = b₀ + ((d₀ : ℤ) : ZMod n) ∨ y = b₀ + ((r + 1 : ℤ) : ZMod n))
    (y : ZMod n) (len : ℕ) : BigA (OccC c) y len ↔ (¬ OccC c y ∧ len = 1) := by
  constructor
  · rintro ⟨h, -⟩
    have hl : len = 1 := by rcases (hchar _ _).1 h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
    exact ⟨fun ho => h.2.2.2.2 0 (by omega) (by simpa using ho), hl⟩
  · rintro ⟨hy, rfl⟩
    refine ⟨(hchar _ _).2 ?_, fun y' l' h' => ?_⟩
    · rcases hempty y hy with h | h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    · rcases (hchar _ _).1 h' with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- **Next to a biggest hole** is having an empty neighbour. -/
theorem nb_twoOnes (hbig : ∀ y len, BigA (OccC c) y len ↔ (¬ OccC c y ∧ len = 1)) (p : ZMod n)
    (o : Bool) :
    ((∃ len, BigA (fun z => OccC c (p + sign o * z)) 1 len) ∨
      (∃ x len, BigA (fun z => OccC c (p + sign o * z)) x len ∧ x + (len : ZMod n) = 0)) ↔
      (¬ OccC c (p + 1) ∨ ¬ OccC c (p - 1)) := by
  have hb : ∀ x len, BigA (fun z => OccC c (p + sign o * z)) x len ↔
      (¬ OccC c (holeMap p o x len) ∧ len = 1) := fun x len =>
    ⟨fun h => (hbig _ _).1 (big_of_affine _ p o x len h),
     fun h => big_to_affine _ p o x len ((hbig _ _).2 h)⟩
  simp only [hb]
  cases o
  · simp only [holeMap, Bool.false_eq_true, ite_false]
    constructor
    · rintro (⟨len, h, rfl⟩ | ⟨x, len, ⟨h, rfl⟩, hx⟩)
      · right; convert h using 2; push_cast; ring
      · left; convert h using 2; rw [show x = -1 by simpa using (by linear_combination hx : x = -1)]
        push_cast; ring
    · rintro (h | h)
      · right; exact ⟨-1, 1, ⟨by convert h using 2; push_cast; ring, rfl⟩, by push_cast; ring⟩
      · left; exact ⟨1, by convert h using 2; push_cast; ring, rfl⟩
  · simp only [holeMap, ite_true]
    constructor
    · rintro (⟨len, h, rfl⟩ | ⟨x, len, ⟨h, rfl⟩, hx⟩)
      · left; exact h
      · right; convert h using 2; rw [show x = -1 by simpa using (by linear_combination hx : x = -1)]
        ring
    · rintro (h | h)
      · left; exact ⟨1, h, rfl⟩
      · right; exact ⟨-1, 1, ⟨by convert h using 2; ring, rfl⟩, by push_cast; ring⟩

end twoOnes

/-- The empty nodes of two holes of one node. -/
theorem empty_twoOnes {n k : ℕ} [NeZero n] (c : Fin k → ZMod n) (b₀ : ZMod n) (l r d₀ : ℤ)
    (hn : r - l + 2 = (n : ℤ))
    (occ : ∀ x : ℤ, l - 1 ≤ x → x ≤ r + 1 → (OccC c (b₀ + (x : ZMod n)) ↔ (l ≤ x ∧ x ≤ r ∧ x ≠ d₀)))
    (y : ZMod n) (hy : ¬ OccC c y) :
    y = b₀ + ((d₀ : ℤ) : ZMod n) ∨ y = b₀ + ((r + 1 : ℤ) : ZMod n) := by
  obtain ⟨x, h1, h2, rfl⟩ := win_rep b₀ l y
  rw [occ x (by omega) (by omega)] at hy
  by_cases hx : x = d₀
  · left; rw [hx]
  · right; rw [show x = r + 1 by omega]

/-- **Two holes of one node: GATHERRING answers as `PairRule` asks** (`n ≥ 5`). -/
theorem pairRule_gatherRing (n : ℕ) (h6 : 5 ≤ n) : RingRRPair.PairRule (grMove n) := by
  intro k c b₀ D l r d₀ hD hT hn h22 j o
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨nO1, nO2, nO3, nP, hchar, hne, occ⟩ := twoOnes_facts c b₀ D l r d₀ hD hT hn h6
  have hbig := big_twoOnes c b₀ r d₀ hchar (empty_twoOnes c b₀ l r d₀ hn occ)
  obtain ⟨hTi, hTo, hOne, hNo⟩ := two_char (OccC c) hne hchar
  have hl := hT.hl; have hr := hT.hr
  have hmj := hT.mem j
  have hcj := hD j
  have aR : OccC c (c j + 1) ↔ (l ≤ D j + 1 ∧ D j + 1 ≤ r ∧ D j + 1 ≠ d₀) := by
    rw [hcj, show b₀ + ((D j : ℤ) : ZMod n) + 1 = b₀ + ((D j + 1 : ℤ) : ZMod n) by push_cast; ring]
    exact occ _ (by omega) (by omega)
  have aL : OccC c (c j - 1) ↔ (l ≤ D j - 1 ∧ D j - 1 ≤ r ∧ D j - 1 ≠ d₀) := by
    rw [hcj, show b₀ + ((D j : ℤ) : ZMod n) - 1 = b₀ + ((D j - 1 : ℤ) : ZMod n) by push_cast; ring]
    exact occ _ (by omega) (by omega)
  -- not every island has two nodes
  have nAll : ¬ AllTwoA (OccC c) := by
    intro hall
    have key : ∀ x : ℤ, l ≤ x → x ≤ r → x ≠ d₀ →
        ((l ≤ x + 1 ∧ x + 1 ≤ r ∧ x + 1 ≠ d₀) ∧ ¬ (l ≤ x - 1 ∧ x - 1 ≤ r ∧ x - 1 ≠ d₀)) ∨
        (¬ (l ≤ x + 1 ∧ x + 1 ≤ r ∧ x + 1 ≠ d₀) ∧ (l ≤ x - 1 ∧ x - 1 ≤ r ∧ x - 1 ≠ d₀)) := by
      intro x h1 h2 h3
      have := hall (b₀ + (x : ZMod n)) ((occ x (by omega) (by omega)).2 ⟨h1, h2, h3⟩)
      rw [show b₀ + (x : ZMod n) + 1 = b₀ + ((x + 1 : ℤ) : ZMod n) by push_cast; ring,
        show b₀ + (x : ZMod n) - 1 = b₀ + ((x - 1 : ℤ) : ZMod n) by push_cast; ring,
        occ _ (by omega) (by omega), occ _ (by omega) (by omega)] at this
      exact this
    by_cases ha : d₀ - l = 2
    · have hb : r - d₀ ≠ 2 := fun h => h22 ⟨by omega, by omega⟩
      by_cases hb1 : r - d₀ = 1
      · have := key r (by omega) le_rfl (by omega); omega
      · have := key (d₀ + 2) (by omega) (by omega) (by omega); omega
    · by_cases ha1 : d₀ - l = 1
      · have := key l le_rfl (by omega) (by omega); omega
      · have := key (l + 1) (by omega) (by omega) (by omega); omega
  unfold grMove
  dsimp only
  rw [occV_view, if_neg (by rw [o1_iff]; exact nO1), if_neg (by rw [o2_iff]; exact nO2),
    if_neg (by rw [o3_iff]; exact nO3), if_neg (by rw [p_iff]; exact nP),
    if_neg (by rw [twoHoles_iff]; intro h; rcases hTo _ h with h | h <;> omega),
    if_neg (by rw [oneHole_iff]; exact hOne _),
    if_neg (by rw [noHole_iff, oneHole_iff]; rintro (h | h); exact hNo h; exact hOne _ h)]
  unfold mT1
  dsimp only
  beta_reduce
  obtain ⟨spT, spF, smT, smF⟩ := sign_pm (c j)
  have fin : ∀ (M : Move) (v : ℤ), RingRRPair.pairZ l r d₀ (D j) = v →
      sign o * M.delta = ((v : ℤ) : ZMod n) →
      c j + sign o * M.delta = b₀ + ((D j + RingRRPair.pairZ l r d₀ (D j) : ℤ) : ZMod n) := by
    intro M v hv hM; rw [hM, hv, hcj]; push_cast; ring
  by_cases hnb : ¬ OccC c (c j + 1) ∨ ¬ OccC c (c j - 1)
  · rw [if_pos ((nb_twoOnes c hbig (c j) o).2 hnb),
      if_neg (by rw [allTwo_iff]; exact nAll), if_pos (by rw [twoHoles_iff]; exact hTi _ ⟨rfl, rfl⟩)]
    by_cases hR : OccC c (c j + 1)
    · have hL : ¬ OccC c (c j - 1) := by tauto
      have hz : RingRRPair.pairZ l r d₀ (D j) = 1 := by
        have := aR.1 hR; have h2 : ¬ _ := fun h => hL (aL.2 h)
        unfold RingRRPair.pairZ; split_ifs <;> omega
      cases o
      · rw [spF, smF, if_neg (fun h => hL h.1), if_pos ⟨hL, hR⟩]
        exact fin _ 1 hz (by simp [sign, Move.delta])
      · rw [spT, smT, if_pos ⟨hR, hL⟩]
        exact fin _ 1 hz (by simp [sign, Move.delta])
    · by_cases hL : OccC c (c j - 1)
      · have hz : RingRRPair.pairZ l r d₀ (D j) = -1 := by
          have := aL.1 hL; have h2 : ¬ _ := fun h => hR (aR.2 h)
          unfold RingRRPair.pairZ; split_ifs <;> omega
        cases o
        · rw [spF, smF, if_pos ⟨hL, hR⟩]
          exact fin _ (-1) hz (by simp [sign, Move.delta])
        · rw [spT, smT, if_neg (fun h => hR h.1), if_pos ⟨hR, hL⟩]
          exact fin _ (-1) hz (by simp [sign, Move.delta])
      · have hz : RingRRPair.pairZ l r d₀ (D j) = 0 := by
          have h1 : ¬ _ := fun h => hR (aR.2 h); have h2 : ¬ _ := fun h => hL (aL.2 h)
          unfold RingRRPair.pairZ; split_ifs <;> omega
        cases o
        · rw [spF, smF, if_neg (fun h => hL h.1), if_neg (fun h => hR h.2)]
          exact fin _ 0 hz (by simp [Move.delta])
        · rw [spT, smT, if_neg (fun h => hR h.1), if_neg (fun h => hL h.2)]
          exact fin _ 0 hz (by simp [Move.delta])
  · rw [if_neg (fun h => hnb ((nb_twoOnes c hbig (c j) o).1 h))]
    push Not at hnb
    have hz : RingRRPair.pairZ l r d₀ (D j) = 0 := by
      have := aR.1 hnb.1; have := aL.1 hnb.2
      unfold RingRRPair.pairZ; split_ifs <;> omega
    exact fin _ 0 hz (by simp [Move.delta])

#print axioms pairRule_gatherRing

/-- **The 6-ring with two islands of two nodes: GATHERRING answers as `AllTwoRule` asks.** -/
theorem allTwoRule_gatherRing (n : ℕ) : RingRRPair.AllTwoRule (grMove n) := by
  intro h6 k c b₀ D l hD hT j o
  subst h6
  obtain ⟨nO1, nO2, nO3, nP, hchar, hne, occ⟩ :=
    twoOnes_facts c b₀ D l (l + 4) (l + 2) hD hT (by push_cast; ring) (by norm_num)
  have hbig := big_twoOnes c b₀ (l + 4) (l + 2) hchar
    (empty_twoOnes c b₀ l (l + 4) (l + 2) (by push_cast; ring) occ)
  obtain ⟨hTi, hTo, hOne, hNo⟩ := two_char (OccC c) hne hchar
  have hmj := hT.mem j
  have hcj := hD j
  have aR : OccC c (c j + 1) ↔ (l ≤ D j + 1 ∧ D j + 1 ≤ l + 4 ∧ D j + 1 ≠ l + 2) := by
    rw [hcj, show b₀ + ((D j : ℤ) : ZMod 6) + 1 = b₀ + ((D j + 1 : ℤ) : ZMod 6) by push_cast; ring]
    exact occ _ (by omega) (by omega)
  have aL : OccC c (c j - 1) ↔ (l ≤ D j - 1 ∧ D j - 1 ≤ l + 4 ∧ D j - 1 ≠ l + 2) := by
    rw [hcj, show b₀ + ((D j : ℤ) : ZMod 6) - 1 = b₀ + ((D j - 1 : ℤ) : ZMod 6) by push_cast; ring]
    exact occ _ (by omega) (by omega)
  have hAll : AllTwoA (OccC c) := by
    intro y hy
    obtain ⟨x, h1, h2, rfl⟩ := win_rep b₀ l y
    rw [occ x (by omega) (by push_cast at h2; omega)] at hy
    rw [show b₀ + (x : ZMod 6) + 1 = b₀ + ((x + 1 : ℤ) : ZMod 6) by push_cast; ring,
      show b₀ + (x : ZMod 6) - 1 = b₀ + ((x - 1 : ℤ) : ZMod 6) by push_cast; ring,
      occ _ (by omega) (by push_cast at h2; omega), occ _ (by omega) (by push_cast at h2; omega)]
    omega
  have nU : ¬ UniqueBigA (OccC c) := by
    rintro ⟨x, len, hb, hu⟩
    have hl : len = 1 := ((hbig _ _).1 hb).2
    subst hl
    exact hne ((hu _ ((hchar _ _).2 (Or.inl ⟨rfl, rfl⟩))).trans
      (hu _ ((hchar _ _).2 (Or.inr ⟨rfl, rfl⟩))).symm)
  have hnb : ¬ OccC c (c j + 1) ∨ ¬ OccC c (c j - 1) := by
    rw [aR, aL]; omega
  unfold grMove
  dsimp only
  rw [occV_view, if_neg (by rw [o1_iff]; exact nO1), if_neg (by rw [o2_iff]; exact nO2),
    if_neg (by rw [o3_iff]; exact nO3), if_neg (by rw [p_iff]; exact nP),
    if_neg (by rw [twoHoles_iff]; intro h; rcases hTo _ h with h | h <;> omega),
    if_neg (by rw [oneHole_iff]; exact hOne _),
    if_neg (by rw [noHole_iff, oneHole_iff]; rintro (h | h); exact hNo h; exact hOne _ h)]
  unfold mT1
  dsimp only
  beta_reduce
  rw [if_pos ((nb_twoOnes c hbig (c j) o).2 hnb),
    if_pos (by rw [allTwo_iff]; exact hAll), if_neg (by rw [uniqueBig_iff]; exact nU)]
  obtain ⟨spT, spF, smT, smF⟩ := sign_pm (c j)
  unfold RingRRPair.twoZ
  have fin : ∀ (M : Move) (v : ℤ), (if D j = l ∨ D j = l + 3 then (-1 : ℤ) else 1) = v →
      sign o * M.delta = ((v : ℤ) : ZMod 6) →
      c j + sign o * M.delta = b₀ + ((D j + if D j = l ∨ D j = l + 3 then (-1 : ℤ) else 1 : ℤ) : ZMod 6) := by
    intro M v hv hM; rw [hM, hv, hcj]; push_cast; ring
  by_cases hx : D j = l ∨ D j = l + 3
  · have hL : ¬ OccC c (c j - 1) := by rw [aL]; omega
    have hR : OccC c (c j + 1) := by rw [aR]; omega
    cases o
    · rw [spF, if_pos hL]; exact fin _ (-1) (if_pos hx) (by simp [sign, Move.delta])
    · rw [spT, if_neg (not_not.2 hR)]; exact fin _ (-1) (if_pos hx) (by simp [sign, Move.delta])
  · have hR : ¬ OccC c (c j + 1) := by rw [aR]; omega
    have hL : OccC c (c j - 1) := by rw [aL]; omega
    cases o
    · rw [spF, if_neg (not_not.2 hL)]; exact fin _ 1 (if_neg hx) (by simp [sign, Move.delta])
    · rw [spT, if_pos hR]; exact fin _ 1 (if_neg hx) (by simp [sign, Move.delta])

#print axioms allTwoRule_gatherRing

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRCheck
