module

public import MobilityMatters.Assemble.GraphAgents.TreasureQuantities

@[expose] public section

/-!
# Treasure hunt with labelled nodes: the cost sum of Theorem 5.1 over the phases

Piece of hub task 1872. The arithmetic of the proof of [Bouchard2023Almost], Theorem 5.1 (PDF
p.28-30), for `x = 1`, on abstract data: a monotone `e` (the edge volume `e(k)`), the radii
`f 0 = 0 < f 1 < … ` of the explored balls at the start of the phases (Lemma 5.5), all `< d` for
the first `K` phases (Claim 5.12), and the cost of each phase bounded by one of the four cases of
Lemma 5.4 (here with an additive constant per phase: `c * (X + 1)`). Then the cost of the first
`K` phases is `O(e(d) log d + d)`: type 1 occurs at most three times, type 2 `O(log d)` times,
types 3 and 4 have geometrically growing costs (`e` doubles every two phases, resp. every phase).

| source | Lean | status |
|---|---|---|
| proof of Theorem 5.1 (cost sum `C1 + C2 + C3 + C4`) | `phase_sum` (with `C = 20 * c`) | PROVED |
| type 3/4 geometric sums | `phase_double` | PROVED (helper) |
| type 2 count `O(log d)` (potential `log₂ (f i ^ 3)`) | `phase_count`, `phase_log_step` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

/-- If `f` strictly increases at every step below `K`, then `f` is monotone on `0..K`: `i ≤ j ≤ K` gives `f i ≤ f j`. -/
theorem phase_f_mono {f : ℕ → ℕ} {K : ℕ} (h : ∀ i, i < K → f i < f (i + 1)) :
    ∀ i j, i ≤ j → j ≤ K → f i ≤ f j := by
  intro i j hij hjK
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega)).le

/-- If `f` strictly increases at every step below `K`, then `i < j ≤ K` gives `f i < f j`. -/
theorem phase_f_strict {f : ℕ → ℕ} {K : ℕ} (h : ∀ i, i < K → f i < f (i + 1)) :
    ∀ i j, i < j → j ≤ K → f i < f j := by
  intro i j hij hjK
  exact lt_of_lt_of_le (h i (by omega)) (phase_f_mono h (i + 1) j hij hjK)

/-- If `f 0 = 0` and `f` strictly increases at every step below `K`, then `f i ≥ i` for all `i ≤ K`. -/
theorem phase_f_ge {f : ℕ → ℕ} {K : ℕ} (h0 : f 0 = 0) (h : ∀ i, i < K → f i < f (i + 1)) :
    ∀ i, i ≤ K → i ≤ f i := by
  intro i
  induction i with
  | zero => intro _; omega
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h i (by omega)
    omega

/-- A sum along a set on which `g` at least doubles is at most any `B ≥ 2 g i`. -/
theorem phase_double_aux (g : ℕ → ℕ) : ∀ S : Finset ℕ,
    (∀ i ∈ S, ∀ j ∈ S, i < j → 2 * g i ≤ g j) →
    ∀ B, (∀ i ∈ S, 2 * g i ≤ B) → ∑ i ∈ S, g i ≤ B := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _ B _; simp
  | insert a s hlt ih =>
    intro hS B hB
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha]
    have h1 : ∑ i ∈ s, g i ≤ g a :=
      ih (fun i hi j hj hij => hS i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij) (g a)
        (fun i hi => hS i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) (hlt i hi))
    have h2 := hB a (Finset.mem_insert_self a s)
    omega

/-- If `g` at least doubles along the index set `S` (`2 * g i ≤ g j` for `i < j` in `S`) and every `g i ≤ E` on `S`, then `∑ i ∈ S, g i ≤ 2 * E` (geometric sum). -/
theorem phase_double (g : ℕ → ℕ) (S : Finset ℕ) (E : ℕ)
    (hS : ∀ i ∈ S, ∀ j ∈ S, i < j → 2 * g i ≤ g j) (hE : ∀ i ∈ S, g i ≤ E) :
    ∑ i ∈ S, g i ≤ 2 * E :=
  phase_double_aux g S hS (2 * E) (fun i hi => by have := hE i hi; omega)

/-- Counting the steps on which a monotone potential increases. -/
theorem phase_count (φ : ℕ → ℕ) (S : Finset ℕ) : ∀ n : ℕ, (∀ i, i < n → φ i ≤ φ (i + 1)) →
    (∀ i ∈ S, i < n → φ i + 1 ≤ φ (i + 1)) →
    ((Finset.range n).filter (· ∈ S)).card + φ 0 ≤ φ n := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro hm hs
    have ih' := ih (fun i hi => hm i (by omega)) (fun i hiS hi => hs i hiS (by omega))
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hn : n ∈ S
    · rw [ite_eq_left hn, Finset.card_insert_of_notMem (by simp)]
      have := hs n hn (by omega)
      omega
    · rw [ite_eq_right hn]
      have := hm n (by omega)
      omega

/-- If `1 ≤ a` and `4 * a < 3 * b`, then the potential `Nat.log 2 (a ^ 3)` rises by at least one when passing to `b`: `log₂ (a³) + 1 ≤ log₂ (b³)`. -/
theorem phase_log_step {a b : ℕ} (ha : 1 ≤ a) (h : 4 * a < 3 * b) :
    Nat.log 2 (a ^ 3) + 1 ≤ Nat.log 2 (b ^ 3) := by
  have h1 : (4 * a) ^ 3 < (3 * b) ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
  rw [mul_pow, mul_pow] at h1
  norm_num at h1
  have h2 : a ^ 3 * 2 ≤ b ^ 3 := by
    generalize a ^ 3 = x at h1 ⊢
    generalize b ^ 3 = y at h1 ⊢
    omega
  rw [← Nat.log_mul_base (by norm_num) (pow_ne_zero 3 (by omega))]
  exact Nat.log_mono_right h2

/-- **Cost sum of Theorem 5.1** (`x = 1`). -/
theorem phase_sum (c : ℕ) : ∃ C : ℕ, ∀ (e f cost : ℕ → ℕ) (d K : ℕ),
    Monotone e → 2 ≤ d → f 0 = 0 → (∀ i, i < K → f i < f (i + 1)) → (∀ i, i < K → f i < d) →
    (∀ i, i < K →
      (f i < 3 ∧ cost i ≤ c * (e (f i + 1) + 1)) ∨
      (4 * f i < 3 * f (i + 1) ∧ cost i ≤ c * (e (f i) + 1)) ∨
      (2 * e (f i) ≤ e (f (i + 1) + 1) ∧ cost i ≤ c * (e (f i) * Nat.log 2 (f i + 2) + 1)) ∨
      (2 * e (f i) ≤ e (f i + 1) ∧ cost i ≤ c * (e (f i + 1) + 1))) →
    ∑ i ∈ Finset.range K, cost i ≤ C * (e d * Nat.log 2 d + d) := by
  refine ⟨20 * c, ?_⟩
  intro e f cost d K he hd hf0 hinc hlt hcase
  have hL1 : 1 ≤ Nat.log 2 d := Nat.log_pos (by norm_num) hd
  have hKd : K ≤ d := by
    rcases Nat.eq_zero_or_pos K with h | h
    · omega
    · have h1 := phase_f_ge hf0 hinc (K - 1) (by omega)
      have h2 := hlt (K - 1) (by omega)
      omega
  have heE : ∀ i, i < K → e (f i) ≤ e d := fun i hi => he (hlt i hi).le
  have heE1 : ∀ i, i < K → e (f i + 1) ≤ e d := fun i hi => he (Nat.succ_le_of_lt (hlt i hi))
  have hlog : ∀ i, i < K → Nat.log 2 (f i + 2) ≤ 2 * Nat.log 2 d := by
    intro i hi
    have h1 : f i + 2 ≤ d * 2 := by have := hlt i hi; omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_mul_base (by norm_num) (by omega)] at h2
    omega
  -- the four predicates
  let P1 : ℕ → Prop := fun i => f i < 3 ∧ cost i ≤ c * (e (f i + 1) + 1)
  let P2 : ℕ → Prop := fun i => 4 * f i < 3 * f (i + 1) ∧ cost i ≤ c * (e (f i) + 1)
  let P3 : ℕ → Prop := fun i =>
    2 * e (f i) ≤ e (f (i + 1) + 1) ∧ cost i ≤ c * (e (f i) * Nat.log 2 (f i + 2) + 1)
  let P4 : ℕ → Prop := fun i => 2 * e (f i) ≤ e (f i + 1) ∧ cost i ≤ c * (e (f i + 1) + 1)
  classical
  have hpt : ∀ i ∈ Finset.range K, cost i ≤ c * (1 + (if P1 i then e (f i + 1) else 0) +
      (if P2 i then e (f i) else 0) + (if P3 i then e (f i) * Nat.log 2 (f i + 2) else 0) +
      (if P4 i then e (f i + 1) else 0)) := by
    intro i hi
    have hiK := Finset.mem_range.1 hi
    generalize ht1 : (if P1 i then e (f i + 1) else 0) = t1
    generalize ht2 : (if P2 i then e (f i) else 0) = t2
    generalize ht3 : (if P3 i then e (f i) * Nat.log 2 (f i + 2) else 0) = t3
    generalize ht4 : (if P4 i then e (f i + 1) else 0) = t4
    rcases hcase i hiK with h | h | h | h
    · rw [ite_eq_left h] at ht1
      exact h.2.trans (Nat.mul_le_mul_left _ (by omega))
    · rw [ite_eq_left h] at ht2
      exact h.2.trans (Nat.mul_le_mul_left _ (by omega))
    · rw [ite_eq_left h] at ht3
      refine h.2.trans (Nat.mul_le_mul_left _ ?_)
      generalize e (f i) * Nat.log 2 (f i + 2) = m at ht3 ⊢
      omega
    · rw [ite_eq_left h] at ht4
      exact h.2.trans (Nat.mul_le_mul_left _ (by omega))
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter] at hsum
  set S1 := (Finset.range K).filter P1
  set S2 := (Finset.range K).filter P2
  set S3 := (Finset.range K).filter P3
  set S4 := (Finset.range K).filter P4
  have memK : ∀ (P : ℕ → Prop) [DecidablePred P] i, i ∈ (Finset.range K).filter P → i < K ∧ P i :=
    fun P _ i hi => by simpa using hi
  -- type 1
  have B1 : ∑ i ∈ S1, e (f i + 1) ≤ 3 * e d := by
    have hc : S1.card ≤ 3 := by
      have : S1 ⊆ Finset.range 3 := by
        intro i hi
        obtain ⟨hiK, h⟩ := memK P1 i hi
        have := phase_f_ge hf0 hinc i hiK.le
        have := h.1
        simp only [Finset.mem_range]; omega
      simpa using Finset.card_le_card this
    have := Finset.sum_le_card_nsmul S1 (fun i => e (f i + 1)) (e d)
      (fun i hi => heE1 i (memK P1 i hi).1)
    rw [smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hc)
  -- type 2
  have B2 : ∑ i ∈ S2, e (f i) ≤ (3 * Nat.log 2 d + 4) * e d := by
    have hc : S2.card ≤ 3 * Nat.log 2 d + 4 := by
      let Q : ℕ → Prop := fun i => 1 ≤ i ∧ i + 1 < K
      have hsplit := Finset.card_filter_add_card_filter_not (s := S2) Q
      have hneg : (S2.filter (fun i => ¬ Q i)).card ≤ 2 := by
        have : S2.filter (fun i => ¬ Q i) ⊆ {0, K - 1} := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have := (memK P2 i hi.1).1
          have hq := hi.2
          simp only [Q, not_and_or, not_le, not_lt] at hq
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact (Finset.card_le_card this).trans Finset.card_le_two
      let φ : ℕ → ℕ := fun i => Nat.log 2 (f i ^ 3)
      have hcnt := phase_count φ (S2.filter Q) (K - 1)
        (fun i hi => Nat.log_mono_right (Nat.pow_le_pow_left (hinc i (by omega)).le 3))
        (fun i hiS hi => by
          rw [Finset.mem_filter] at hiS
          obtain ⟨hiK, h⟩ := memK P2 i hiS.1
          have hq := hiS.2
          have hfi : 1 ≤ f i := by
            have := phase_f_ge hf0 hinc i hiK.le; simp only [Q] at hq; omega
          exact phase_log_step hfi h.1)
      have hsub : S2.filter Q ⊆ (Finset.range (K - 1)).filter (· ∈ S2.filter Q) := by
        intro i hi
        have hi' := hi
        rw [Finset.mem_filter] at hi
        have hq := hi.2
        simp only [Q] at hq
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hi⟩
      have hφ0 : φ 0 = 0 := by simp [φ, hf0]
      have hφK : φ (K - 1) ≤ 3 * Nat.log 2 d + 2 := by
        rcases Nat.eq_zero_or_pos K with hK | hK
        · simp [φ, hK, hf0]
        · have h1 : f (K - 1) ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left (hlt (K - 1) (by omega)).le 3
          have h2 : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
          have h3 : d ^ 3 < 2 ^ (3 * Nat.log 2 d + 3) := by
            have := Nat.pow_lt_pow_left h2 (n := 3) (by norm_num)
            rw [← pow_mul] at this
            convert this using 2; ring
          have h4 := Nat.log_lt_of_lt_pow (b := 2) (by positivity) h3
          have h5 : φ (K - 1) ≤ Nat.log 2 (d ^ 3) := Nat.log_mono_right h1
          omega
      have := Finset.card_le_card hsub
      omega
    have := Finset.sum_le_card_nsmul S2 (fun i => e (f i)) (e d)
      (fun i hi => heE i (memK P2 i hi).1)
    rw [smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hc)
  -- type 3
  have B3 : ∑ i ∈ S3, e (f i) * Nat.log 2 (f i + 2) ≤ 2 * Nat.log 2 d * (4 * e d) := by
    have h1 : ∑ i ∈ S3, e (f i) * Nat.log 2 (f i + 2) ≤ ∑ i ∈ S3, e (f i) * (2 * Nat.log 2 d) :=
      Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left _ (hlog i (memK P3 i hi).1))
    rw [← Finset.sum_mul] at h1
    have hpar : ∀ R : ℕ → Prop, ∀ [DecidablePred R], (∀ i j, R i → R j → i < j → i + 2 ≤ j) →
        ∑ i ∈ S3.filter R, e (f i) ≤ 2 * e d := by
      intro R _ hR
      refine phase_double (fun i => e (f i)) _ _ ?_ ?_
      · intro i hi j hj hij
        rw [Finset.mem_filter] at hi hj
        obtain ⟨hiK, hPi⟩ := memK P3 i hi.1
        obtain ⟨hjK, _⟩ := memK P3 j hj.1
        have h2 := hR i j hi.2 hj.2 hij
        have h3 : f (i + 1) + 1 ≤ f j :=
          Nat.succ_le_of_lt (phase_f_strict hinc (i + 1) j (by omega) hjK.le)
        exact hPi.1.trans (he h3)
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact heE i (memK P3 i hi.1).1
    have hsplit := Finset.sum_filter_add_sum_filter_not S3 (fun i => i % 2 = 0) (fun i => e (f i))
    have he0 := hpar (fun i => i % 2 = 0) (fun i j hi hj hij => by omega)
    have he1 := hpar (fun i => ¬ i % 2 = 0) (fun i j hi hj hij => by omega)
    have h4 : ∑ i ∈ S3, e (f i) ≤ 4 * e d := by omega
    exact h1.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ h4)
  -- type 4
  have B4 : ∑ i ∈ S4, e (f i + 1) ≤ 2 * e d := by
    refine phase_double (fun i => e (f i + 1)) _ _ ?_ (fun i hi => heE1 i (memK P4 i hi).1)
    intro i hi j hj hij
    obtain ⟨hiK, _⟩ := memK P4 i hi
    obtain ⟨hjK, hPj⟩ := memK P4 j hj
    have h3 : f i + 1 ≤ f j := Nat.succ_le_of_lt (phase_f_strict hinc i j hij hjK.le)
    have := he h3
    have := hPj.1
    show 2 * e (f i + 1) ≤ e (f j + 1)
    omega
  -- assemble
  have hEL : e d ≤ e d * Nat.log 2 d := Nat.le_mul_of_pos_right _ hL1
  have key : K + ∑ i ∈ S1, e (f i + 1) + ∑ i ∈ S2, e (f i) +
      ∑ i ∈ S3, e (f i) * Nat.log 2 (f i + 2) + ∑ i ∈ S4, e (f i + 1) ≤
      20 * (e d * Nat.log 2 d + d) := by
    have : (3 * Nat.log 2 d + 4) * e d = 3 * (e d * Nat.log 2 d) + 4 * e d := by ring
    have h' : 2 * Nat.log 2 d * (4 * e d) = 8 * (e d * Nat.log 2 d) := by ring
    omega
  calc ∑ i ∈ Finset.range K, cost i ≤ _ := hsum
    _ ≤ c * (20 * (e d * Nat.log 2 d + d)) := Nat.mul_le_mul_left _ key
    _ = 20 * c * (e d * Nat.log 2 d + d) := by ring

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
