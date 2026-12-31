module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsRows
public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsPartialToursData

@[expose] public section

/-!
# Partial-tour strategies for symmetric rendezvous on `n` locations (hub task #7422)

The upper end of [Du2026Anderson], Theorem 1.1, `lim sup R_n / n ≤ 0.828459808205238`, and the
nine-schedule strategy of its Section 3, over the model of `LocationsModel.lean`.

| Source | Lean | Status |
|---|---|---|
| [Du2026Anderson], Lemmas 2.1-2.2 (p. 5) and 3.1 (p. 8), upper bound for these strategies | `avoidP_cells_le`, `avoidP_le_surv` | PROVED |
| its renewal bound `C / (1 - D)`, proof of Theorem 3.2 (p. 9), for any finite law on words | `strategy_of_law` | PROVED |
| its Theorem 3.2 (p. 9), upper bound: the nine schedules of Table 1 (p. 8) give `0.8287700007147` | `du2026Anderson_nine_schedules` | PROVED |
| that value is below `c` by more than `0.000114` | `nine_schedules_gap` | PROVED |
| the lower bound `0.8287700007145 < c₉` for the cost of the same strategy | none | NOT STATED |
| its Theorem 1.1 (p. 3), upper end, `Du2026AndersonUpper` | `du2026Anderson_upper` | PROVED, with our own strategy |
| the same bound as `0.828459808205238 n + O(1)` for every `n`, one algorithm | `du2026Anderson_locations_time` | PROVED |
| the survey's row, `obligation_Du2026Anderson_locations_1` | `du2026Anderson_locations_row` | PROVED |
| it is below `c` by more than `0.000425` | `upper_gap` | PROVED |
| its Theorem 4.2 (p. 11): the cost of the paper's own strategy (223 words, 63 further epochs) | none | NOT FORMALISED |
| its Theorem 1.1, lower end `0.811543515639636` | none | NOT STATED |

No theorem of this file has an unproved hypothesis.

**The decimal.**  The paper's strategy has a coefficient between `0.828459808205237729670730180472` and
`…473` (Theorem 4.2), so the decimal `0.828459808205238` of the abstract is rounded up and is reached.
We recomputed this outside Lean from the published data, with integers rounded outwards.

**The strategy.**  `partialLaw` (`LocationsPartialToursData.lean`) is ours, not the paper's: 110 words
of 192 slots, found by a local search that started from the paper's 223 words.  In each period a player
draws a word, a uniform relabelling of all locations, and an offset.  A slot is a wait at one of two
private locations or a tour of one of `h = 32` private groups.  After `192` slots everything is drawn
again; the paper continues with 63 epochs instead.  The model starts the players at different locations
and the paper draws the starts independently: `M_n = 1 + (1 - 1/n) R_n` (p. 2), so the two limits agree;
this relation is not formalised.

**Differences from the paper's proof.**
* A tour of a group is a cyclic shift of one private order, by `r v` in slot `v` with one random offset
  `r < R`, not a fresh random order.  If the two offsets differ, all pairs of locations tested in joint
  tours are distinct (`le_testedBoth`); they agree with probability `1 / R`.
* The survival probability is bounded by a swap argument (`card_avoiding_swap`): a new star of `s`
  forbidden cells multiplies it by at most `1 - s / n`, up to a small error (`avoidP_star_le`).
* The finite check runs in the kernel on integers (`partialLaw_check`), and `le_pairValue` proves that
  the integers bound the limiting cost.

The generated row [Du2026Anderson] asks only for a finite time and is not the paper's theorem; it is not
claimed here.
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsPartialTours

open Locations MeasureTheory Filter
open scoped ENNReal BigOperators Topology

/-! ### Permutations that avoid stars of cells -/

section Cells

variable {n : ℕ}

theorem mem_avoiding {Z : Finset (Fin n × Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ avoiding Z ↔ ∀ x, (x, σ x) ∉ Z := by
  simp [avoiding]

/-- At most a fraction `1 / (n (n - 1))` of the permutations has two given values. -/
theorem card_two_values_le {i r c j : Fin n} (hcj : c ≠ j) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = c ∧ σ r = j).card * (n * n - n) ≤
      n.factorial := by
  classical
  let G : Fin n × Fin n → Equiv.Perm (Fin n) := fun p =>
    Equiv.swap (Equiv.swap c p.1 j) p.2 * Equiv.swap c p.1
  have hG : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → G p c = p.1 ∧ G p j = p.2 := by
    intro p hp
    constructor
    · have h1 : p.1 ≠ Equiv.swap c p.1 j := by
        intro h
        have h2 := congrArg (Equiv.swap c p.1) h
        rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h2
        exact hcj h2
      simp only [G, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne h1 hp
    · simp only [G, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have h := Finset.card_le_card_of_injOn
    (s := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = c ∧ σ r = j) ×ˢ
      (Finset.univ : Finset (Fin n)).offDiag)
    (t := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun q => G q.2 * q.1)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  · have hP : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [Finset.card_product, Finset.offDiag_card, hP, Finset.card_univ, Fintype.card_fin] at h
    exact h
  · rintro ⟨σ, p⟩ hp ⟨σ', p'⟩ hp' e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_offDiag] at hp hp'
    have e0 : G p * σ = G p' * σ' := e
    have e1 : p.1 = p'.1 := by
      have := congrArg (fun τ : Equiv.Perm (Fin n) => τ i) e0
      simp only [Equiv.Perm.mul_apply, hp.1.1, hp'.1.1] at this
      rw [(hG p hp.2).1, (hG p' hp'.2).1] at this
      exact this
    have e2 : p.2 = p'.2 := by
      have := congrArg (fun τ : Equiv.Perm (Fin n) => τ r) e0
      simp only [Equiv.Perm.mul_apply, hp.1.2, hp'.1.2] at this
      rw [(hG p hp.2).2, (hG p' hp'.2).2] at this
      exact this
    have e3 : p = p' := Prod.ext e1 e2
    subst e3
    exact Prod.ext (mul_left_cancel e0) rfl

/-- **The swap argument.**  A permutation that avoids `Z` becomes, after exchanging two values, one
that avoids `Z` and has `σ r = c`, unless the exchange creates a cell of `Z`. -/
theorem card_avoiding_swap (Z : Finset (Fin n × Fin n)) {r c : Fin n} (hrc : (r, c) ∉ Z) :
    (avoiding Z).card ≤ ((avoiding Z).filter fun σ => σ r = c).card * n +
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ.symm c, σ r) ∈ Z).card := by
  classical
  have h1 : (avoiding Z).card ≤
      ((avoiding Z).filter fun σ : Equiv.Perm (Fin n) => (σ.symm c, σ r) ∉ Z).card +
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ.symm c, σ r) ∈ Z).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro σ hσ
    by_cases h : (σ.symm c, σ r) ∈ Z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hσ, h⟩)
  refine h1.trans (Nat.add_le_add_right ?_ _)
  have h2 := Finset.card_le_card_of_injOn
    (s := (avoiding Z).filter fun σ : Equiv.Perm (Fin n) => (σ.symm c, σ r) ∉ Z)
    (t := ((avoiding Z).filter fun σ : Equiv.Perm (Fin n) => σ r = c) ×ˢ
      (Finset.univ : Finset (Fin n)))
    (fun σ : Equiv.Perm (Fin n) => (Equiv.swap c (σ r) * σ, σ r)) ?_ ?_
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  · intro σ hσ
    obtain ⟨hσ1, hσ2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hσ)
    have hσ1 := mem_avoiding.mp hσ1
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩,
      Finset.mem_univ _⟩)
    · refine mem_avoiding.mpr fun x => ?_
      change (x, Equiv.swap c (σ r) (σ x)) ∉ Z
      by_cases h3 : σ x = c
      · rw [h3, Equiv.swap_apply_left]
        have : x = σ.symm c := by rw [← h3, Equiv.symm_apply_apply]
        rw [this]; exact hσ2
      · by_cases h4 : σ x = σ r
        · rw [h4, Equiv.swap_apply_right, σ.injective h4]
          exact hrc
        · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
          exact hσ1 x
    · change Equiv.swap c (σ r) (σ r) = c
      exact Equiv.swap_apply_right _ _
  · intro σ _ σ' _ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e2] at e1
    exact mul_left_cancel e1

theorem card_bad_le (Z : Finset (Fin n × Fin n)) {r c : Fin n} (hrc : (r, c) ∉ Z) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ.symm c, σ r) ∈ Z).card * (n * n - n) ≤
      Z.card * n.factorial := by
  classical
  have h1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ.symm c, σ r) ∈ Z) ⊆
      Z.biUnion fun z => Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ z.1 = c ∧ σ r = z.2 := by
    intro σ hσ
    have h := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_biUnion.mpr ⟨_, h, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp, rfl⟩⟩
  refine (Nat.mul_le_mul_right _ ((Finset.card_le_card h1).trans Finset.card_biUnion_le)).trans ?_
  rw [Finset.sum_mul, ← smul_eq_mul (a := Z.card)]
  refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
  by_cases h2 : z.1 ≠ r ∧ c ≠ z.2
  · exact card_two_values_le h2.2
  · have : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ z.1 = c ∧ σ r = z.2) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      rintro σ - ⟨h3, h4⟩
      apply hrc
      by_cases h5 : z.1 = r
      · rw [h5] at h3
        have : z = (r, c) := Prod.ext h5 (h4.symm.trans h3)
        rw [← this]; exact hz
      · have h6 : c = z.2 := by
          by_contra h7; exact h2 ⟨h5, h7⟩
        exact absurd (σ.injective (h3.trans (h6.trans h4.symm))) h5
    rw [this]; simp

/-- The probability that a uniform permutation avoids `Z`. -/
noncomputable def avoidP (Z : Finset (Fin n × Fin n)) : ℝ :=
  ((avoiding Z).card : ℝ) / (n.factorial : ℝ)

theorem avoidP_nonneg (Z : Finset (Fin n × Fin n)) : 0 ≤ avoidP Z := by
  unfold avoidP; positivity

theorem avoidP_le_one (Z : Finset (Fin n × Fin n)) : avoidP Z ≤ 1 := by
  unfold avoidP
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast card_avoiding_le (Fintype.card_fin n) (Fintype.card_fin n) Z

theorem avoidP_anti {Z Z' : Finset (Fin n × Fin n)} (h : Z ⊆ Z') : avoidP Z' ≤ avoidP Z := by
  unfold avoidP
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun σ hσ =>
    mem_avoiding.mpr fun x hx => mem_avoiding.mp hσ x (h hx)

/-- No permutation passes through two cells of a star: cells of one row, or of one column. -/
def IsStar (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, ∀ σ : Equiv.Perm (Fin n), σ e.1 = e.2 → σ e'.1 = e'.2 → e = e'

/-- **One more star of forbidden cells**: the survival probability is multiplied by at most
`1 - |E| / n`, up to a small error. -/
theorem avoidP_star_le (hn : 2 ≤ n) {Z E : Finset (Fin n × Fin n)} (hd : Disjoint Z E)
    (hE : IsStar E) : avoidP (Z ∪ E) ≤ avoidP Z * (1 - (E.card : ℝ) / n) +
      (E.card : ℝ) * (Z.card : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
  classical
  let s : Fin n × Fin n → Finset (Equiv.Perm (Fin n)) := fun e =>
    (avoiding Z).filter fun σ => σ e.1 = e.2
  have h1 : (avoiding (Z ∪ E)).card + ∑ e ∈ E, (s e).card ≤ (avoiding Z).card := by
    rw [← Finset.card_biUnion, ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · exact fun σ hσ => mem_avoiding.mpr fun x hx =>
          mem_avoiding.mp hσ x (Finset.mem_union_left _ hx)
      · exact Finset.biUnion_subset.mpr fun e _ => Finset.filter_subset _ _
    · refine Finset.disjoint_left.mpr fun σ hσ hσ' => ?_
      obtain ⟨e, he, h⟩ := Finset.mem_biUnion.mp hσ'
      have h2 := (Finset.mem_filter.mp h).2
      refine mem_avoiding.mp hσ e.1 (Finset.mem_union_right _ ?_)
      rw [h2]; exact he
    · intro e he e' he' hne
      refine Finset.disjoint_left.mpr fun σ hσ hσ' => hne ?_
      exact hE e he e' he' σ (Finset.mem_filter.mp hσ).2 (Finset.mem_filter.mp hσ').2
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hnn : ((n * n - n : ℕ) : ℝ) = n * (n - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self n)]; push_cast; ring
  have hq : (0 : ℝ) < n * (n - 1) := mul_pos (by linarith) (by linarith)
  set X : ℝ := (Z.card : ℝ) * n.factorial / (n * (n - 1)) with hX
  have h2 : ∀ e ∈ E, ((avoiding Z).card : ℝ) - X ≤ (s e).card * n := by
    intro e he
    have he' : (e.1, e.2) ∉ Z := fun h => Finset.disjoint_left.mp hd h he
    have h3 := card_avoiding_swap Z he'
    have h4 := card_bad_le Z he'
    have h3' : ((avoiding Z).card : ℝ) ≤ (s e).card * n +
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => (σ.symm e.2, σ e.1) ∈ Z).card : ℝ) := by
      exact_mod_cast h3
    have h4' : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        (σ.symm e.2, σ e.1) ∈ Z).card : ℝ) ≤ X := by
      rw [hX, le_div_iff₀ hq, ← hnn]
      exact_mod_cast h4
    linarith
  have h5 : (E.card : ℝ) * (((avoiding Z).card : ℝ) - X) ≤ (∑ e ∈ E, ((s e).card : ℝ)) * n := by
    rw [Finset.sum_mul, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ h2
  have h1' : ((avoiding (Z ∪ E)).card : ℝ) + ∑ e ∈ E, ((s e).card : ℝ) ≤ (avoiding Z).card := by
    exact_mod_cast h1
  have n0 : (0 : ℝ) < n := by linarith
  have h6 : ((avoiding (Z ∪ E)).card : ℝ) ≤
      (avoiding Z).card - (E.card : ℝ) * (((avoiding Z).card : ℝ) - X) / n := by
    have := (div_le_iff₀ n0).mpr h5
    linarith
  unfold avoidP
  rw [div_le_iff₀ f0]
  refine h6.trans (le_of_eq ?_)
  have n1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [hX]
  field_simp
  ring

/-- **A family of disjoint stars**: the survival probability is at most the product of the factors
`1 - |E i| / n`, up to a small error. -/
theorem avoidP_family_le (hn : 2 ≤ n) {κ : Type} [DecidableEq κ] (E : κ → Finset (Fin n × Fin n))
    (hstar : ∀ i, IsStar (E i)) (hcard : ∀ i, (E i).card ≤ n)
    (hdis : ∀ i j, i ≠ j → Disjoint (E i) (E j)) {B : ℝ} (s : Finset κ)
    (hB : ((s.biUnion E).card : ℝ) ≤ B) :
    avoidP (s.biUnion E) ≤ ∏ i ∈ s, (1 - ((E i).card : ℝ) / n) +
      ((s.biUnion E).card : ℝ) * B / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
  classical
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have q0 : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hf : ∀ i, 0 ≤ 1 - ((E i).card : ℝ) / n ∧ 1 - ((E i).card : ℝ) / n ≤ 1 := by
    intro i
    have h1 : ((E i).card : ℝ) ≤ n := by exact_mod_cast hcard i
    have h2 : ((E i).card : ℝ) / n ≤ 1 := (div_le_one n0).mpr h1
    have h3 : 0 ≤ ((E i).card : ℝ) / n := by positivity
    constructor <;> linarith
  induction s using Finset.induction_on with
  | empty => simpa using avoidP_le_one _
  | insert a s ha ih =>
    have hd : Disjoint (s.biUnion E) (E a) := by
      refine (Finset.disjoint_biUnion_left _ _ _).mpr fun i hi => hdis i a ?_
      rintro rfl; exact ha hi
    have e1 : (insert a s).biUnion E = s.biUnion E ∪ E a := by
      rw [Finset.biUnion_insert, Finset.union_comm]
    have e2 : (((insert a s).biUnion E).card : ℝ) = (s.biUnion E).card + (E a).card := by
      rw [e1, Finset.card_union_of_disjoint hd]; push_cast; ring
    have c0 : (0 : ℝ) ≤ (E a).card := by positivity
    have hB' : ((s.biUnion E).card : ℝ) ≤ B := by rw [e2] at hB; linarith
    have h1 := avoidP_star_le hn hd (hstar a)
    have h2 := ih hB'
    rw [← e1] at h1
    rw [Finset.prod_insert ha, e2]
    obtain ⟨f1, f2⟩ := hf a
    have z0 : (0 : ℝ) ≤ (s.biUnion E).card := by positivity
    have B0 : 0 ≤ B := z0.trans hB'
    set P := ∏ i ∈ s, (1 - ((E i).card : ℝ) / n)
    set D := (n : ℝ) ^ 2 * ((n : ℝ) - 1)
    have h3 : avoidP (s.biUnion E) * (1 - ((E a).card : ℝ) / n) ≤
        P * (1 - ((E a).card : ℝ) / n) + ((s.biUnion E).card : ℝ) * B / D := by
      refine (mul_le_mul_of_nonneg_right h2 f1).trans ?_
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) f2)
    have h4 : ((E a).card : ℝ) * ((s.biUnion E).card : ℝ) / D ≤ ((E a).card : ℝ) * B / D :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB' c0) q0.le
    calc avoidP ((insert a s).biUnion E) ≤ _ := h1
      _ ≤ P * (1 - ((E a).card : ℝ) / n) + ((s.biUnion E).card : ℝ) * B / D +
          ((E a).card : ℝ) * B / D := add_le_add h3 h4
      _ = _ := by ring

end Cells

/-! ### Words of slots -/

/-- What a player does in one slot: wait at one of its two private waiting locations, or tour one of
its `h` private groups of locations. -/
abbrev Slot (h : ℕ) : Type := Fin 2 ⊕ Fin h

/-- The private positions that a strategy uses: two waiting locations and `h` groups of `L`. -/
abbrev Pos (h L : ℕ) : Type := Fin 2 ⊕ (Fin h × Fin L)

/-- The position visited at time `t` in a period with the word `x`: in slot `v = t / L` a tour of a
group starts at the offset `r v`, where `r` is random. -/
def pos {h L : ℕ} [NeZero L] (x : ℕ → Slot h) (r t : ℕ) : Pos h L :=
  match x (t / L) with
  | .inl a => .inl a
  | .inr g => .inr (g, Fin.ofNat L (t % L + r * (t / L)))

section Words

variable {h : ℕ}

open Classical in
/-- The groups of the player `x` toured before slot `u` while the player `y` waited at `b`. -/
noncomputable def cov (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) : Finset (Fin h) :=
  Finset.univ.filter fun g => ∃ v < u, x v = .inr g ∧ y v = .inl b

/-- In slot `u` the player `x` tours a new group while `y` waits at `b`. -/
def IsNew (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) : Prop :=
  ∃ g, x u = .inr g ∧ y u = .inl b ∧ g ∉ cov x y b u

open Classical in
noncomputable def newN (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) : ℕ := if IsNew x y b u then 1 else 0

/-- Both players tour in slot `u`. -/
def Both (x y : ℕ → Slot h) (u : ℕ) : Prop := (x u).isRight = true ∧ (y u).isRight = true

instance (x y : ℕ → Slot h) (u : ℕ) : Decidable (Both x y u) := by unfold Both; infer_instance

/-- The number of slots before `u` in which both players tour. -/
def both (x y : ℕ → Slot h) : ℕ → ℕ
  | 0 => 0
  | u + 1 => both x y u + if Both x y u then 1 else 0

theorem mem_cov {x y : ℕ → Slot h} {b : Fin 2} {u : ℕ} {g : Fin h} :
    g ∈ cov x y b u ↔ ∃ v < u, x v = .inr g ∧ y v = .inl b := by simp [cov]

theorem cov_zero (x y : ℕ → Slot h) (b : Fin 2) : cov x y b 0 = ∅ := by
  ext g; simp [mem_cov]

theorem mem_cov_succ {x y : ℕ → Slot h} {b : Fin 2} {u : ℕ} {g : Fin h} :
    g ∈ cov x y b (u + 1) ↔ g ∈ cov x y b u ∨ (x u = .inr g ∧ y u = .inl b) := by
  simp only [mem_cov]
  constructor
  · rintro ⟨v, hv, h1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h2 | rfl
    · exact Or.inl ⟨v, h2, h1⟩
    · exact Or.inr h1
  · rintro (⟨v, hv, h1⟩ | h1)
    · exact ⟨v, by omega, h1⟩
    · exact ⟨u, by omega, h1⟩

theorem card_cov_succ (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) :
    (cov x y b (u + 1)).card = (cov x y b u).card + newN x y b u := by
  classical
  unfold newN
  split_ifs with hn
  · obtain ⟨g, h1, h2, h3⟩ := hn
    rw [← Finset.card_insert_of_notMem h3]
    congr 1
    ext g'
    rw [mem_cov_succ, Finset.mem_insert, h1, h2]
    simp only [Sum.inr.injEq, and_true]
    rw [eq_comm (a := g), or_comm]
  · rw [add_zero]
    congr 1
    ext g'
    rw [mem_cov_succ]
    refine ⟨?_, Or.inl⟩
    rintro (h1 | h1)
    · exact h1
    · by_contra h2
      exact hn ⟨g', h1.1, h1.2, h2⟩

theorem card_cov_le (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) : (cov x y b u).card ≤ h := by
  simpa using Finset.card_le_univ (cov x y b u)

theorem newN_le (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) : newN x y b u ≤ 1 := by
  unfold newN; split_ifs <;> omega

theorem both_le (x y : ℕ → Slot h) (u : ℕ) : both x y u ≤ u := by
  induction u with
  | zero => simp [both]
  | succ u ih => unfold both; split_ifs <;> omega

theorem slot_div {L k v : ℕ} (hk : k < L) : (v * L + k) / L = v := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero]

theorem slot_mod {L k v : ℕ} (hk : k < L) : (v * L + k) % L = k := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

theorem abs_cast_sub_lt {a b T : ℕ} (ha : a < T) (hb : b < T) : |(a : ℤ) - b| < T := by
  rw [abs_lt]; constructor <;> omega

section Tests

variable {L : ℕ} [NeZero L]

open Classical in
/-- The positions of the player `p` visited before time `t` while the player `p'` waited at `b`. -/
noncomputable def tested (p p' : ℕ → Pos h L) (b : Fin 2) (t : ℕ) : Finset (Fin h × Fin L) :=
  Finset.univ.filter fun g => ∃ s < t, p s = .inr g ∧ p' s = .inl b

open Classical in
/-- The pairs of toured positions tested before time `t`. -/
noncomputable def testedBoth (p p' : ℕ → Pos h L) (t : ℕ) :
    Finset ((Fin h × Fin L) × (Fin h × Fin L)) :=
  Finset.univ.filter fun e => ∃ s < t, p' s = .inr e.1 ∧ p s = .inr e.2

theorem pos_slot (x : ℕ → Slot h) (r : ℕ) {v k : ℕ} (hk : k < L) :
    (pos x r (v * L + k) : Pos h L) = match x v with
      | .inl a => .inl a
      | .inr g => .inr (g, Fin.ofNat L (k + r * v)) := by
  unfold pos; rw [slot_div hk, slot_mod hk]

theorem ofNat_inj {k k' c : ℕ} (hk : k < L) (hk' : k' < L)
    (e : Fin.ofNat L (k + c) = Fin.ofNat L (k' + c)) : k = k' := by
  have h1 : (k + c) % L = (k' + c) % L := congrArg Fin.val e
  have h2 : k ≡ k' [MOD L] := Nat.ModEq.add_right_cancel' c h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 hk hk'

theorem ofNat_surj (c : ℕ) (o : Fin L) : ∃ k < L, Fin.ofNat L (k + c) = o := by
  have h1 : Function.Injective fun k : Fin L => Fin.ofNat L (k.1 + c) := fun k k' e =>
    Fin.ext (ofNat_inj k.2 k'.2 e)
  obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.mp h1 o
  exact ⟨k.1, k.2, hk⟩

/-- A completed group counts with all its `L` positions, the group in progress with `k`. -/
theorem le_tested (x y : ℕ → Slot h) (r r' : ℕ) (b : Fin 2) (u : ℕ) {k : ℕ} (hk : k ≤ L) :
    L * (cov x y b u).card + newN x y b u * k ≤
      (tested (L := L) (pos x r) (pos y r') b (u * L + k)).card := by
  classical
  have h1 : (cov x y b u) ×ˢ (Finset.univ : Finset (Fin L)) ⊆
      tested (pos x r) (pos y r') b (u * L + k) := by
    rintro ⟨g, o⟩ hg
    obtain ⟨v, hv, h2, h3⟩ := mem_cov.mp (Finset.mem_product.mp hg).1
    obtain ⟨k', hk', h4⟩ := ofNat_surj (r * v) o
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v * L + k', ?_, ?_, ?_⟩
    · calc v * L + k' < v * L + L := by omega
        _ = (v + 1) * L := by ring
        _ ≤ u * L := Nat.mul_le_mul_right _ hv
        _ ≤ _ := Nat.le_add_right _ _
    · rw [pos_slot x r hk', h2, ← h4]
    · rw [pos_slot y r' hk', h3]
  have h5 : ((cov x y b u) ×ˢ (Finset.univ : Finset (Fin L))).card = L * (cov x y b u).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  unfold newN
  split_ifs with hn
  · obtain ⟨g, h2, h3, h4⟩ := hn
    have h6 : ((Finset.range k).image fun k' => ((g, Fin.ofNat L (k' + r * u)) : Fin h × Fin L)) ⊆
        tested (pos x r) (pos y r') b (u * L + k) := by
      intro e he
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp he
      have hk' := Finset.mem_range.mp hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u * L + k', by omega, ?_, ?_⟩
      · rw [pos_slot x r (by omega), h2]
      · rw [pos_slot y r' (by omega), h3]
    have h7 : ((Finset.range k).image fun k' =>
        ((g, Fin.ofNat L (k' + r * u)) : Fin h × Fin L)).card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha a' ha' e
      have ha := Finset.mem_range.mp (Finset.mem_coe.mp ha)
      have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha')
      exact ofNat_inj (by omega) (by omega) (Prod.mk.inj e).2
    rw [← h5, one_mul]
    conv_lhs => rw [← h7]
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset h1 h6)
    · refine Finset.disjoint_left.mpr fun e he he' => ?_
      obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp he'
      exact h4 (Finset.mem_product.mp he).1
  · rw [zero_mul, add_zero, ← h5]
    exact Finset.card_le_card h1

omit [NeZero L] in
/-- The number of times before `u L + k` at which both players tour. -/
theorem card_both_times (x y : ℕ → Slot h) (u : ℕ) {k : ℕ} (hk : k ≤ L) :
    ((Finset.range (u * L + k)).filter fun s => Both x y (s / L)).card =
      L * both x y u + (if Both x y u then 1 else 0) * k := by
  have hs : ∀ v k, k ≤ L → ∑ i ∈ Finset.range k, (if Both x y ((v * L + i) / L) then 1 else 0) =
      (if Both x y v then 1 else 0) * k := by
    intro v k hk
    rw [Finset.sum_congr rfl fun i hi => by
      rw [slot_div (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)]]
    simp [mul_comm]
  rw [Finset.card_filter, Finset.sum_range_add, hs u k hk]
  congr 1
  induction u with
  | zero => simp [both]
  | succ u ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, hs u L le_rfl, both]
    ring

/-- **Distinct offsets give distinct pairs**: if the two players drew different offsets, the pairs of
positions tested in joint tours are all distinct. -/
theorem le_testedBoth (x y : ℕ → Slot h) {r r' R T : ℕ} (hr : r < R) (hr' : r' < R) (hne : r ≠ r')
    (hL : R * T ≤ L) (u : ℕ) {k : ℕ} (hk : k ≤ L) (ht : u * L + k ≤ T * L) :
    L * both x y u + (if Both x y u then 1 else 0) * k ≤
      (testedBoth (L := L) (pos x r) (pos y r') (u * L + k)).card := by
  classical
  have L0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  rw [← card_both_times x y u hk]
  have hform : ∀ s ∈ (Finset.range (u * L + k)).filter fun s => Both x y (s / L),
      ∃ g g', (pos x r s : Pos h L) = .inr (g, Fin.ofNat L (s % L + r * (s / L))) ∧
        (pos y r' s : Pos h L) = .inr (g', Fin.ofNat L (s % L + r' * (s / L))) := by
    intro s hs
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨g, hg⟩ := Sum.isRight_iff.mp h1
    obtain ⟨g', hg'⟩ := Sum.isRight_iff.mp h2
    exact ⟨g, g', by unfold pos; rw [hg], by unfold pos; rw [hg']⟩
  rcases Finset.eq_empty_or_nonempty
    ((Finset.range (u * L + k)).filter fun s => Both x y (s / L)) with h0 | ⟨s0, hs0⟩
  · rw [h0]; simp
  have : Nonempty (Fin h) := ⟨(hform s0 hs0).choose⟩
  choose! g g' hg hg' using hform
  refine Finset.card_le_card_of_injOn (fun s => ((g' s, Fin.ofNat L (s % L + r' * (s / L))),
    (g s, Fin.ofNat L (s % L + r * (s / L))))) ?_ ?_
  · intro s hs
    have hs := Finset.mem_coe.mp hs
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s,
      Finset.mem_range.mp (Finset.mem_filter.mp hs).1, hg' s hs, hg s hs⟩)
  · intro s hs s' hs' e
    have hs1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).1
    have hs1' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs')).1
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e1 : (s % L + r' * (s / L)) % L = (s' % L + r' * (s' / L)) % L :=
      congrArg Fin.val (Prod.mk.inj e1).2
    have e2 : (s % L + r * (s / L)) % L = (s' % L + r * (s' / L)) % L :=
      congrArg Fin.val (Prod.mk.inj e2).2
    have v1 : s / L < T := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have v2 : s' / L < T := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have d1 : (L : ℤ) ∣ ((s' % L + r' * (s' / L) : ℕ) : ℤ) - ((s % L + r' * (s / L) : ℕ) : ℤ) :=
      (Nat.modEq_iff_dvd).mp e1
    have d2 : (L : ℤ) ∣ ((s' % L + r * (s' / L) : ℕ) : ℤ) - ((s % L + r * (s / L) : ℕ) : ℤ) :=
      (Nat.modEq_iff_dvd).mp e2
    have d3 : (L : ℤ) ∣ ((r : ℤ) - r') * (((s' / L : ℕ) : ℤ) - ((s / L : ℕ) : ℤ)) := by
      have h1 := dvd_sub d2 d1
      convert h1 using 1
      push_cast; ring
    have hlt : |((r : ℤ) - r') * (((s' / L : ℕ) : ℤ) - ((s / L : ℕ) : ℤ))| < L := by
      rw [abs_mul]
      have a1 : |(r : ℤ) - r'| < R := abs_cast_sub_lt hr hr'
      have a2 : |((s' / L : ℕ) : ℤ) - ((s / L : ℕ) : ℤ)| < T := abs_cast_sub_lt v2 v1
      calc _ < (R : ℤ) * T := mul_lt_mul'' a1 a2 (abs_nonneg _) (abs_nonneg _)
        _ ≤ L := by exact_mod_cast hL
    have h0 := Int.eq_zero_of_abs_lt_dvd d3 hlt
    have hv : s / L = s' / L := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd (by exact_mod_cast sub_eq_zero.mp h1) hne
      · exact_mod_cast (sub_eq_zero.mp h1).symm
    have hm : s % L = s' % L := by
      rw [← hv] at e2
      exact ofNat_inj (Nat.mod_lt _ L0) (Nat.mod_lt _ L0) (Fin.ext e2)
    rw [← Nat.div_add_mod s L, ← Nat.div_add_mod s' L, hv, hm]

/-- The cells tested before time `t`: the pairs of locations visited at the same time. -/
def cells {n : ℕ} (φ : Pos h L ↪ Fin n) (p p' : ℕ → Pos h L) (t : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.range t).image fun s => (φ (p' s), φ (p s))

omit [NeZero L] in
/-- **Survival before time `t`**, for two fixed sequences of positions: one factor for each waiting
location of each player, and one factor for each pair of locations tested in joint tours. -/
theorem avoidP_cells_le {n : ℕ} (hn : 2 ≤ n) (φ : Pos h L ↪ Fin n) (p p' : ℕ → Pos h L) (t : ℕ) :
    avoidP (cells φ p p' t) ≤
      ((1 - ((tested p p' 0 t).card : ℝ) / n) * (1 - ((tested p p' 1 t).card : ℝ) / n) *
        ((1 - ((tested p' p 0 t).card : ℝ) / n) * (1 - ((tested p' p 1 t).card : ℝ) / n))) *
          (1 - 1 / (n : ℝ)) ^ (testedBoth p p' t).card +
      (t : ℝ) * t / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
  classical
  let J := testedBoth p p' t
  let E : ((Bool × Fin 2) ⊕ ((Fin h × Fin L) × (Fin h × Fin L))) → Finset (Fin n × Fin n) := fun i =>
    match i with
    | .inl (false, b) => (tested p p' b t).image fun g => (φ (.inl b), φ (.inr g))
    | .inl (true, a) => (tested p' p a t).image fun g => (φ (.inr g), φ (.inl a))
    | .inr e => if e ∈ J then {(φ (.inr e.1), φ (.inr e.2))} else ∅
  have hφ : ∀ {a b}, φ a = φ b ↔ a = b := fun {a b} => φ.injective.eq_iff
  have c1 : ∀ b, (E (.inl (false, b))).card = (tested p p' b t).card := fun b =>
    Finset.card_image_of_injective _ fun g g' e => by
      simpa [hφ] using (Prod.mk.inj e).2
  have c2 : ∀ a, (E (.inl (true, a))).card = (tested p' p a t).card := fun a =>
    Finset.card_image_of_injective _ fun g g' e => by
      simpa [hφ] using (Prod.mk.inj e).1
  have hstar : ∀ i, IsStar (E i) := by
    rintro (⟨_ | _, b⟩ | e) z hz z' hz' σ h1 h2
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hz'
      exact Prod.ext rfl (h1.symm.trans h2)
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hz'
      exact Prod.ext (σ.injective (h1.trans h2.symm)) rfl
    · simp only [E] at hz hz'
      split_ifs at hz hz' with hJ
      · rw [Finset.mem_singleton.mp hz, Finset.mem_singleton.mp hz']
      · simp at hz
  have hcard : ∀ i, (E i).card ≤ n := by
    rintro (⟨_ | _, b⟩ | e)
    · rw [c1]
      simpa using Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin n)))
        (fun g => φ (.inr g)) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
        (s := tested p p' b t) (fun g _ g' _ e => by simpa [hφ] using e)
    · rw [c2]
      simpa using Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin n)))
        (fun g => φ (.inr g)) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
        (s := tested p' p b t) (fun g _ g' _ e => by simpa [hφ] using e)
    · simp only [E]
      split_ifs
      · simp; omega
      · simp
  have hdis : ∀ i j, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun z hz hz' => hij ?_
    rcases i with ⟨_ | _, b⟩ | e <;> rcases j with ⟨_ | _, b'⟩ | e' <;>
      simp only [E, Finset.mem_image] at hz hz' <;>
      (try split_ifs at hz) <;> (try split_ifs at hz') <;>
      (try simp only [Finset.mem_singleton, Finset.notMem_empty] at hz hz') <;>
      (try obtain ⟨g, -, rfl⟩ := hz) <;> (try obtain ⟨g', -, hz'⟩ := hz') <;>
      simp only [Prod.mk.injEq, hφ, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
        false_and] at hz'
    · rw [hz'.1]
    · rw [hz'.2]
    · rw [Prod.ext hz'.1 hz'.2]
  have hsub : (Finset.univ.biUnion E) ⊆ cells φ p p' t := by
    refine Finset.biUnion_subset.mpr ?_
    rintro (⟨_ | _, b⟩ | e) - z hz
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨s, hs, h1, h2⟩ := (Finset.mem_filter.mp hg).2
      exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, by rw [h1, h2]⟩
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨s, hs, h1, h2⟩ := (Finset.mem_filter.mp hg).2
      exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, by rw [h1, h2]⟩
    · simp only [E] at hz
      split_ifs at hz with hJ
      · obtain ⟨s, hs, h1, h2⟩ := (Finset.mem_filter.mp hJ).2
        rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, by rw [h1, h2]⟩
      · simp at hz
  have hB : ((Finset.univ.biUnion E).card : ℝ) ≤ t := by
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    exact_mod_cast this
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have q0 : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hf : ∀ i, 0 ≤ 1 - ((E i).card : ℝ) / n := by
    intro i
    have h1 : ((E i).card : ℝ) ≤ n := by exact_mod_cast hcard i
    have h2 : ((E i).card : ℝ) / n ≤ 1 := (div_le_one n0).mpr h1
    linarith
  refine (avoidP_anti hsub).trans ((avoidP_family_le hn E hstar hcard hdis _ hB).trans ?_)
  refine add_le_add ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)) q0.le)
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, Fin.prod_univ_two,
    Fin.prod_univ_two, c1, c1, c2, c2]
  rw [mul_comm (_ * _) ((1 - ((tested p p' 0 t).card : ℝ) / n) * _)]
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · have h3 : ∀ e, 1 - ((E (.inr e)).card : ℝ) / n = if e ∈ J then 1 - 1 / (n : ℝ) else 1 := by
      intro e
      by_cases hJ : e ∈ J
      · simp [E, hJ]
      · simp [E, hJ]
    simp_rw [h3]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    refine le_of_eq ?_
    congr 2
    ext e; simp [J]
  · have g1 := hf (.inl (false, 0)); have g2 := hf (.inl (false, 1))
    have g3 := hf (.inl (true, 0)); have g4 := hf (.inl (true, 1))
    rw [c1] at g1 g2; rw [c2] at g3 g4
    exact mul_nonneg (mul_nonneg g1 g2) (mul_nonneg g3 g4)

end Tests

end Words

/-! ### The limiting survival probability -/

theorem mul_le_one_of {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

section Survival

variable {h : ℕ}

/-- The probability that a waiting location of `y` is not among the locations that `x` toured while
`y` waited there, after the fraction `θ` of slot `u`. -/
noncomputable def left (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) (θ : ℝ) : ℝ :=
  1 - (((cov x y b u).card : ℝ) + newN x y b u * θ) / h

/-- `1` in a slot of joint tours, else `0`. -/
def bothN (x y : ℕ → Slot h) (u : ℕ) : ℕ := if Both x y u then 1 else 0

/-- **The limiting survival probability** after the fraction `θ` of slot `u` ([Du2026Anderson],
equation (5), p. 8, and equation (8), p. 10). -/
noncomputable def surv (x y : ℕ → Slot h) (u : ℕ) (θ : ℝ) : ℝ :=
  (left x y 0 u θ * left x y 1 u θ * (left y x 0 u θ * left y x 1 u θ)) *
    Real.exp (-(((both x y u : ℝ) + bothN x y u * θ) / h))

/-- The limiting time spent in slot `u`, divided by `n`. -/
noncomputable def slotCost (x y : ℕ → Slot h) (u : ℕ) : ℝ :=
  if Both x y u then surv x y u 0 * (1 - Real.exp (-(1 / (h : ℝ))))
  else (surv x y u 0 + surv x y (u + 1) 0) / (2 * h)

theorem frac_le (hh : 0 < h) (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : 0 ≤ (((cov x y b u).card : ℝ) + newN x y b u * θ) / h ∧
      (((cov x y b u).card : ℝ) + newN x y b u * θ) / h ≤ 1 := by
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  have h2 : ((cov x y b u).card : ℝ) + newN x y b u ≤ h := by
    exact_mod_cast (card_cov_succ x y b u) ▸ card_cov_le x y b (u + 1)
  have h3 : (0 : ℝ) ≤ newN x y b u := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ (cov x y b u).card := Nat.cast_nonneg _
  refine ⟨by positivity, (div_le_one hr).mpr ?_⟩
  nlinarith

theorem left_mem (hh : 0 < h) (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : 0 ≤ left x y b u θ ∧ left x y b u θ ≤ 1 := by
  obtain ⟨h2, h3⟩ := frac_le hh x y b u h0 h1
  unfold left
  constructor <;> linarith

theorem left_succ (x y : ℕ → Slot h) (b : Fin 2) (u : ℕ) :
    left x y b (u + 1) 0 = left x y b u 1 := by
  unfold left; rw [card_cov_succ]; push_cast; ring

theorem surv_succ (x y : ℕ → Slot h) (u : ℕ) : surv x y (u + 1) 0 = surv x y u 1 := by
  unfold surv
  rw [left_succ, left_succ, left_succ, left_succ]
  congr 3
  rw [both, ← bothN]; push_cast; ring

theorem lefts_mem (hh : 0 < h) (x y : ℕ → Slot h) (u : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ left x y 0 u θ * left x y 1 u θ * (left y x 0 u θ * left y x 1 u θ) ∧
      left x y 0 u θ * left x y 1 u θ * (left y x 0 u θ * left y x 1 u θ) ≤ 1 := by
  obtain ⟨a0, a1⟩ := left_mem hh x y 0 u h0 h1
  obtain ⟨b0, b1⟩ := left_mem hh x y 1 u h0 h1
  obtain ⟨c0, c1⟩ := left_mem hh y x 0 u h0 h1
  obtain ⟨d0, d1⟩ := left_mem hh y x 1 u h0 h1
  exact ⟨mul_nonneg (mul_nonneg a0 b0) (mul_nonneg c0 d0),
    mul_le_one_of (mul_le_one_of a1 b0 b1) (mul_nonneg c0 d0) (mul_le_one_of c1 d0 d1)⟩

theorem surv_mem (hh : 0 < h) (x y : ℕ → Slot h) (u : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ surv x y u θ ∧ surv x y u θ ≤ 1 := by
  obtain ⟨a0, a1⟩ := lefts_mem hh x y u h0 h1
  unfold surv
  refine ⟨mul_nonneg a0 (Real.exp_pos _).le, mul_le_one_of a1 (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))⟩

theorem slotCost_nonneg (hh : 0 < h) (x y : ℕ → Slot h) (u : ℕ) : 0 ≤ slotCost x y u := by
  have a := (surv_mem hh x y u le_rfl zero_le_one).1
  have b := (surv_mem hh x y (u + 1) le_rfl zero_le_one).1
  unfold slotCost
  split_ifs
  · refine mul_nonneg a (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  · positivity

theorem newN_zero_of_left {x y : ℕ → Slot h} {u : ℕ} {a : Fin 2} (hx : x u = .inl a) (b : Fin 2) :
    newN x y b u = 0 := by
  unfold newN; rw [ite_eq_right]; rintro ⟨g, h1, -⟩; rw [hx] at h1; cases h1

theorem newN_zero_of_right {x y : ℕ → Slot h} {u : ℕ} {b : Fin 2} (hy : y u ≠ .inl b) :
    newN x y b u = 0 := by
  unfold newN; rw [ite_eq_right]; rintro ⟨g, -, h1, -⟩; exact hy h1

/-- Outside joint tours the survival probability is affine: one factor changes at most. -/
theorem surv_affine (x y : ℕ → Slot h) (u : ℕ) (hb : ¬ Both x y u) (θ : ℝ) :
    surv x y u θ = surv x y u 0 + θ * (surv x y u 1 - surv x y u 0) := by
  have hbN : bothN x y u = 0 := by unfold bothN; rw [ite_eq_right hb]
  rcases hx : x u with a | g
  · rcases hy : y u with b | g
    · have e1 := newN_zero_of_left (y := y) hx; have e2 := newN_zero_of_left (y := x) hy
      unfold surv left; rw [hbN, e1, e1, e2, e2]; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]; ring
    · have e1 := newN_zero_of_left (y := y) hx
      have h2 : newN y x 0 u = 0 ∨ newN y x 1 u = 0 := by
        by_cases ha : a = 0
        · right; exact newN_zero_of_right (by rw [hx, ha]; simp)
        · left; exact newN_zero_of_right (by rw [hx]; simpa using ha)
      unfold surv left; rw [hbN, e1, e1]
      rcases h2 with h2 | h2 <;> rw [h2] <;> simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] <;> ring
  · rcases hy : y u with b | g'
    · have e1 := newN_zero_of_left (y := x) hy
      have h2 : newN x y 0 u = 0 ∨ newN x y 1 u = 0 := by
        by_cases ha : b = 0
        · right; exact newN_zero_of_right (by rw [hy, ha]; simp)
        · left; exact newN_zero_of_right (by rw [hy]; simpa using ha)
      unfold surv left; rw [hbN, e1, e1]
      rcases h2 with h2 | h2 <;> rw [h2] <;> simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] <;> ring
    · exact absurd ⟨by rw [hx]; rfl, by rw [hy]; rfl⟩ hb

theorem sum_range_cast (L : ℕ) : ∑ k ∈ Finset.range L, (k : ℝ) = L * (L - 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **The time spent in one slot**: `h L` times the limiting cost, up to one step. -/
theorem sum_surv_le (hh : 0 < h) {L : ℕ} (hL : 0 < L) (x y : ℕ → Slot h) (u : ℕ) :
    ∑ k ∈ Finset.range L, surv x y u ((k : ℝ) / L) ≤ ((h * L : ℕ) : ℝ) * slotCost x y u + 1 := by
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  have lr : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨s0, s1⟩ := surv_mem hh x y u (θ := 0) le_rfl zero_le_one
  unfold slotCost
  split_ifs with hb
  · obtain ⟨hb1, hb2⟩ := id hb
    obtain ⟨g, hg⟩ := Sum.isRight_iff.mp hb1
    obtain ⟨g', hg'⟩ := Sum.isRight_iff.mp hb2
    have e1 : ∀ b, newN x y b u = 0 := fun b => newN_zero_of_right (by rw [hg']; simp)
    have e2 : ∀ b, newN y x b u = 0 := fun b => newN_zero_of_right (by rw [hg]; simp)
    have e3 : bothN x y u = 1 := by unfold bothN; rw [ite_eq_left hb]
    have h1 : ∀ k : ℕ, surv x y u ((k : ℝ) / L) =
        surv x y u 0 * Real.exp (-((k : ℝ) / (h * L : ℕ))) := by
      intro k
      unfold surv left
      rw [e1, e1, e2, e2, e3, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_mul, zero_mul, mul_zero, add_zero, one_mul]
      congr 2
      rw [add_div, neg_add, div_div, mul_comm (L : ℝ)]
    simp_rw [h1]
    rw [← Finset.mul_sum]
    have h2 := sum_exp_le (m := h * L) (Nat.mul_pos hh hL) L
    have h3 : (L : ℝ) / (h * L : ℕ) = 1 / h := by push_cast; field_simp
    rw [h3] at h2
    have h4 : 1 / (h : ℝ) ≤ 1 := by
      rw [div_le_one hr]; exact_mod_cast hh
    calc _ ≤ surv x y u 0 * (((h * L : ℕ) : ℝ) * (1 - Real.exp (-(1 / (h : ℝ)))) + 1 / h) :=
          mul_le_mul_of_nonneg_left h2 s0
      _ = ((h * L : ℕ) : ℝ) * (surv x y u 0 * (1 - Real.exp (-(1 / (h : ℝ))))) +
          surv x y u 0 * (1 / h) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_one_of s1 (by positivity) h4)
  · rw [Finset.sum_congr rfl fun (k : ℕ) _ => surv_affine x y u hb ((k : ℝ) / L)]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, sum_range_cast, surv_succ]
    obtain ⟨t0, t1⟩ := surv_mem hh x y u (θ := 1) zero_le_one le_rfl
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have e4 : (h : ℝ) * L * ((surv x y u 0 + surv x y u 1) / (2 * h)) =
        L * (surv x y u 0 + surv x y u 1) / 2 := by field_simp
    have e5 : (L : ℝ) * (L - 1) / 2 / L = (L - 1) / 2 := by field_simp
    rw [e4, e5]
    linarith

theorem mul_perturb {a b c d e f : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (d0 : 0 ≤ d)
    (d1 : d ≤ 1) (e0 : 0 ≤ e) (f0 : 0 ≤ f) (h1 : a ≤ c + e) (h2 : b ≤ d + f) :
    a * b ≤ c * d + (e + f) := by
  calc a * b ≤ a * (d + f) := mul_le_mul_of_nonneg_left h2 a0
    _ = a * d + a * f := by ring
    _ ≤ (c + e) * d + 1 * f := add_le_add (mul_le_mul_of_nonneg_right h1 d0)
        (mul_le_mul_of_nonneg_right a1 f0)
    _ ≤ c * d + (e + f) := by nlinarith

/-- The error of the survival bound on `n` locations. -/
noncomputable def err (h L T n : ℕ) : ℝ :=
  (T + 5) * (1 - ((h * L : ℕ) : ℝ) / n) + (T : ℝ) ^ 2 / ((n : ℝ) - 1)

/-- **Survival on `n` locations** is at most the limiting survival plus `err`. -/
theorem avoidP_le_surv (hh : 0 < h) {L : ℕ} [NeZero L] {n : ℕ} (hn : 2 ≤ n)
    (φ : Pos h L ↪ Fin n) (x y : ℕ → Slot h) {r r' R T : ℕ} (hr : r < R) (hr' : r' < R)
    (hne : r ≠ r') (hRT : R * T ≤ L) (u : ℕ) {k : ℕ} (hk : k ≤ L) (ht : u * L + k ≤ T * L) :
    avoidP (cells φ (pos x r) (pos y r') (u * L + k)) ≤
      surv x y u ((k : ℝ) / L) + err h L T n := by
  have L0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hr0 : (0 : ℝ) < h := by exact_mod_cast hh
  have lr : (0 : ℝ) < L := by exact_mod_cast L0
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have hLn : h * L ≤ n := by
    have := Fintype.card_le_of_embedding φ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    omega
  have hLn' : ((h * L : ℕ) : ℝ) ≤ n := by exact_mod_cast hLn
  set θ : ℝ := (k : ℝ) / L with hθ
  have θ0 : 0 ≤ θ := by positivity
  have θ1 : θ ≤ 1 := (div_le_one lr).mpr (by exact_mod_cast hk)
  have hkθ : (k : ℝ) = L * θ := by rw [hθ]; field_simp
  set η : ℝ := 1 - ((h * L : ℕ) : ℝ) / n with hη
  have η0 : 0 ≤ η := sub_nonneg.mpr ((div_le_one n0).mpr hLn')
  set t := u * L + k
  -- one waiting location
  have hleft : ∀ (x y : ℕ → Slot h) (r r' : ℕ) (b : Fin 2),
      0 ≤ 1 - ((tested (L := L) (pos x r) (pos y r') b t).card : ℝ) / n ∧
      1 - ((tested (L := L) (pos x r) (pos y r') b t).card : ℝ) / n ≤ 1 ∧
      1 - ((tested (L := L) (pos x r) (pos y r') b t).card : ℝ) / n ≤ left x y b u θ + η := by
    intro x y r r' b
    have h1 := le_tested (L := L) x y r r' b u hk
    have h2 : (tested (L := L) (pos x r) (pos y r') b t).card ≤ h * L := by
      simpa using Finset.card_le_univ (tested (L := L) (pos x r) (pos y r') b t)
    set A := (tested (L := L) (pos x r) (pos y r') b t).card
    have h1' : (L : ℝ) * (cov x y b u).card + newN x y b u * k ≤ A := by exact_mod_cast h1
    have h2' : (A : ℝ) ≤ n := by exact_mod_cast h2.trans hLn
    obtain ⟨f0, f1⟩ := frac_le hh x y b u θ0 θ1
    refine ⟨sub_nonneg.mpr ((div_le_one n0).mpr h2'), sub_le_self _
      (div_nonneg (Nat.cast_nonneg _) n0.le), ?_⟩
    unfold left
    set a := (((cov x y b u).card : ℝ) + newN x y b u * θ) / h with ha
    have h3 : a * (((h * L : ℕ) : ℝ) / n) ≤ (A : ℝ) / n := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h1') n0.le
      rw [ha, hkθ, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hr0.ne']; ring
    have h4 : a * η ≤ η := mul_le_of_le_one_left η0 f1
    have h5 : a * (((h * L : ℕ) : ℝ) / n) = a - a * η := by rw [hη]; ring
    linarith
  -- the joint tours
  have hjoint : (1 - 1 / (n : ℝ)) ^ (testedBoth (L := L) (pos x r) (pos y r') t).card ≤
      Real.exp (-(((both x y u : ℝ) + bothN x y u * θ) / h)) + (T + 1) * η := by
    have h1 := le_testedBoth x y hr hr' hne hRT u hk ht
    set J := (testedBoth (L := L) (pos x r) (pos y r') t).card
    have h1' : (L : ℝ) * both x y u + bothN x y u * k ≤ J := by exact_mod_cast h1
    have hu : u ≤ T := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans ht) L0
    set δ : ℝ := (both x y u : ℝ) + bothN x y u * θ with hδ
    have hbN : (bothN x y u : ℝ) ≤ 1 := by unfold bothN; split_ifs <;> simp
    have hbN0 : (0 : ℝ) ≤ bothN x y u := Nat.cast_nonneg _
    have δ0 : 0 ≤ δ := by positivity
    have δ1 : δ ≤ T + 1 := by
      have : (both x y u : ℝ) ≤ T := by exact_mod_cast (both_le x y u).trans hu
      nlinarith
    have h2 : (1 - 1 / (n : ℝ)) ^ J ≤ Real.exp (-((J : ℝ) / n)) := by
      have h3 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
        have := Real.add_one_le_exp (-(1 / (n : ℝ))); linarith
      have h4 : 0 ≤ 1 - 1 / (n : ℝ) := by
        rw [sub_nonneg, div_le_one n0]; linarith
      refine (pow_le_pow_left₀ h4 h3 J).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hδh : δ / h ≤ T + 1 := (div_le_self δ0 (by exact_mod_cast hh)).trans δ1
    have h5 : δ / h * (((h * L : ℕ) : ℝ) / n) ≤ (J : ℝ) / n := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h1') n0.le
      rw [hδ, hkθ]; push_cast; field_simp
    have h6 : δ / h * (((h * L : ℕ) : ℝ) / n) ≤ δ / h :=
      mul_le_of_le_one_right (by positivity) ((div_le_one n0).mpr hLn')
    have h7 := exp_neg_sub_le (u := δ / h * (((h * L : ℕ) : ℝ) / n)) (v := δ / h)
      (by positivity) h6
    have h8 : δ / h - δ / h * (((h * L : ℕ) : ℝ) / n) = δ / h * η := by rw [hη]; ring
    rw [h8] at h7
    calc _ ≤ _ := h2
      _ ≤ Real.exp (-(δ / h * (((h * L : ℕ) : ℝ) / n))) := Real.exp_le_exp.mpr (neg_le_neg h5)
      _ ≤ _ := h7
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hδh η0)
  obtain ⟨a0, a1, a2⟩ := hleft x y r r' 0
  obtain ⟨b0, b1, b2⟩ := hleft x y r r' 1
  obtain ⟨c0, c1, c2⟩ := hleft y x r' r 0
  obtain ⟨d0, d1, d2⟩ := hleft y x r' r 1
  obtain ⟨B0, B1⟩ := left_mem hh x y 1 u θ0 θ1
  obtain ⟨D0, D1⟩ := left_mem hh y x 1 u θ0 θ1
  obtain ⟨C0, C1⟩ := left_mem hh y x 0 u θ0 θ1
  have p1 := mul_perturb a0 a1 B0 B1 η0 η0 a2 b2
  have p2 := mul_perturb c0 c1 D0 D1 η0 η0 c2 d2
  have p3 := mul_perturb (mul_nonneg a0 b0) (mul_le_one_of a1 b0 b1) (mul_nonneg C0 D0)
    (mul_le_one_of C1 D0 D1) (add_nonneg η0 η0) (add_nonneg η0 η0) p1 p2
  have p4 := mul_perturb (mul_nonneg (mul_nonneg a0 b0) (mul_nonneg c0 d0))
    (mul_le_one_of (mul_le_one_of a1 b0 b1) (mul_nonneg c0 d0) (mul_le_one_of c1 d0 d1))
    (Real.exp_pos (-(((both x y u : ℝ) + bothN x y u * θ) / h))).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (add_nonneg (add_nonneg η0 η0) (add_nonneg η0 η0)) (by positivity : 0 ≤ ((T : ℝ) + 1) * η)
    p3 hjoint
  have q0 : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have ht2 : (t : ℝ) ≤ T * n := by
    have h1 : t ≤ T * n := ht.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left L hh).trans hLn))
    exact_mod_cast h1
  have h9 : (t : ℝ) * t / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) ≤ (T : ℝ) ^ 2 / ((n : ℝ) - 1) := by
    have n1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ q0 n1]
    have : (t : ℝ) * t ≤ (T * n) * (T * n) := mul_self_le_mul_self (Nat.cast_nonneg _) ht2
    calc (t : ℝ) * t * ((n : ℝ) - 1) ≤ (T * n) * (T * n) * ((n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right this n1.le
      _ = _ := by ring
  refine (avoidP_cells_le hn φ (pos x r) (pos y r') t).trans ((add_le_add p4 h9).trans ?_)
  unfold err surv
  rw [← hη]
  linarith

end Survival

/-! ### The strategy -/

section StrategyBound

variable {h L R m : ℕ} [NeZero L] {U : Type}

/-- **One period of a partial-tour strategy** ([Du2026Anderson], Section 3, p. 7, and Section 4, p. 9):
the player draws a word, a uniform relabelling of all locations and an offset `r < R`. -/
def period (φ : Pos h L ↪ Fin (m + 1)) (x : U → ℕ → Slot h)
    (a : Choice U (Equiv.Perm (Label m) × Fin R)) (t : ℕ) : Label m :=
  a.order.1 (φ (pos (x a.opening) a.order.2 t))

theorem expect_miss_eq (π : Equiv.Perm (Label m)) (φ : Pos h L ↪ Fin (m + 1))
    (x : U → ℕ → Slot h) (i j : U) (r r' : Fin R) (τ' : Equiv.Perm (Label m)) (t : ℕ) :
    𝔼 τ : Equiv.Perm (Label m), ind (RoundMiss π (period φ x) t ⟨i, (τ, r)⟩ ⟨j, (τ', r')⟩) =
      avoidP (cells φ (pos (x i) r) (pos (x j) r') t) := by
  classical
  have h1 : avoidP (cells φ (pos (x i) r) (pos (x j) r') t) =
      𝔼 σ : Equiv.Perm (Fin (m + 1)), ind (σ ∈ avoiding (cells φ (pos (x i) r) (pos (x j) r') t)) := by
    rw [expect_ind_eq]
    unfold avoidP
    congr 3
    ext σ; simp
  rw [h1]
  refine Fintype.expect_equiv ((Equiv.inv _).trans (Equiv.mulRight (π * τ'))) _ _ fun τ => ?_
  congr 1
  refine propext ?_
  rw [mem_avoiding]
  simp only [RoundMiss, period, cells, Finset.mem_image, Finset.mem_range, not_exists, not_and,
    Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply, Prod.mk.injEq]
  constructor
  · intro h1 z s hs hz he
    refine h1 s hs ?_
    rw [he, ← hz]
    exact Equiv.apply_symm_apply τ _
  · intro h1 s hs he
    refine h1 _ s hs rfl ?_
    rw [← he]
    exact (Equiv.symm_apply_apply τ _).symm

/-- **The survival probability of two words** is at most its limit, up to an error. -/
theorem pairMiss_le_surv (hh : 0 < h) (hm : 1 ≤ m) (hR : 0 < R) (π : Equiv.Perm (Label m))
    (φ : Pos h L ↪ Fin (m + 1)) (x : U → ℕ → Slot h) (i j : U) {T : ℕ} (hRT : R * T ≤ L) (u : ℕ)
    {k : ℕ} (hk : k ≤ L) (ht : u * L + k ≤ T * L) (herr : 0 ≤ err h L T (m + 1)) :
    pairMiss π (period (R := R) φ x) i j (u * L + k) ≤
      surv (x i) (x j) u ((k : ℝ) / L) + (err h L T (m + 1) + 1 / R) := by
  classical
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have lr : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set t := u * L + k with ht'
  set S := surv (x i) (x j) u ((k : ℝ) / L) with hS
  have S0 : 0 ≤ S := (surv_mem hh _ _ _ (by positivity)
    ((div_le_one lr).mpr (by exact_mod_cast hk))).1
  have h1 : ∀ r r' : Fin R, avoidP (cells φ (pos (x i) r) (pos (x j) r') t) ≤
      (S + err h L T (m + 1)) + (if r = r' then (1 : ℝ) else 0) := by
    intro r r'
    split_ifs with hr
    · have := avoidP_le_one (cells φ (pos (x i) r) (pos (x j) r') t)
      linarith
    · rw [add_zero]
      exact avoidP_le_surv hh (by omega) φ (x i) (x j) r.2 r'.2 (fun e => hr (Fin.ext e)) hRT u
        hk ht
  unfold pairMiss
  rw [Finset.expect_comm]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  have h2 : ∀ (τ' : Equiv.Perm (Label m)) (r' : Fin R),
      𝔼 o ∈ (Finset.univ : Finset (Equiv.Perm (Label m))) ×ˢ (Finset.univ : Finset (Fin R)),
        ind (RoundMiss π (period φ x) t ⟨i, o⟩ ⟨j, (τ', r')⟩) ≤
          (S + err h L T (m + 1)) + 1 / R := by
    intro τ' r'
    rw [Finset.expect_product, Finset.expect_comm]
    simp_rw [expect_miss_eq]
    refine (avg_mono fun r => h1 r r').trans (le_of_eq ?_)
    rw [Finset.expect_add_distrib, Fintype.expect_const]
    congr 1
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp
  refine avg_le fun τ' => avg_le fun r' => (h2 τ' r').trans (le_of_eq (by ring))

theorem sum_range_slots (L : ℕ) (f : ℕ → ℝ) (T : ℕ) : ∑ s ∈ Finset.range (T * L), f s =
    ∑ u ∈ Finset.range T, ∑ k ∈ Finset.range L, f (u * L + k) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The limiting cost of two words when a failed period costs `t` more, divided by `n`. -/
noncomputable def wordCost (x y : ℕ → Slot h) (T : ℕ) (t : ℝ) : ℝ :=
  ∑ u ∈ Finset.range T, slotCost x y u + t * surv x y T 0

/-- **The cost of two words on `n = m + 1` locations**, with a continuation of cost `t n`. -/
theorem pairCost_le (hh : 0 < h) (hm : 1 ≤ m) (hR : 0 < R) (π : Equiv.Perm (Label m))
    (φ : Pos h L ↪ Fin (m + 1)) (x : U → ℕ → Slot h) (i j : U) {T : ℕ} (hRT : R * T ≤ L)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : err h L T (m + 1) + 1 / R ≤ ε)
    (herr : 0 ≤ err h L T (m + 1)) :
    pairCost π (period (R := R) φ x) (T * L) (t * ((m : ℝ) + 1)) i j ≤
      ((m : ℝ) + 1) * (wordCost (x i) (x j) T t + (T + t) * ε) + T := by
  have L0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have lr : (0 : ℝ) < L := by exact_mod_cast L0
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hLn : h * L ≤ m + 1 := by
    have := Fintype.card_le_of_embedding φ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    omega
  have hLn' : ((h * L : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hLn
  have hLn2 : (L : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (Nat.le_mul_of_pos_left L hh).trans hLn
  rw [pairCost_eq, sum_range_slots]
  have h1 : ∀ u ∈ Finset.range T, ∑ k ∈ Finset.range L,
      pairMiss π (period (R := R) φ x) i j (u * L + k) ≤
        ((m : ℝ) + 1) * slotCost (x i) (x j) u + 1 + ((m : ℝ) + 1) * ε := by
    intro u hu
    have hu := Finset.mem_range.mp hu
    have h2 : ∀ k ∈ Finset.range L, pairMiss π (period (R := R) φ x) i j (u * L + k) ≤
        surv (x i) (x j) u ((k : ℝ) / L) + ε := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      refine (pairMiss_le_surv hh hm hR π φ x i j hRT u hk.le ?_ herr).trans
        (add_le_add le_rfl hε)
      calc u * L + k ≤ u * L + L := by omega
        _ = (u + 1) * L := by ring
        _ ≤ T * L := Nat.mul_le_mul_right _ hu
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 := sum_surv_le hh L0 (x i) (x j) u
    have h4 := mul_le_mul_of_nonneg_right hLn' (slotCost_nonneg hh (x i) (x j) u)
    have h5 := mul_le_mul_of_nonneg_right hLn2 ε0
    linarith
  have h6 : pairMiss π (period (R := R) φ x) i j (T * L) ≤ surv (x i) (x j) T 0 + ε := by
    have := pairMiss_le_surv hh hm hR π φ x i j hRT T (k := 0) (Nat.zero_le _) (by simp) herr
    simp only [add_zero, Nat.cast_zero, zero_div] at this
    exact this.trans (add_le_add le_rfl hε)
  have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg ht m0.le)
  refine (add_le_add (Finset.sum_le_sum h1) h7).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold wordCost
  ring

end StrategyBound

/-- **From a finite law on words to a strategy.**  Words `x i` of `T` slots over `h` private groups,
drawn with the probabilities `w i` in independent periods, meet in at most `t n` expected steps on
every large enough number `n = m + 1` of locations, as soon as the limiting cost with a continuation
of cost `t` is smaller than `t`.  This is the renewal bound `C / (1 - D) < t` of [Du2026Anderson],
Theorem 3.2, p. 9. -/
theorem strategy_of_law {h T : ℕ} (hh : 0 < h) (hT : 0 < T) {U : Type} [Fintype U] {w : U → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (x : U → ℕ → Slot h) {t : ℝ} (ht : 0 ≤ t)
    (hc : ∑ i, ∑ j, w i * w j * wordCost (x i) (x j) T t < t) :
    ∀ᶠ m : ℕ in atTop, ∃ σ : Strategy m, expectedTime σ ≤ ENNReal.ofReal (t * ((m : ℝ) + 1)) := by
  set Q := ∑ i, ∑ j, w i * w j * wordCost (x i) (x j) T t with hQ
  have hs : 0 < (t - Q) / 2 := by linarith
  have Tt : 0 < (T : ℝ) + t := by
    have : (0 : ℝ) < T := by exact_mod_cast hT
    linarith
  obtain ⟨R, hR⟩ := exists_nat_gt (((T : ℝ) + t) / ((t - Q) / 2))
  have R0 : (0 : ℝ) < R := lt_trans (div_pos Tt hs) hR
  have R0' : 0 < R := by exact_mod_cast R0
  have hR2 : ((T : ℝ) + t) * (1 / R) ≤ (t - Q) / 2 := by
    rw [mul_one_div, div_le_iff₀ R0]
    have := (div_lt_iff₀ hs).mp hR
    linarith
  let K0 : ℝ := T + (T + t) * ((T + 5) * (h + 2) + 2 * (T : ℝ) ^ 2)
  have hK := (tendsto_const_div K0).eventually_le_const hs
  filter_upwards [hK, eventually_ge_atTop (h * (R * T) + 1)] with m hK hm
  have hRT0 : 0 < R * T := Nat.mul_pos R0' hT
  have hm1 : 1 ≤ m := by omega
  let L := (m - 1) / h
  have hRT : R * T ≤ L := (Nat.le_div_iff_mul_le hh).mpr (by rw [Nat.mul_comm]; omega)
  have L0 : 0 < L := lt_of_lt_of_le hRT0 hRT
  have : NeZero L := ⟨L0.ne'⟩
  have hL1 : h * L ≤ m - 1 := Nat.mul_div_le _ _
  have hL2 : m - 1 < h * L + h := by
    have := Nat.lt_mul_div_succ (m - 1) hh
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  obtain ⟨φ⟩ : Nonempty (Pos h L ↪ Fin (m + 1)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hη1 : 0 ≤ 1 - ((h * L : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast Nat.succ_pos m)]
    exact_mod_cast (by omega : h * L ≤ m + 1)
  have hη2 : 1 - ((h * L : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ((h : ℝ) + 2) / ((m : ℝ) + 1) := by
    have e : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [e, sub_le_iff_le_add, ← add_div, le_div_iff₀ m0, one_mul]
    have : m + 1 ≤ h + 2 + h * L := by omega
    exact_mod_cast this
  have herr0 : 0 ≤ err h L T (m + 1) := by
    unfold err
    refine add_nonneg (mul_nonneg (by positivity) hη1) (div_nonneg (by positivity) ?_)
    push_cast; linarith
  have herr1 : err h L T (m + 1) ≤ ((T + 5) * (h + 2) + 2 * (T : ℝ) ^ 2) / ((m : ℝ) + 1) := by
    unfold err
    rw [add_div]
    refine add_le_add ?_ ?_
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hη2 (by positivity)
    · have e : (((m + 1 : ℕ)) : ℝ) - 1 = m := by push_cast; ring
      rw [e, div_le_div_iff₀ (by linarith) m0]
      nlinarith [sq_nonneg (T : ℝ)]
  have hU : Nonempty (Equiv.Perm (Label m) × Fin R) := ⟨(1, ⟨0, R0'⟩)⟩
  have := isProbabilityMeasure_choiceLaw (T := Equiv.Perm (Label m) × Fin R) hw h1
  refine ⟨ofSteps (repeatLaw (T * L) (period (R := R) φ x) (choiceLaw w)),
    expectedTime_le fun π => ?_⟩
  rw [expectedTimeAt_ofSteps]
  refine tsum_missProb_repeatLaw_le π.1 (Nat.mul_pos hT L0) _ _ (p := roundP w π.1 _)
    (roundP_nonneg hw _ _) (roundP_spec hw h1 _ _) (by positivity) ?_
  rw [roundP_total]
  set ε := err h L T (m + 1) + 1 / R with hε
  have h2 : ∑ i, ∑ j, w i * w j * pairCost π.1 (period (R := R) φ x) (T * L)
      (t * ((m : ℝ) + 1)) i j ≤ ∑ i, ∑ j, w i * w j *
        (((m : ℝ) + 1) * (wordCost (x i) (x j) T t + (T + t) * ε) + T) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (pairCost_le hh hm1 R0' π.1 φ x i j hRT ht le_rfl herr0)
        (mul_nonneg (hw i) (hw j))
  have h3 : ∑ i, ∑ j, w i * w j = 1 := by
    simp_rw [← Finset.mul_sum, h1, mul_one]; exact h1
  have h4 : ∑ i, ∑ j, w i * w j *
      (((m : ℝ) + 1) * (wordCost (x i) (x j) T t + (T + t) * ε) + T) =
        ((m : ℝ) + 1) * (Q + (T + t) * ε) + T := by
    have e : ∀ i j, w i * w j *
        (((m : ℝ) + 1) * (wordCost (x i) (x j) T t + (T + t) * ε) + T) =
          ((m : ℝ) + 1) * (w i * w j * wordCost (x i) (x j) T t) +
            (((m : ℝ) + 1) * ((T + t) * ε) + T) * (w i * w j) := fun i j => by ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [← Finset.mul_sum] at h3
    rw [h3, hQ]
    ring
  refine h2.trans (h4.le.trans ?_)
  have h5 : (T + t) * err h L T (m + 1) + T / ((m : ℝ) + 1) ≤ K0 / ((m : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left herr1 Tt.le
    refine (add_le_add this le_rfl).trans (le_of_eq ?_)
    simp only [K0]; ring
  have h6 : Q + (T + t) * ε + T / ((m : ℝ) + 1) ≤ t := by
    rw [hε, mul_add]; linarith
  have h7 := mul_le_mul_of_nonneg_left h6 m0.le
  have h8 : ((m : ℝ) + 1) * (T / ((m : ℝ) + 1)) = T := by field_simp
  calc _ = ((m : ℝ) + 1) * (Q + (T + t) * ε + T / ((m : ℝ) + 1)) := by 
        rw [mul_add ((m : ℝ) + 1) (Q + (T + t) * ε) (T / ((m : ℝ) + 1)), h8]
    _ ≤ _ := h7
    _ = _ := by ring

theorem limsup_le_of_eventually {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᶠ m : ℕ in atTop, ∃ σ : Strategy m, expectedTime σ ≤ ENNReal.ofReal (t * ((m : ℝ) + 1))) :
    limsup (fun m : ℕ => optimalTime m / ((m + 1 : ℕ) : ℝ≥0∞)) atTop ≤ ENNReal.ofReal t := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h] with m hm
  obtain ⟨σ, hσ⟩ := hm
  refine ENNReal.div_le_of_le_mul ((iInf_le _ σ).trans (hσ.trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ht]
  push_cast; rfl

/-- The same bound in the measures of the model: one algorithm, `t n + O(1)` for every `n`. -/
theorem algo_of_eventually {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ᶠ m : ℕ in atTop, ∃ σ : Strategy m, expectedTime σ ≤ ENNReal.ofReal (t * ((m : ℝ) + 1))) :
    ∃ (a : (m : ℕ) → Strategy m) (C : ℝ), ∀ w : LocationsWorld,
      model_locations.timeBounded a w ∧
        model_locations.cost a w ≤ t * model_locations.size w + C := by
  classical
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp h
  have hne : ∀ m, Nonempty (Strategy m) := fun m => ⟨awAlgo m⟩
  choose! σ hσ using hm0
  obtain ⟨C, hC⟩ := anderson1990_locations_time
  have c0 := awCoeff_bounds.1
  refine ⟨fun m => if m0 ≤ m then σ m else awAlgo m, |C| + awCoeff * (m0 + 1), fun w => ?_⟩
  by_cases hw : m0 ≤ w.others
  · have h2 : expectedTime (if m0 ≤ w.others then σ w.others else awAlgo w.others) ≤
        ENNReal.ofReal (t * ((w.others : ℝ) + 1)) := by
      rw [ite_eq_left hw]; exact hσ _ hw
    refine ⟨lt_of_le_of_lt h2 ENNReal.ofReal_lt_top, ?_⟩
    have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    have h4 : 0 ≤ |C| + awCoeff * ((m0 : ℝ) + 1) := by positivity
    have h5 : (model_locations.size w : ℝ) = (w.others : ℝ) + 1 := by simp [model_locations]
    rw [h5]
    exact h3.trans (le_add_of_nonneg_right h4)
  · have e : (if m0 ≤ w.others then σ w.others else awAlgo w.others) = awAlgo w.others :=
      ite_eq_right hw
    have h2 := hC w
    have h5 : (model_locations.size w : ℝ) = (w.others : ℝ) + 1 := by simp [model_locations]
    have h6 : (w.others : ℝ) + 1 ≤ m0 + 1 := by
      have : w.others ≤ m0 := by omega
      exact_mod_cast Nat.succ_le_succ this
    refine ⟨?_, ?_⟩
    · show expectedTime (if m0 ≤ w.others then σ w.others else awAlgo w.others) < ∞
      rw [e]; exact h2.1
    · show (expectedTime (if m0 ≤ w.others then σ w.others else awAlgo w.others)).toReal ≤ _
      rw [e]
      have h7 : (expectedTime (awAlgo w.others)).toReal ≤ _ := h2.2
      refine h7.trans ?_
      rw [h5]
      have h8 := le_abs_self C
      have h9 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ awCoeff)
      have h10 : 0 ≤ t * ((w.others : ℝ) + 1) := by positivity
      linarith

/-! ### The meaning of the integer evaluator -/

section Certificate

variable {h : ℕ} [NeZero h]

/-- The slot of a code: `0` and `1` wait, `c + 2` tours the group `c`. -/
def slotOf (h : ℕ) [NeZero h] : ℕ → Slot h
  | 0 => .inl 0
  | 1 => .inl 1
  | c + 2 => .inr (Fin.ofNat h c)

/-- The word of a list of codes (it waits after its end). -/
def wordOf (h : ℕ) [NeZero h] (l : List ℕ) (v : ℕ) : Slot h := slotOf h (l.getD v 0)

/-- The bits of `m` from the offset `o` are the groups outside `C`, and `r` is their number. -/
def Rem (m o r : ℕ) (C : Finset (Fin h)) : Prop :=
  r = h - C.card ∧ ∀ g : Fin h, m.testBit (o + g) = decide (g ∉ C)

omit [NeZero h] in
theorem Rem.hit {m o r : ℕ} {C : Finset (Fin h)} (H : Rem m o r C) {g : Fin h} (hg : g ∉ C) :
    Rem (Nat.xor m (Nat.pow 2 (o + g))) o (r - 1) (insert g C) := by
  refine ⟨by rw [Finset.card_insert_of_notMem hg, H.1]; omega, fun g' => ?_⟩
  show (m ^^^ 2 ^ (o + g)).testBit (o + g') = _
  rw [Nat.testBit_xor, H.2, Nat.testBit_two_pow]
  by_cases e : g' = g
  · subst e; simp [hg]
  · have : ¬ ((g : ℕ) = g') := fun h1 => e (Fin.ext h1.symm)
    simp [e, this]

omit [NeZero h] in
theorem Rem.other {m o r o' g : ℕ} {C : Finset (Fin h)} (H : Rem m o r C)
    (hne : ∀ g' : Fin h, o' + g ≠ o + g') : Rem (Nat.xor m (Nat.pow 2 (o' + g))) o r C := by
  refine ⟨H.1, fun g' => ?_⟩
  show (m ^^^ 2 ^ (o' + g)).testBit (o + g') = _
  rw [Nat.testBit_xor, H.2, Nat.testBit_two_pow]
  simp [hne g']

theorem land_shift (m k : ℕ) : Nat.land (Nat.shiftRight m k) 1 = (m.testBit k).toNat := by
  show (m >>> k) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

/-- The groups not yet tested, as a product: `h⁴` times the four factors of `surv`. -/
noncomputable def leftN (x y : ℕ → Slot h) (u : ℕ) : ℕ :=
  (h - (cov x y 0 u).card) * (h - (cov x y 1 u).card) * (h - (cov y x 0 u).card) *
    (h - (cov y x 1 u).card)

theorem surv_eq (x y : ℕ → Slot h) (u : ℕ) : surv x y u 0 =
    (leftN x y u : ℝ) / (h : ℝ) ^ 4 * Real.exp (-((both x y u : ℝ) / h)) := by
  have hr : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  unfold surv left leftN
  simp only [mul_zero, add_zero]
  congr 1
  push_cast [Nat.cast_sub (card_cov_le _ _ _ _)]
  field_simp

omit [NeZero h] in
theorem leftN_anti (x y : ℕ → Slot h) {u v : ℕ} (huv : u ≤ v) (h0 : leftN x y u = 0) :
    leftN x y v = 0 := by
  have hc : ∀ (x y : ℕ → Slot h) (b : Fin 2), (cov x y b u).card ≤ (cov x y b v).card := by
    intro x y b
    refine Finset.card_le_card fun g hg => ?_
    obtain ⟨w, hw, h1⟩ := mem_cov.mp hg
    exact mem_cov.mpr ⟨w, by omega, h1⟩
  refine Nat.le_zero.mp (h0 ▸ ?_)
  unfold leftN
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le_sub_left (hc _ _ _) _)
    (Nat.sub_le_sub_left (hc _ _ _) _)) (Nat.sub_le_sub_left (hc _ _ _) _))
    (Nat.sub_le_sub_left (hc _ _ _) _)

/-- The limiting cost from slot `u` on, with a new period of cost `t`. -/
noncomputable def restCost (x y : ℕ → Slot h) (T : ℕ) (t : ℝ) (u : ℕ) : ℝ :=
  ∑ v ∈ Finset.Ico u T, slotCost x y v + t * surv x y T 0

theorem restCost_zero (x y : ℕ → Slot h) (T : ℕ) (t : ℝ) {u : ℕ} (hu : u ≤ T)
    (h0 : leftN x y u = 0) : restCost x y T t u = 0 := by
  have hs : ∀ v, u ≤ v → surv x y v 0 = 0 := fun v hv => by
    rw [surv_eq, leftN_anti x y hv h0]; simp
  unfold restCost
  rw [hs T hu, mul_zero, add_zero]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hv := (Finset.mem_Ico.mp hv).1
  unfold slotCost
  rw [hs v hv, hs (v + 1) (by omega)]
  simp

/-- What the constants of a check have to satisfy. -/
structure Scale.Valid (P : Scale) (h : ℕ) (t : ℝ) : Prop where
  /-- the scale is positive -/
  pos : 0 < P.S
  /-- the factor of a joint tour -/
  qn : Real.exp (-(1 / (h : ℝ))) * P.S ≤ P.qn
  /-- the time of a joint tour -/
  jn : 2 * h * (1 - Real.exp (-(1 / (h : ℝ)))) * P.S ≤ P.jn
  /-- the cost of a new period -/
  K : 2 * h * t * P.S ≤ P.K

/-- The unit of the evaluator. -/
noncomputable def unit (P : Scale) (h : ℕ) : ℝ := 2 * h * (h : ℝ) ^ 4 * (P.S : ℝ) ^ 2

/-- One slot without a joint tour, in the units of the evaluator. -/
theorem step_single {P : Scale} {x y : ℕ → Slot h} {T : ℕ} {t : ℝ} {u : ℕ} (hu : u < T)
    (hb : ¬ Both x y u) {M M' q acc res : ℕ} (hM : M = leftN x y u) (hM' : M' = leftN x y (u + 1))
    (hq : P.S * Real.exp (-((both x y u : ℝ) / h)) ≤ q)
    (H : ((acc + (M + M') * (q * P.S) : ℕ) : ℝ) + unit P h * restCost x y T t (u + 1) ≤ res) :
    (acc : ℝ) + unit P h * restCost x y T t u ≤ res := by
  have hr : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
  refine le_trans ?_ H
  have e1 : restCost x y T t u = slotCost x y u + restCost x y T t (u + 1) := by
    unfold restCost; rw [Finset.sum_eq_sum_Ico_succ_bot hu]; ring
  have e2 : both x y (u + 1) = both x y u := by rw [both, ite_eq_right hb, add_zero]
  have e3 : unit P h * slotCost x y u =
      ((M : ℝ) + M') * (P.S * Real.exp (-((both x y u : ℝ) / h)) * P.S) := by
    unfold slotCost unit
    rw [ite_eq_right hb, surv_eq, surv_eq, e2, ← hM, ← hM']
    field_simp
  rw [e1, mul_add, e3]
  have h1 : ((M : ℝ) + M') * (P.S * Real.exp (-((both x y u : ℝ) / h)) * P.S) ≤
      ((M : ℝ) + M') * (q * P.S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)) (by positivity)
  push_cast
  linarith

/-- One slot of joint tours. -/
theorem step_joint {P : Scale} {x y : ℕ → Slot h} {T : ℕ} {t : ℝ} (hP : P.Valid h t) {u : ℕ}
    (hu : u < T) (hb : Both x y u) {M q acc res : ℕ} (hM : M = leftN x y u)
    (hq : P.S * Real.exp (-((both x y u : ℝ) / h)) ≤ q)
    (H : ((acc + M * (q * P.jn) : ℕ) : ℝ) + unit P h * restCost x y T t (u + 1) ≤ res) :
    (acc : ℝ) + unit P h * restCost x y T t u ≤ res := by
  have hr : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
  refine le_trans ?_ H
  have e1 : restCost x y T t u = slotCost x y u + restCost x y T t (u + 1) := by
    unfold restCost; rw [Finset.sum_eq_sum_Ico_succ_bot hu]; ring
  have e3 : unit P h * slotCost x y u =
      (M : ℝ) * ((P.S * Real.exp (-((both x y u : ℝ) / h))) *
        (2 * h * (1 - Real.exp (-(1 / (h : ℝ)))) * P.S)) := by
    unfold slotCost unit
    rw [ite_eq_left hb, surv_eq, ← hM]
    field_simp
  have h2 : 0 ≤ 1 - Real.exp (-(1 / (h : ℝ))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  rw [e1, mul_add, e3]
  have h1 : (M : ℝ) * ((P.S * Real.exp (-((both x y u : ℝ) / h))) *
        (2 * h * (1 - Real.exp (-(1 / (h : ℝ)))) * P.S)) ≤ (M : ℝ) * (q * P.jn) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hq hP.jn (by positivity) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  push_cast
  linarith

omit [NeZero h] in
theorem next_q {P : Scale} {t : ℝ} (hP : P.Valid h t) {j q : ℕ}
    (hq : P.S * Real.exp (-((j : ℝ) / h)) ≤ q) :
    P.S * Real.exp (-(((j + 1 : ℕ) : ℝ) / h)) ≤ ((q * P.qn / P.S + 1 : ℕ) : ℝ) := by
  have s0 : (0 : ℝ) < P.S := by exact_mod_cast hP.pos
  have h1 : (q * P.qn : ℕ) < (q * P.qn / P.S + 1) * P.S := by
    have := Nat.lt_mul_div_succ (q * P.qn) hP.pos
    rw [Nat.mul_comm _ P.S]; exact this
  have h2 : ((q : ℝ) * P.qn) ≤ ((q * P.qn / P.S + 1 : ℕ) : ℝ) * P.S := by exact_mod_cast h1.le
  have h3 := mul_le_mul hq hP.qn (by positivity) (Nat.cast_nonneg _)
  have e : Real.exp (-(((j + 1 : ℕ) : ℝ) / h)) =
      Real.exp (-((j : ℝ) / h)) * Real.exp (-(1 / (h : ℝ))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]
  refine le_of_mul_le_mul_right ?_ s0
  calc _ = (P.S * Real.exp (-((j : ℝ) / h))) * (Real.exp (-(1 / (h : ℝ))) * P.S) := by ring
    _ ≤ _ := h3
    _ ≤ _ := h2

omit [NeZero h] in
theorem cov_succ_hit {x y : ℕ → Slot h} {b : Fin 2} {u : ℕ} {g : Fin h} (h1 : x u = .inr g)
    (h2 : y u = .inl b) : cov x y b (u + 1) = insert g (cov x y b u) := by
  ext g'
  rw [mem_cov_succ, Finset.mem_insert, h1, h2]
  simp only [Sum.inr.injEq, and_true]
  rw [eq_comm (a := g), or_comm]

omit [NeZero h] in
theorem cov_succ_of_left {x y : ℕ → Slot h} {u : ℕ} {a : Fin 2} (h1 : x u = .inl a) (b : Fin 2) :
    cov x y b (u + 1) = cov x y b u := by
  ext g; rw [mem_cov_succ, h1]; simp

omit [NeZero h] in
theorem cov_succ_of_right {x y : ℕ → Slot h} {u : ℕ} {b : Fin 2} (h1 : y u ≠ .inl b) :
    cov x y b (u + 1) = cov x y b u := by
  ext g; rw [mem_cov_succ]; simp [h1]

/-- **The evaluator is an upper bound**: started in slot `u` with the correct state, it returns at
least the limiting cost of the remaining slots. -/
theorem le_pairValue {P : Scale} {t : ℝ} (hP : P.Valid h t) (h64 : h ≤ 64) {x y : ℕ → Slot h}
    {T : ℕ} : ∀ (xs ys : List ℕ) (u m r0 r1 r2 r3 M q acc : ℕ), xs.length = ys.length →
      u + xs.length = T → (∀ v, x (u + v) = slotOf h (xs.getD v 0)) →
      (∀ v, y (u + v) = slotOf h (ys.getD v 0)) → (∀ c ∈ xs, c < h + 2) → (∀ c ∈ ys, c < h + 2) →
      Rem m 0 r0 (cov x y 0 u) → Rem m 64 r1 (cov x y 1 u) → Rem m 128 r2 (cov y x 0 u) →
      Rem m 192 r3 (cov y x 1 u) → M = r0 * r1 * r2 * r3 →
      P.S * Real.exp (-((both x y u : ℝ) / h)) ≤ q →
      (acc : ℝ) + unit P h * restCost x y T t u ≤ pairValue P xs ys m r0 r1 r2 r3 M q acc := by
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  intro xs
  induction xs with
  | nil =>
    intro ys u m r0 r1 r2 r3 M q acc hl hT hx hy hcx hcy H0 H1 H2 H3 hM hq
    have hu : u = T := by simpa using hT
    subst hu
    have hM' : M = leftN x y u := by rw [hM, H0.1, H1.1, H2.1, H3.1]; rfl
    simp only [pairValue]
    unfold restCost
    rw [Finset.Ico_self, Finset.sum_empty, zero_add, surv_eq, ← hM']
    have e : unit P h * (t * ((M : ℝ) / (h : ℝ) ^ 4 * Real.exp (-((both x y u : ℝ) / h)))) =
        (2 * h * t * P.S) * (M * (P.S * Real.exp (-((both x y u : ℝ) / h)))) := by
      unfold unit; field_simp
    rw [e]
    push_cast
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hP.K (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  | cons a xs ih =>
    intro ys u m r0 r1 r2 r3 M q acc hl hT hx hy hcx hcy H0 H1 H2 H3 hM hq
    rcases ys with _ | ⟨b, ys⟩
    · simp at hl
    have hu : u < T := by rw [← hT]; simp
    have hM' : M = leftN x y u := by rw [hM, H0.1, H1.1, H2.1, H3.1]; rfl
    have hl' : xs.length = ys.length := by simpa using hl
    have hT' : (u + 1) + xs.length = T := by rw [← hT, List.length_cons]; omega
    have hx' : ∀ v, x (u + 1 + v) = slotOf h (xs.getD v 0) := fun v => by
      rw [show u + 1 + v = u + (v + 1) by omega, hx]; simp
    have hy' : ∀ v, y (u + 1 + v) = slotOf h (ys.getD v 0) := fun v => by
      rw [show u + 1 + v = u + (v + 1) by omega, hy]; simp
    have hx0 : x u = slotOf h a := by simpa using hx 0
    have hy0 : y u = slotOf h b := by simpa using hy 0
    have hcx' : ∀ c ∈ xs, c < h + 2 := fun c hc => hcx c (List.mem_cons_of_mem _ hc)
    have hcy' : ∀ c ∈ ys, c < h + 2 := fun c hc => hcy c (List.mem_cons_of_mem _ hc)
    have ha := hcx a List.mem_cons_self
    have hb := hcy b List.mem_cons_self
    rcases M with _ | M
    · rw [restCost_zero x y T t hu.le hM'.symm]
      simp [pairValue]
    -- no set changes
    have same : ∀ {q' acc' : ℕ}, cov x y 0 (u + 1) = cov x y 0 u → cov x y 1 (u + 1) = cov x y 1 u →
        cov y x 0 (u + 1) = cov y x 0 u → cov y x 1 (u + 1) = cov y x 1 u →
        P.S * Real.exp (-((both x y (u + 1) : ℝ) / h)) ≤ q' →
        (acc' : ℝ) + unit P h * restCost x y T t (u + 1) ≤
          pairValue P xs ys m r0 r1 r2 r3 (M + 1) q' acc' := by
      intro q' acc' c0 c1 c2 c3 hq'
      exact ih ys (u + 1) m r0 r1 r2 r3 (M + 1) q' acc' hl' hT' hx' hy' hcx' hcy' (c0 ▸ H0) (c1 ▸ H1)
        (c2 ▸ H2) (c3 ▸ H3) hM hq'
    have sameN : cov x y 0 (u + 1) = cov x y 0 u → cov x y 1 (u + 1) = cov x y 1 u →
        cov y x 0 (u + 1) = cov y x 0 u → cov y x 1 (u + 1) = cov y x 1 u →
        M + 1 = leftN x y (u + 1) := by
      intro c0 c1 c2 c3
      rw [hM']; unfold leftN; rw [c0, c1, c2, c3]
    -- a slot in which both wait, or a group is toured again
    have idle : ¬ Both x y u → cov x y 0 (u + 1) = cov x y 0 u → cov x y 1 (u + 1) = cov x y 1 u →
        cov y x 0 (u + 1) = cov y x 0 u → cov y x 1 (u + 1) = cov y x 1 u →
        (acc : ℝ) + unit P h * restCost x y T t u ≤
          pairValue P xs ys m r0 r1 r2 r3 (M + 1) q (acc + 2 * (M + 1) * (q * P.S)) := by
      intro hnb c0 c1 c2 c3
      have e2 : both x y (u + 1) = both x y u := by rw [both, ite_eq_right hnb, add_zero]
      refine step_single hu hnb hM' (sameN c0 c1 c2 c3) hq ?_
      rw [← two_mul]
      exact same c0 c1 c2 c3 (by rw [e2]; exact hq)
    rcases a with _ | _ | a <;> rcases b with _ | _ | b
    · have hx1 : x u = .inl 0 := hx0
      have hy1 : y u = .inl 0 := hy0
      exact idle (fun hB => by have := hB.1; rw [hx1] at this; cases this)
        (cov_succ_of_left hx1 0) (cov_succ_of_left hx1 1) (cov_succ_of_left hy1 0)
        (cov_succ_of_left hy1 1)
    · have hx1 : x u = .inl 0 := hx0
      have hy1 : y u = .inl 1 := hy0
      exact idle (fun hB => by have := hB.1; rw [hx1] at this; cases this)
        (cov_succ_of_left hx1 0) (cov_succ_of_left hx1 1) (cov_succ_of_left hy1 0)
        (cov_succ_of_left hy1 1)
    · have hy1 : y u = .inr (Fin.ofNat h b) := hy0
      have hx1 : x u = .inl 0 := hx0
      have hv : ((Fin.ofNat h b : Fin h) : ℕ) = b := Nat.mod_eq_of_lt (by omega)
      have hnb : ¬ Both x y u := fun hB => by
        have := hB.1; rw [hx1] at this; cases this
      have w0 := cov_succ_of_left (y := y) hx1 0
      have w1 := cov_succ_of_left (y := y) hx1 1
      have wo : cov y x 1 (u + 1) = cov y x 1 u :=
        cov_succ_of_right (by rw [hx1]; simp)
      have wh := cov_succ_hit hy1 hx1
      have hbit : m.testBit (128 + b) = decide (Fin.ofNat h b ∉ cov y x 0 u) := by
        have := H2.2 (Fin.ofNat h b); rwa [hv] at this
      simp only [pairValue, land_shift]
      by_cases hg : Fin.ofNat h b ∈ cov y x 0 u
      · have hbit : m.testBit (128 + b) = false := by rw [hbit]; simpa using hg
        rw [Finset.insert_eq_of_mem hg] at wh
        rw [hbit]
        exact idle hnb w0 w1 wh wo
      · have hbit : m.testBit (128 + b) = true := by rw [hbit]; simpa using hg
        rw [hbit]
        have N0 : Rem (Nat.xor m (Nat.pow 2 (128 + b))) 0 r0 (cov x y 0 (u + 1)) := by
          rw [w0]; exact H0.other fun g' => by have := g'.2; omega
        have N1 : Rem (Nat.xor m (Nat.pow 2 (128 + b))) 64 r1 (cov x y 1 (u + 1)) := by
          rw [w1]; exact H1.other fun g' => by have := g'.2; omega
        have N2 : Rem (Nat.xor m (Nat.pow 2 (128 + b))) 128 (r2 - 1) (cov y x 0 (u + 1)) := by
          have := H2.hit hg; rw [hv] at this; rw [wh]; exact this
        have N3 : Rem (Nat.xor m (Nat.pow 2 (128 + b))) 192 r3 (cov y x 1 (u + 1)) := by
          rw [wo]; exact H3.other fun g' => by have := g'.2; omega
        have e2 : both x y (u + 1) = both x y u := by rw [both, ite_eq_right hnb, add_zero]
        refine step_single hu hnb hM' (M' := r0 * r1 * (r2 - 1) * r3)
          (by rw [N0.1, N1.1, N2.1, N3.1]; rfl) hq ?_
        exact ih ys (u + 1) _ _ _ _ _ _ q _ hl' hT' hx' hy' hcx' hcy' N0 N1 N2 N3 rfl
          (by rw [e2]; exact hq)
    · have hx1 : x u = .inl 1 := hx0
      have hy1 : y u = .inl 0 := hy0
      exact idle (fun hB => by have := hB.1; rw [hx1] at this; cases this)
        (cov_succ_of_left hx1 0) (cov_succ_of_left hx1 1) (cov_succ_of_left hy1 0)
        (cov_succ_of_left hy1 1)
    · have hx1 : x u = .inl 1 := hx0
      have hy1 : y u = .inl 1 := hy0
      exact idle (fun hB => by have := hB.1; rw [hx1] at this; cases this)
        (cov_succ_of_left hx1 0) (cov_succ_of_left hx1 1) (cov_succ_of_left hy1 0)
        (cov_succ_of_left hy1 1)
    · have hy1 : y u = .inr (Fin.ofNat h b) := hy0
      have hx1 : x u = .inl 1 := hx0
      have hv : ((Fin.ofNat h b : Fin h) : ℕ) = b := Nat.mod_eq_of_lt (by omega)
      have hnb : ¬ Both x y u := fun hB => by
        have := hB.1; rw [hx1] at this; cases this
      have w0 := cov_succ_of_left (y := y) hx1 0
      have w1 := cov_succ_of_left (y := y) hx1 1
      have wo : cov y x 0 (u + 1) = cov y x 0 u :=
        cov_succ_of_right (by rw [hx1]; simp)
      have wh := cov_succ_hit hy1 hx1
      have hbit : m.testBit (192 + b) = decide (Fin.ofNat h b ∉ cov y x 1 u) := by
        have := H3.2 (Fin.ofNat h b); rwa [hv] at this
      simp only [pairValue, land_shift]
      by_cases hg : Fin.ofNat h b ∈ cov y x 1 u
      · have hbit : m.testBit (192 + b) = false := by rw [hbit]; simpa using hg
        rw [Finset.insert_eq_of_mem hg] at wh
        rw [hbit]
        exact idle hnb w0 w1 wo wh
      · have hbit : m.testBit (192 + b) = true := by rw [hbit]; simpa using hg
        rw [hbit]
        have N0 : Rem (Nat.xor m (Nat.pow 2 (192 + b))) 0 r0 (cov x y 0 (u + 1)) := by
          rw [w0]; exact H0.other fun g' => by have := g'.2; omega
        have N1 : Rem (Nat.xor m (Nat.pow 2 (192 + b))) 64 r1 (cov x y 1 (u + 1)) := by
          rw [w1]; exact H1.other fun g' => by have := g'.2; omega
        have N2 : Rem (Nat.xor m (Nat.pow 2 (192 + b))) 128 r2 (cov y x 0 (u + 1)) := by
          rw [wo]; exact H2.other fun g' => by have := g'.2; omega
        have N3 : Rem (Nat.xor m (Nat.pow 2 (192 + b))) 192 (r3 - 1) (cov y x 1 (u + 1)) := by
          have := H3.hit hg; rw [hv] at this; rw [wh]; exact this
        have e2 : both x y (u + 1) = both x y u := by rw [both, ite_eq_right hnb, add_zero]
        refine step_single hu hnb hM' (M' := r0 * r1 * r2 * (r3 - 1))
          (by rw [N0.1, N1.1, N2.1, N3.1]; rfl) hq ?_
        exact ih ys (u + 1) _ _ _ _ _ _ q _ hl' hT' hx' hy' hcx' hcy' N0 N1 N2 N3 rfl
          (by rw [e2]; exact hq)
    · have hx1 : x u = .inr (Fin.ofNat h a) := hx0
      have hy1 : y u = .inl 0 := hy0
      have hv : ((Fin.ofNat h a : Fin h) : ℕ) = a := Nat.mod_eq_of_lt (by omega)
      have hnb : ¬ Both x y u := fun hB => by
        have := hB.2; rw [hy1] at this; cases this
      have w0 := cov_succ_of_left (y := x) hy1 0
      have w1 := cov_succ_of_left (y := x) hy1 1
      have wo : cov x y 1 (u + 1) = cov x y 1 u :=
        cov_succ_of_right (by rw [hy1]; simp)
      have wh := cov_succ_hit hx1 hy1
      have hbit : m.testBit (0 + a) = decide (Fin.ofNat h a ∉ cov x y 0 u) := by
        have := H0.2 (Fin.ofNat h a); rwa [hv] at this
      simp only [pairValue, land_shift]
      by_cases hg : Fin.ofNat h a ∈ cov x y 0 u
      · have hbit : m.testBit (0 + a) = false := by rw [hbit]; simpa using hg
        rw [Finset.insert_eq_of_mem hg] at wh
        rw [hbit]
        exact idle hnb wh wo w0 w1
      · have hbit : m.testBit (0 + a) = true := by rw [hbit]; simpa using hg
        rw [hbit]
        have N0 : Rem (Nat.xor m (Nat.pow 2 (0 + a))) 0 (r0 - 1) (cov x y 0 (u + 1)) := by
          have := H0.hit hg; rw [hv] at this; rw [wh]; exact this
        have N1 : Rem (Nat.xor m (Nat.pow 2 (0 + a))) 64 r1 (cov x y 1 (u + 1)) := by
          rw [wo]; exact H1.other fun g' => by have := g'.2; omega
        have N2 : Rem (Nat.xor m (Nat.pow 2 (0 + a))) 128 r2 (cov y x 0 (u + 1)) := by
          rw [w0]; exact H2.other fun g' => by have := g'.2; omega
        have N3 : Rem (Nat.xor m (Nat.pow 2 (0 + a))) 192 r3 (cov y x 1 (u + 1)) := by
          rw [w1]; exact H3.other fun g' => by have := g'.2; omega
        have e2 : both x y (u + 1) = both x y u := by rw [both, ite_eq_right hnb, add_zero]
        refine step_single hu hnb hM' (M' := (r0 - 1) * r1 * r2 * r3)
          (by rw [N0.1, N1.1, N2.1, N3.1]; rfl) hq ?_
        exact ih ys (u + 1) _ _ _ _ _ _ q _ hl' hT' hx' hy' hcx' hcy' N0 N1 N2 N3 rfl
          (by rw [e2]; exact hq)
    · have hx1 : x u = .inr (Fin.ofNat h a) := hx0
      have hy1 : y u = .inl 1 := hy0
      have hv : ((Fin.ofNat h a : Fin h) : ℕ) = a := Nat.mod_eq_of_lt (by omega)
      have hnb : ¬ Both x y u := fun hB => by
        have := hB.2; rw [hy1] at this; cases this
      have w0 := cov_succ_of_left (y := x) hy1 0
      have w1 := cov_succ_of_left (y := x) hy1 1
      have wo : cov x y 0 (u + 1) = cov x y 0 u :=
        cov_succ_of_right (by rw [hy1]; simp)
      have wh := cov_succ_hit hx1 hy1
      have hbit : m.testBit (64 + a) = decide (Fin.ofNat h a ∉ cov x y 1 u) := by
        have := H1.2 (Fin.ofNat h a); rwa [hv] at this
      simp only [pairValue, land_shift]
      by_cases hg : Fin.ofNat h a ∈ cov x y 1 u
      · have hbit : m.testBit (64 + a) = false := by rw [hbit]; simpa using hg
        rw [Finset.insert_eq_of_mem hg] at wh
        rw [hbit]
        exact idle hnb wo wh w0 w1
      · have hbit : m.testBit (64 + a) = true := by rw [hbit]; simpa using hg
        rw [hbit]
        have N0 : Rem (Nat.xor m (Nat.pow 2 (64 + a))) 0 r0 (cov x y 0 (u + 1)) := by
          rw [wo]; exact H0.other fun g' => by have := g'.2; omega
        have N1 : Rem (Nat.xor m (Nat.pow 2 (64 + a))) 64 (r1 - 1) (cov x y 1 (u + 1)) := by
          have := H1.hit hg; rw [hv] at this; rw [wh]; exact this
        have N2 : Rem (Nat.xor m (Nat.pow 2 (64 + a))) 128 r2 (cov y x 0 (u + 1)) := by
          rw [w0]; exact H2.other fun g' => by have := g'.2; omega
        have N3 : Rem (Nat.xor m (Nat.pow 2 (64 + a))) 192 r3 (cov y x 1 (u + 1)) := by
          rw [w1]; exact H3.other fun g' => by have := g'.2; omega
        have e2 : both x y (u + 1) = both x y u := by rw [both, ite_eq_right hnb, add_zero]
        refine step_single hu hnb hM' (M' := r0 * (r1 - 1) * r2 * r3)
          (by rw [N0.1, N1.1, N2.1, N3.1]; rfl) hq ?_
        exact ih ys (u + 1) _ _ _ _ _ _ q _ hl' hT' hx' hy' hcx' hcy' N0 N1 N2 N3 rfl
          (by rw [e2]; exact hq)
    · have hx1 : x u = .inr (Fin.ofNat h a) := hx0
      have hy1 : y u = .inr (Fin.ofNat h b) := hy0
      have hB : Both x y u := ⟨by rw [hx1]; rfl, by rw [hy1]; rfl⟩
      have e2 : both x y (u + 1) = both x y u + 1 := by rw [both, ite_eq_left hB]
      refine step_joint hP hu hB hM' hq ?_
      refine same (cov_succ_of_right (by rw [hy1]; simp)) (cov_succ_of_right (by rw [hy1]; simp))
        (cov_succ_of_right (by rw [hx1]; simp)) (cov_succ_of_right (by rw [hx1]; simp)) ?_
      rw [e2]
      exact next_q hP hq

omit [NeZero h] in
theorem restCost_start (x y : ℕ → Slot h) (T : ℕ) (t : ℝ) :
    restCost x y T t 0 = wordCost x y T t := by
  unfold restCost wordCost; rw [Finset.range_eq_Ico]

/-- The whole word. -/
theorem wordCost_le {P : Scale} {t : ℝ} (hP : P.Valid h t) (h64 : h ≤ 64) {T m : ℕ}
    (hm : ∀ g : Fin h, m.testBit (0 + g) = true ∧ m.testBit (64 + g) = true ∧
      m.testBit (128 + g) = true ∧ m.testBit (192 + g) = true)
    {xs ys : List ℕ} (hxs : xs.length = T) (hys : ys.length = T) (hcx : ∀ c ∈ xs, c < h + 2)
    (hcy : ∀ c ∈ ys, c < h + 2) :
    unit P h * wordCost (wordOf h xs) (wordOf h ys) T t ≤
      pairValue P xs ys m h h h h (h * h * h * h) P.S 0 := by
  have H := le_pairValue hP h64 (x := wordOf h xs) (y := wordOf h ys) (T := T) xs ys 0 m h h h h
    (h * h * h * h) P.S 0 (hxs.trans hys.symm) (by omega) (fun v => by rw [Nat.zero_add]; rfl)
    (fun v => by rw [Nat.zero_add]; rfl) hcx hcy
    ⟨by rw [cov_zero]; simp, fun g => by rw [cov_zero, (hm g).1]; simp⟩
    ⟨by rw [cov_zero]; simp, fun g => by rw [cov_zero, (hm g).2.1]; simp⟩
    ⟨by rw [cov_zero]; simp, fun g => by rw [cov_zero, (hm g).2.2.1]; simp⟩
    ⟨by rw [cov_zero]; simp, fun g => by rw [cov_zero, (hm g).2.2.2]; simp⟩ rfl (by simp [both])
  rw [restCost_start] at H
  simpa using H

omit [NeZero h] in
theorem both_comm (x y : ℕ → Slot h) (u : ℕ) : both x y u = both y x u := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [both, ih, Both, and_comm]

theorem wordCost_comm (x y : ℕ → Slot h) (T : ℕ) (t : ℝ) : wordCost x y T t = wordCost y x T t := by
  have h1 : ∀ u, surv x y u 0 = surv y x u 0 := fun u => by
    rw [surv_eq, surv_eq, both_comm x y]
    congr 2
    unfold leftN
    push_cast; ring
  unfold wordCost
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold slotCost
  simp only [h1, Both, and_comm]

omit [NeZero h] in
theorem le_rowValue {P : Scale} {m : ℕ} {F : List ℕ → List ℕ → ℝ} {c : ℝ} (x : List ℕ) :
    ∀ (l : List (ℕ × List ℕ)) (acc : ℕ),
      (∀ b ∈ l, c * F x b.2 ≤ pairValue P x b.2 m h h h h (h * h * h * h) P.S 0) →
      (acc : ℝ) + c * (l.map fun b => (b.1 : ℝ) * F x b.2).sum ≤ rowValue P m h x l acc := by
  intro l
  induction l with
  | nil => intro acc _; simp [rowValue]
  | cons b l ih =>
    intro acc H
    obtain ⟨v, y⟩ := b
    have h1 := ih (acc + v * pairValue P x y m h h h h (h * h * h * h) P.S 0)
      fun b hb => H b (List.mem_cons_of_mem _ hb)
    have h2 := mul_le_mul_of_nonneg_left (H (v, y) List.mem_cons_self) (Nat.cast_nonneg (α := ℝ) v)
    simp only [rowValue]
    refine le_trans ?_ h1
    rw [List.map_cons, List.sum_cons]
    push_cast
    simp only at h2
    nlinarith

/-- The double sum over a law. -/
noncomputable def lawSum (F : List ℕ → List ℕ → ℝ) (l : List (ℕ × List ℕ)) : ℝ :=
  (l.map fun a => (l.map fun b => (a.1 : ℝ) * b.1 * F a.2 b.2).sum).sum

theorem lawSum_cons {F : List ℕ → List ℕ → ℝ} (hF : ∀ x y, F x y = F y x) (a : ℕ × List ℕ)
    (l : List (ℕ × List ℕ)) : lawSum F (a :: l) = (a.1 : ℝ) * a.1 * F a.2 a.2 +
      2 * (a.1 * (l.map fun b => (b.1 : ℝ) * F a.2 b.2).sum) + lawSum F l := by
  unfold lawSum
  have e1 : (l.map fun b => (a.1 : ℝ) * b.1 * F a.2 b.2).sum =
      a.1 * (l.map fun b => (b.1 : ℝ) * F a.2 b.2).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun b _ => by ring
  have e2 : (l.map fun b => (b.1 : ℝ) * a.1 * F b.2 a.2).sum =
      a.1 * (l.map fun b => (b.1 : ℝ) * F a.2 b.2).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun b _ => by rw [hF b.2 a.2]; ring
  simp only [List.map_cons, List.sum_cons, List.sum_map_add]
  rw [e1, e2]
  ring

omit [NeZero h] in
theorem le_lawValue {P : Scale} {m : ℕ} {F : List ℕ → List ℕ → ℝ} {c : ℝ}
    (hF : ∀ x y, F x y = F y x) : ∀ (l : List (ℕ × List ℕ)) (acc : ℕ),
      (∀ a ∈ l, ∀ b ∈ l, c * F a.2 b.2 ≤
        pairValue P a.2 b.2 m h h h h (h * h * h * h) P.S 0) →
      (acc : ℝ) + c * lawSum F l ≤ lawValue P m h l acc := by
  intro l
  induction l with
  | nil => intro acc _; simp [lawValue, lawSum]
  | cons a l ih =>
    intro acc H
    obtain ⟨w, x⟩ := a
    have h1 := ih (acc + w * (w * pairValue P x x m h h h h (h * h * h * h) P.S 0 +
      2 * rowValue P m h x l 0)) fun a ha b hb =>
        H a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have h2 := H (w, x) List.mem_cons_self (w, x) List.mem_cons_self
    have h3 := le_rowValue (P := P) (m := m) (F := F) (c := c) x l 0 fun b hb =>
      H (w, x) List.mem_cons_self b (List.mem_cons_of_mem _ hb)
    have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    simp only [lawValue]
    refine le_trans ?_ h1
    rw [lawSum_cons hF]
    simp only at h2 ⊢
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg w0 w0)
    have h5 := mul_le_mul_of_nonneg_left h3 w0
    push_cast at h5 ⊢
    nlinarith

/-- **From the integer check to strategies.** -/
theorem eventually_of_check {P : Scale} {t : ℝ} (ht : 0 ≤ t) (hP : P.Valid h t) (h64 : h ≤ 64)
    {T m W B : ℕ} (hT : 0 < T) (hW : 0 < W) (hm : ∀ g : Fin h, m.testBit (0 + g) = true ∧
      m.testBit (64 + g) = true ∧ m.testBit (128 + g) = true ∧ m.testBit (192 + g) = true)
    {l : List (ℕ × List ℕ)} (hwf : wellFormed T (h + 2) W l = true)
    (hchk : Nat.blt (lawValue P m h l 0) B = true) (hB : (B : ℝ) ≤ unit P h * (t * (W : ℝ) ^ 2)) :
    ∀ᶠ k : ℕ in atTop, ∃ σ : Strategy k, expectedTime σ ≤ ENNReal.ofReal (t * ((k : ℝ) + 1)) := by
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hr : (0 : ℝ) < h := by exact_mod_cast hh
  have s0 : (0 : ℝ) < P.S := by exact_mod_cast hP.pos
  have c0 : 0 < unit P h := by unfold unit; positivity
  have W0 : (0 : ℝ) < W := by exact_mod_cast hW
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.blt_eq] at hwf
  obtain ⟨hwf1, hwf2⟩ := hwf
  have hlt : lawValue P m h l 0 < B := by simpa [Nat.blt_eq] using hchk
  let F : List ℕ → List ℕ → ℝ := fun x y => wordCost (wordOf h x) (wordOf h y) T t
  have h1 := le_lawValue (P := P) (m := m) (F := F) (c := unit P h)
    (fun x y => wordCost_comm _ _ _ _) l 0 fun a ha b hb =>
      wordCost_le hP h64 hm (hwf1 a ha).1 (hwf1 b hb).1 (hwf1 a ha).2 (hwf1 b hb).2
  have h2 : lawSum F l < t * (W : ℝ) ^ 2 := by
    have h3 : ((lawValue P m h l 0 : ℕ) : ℝ) < B := by exact_mod_cast hlt
    refine lt_of_mul_lt_mul_left ?_ c0.le
    push_cast at h1
    linarith
  have hsumW : ∑ i : Fin l.length, ((l[i.1]).1 : ℝ) = W := by
    rw [Fin.sum_univ_fun_getElem l fun a => (a.1 : ℝ), ← hwf2]
    clear * -
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.foldr_cons]; push_cast; rfl
  have hsumF : ∑ i : Fin l.length, ∑ j : Fin l.length,
      ((l[i.1]).1 : ℝ) * (l[j.1]).1 * F (l[i.1]).2 (l[j.1]).2 = lawSum F l := by
    unfold lawSum
    rw [← Fin.sum_univ_fun_getElem l fun a => (l.map fun b => (a.1 : ℝ) * b.1 * F a.2 b.2).sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fin.sum_univ_fun_getElem l fun b => ((l[i.1]).1 : ℝ) * b.1 * F (l[i.1]).2 b.2
  refine strategy_of_law hh hT (U := Fin l.length) (w := fun i => ((l[i.1]).1 : ℝ) / W)
    (fun i => by positivity) ?_ (fun i => wordOf h (l[i.1]).2) ht ?_
  · rw [← Finset.sum_div, hsumW, div_self W0.ne']
  · have e : ∑ i : Fin l.length, ∑ j : Fin l.length, ((l[i.1]).1 : ℝ) / W * (((l[j.1]).1 : ℝ) / W) *
        wordCost (wordOf h (l[i.1]).2) (wordOf h (l[j.1]).2) T t = lawSum F l / (W : ℝ) ^ 2 := by
      rw [← hsumF, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F]; field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    exact h2

end Certificate

/-! ### The nine schedules of [Du2026Anderson], Section 3 -/

theorem exp_half_bounds : Real.exp (-(1 / ((2 : ℕ) : ℝ))) * ((2 ^ 60 : ℕ) : ℝ) ≤ 699282240786072832 ∧
    2 * ((2 : ℕ) : ℝ) * (1 - Real.exp (-(1 / ((2 : ℕ) : ℝ)))) * ((2 ^ 60 : ℕ) : ℝ) ≤
      1814557055283096580 := by
  have h := Real.exp_bound (x := -(1 / ((2 : ℕ) : ℝ))) (by rw [abs_neg, abs_of_nonneg] <;> norm_num)
    (n := 20) (by norm_num)
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_neg, abs_of_nonneg (by positivity)] at h1 h2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 ⊢
  constructor <;> linarith

theorem exp_slot_bounds :
    Real.exp (-(1 / ((32 : ℕ) : ℝ))) * ((2 ^ 60 : ℕ) : ℝ) ≤ 1117449839007427529 ∧
    2 * ((32 : ℕ) : ℝ) * (1 - Real.exp (-(1 / ((32 : ℕ) : ℝ)))) * ((2 ^ 60 : ℕ) : ℝ) ≤
      2270186598362844631 := by
  have h := Real.exp_bound (x := -(1 / ((32 : ℕ) : ℝ))) (by rw [abs_neg, abs_of_nonneg] <;> norm_num)
    (n := 14) (by norm_num)
  rw [abs_le] at h
  obtain ⟨h1, h2⟩ := h
  rw [abs_neg, abs_of_nonneg (by positivity)] at h1 h2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 ⊢
  constructor <;> linarith

theorem nineLaw_valid : nineLawScale.Valid 2 0.8287700007147 where
  pos := by simp [nineLawScale]
  qn := by simpa [nineLawScale] using exp_half_bounds.1
  jn := by simpa [nineLawScale] using exp_half_bounds.2
  K := by simp only [nineLawScale]; norm_num

/-- The nine schedules meet in at most `0.8287700007147 n` expected steps for every large `n`. -/
theorem nineLaw_eventually : ∀ᶠ m : ℕ in atTop, ∃ σ : Strategy m,
    expectedTime σ ≤ ENNReal.ofReal (0.8287700007147 * ((m : ℝ) + 1)) := by
  refine eventually_of_check (h := 2) (T := 6) (W := 2000000000) (by norm_num) nineLaw_valid
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) nineLaw_wellFormed nineLaw_check ?_
  unfold unit
  simp only [nineLawScale]
  norm_num

/-- **[Du2026Anderson], Theorem 3.2 (p. 9), upper bound**: the nine schedules of Table 1 give
`lim sup R_n / n ≤ 0.8287700007147`. -/
theorem du2026Anderson_nine_schedules :
    limsup (fun m : ℕ => optimalTime m / ((m + 1 : ℕ) : ℝ≥0∞)) atTop ≤
      ENNReal.ofReal 0.8287700007147 :=
  limsup_le_of_eventually (by norm_num) nineLaw_eventually

/-- The coefficient of Anderson and Weber is above `0.8288849`. -/
theorem lt_awCoeff : 0.8288849 < awCoeff := by
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.exp_one_gt_d9
  have h3 := Real.exp_pos (-1)
  have h4 : Real.exp (-1) < 0.36787944121 := by nlinarith
  have h5 := awCoeff_sq
  have h6 := awCoeff_bounds.1
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ 0.8288849 + awCoeff - Real.exp (-1))]

/-- The nine schedules beat the coefficient `c` of Anderson and Weber by more than `0.000114`. -/
theorem nine_schedules_gap : (0.8287700007147 : ℝ) + 0.000114 < awCoeff :=
  lt_trans (by norm_num) lt_awCoeff

/-! ### The upper end of [Du2026Anderson], Theorem 1.1 -/

theorem partialLaw_valid : partialLawScale.Valid 32 0.828459808205238 where
  pos := by simp [partialLawScale]
  qn := by simpa [partialLawScale] using exp_slot_bounds.1
  jn := by simpa [partialLawScale] using exp_slot_bounds.2
  K := by simp only [partialLawScale]; norm_num

/-- The law `partialLaw` meets in at most `0.828459808205238 n` expected steps for every large
`n`. -/
theorem partialLaw_eventually : ∀ᶠ m : ℕ in atTop, ∃ σ : Strategy m,
    expectedTime σ ≤ ENNReal.ofReal (0.828459808205238 * ((m : ℝ) + 1)) := by
  refine eventually_of_check (h := 32) (T := 192) (W := 10000000) (by norm_num) partialLaw_valid
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) partialLaw_wellFormed
    partialLaw_check ?_
  unfold unit
  simp only [partialLawScale]
  norm_num

/-- **[Du2026Anderson], Theorem 1.1 (p. 3), upper end**: `lim sup R_n / n ≤ 0.828459808205238`. -/
theorem du2026Anderson_upper : Du2026AndersonUpper :=
  limsup_le_of_eventually (by norm_num) partialLaw_eventually

/-- The bound is below the coefficient `c` of Anderson and Weber by more than `0.000425`. -/
theorem upper_gap : (0.828459808205238 : ℝ) + 0.000425 < awCoeff :=
  lt_trans (by norm_num) lt_awCoeff

/-- **The time of the row [Du2026Anderson]**, in the measures of the model: one algorithm with
expected time at most `0.828459808205238 n + O(1)` for every `n`. -/
theorem du2026Anderson_locations_time : ∃ (a : (m : ℕ) → Strategy m) (C : ℝ),
    ∀ w : LocationsWorld, model_locations.timeBounded a w ∧
      model_locations.cost a w ≤ 0.828459808205238 * model_locations.size w + C :=
  algo_of_eventually (by norm_num) partialLaw_eventually

/-- **The survey's row [Du2026Anderson]**, with its bound since 27 Dec 2026: the upper end of Theorem 1.1, by our
own strategy. -/
theorem du2026Anderson_locations_row :
    Claims.symmetric_rendezvous_search.obligation_Du2026Anderson_locations_1
      model_locations model_locations_assumptions := by
  obtain ⟨a, C, h⟩ := du2026Anderson_locations_time
  exact ⟨C, a, trivial, trivial, trivial, ⟨⟨1, one_pos⟩, trivial, trivial⟩, fun w _ _ => h w⟩

end MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsPartialTours
