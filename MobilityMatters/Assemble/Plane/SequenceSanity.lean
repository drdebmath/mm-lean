module

public import MobilityMatters.Assemble.Plane.Sequence
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Sanity of the sequence measures: the trivial and the repeated set sequence (hub task 92, 2a)

`⟨{p,q},{p}⟩` ([Das2020Luminous] §II-B, a contraction): `q({p,q}) = 2`, `α({p,q}) = 1`,
`α(S) = min_i α(S_i) = μ(S) = 1`; `⟨{p,q},{p},{p,q},{p}⟩` meets the condition on consecutive
patterns (p. 90581) and has `μ(S) = 2` (a repetition).

| source | Lean name | status |
|---|---|---|
| helper: `dirSim r θ b` injective for `r > 0`, `≡` preserves size | `sanity_dirSim_injective`, `sanity_directSim_card` | PROVED |
| §II-B, two points | `symQ_pair`, `alpha_pair` | PROVED |
| p. 90596, measures of the trivial sequence | `alphaS_trivial`, `minAlpha_trivial`, `muS_trivial` | PROVED |
| p. 90581/90596, repeated sequence | `repeated_consecutive`, `muS_repeated` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.Sequence

open MobilityMatters.Plane
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences

/-- The repeated set sequence `⟨{p,q},{p},{p,q},{p}⟩`. -/
noncomputable def repeatedSequence (p q : P) : Fin 4 → Finset P := ![{p, q}, {p}, {p, q}, {p}]

theorem sanity_dirSim_apply_zero (r θ : ℝ) (b x : P) :
    dirSim r θ b x 0 = b 0 + r * (Real.cos θ * x 0 - Real.sin θ * x 1) := by
  simp [dirSim]

theorem sanity_dirSim_apply_one (r θ : ℝ) (b x : P) :
    dirSim r θ b x 1 = b 1 + r * (Real.sin θ * x 0 + Real.cos θ * x 1) := by
  simp [dirSim]

/-- A direct similarity of ratio `r > 0` is injective. -/
theorem sanity_dirSim_injective {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) :
    Function.Injective (dirSim r θ b) := by
  intro x y hxy
  have e0 := congrArg (fun z : P => z 0) hxy
  have e1 := congrArg (fun z : P => z 1) hxy
  simp only [sanity_dirSim_apply_zero, sanity_dirSim_apply_one] at e0 e1
  have A : r * (Real.cos θ * (x 0 - y 0) - Real.sin θ * (x 1 - y 1)) = 0 := by
    linear_combination e0
  have B : r * (Real.sin θ * (x 0 - y 0) + Real.cos θ * (x 1 - y 1)) = 0 := by
    linear_combination e1
  have A' := (mul_eq_zero.mp A).resolve_left hr.ne'
  have B' := (mul_eq_zero.mp B).resolve_left hr.ne'
  have h0 : x 0 = y 0 := by
    linear_combination Real.cos θ * A' + Real.sin θ * B' - (x 0 - y 0) * Real.sin_sq_add_cos_sq θ
  have h1 : x 1 = y 1 := by
    linear_combination -Real.sin θ * A' + Real.cos θ * B' - (x 1 - y 1) * Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A direct similarity preserves the number of points. -/
theorem sanity_directSim_card {V W : Finset P} (hd : DirectSim V W) : W.card = V.card := by
  obtain ⟨r, hr, θ, b, rfl⟩ := hd
  exact Finset.card_image_of_injective _ (sanity_dirSim_injective hr θ b)

theorem sanity_centroid_pair {p q : P} (h : p ≠ q) :
    centroid {p, q} = (2 : ℝ)⁻¹ • (p + q) := by
  unfold centroid
  rw [Finset.card_pair h, Finset.sum_pair h]
  norm_num

theorem sanity_rotAbout_zero (c x : P) : rotAbout c 0 x = x := by
  ext i
  fin_cases i <;> simp [rotAbout]

theorem sanity_rotAbout_pi_left (p q : P) : rotAbout ((2 : ℝ)⁻¹ • (p + q)) Real.pi p = q := by
  ext i
  fin_cases i <;> simp [rotAbout] <;> ring

theorem sanity_rotAbout_pi_right (p q : P) : rotAbout ((2 : ℝ)⁻¹ • (p + q)) Real.pi q = p := by
  ext i
  fin_cases i <;> simp [rotAbout] <;> ring

theorem sanity_angle_two : 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi := by
  push_cast
  ring

theorem symQ_pair {p q : P} (h : p ≠ q) : symQ {p, q} = 2 := by
  have hs : IsRotSym {p, q} 2 := by
    unfold IsRotSym
    rw [sanity_centroid_pair h, sanity_angle_two, Finset.image_insert, Finset.image_singleton,
      sanity_rotAbout_pi_left, sanity_rotAbout_pi_right]
    exact Finset.pair_comm q p
  have hc : centroid {p, q} ∉ ({p, q} : Finset P) := by
    rw [sanity_centroid_pair h]
    intro hm
    apply h
    rcases Finset.mem_insert.mp hm with e | e
    · ext i
      have := congrArg (· i) e
      simp at this
      linarith
    · rw [Finset.mem_singleton] at e
      ext i
      have := congrArg (· i) e
      simp at this
      linarith
  refine le_antisymm ?_ (le_symQ (by norm_num) (Finset.card_pair h).ge hc hs)
  have := symQ_le_card {p, q}
  rwa [Finset.card_pair h] at this

theorem sanity_orbit_pair {p q : P} (h : p ≠ q) {x : P} (hx : x = p ∨ x = q) :
    orbit {p, q} x = {p, q} := by
  unfold orbit
  rw [symQ_pair h, sanity_centroid_pair h, show Finset.range 2 = {0, 1} by decide,
    Finset.image_insert, Finset.image_singleton]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, mul_one, sanity_angle_two,
    sanity_rotAbout_zero]
  rcases hx with rfl | rfl
  · rw [sanity_rotAbout_pi_left]
  · rw [sanity_rotAbout_pi_right, Finset.pair_comm]

theorem alpha_pair {p q : P} (h : p ≠ q) : alpha {p, q} = 1 := by
  unfold alpha
  rw [Finset.image_insert, Finset.image_singleton, sanity_orbit_pair h (Or.inl rfl),
    sanity_orbit_pair h (Or.inr rfl), Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    Finset.card_singleton]

/-- `μ(S)` through the sizes of the sets, when two sets of the same size are equal. -/
theorem sanity_muS_eq_of_card {m : ℕ} (S : Fin m → Finset P) (c : Fin m → ℕ)
    (hc : ∀ i, (S i).card = c i) (hS : ∀ i j, (S i).card = (S j).card → S i = S j) :
    muS S = Finset.univ.sup fun i => (Finset.univ.filter fun j => c j = c i).card := by
  classical
  unfold muS
  congr 1
  funext i
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  rw [← hc, ← hc]
  constructor
  · intro hd
    exact (sanity_directSim_card hd).symm
  · intro hcard
    rw [hS j i hcard]
    exact directSim_refl _

theorem sanity_trivial_card {p q : P} (h : p ≠ q) (i : Fin 2) :
    (trivialSetSequence p q i).card = (![2, 1] : Fin 2 → ℕ) i := by
  fin_cases i <;> simp [trivialSetSequence, Finset.card_pair h]

theorem sanity_repeated_card {p q : P} (h : p ≠ q) (i : Fin 4) :
    (repeatedSequence p q i).card = (![2, 1, 2, 1] : Fin 4 → ℕ) i := by
  fin_cases i <;> simp [repeatedSequence, Finset.card_pair h]

theorem alphaS_trivial {p q : P} (h : p ≠ q) : alphaS (trivialSetSequence p q) = 1 := by
  unfold alphaS
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      fin_cases i <;> simp [trivialSetSequence, alpha_pair h, alpha_singleton]
  · exact le_trans (by simp [trivialSetSequence, alpha_pair h])
      (Finset.le_sup (f := fun i => alpha (trivialSetSequence p q i)) (Finset.mem_univ 0))

theorem minAlpha_trivial {p q : P} (h : p ≠ q) : minAlpha (trivialSetSequence p q) = 1 := by
  unfold minAlpha
  simp only [Nat.ofNat_pos, ↓reduceDIte]
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans
      (by simp [trivialSetSequence, alpha_pair h])
  · exact Finset.le_inf' _ _ fun i _ => by
      fin_cases i <;> simp [trivialSetSequence, alpha_pair h, alpha_singleton]

theorem muS_trivial {p q : P} (h : p ≠ q) : muS (trivialSetSequence p q) = 1 := by
  rw [sanity_muS_eq_of_card _ _ (sanity_trivial_card h)]
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [trivialSetSequence, Finset.card_pair h]

theorem repeated_consecutive {p q : P} (h : p ≠ q) (i : Fin 4) :
    ¬ DirectSim (repeatedSequence p q i)
      (repeatedSequence p q ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by
  intro hd
  have key : ∀ i : Fin 4, (![2, 1, 2, 1] : Fin 4 → ℕ) ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
      ≠ (![2, 1, 2, 1] : Fin 4 → ℕ) i := by decide
  apply key i
  rw [← sanity_repeated_card h, ← sanity_repeated_card h]
  exact sanity_directSim_card hd

theorem muS_repeated {p q : P} (h : p ≠ q) : muS (repeatedSequence p q) = 2 := by
  rw [sanity_muS_eq_of_card _ _ (sanity_repeated_card h)]
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [repeatedSequence, Finset.card_pair h]

end MobilityMatters.Assemble.Plane.Sequence
