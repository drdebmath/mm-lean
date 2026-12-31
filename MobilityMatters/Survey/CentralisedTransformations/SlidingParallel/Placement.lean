module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower
public import MobilityMatters.Survey.CentralisedTransformations.Shared.DupViAdd

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: algebra of placements

Hub task #1719 split (part C). Placements (`Placed`: a quarter turn `rotQ k`, `k < 4`, then a translation) compose and invert.

| Source | Lean name | Status |
| --- | --- | --- |
| [Michail2019Transformation] §2 p. 7 (shapes up to translations and rotations): placements compose | `placed_image` | PROVED |
| same: two placements of one shape are placements of each other | `placed_transport` | PROVED |

Proof: `rotQ k` is additive (`pq_add`), `rotQ a ∘ rotQ b = rotQ (a + b)` (`pq_comp`) and
`rotQ 4 = id` (`pq_four`), so `rotQ k = rotQ (k % 4)` (`pq_mod`). If `S = R_a A + a'` and
`S' = R_b A + b'`, then `S = R_m S' + (a' - R_m b')` with `m = (a + 4 - b) % 4`; and
`R_k (R_a x + a') + v = R_{(k + a) % 4} x + (R_k a' + v)`. Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- `rotQ k` is additive: it commutes with addition of cells, for every `k`. Proved by induction on `k` from additivity of `Problems.rot90`. Used by `placed_transport` and `placed_image`. -/
theorem pq_add (k : ℕ) (x y : Cell) : rotQ k (x + y) = rotQ k x + rotQ k y := by
  exact dup_rotQ_add k x y

/-- Composition of quarter turns adds the exponents: `rotQ a (rotQ b x) = rotQ (a + b) x`. Proved by induction on `a`. Used by `pq_mul4`, `placed_transport` and `placed_image`. -/
theorem pq_comp (a b : ℕ) (x : Cell) : rotQ a (rotQ b x) = rotQ (a + b) x := by
  exact dup_rotQ_comp a b x

/-- Four quarter turns are the identity: `rotQ 4 x = x`. Unfolds to `Problems.rot90` four times and closes by `simp`. Used by `pq_mul4`. -/
theorem pq_four (x : Cell) : rotQ 4 x = x := by
  show Problems.rot90 (Problems.rot90 (Problems.rot90 (Problems.rot90 x))) = x
  simp [Problems.rot90]

/-- Any multiple of four quarter turns is the identity: `rotQ (4 * q) x = x`. Induction on `q` using `pq_comp` and `pq_four`. Used by `pq_mod`. -/
theorem pq_mul4 (q : ℕ) (x : Cell) : rotQ (4 * q) x = x := by
  induction q with
  | zero => rfl
  | succ q ih => rw [show 4 * (q + 1) = 4 + 4 * q by ring, ← pq_comp, ih, pq_four]

/-- `rotQ k` depends only on `k % 4`: `rotQ k x = rotQ (k % 4) x`. Writes `k = k % 4 + 4 * (k / 4)` and applies `pq_comp` and `pq_mul4`. Used by `placed_transport` and `placed_image`. -/
theorem pq_mod (k : ℕ) (x : Cell) : rotQ k x = rotQ (k % 4) x := by
  conv_lhs => rw [← Nat.mod_add_div k 4]
  rw [← pq_comp, pq_mul4]

/-- Two placements of one shape are placements of each other. -/
theorem placed_transport {A S S' : Set Cell} (h : Placed A S) (h' : Placed A S') :
    ∃ k < 4, ∃ v : Cell, S = (fun x => rotQ k x + v) '' S' := by
  obtain ⟨a, ha, a', rfl⟩ := h
  obtain ⟨b, hb, b', rfl⟩ := h'
  refine ⟨(a + 4 - b) % 4, Nat.mod_lt _ (by norm_num), a' - rotQ ((a + 4 - b) % 4) b', ?_⟩
  rw [Set.image_image]
  apply Set.image_congr
  intro x _
  rw [pq_add, pq_comp, pq_mod ((a + 4 - b) % 4 + b),
    show ((a + 4 - b) % 4 + b) % 4 = a by omega]
  abel

/-- A placement of a placed shape is a placed shape. -/
theorem placed_image {F S : Set Cell} (h : Placed F S) (k : ℕ) (v : Cell) :
    Placed F ((fun x => rotQ k x + v) '' S) := by
  obtain ⟨a, ha, a', rfl⟩ := h
  refine ⟨(k + a) % 4, Nat.mod_lt _ (by norm_num), rotQ k a' + v, ?_⟩
  rw [Set.image_image]
  apply Set.image_congr
  intro x _
  rw [pq_add, pq_comp, ← pq_mod]
  abel

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
