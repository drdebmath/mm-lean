module

public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.Helpers19
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Shared epoch-boundary arithmetic for the tree epochs

The epoch-boundary facts that `ButterflyEpochs` and `TriangleTreeEpochs` both use, moved here
once (hub task #6498): neither file imports the other. They are not survey rows.

| Source | Lean name | Status |
|---|---|---|
| epoch boundary (no paper statement) | `wStart` | DEFINED |
| epoch boundary (no paper statement) | `wStart_decomp` | PROVED (helper) |
| arithmetic (no paper statement) | `w_lt_pow` | PROVED (helper) |
| register arithmetic (no paper statement) | `w_size_run` | PROVED (helper) |
| epoch marker (no paper statement) | `wMark` | DEFINED |
| register arithmetic (no paper statement) | `w_size_fin` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents

/-- The first round of epoch `j`: each epoch takes `len j` rounds and one verdict round. -/
def wStart (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => wStart len j + len j + 1

/-- Every round `t < wStart len (J + 1)` lies in some epoch `j ≤ J`, at most at its verdict round: `t = wStart len j + s` with `s ≤ len j`. -/
theorem wStart_decomp (len : ℕ → ℕ) (J t : ℕ) (ht : t < wStart len (J + 1)) :
    ∃ j ≤ J, ∃ s ≤ len j, t = wStart len j + s := by
  induction J with
  | zero =>
    have e : wStart len (0 + 1) = 0 + len 0 + 1 := rfl
    have e0 : wStart len 0 = 0 := rfl
    refine ⟨0, le_rfl, t, by omega, by omega⟩
  | succ J ih =>
    by_cases h : t < wStart len (J + 1)
    · obtain ⟨j, hj, s, hs, e⟩ := ih h
      exact ⟨j, by omega, s, hs, e⟩
    · have e : wStart len (J + 1 + 1) = wStart len (J + 1) + len (J + 1) + 1 := rfl
      exact ⟨J + 1, le_rfl, t - wStart len (J + 1), by omega, by omega⟩

/-- Arithmetic helper: `n < 2 ^ n` for every natural `n`. -/
theorem w_lt_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    omega

/-- Register bound for a running light: if `1 ≤ L`, `1 ≤ D`, `j ≤ L + 1`, `s ≤ C * (2 ^ j * j ^ 2) + C`, `e ≤ D` and `Nat.size x ≤ C * (D * (j + L)) + C`, then the register `Nat.pair (Nat.pair j s) (Nat.pair e x)` has size at most `(20 * C + 40) * (D * L) + (20 * C + 40)`. -/
theorem w_size_run (C D L j s e x : ℕ) (hL : 1 ≤ L) (hD : 1 ≤ D) (hj : j ≤ L + 1)
    (hs : s ≤ C * (2 ^ j * j ^ 2) + C) (he : e ≤ D)
    (hx : Nat.size x ≤ C * (D * (j + L)) + C) :
    Nat.size (Nat.pair (Nat.pair j s) (Nat.pair e x)) ≤
      (20 * C + 40) * (D * L) + (20 * C + 40) := by
  obtain ⟨M, hM⟩ : ∃ M, M = C * (D * (2 * L + 1)) := ⟨_, rfl⟩
  have hpow : ∀ m, m ≤ M + 2 * C + D + 3 * L + 6 → 2 ^ m ≤ 2 ^ (M + 2 * C + D + 3 * L + 6) :=
    fun m hm => Nat.pow_le_pow_right (by norm_num) hm
  have a1 : j < 2 ^ (M + 2 * C + D + 3 * L + 6) :=
    lt_of_lt_of_le (w_lt_pow j) (hpow _ (by omega))
  have a2 : s < 2 ^ (M + 2 * C + D + 3 * L + 6) :=
    lt_of_le_of_lt hs (lt_of_lt_of_le (epochTime_lt_two_pow C j) (hpow _ (by omega)))
  have a3 : e < 2 ^ (M + 2 * C + D + 3 * L + 6) :=
    lt_of_le_of_lt he (lt_of_lt_of_le (w_lt_pow D) (hpow _ (by omega)))
  have hjl : C * (D * (j + L)) ≤ M := by
    rw [hM]
    exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl (by omega))
  have a4 : x < 2 ^ (M + 2 * C + D + 3 * L + 6) :=
    lt_of_lt_of_le (Nat.lt_size_self x) (hpow _ (by omega))
  have hsz := Nat.size_le.2 (pair_lt_two_pow (pair_lt_two_pow a1 a2) (pair_lt_two_pow a3 a4))
  have hDX : D ≤ D * L := by simpa using Nat.mul_le_mul (le_refl D) hL
  have hLX : L ≤ D * L := by simpa using Nat.mul_le_mul hD (le_refl L)
  have hYZ : C * D ≤ C * (D * L) := Nat.mul_le_mul le_rfl hDX
  have hM' : M = 2 * (C * (D * L)) + C * D := by
    rw [hM]
    ring
  have hgoal : (20 * C + 40) * (D * L) = 20 * (C * (D * L)) + 40 * (D * L) := by ring
  rw [hgoal]
  omega

/-- The done marker (port `0`; there is a port once the graph has an edge). -/
def wMark (D : ℕ) : Option (Fin D) := if h : 0 < D then some ⟨0, h⟩ else none

/-- Register bound for a final light (shared by both tree epochs): if `1 ≤ L`, `1 ≤ D`, `e ≤ D` and `c ≤ n < 2 ^ (L + 1)`, then `Nat.size (Nat.pair e c) ≤ (20 * C + 40) * (D * L) + (20 * C + 40)`. -/
theorem w_size_fin (C D L e c n : ℕ) (hL : 1 ≤ L) (hD : 1 ≤ D) (he : e ≤ D)
    (hc : c ≤ n) (hn : n < 2 ^ (L + 1)) :
    Nat.size (Nat.pair e c) ≤ (20 * C + 40) * (D * L) + (20 * C + 40) := by
  have hpow : ∀ m, m ≤ D + L + 1 → 2 ^ m ≤ 2 ^ (D + L + 1) :=
    fun m hm => Nat.pow_le_pow_right (by norm_num) hm
  have a1 : e < 2 ^ (D + L + 1) :=
    lt_of_le_of_lt he (lt_of_lt_of_le (w_lt_pow D) (hpow _ (by omega)))
  have a2 : c < 2 ^ (D + L + 1) := lt_of_le_of_lt hc (lt_of_lt_of_le hn (hpow _ (by omega)))
  have hsz : Nat.size (Nat.pair e c) ≤ 2 * (D + L + 1) := Nat.size_le.2 (pair_lt_two_pow a1 a2)
  have hDX : D ≤ D * L := by simpa using Nat.mul_le_mul (le_refl D) hL
  have hLX : L ≤ D * L := by simpa using Nat.mul_le_mul hD (le_refl L)
  have hgoal : (20 * C + 40) * (D * L) = 20 * (C * (D * L)) + 40 * (D * L) := by ring
  rw [hgoal]
  omega

end MobilityMatters.Survey.SubgraphCountingAgents
