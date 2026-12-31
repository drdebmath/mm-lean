module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts

@[expose] public section

/-!
# Verify register bound for nested Nat.pair

[Chand2026Triangle] §IV (PDF page 7, Algorithm 2: the two-round tree communication pattern).
The register of the cast phase carries `Nat.pair tree (Nat.pair t (Nat.pair count (ok, acc)))`:
the build code `tree` (`O(D + log₂ n)` bits by `TriangleVerifyParts.epCode_size_le`), the phase
clock `t ≤ 4 · 2^j + 1`, a count `≤ n` and two boolean fields.  This file bounds the size of that
explicit encoding by `128 · (D · (j + log₂ n)) + 128` bits, independently of the executable proof.
The bound is a property of the encoding (elementary `Nat.pair` arithmetic), not of the paper's
algorithm analysis.

| Source | Lean name | Status |
|---|---|---|
| [Chand2026Triangle] §IV | `cast_register_bound` | PROVED |
| [Chand2026Triangle] §IV | `cast_degree_pos` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastBound

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts

/-- Raising the exponent of a power-of-two bound. -/
theorem castLt_pow_mono {a p q : ℕ} (ha : a < 2 ^ p) (hpq : p ≤ q) : a < 2 ^ q :=
  ha.trans_le (Nat.pow_le_pow_right (by norm_num) hpq)

/-- A boolean, read as `0` or `1`, is below `2 ^ (p + 1)` for every `p`; used for the two flag fields
of the cast register in `cast_register_bound`. -/
theorem castBool_lt (b : Bool) (p : ℕ) : b.toNat < 2 ^ (p + 1) := by
  have h1 : b.toNat < 2 := by cases b <;> simp
  exact castLt_pow_mono (p := 1) (by simpa using h1) (by omega)

/-- Size bound for the cast-phase register: `Nat.pair tree (Nat.pair t (Nat.pair count (ok, acc)))`
has at most `128 * (D * (j + log₂ n)) + 128` bits, given a build code of at most
`16 * (D + log₂ n) + 16` bits, clock `t ≤ 4 * 2 ^ j + 1`, `count ≤ n`, `1 ≤ D` and `2 ≤ n`. Used by
`TriangleVerifyCast` and `ButterflyEpochVerify`. -/
theorem cast_register_bound (j D n t tree count : ℕ) (acc ok : Bool)
    (hD : 1 ≤ D) (hn : 2 ≤ n) (ht : t ≤ 4 * 2 ^ j + 1) (hc : count ≤ n)
    (htree : Nat.size tree ≤ 16 * (D + Nat.log2 n) + 16) :
    Nat.size (Nat.pair tree (Nat.pair t (Nat.pair count (Nat.pair ok.toNat acc.toNat)))) ≤
      128 * (D * (j + Nat.log2 n)) + 128 := by
  set L := Nat.log2 n with hLdef
  set B := D * (j + L) with hB
  have hL : 1 ≤ L := by
    have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    by_contra h
    have hz : Nat.log2 n = 0 := by omega
    simp [hz] at hlt
    omega
  have hjL : j + L ≤ B := by
    have := Nat.mul_le_mul_right (j + L) hD
    simpa [hB] using this
  have hDB : D ≤ B := by
    have := Nat.mul_le_mul_left D (show 1 ≤ j + L by omega)
    simpa [hB] using this
  -- the count field
  have hcnt : count < 2 ^ (B + 1) := by
    have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    exact castLt_pow_mono (lt_of_le_of_lt hc hlt) (by omega)
  -- innermost pair of the two flags
  have h4 : Nat.pair ok.toNat acc.toNat < 2 ^ (2 * (B + 1)) :=
    pair_lt_two_pow (castBool_lt ok B) (castBool_lt acc B)
  have h3 : Nat.pair count (Nat.pair ok.toNat acc.toNat) < 2 ^ (2 * (2 * (B + 1))) :=
    pair_lt_two_pow (castLt_pow_mono hcnt (by omega)) h4
  -- the clock field
  have htlt : t < 2 ^ (j + 3) := by
    have : 2 ^ (j + 3) = 8 * 2 ^ j := by rw [pow_add]; norm_num; ring
    have hp : 0 < 2 ^ j := by positivity
    omega
  have h2 : Nat.pair t (Nat.pair count (Nat.pair ok.toNat acc.toNat)) <
      2 ^ (2 * (2 * (2 * (B + 1)))) :=
    pair_lt_two_pow (castLt_pow_mono htlt (by omega)) h3
  -- the tree field
  have htr : tree < 2 ^ (32 * (B + 1)) :=
    castLt_pow_mono (Nat.lt_size_self tree) (by omega)
  have h1 := pair_lt_two_pow htr (castLt_pow_mono h2 (by omega))
  exact Nat.size_le.mpr (castLt_pow_mono h1 (by omega))

/-- A connected graph agent instance with at least two nodes has `D ≥ 1`: some edge exists, and
`w.compat` then yields a port index `p : Fin w.D`, so `w.D` is positive. Used by
`TriangleVerifyCast` and `ButterflyEpochVerify` to discharge the `1 ≤ D` hypothesis of
`cast_register_bound`. -/
theorem cast_degree_pos (w : GraphAgentInstance) (hc : w.H.Connected) (hn : 2 ≤ w.n) :
    1 ≤ w.D := by
  have firstEdge {x y : Fin w.n} (p : w.H.Walk x y) (hxy : x ≠ y) : ∃ z, w.H.Adj x z := by
    cases p with
    | nil => exact absurd rfl hxy
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨p⟩ := hc.preconnected (⟨0, by omega⟩ : Fin w.n) ⟨1, by omega⟩
  obtain ⟨z, hz⟩ := firstEdge p (by simp [Fin.ext_iff])
  obtain ⟨q, -, -⟩ := (w.compat _ z).mp hz
  exact Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt q.isLt)

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastBound
