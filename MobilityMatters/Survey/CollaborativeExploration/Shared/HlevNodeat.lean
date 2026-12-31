module

public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.HardTree

@[expose] public section

/-!
# Shared level computation of the hard-tree nodes `nodeAt` (collaborative exploration)

One copy of the level argument used by `LargeTeam/HardTreeAdversary.lean` and
`LargeGlobal/TreeLowerGlobalRun.lean` (deduplication task 5085).  It replaces the proofs of
`LargeTeamHardTree.hLev_nodeAt` and `LargeGlobalTreeLowerG.hLev_nodeAt`; both old names remain as
thin applications.

Both files define their own (identical) guarded level
`hLev D Δ x := if 1 ≤ x ∧ x ≤ D * Δ then lvOf Δ x else 0`; the shared lemma states that guarded
level with `hLev` unfolded, so each caller applies it by definitional unfolding.  `lvOf` and
`nodeAt` are the hard-tree indexing functions of `LargeTeam/HardTree.lean`
([Dereniowski2015Fast] Thm 4.1, proof p.47, Fig. 3).

No survey claim.

| Source | Lean name | Status |
|---|---|---|
| [Dereniowski2015Fast] Thm 4.1 hard tree `T(q)`: the node of level `i` and column `c < Δ` has level `i` | `guardedLvOf_nodeAt` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Shared

open MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The guarded level (`lvOf` on the level nodes `1 … DΔ`, `0` elsewhere) of the node of level
`1 ≤ i ≤ D` and column `c < Δ` of the hard tree is `i`. -/
theorem guardedLvOf_nodeAt {D Δ : ℕ} (hΔ : 1 ≤ Δ) {i c : ℕ} (hi : 1 ≤ i) (hiD : i ≤ D)
    (hc : c < Δ) :
    (if 1 ≤ nodeAt Δ i c ∧ nodeAt Δ i c ≤ D * Δ then lvOf Δ (nodeAt Δ i c) else 0) = i := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have h1 : nodeAt Δ (m + 1) c - 1 = Δ * m + c := by
    unfold nodeAt; rw [Nat.add_sub_cancel, Nat.mul_comm Δ m]; omega
  have h2 : nodeAt Δ (m + 1) c ≤ D * Δ := by
    have : (m + 1) * Δ ≤ D * Δ := Nat.mul_le_mul_right _ hiD
    have : nodeAt Δ (m + 1) c = m * Δ + c + 1 := by unfold nodeAt; simp; ring
    nlinarith
  unfold lvOf
  rw [ite_eq_left ⟨by unfold nodeAt; omega, h2⟩, h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc]

end MobilityMatters.Survey.CollaborativeExploration.Shared
