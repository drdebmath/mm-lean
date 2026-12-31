module

public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.HardTree

@[expose] public section

/-!
# Shared: the hard tree `T(q)` is admitted by `large_global` when `n ≤ k`

One proof of the admission of `hardInst` by `parts_large_global`, shared by
`LargeGlobal/TreeLower.lean` (`hardInst_ok`) and `LargeGlobal/TreeLowerGlobalRun.lean`
(`hardInstG_ok`), which are thin applications of it (hub task 5120).

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] Thm 4.1, p.47: the hard trees are instances of the variant | `hardInst_instanceOk_large_global` | PROVED (`hardInst_isTree`, #482) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Shared

open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The hard instance is admitted by the variant `large_global` when `n ≤ k`. -/
theorem hardInst_instanceOk_large_global (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k)
    (q : ℕ → Fin Δ) (hkn : hN D Δ κ ≤ k) :
    parts_large_global.instanceOk axes_large_global (hardInst D Δ κ k hD hΔ hk q) := by
  have hc := (hardInst_isTree D Δ κ k hD hΔ hk q).1
  refine ⟨hk, fun a b hab => Fin.ext hab, fun i => by show i.val < k + 0; have : i.val < k := i.isLt; omega,
    ⟨hk, le_rfl, fun _ => rfl⟩, fun a b => rfl, hc, fun _ => hc,
    fun _ _ _ h => h.symm, hkn, inferInstanceAs (Countable (Fin (hN D Δ κ))), rfl, trivial⟩

end MobilityMatters.Survey.CollaborativeExploration.Shared
