module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Dir

@[expose] public section

/-!
# Shared: distinct codes give distinct coded nodes

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 lassos (no survey claim) | `Shared.Nd4Inj.nd4_inj_aux` | PROVED |

The node `y ⊕ Σ_{m i} e_{D i}` coded by `m` (written out) determines `m` when the directions `D`
are injective.  Shared by the three `HypercubeUPath3ClawStayQLeafR…` files, whose `nd4_inj` are
thin applications.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Inj

/-- **Distinct codes give distinct nodes**: for injective directions `D`, the coded node
(written out) determines its code. -/
theorem nd4_inj_aux {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (y : Fin d → Bool) {m m' : Fin 4 → Bool}
    (h : (fun l => xor (y l) (decide (∃ i, m i = true ∧ D i = l))) =
      fun l => xor (y l) (decide (∃ i, m' i = true ∧ D i = l))) : m = m' := by
  funext j
  have h3 : (fun l => xor (y l) (decide (∃ i, m i = true ∧ D i = l))) (D j) =
      (fun l => xor (y l) (decide (∃ i, m' i = true ∧ D i = l))) (D j) := congrFun h (D j)
  rw [Nd4Dir.nd4_dir_aux hinj, Nd4Dir.nd4_dir_aux hinj] at h3
  revert h3
  cases y (D j) <;> cases m j <;> cases m' j <;> simp

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Inj
