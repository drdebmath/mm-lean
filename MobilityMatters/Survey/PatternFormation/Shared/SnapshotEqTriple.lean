module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Shared helper: the snapshot of three robots is the multiset of their positions (hub task 4965)

`strongSnapshot_eq_triple` is the proof common to the three former copies
`AsyncDisorientedRule.Three.snapshot_eq_triple` (`AsyncDisorientedThreeGeom.lean`) and
`AsyncDisorientedRule.Three.snapshot_triple` (`AsyncDisorientedThreeTypeI.lean`,
`AsyncDisorientedThreeTypeII.lean`); each keeps its old name as a thin application. For a
configuration `c : Config 3` and any listing `i, j, k` of the three robots, the strong
snapshot (`strongSnapshot`, `Plane/Robots.lean`, positions with multiplicities) is
`{c i, c j, c k}`; it is used for the three-robot rule of [Cicerone2019Asynchronous] §6.

| source | Lean name | status |
|---|---|---|
| the snapshot of three robots listed in any order | `strongSnapshot_eq_triple` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.Shared

open MobilityMatters.Plane

/-- **The snapshot of three robots**: for three distinct robots `i, j, k` of `c : Config 3`,
the strong snapshot of `c` is the multiset `{c i, c j, c k}`. -/
theorem strongSnapshot_eq_triple (c : Config 3) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    strongSnapshot c = {c i, c j, c k} := by
  let U : Finset (Fin 3) := ⟨{i, j, k}, by
    change (i ::ₘ j ::ₘ {k}).Nodup
    simp [Multiset.nodup_cons, hij, hik, hjk]⟩
  have hU : Finset.univ = U := by
    symm
    apply Finset.eq_univ_of_card
    change (i ::ₘ j ::ₘ {k}).card = Fintype.card (Fin 3)
    simp [Multiset.card_cons, Fintype.card_fin]
  rw [strongSnapshot, hU]
  change Multiset.map c (i ::ₘ j ::ₘ {k}) = c i ::ₘ c j ::ₘ {c k}
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton]

end MobilityMatters.Survey.PatternFormation.Shared
