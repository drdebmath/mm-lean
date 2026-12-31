module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd

@[expose] public section

/-!
# Shared helper: the node of a two-bit code

One proof of `nd_two`, formerly copied in `HypercubeUPath3ClawOutQLeafRLeafWStayXBack` and
`HypercubeUPath3ClawOutQLeafRLeafWStayXStay`. It is stated for `GNd.ndS`, which has the same body as
the `nd` of each file, and for any four directions `D`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper for Cicerone2025Gathering Corollary 1 p.8 cases | `NdTwo.nd_two_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.NdTwo

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR Wd)
open MobilityMatters.Survey.GatheringObliviousGraphs.GNd (ndS)

/-- The node of a code whose set bits are exactly `i` and `j` (`hc`), for two different directions
(`hij`), is `y` with both directions flipped. If the directions were equal, the two flips would
cancel. -/
theorem nd_two_aux {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) (c : Fin 4 → Bool) (i j : Fin 4)
    (hij : D i ≠ D j) (hc : ∀ m, c m = (decide (m = i) || decide (m = j))) :
    ndS y D c = flipR (flipR y (D i)) (D j) := by
  funext l
  simp only [ndS, flipR]
  by_cases h1 : l = D i
  · subst h1
    have : decide (∃ m, D m = D i ∧ c m = true) = true :=
      decide_eq_true ⟨i, rfl, by rw [hc]; simp⟩
    rw [this]; simp [hij]
  · by_cases h2 : l = D j
    · subst h2
      have : decide (∃ m, D m = D j ∧ c m = true) = true :=
        decide_eq_true ⟨j, rfl, by rw [hc]; simp⟩
      rw [this]; simp [h1]
    · have : decide (∃ m, D m = l ∧ c m = true) = false := by
        apply decide_eq_false
        rintro ⟨m, rfl, hm⟩
        rw [hc] at hm
        rcases Bool.or_eq_true_iff.mp hm with hm | hm
        · exact h1 (by rw [of_decide_eq_true hm])
        · exact h2 (by rw [of_decide_eq_true hm])
      rw [this]; simp [h1, h2]

end MobilityMatters.Survey.GatheringObliviousGraphs.NdTwo
