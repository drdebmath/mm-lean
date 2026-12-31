module

public import MobilityMatters.Formalization.Bound.TreasureHunt.Pebbles
public import MobilityMatters.Survey.TreasureHunt.Rows.PebblesUpper

@[expose] public section

/-!
# Treasure hunt guided by pebbles: the survey row of [Gorain2022Pebble]

The generated row `obligation_Gorain2022Pebble_pebbles_0` at the hand-written model
`model_pebbles_hunt` (`Survey/TreasureHunt/PebbleModel.lean`), proved with the program of
`PebblesUpper.gorainUpper_holds` (hub task #6537).

| Source ([Gorain2022Pebble]) | Lean | Status |
|---|---|---|
| the survey's row: some oracle and agent find the treasure on every admitted world | `obligation_Gorain2022Pebble_pebbles_0` | PROVED; since 27 Dec 2026 the row states the bounds of Thm 2.1 |
| Thm 2.1, p. 22: time `O(D log Δ + log³ Δ)` with `O(D log Δ)` pebbles, by one program that also meets the row | `row_with_source_bounds` | PROVED (from `gorainUpper_holds`) |

`D` is the distance from the start to the treasure, `Δ` the maximum degree, and `log Δ` is read as
`pebbleLog = Nat.log2 Δ + 1`.  The algorithm is the variant of the paper's that
`Rows/PebblesUpper.lean` describes; the paper's own Algorithms 1-8 are NOT FORMALISED.  The first
four conjuncts for the program in `row_with_source_bounds` are those of `Claim` with every bound
`finite`: agents, colours, pebbles and time are then unconstrained (each conjunct is `True`), and
the content of the row is that `a` admits a world and finds the treasure on every admitted one.
-/

namespace MobilityMatters.Survey.TreasureHunt.PebblesRow

open MobilityMatters.Formalization
open MobilityMatters.Survey.TreasureHunt.Models

/-- **The row together with the bounds of [Gorain2022Pebble] Theorem 2.1** (p. 22), for one
program `a` (oracle and agent) and one constant `c`.  The first part is the body of the row's
`Claim` with every bound `finite` at `a`; the second part bounds the time by
`c (D log Δ + log³ Δ)` edge traversals and the number of pebbles by `c D log Δ`. -/
theorem row_with_source_bounds :
    ∃ c : ℕ, ∃ a : model_pebbles_hunt.Algo,
      (Bound.holds (Bound.finite (W := model_pebbles_hunt.World))
          (fun _ => model_pebbles_hunt.agents a) ∧
        Bound.holds (Bound.finite (W := model_pebbles_hunt.World))
          (fun _ => model_pebbles_hunt.colours a) ∧
        Bound.holds (Bound.finite (W := model_pebbles_hunt.World))
          (fun w => model_pebbles_hunt.bits a w) ∧
        TimeHolds model_pebbles_hunt Bound.finite a ∧
        (∃ w, model_pebbles_hunt.admits a w) ∧
        ∀ w, model_pebbles_hunt.admits a w → model_pebbles_hunt.Solves a w) ∧
      ∀ w, model_pebbles_hunt.admits a w →
        model_pebbles_hunt.time a w ≤ c * (pebbleD w * pebbleLog w + pebbleLog w ^ 3) ∧
        model_pebbles_hunt.bits a w ≤ c * (pebbleD w * pebbleLog w) := by
  obtain ⟨c, a, hne, h⟩ := PebblesUpper.gorainUpper_holds
  exact ⟨c, a, ⟨trivial, trivial, trivial, trivial, hne,
    fun w hw => (h w hw).1⟩, fun w hw => (h w hw).2⟩

/-- **The survey's row of [Gorain2022Pebble]** at `model_pebbles_hunt`, with the program of
`row_with_source_bounds`: `O(D log Δ)` pebbles and `O(D log Δ + log³ Δ)` edge traversals. -/
theorem obligation_Gorain2022Pebble_pebbles_0 :
    Claims.treasure_hunt.obligation_Gorain2022Pebble_pebbles_0_at_model := by
  obtain ⟨c, a, ⟨-, -, -, -, hne, hs⟩, h⟩ := row_with_source_bounds
  exact ⟨c, a, hne, fun w hw => ⟨hs w hw, hs w hw, h w hw⟩⟩

end MobilityMatters.Survey.TreasureHunt.PebblesRow
