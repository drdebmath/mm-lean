module

public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine
public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Count
public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Arith

@[expose] public section

/-!
# Treasure hunt with advice: the lower bound LB1 (hub task #2978)

[Miller2015Tradeoffs] Thms 3.2 (p.12) and 4.2 (p.15): on a tree with `Θ(e)` edges and the treasure at
distance `D`, cost `C` needs `Ω(D log(e/C))` bits of advice.  The statement `millerTreeLower`
(`AdviceModel.lean`) is approved as is (coordinator ruling on #2978, 6 Dec 2026).

**Proof** (pigeonhole over the family `T(D, k)`, p.15), with `K = 13` and `k = ⌈12 e / D⌉`, so the
family has `D k ∈ [12 e, 13 e]` edges:
* `engine_family` (`AdviceLower/Engine.lean`): the trees `T x`, `x : Fin D → Fin k`, admitted, with the
  treasure at distance `D`, and the miss vector `g x` with `∑ g x ≤ (C - D) / 2` on solvers; advice and
  miss vector determine `x` among the solvers;
* `fibre_card_le`, `card_le_of_fibres` (`AdviceLower/Count.lean`): stars and bars, and the pigeonhole
  over advice strings, so `k^D ≤ 2^(b+1) C((C-D)/2 + D, D)` for the longest advice `b`;
* `arith` (`AdviceLower/Arith.lean`): then `D log₂(e/C) ≤ 13 b + 13`.

| Source | Lean | Status |
|---|---|---|
| Thms 3.2 p.12, 4.2 p.15 (LB1) | `miller_tree_lower : millerTreeLower` | PROVED (from the pieces #3085, #3086, #3087, all sorry-free) |

The survey lower-bound row of the variant is not a generated row and is not booked through `_at_model`.
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models

/-- **LB1** ([Miller2015Tradeoffs] Thms 3.2 p.12, 4.2 p.15) with `K = 13`. -/
theorem miller_tree_lower : millerTreeLower := by
  refine ⟨13, fun D C e hD hDC hCe (a : AdvisedAlgo model_advice_hunt) => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (12 * e + D - 1) / D := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (12 * e + D - 1) D
  have hmod := Nat.mod_lt (12 * e + D - 1) (by omega : 0 < D)
  rw [← hq] at hdm
  have hk1 : 12 * e ≤ D * q := by omega
  have hk2 : D * q ≤ 12 * e + D - 1 := by omega
  have hk : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.mul_zero] at hk1; omega
    · exact h
  obtain ⟨T, g, hT, hcost, hinj⟩ := engine_family D q C hD hk hDC a
  have hE : ∀ x, e ≤ 13 * millerE (T x, C) ∧ millerE (T x, C) ≤ 13 * e := by
    intro x; rw [(hT x).2.2.2]; omega
  by_cases hfail : ∃ x, ¬ model_advice_cost.Solves a (T x, C)
  · obtain ⟨x, hx⟩ := hfail
    exact ⟨(T x, C), (hT x).1, (hT x).2.1, (hT x).2.2.1, rfl, (hE x).1, (hE x).2, Or.inl hx⟩
  simp only [not_exists, not_not] at hfail
  have : Nonempty (Fin D → Fin q) := ⟨fun _ => ⟨0, hk⟩⟩
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ
    (fun x => (a.oracle (T x, C)).length) Finset.univ_nonempty
  refine ⟨(T x0, C), (hT x0).1, (hT x0).2.1, (hT x0).2.2.1, rfl, (hE x0).1, (hE x0).2, Or.inr ?_⟩
  have hfib : ∀ s, {x | a.oracle (T x, C) = s}.ncard ≤ Nat.choose ((C - D) / 2 + D) D := by
    intro s
    apply fibre_card_le _ g
    · intro x _; exact hcost x (hfail x)
    · intro x hx y hy hxy
      exact hinj x y (hfail x) (hfail y) ((show _ = s from hx).trans (show _ = s from hy).symm) hxy
  have hcard := card_le_of_fibres (fun x => a.oracle (T x, C)) _ _
    (fun x => hx0 x (Finset.mem_univ _)) hfib
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  exact arith D C e q _ hD hDC hCe hk1 hcard

end MobilityMatters.Survey.TreasureHunt.AdviceLower
