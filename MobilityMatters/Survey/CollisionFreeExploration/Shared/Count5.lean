module

public import Mathlib.Tactic.SplitIfs
public import Mathlib.Data.List.Count

@[expose] public section

/-!
# Counting five observations

A pure counting lemma shared by the `two_radius_2` handshake proofs
(`TwoRadius2BothCommon`, `TwoRadius2CycleACommon`, `TwoRadius2DepartCycleA`,
`TwoRadius2DepartCycleB`): if each of five observations is either exceptional or equals `a`,
and at most two are exceptional, then `a` is the majority.

| Source | Lean name | Status |
|---|---|---|
| majority of five observations, Papin2026Deterministic, Def. 4.1, p. 5 | `count5` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Count5

/-- Counting lemma for five observations: if each of five entries `o0 … o4` either satisfies its exceptional proposition `Pi` or equals `a`, and at most two propositions hold, then `a` occurs at least three times in `[o0, o1, o2, o3, o4]`. -/
theorem count5 (a : Option (List ℕ)) (o0 o1 o2 o3 o4 : Option (List ℕ)) (P0 P1 P2 P3 P4 : Prop)
    [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4]
    (h0 : P0 ∨ o0 = a) (h1 : P1 ∨ o1 = a) (h2 : P2 ∨ o2 = a) (h3 : P3 ∨ o3 = a)
    (h4 : P4 ∨ o4 = a)
    (hb : (if P0 then 1 else 0) + (if P1 then 1 else 0) + (if P2 then 1 else 0) +
      (if P3 then 1 else 0) + (if P4 then 1 else 0) ≤ 2) :
    3 ≤ [o0, o1, o2, o3, o4].count a := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    simp only [h0, h1, h2, h3, h4, ite_true] at hb ⊢ <;> split_ifs at hb ⊢ <;> omega

end MobilityMatters.Survey.CollisionFreeExploration.Count5
