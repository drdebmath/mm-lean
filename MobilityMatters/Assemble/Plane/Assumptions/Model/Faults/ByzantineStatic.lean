module

public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults

@[expose] public section

/-!
# Static Byzantine faults with moves on activation

| Source | Lean declaration | Status |
| --- | --- | --- |
| Frei2026Byzantine §2 pp. 4–5, static Byzantine set and inactive robots fixed | `meaning`, `meaningExact` | DEFINED |
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.ByzantineStatic

open MobilityMatters.Common MobilityMatters.Assemble.Plane

/-- The same fault set is used at every turn. Correct robots follow the program,
and every inactive robot keeps its position. -/
def Follows {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) (F : Set (Fin k)) : Prop :=
  (∀ t i, i ∉ F → e.FollowsStep t i) ∧
    ∀ t i, i ∉ e.sched t → (e.conf (t + 1) i).1.1 = (e.conf t i).1.1

def withCount (count : ℕ → ℕ)
    (hasCount : ∀ {k : ℕ}, ℕ → Set (Fin k) → Prop) : Meaning where
  budget := fun _ k => count k
  holds := fun b e => ∃ F, hasCount b F ∧ Follows e F
  ifNone := fun _ b => b
  correctly := @fun _ k _ e Q _ => ∀ F : Set (Fin k),
    hasCount (count k) F → Follows e F → Q (correctRobots F)
  isCrash := (PlaneFaults.byzantine = .crash)

/-- A static fault set with at most the given number of faults for the team size. -/
def meaning (budget : ℕ → ℕ) : Meaning :=
  withCount budget (fun b F => AtMostFaulty b F)

/-- A static fault set with exactly the given number of faults for the team size.
Every subset of `Fin k` is finite, so `ncard` is its ordinary cardinality. -/
def meaningExact (count : ℕ → ℕ) : Meaning :=
  withCount count (fun b F => F.ncard = b)

end MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.ByzantineStatic
