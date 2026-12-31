module

public import Mathlib.Tactic

@[expose] public section

/-!
# Fault-tolerant dispersion of mobile robots (Chand et al.)

Prabhat Kumar Chand, Manish Kumar, Anisur Rahaman Molla, and Sumathi Sivasubramaniam,
*Fault-Tolerant Dispersion of Mobile Robots*, arXiv:2211.12451v1 (2022).

This file formalises two limited proof steps from Section 5. It proves that serialized
robot-motion intervals cannot overlap (Lemma 5.3's schedule argument), conditional on the
dispatch-order property, and proves the arithmetic sum of the `3i`-round phase budgets is at
most `3k²`. The paper's algorithmic argument that establishes the dispatch order, the
crash-repair cost, and Theorems 5.6 and 6.5 are not formalised.

## Model

The paper's robots operate in synchronous rounds on an anonymous, connected, undirected,
unweighted graph with locally numbered ports. Robots have unique IDs and communicate only
when co-located. At most `f` robots crash at arbitrary times and lose all their state. In
the rooted initial configuration all `k ≤ n` robots start together. The rooted algorithm
releases robots in ID order; robot `i` gets a window of `3i` rounds. Dispersion requires at
most one robot at every node.

`DispatchSchedule` records only the time intervals during which a robot is away from the
root and moving. Its `ordered` field is the serialization condition established from the
root's release/wait protocol; this file uses that condition but does not derive it from the
algorithm's detailed rules.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| Lemma 5.3, p. 11: at most one robot is moving | `DispatchSchedule`, `lemma5_3_interval_form` | PROVED (CONDITIONAL: serialized dispatch intervals) |
| Lemma 5.5 proof, p. 11: `3(1 + … + k) ≤ 3k²` | `dispatchBudget`, `dispatch_budget_le` | PROVED |
| Lemmas 5.1–5.5 and Theorem 5.6 beyond these steps | — | STATED ONLY |
| Section 6 and Theorem 6.5 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Papers.Chand2023FaultTolerant

/-- The interval in which a robot is away from the root and moving. -/
structure DispatchSchedule where
  /-- The round the robot leaves the root. -/
  release : ℕ → ℕ
  /-- The round the robot settles or reports back to the root. -/
  finish : ℕ → ℕ
  /-- Each motion interval is well formed. -/
  interval_valid : ∀ i, release i ≤ finish i
  /-- The root does not release a later robot before an earlier robot finishes moving. -/
  ordered : ∀ i j, i < j → finish i ≤ release j

/-- Robot `i` is moving at round `t` when its dispatch interval contains `t`. -/
def DispatchSchedule.IsMoving (S : DispatchSchedule) (i t : ℕ) : Prop :=
  S.release i ≤ t ∧ t < S.finish i

/-- **Lemma 5.3 (p. 11), interval form.** The dispatch-order invariant implies that no two
different robots are moving at the same round. -/
theorem lemma5_3_interval_form (S : DispatchSchedule) (t i j : ℕ)
    (hi : S.IsMoving i t) (hj : S.IsMoving j t) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have horder := S.ordered i j hij
    dsimp [DispatchSchedule.IsMoving] at hi hj
    omega
  · have horder := S.ordered j i hji
    dsimp [DispatchSchedule.IsMoving] at hi hj
    omega

/-- The cumulative dispatch budget for the first `k` robots, each receiving `3i` rounds. -/
def dispatchBudget : ℕ → ℕ
  | 0 => 0
  | k + 1 => dispatchBudget k + 3 * (k + 1)

/-- The sum of the per-robot `3i`-round windows is at most `3k²`, the arithmetic bound used
in Lemma 5.5 before adding the crash-repair overhead. -/
theorem dispatch_budget_le (k : ℕ) : dispatchBudget k ≤ 3 * k ^ 2 := by
  induction k with
  | zero => simp [dispatchBudget]
  | succ k ih =>
      simp only [dispatchBudget]
      nlinarith

end MobilityMatters.Papers.Chand2023FaultTolerant
