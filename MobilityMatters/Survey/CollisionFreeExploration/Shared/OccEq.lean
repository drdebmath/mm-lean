module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Run

@[expose] public section

/-!
# Whether the other agent is on the end of a walk (radius-2 algorithm)

One copy of the helper `occ_eq` for the radius-2 algorithm `r2Algo`, shared by the observation,
excursion, settling and frozen-agent files of the variant `two_radius_2`. Each of those files keeps
its old theorem name as a thin application of `OccEq.occ_eq`.

With two agents, the view of `P` at round `r` reports a walk `ws` (of length at most 2, ending at
`y`) as occupied exactly when the other agent `Q` stands on `y`.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo` view `occAt` (`TwoRadius2Run.occAt_viewOf_iff`) | `OccEq.occ_eq` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.OccEq

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- Whether the other agent is on the end of a walk to `y`. -/
theorem occ_eq (w : CFInstance) (hk : w.k = 2) (r : ℕ) (P Q : Fin w.k) (hQP : Q ≠ P)
    (ws : List ℕ) (y : Fin w.g.n) (hl : ws.length ≤ 2)
    (he : w.g.endNode (st w r P).pos ws = some y) :
    occAt (viewOf w r P) ws = decide ((st w r Q).pos = y) := by
  have h := occAt_viewOf_iff w r P Q hk hQP ws
  rw [he] at h
  cases hb : occAt (viewOf w r P) ws
  · symm; rw [decide_eq_false_iff_not]
    intro hy; rw [hy] at h; simp [hb] at h; omega
  · symm; rw [decide_eq_true_iff]
    rw [hb] at h; exact (Option.some.inj (h.1 rfl).2).symm

end MobilityMatters.Survey.CollisionFreeExploration.OccEq
