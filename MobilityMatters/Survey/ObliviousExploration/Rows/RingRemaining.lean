module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FiveRobots
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.SmallCoprime
public import MobilityMatters.Formalization.Bound.ObliviousExploration.Ring
public import MobilityMatters.Formalization.TeamFromInstance.Admitted

@[expose] public section

/-!
# The outstanding source-scoped rows of `oblivious-exploration/ring` (hub task 905)

Both rows are stated over the variant's own model `Models.model_ring` through their bound
statements (`Formalization/Bound/ObliviousExploration/Ring.lean`).  This file is the glue; the
mathematical content is in three subtask files (hub tasks 1893-1895).

| source | Lean name | status |
|---|---|---|
| [Lamani2010Ring] arXiv 0910.0832v1, abstract p.1 / theorem p.11: five robots explore every ring with `gcd(n, 5) = 1` | `lamani_row` (`obligation_Lamani2010Ring_ring_1_at_model`) | PROVED in `model_ring` (via `five_robots_explore`, task 1893) |
| [Flocchini2013Ring] Thm 3.4 p.19 and Thm 4.1(1) p.20: `k ≥ 17` coprime robots suffice; `O(log n)` robots suffice | `flocchini_row` (`obligation_Flocchini2013Ring_ring_0_at_model`) | PROVED in `model_ring` (via `flocchini_teams`, task 1894, and `small_coprime_team`, task 1895, with C = 2560000, N = 18) |

Row 2's guard (non-vacuity) is the ring of six nodes, admitted for the five-robot program and of
size coprime with 5.  The move measure `O(n)` of [Lamani2010Ring] is NOT STATED (the model has no
move measure, ruling of hub task 297).
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphRobots

/-- **Row `obligation_Flocchini2013Ring_ring_0` at the variant's model**: Theorem 3.4 (every
`17 ≤ k < n` with `gcd(n, k) = 1`) and Theorem 4.1(1) (some team of `O(log n)` robots) of
[Flocchini2013Ring]. -/
theorem flocchini_row : Claims.oblivious_exploration.obligation_Flocchini2013Ring_ring_0_at_model := by
  unfold Claims.oblivious_exploration.obligation_Flocchini2013Ring_ring_0_at_model
    Claims.oblivious_exploration.obligation_Flocchini2013Ring_ring_0
  refine ⟨flocchini_teams, ?_⟩
  obtain ⟨C, N, h⟩ := small_coprime_team
  refine ⟨C, N, fun n hn => ?_⟩
  obtain ⟨k, h17, hkn, hcop, hle⟩ := h n hn
  exact ⟨k, by omega, hle, flocchini_teams n k h17 hkn hcop⟩

/-- **Row `obligation_Lamani2010Ring_ring_1` at the variant's model**: five robots explore, with
stop, every ring whose size is coprime with 5 ([Lamani2010Ring]). -/
theorem lamani_row : Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_1_at_model := by
  unfold Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_1_at_model
    Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_1
  obtain ⟨p, hp, hs⟩ := five_robots_explore
  refine ClaimOn.claimTOn_of_admitted (fun _ _ h => rfl) (fun _ _ _ => rfl) ?_
  refine ⟨p, fun _ => ?_, trivial, trivial, trivial, ⟨⟨6, by norm_num⟩, ?_, ?_⟩, ?_⟩
  · show p.robots ≤ 5
    omega
  · show 0 < p.robots ∧ p.robots < 6
    omega
  · show Nat.Coprime 6 5
    decide
  · rintro w ⟨-, hw⟩ hc
    exact hs w (by rw [hp] at hw; exact hw) hc

end MobilityMatters.Survey.ObliviousExploration.RingRemaining

#print axioms MobilityMatters.Survey.ObliviousExploration.RingRemaining.flocchini_row
#print axioms MobilityMatters.Survey.ObliviousExploration.RingRemaining.lamani_row
