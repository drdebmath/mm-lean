module

public import MobilityMatters.Survey.Dispersion.AsyncTimeLower
public import MobilityMatters.Survey.Dispersion.GridTimeLower
public import MobilityMatters.Survey.Dispersion.RingTimeLower

@[expose] public section

/-!
# A diagnostic: an `Ω`-bound in the team alone is degenerate under a fixed team

**Retired as a diagnostic (6 Nov 2026).**  Since lane L4b of `proof/team-from-instance-plan.md`
the generated models of the family are `composeT axes familyGoal false (partsOf axes familyGoal)` (the team belongs to the
instance, one program for every team) and the `Ω` obligations are `NeedsOmegaT` /
`NeedsOmegaTimeT`, with one constant per program and the **growth clause**
(`Survey/Dispersion/UniformTime.lean`).  The degeneracy below is a fact about the **fixed-team
assembler** `compose axes familyGoal false (partsOf axes familyGoal)` and the old shape `NeedsOmega`; it is kept as the record
of why the shapes were changed, and no generated obligation is stated in it any more.

The fixed-team assembler admits an algorithm only on the instances of its **own** team
(`assemble.admits`: `w.team = alg.1.program.agents`).  The shape `NeedsOmega` lets the
constant `c` depend on the algorithm.  So, for a bound `f w = g (team w)` in the team alone,
`c = g k + 1` (with `k` the algorithm's team) meets the shape for **every** measure, the zero
measure included, as soon as the algorithm has admitted instances of every size
(`needsOmega_of_fixed_team`, `zero_measure_meets_log_team_ring_fixed`).  The time proofs of
`RingTimeLower` and `GridTimeLower` meet the uniform shape `NeedsOmegaUniform` (`c = 2` for every
team: `ring_time_uniform`, `grid_time_uniform`, `grid_oriented_time_uniform`), which is what the
lift of `UniformTime` uses.

Nothing here is a lower bound or a refutation of the survey: it is a statement about the
shape of the old claims.
-/

namespace MobilityMatters.Survey.Dispersion.FixedTeamShape

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

/-- **The `Ω`-shape with one constant for every algorithm.**  In a model whose algorithms have
a fixed team, this is the reading of "`Ω(f(k))` as `k` grows". -/
def NeedsOmegaUniform (M : Model) (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
    ∀ N : ℕ, ∃ w : M.World, M.admits alg w ∧ M.size w ≥ N ∧ f w ≤ c * μ alg w + c

/-- The uniform shape implies the generated one. -/
theorem NeedsOmegaUniform.toNeedsOmega {M : Model} {μ : M.Algo → M.World → ℕ}
    {f : M.World → ℕ} (h : NeedsOmegaUniform M μ f) : NeedsOmega M μ f := by
  obtain ⟨c, hc, h⟩ := h
  exact fun alg hsol => ⟨c, hc, h alg hsol⟩

/-- **The degeneracy.**  If every instance an algorithm is admitted on has the algorithm's
team, and every algorithm has admitted instances of every size, then `NeedsOmega` holds for
**every** measure `μ` and every bound in the team alone. -/
theorem needsOmega_of_fixed_team (M : Model) (μ : M.Algo → M.World → ℕ) (g : ℕ → ℕ)
    (hteam : ∀ alg w, M.admits alg w → M.team w = M.agents alg)
    (hbig : ∀ alg (N : ℕ), ∃ w, M.admits alg w ∧ M.size w ≥ N) :
    NeedsOmega M μ (fun w => g (M.team w)) := by
  intro alg _
  refine ⟨g (M.agents alg) + 1, Nat.succ_pos _, fun N => ?_⟩
  obtain ⟨w, ha, hs⟩ := hbig alg N
  refine ⟨w, ha, hs, ?_⟩
  show g (M.team w) ≤ _
  rw [hteam alg w ha]
  have : g (M.agents alg) ≤ g (M.agents alg) + 1 := Nat.le_succ _
  nlinarith [Nat.zero_le ((g (M.agents alg) + 1) * μ alg w)]

/-- In the generated models the admitted instances have the algorithm's team. -/
theorem assemble_team (axes : GraphAgentAxes) (goal : GraphAgentGoal) :
    ∀ alg w, (compose axes goal false (partsOf axes goal)).admits alg w →
      (compose axes goal false (partsOf axes goal)).team w = (compose axes goal false (partsOf axes goal)).agents alg :=
  fun _ _ h => h.1

/-- For the axes of a ring-shaped variant (any faults), every algorithm is admitted on rings
of every size: the instances `RingTimeLower.ringInst`. -/
theorem ring_big (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any) (hnode : axes.nodeIds = .anonymous := by rfl) :
    ∀ alg (N : ℕ), ∃ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w ∧
      (compose axes familyGoal false (partsOf axes familyGoal)).size w ≥ N := by
  intro alg N
  have hk : 1 ≤ alg.1.program.agents := alg.1.program.hagents
  refine ⟨RingTimeLower.ringInst (N + alg.1.program.agents) alg.1.program.agents hk,
    ⟨rfl, AsyncTimeLower.ringInst_ok' axes _ _ hk (by omega) hc hi hin ht hteam hnode⟩, ?_⟩
  change N + alg.1.program.agents + 3 ≥ N
  omega

/-- **The zero measure meets the old memory shape** over the fixed-team assembler of the
variant `ring`: `NeedsOmega (compose axes_ring familyGoal false (partsOf axes_ring familyGoal)) (fun _ _ => 0) (log₂ ∘ team)`.  So
the old obligation `obligation_lb_Augustine2018Tradeoffs_ring_1` (before 6 Nov 2026) said
nothing about memory. -/
theorem zero_measure_meets_log_team_ring_fixed :
    NeedsOmega (compose axes_ring familyGoal false (partsOf axes_ring familyGoal)) (fun _ _ => 0)
      (fun w => Nat.log2 ((compose axes_ring familyGoal false (partsOf axes_ring familyGoal)).team w)) :=
  needsOmega_of_fixed_team (compose axes_ring familyGoal false (partsOf axes_ring familyGoal)) _ Nat.log2
    (assemble_team axes_ring familyGoal)
    (ring_big axes_ring rfl rfl (Or.inl rfl) (Or.inr rfl) rfl)

/-- **The ring time bound meets the uniform shape** (`c = 2` for every team), over the
fixed-team assembler. -/
theorem ring_time_uniform :
    NeedsOmegaUniform (compose axes_ring familyGoal false (partsOf axes_ring familyGoal))
      (fun alg w => (compose axes_ring familyGoal false (partsOf axes_ring familyGoal)).time alg w)
      (fun w => (compose axes_ring familyGoal false (partsOf axes_ring familyGoal)).team w) :=
  RingTimeLower.time_lower_uniform axes_ring rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl

/-- **The grid time bound meets the uniform shape** (`c = 2` for every team). -/
theorem grid_time_uniform :
    NeedsOmegaUniform (compose axes_grid familyGoal false (partsOf axes_grid familyGoal))
      (fun alg w => (compose axes_grid familyGoal false (partsOf axes_grid familyGoal)).time alg w)
      (fun w => Nat.sqrt ((compose axes_grid familyGoal false (partsOf axes_grid familyGoal)).team w)) :=
  GridTimeLower.time_lower_uniform axes_grid rfl rfl rfl rfl rfl rfl rfl rfl

/-- **The oriented grid time bound meets the uniform shape** (`c = 2` for every team). -/
theorem grid_oriented_time_uniform :
    NeedsOmegaUniform (compose axes_grid_oriented familyGoal false (partsOf axes_grid_oriented familyGoal))
      (fun alg w => (compose axes_grid_oriented familyGoal false (partsOf axes_grid_oriented familyGoal)).time alg w)
      (fun w => Nat.sqrt ((compose axes_grid_oriented familyGoal false (partsOf axes_grid_oriented familyGoal)).team w)) :=
  GridTimeLower.time_lower_uniform axes_grid_oriented rfl rfl rfl rfl rfl rfl rfl rfl

#print axioms needsOmega_of_fixed_team
#print axioms zero_measure_meets_log_team_ring_fixed
#print axioms ring_time_uniform
#print axioms grid_time_uniform
#print axioms grid_oriented_time_uniform

end MobilityMatters.Survey.Dispersion.FixedTeamShape
