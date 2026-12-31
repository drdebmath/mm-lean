module

public import MobilityMatters.Formalization.Bound.Exploration.DesignerPorts
public import MobilityMatters.Survey.Exploration.DesignerPortsIlcinkas
public import MobilityMatters.Survey.Exploration.DesignerPortsLower

@[expose] public section

/-!
# Periodic exploration with designer ports: the optimal period is `Θ(n)` (hub task 6380)

The tightness row of the period over the generated model `model_designer_ports`
(`Assemble/GraphAgents/DesignerPorts.lean`): the algorithm is a port labelling chosen by the
designer and a Mealy automaton, the time is the **period** (the length of the cycle of the
configurations, for the worst start node).

* **Upper half**, `O(n)` with constant memory: the three-state automaton of [Ilcinkas2008Ports]
  Theorem 1 has period at most `4n − 2` on every admitted instance (hub task 137), and
  `4n − 2 ≤ 4n + 4`.
* **Lower half**, in the row's growth reading: every algorithm that solves all its admitted
  instances has period at least `2n − 2` on the path of `n = N + 2` nodes, whatever its memory
  and port labelling (`DesignerPortsLower.period_ge`, hub task 124; [Czyzowicz2012Periodic] §5
  p. 17, folklore).  So `n ≤ 2n − 2 ≤ period`, and the constant `c = 1` suffices.  The bound is an argument over the run (a closed walk through both ends of
  the path), not a charge of the model.

| source | Lean name | status |
|---|---|---|
| the survey's row `obligation_optimal_time_designer_ports`: the period is `Θ(n)` ([Ilcinkas2008Ports] Thm 1; [Czyzowicz2012Periodic] §5 p. 17) | `obligation_optimal_time_designer_ports_proved` | PROVED |
| the lower half for every solver, on paths of every size | `period_growth` | PROVED |

**Limits.**  The row is asymptotic: the smaller constants of [Gasieniec2008Periodic]
(`3.75n − 2`) and [Czyzowicz2012Periodic] (`3.5n − 2`) are other rows and are not proved here.
The lower half ranges over the algorithms that solve every instance they admit, as the row does;
the automaton of the upper half is one, so it is not vacuous.  The two accepted proofs are
imported, not repeated.

**Declared deviations** (those of the model, audited in hub task 232): the period is the length of
the configuration cycle, and on the one-node graph, where the agent stays, it is `1` and not `0`;
neither changes the row's `Θ(n)`.
-/

namespace MobilityMatters.Survey.Exploration.Rows.DesignerPortsTime

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents.DesignerPorts
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.DesignerPortsLower

/-- **The period grows linearly**: for every algorithm that solves all its admitted instances and
every `N`, the path of `N + 2` nodes is admitted and has at most `period + 1` nodes. -/
theorem period_growth (alg : model_designer_ports.Algo)
    (hsol : ∀ w, model_designer_ports.admits alg w → model_designer_ports.Solves alg w) (N : ℕ) :
    model_designer_ports.admits alg (pathOne N) ∧ N + 2 ≤ period alg (pathOne N) + 1 := by
  have hadm : model_designer_ports.admits alg (pathOne N) := ⟨rfl, pathOne_ok N⟩
  have h := period_ge alg N (hsol _ hadm).2
  exact ⟨hadm, by omega⟩

/-- **The optimal period is `Θ(n)`** ([Ilcinkas2008Ports] Theorem 1 for the upper half,
[Czyzowicz2012Periodic] §5 p. 17 for the lower half): the row
`obligation_optimal_time_designer_ports` at the variant's generated model. -/
theorem obligation_optimal_time_designer_ports_proved :
    Claims.exploration.obligation_optimal_time_designer_ports_at_model := by
  refine ⟨?_, fun alg _ hsol => ⟨1, Nat.one_pos, fun N => ?_⟩⟩
  · obtain ⟨alg, k, hc, hcol, hbits, ⟨htime, hbdd⟩, hsolves⟩ :=
      DesignerPortsIlcinkas.obligation_Ilcinkas2008Ports_designer_ports_0_proved
    refine ⟨alg, k, hc, hcol, hbits, ⟨⟨4, fun w hw => ?_⟩, hbdd⟩, hsolves⟩
    have h : model_designer_ports.time alg w ≤ 4 * model_designer_ports.size w - 2 := htime w hw
    show model_designer_ports.time alg w ≤ 4 * model_designer_ports.size w + 4
    omega
  · obtain ⟨hadm, h⟩ := period_growth alg hsol N
    refine ⟨pathOne N, hadm, ?_, Or.inr ?_⟩
    · show N ≤ N + 2
      omega
    · show N + 2 ≤ 1 * period alg (pathOne N) + 1
      omega

end MobilityMatters.Survey.Exploration.Rows.DesignerPortsTime
