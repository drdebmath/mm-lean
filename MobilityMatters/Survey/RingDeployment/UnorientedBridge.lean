module

public import MobilityMatters.Variants.RingDeployment.Oriented

@[expose] public section

/-!
# Ring deployment: Theorem 1 of [Flocchini2008Deployment] in the paper's own model

The survey records, for its only variant of the family `ring-deployment` (`oriented`:
"Oriented ring, asynchronous, oblivious", frames = chirality), the lower bound
"impossible" with the precondition "exact deployment without orientation, even
semi-synchronous".  That is Theorem 1 of [Flocchini2008Deployment] (§3, p. 71 of TCS 402,
PDF p. 5):

> Let s1, ..., sn be all on a ring C. In absence of common orientation of C, there is no
> deterministic exact self-deployment algorithm even if the sensors have unlimited and
> persistent memory and unlimited visibility.

Its precondition, the **unoriented** ring, is not a value of the variant: on the oriented
ring with `d` known, Theorem 2 (p. 73, PDF p. 7) makes exact self-deployment possible.  So
the generated row `obligation_lb_Flocchini2008Deployment_oriented_0` is withdrawn by hub
task 120 (NOT STATED over `model_oriented`), and the theorem is recorded here, **in the
paper's model**, as a bound of an unoriented setting the survey does not list as a variant.

**This file is about the paper's model (`Variants.RingDeployment.Oriented`), not about
`model_oriented`.**  It re-exports `theorem1` and `theorem1_not_solves` with the hypotheses
spelled out; no generated obligation is discharged through it.

## The paper's model against `model_oriented`

| | the paper's model (this file) | `model_oriented` (generated) |
|---|---|---|
| orientation | each sensor has its own `Frame` (clockwise or not), **chosen by the adversary**: no common orientation | frames = chirality: a common orientation of the ring |
| scheduler | SSYNC (`Execution`): a non-empty set of active sensors at each step, every sensor active infinitely often; **rigid** moves | ASYNC (fair asynchronous executions, `Common/Async.lean`) |
| memory | **oblivious**: `Algo := Multiset ℝ → ℝ`, one program for every sensor | oblivious, with the model's own program and state |
| view | `View`: the multiset of the arcs to every sensor, in the sensor's own orientation, its own position at `0`; unlimited visibility, anonymous sensors | the model's *Locate* and program |
| knowledge | `d = L/n` is **not** given to the algorithm | the program is told `L` and the team size `k` |
| team | `n = 2m` sensors, `m ≥ 1` (**even** `n`) | every team of the instance |
| start | any start with no two sensors at one point (`Function.Injective (e.conf 0)`) | starts with distinct robots (`startDistinct`) |
| goal | `Deployed = IsUniform`: the points `x₀ + k·L/n`, one sensor at each, from some time on (`Solves`) | the goal of the family (`Survey/RingDeployment/Goal.lean`) |

Rigid moves and the sensor's own position as its origin are choices the adversary of an
impossibility may make (paper, (A2) and §3), so every execution here is an execution of the
paper's model.

## Status table (source -> Lean name -> status)

| source (paper, number, page) | Lean name | status |
|---|---|---|
| [Flocchini2008Deployment] Thm 1 (p. 71), oblivious sensors, every even `n = 2m ≥ 2` | `flocchini2008_theorem1` (from `Variants.RingDeployment.Oriented.theorem1_not_solves`) | PROVED in the paper's model |
| the same, as the adversary's execution (Algorithm 1, p. 72): an injective start from which the sensors are never deployed | `flocchini2008_theorem1_execution` (from `Variants.RingDeployment.Oriented.theorem1`) | PROVED in the paper's model |
| Thm 1 for sensors with **persistent memory** | — | NOT STATED (the paper's proof covers oblivious sensors only: gap documented in `Variants/RingDeployment/Oriented.lean`) |
| Thm 1 for **odd** `n` | — | NOT STATED (the paper's proof takes `n` even) |
| survey row `obligation_lb_Flocchini2008Deployment_oriented_0` over `model_oriented` | — | NOT STATED (withdrawn, hub task 120: the precondition is the unoriented ring, not a value of the variant) |

No hypothesis of the two theorems carries part of the argument: besides the ring
(`0 < L`), the only one is `0 < m`.
-/

namespace MobilityMatters.Survey.RingDeployment.UnorientedBridge

open MobilityMatters.Variants.RingDeployment.Oriented

/-- **[Flocchini2008Deployment] Theorem 1 (§3, p. 71)**, for oblivious sensors and an even
number `n = 2m ≥ 2` of sensors, in the paper's model (no common orientation, SSYNC, unlimited
visibility): no oblivious algorithm solves exact self-deployment on the ring of length `L`.
This is the paper's model, **not** `model_oriented`. -/
theorem flocchini2008_theorem1 (L : ℝ) [Fact (0 < L)] (m : ℕ) (hm : 0 < m) (A : Algo) :
    ¬ Solves L (2 * m) A :=
  theorem1_not_solves hm A

/-- **[Flocchini2008Deployment] Theorem 1 (§3, p. 71)**, as the adversary's execution
(Algorithm 1, p. 72): for every oblivious algorithm there is an SSYNC execution of `2m`
sensors, from a start with no two sensors at one point, in which the sensors are never in an
exact self-deployment.  This is the paper's model, **not** `model_oriented`. -/
theorem flocchini2008_theorem1_execution (L : ℝ) [Fact (0 < L)] (m : ℕ) (hm : 0 < m)
    (A : Algo) :
    ∃ e : Execution L (2 * m) A, Function.Injective (e.conf 0) ∧
      ∀ t, ¬ Deployed L (e.conf t) :=
  theorem1 hm A

end MobilityMatters.Survey.RingDeployment.UnorientedBridge
