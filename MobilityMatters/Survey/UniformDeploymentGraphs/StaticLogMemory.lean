module

public import MobilityMatters.Assemble.UniformDeployment

@[expose] public section

/-!
# Static-ring deployment: simultaneous activation checkpoint

Shibata et al., §3.2, use FIFO links and atomic single-agent arrivals, as well
as messages to co-located agents. The present assembler has simultaneous
activations and a view containing only a token bit, a count, and a blocked
bit. The lemmas below record one operational distinction. They are not an
implementation of the paper's algorithm or a lower bound on this model.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.StaticLogMemory

open MobilityMatters.Assemble.UniformDeployment

/-- Co-located agents with the same blocked bit see the same view. -/
theorem colocated_view_eq {n k : ℕ} {σ : Type} (home : Fin k → ZMod n)
    (c : Conf n k σ) (i j : Fin k) (hp : c.pos i = c.pos j)
    (hb : c.blocked i = c.blocked j) : viewOf home c i = viewOf home c j := by
  simp [viewOf, hp, hb]

/-- Co-located agents in the same state, given identical activation decisions,
remain co-located and in the same state after one simultaneous step. -/
theorem colocated_step_eq {n k : ℕ} (alg : UAlgorithm) (dir : Direction)
    (home : Fin k → ZMod n) (act : Fin k → Bool) (missing : Option (ZMod n))
    (c : Conf n k (Fin (alg.states n k))) (i j : Fin k)
    (hp : c.pos i = c.pos j) (hs : c.st i = c.st j)
    (hb : c.blocked i = c.blocked j) (ha : act i = act j) :
    (c.next alg dir n k home act missing).pos i = (c.next alg dir n k home act missing).pos j ∧
    (c.next alg dir n k home act missing).st i = (c.next alg dir n k home act missing).st j ∧
    (c.next alg dir n k home act missing).blocked i =
      (c.next alg dir n k home act missing).blocked j := by
  have hv := colocated_view_eq home c i j hp hb
  simp [Conf.next, hp, hs, hb, ha, hv]

end MobilityMatters.Survey.UniformDeploymentGraphs.StaticLogMemory
