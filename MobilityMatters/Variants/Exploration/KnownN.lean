module

public import MobilityMatters.Variants.Exploration.Model
public import MobilityMatters.Survey.Exploration.Proofs

@[expose] public section

/-!
# Variant `exploration/known-n`

The survey's model is one deterministic, anonymous agent on a connected, undirected,
port-labelled graph. The agent is given the node bound `n`, visits every node, and then stops.
Its memory is the number of bits in its finite state.

| source (paper, statement, page) | Lean name | status |
|---|---|---|
| Disser2019Pebbles, Corollary 25, p. 33: sublogarithmic memory requires `Ω(log log n)` pebbles | — | STATED ONLY; the trap lower bound is not formalised here |
| Reingold2008Undirected, Theorem 5.4 and Corollary 5.5, pp. 17–18: log-space universal traversal/exploration sequences | — | STATED ONLY; the sequence construction and its conversion to an agent are not formalised here |
| Project result, `ExplorationKnownN.theorem1`: an agent that explores the oriented `n`-cycle with stop has at least `n` states | `cycle_needs_n_states` | PROVED |
| Project result, `ExplorationKnownN.bits_lower_bound`: at least `⌈log₂ n⌉` bits on the oriented cycle | `cycle_needs_log_bits`, `any_class_explorer_needs_log_bits` | PROVED |
| Project result, clockwise cycle walk with stop | `cycle_witness` | PROVED (non-vacuity for the cycle instances) |
| Generated survey question: logarithmic working memory with known size | `Survey.Exploration.KnownSize.known_n_memory_question` | PROVED in the generated model; admitted cycles force `log₂ n ≤ 3 · bits` |
| Generated-model nonvacuity | `Survey.Exploration.KnownSize.known_n_nonvacuous` | PROVED: a family solves every admitted graph, and zero-memory programs are admitted |

The cycle result is a lower bound for any graph class whose instances include the consistently
port-labelled `n`-cycle: every algorithm that solves the class must solve that instance. The
generic bridge `any_class_explorer_needs_log_bits` records this restriction explicitly. The
generated model supplies the announced bound through an indexed family of programs, with the
team size fixed across that family. `KnownMemoryBridge` projects actual cycle executions to
their finite control, including entry ports and carried data. `KnownGraphWitness` constructs
a finite universal-word algorithm solving every admitted bounded-size graph under every fair
execution. It establishes solvability, with no logarithmic-space upper bound claimed.

No gap or error in the cited papers is claimed.
-/

namespace MobilityMatters.Variants.Exploration.KnownN

open MobilityMatters.Variants.Exploration.KnownNSource

/-- The generated survey model records the `known-n` assumptions. -/
theorem model_assumptions :
    KnownNVariantModel.assumptions =
      Claims.exploration.assumptions_known_n :=
  knownNVariantModel_assumptions

/-- **Theorem 1 of the project formalisation.** If a finite-state Moore agent explores with
stop the consistently port-labelled `n`-cycle, it has at least `n` states. This applies even
when the transition table is chosen separately for each known `n`. -/
theorem cycle_needs_n_states {n : ℕ} (hn : 3 ≤ n) {S : Type} [Fintype S]
    (A : MooreAgent S)
    (hex : ExploresWithStop A (orientedCycle n)) : n ≤ Fintype.card S :=
  MobilityMatters.Theorems.ExplorationKnownN.theorem1 hn A hex

/-- The same cycle lower bound in bits, when the state set has at most `2 ^ b` states. -/
theorem cycle_needs_log_bits {n b : ℕ} (hn : 3 ≤ n) {S : Type} [Fintype S]
    (A : MooreAgent S) (hstates : Fintype.card S ≤ 2 ^ b)
    (hex : ExploresWithStop A (orientedCycle n)) : Nat.clog 2 n ≤ b :=
  MobilityMatters.Theorems.ExplorationKnownN.bits_lower_bound A hn hstates hex

/-- **Restriction to a graph class.** If a class of `n`-node port graphs contains the
oriented cycle, an agent that explores every member of that class with stop has at least
`n` states. In particular this applies to the connected port-labelled graphs of the survey,
because the oriented cycle is one of those instances. -/
theorem any_class_explorer_needs_n_states {n : ℕ} (hn : 3 ≤ n) {S : Type} [Fintype S]
    (A : MooreAgent S) (GraphClass : PortGraph n → Prop)
    (hcycle : GraphClass (orientedCycle n))
    (hsolve : ∀ G, GraphClass G → ExploresWithStop A G) :
    n ≤ Fintype.card S :=
  cycle_needs_n_states hn A (hsolve _ hcycle)

/-- **Restriction to a graph class, in bits.** The memory lower bound follows whenever the
class contains the oriented cycle. -/
theorem any_class_explorer_needs_log_bits {n b : ℕ} (hn : 3 ≤ n) {S : Type} [Fintype S]
    (A : MooreAgent S) (hstates : Fintype.card S ≤ 2 ^ b)
    (GraphClass : PortGraph n → Prop) (hcycle : GraphClass (orientedCycle n))
    (hsolve : ∀ G, GraphClass G → ExploresWithStop A G) :
    Nat.clog 2 n ≤ b :=
  cycle_needs_log_bits hn A hstates (hsolve _ hcycle)

/-- A clockwise agent with exactly `n` states explores the oriented `n`-cycle with stop.
This shows the cycle lower bound is attained and its premise is satisfiable. -/
theorem cycle_witness (n : ℕ) (hn : 3 ≤ n) :
    ExploresWithStop
      (MobilityMatters.Theorems.ExplorationKnownN.clockwiseAgent n (by omega))
      (orientedCycle n) :=
  MobilityMatters.Theorems.ExplorationKnownN.orientedCycle_explored n hn

end MobilityMatters.Variants.Exploration.KnownN
