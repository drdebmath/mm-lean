module

public import MobilityMatters.Survey.Dispersion.GroupDFSRows

@[expose] public section

/-!
# The memory of the constant-memory uniform programs (6 Nov 2026)

A uniform program of the graph-agent engine (`GraphUniformProgram`) has a fixed number of
internal states, a fixed number of values of carried data, **one** port register (the `entry`
of its light; the view's `entry` is that register, `AgentsRound.lean`) and -- since the
widening of 6 Nov 2026 -- optionally a **register** of unbounded size in its light
(`GraphUniformProgram.usesReg`, a natural number, `RegType`).  Its label is read-only and is
not counted.

The memory measure of the model (`Parts.instanceBits`) is the bits of the control values the agents
take on the instance (`⌈log₂⌉` of their number, `Parts.usedMemory`) **plus** the largest register,
in bits, that an agent holds (`Parts.registerBits`; an algorithm solves an instance only if its
register is bounded there, `Parts.RegBoundedOn`).

**The constant-memory subclass** is the programs without a register (`usesReg = false`, the
default, every program written before the widening).  On every instance such a program uses at
most `⌈log₂ (states · dataStates · (D + 1))⌉` bits (`uniform_bits_le_type`), whatever it does:
its register part is `0` (`Parts.registerBits_of_not_usesReg`).

This was the formal content of the obstacle recorded in
`proof/dispersion-linear-time-blocker.md`: the `O(k)`-round rooted dispersion of
[Kshemkalyani2025Almost] stores several port variables per agent (parent and sibling pointers,
oscillation targets) and counters up to `k`, within `O(log (k + Δ))` bits, which no program of
the constant-memory subclass can store.  A program with a register can: its register holds
any finite data (a natural number under a coding the program chooses), and its size is
counted, in bits, by the measure (`regSize`).  The rows `dispersion.rooted_2`,
`dispersion.optimal_time_rooted`,
`collaborative-exploration.Kshemkalyani2025Almost_anonymous_n_agents_1` and
`collaborative-exploration.optimal_time_anonymous_n_agents` are therefore within the model's
reach now; the algorithm itself is not formalised.
-/

namespace MobilityMatters.Survey.Dispersion.UniformMemoryType

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose

/-- **The memory of a constant-memory uniform program is at most
`⌈log₂ (states · dataStates · (D + 1))⌉` bits** on every instance, for every goal and every
value of the knowledge axis other than `bound-n`: a program without a register
(`usesReg = false`) uses no register bits, and its control takes at most
`states · dataStates · (D + 1)` values. -/
theorem uniform_bits_le_type (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hknow : axes.knowledge ≠ .boundN) (u : (partsOf axes goal).UniformAlgo)
    (hreg : u.1.usesReg = false) (w : GraphAgentInstance) :
    (composeU axes goal false (partsOf axes goal)).bits u w ≤
      Nat.clog 2 (u.1.states * (u.1.dataStates * (w.D + 1))) := by
  change (partsOf axes goal).instanceBits axes w (u.1.runProgram w.team) ≤ _
  unfold Parts.instanceBits
  rw [(partsOf axes goal).registerBits_of_not_usesReg axes w (u.1.runProgram w.team) hreg,
    Nat.add_zero]
  change (knowledgeOf axes.knowledge).control _ _ ≤ _
  rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ hknow]
  · apply Nat.clog_mono_right
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_option, Fintype.card_fin]
    rfl

/-- **The register is counted**: on every instance, the memory of a uniform program is at least
the size, in bits, of every register an agent holds while it follows the program, wherever the
register is bounded (in particular on every instance the program solves). -/
theorem regBits_le_bits (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (u : (partsOf axes goal).UniformAlgo) (w : GraphAgentInstance)
    (hb : (partsOf axes goal).RegBoundedOn axes w (u.1.runProgram w.team))
    {r : (u.1.runProgram w.team).Reg}
    (hr : r ∈ (partsOf axes goal).usedRegs axes w (u.1.runProgram w.team)) :
    (u.1.runProgram w.team).regBits r ≤ (composeU axes goal false (partsOf axes goal)).bits u w := by
  change _ ≤ (partsOf axes goal).instanceBits axes w (u.1.runProgram w.team)
  unfold Parts.instanceBits
  exact (Parts.regBits_le_registerBits _ axes hb hr).trans (Nat.le_add_left _ _)

end MobilityMatters.Survey.Dispersion.UniformMemoryType
