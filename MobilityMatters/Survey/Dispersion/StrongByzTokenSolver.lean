module

public import MobilityMatters.Survey.Dispersion.Models.StrongByzantine
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.StrongByzTokenExplorer
public import MobilityMatters.Survey.Dispersion.StrongByzTokenCompile

@[expose] public section

/-!
# A strong-Byzantine rooted dispersion program over `model_strong_byzantine` (subtask of hub task 423)

The row `obligation_Molla2021ByzantineGraphs_strong_byzantine_0` ([Molla2021ByzantineGraphs]
Thm 6 p. 18: dispersion in `O(n^3)` synchronous rounds with at most `⌊n/4 − 1⌋` strong Byzantine
robots from a gathered start; audit hub task 215, accepted at `b8973472`) is proved in
`Survey/Dispersion/Rows/StrongByzantine.lean` from the theorem below.  It asks for **one uniform
program** of the variant `strong_byzantine` (`axes_strong_byzantine`: synchronous, local
communication, unique labels below `k + k²`, connected anonymous graph, at most one strong
Byzantine agent, which may report any light and label and jump anywhere) that, on every admitted
instance whose start is **rooted** (`Graphs.Rooted w.start`) with `k = n` and `n ≥ 8` (the
source's `f ≤ ⌊n/4 − 1⌋` at the budget `f = 1`), disperses the good agents (the model's
`Solves`, which includes `RegBoundedOn`: honest registers bounded on the instance), within
`1024 n³ + 1024` rounds, a uniform bound (`timeBounded`).  The memory is not bounded by the row
(`Bound.finite`).

A design that meets it (posted on hub task 423): at round 0 every light is the initial one, so the
co-located multiset gives `n` and the true labels; each honest agent takes its rank `r` among the
labels.  Ranks `< n/2` form the explorer group A, the others the token group B (each has at least
three honest agents).  The groups are recognised by role fields in the lights; a group is "present"
only when at least two lights of its role agree (one Byzantine light can never reach two).  A builds
the map of the anonymous port graph with B as an unforgeable movable token (B moves only on the
instruction of two agreeing A lights): for each unexplored port `(v, p)`, A carries B through `p`,
leaves it, walks back by the arrival port and tours the known spanning tree checking for the token
(`O(n)` moves), then fetches B: `O(n)` rounds per port, `O(n³)` in all.  Then A, carrying B, tours
the map and settles the agent of rank `r` at map node `r` (B's agents first).  Registers clamp
every value read from another light to the range fixed at round 0, so they stay bounded.  Any other
program meeting the statement is equally good.

**Proof (hub task 511, split 21 Nov 2026).**  The program is split into an engine-free half and
an engine half: `StrongByzTokenExplorer.exists_correct` (subtask 525: a token explorer, one agent
with one movable token, halts within `256 n³ + 256` steps with a settling tour of `n` distinct
nodes) and `StrongByzTokenCompile.sb_of_explorer` (subtask 526: every correct token explorer
compiles into the program, A running the explorer two rounds per step, B the token).

| source | Lean name | status |
|---|---|---|
| [Molla2021ByzantineGraphs] Thm 6 p. 18 (rooted, `k = n ≥ 8`, `f = 1`; `O(n³)` rounds), as one uniform program of the model | `sb_rooted_solver` | PROVED (from subtasks 525 `exists_correct` and 526 `sb_of_explorer`, both sorry-free; axioms propext, Classical.choice, Quot.sound) |
-/

namespace MobilityMatters.Survey.Dispersion.StrongByzTokenSolver

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

/-- **A strong-Byzantine rooted dispersion program**: one uniform program of
`axes_strong_byzantine` that, on every admitted instance with a rooted start, `k = n` and
`n ≥ 8`, disperses the good agents within `1024 n³ + 1024` rounds (a uniform bound). -/
theorem sb_rooted_solver :
    ∃ alg : (partsOf axes_strong_byzantine familyGoal).UniformAlgo,
      ∀ w : GraphAgentInstance,
        (partsOf axes_strong_byzantine familyGoal).instanceOk axes_strong_byzantine w →
        MobilityMatters.Graphs.Rooted w.start → w.team = w.n → 8 ≤ w.n →
        (composeU axes_strong_byzantine familyGoal false
          (partsOf axes_strong_byzantine familyGoal)).Solves alg w ∧
        (composeU axes_strong_byzantine familyGoal false
          (partsOf axes_strong_byzantine familyGoal)).time alg w ≤ 1024 * w.n ^ 3 + 1024 ∧
        (composeU axes_strong_byzantine familyGoal false
          (partsOf axes_strong_byzantine familyGoal)).timeBounded alg w := by
  obtain ⟨X, hX⟩ := StrongByzTokenExplorer.exists_correct
  exact StrongByzTokenCompile.sb_of_explorer X hX

end MobilityMatters.Survey.Dispersion.StrongByzTokenSolver
