module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Problems.Other

@[expose] public section

/-!
# Advice: a common binary string given to every agent by an oracle (hub tasks #1645 and #834)

Shared generic core of the two advice tasks (coordinator ruling of 4 Dec 2026: one definition, the
second lander imports it).  It is **not** the designer-advice axis `Advice = none | ports | labels`
of `Assemble/GraphAgents/Core.lean` (port or node labels chosen by a designer, [Ilcinkas2008Ports]),
which it leaves untouched, and not `Help.advice` of the same file.

The reading ([Devismes2026Homonymous], p.3): "common knowledge K is a piece of information, called
advice, that is initially given to all agents ... a single binary string (possibly empty) that is
computed by an oracle O knowing IS(L) ... The length of the binary string ... will be called the
size of K"; the agents "have no limitations on the amount of memory".  So:

* an **advised algorithm** of a model `M` is a family `prog : List Bool → M.Algo` of programs, one
  per advice string, with an oracle `oracle : M.World → List Bool`; on the instance `w` the team
  runs `prog (oracle w)`.  One program runs for the whole team, so every agent gets the same `K`
  (it enters the agents' first view through the program's initial state and light);
* the **size of the advice** is `adviceSize a w = (oracle w).length`, a measure **separate** from
  the memory `bits` (the source counts it separately);
* `Model.withAdvice M` is the model whose algorithms are the advised algorithms of `M`; every field
  of `M` is forwarded explicitly (contract-vetting interface note 6, 4 Dec 2026), the per-run fields
  evaluated at the run `prog (oracle w)`;
* `noAdvice alg` (the empty advice everywhere, the program `alg` for every string) recovers `M`:
  `withAdvice_noAdvice`.

**Deviation (declared).**  The source's oracle knows the initial situation IS(L), which includes
each agent's wake-up round; here the oracle sees the instance `w : M.World` only (wake-up rounds,
where a model has them, belong to the run, not to the world).  The Lean oracle therefore knows at
most what the source's does: an upper bound proved here is a stronger statement than the source's,
and it is harmless for [Devismes2026Homonymous] Thm 4.1, whose advice depends only on the
multiplicity index `μ`.

| Source | Lean name | Status |
|---|---|---|
| Devismes2026Homonymous §1.2, p. 3 (oracle and common advice size) | `Model.withAdvice`, `AdvisedAlgo.adviceSize` | DEFINED (world-only oracle) |
| Empty-advice specialization | `withAdvice_noAdvice` | PROVED |

The team of the family is fixed (`sameTeam`), and `agents` and `colours` (measures of the algorithm
alone) are read at the empty string; the per-instance `teamAt` and `coloursAt` are read at the run.
-/

namespace MobilityMatters.Formalization

/-- **An advised algorithm** of the model `M`: one program `prog K` per advice string `K` (the
decoder, uniform: fixed before the instance), the oracle that computes the advice from the
instance, and the team the family declares, which does not depend on the advice. -/
structure AdvisedAlgo (M : Model) where
  /-- the program the agents run after reading the advice `K` -/
  prog : List Bool → M.Algo
  /-- the oracle: the advice given to every agent on the instance -/
  oracle : M.World → List Bool
  /-- the team the program declares does not depend on the advice -/
  sameTeam : ∀ K, M.agents (prog K) = M.agents (prog [])

namespace AdvisedAlgo

variable {M : Model}

/-- The algorithm run on the instance `w`: the program for the advice the oracle gives. -/
def run (a : AdvisedAlgo M) (w : M.World) : M.Algo := a.prog (a.oracle w)

/-- **The size of the advice** on the instance: the length of the binary string. -/
def adviceSize (a : AdvisedAlgo M) (w : M.World) : ℕ := (a.oracle w).length

end AdvisedAlgo

/-- **No advice**: the program `alg` for every string, and the empty string everywhere. -/
def noAdvice {M : Model} (alg : M.Algo) : AdvisedAlgo M :=
  ⟨fun _ => alg, fun _ => [], fun _ => rfl⟩

/-- **The model with advice**: the algorithms are the advised algorithms of `M`; on `w` they are
read at the run `prog (oracle w)`.  Every field of `Model` is set explicitly. -/
def Model.withAdvice (M : Model) : Model where
  assumptions := M.assumptions
  World := M.World
  Algo := AdvisedAlgo M
  goal a w := M.goal (a.run w) w
  Solves a w := M.Solves (a.run w) w
  team := M.team
  size := M.size
  edges := M.edges
  degree := M.degree
  agents a := M.agents (a.prog [])
  colours a := M.colours (a.prog [])
  bits a w := M.bits (a.run w) w
  time a w := M.time (a.run w) w
  cost a w := M.cost (a.run w) w
  admits a w := M.admits (a.run w) w
  timeBounded a w := M.timeBounded (a.run w) w
  teamAt a w := M.teamAt (a.run w) w
  coloursAt a w := M.coloursAt (a.run w) w
  diameter := M.diameter
  minLabel := M.minLabel
  labelSpace := M.labelSpace
  startDistance := M.startDistance
  knownBound := M.knownBound
  realParam := M.realParam
  moves a w := M.moves (a.run w) w
  movesBounded a w := M.movesBounded (a.run w) w

namespace Model.withAdvice

variable (M : Model) (a : AdvisedAlgo M) (w : M.World)

/-! ### Field forwarding (`rfl`) -/

@[simp] theorem assumptions_eq : M.withAdvice.assumptions = M.assumptions := rfl
@[simp] theorem world_eq : M.withAdvice.World = M.World := rfl
@[simp] theorem algo_eq : M.withAdvice.Algo = AdvisedAlgo M := rfl
@[simp] theorem goal_eq : M.withAdvice.goal a w = M.goal (a.run w) w := rfl
@[simp] theorem solves_eq : M.withAdvice.Solves a w = M.Solves (a.run w) w := rfl
@[simp] theorem team_eq : M.withAdvice.team w = M.team w := rfl
@[simp] theorem size_eq : M.withAdvice.size w = M.size w := rfl
@[simp] theorem edges_eq : M.withAdvice.edges w = M.edges w := rfl
@[simp] theorem degree_eq : M.withAdvice.degree w = M.degree w := rfl
@[simp] theorem agents_eq : M.withAdvice.agents a = M.agents (a.prog []) := rfl
@[simp] theorem colours_eq : M.withAdvice.colours a = M.colours (a.prog []) := rfl
@[simp] theorem bits_eq : M.withAdvice.bits a w = M.bits (a.run w) w := rfl
@[simp] theorem time_eq : M.withAdvice.time a w = M.time (a.run w) w := rfl
@[simp] theorem cost_eq : M.withAdvice.cost a w = M.cost (a.run w) w := rfl
@[simp] theorem admits_eq : M.withAdvice.admits a w = M.admits (a.run w) w := rfl
@[simp] theorem timeBounded_eq : M.withAdvice.timeBounded a w = M.timeBounded (a.run w) w := rfl
@[simp] theorem teamAt_eq : M.withAdvice.teamAt a w = M.teamAt (a.run w) w := rfl
@[simp] theorem coloursAt_eq : M.withAdvice.coloursAt a w = M.coloursAt (a.run w) w := rfl
@[simp] theorem diameter_eq : M.withAdvice.diameter w = M.diameter w := rfl
@[simp] theorem minLabel_eq : M.withAdvice.minLabel w = M.minLabel w := rfl
@[simp] theorem labelSpace_eq : M.withAdvice.labelSpace w = M.labelSpace w := rfl
@[simp] theorem startDistance_eq : M.withAdvice.startDistance w = M.startDistance w := rfl
@[simp] theorem knownBound_eq : M.withAdvice.knownBound w = M.knownBound w := rfl
@[simp] theorem realParam_eq (p : RealParam) : M.withAdvice.realParam p w = M.realParam p w := rfl
@[simp] theorem moves_eq : M.withAdvice.moves a w = M.moves (a.run w) w := rfl
@[simp] theorem movesBounded_eq : M.withAdvice.movesBounded a w = M.movesBounded (a.run w) w := rfl

/-- The team of the advised algorithm is the team of each of its programs. -/
theorem agents_prog (K : List Bool) : M.withAdvice.agents a = M.agents (a.prog K) :=
  (a.sameTeam K).symm

end Model.withAdvice

/-! ### No advice recovers the model -/

@[simp] theorem noAdvice_run {M : Model} (alg : M.Algo) (w : M.World) :
    (noAdvice alg).run w = alg := rfl

@[simp] theorem adviceSize_noAdvice {M : Model} (alg : M.Algo) (w : M.World) :
    (noAdvice alg).adviceSize w = 0 := rfl

/-- **The defaults recover the current reading**: with no advice, every field of `withAdvice M`
is the field of `M` at the program. -/
theorem withAdvice_noAdvice (M : Model) (alg : M.Algo) (w : M.World) :
    M.withAdvice.goal (noAdvice alg) w = M.goal alg w ∧
    M.withAdvice.Solves (noAdvice alg) w = M.Solves alg w ∧
    M.withAdvice.agents (noAdvice alg) = M.agents alg ∧
    M.withAdvice.colours (noAdvice alg) = M.colours alg ∧
    M.withAdvice.bits (noAdvice alg) w = M.bits alg w ∧
    M.withAdvice.time (noAdvice alg) w = M.time alg w ∧
    M.withAdvice.cost (noAdvice alg) w = M.cost alg w ∧
    M.withAdvice.admits (noAdvice alg) w = M.admits alg w ∧
    M.withAdvice.timeBounded (noAdvice alg) w = M.timeBounded alg w ∧
    M.withAdvice.teamAt (noAdvice alg) w = M.teamAt alg w ∧
    M.withAdvice.coloursAt (noAdvice alg) w = M.coloursAt alg w ∧
    M.withAdvice.moves (noAdvice alg) w = M.moves alg w ∧
    M.withAdvice.movesBounded (noAdvice alg) w = M.movesBounded alg w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An algorithm solves every admitted instance of `M` iff, given no advice, it solves every
admitted instance of `withAdvice M`. -/
theorem withAdvice_noAdvice_solves_iff (M : Model) (alg : M.Algo) :
    (∀ w, M.withAdvice.admits (noAdvice alg) w → M.withAdvice.Solves (noAdvice alg) w) ↔
      ∀ w, M.admits alg w → M.Solves alg w :=
  Iff.rfl

/-! ### Bridge to `Problems.WithAdvice` (Problems/Other.lean) -/

/-- **The run of an advised algorithm is an algorithm with advice** in the sense of
`Problems.WithAdvice`, of any size bounding the advice it gives. -/
theorem AdvisedAlgo.problemsWithAdvice {M : Model} (a : AdvisedAlgo M) {s : ℕ}
    (h : ∀ w, a.adviceSize w ≤ s) : Problems.WithAdvice a.run s :=
  ⟨a.oracle, a.prog, h, fun _ => rfl⟩

/-- No advice is advice of size `0`. -/
theorem noAdvice_problemsWithAdvice {M : Model} (alg : M.Algo) :
    Problems.WithAdvice (noAdvice alg).run 0 :=
  (noAdvice alg).problemsWithAdvice fun _ => le_rfl

/-- **Conversely**, an instance-indexed family of algorithms with advice of size `s` in the sense
of `Problems.WithAdvice` is the run of an advised algorithm whose advice has size at most `s`, in a
model whose team measure `agents` does not depend on the algorithm (as in the team-from-instance
models, where it is `0`). -/
theorem AdvisedAlgo.of_problemsWithAdvice {M : Model} (f : M.World → M.Algo) {s : ℕ}
    (hf : Problems.WithAdvice f s) (hteam : ∀ x y : M.Algo, M.agents x = M.agents y) :
    ∃ a : AdvisedAlgo M, (∀ w, a.run w = f w) ∧ ∀ w, a.adviceSize w ≤ s := by
  obtain ⟨oracle, prog, hsize, hrun⟩ := hf
  exact ⟨⟨prog, oracle, fun _ => hteam _ _⟩, fun w => (hrun w).symm, hsize⟩

end MobilityMatters.Formalization
