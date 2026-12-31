module

public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.Once
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.OnceKnownN
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.RotorRouter
public import MobilityMatters.Formalization.Framework.NodeColours

@[expose] public section

/-!
# Statement preview: colour bounds of `exploration-recolourable` (task #58, step 2a, 16 Nov 2026)

NOT GENERATED.  The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator)
for the four rows the coordinator approved (APPROVAL #58 (1/3)-(3/3), notes of 15 Nov 2026, as
corrected by FOLLOW-UP #58 (a)-(d) and (e)-(g), 16 Nov 2026),
into `Formalization/Claims/ExplorationRecolourable/{OnceKnownN,RotorRouter,Once}.lean`,
namespace `Claims.exploration_recolourable`.  They are written here in the namespace
`Previews.exploration_recolourable` so that they do not clash with the generated names.  They
are statements only: no proof is given (status STATED ONLY).

**Colour counts** follow the survey and the existing rows of the family: they count the initial
colour `c_0`.  [Bockenhauer2023Inports] p.5 uses the colours `{1, …, n_c}` with `0` meaning
uncoloured ("we must have `c1 = c0` unless `c0 = 0`"; "Initially, all vertices are uncolored,
that is, have color 0"), so the survey's number is the paper's plus one.

The family has no generated model: every row is stated over an abstract `M : Model` with
`hassumptions`, as the existing rows are, so no variant model is touched and every existing
declaration of the family stays IDENTICAL.  The rotor-router rows take
`(M : ModelWithNodeColours)` in place of `(M : Model)` (`Formalization/Framework/NodeColours.lean`,
new, additive): the per-node quantities are part of the model, with no separate argument
(FOLLOW-UP (a)).

**Explicit readings, no `ClaimT`/`ClaimTOn`/`QuestionOnT`** (FOLLOW-UP (e)-(g)).  Those shapes
bound the measures only on the instances the algorithm admits (`Covers` includes `M.admits`), so an
algorithm that admits a few easy graphs could meet or escape them.  The sources' algorithms
explore **every** graph (of size `n`, where `n` is known).  Every half below therefore quantifies
over exploration of all graphs (of size `n`), written `M.admits alg w ∧ M.Solves alg w` for every
such `w`: as the conclusion of an upper half and as the hypothesis of a lower half.

**Oblivious agents.**  [Bockenhauer2023Inports] p.5: "The agent has no persistent memory";
[Menc2017Rotor] Obs. 1.1 is about "an oblivious agent".  Every half is read over oblivious agents,
`M.bits alg w = 0`: as a conclusion in the upper halves (the algorithm is oblivious) and as a
hypothesis in the lower halves (the bound is claimed for oblivious agents only, not for agents
with memory).

| entry | source | Lean | status |
|---|---|---|---|
| once-known-n, optimality colours | [Bockenhauer2023Inports] Thm 5 p.17 (upper), Thm 6 p.20 (lower) | `obligation_optimal_colours_once_known_n` | STATED ONLY |
| rotor-router, lower bound 0 (colours) | [Menc2017Rotor] Obs. 1.1 p.2 | `obligation_lb_Menc2017Rotor_rotor_router_0` | STATED ONLY |
| rotor-router, optimality colours | [Menc2017Rotor] Obs. 1.1 p.2, remark p.3; [Yanovski2003Ant] | `obligation_optimal_colours_rotor_router` | STATED ONLY |
| once, optimality colours ("exactly n") | [Bockenhauer2023Inports] Thm 3 p.12 (upper), Thm 4 p.15 (lower) | `obligation_optimal_colours_once` | STATED ONLY |

**Scope notes** (second-pass reading against the PDFs, 16 Nov 2026).
* once-known-n: the exact minimum (`n-2` or `n-1` counting `c_0`) stays open, as the survey
  records; the row states both recorded sides, each in its paper's scope (`n ≥ 5` for Thm 5,
  `n ≥ 3` for Thm 6).  The algorithm may depend on `n` because `n` is known: both halves are
  stated per size.  The upper half asks for an algorithm that explores every graph of size `n`
  with at most `n - 1` colours (counting `c_0`) on each and no memory, and for a graph of size `n`
  to exist; the lower half says that every oblivious algorithm that explores every graph of size
  `n` uses at least `n - 2` colours (counting `c_0`) on some graph of size `n`.  At `n = 3` the
  lower half says only `1 ≤ coloursAt`, as Thm 6 (`n - 3 = 0`) says nothing there.
* rotor-router: the quantity is the state budget at a node of degree `d`, not the colours used
  in one run (APPROVAL change C1).  Obs. 1.1 says `M_w ≥ log₂ d` for "an oblivious agent [that]
  explores all graphs", i.e. `d ≤ 2^{M_w} = |S_w|`.  The upper side is the rotor-router: a pointer with
  `deg(v)` values (Menc p.3, "increment the value `w(v)` modulo `deg(v)`"; [Yanovski2003Ant]),
  exploring every graph; `max · 1` admits the single state of an isolated node.  The optimality
  row is the lower-bound row conjoined with the upper side, so the halves cannot drift apart.
  A future model of the family must show that its rotor-router admits every instance.
* once: the upper half (Thm 3) asks for one oblivious algorithm (DFS) that explores every graph
  with at most `size w` colours (counting `c_0`) on each.  The lower half (Thm 4) is uniform over
  sizes, assumes an oblivious algorithm that explores every graph, and says "there is a graph",
  not "every graph"; `n = 1` is only the `c_0` convention and is excluded.  A per-size lower
  bound would contradict Thm 5, so none is stated.
-/

namespace Previews

open MobilityMatters.Formalization

namespace exploration_recolourable

open Claims.exploration_recolourable

/-- **Survey optimality**: the measure `colours` of the variant "Once-colourable nodes, $n$
known" is tight.  The survey writes "$n-2$ versus $n-1$: an additive gap of one colour".

Upper half, [Bockenhauer2023Inports] Theorem 5 (p.17): "For every `n ≥ 5` there is an algorithm
that successfully explores all graphs of size exactly `n` and that uses on each such graph at
most `n − 2` colors" (`n - 1` counting `c_0`).  Reading: for every `n ≥ 5` some algorithm explores
every graph of size `n` (admits and solves it), uses at most `n - 1` colours (counting `c_0`) and
no memory on each, and a graph of size `n` exists.

Lower half, [Bockenhauer2023Inports] Theorem 6 (p.20): "For every algorithm Alg and for every
natural number `n` such that Alg explores all graphs of size `n` there is a graph `G` of size `n`
such that Alg uses at least `n − 3` colors on `G`" (`n - 2` counting `c_0`).  Reading: for every
`n ≥ 3`, every oblivious algorithm (`bits = 0` on the size-`n` graphs, p.5 "no persistent
memory") that explores every graph of size `n` uses at least `n - 2` colours (counting `c_0`) on
some graph of size `n`.

The exact minimum stays open. -/
def obligation_optimal_colours_once_known_n (M : Model)
    (hassumptions : M.assumptions = assumptions_once_known_n) : Prop :=
  (∀ n : ℕ, 5 ≤ n → ∃ alg : M.Algo, (∃ w, M.size w = n) ∧
    ∀ w, M.size w = n →
      M.admits alg w ∧ M.Solves alg w ∧ M.coloursAt alg w ≤ n - 1 ∧ M.bits alg w = 0) ∧
  (∀ n : ℕ, 3 ≤ n → ∀ alg : M.Algo,
    (∀ w, M.size w = n → M.admits alg w ∧ M.Solves alg w) →
    (∀ w, M.size w = n → M.bits alg w = 0) →
    ∃ w, M.size w = n ∧ n - 2 ≤ M.coloursAt alg w)

/-- **Survey lower bound [Menc2017Rotor]** on the measure `colours`: at least
$\deg(v)$ at each node $v$.  Bottleneck: port addressing.

[Menc2017Rotor] Observation 1.1 (p.2): "If an oblivious agent explores all graphs in the model
with unknown inport, then `M_w ≥ log₂ d` holds for any node with degree `d`", that is
`|S_w| = 2^{M_w} ≥ d`, with `S_w = {0, …, 2^{M_w} − 1}` the states of the node (p.2):
every algorithm that explores every graph (admits and solves every instance) has at least
`deg(v)` states at every node `v` of every instance. -/
def obligation_lb_Menc2017Rotor_rotor_router_0 (M : ModelWithNodeColours)
    (hassumptions : M.assumptions = assumptions_rotor_router) : Prop :=
  ∀ alg : M.Algo, (∀ w, M.admits alg w ∧ M.Solves alg w) →
    ∀ w (v : M.Node w), M.deg w v ≤ M.states alg (M.deg w v)

/-- **Survey optimality**: the measure `colours` of the variant "Rotor-router: a pointer in every
node" is tight.  The survey writes "$\deg(v)$ colours per node, the minimum".

Lower side: [Menc2017Rotor] Observation 1.1 (p.2), as in
`obligation_lb_Menc2017Rotor_rotor_router_0`.  Upper side: the rotor-router [Yanovski2003Ant],
a pointer with `deg(v)` values at each node; [Menc2017Rotor] p.3: "increment the value `w(v)`
modulo `deg(v)`", "which is the smallest possible by Observation 1.1".  The algorithm explores
every graph (admits and solves every instance), uses no agent memory, and has at most
`max (deg v) 1` states at every node. -/
def obligation_optimal_colours_rotor_router (M : ModelWithNodeColours)
    (hassumptions : M.assumptions = assumptions_rotor_router) : Prop :=
  obligation_lb_Menc2017Rotor_rotor_router_0 M hassumptions ∧
  ∃ alg : M.Algo, (∀ w, M.admits alg w ∧ M.Solves alg w) ∧ (∀ w, M.bits alg w = 0) ∧
    ∀ w (v : M.Node w), M.states alg (M.deg w v) ≤ max (M.deg w v) 1

/-- **Survey optimality**: the measure `colours` of the variant "Once-colourable nodes, any
graph" is tight.  The survey writes "Exactly $n$ (counting $c_0$)".

Upper half, [Bockenhauer2023Inports] Theorem 3 (p.12): "DepthFirstSearch is correct and uses at
most `n − 1` colors" (`n` counting `c_0`).  Reading: some algorithm explores every graph (admits
and solves it), uses at most `size w` colours (counting `c_0`) on each graph `w`, and no memory.

Lower half, [Bockenhauer2023Inports] Theorem 4 (p.15): "For every algorithm Alg that successfully
explores all graphs and for every natural number `n` there is a graph `G` of size `n` such that
Alg uses at least `n − 1` colors to explore `G`" (`n` counting `c_0`).  Reading: every oblivious
algorithm (`bits = 0`, p.5 "no persistent memory") that explores every graph uses, for every
`n ≥ 2`, at least `n` colours (counting `c_0`) on some graph of size `n`; `n = 1` is excluded
(only the `c_0` convention). -/
def obligation_optimal_colours_once (M : Model)
    (hassumptions : M.assumptions = assumptions_once) : Prop :=
  (∃ alg : M.Algo, ∀ w,
    M.admits alg w ∧ M.Solves alg w ∧ M.coloursAt alg w ≤ M.size w ∧ M.bits alg w = 0) ∧
  ∀ alg : M.Algo, (∀ w, M.admits alg w ∧ M.Solves alg w) → (∀ w, M.bits alg w = 0) →
    ∀ n : ℕ, 2 ≤ n → ∃ w, M.size w = n ∧ n ≤ M.coloursAt alg w

end exploration_recolourable

end Previews
