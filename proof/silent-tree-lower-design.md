# W8: a deterministic design for the count-blind tree lower bound

Date: 6 November 2026. Scope: design sub-agent; no generated row is discharged by
this report. The finite adversary below gives a mathematical proof with explicit
constants. A small local noninterference module is supplied separately; the tree,
prefix transport, potential argument and row bridge remain to be ported.

**Design verdict:** use the source's tree on `n = k² + k` nodes, for the unbounded
subfamily `k = 4s + 1`, `s ≥ 8`. A deterministic choice of the continuation ports
forces coverage time at least `k s`; a concrete offline return plan takes at most
`4k`. Thus `k · opt ≤ 20 · time` whenever time is bounded. The constant in
`CompetitiveLower` can be **20**, independent of both the program and `N`.
No probability theory, Chernoff estimate, assumption that labels behave alike,
or assumption that each agent eventually explores the tree is needed.

## 1. The model

Read: repository `AGENTS.md`, W8 of `proof/replan-2026-11-06.md`,
`Survey/CollaborativeExploration/{Models,TreeClaims,TeamShapes,TreeSilentCompetitive,TreeSilentPrecondition}.lean`,
`Assemble/{GraphAgents,GraphAgentsTeam,CollaborativeExploration}.lean`, and
`Formalization/{Claims,CollaborativeBounds,TeamFromInstance}.lean`, all Lean
paths under `MobilityMatters/`.

Use these abbreviations in the future adversary module (inside a noncomputable
section, with the corresponding namespaces open):

```lean
abbrev ax := axes_tree_silent
abbrev M := model_tree_silent
def μ : CollaborativeBounds.Measures M := measures ax (by decide)
def MR := M.onPrograms countBlindClass
def μR : CollaborativeBounds.Measures MR := μ.onPrograms countBlindClass
```

`M` reduces to `assembleUniform ax collaborativeExplorationGoal`. Its algorithm
type is `UniformGraphAlgorithm ax`. `MR.Algo` is the further subtype satisfying
`countBlindClass`; the world type and all time and team measures are preserved.
In particular, `MR.teamAt a w = w.team`. The required conclusion is exactly

```lean
CompetitiveLower (M.onPrograms countBlindClass)
  (μ.onPrograms countBlindClass)
```

Unfolded, it is

```lean
∀ a : (M.onPrograms countBlindClass).Algo,
  (∀ w, M.admits a.1 w → M.Solves a.1 w) →
  ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ w opt,
    M.admits a.1 w ∧ N ≤ w.team ∧
    offlineTime w = some opt ∧ 0 < opt ∧
    (¬ M.timeBounded a.1 w ∨ w.team * opt ≤ C * M.time a.1 w)
```

Here `offlineTime` is **`Assemble.CollaborativeExploration.offlineTime`**, not
an informal asymptotic proxy for it. Its `OfflinePlan` starts at `w.start`, and
each round an agent stays or traverses one edge. `OfflineBound w T` asks for
coverage by `T`. It does not ask for return or detection.

The operational facts relevant to the proof are:

* FSYNC; fault-free; all agents start at one root. Choose the allowed simultaneous
  execution even though the axes' start field is `delay`.
* The instances have unique agent labels. Choose `w.labels i = i.val`; retain
  each label throughout its own comparisons. There is no comparison between two
  different labels' states or actions.
* A uniform Compute sees its own state, light, label and register, its entry
  register, degree, the **whole arrival-port function**, the whiteboard, and the
  other-agent fields. `CountBlind` erases `others` and `extra` from Compute.
  Whiteboards are zero by `ExecOk` for this variant.
* `CountBlind` does not constrain the output channel. This is harmless here:
  collaborative coverage and movement do not read that channel.
* The assembled collaborative goal is coverage. In particular,
  `GraphAgentGoal.holdsAt ax collaborativeExplorationGoal e t` reduces to
  `Specs.TeamExploresBy (agentPosition e) t`, including under `termination = return_`.
  CHOOSE-NEXT is consequently a valid solver of this actual model.
* If there is no uniform time bound, `M.time` has a default zero. Never prove a
  numerical lower bound about that zero. Use the left disjunct of
  `CompetitiveLower`; the numerical argument assumes `timeBounded`.

We prove a delay in **first coverage**, so the result would also apply to a
stronger requirement to return or detect completion. We upper-bound the current
coverage optimum by a plan that does return; this is the safe direction of the
comparison.

## 2. The literature

This is a port and elementary derandomisation of a known theorem, with no
novelty claim. The local primary source is
`../MobilityMatters/papers/Fraigniaud2006Collective.pdf`,
read with `pdftotext -layout`: §1.1, related work, §5 and Theorem 5.1, printed
pp. 167–169 and 176. The source permits distinct identifiers and explicitly
unions the bad events over all robots. Its random choices are a proof of
existence of a deterministic hard tree, not random bits of the algorithm.

| Paper | Model and result relevant here | Does it supply this lower bound? |
|---|---|---|
| Fraigniaud, Gąsieniec, Kowalski, Pelc, *Collective tree exploration*, Networks 48(3), 166–177 (2006), [DOI](https://doi.org/10.1002/net.20127) | Synchronous agents rooted at one node, distinct identifiers, anonymous nodes, arbitrary local ports. Without communication an agent learns only its own port route and degrees. Theorem 5.1 proves overhead Ω(k), using the `k²+k`-node tree and a Chernoff/union-bound existence proof. The final comparison uses tours returning to the root. | Yes for the source's count-blind information restriction. It does not establish the lower bound for agents that sense co-location counts. The argument below also handles the engine's additional advance knowledge of arrival ports. |
| Same authors, LATIN 2004, pp. 141–151 | Preliminary version, identified in the journal article and [DBLP's LATIN proceedings record](https://dblp.org/db/conf/latin/latin2004.html). | Bibliographic cross-check only; use the journal theorem and model, not an unchecked transfer from the conference text. |
| Cosson, Massoulié, Viennot, *Breadth-First Depth-Next* (2023), [arXiv](https://arxiv.org/abs/2301.13307) | Rooted synchronous exploration and return, shared information in the main model; its extensions retain communication. Local PDF abstract, model and related work were read. | No replacement for the count-blind lower bound; a communicating upper algorithm does not imply a count-blind one. |
| Cosson, Massoulié, *Polylogarithmic Collective Tree Exploration* (2026), [arXiv v1](https://arxiv.org/abs/2609.26789v1) | Unrestricted communication; asynchronous move bounds and an O(log² k) synchronous competitive upper bound. Local PDF abstract, introduction, theorems and related work were read. | Does not contradict or remove the silent lower bound: its information model is stronger. |

Searches were made on arXiv, DBLP, Semantic Scholar and Google Scholar, including
2026 forward work. DBLP search results confirmed the journal/conference entries;
the individual journal record could not be fetched. Direct Semantic Scholar and
Google Scholar result pages could not be fetched, and their citation lists were
not audited exhaustively. No thesis search result was relied on. This limits any
claim of exhaustive bibliographic coverage, but not attribution of the theorem
whose full journal proof was available locally. Confidence in the source/model
match for the **restricted** row: high.

## 3. The method

### 3.1. Fix the program first; then choose ports

Fix any count-blind uniform program `u`. For each `s ≥ 8`, set

```text
k = 4s + 1             m = k - 1 = 4s
b = k + 1 = 4s + 2     q = b/2 = 2s + 1
port capacity D = k + 2
H = k s - 1
```

The source's underlying unlabelled tree is fixed: a main branch
`v₀, v₁, …, v_m`, rooted at `v₀`, with **k extra leaf children at each of its k
main nodes**. Thus it has `k + k²` nodes. Each main node before `v_m` has `b`
children, one of which continues the main branch. `v_m` has `k` leaf children.
The maximum degree is `k+2`.

At every non-root node give the parent edge local port `0`. Child ports at the
root are `0,…,b-1`; at a non-root main node before `v_m` they are `1,…,b`.
The adversary chooses a slot `c_j ∈ Fin b` for the continued child of `v_j`,
`0 ≤ j < m`. Write `σ` for this word of continuation slots. The other slots
lead to the k leaves. The bottom main node's child ports are `1,…,k`.

Every child edge has arrival port zero. The reverse port of a non-root node's
parent edge is the chosen exit port at its parent. Complete **invalid** ports
by `nbr x p = x` and `rev x p = 0`. This matters because the engine's action
type permits `leave p` for every `p : Fin D`, and its move function itself has
no valid-port guard. Such an action must not be allowed to teleport across the
tree. With this completion it merely stays.

In particular, changing the continued slot or a suffix cannot reveal the
continued child through the arrival-port function at its parent: that entire
function is already fixed, with zero on all child ports. On the parent port it
depends only on the earlier prefix. The values on invalid ports are fixed too.

The word `σ` is selected after `u` and `s` are fixed. The completed instance is
a single static tree, and one port numbering works against **all k labels**.
There is no later change to an edge during a run.

### 3.2. Finite dummy runs and ranks

For a prefix `p = [c₀,…,c_{j-1}]`, build a dummy tree `U(p)` containing the
already fixed main nodes through `v_j`, but make **all b children of `v_j`
leaves**. All earlier ports have their fixed values; use the same `D = k+2`.
This is a finite tree, with `1+(j+1)b` nodes. Its different node count is not an
input to `u`. Its root, labels and initial local memory are the same.

For each label `i < k`, run that agent on `U(p)` through time **H**, ignoring
other agents. Record the order of its first visits to the b frontier children.
Append every unvisited slot in increasing slot order. This gives a permutation
whose zero-based rank function is

```text
rank(p,i) : Fin b ≃ Fin b       -- slot ↦ its rank
```

An implementation may equivalently sort the slots by `(firstVisitTime, slot)`,
using `H+1` as the time of an unvisited slot. Every genuinely visited slot has
a distinct first-visit time. Hence, if slot `c` is visited by H and has rank at
least q, at least q **distinct children were actually visited earlier**; no
appended unvisited slot can precede it.

This construction uses only finite traces of length `H+1`. It works even if an
agent never reaches `v_j`, waits forever, leaves and returns to earlier levels,
or never probes some children. Such an agent's ranks still form a permutation.
Do not assume an individual agent is a solver just because its team is.

### 3.3. The required indistinguishability lemma

**Local lemma.** For a count-blind program, equal internal states and equal
`entry`, `degree`, `arrival`, `own` and `board` fields imply equal Compute
results. This includes the own label and register; there is no bound on their
values. Apply `CountBlind` to both views and compare the erased views.
The read-only-label normalization `computeFixed` also preserves equality.

Consequently an agent on a zero-whiteboard FSYNC run evolves independently of
other agents' positions and memories. This is an actual equality of its
position/light/state triple, not merely equality of its selected port.

**Prefix lemma.** Fix `p`, a continuation `c`, a final completion with that
prefix, and one label. Match the nodes of `U(p)` to the prefix and frontier
children of the completed tree, by their port routes. Before the first visit
to child `c`, the two runs have identical local states and matched positions.
The equality extends to the state and light **at the first arrival**, because
the arrival was computed at the parent; observations of the different child
degree occur only in its next Compute.

Proof: induction on rounds before that arrival. Outside child `c`, degrees,
the whole reverse-port functions, zero boards and next nodes for every action
match. The program reads no node name or graph cardinality. The local lemma
erases the potentially different meetings with other agents. Child `c` is the
only boundary where the degree or outgoing edges can first differ. This is a
single-agent induction with its label fixed, repeated for all k labels.

In particular, if the real first arrival at this continued child is by H,
its slot's dummy rank and all earlier probes are valid for the real run.
Suffix choices are not available in the dummy trace and cannot influence that
prefix trace.

The separate module
`MobilityMatters/Survey/CollaborativeExploration/TreeSilentIndistinguishability.lean`
proves the local Compute, same-graph round, and same-graph full-run statements.
The cross-tree boundary induction just described remains a proposed lemma.

### 3.4. Replace Chernoff and the union bound by an integer potential

Call stage j **late for label i** if

```text
q ≤ rank([c₀,…,c_{j-1}],i)(c_j).
```

Let `d_i(j)` be its number of late stages among the j chosen stages; let
`e_i(j) = j-d_i(j)` be its number of early stages. Maintain the integer weights

```text
W_i(j) = 2 ^ e_i(j),       Φ_j = ∑ i < k, W_i(j).
```

Initially `Φ₀ = k`. At the next stage, each label has exactly q early slots
and q late slots. For a proposed next slot c its weight doubles if early and
is unchanged if late. Summing the possible next potentials over **all b slots**
gives exactly

```text
∑ c < b, Φ_{j+1}(p ++ [c]) = 3q Φ_j.
```

Choose the smallest slot minimising the next potential. Since `b=2q>0`,

```text
2 Φ_{j+1} ≤ 3 Φ_j,
2^j Φ_j ≤ 3^j k.                       (invariant)
```

These are finite sums of natural numbers. The choice follows by comparing the
minimum to the sum and cancelling q; neither expectation nor a real-valued
average is needed. Different labels can have completely different rankings.
Summing their weights before choosing c is precisely what replaces the
source's union bound over labels.

At `m=4s`,

```text
2^(4s) Φ_m ≤ 3^(4s) k = 81^s k < 128^s = 2^(7s).       (1)
```

The strict inequality holds for every `s≥8`. A base and induction proof is:

```text
33 · 81^8 = 61149666232110753 < 72057594037927936 = 128^8;
81(4s+5) < 128(4s+1)   for s≥8.
```

Multiply the inductive strict inequality by 128 and use the second inequality
times `81^s`. The base can be checked by `norm_num`, the linear factor by
`omega`, and the power step by `pow_succ` and monotonicity of multiplication.

If a label had fewer than s late stages, its early count would be at least
`3s`, so its summand in `Φ_m` would be at least `2^(3s)`. This contradicts (1).
Therefore **every label has at least s late stages** on the selected word.
(The chosen strict bound actually excludes equality too; we do not need that.)

### 3.5. Charge the late stages to disjoint intervals

Suppose, for a contradiction, that some label first reaches `v_m` by H. For
this label let `τ_j` be the first time it reaches `v_j`. The tree's unique
parent relation forces

```text
0 = τ₀ < τ₁ < ··· < τ_m ≤ H.
```

All these times exist under the contradiction hypothesis; do not define a
default first-arrival time for a node that is never reached.

For a late stage j, the prefix lemma and the rank construction give q distinct
other frontier children visited before `τ_{j+1}`. They are leaves in the real
tree. Every one of those visits requires leaving `v_j` and returning to it;
then the agent needs one further move to the continued child. All these moves
occur after `τ_j`. Thus

```text
τ_{j+1} - τ_j ≥ 2q+1 = k+2 ≥ k.
```

Waiting, revisiting old nodes, and invalid-port stays only increase the interval.
There are at least s late stages, and the intervals are disjoint. Telescoping
therefore gives `τ_m ≥ ks > H`, a contradiction.

No agent reaches `v_m` through H. In particular, a fixed bottom leaf of `v_m`
is unvisited through H, so the team has not covered the tree by H. This proves
coverage time at least `ks`, without assuming any individual agent finishes.

### 3.6. Offline optimum, positivity, and the constant 20

Assign one offline agent to each of the k main nodes. In `k-1` rounds they can
all be positioned at their assigned main nodes (an agent assigned earlier on
the branch waits there). Each then visits its k leaf children and returns,
taking `2k` more rounds. Finally all return to the root, in at most `k-1`
rounds. So there is a legal offline plan covering the tree by `4k-2 ≤ 4k`.
Stay at the root afterwards to make the plan infinite. All edges are covered
as well, although the repo only asks for nodes.

Use `TreeSilentCompetitive.offline_opt` for existence of `some opt` and its
cardinality inequality, and `offlineTime_min` with this concrete plan for
`opt ≤ 4k`. Since `n=k²+k>1`, that cardinality inequality also gives `0<opt`.
Alternatively, an offline plan at time zero covers only the root, directly
excluding `opt=0`. No informal division by an unspecified optimum occurs.

For the hard instance, if `timeBounded`,

```text
k · opt ≤ 4k² ≤ 20ks ≤ 20 · time,
```

because `k=4s+1≤5s`. Otherwise use `¬timeBounded`. Given any `N`, choose
`s=max 8 N`; then `N≤k`. This supplies all the growth quantifiers of the actual
row, with `C=20`, even though only the subfamily `k≡1 mod 4` is used.

## 4. The result and the Lean plan

The mathematical construction is settled above. The following are proposed
interfaces, in dependency order. Except for the first three lemmas, they are
**not declarations already proved in the repository**. Code blocks specify the
types an implementation should establish; newly introduced definitions are
described before use. Fully qualified existing constants are obtained from the
namespaces listed in §1.

### 4.1. Local noninterference — implemented

The new `TreeSilentIndistinguishability` module contains these exact statements:

```lean
theorem compute_eq_of_localView {u : GraphUniformProgram} (hu : CountBlind u)
    (D : ℕ) (s : Fin u.states)
    (v v' : GraphUniformView (u.Mem D) (Fin D) ℕ ℕ)
    (he : v.entry = v'.entry) (hd : v.degree = v'.degree)
    (ha : v.arrival = v'.arrival) (ho : v.own = v'.own)
    (hb : v.board = v'.board) :
    u.compute D s v = u.compute D s v'

theorem round_eq_of_self_eq {u : GraphUniformProgram} (hu : CountBlind u)
    (k : ℕ) (w : GraphAgentInstance)
    (c c' : GraphAgentConf w (u.runProgram k))
    (i : Fin (u.runProgram k).agents) (hc : c i = c' i) :
    graphAgentRound w (u.runProgram k) c i =
      graphAgentRound w (u.runProgram k) c' i

theorem run_eq_of_self_eq {u : GraphUniformProgram} (hu : CountBlind u)
    (k : ℕ) (w : GraphAgentInstance)
    (c₀ c₀' : GraphAgentConf w (u.runProgram k))
    (i : Fin (u.runProgram k).agents) (hc : c₀ i = c₀' i) (t : ℕ) :
    graphAgentRun w (u.runProgram k) c₀ t i =
      graphAgentRun w (u.runProgram k) c₀' t i
```

The last statement changes only the other agents' initial configurations on the
same graph. It does not itself assert cross-tree indistinguishability.

### 4.2. Isolate an agent and transport a prefix

Define the local state and its map by

```lean
abbrev Local (u : GraphUniformProgram) (D : ℕ) (V : Type) :=
  (V × u.Mem D) × Fin u.states

def mapLocal {u : GraphUniformProgram} {D : ℕ} {V V' : Type}
    (f : V → V') (x : Local u D V) : Local u D V' :=
  ((f x.1.1, x.1.2), x.2)
```

Define `soloStep u G : Local u D V → Local u D V` by making the view from its
own light/entry and `G.degree`/`G.rev`, with `others=0`, `extra=0`, `board=0`;
apply `u.compute`; restore the previous own label exactly as `computeFixed`
does; execute `stay`, `terminate` or `G.nbr` for `leave`. Define
`soloRun u G root label t` by iterating it from
`((root, {u.initLight D with label := some label}), u.init)`.

First prove the one-round equality under local degree, reverse-port and
neighbour matching, followed by its boundary version:

```lean
theorem soloStep_transport {u : GraphUniformProgram} {D : ℕ}
    {V V' : Type} (G : PortGraph V D) (G' : PortGraph V' D)
    (f : V → V') (x : Local u D V)
    (hd : G.degree x.1.1 = G'.degree (f x.1.1))
    (hr : G.rev x.1.1 = G'.rev (f x.1.1))
    (hn : ∀ p, f (G.nbr x.1.1 p) = G'.nbr (f x.1.1) p) :
    mapLocal f (soloStep u G x) = soloStep u G' (mapLocal f x)

theorem soloRun_eq_until {u : GraphUniformProgram} {D : ℕ}
    {V V' : Type} (G : PortGraph V D) (G' : PortGraph V' D)
    (f : V ↪ V') (root z : V) (label t : ℕ)
    (hd : ∀ v, v ≠ z → G.degree v = G'.degree (f v))
    (hr : ∀ v, v ≠ z → G.rev v = G'.rev (f v))
    (hn : ∀ v, v ≠ z → ∀ p, f (G.nbr v p) = G'.nbr (f v) p)
    (havoid : ∀ r < t, (soloRun u G' (f root) label r).1.1 ≠ f z) :
    mapLocal f (soloRun u G root label t) =
      soloRun u G' (f root) label t
```

This is an ordinary induction. An equality at time r and the actual run's
avoidance hypothesis imply that the dummy run's node is not z; apply the
one-round transport there. The assertion includes time t itself. It does not
require `CountBlind` because it concerns the already isolated recurrence.

Define the canonical *actual* execution using existing engine constructors:

```lean
def canonical (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  (graphAgentExecution w (u.runProgram w.team)
    (initialConf ax w (u.runProgram w.team)
      (Nat.max_eq_right w.hteam))).toRelaxed
```

Prove the following using `Common.Execution.noFaults` and
`execDelay_of_FSync`, followed by the local-state coupling:

```lean
theorem canonical_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    Timing.predicate ax.timing (canonical u w).sched ∧
    (canonical u w).conf 0 =
      initialConf ax w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    ExecOk ax collaborativeExplorationGoal w (Nat.max_eq_right w.hteam)
      (canonical u w) ∧
    execDelay (canonical u w) = 0

theorem canonical_eq_solo {u : GraphUniformProgram} (hu : CountBlind u)
    (w : GraphAgentInstance) (t : ℕ)
    (i : Fin (u.runProgram w.team).agents) :
    let h : (u.runProgram w.team).agents = w.team :=
      Nat.max_eq_right w.hteam
    (canonical u w).conf t i =
      soloRun u w.G (w.start (Fin.cast h i))
        (w.labels (Fin.cast h i)) t
```

Use the local Compute lemma and induction on the actual round. Do not replace
the whole team by a one-agent instance, which changes its labels, team and
possibly `D`. `soloRun` keeps exactly the chosen label and capacity.

### 4.3. Tree family and finite ranks

Suggested definitions:

```lean
def k (s : ℕ) := 4*s+1
def m (s : ℕ) := 4*s
def b (s : ℕ) := k s+1
def q (s : ℕ) := 2*s+1
def deadline (s : ℕ) := k s*s-1
abbrev Choice (s : ℕ) := Fin (b s)
abbrev Word (s : ℕ) := Fin (m s) → Choice s
abbrev Node (s : ℕ) := Unit ⊕ ((Fin (m s) × Choice s) ⊕ Fin (k s))
```

In this carrier the root is `inl ()`, the slot child at stage j is
`inr (inl (j,c))`, and the bottom leaves are `inr (inr l)`. The main node at
level `j+1` is the slot child `(j,σ j)`. Each stage's b fresh slot children
are attached to its main node; the final main node gets k fresh bottom leaves.
All choices give isomorphic underlying unlabelled trees: choosing the slots is
equivalent to choosing a port numbering on the fixed shape in §3.1.

Define `hardGraph s σ : PortGraph (Node s) (k s+2)` and its simple graph via
the parent relation. Define `hardWorld s σ : GraphAgentInstance` by transporting
to `Fin (k s^2+k s)` through a finite-type equivalence, with team `k s`, all
starts at the root, identity labels, `goodCount=k s`, and harmless root values
for the unused black-hole/treasure fields and zero weights. Prove:

```lean
theorem hardWorld_ok (s : ℕ) (hs : 1 ≤ s) (σ : Word s) :
    InstanceOk ax (hardWorld s σ)

theorem hardWorld_parameters (s : ℕ) (σ : Word s) :
    (hardWorld s σ).team = k s ∧
    (hardWorld s σ).n = k s ^ 2 + k s ∧
    (hardWorld s σ).D = k s + 2
```

Prove the tree assertion from the parent relation and strictly decreasing
level towards the root, not from a picture. Check `PortGraph.nbr_inj`,
`rev_valid`, `rev_spec` and `GraphAgentInstance.compat` explicitly.

Construct `dummyGraph s p` on `Unit ⊕ (Fin (p.length+1) × Choice s)`, with the
same capacity, for every finite list p. For prefixes of a Word, build the
injection into the full Node carrier with the selected frontier child as z;
its degree/rev/nbr matching away from z discharges `soloRun_eq_until`.

Define `probeRanks u s p i : Equiv.Perm (Choice s)` by the finite first-visit
ordering through `deadline s`. Let `dummyFirst u s p i c` be the first such
visit time to frontier child c, or `deadline s+1` if none exists. Its spec must
give an actual visit at that time whenever the value is at most the deadline.
A total order on `(dummyFirst, slot)` makes the permutation and missing-probe
cases explicit. The needed finite-order interface is:

```lean
theorem probeRanks_predecessors (u : GraphUniformProgram) (s : ℕ)
    (p : List (Choice s)) (i : Fin (k s)) (c : Choice s)
    (hseen : dummyFirst u s p i c ≤ deadline s)
    (hlate : q s ≤ (probeRanks u s p i c).val) :
    q s ≤ (Finset.univ.filter fun c' : Choice s =>
      dummyFirst u s p i c' < dummyFirst u s p i c).card
```

### 4.4. Pure finite counting, independent of the engine

For any adaptive rank table, define:

```lean
def lateCount {b k m : ℕ} (q : ℕ)
    (rank : List (Fin b) → Fin k → Equiv.Perm (Fin b))
    (σ : Fin m → Fin b) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin m =>
    q ≤ ((rank ((List.ofFn σ).take j.val) i) (σ j)).val).card
```

Prove these in order, using only finite sums, order, and natural powers:

```lean
theorem potential_step {k b q : ℕ} (hq : 0 < q) (hb : b = 2*q)
    (rank : Fin k → Equiv.Perm (Fin b)) (weight : Fin k → ℕ) :
    ∃ c : Fin b,
      2 * (∑ i, if q ≤ (rank i c).val then weight i else 2*weight i)
        ≤ 3 * ∑ i, weight i

theorem potential_iterate (s : ℕ)
    (rank : List (Choice s) → Fin (k s) → Equiv.Perm (Choice s)) :
    ∃ σ : Word s,
      2^(m s) * (∑ i, 2^(m s - lateCount (q s) rank σ i))
        ≤ 3^(m s) * k s

theorem exponent_gap (s : ℕ) (hs : 8 ≤ s) :
    (4*s+1) * 81^s < 128^s

theorem many_late (s : ℕ) (hs : 8 ≤ s)
    (rank : List (Choice s) → Fin (k s) → Equiv.Perm (Choice s)) :
    ∃ σ : Word s, ∀ i : Fin (k s), s ≤ lateCount (q s) rank σ i
```

For `potential_iterate`, maintain a prefix, per-label early count and
`2^j Φ_j ≤ 3^j k`. Appending a choice uses `potential_step`. At the end,
`early+late=m` identifies the weights in the displayed statement. Prove
`lateCount≤m` explicitly before rewriting natural subtraction. The power
identities are `3^(4s)=81^s` and `2^(7s)=128^s`; no logarithm is needed.

### 4.5. Trace accounting and the actual time measure

Define `FirstAt pos v t := pos t=v ∧ ∀ r<t, pos r≠v` and
`hardPos u s σ i t := (soloRun u (hardGraph s σ) root i.val t).1.1`.
Let `mainBefore s σ j` and `mainAfter s σ j`, for `j : Fin (m s)`, denote
`v_j` and `v_{j+1}`. Their indices are finite, so there is no out-of-range
default main node. Establish the charging lemma:

```lean
theorem probe_delay (u : GraphUniformProgram) (s : ℕ) (hs : 1 ≤ s)
    (σ : Word s) (j : Fin (m s)) (i : Fin (k s)) (τ τ' : ℕ)
    (hfirst : FirstAt (hardPos u s σ i) (mainBefore s σ j) τ)
    (hnext : FirstAt (hardPos u s σ i) (mainAfter s σ j) τ')
    (hbound : τ' ≤ deadline s)
    (hlate : q s ≤
      (probeRanks u s ((List.ofFn σ).take j.val) i (σ j)).val) :
    k s ≤ τ' - τ
```

This uses `soloRun_eq_until`, `probeRanks_predecessors`, and the tree's leaf
excursions. Prove a small edge-walk counting lemma: q distinct leaf visits
strictly between first arrival at the parent and first arrival at another child
require at least `2q+1` rounds. Select their first-visit times and the mandatory
distinct return times, or sort the excursions and sum their length-two
intervals. Merely counting q occupied rounds would lose the factor two needed
for the stated `k` delay.

Then prove `no_lastMain_before_deadline` by choosing all first main-node
arrivals under a hypothetical visit by H and summing `probe_delay` over late
stages. Use the sorted first-arrival sequence to justify natural subtraction
and telescoping. Write `lastMain s σ` for the main node indexed by
`⟨m s, Nat.lt_succ_self (m s)⟩ : Fin (m s+1)`; all these node indices are valid.
The isolated and full-model interfaces are:

```lean
theorem no_lastMain_before_deadline (u : GraphUniformProgram)
    (s : ℕ) (hs : 8 ≤ s) (σ : Word s)
    (hlate : ∀ i, s ≤ lateCount (q s) (probeRanks u s) σ i) :
    ∀ (i : Fin (k s)) (t : ℕ), t ≤ deadline s →
      hardPos u s σ i t ≠ lastMain s σ

theorem misses_before (u : GraphUniformProgram) (hu : CountBlind u)
    (s : ℕ) (hs : 8 ≤ s) (σ : Word s)
    (hlate : ∀ i, s ≤ lateCount (q s) (probeRanks u s) σ i) :
    ∀ t < k s*s,
      ¬ GraphAgentGoal.holdsAt ax collaborativeExplorationGoal
          (canonical u (hardWorld s σ)) t
```

The bridge back from the isolated carrier to Fin-coded actual positions uses
`canonical_eq_solo` and `mapLocal` under the node equivalence. No execution is
declared admissible just by construction of its positions; use the actual
`graphAgentExecution` and `canonical_admitted`.

The general time bridge is:

```lean
theorem time_lower_of_misses (u : UniformGraphAlgorithm ax)
    (w : GraphAgentInstance) (L : ℕ)
    (hmiss : ∀ t < L,
      ¬ GraphAgentGoal.holdsAt ax collaborativeExplorationGoal
          (canonical u.1 w) t) :
    (assembleUniform ax collaborativeExplorationGoal).timeBounded u w →
      L ≤ (assembleUniform ax collaborativeExplorationGoal).time u w
```

Unfold the `timeBounded` witness, apply `instanceTime_spec` to the canonical
execution, use its delay zero, and contradict `hmiss` if the measured time is
less than L. Use `uniform_run_transfer` for the legacy/uniform conversion.
The numerical lower bound is never applied to an unbounded run's default zero.

### 4.6. Offline certificate and row closure

```lean
theorem hard_offlineBound (s : ℕ) (hs : 1 ≤ s) (σ : Word s) :
    OfflineBound (hardWorld s σ) (4*k s)

theorem hard_opt (s : ℕ) (hs : 1 ≤ s) (σ : Word s) :
    ∃ opt, offlineTime (hardWorld s σ) = some opt ∧
      0 < opt ∧ opt ≤ 4*k s
```

Implement the explicit distribute/leaf-tour/return plan of §3.6 in
`OfflinePlan.position`; prove its `initial`, `step` and coverage fields. The
return phase is optional for `OfflineBound` but gives a direct source check.
Derive `hard_opt` using the already proved
`TreeSilentCompetitive.offline_opt`,
`TreeSilentCompetitive.card_le_of_offlineBound`, and `offlineTime_min`.

The finite adversary should expose this final reusable certificate:

```lean
theorem hard_instance (u : UniformGraphAlgorithm ax) (hu : CountBlind u.1)
    (s : ℕ) (hs : 8 ≤ s) :
    ∃ w : GraphAgentInstance, ∃ opt : ℕ,
      InstanceOk ax w ∧ w.team = 4*s+1 ∧ w.n = w.team^2+w.team ∧
      offlineTime w = some opt ∧ 0 < opt ∧ opt ≤ 4*w.team ∧
      ((assembleUniform ax collaborativeExplorationGoal).timeBounded u w →
        w.team*s ≤ (assembleUniform ax collaborativeExplorationGoal).time u w)
```

Notice that `hard_instance` does **not** need a solver hypothesis. The time
obstruction holds for every count-blind rule. The solver hypothesis in the
survey row can be introduced and left unused, with non-vacuity supplied
separately by the existing class solver.

Final statements, under the new adversary module's namespace:

```lean
theorem competitiveLower_countBlind :
    CompetitiveLower (model_tree_silent.onPrograms countBlindClass)
      ((measures axes_tree_silent (by decide)).onPrograms countBlindClass)

theorem row8_countBlind : TreeSilentPrecondition.row8_statement

theorem row8_nonvacuous :
    model_tree_silent.ProgramsMet countBlindClass ∧
      TreeSilentPrecondition.row8_statement

theorem row9_countBlind : TreeSilentPrecondition.row9_statement
```

Proof of `competitiveLower_countBlind`: introduce the restricted algorithm and
solver hypothesis; take `C=20`; for N take `s=max 8 N` and `hard_instance`.
Extract the underlying `UniformGraphAlgorithm` and its `CountBlind` proof from
the two subtype layers. Convert `InstanceOk` to admission using
`assembleUniform_admits`. Split on `timeBounded`; the positive branch is the
integer inequality in §3.6 and the negative branch is immediate.

`row8_countBlind` is this theorem after unfolding the generated obligation.
`row8_nonvacuous` pairs it with **the existing** `countBlindClass_met`.
`row9_countBlind` pairs row 7's
`TreeSilentCompetitive.obligation_Fraigniaud2006Collective_tree_silent_0_cn`
with the restricted lower bound. The generated optimality row has an
**unrestricted upper half and restricted lower half**, so this is its exact
conjunction; do not silently change either side.

### 4.7. Dependencies and size estimates

These are implementation estimates, not measured proof lengths. Put the new
construction in `MobilityMatters/Survey/CollaborativeExploration/TreeSilentAdversary.lean`
or split only into newly owned helper modules agreed with the coordinator.

| Order | Lemmas / definitions | Main dependencies | Estimated Lean lines |
|---:|---|---|---:|
| 1 | `compute_eq_of_localView`, `round_eq_of_self_eq`, `run_eq_of_self_eq` | `CountBlind`, actual round definitions | 90, supplied |
| 2 | `soloStep`, `soloRun`, `soloStep_transport`, `soloRun_eq_until`, `canonical_admitted`, `canonical_eq_solo` | 1, engine constructors | 170–280 |
| 3 | Node/parent/ports, `hardWorld_ok`, parameters, dummy graph and boundary embedding | Finite graphs, strictly decreasing parent level | 350–550 |
| 4 | `probeRanks`, `probeRanks_predecessors` | Finite traces and a total first-visit order | 100–180 |
| 5 | `potential_step`, `potential_iterate`, `exponent_gap`, `many_late` | Finite sums/powers only; independent of 2–4 | 160–260 |
| 6 | Leaf-excursion count, `probe_delay`, `no_lastMain_before_deadline`, `misses_before` | 2–5 | 220–360 |
| 7 | `hard_offlineBound`, `hard_opt` | 3, existing offline optimum lemmas | 150–250 |
| 8 | `time_lower_of_misses`, `hard_instance`, restricted lower, rows 8/9 and non-vacuity | 2, 5–7, existing row 7 | 100–170 |

Total roughly **1,340–2,140 lines**, including the supplied local module.
The graph/coding and bounded first-arrival interfaces are the largest porting
costs. No random-variable, independence, concentration, or measure-theory
library is a prerequisite. A useful implementation checkpoint is 2–4 plus
`probe_delay` for one stage, before building the entire potential induction.

## 5. Computer checks

Only a targeted build of the new local module is intended; no full library
build or large experiment is part of this design task:

```sh
LEAN_NUM_THREADS=1 lake build MobilityMatters.Survey.CollaborativeExploration.TreeSilentIndistinguishability
```

**Result: passed.** The final targeted build exited 0. Its dependencies were
reused or built as required by this single module target; no full-library target
was requested. The file's axiom audit for `run_eq_of_self_eq` reports only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or additional
axiom is present. Initial local elaboration errors were corrected before this
successful check. No exhaustive adversary search was run. All simulations used
to define ranks above are mathematical finite objects, not computations
executed in this session.

## 6. Caveats

1. The existing `Silent` predicate alone is insufficient. Counts can transmit
   information about another agent's discoveries; the boundary trace coupling
   must use `CountBlind`, including erasure of `extra`.
2. Match the **entire** `arrival` function, not only the arrival port on the
   edge eventually traversed. Also match invalid-port values and make their
   neighbours self-loops. Both are observable/usable in the current engine.
3. Keep D fixed between dummy and completed graphs; Compute and initial light
   can depend arbitrarily on D. The proof allows this to reveal k.
4. Do not assume true entry-port storage, a standard initial entry register,
   bounded memory, eventual progress of each label, or a maximum time of
   `2k-1` to find the continuation. The source's informal maximum assumes
   efficient probing; this proof uses only a lower bound and tolerates arbitrary
   revisits, waits, register contents and initial local data.
5. The horizon H is fixed **before** the port choices. Completing ranks of
   unfinished probes is legitimate only with the lemma that every actually
   visited child precedes every appended unvisited child.
6. No uniform algorithm for all exact values of k is constructed or assumed in
   the adversary. Sparse arbitrarily large team sizes suffice for the current
   `∀N,∃w` lower-bound shape. Extending the source's every-large-k formulation
   is possible with rounding but unnecessary for this row.
7. This result concerns deterministic programs as represented by Compute. It
   is not an expected-time lower bound against private random bits.
8. The optional local module proves same-graph noninterference. The full lower
   bound, cross-tree transport and optimality conjunction remain unformalised.

## 7. What remains open / the next implementation task

For W8 there is no unresolved mathematical step in this design; the remaining
work is the port described in §4 and its review. Confidence in the finite
adversary and constants: high; confidence in the line estimates: moderate.

The unrestricted claim for the larger class that can count co-located agents
is outside this design and is not inferred from it. Nor does this report repair
the assembler's coverage-versus-return convention; its proof is valid for the
actual coverage measures already used by the row.

Keep rows 8 and 9 `STATED ONLY` until the actual restricted theorem is proved
and its axiom audit passes. No trackers, generator files, `Formalization/*`,
`MobilityMatters.lean`, `scratch/t1.lean`, commits or server processes are
changed by this design task.
