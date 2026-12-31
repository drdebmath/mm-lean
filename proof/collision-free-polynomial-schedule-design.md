# W9: polynomial universal schedules for labelled collision-free exploration

Design pass, 6 November 2026. Target: row 8,
`Claims.collision_free_exploration.obligation_Czyzowicz2017Collisionfree_labelled_0`.

**Verdict.** Classical existence is acceptable, but the agents do **not** get `n` in
this row. Choose one finite word for each *phase bound* `L`, independently of the
instance, and feed the resulting single family to `Flow.flowAlg`. A finite
counting proof for words over `2L` involutive instructions suffices. An explicit
sufficient forward length is

\[
 B(L)=4L^3,\qquad
 r(L)=(2L^2+2)\operatorname{clog}_2 L+1,\qquad
 T(L)=B(L)r(L)\quad(L\ge2).
\]

Set the schedules at `L = 0, 1` to the empty list. Then
`length (σ L) ≤ 16 * L^5 * Nat.clog 2 L`, and the existing phase algorithm
would have time at most `2240 * n^5 * Nat.log2 n + 1` for `n ≥ 2`.

**Formal status.** This is a design and a mathematical derivation, not a
formalisation of the hitting estimate or a proof of row 8. Only the two finite
union-bound lemmas in the new
`MobilityMatters/Survey/CollisionFreeExploration/PolynomialCover.lean` are proved
and built. The full implementation is **L**, approximately 800–1,400 additional
Lean lines. The usual route through general random-walk expectations would need
a new library; the proposed finite rational proof avoids that dependency, but
still has substantial graph/counting work. Implementation beyond the small
counting lemmas is deferred at this design checkpoint.

## 1. The model and quantifier order

### What the generated row actually asks

`Formalization/Claims.lean` defines the target as

```lean
ClaimT M Bound.finite Bound.finite Bound.finite
  (Bound.bigO (fun w => M.size w ^ 5 * Nat.log2 (M.size w)))
```

`ClaimT` in `Formalization/TeamFromInstance.lean` chooses **one** algorithm
before quantifying over its covered instances. The finite team slot covers all
admitted instances; the collision-free assembler uses the default admission
predicate `True`. The constant in the `bigO` time bound must also be uniform.
For this row, `axes_labelled.knowledge = .none`, so `know ...` contains neither
a bound on `n` nor a map. In particular, choosing a different algorithm after
seeing the hidden graph, or after seeing its size, would not prove the row.

The permitted order is instead

\[
 (\forall L,\ \exists w_L,\ \forall\text{ transition systems of size }L,
       \ w_L\text{ covers each component})
 \Longrightarrow
 \exists\sigma,\ \forall\text{ well-formed instances},\
       \mathrm{Solves}(\mathrm{flowAlg}\ \sigma).
\]

Classical choice assembles all the `w_L` into one function. `Flow.flowAct`
uses its history length to determine a phase `j` and the bound `L = 2^j`.
It ignores `Know`. Thus it can use `σ L` without learning `n`. Choice must
precede the world quantifier, and the word at `L` must work simultaneously for
all relevant graphs and starts, including **components** of the graph induced
by the labels at most `L`.

`CFAlgo.act : Know → List View → CFAction` has no computability restriction.
A `noncomputable def` defined using choice is therefore a legitimate witness
of this Lean statement. This is also consistent with the source's computation
model: local computation and memory are unbounded and the time measure counts
rounds, rather than the computation used to find a universal word. For an
effective presentation, the finite property below is decidable, so a common
finite enumeration can find its first satisfying word. No bound on that
precomputation, or executable extraction from `Classical.choose`, is claimed.

### Operational assumptions and the interface to preserve

The assembler has simple connected undirected port graphs, labels exactly
`v.val + 1` for `v : Fin g.n`, distinct agent starts, and a simultaneous start.
There are `2 ≤ k ≤ n` agents. An agent knows the current and neighbouring
labels, has no vision of other agents, and has no pebbles. Every agent must
visit every node, return to its own start, and stop; node collisions are
forbidden at every round boundary. Opposite traversals of an edge are allowed.

Relevant existing definitions, with namespace `Flow`:

```lean
abbrev Instr := ℕ → ℕ
def Invol (f : Instr) : Prop := ∀ a, f a ≠ 0 → f (f a) = a
abbrev Sched := ℕ → List Instr

def Cov (σ : Sched) (g : CFGraph) (L : ℕ) : Prop :=
  ∀ ρ : Fin g.n, ρ.val < L → ∀ v,
    Relation.ReflTransGen (hAdj g L) ρ v →
      ∃ o ≤ (σ L).length, applyL g ((σ L).take o) ρ = v
```

`SchedOk σ` requires every member of every `σ L` to satisfy `Invol`.
`Flow.flow_solves` already proves collision freedom, coverage, return, and
stopping, provided `SchedOk` and `Cov` at every phase bound hold.

The assembler's `time` is the least `T` satisfying `SettledBy`, measured from
the last wake-up; `timeBounded` requires such a `T` to exist. A proof of
`StoppedBy T` gives `SettledBy T` and then `time ≤ T`. There is no need to
change this measure for W9.

## 2. Literature and existing library audit

The local PDFs were read with `pdftotext`, especially Sections 2 and 4 of
Aleliunas et al. and Section 4.2 of Czyzowicz et al. Searches also targeted
arXiv, DBLP, Semantic Scholar, and Google Scholar, and checked later papers
in this family. This pass concerns implementing an established theorem; it
does not claim a new exploration bound.

| Paper | Model | Relevant result | Does it settle the W9 mathematical input? |
|---|---|---|---|
| [Aleliunas, Karp, Lipton, Lovász, Rackoff, FOCS 1979](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1979/29132.html), local `papers/Aleliunas1979Random.pdf` | Undirected random walks; universal absolute-port words on regular graphs | Expected cover time at most `2m(n−1)`; short universal words by block amplification and counting. The headline fixed-degree `O(n³ log n)` must retain its degree dependence when degree grows. | Supplies the probabilistic method. It does not itself implement the matching alphabet in Lean. |
| [Czyzowicz et al., JCSS 86 (2017), Section 4.2, Theorem 4.2](https://livrepository.liverpool.ac.uk/3005497/1/collision-free-exploration.pdf), local `papers/Czyzowicz2017Collisionfree.hal.pdf` | Labelled simple graphs, simultaneous starts, neighbouring identifiers, no graph knowledge | Uses edge colour `label(u)+label(v)`, missing colours as self-loops, degree `2b` in phase `b`, and universal words of length `O(d²b³ log b)` | Yes: this is the exact source construction for row 8. The proposed proof below specialises to its reversible colours. |
| [Bhagat–Pelc, arXiv:2401.13044](https://arxiv.org/abs/2401.13044) | Two agents, anonymous ports, radius-two vision, a known size bound, delayed wakes | Polynomial collision-free terminating exploration | Different observation and knowledge assumptions; it does not replace the labelled schedule input. |
| [Das et al., arXiv:2410.17542](https://arxiv.org/abs/2410.17542), local `papers/Das2025Collisionfree.arxiv.pdf` | Two anonymous agents, known size, presence sensing, oracle pebbles, team coverage | Pebble-assisted collision-free exploration | Different help, coverage, and start model; no replacement for W9. |

**Literature verdict:** high confidence in the source/model match and in the
acceptability of a non-constructive universal word. The source explicitly
permits self-loops with one port and describes finite exhaustive computation
of a universal word. There is no need to formalise constructibility in small
space, or obtain a stronger theorem about arbitrary anonymous port graphs.

**Access limitations:** the two principal full texts were available locally.
Direct Google Scholar and Semantic Scholar results were not usable in this
search, so an exhaustive forward-citation/thesis audit through 2026 is not
claimed. Later anonymous/pebble results were checked for model differences.
No novelty conclusion depends on this limited forward search.

### What Mathlib and the repository actually provide

In the checked Mathlib revision (`leanprover/lean4:v4.35.0-rc4`):

* `Finset.card_biUnion_le` in
  `Mathlib.Algebra.BigOperators.Group.Finset.Basic` gives the finite union bound.
* `Fintype.card_fun`, `Fintype.card_pi`, and `Fintype.card_pi_const` in
  `Mathlib.Data.Fintype.BigOperators` count words and transition tables.
* `Finset.sum_bij`, `Finset.sum_comm`, `Finset.sum_le_sum`, finite filters,
  `List.ofFn`, folds, and products support the finite sample-space argument.
* `SimpleGraph.fromRel`, `Walk.toPath`, and `Walk.IsPath.length_lt` support
  replacing reachability by a path with at most `L−1` edges. A small auxiliary
  graph of the instructions is enough.
* `Nat.le_pow_clog`, `Nat.clog_pow`, `Nat.clog_le_iff_le_pow`, and
  `Nat.log2_eq_log_two` are available in `Mathlib.Data.Nat.Log`.
* `Mathlib.Probability.Process.HittingTime` defines hitting/stopping times;
  it does **not** supply a finite graph hitting or cover-time estimate.
  `Probability.Kernel`, `Probability.UniformOn`, and `Matrix.Stochastic`
  supply infrastructure, not the missing graph theorem.
* `Mathlib.Combinatorics.SimpleGraph.LapMatrix` supplies a graph Laplacian
  and elementary identities. It is optional here: cancellation under each
  involution gives the required finite cut identity directly.

Repository reuse:

* `TreeCover.cinstr L c` and `TreeCover.cinstr_invol` give precisely the
  source's colour instructions. `Flow.nstep_nstep`, `applyL_retrace`, and
  `flow_solves` already handle safety and return.
* `Graphs.dfsSched` is exponential and cannot provide a polynomial bound.
* **Do not use `Papers.Aleliunas1979Random.coverTime_bound` as an established
  probabilistic theorem.** Its own audit says `ExpectedTimes` is not connected
  to `Walk.stepProb`; its `round` and `markov` assumptions are stronger than
  the real facts and false as stated. Neither fabricating an `ExpectedTimes`
  value nor adding another assumed cover-time field closes W9.

## 3. Method: finite rational hitting bounds and counting

### 3.1 Work directly with the reversible alphabet

For `L ≥ 2`, put `d = 2L`, `V = Fin L`, and `A = Fin d`. Consider any table

\[
 \tau:A\to V\to V,\qquad \tau_c(\tau_c(x))=x.
\]

Every colour is an involutive permutation, including fixed points. Its
undirected components are the orbits under the colours. All words act
deterministically on every such table. Choosing independent uniform colours
describes a random walk on an undirected regular multigraph with loops,
but only finite word counts and rational sums are needed below.

This choice of finite objects avoids counting `CFGraph` structures. Even at
fixed `n`, those structures have unrestricted natural-valued fields at invalid
ports and are not themselves the finite graph space one wants to count.
It also avoids counting arbitrarily many port numberings of the same labelled
graph. The table theorem is more general than the particular sum-colour
tables consumed by `Flow` and retains the source's `O(L⁵ log L)` bound.

### 3.2 The exact missing graph/counting theorem

For a target `a` and a start `x`, define

\[
 q_t(x)=\frac{\#\{w\in A^t:\text{ following }w\text{ from }x
           \text{ avoids }a\text{ at times }0,\ldots,t\}}{d^t}.
\]

Include the time-zero position. Thus `q_t(a)=0`, `q_0(x)=1` for `x≠a`,
and, for `x≠a`,

\[
 q_{t+1}(x)=\frac1d\sum_{c\in A}q_t(\tau_c(x)).
\]

Prefix counting proves `0 ≤ q_t ≤ 1` and `q_{t+1} ≤ q_t`. Define the finite
truncated sum `f_t(x) = Σ_{s<t} q_s(x)`. It is nonnegative and vanishes at `a`.
For `x≠a`, telescoping the recurrence gives

\[
 Df_t(x):=d f_t(x)-\sum_c f_t(\tau_c(x))
       =d(1-q_t(x))\le d. \tag{1}
\]

Here is a finite proof of the required bound; no expected infinite stopping
time, stationarity theorem, inverse matrix, or strong Markov theorem is needed.

**Finite potential lemma.** Suppose `f≥0`, `f(a)=0`, and `Df(x)≤d` for
every `x≠a` in the component `C` of `a`. Then, for `x∈C`,

\[
 f(x)\le d(L-1)^2. \tag{2}
\]

To prove this, consider a colour edge `u → v` in `C` with `f(u)>f(v)`.
Let `S={z∈C:f(z)≥f(u)}`. Nonnegativity implies `a∉S`, so `|S|≤L−1`.
For each colour the contributions of pairs whose two ends lie in `S` cancel,
because `τ_c` is an involution. Consequently

\[
 \sum_{z\in S}Df(z)
 =\sum_{\substack{z\in S,c\in A\\\tau_c(z)\notin S}}
       (f(z)-f(\tau_c(z))).
\]

Every summand on the right is nonnegative, and one is `f(u)−f(v)`.
The left side is at most `d|S|`. Thus the absolute difference of `f` across
any colour edge in `C` is at most `d(L−1)`. A simple path from `a` to `x`
has at most `L−1` edges. Summing these differences proves (2). Fixed points
and repeated edges contribute zero or repeated nonnegative terms and cause
no problem. Restricting the argument to `C` is essential when the table is
disconnected.

Apply (2) to `f_B`, using (1), with `B=4L³`. Monotonicity gives

\[
 Bq_B(x)\le\sum_{s<B}q_s(x)=f_B(x)
       \le 2L(L-1)^2\le2L^3=B/2.
\]

Hence `q_B(x)≤1/2` whenever `x` can reach `a`. Equivalently, the precise
division-free lemma needed in Lean is

\[
 2\,\#\operatorname{BadWords}(\tau,x,a,B)\le d^B. \tag{3}
\]

This is the main missing theorem. Its proof is the finite counterpart of the
random-walk hitting estimate, not a union-bound bookkeeping issue.

### 3.3 Amplify by counting continuations, not by asserting independence

After a surviving prefix of `B` instructions, its final position remains in
the same component. From that position at most half of the `d^B` continuations
of length `B` avoid `a`, by (3). Partition words by their prefix and induct:

\[
 2^r\,\#\operatorname{BadWords}(\tau,x,a,Br)\le d^{Br}. \tag{4}
\]

This handles the dependence of the endpoint on the earlier word. It is not
correct merely to multiply the unconditioned failure probability at the
original start. In Lean, split a word of length `B(r+1)` into its prefix and
suffix, sum the cardinalities of its continuation fibres, and use (3).

### 3.4 Count all systems, starts, and targets

There are exactly

\[
 \#(A\to V\to V)=L^{dL}=L^{2L^2}
\]

raw transition tables. Therefore there are `L^(2L²+2)` triples consisting of a
table, a start, and a target. Index the bad events by **all** these triples.
For a table that is not involutive, or a pair that is not reachable, use the
empty bad event. This avoids a subtype-cardinality calculation without making
any claim about invalid tables.

Let `c = Nat.clog 2 L`. Since `L ≤ 2^c`,

\[
 L^{2L^2+2}\le2^{c(2L^2+2)}<2^{r(L)}.
\]

Use (4) and the finite union bound on the nonempty sample space `A^T`,
where `T=B r(L)`. The union of the bad sets has cardinality strictly less
than `d^T`. Some word avoids every bad event. It hits every reachable target
from every start in every involutive table. In particular it covers each
component, for every start, in the label-colour tables needed by `Flow`.

For `L≥2`, `c≥1` and
`r(L) ≤ 4L²c`, giving `T(L) ≤ 16L⁵c`.
There is **no extra factor of `L`** for targets: starts and targets contribute
to the logarithm of the number of events. One could instead prove a full
cover-time bound per block, but that introduces a spanning-tree tour argument
which is unnecessary for this target.

For arbitrary port-labelled graphs, the classical route counts endpoint and
return-port tables, with at most `(nd)^(nd)` descriptions. Its logarithm and
the regular walk hitting/cover estimate give the source's
`O(d² n³ log(nd))`; for `d=2n` this is `O(n⁵ log n)`. The proposed lemma only
needs the reversible, equal-colour-at-both-ends subclass, where the shorter
table description above suffices. It must not be exported as a theorem for
arbitrary anonymous port instructions without a separate translation.

## 4. Lean implementation plan and operational result

All new implementation can remain in the owned
`Survey/CollisionFreeExploration/PolynomialCover.lean`, namespace
`MobilityMatters.Survey.CollisionFreeExploration.PolynomialCover`.
The declarations below are **planned signatures**, except for the two
union-bound lemmas explicitly identified as built. They are not existing APIs.

### 4.1 Definitions and lemma list, in dependency order

Use these auxiliary definitions:

```lean
abbrev Colour (L : ℕ) := Fin (2 * L)
abbrev Table (L : ℕ) := Colour L → Fin L → Fin L
def TableOk {L : ℕ} (τ : Table L) : Prop :=
  ∀ c, Function.Involutive (τ c)
def TReach {L : ℕ} (τ : Table L) (x a : Fin L) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ c, τ c u = v) x a
def follow {L : ℕ} (τ : Table L) (w : List (Colour L)) (x : Fin L) : Fin L :=
  w.foldl (fun x c => τ c x) x
def Hits {L : ℕ} (τ : Table L) (w : List (Colour L)) (x a : Fin L) : Prop :=
  ∃ o ≤ w.length, follow τ (w.take o) x = a
```

Define `badWords τ x a t : Finset (Fin t → Colour L)` by filtering the
finite function space on `¬ Hits τ (List.ofFn w) x a`. Use rational numbers
for `miss` and `trunc`; the denominator is positive when `L≥2`.

| Order | Proposed declarations / assertions | Inputs and proof tools | Estimated additional lines |
|---|---|---|---:|
| 0 | `exists_avoiding_of_sum_card_lt`; `exists_avoiding_of_scaled_card_le` | **Built.** `card_biUnion_le`, sum bounds, positive sample-space cardinality | 45 already written |
| 1 | `follow_append`, `badWords_card`, `miss_zero`, `miss_succ`, `miss_nonneg`, `miss_antitone` | Finite word split, counts of fibres; `Fintype.card_fun`, `List.ofFn` | 100–160 |
| 2 | `cut_divergence_eq`; `potential_edge_le`; `potential_le` | Cancellation under an involution; threshold finite sets; component closure; simple-path length | 180–300 |
| 3 | `trunc_divergence`, `one_block_bad_le_half` | Telescoping finite sums and (2), then clear positive denominators | 80–140 |
| 4 | `bad_blocks_le` | Prefix/suffix cardinality induction proving (4) for every reachable pair | 100–180 |
| 5 | `card_tables_starts_targets`, `exists_universal_word` | `card_fun`, powers, `le_pow_clog`, the built scaled union bound | 80–130 |
| 6 | `nstep_cinstr_small`, `smallStep`, `smallStep_ok`, `smallStep_reach`, `follow_smallStep` | Lift `Flow.nstep` to `Fin L`, pad missing labels with fixed points; existing `cinstr_invol`, `nstep_nstep`, `nstep_moves` | 130–230 |
| 7 | `polySched`, `polySched_ok`, `polySched_cov`, `polySched_length` | Choose the word once per `L`, map symbols to `cinstr`, transport coverage | 60–110 |
| 8 | `polySched_startOf`, `polySched_time`, target row theorem | Phase recurrence, `jf` minimality, logarithm comparisons, existing `flow_solves` and time lemmas | 90–150 |

The estimates are implementation estimates, not checked line counts. The
critical path is orders 1–4, particularly the finite potential bound. The
probability/measure route would add an unnecessary general walk construction,
integrability, and stopping-time infrastructure. Classification **L** remains
appropriate even for the finite route; the already-proved union bound is not
evidence that the graph estimate is a short missing tactic script.

Central planned statements are:

```lean
-- B L = 4 * L^3; r L = (2 * L^2 + 2) * Nat.clog 2 L + 1;
-- T L = B L * r L, used for L ≥ 2.

theorem one_block_bad_le_half (L : ℕ) (hL : 2 ≤ L)
    (τ : Table L) (hτ : TableOk τ) (x a : Fin L) (hr : TReach τ x a) :
    2 * (badWords τ x a (B L)).card ≤ (2 * L) ^ (B L)

theorem bad_blocks_le (L : ℕ) (hL : 2 ≤ L)
    (τ : Table L) (hτ : TableOk τ) (x a : Fin L) (hr : TReach τ x a) (r : ℕ) :
    2 ^ r * (badWords τ x a (B L * r)).card ≤ (2 * L) ^ (B L * r)

theorem exists_universal_word (L : ℕ) (hL : 2 ≤ L) :
    ∃ w : Fin (T L) → Colour L,
      ∀ τ : Table L, TableOk τ → ∀ x a : Fin L,
        TReach τ x a → Hits τ (List.ofFn w) x a

noncomputable def polySched : Flow.Sched

theorem polySched_ok : Flow.SchedOk polySched

theorem polySched_cov (g : CFGraph) (hg : g.PortsOk) (L : ℕ) :
    Flow.Cov polySched g L

theorem polySched_length (L : ℕ) :
    (polySched L).length ≤ 16 * L ^ 5 * Nat.clog 2 L

theorem polySched_startOf (J : ℕ) :
    Flow.startOf polySched (J + 1) ≤ 35 * J * (2 ^ J) ^ 5 + 1

theorem polySched_time (n : ℕ) (hn : 2 ≤ n) :
    Flow.startOf polySched (Flow.jf n + 1) ≤
      2240 * (n ^ 5 * Nat.log2 n) + 1
```

`exists_universal_word` is stronger than a word chosen for one graph or one
start. It quantifies over the whole finite table class after choosing the word.

### 4.2 Translate exactly to `Flow`, including small induced components

For an arbitrary `g : CFGraph` with `PortsOk` and each bound `L`, define
`smallStep g L : Table L` as follows. A value `x < L` which is also `< g.n`
represents the actual node `⟨x, _⟩`. Apply

```lean
Flow.nstep g (TreeCover.cinstr L c.val)
```

to that node and embed its value back in `Fin L`. If `x ≥ g.n`, leave `x`
fixed. A total Lean definition can test the output bound too; prove that this
fallback is never used on an actual small node. `nstep_spec` and the definition
of `cinstr` show that a move from a small label stays below `L`.

`Flow.nstep_nstep` and `TreeCover.cinstr_invol` prove `TableOk smallStep`.
For an actual edge `hAdj g L u v`, its colour is
`c = (u.val + 1) + (v.val + 1)`. Simplicity gives distinct endpoints and hence
`c < 2L`. `nstep_moves` shows that this colour crosses that edge. Conversely
every nontrivial step is such an edge. Thus `hAdj` reachability transports to
`TReach smallStep`. Induction on a colour list transports `follow` back to
`Flow.applyL` on the mapped list of `cinstr` instructions.

For `L≥2` choose the word from `exists_universal_word` and set

```lean
σ L := (List.ofFn (chosenWord L)).map (fun c => TreeCover.cinstr L c.val)
```

For `L=0`, `Cov` has no start satisfying `ρ.val<L`. For `L=1`, simplicity
implies that the only reachable small node is the start, so the empty word
satisfies `Cov`. These cases justify the zero logarithm in the length lemma.

This proves `Cov σ g L` for **every** `L`, without assuming `g.n≤L` and
without assuming the induced small graph is connected. Padded isolated
vertices do not change any actual component. This is the component property
needed for the earlier phases and their unanimous stopping test.

The mapping costs exactly one round per symbol. It is not an expansion into
`L²` single swaps. A generic absolute-port universal word cannot simply be
read as `Flow.Instr`; the equal-colour-at-both-ends construction is what makes
the translation reversible and collision-free.

### 4.3 Retracing, stopping, and the doubling-phase sum

`polySched_ok` reuses `TreeCover.cinstr_invol`. The rest of the safety proof
already exists:

1. `nstep_nstep` and `applyL_injective` preserve distinct positions.
2. `applyL_retrace` returns every agent home after `σ L ++ (σ L).reverse`.
3. `flow_solves` uses component coverage and connectivity to show that before
   `jf n` every agent sees a label above the bound, and that all agents pass
   the stopping test in the decisive phase. No stopped agent is left blocking
   a later moving agent.

Only new arithmetic is needed. Since
`Nat.clog 2 (2^j)=j`, the phase length is at most

\[
 2|\sigma(2^j)|+1\le32j(2^j)^5+1.
\]

Induction on `J` gives

\[
 \operatorname{startOf}\sigma(J+1)\le35J(2^J)^5+1. \tag{5}
\]

The base phase has length one. For the induction step put `X=(2^J)^5≥1`;
`(2^(J+1))^5=32X`. The difference between the desired right side and the
sum of the preceding bound and the next phase bound is
`(61J+96)X−1≥0`. Thus (5) needs no real logarithms or analytic series.

For `J=jf n` and `n≥2`, minimality gives `n≤2^J<2n`. Also
`J≤Nat.log2 n+1≤2*Nat.log2 n`. The first inequality follows directly from
`n<2^(Nat.log 2 n+1)` and `Nat.find_min'`; proving `jf n = Nat.clog 2 n`
is optional. Substitution into (5) yields

\[
 \operatorname{startOf}\sigma(jf(n)+1)
 \le2240n^5\operatorname{log2}(n)+1.
\]

The full row witness should be
`⟨Flow.flowAlg polySched, Flow.flowAlg_admissible _ _⟩`. Invoke
`flow_solves flowAxes_labelled polySched polySched_ok ...`
with `(fun j => polySched_cov w.g hw.1 (Flow.bnd j))` and the simultaneous
wake-up proof. Its `StoppedBy` conclusion gives `SettledBy`, `timeBounded`,
and the required upper bound via `time_le_of_settledBy`.

To package `ClaimT`, follow `Labelled`/`Graphs` for the inhabited-world guard
and trivial finite team/colour/memory slots; the existing `starInst 2` witness
suffices. Use `2240` as the uniform time constant: the definition of `bigO`
allows `C*f(w)+C`, which absorbs the final `+1`. The guard must still be
provided even though the universal correctness theorem is already available.

## 5. Computer checks performed

Added only the owned report and the new owned W9 module. The module proves:

```lean
exists_avoiding_of_sum_card_lt
  (bad : I → Finset Ω)
  (h : (∑ i, (bad i).card) < Fintype.card Ω) :
  ∃ ω : Ω, ∀ i, ω ∉ bad i

exists_avoiding_of_scaled_card_le
  [Nonempty Ω] (bad : I → Finset Ω) (K : ℕ)
  (hbad : ∀ i, K * (bad i).card ≤ Fintype.card Ω)
  (hI : Fintype.card I < K) :
  ∃ ω : Ω, ∀ i, ω ∉ bad i
```

Both require finite types; the first does not need a separate nonemptiness
assumption because its strict inequality already forces one. In the universal
word application take `K=2^(r L)` and let `Ω` be the finite word space.

The targeted build succeeded:

```text
LEAN_NUM_THREADS=1 lake build MobilityMatters.Survey.CollisionFreeExploration.PolynomialCover
Build completed successfully.
```

The build reported existing module/deprecation warnings and module-system
warnings for the new imports; there were no proof errors. This was **not a
full library build**. No search or simulation was run, and no full schedule,
hitting estimate, time theorem, or row theorem was compiled in this pass.
Small integer checks in the project virtual environment confirmed the stated
length inequality for `L=2,...,100` and the nonnegative phase-induction
difference for `J=0,...,99`. These only check arithmetic examples, not the
universal inequalities or any walk/coverage assertion. Both new files were
also checked for trailing whitespace and a final newline.

## 6. Caveats and failure modes

* A graph-dependent choice of a word, or choosing an algorithm separately for
  each hidden `n`, violates the row's quantifier order.
* Covering only the connected graph in the decisive phase is insufficient:
  `Flow.Cov` is a statement about every reachable small-label component.
* Selecting a random available port directly is not the same distribution as
  selecting a uniform global colour. The proposed regular walk includes the
  stays caused by missing colours. Its proof uses involutions explicitly.
* Counting raw `CFGraph` structures is invalid; the finite transition tables
  eliminate irrelevant unbounded fields and port encodings.
* Neither the source's cover-time theorem nor the finite potential lemma is
  presently proved for these operational walks in the repository. The two
  union-bound lemmas do not change that status.
* Symbolic cardinality bounds do not require enumerating the huge table or
  word spaces. No computational search is proposed.
* Local computation, memory, and executable extraction are separate questions.
  The theorem gives polynomial route length in the current model.
* No tracker, generator, `Formalization/*`, root import, or other lane's file
  was edited; there was no commit. W9's row stays stated until the planned
  graph/counting and operational theorems are actually proved.

## 7. What remains

The mathematical construction is specified with explicit constants and a
finite proof of its key hitting estimate. Confidence is high in the
quantifier/alphabet/phase integration; the proposed finite potential argument
has not had an independent referee or Lean verification. The implementation
gate is `one_block_bad_le_half`, with its cut-cancellation proof and finite
word recurrence. Then prove block amplification, choose the simultaneous
word, transport it through `smallStep`, and discharge the length/time/row
theorems. No other survey row follows automatically, particularly an anonymous
port or bounded-memory exploration claim.
