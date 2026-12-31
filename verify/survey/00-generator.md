# The generator of the survey's claims: an audit

`scripts/formalize.py` writes `MobilityMatters/Formalization/Claims.lean` from the survey's
data (`../MobilityMatters/data/problems/*.json`) in the interface of
`MobilityMatters/Formalization/Framework.lean`.  This is the report of the audit of that
script: what it mistranslated, how it was fixed, and what the generated file now says, family
by family.

* The audit compared, for each of the 51 families and each of its 287 variants, the JSON with
  the generated Lean.
* Every claim of the survey is stated as an *obligation*: a `def` of a proposition, so that the
  file needs no `sorry`.  `MobilityMatters/Formalization/Proved.lean` carries the proofs that
  have been given; it still compiles, and `Claims.lean` still compiles with no error.
* No declaration was renamed: `Claims.<ns>.assumptions_<v>` and
  `Claims.<ns>.obligation_...` keep their names, and `Proved.lean`'s references
  (`Claims.oblivious_exploration.assumptions_ring_exclusive_perpetual`,
  `Claims.exploration_luminous.assumptions_ring_fsync_perpetual_crash`,
  `Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`) are
  unaffected.  Two obligations were **added** (the two results that record two time-like
  measures).

## 1. The rules of the translation, as they are now

* A **measure** of the survey maps to one of the four measures of the model:

  | the survey | the model |
  |---|---|
  | `agents`, `team` | the number of agents |
  | `colours` | the number of colours |
  | `memory` | the memory, in bits |
  | `time`, `moves` | the time |

  A measure the survey does not record for a claim leaves that measure of the model
  **unconstrained** (`Bound.finite`).  It is never read as the constant `0`.
* A **result** becomes a `Claim`: some algorithm meets the recorded bounds and the goal in
  every instance of the family.
* An **asymptotic** bound keeps its constant.  The survey writes `O(n^2)` for an upper
  bound and `Ω(n^2)` for a lower bound; these are the Framework's `Bound.bigO` and
  `NeedsOmega` (section 6), and not the exact bounds `Bound.atMost` and `Bound.atLeast`.
  A bound the survey writes without an `O` or an `Ω` (`2n`, `Δ+1`, `4n-2`, `3`) is an
  exact bound and is stated with `Bound.atMost` / `Bound.atLeast` as before.
* A **lower bound** becomes the Framework's `Needs` when the bound is a constant, and the
  corresponding statement with an instance-dependent bound otherwise.
* An **optimality** claim becomes an `AgentComplexityIs` / `ColourComplexityIs` when the
  measure is one of the two the Framework has a shape for and the survey records an exact
  number; for the time and the memory it is built from `Claim` and the Ω-shape, since the
  Framework has no shape for a complexity of the time or of the memory.  A tightness whose
  two halves are an `O` and an `Ω` is the Framework's `ThetaBound`.
* An **open question** becomes a `Question` (the negation of a claim) when it asks whether
  there is an algorithm with the measures it names, a statement about the complexity of the
  family when it asks "how many", and text when it names no measure.
* Anything the survey records in prose that cannot be turned into a proposition is kept as a
  **comment**, with the survey's own words, so that no record is lost.

## 2. The bugs

### 2.1 A tightness of the time (or of the memory) stated as a bound on the number of agents

`optimal_value()` looked the value of a measure up under the field `agents` for every measure
but `colours`, and took the **first** result of the variant.  The tightness of the time was
therefore stated as a bound on the number of agents, with the number of agents of the first
result.

Before (`black-hole-search`, variant `async-ring`; the survey records the time as tight at
`Θ(n log n)` moves):

```lean
/-- **Survey optimality**: the time is tight, at 2. $\\Theta(n\\log n)$ moves; the constants differ by a factor of two. -/
def obligation_optimal_time_async_ring (M : Model) (hassumptions : M.assumptions = assumptions_async_ring) : Prop :=
  AgentComplexityIs M 2
```

After (the claim is about the measure it names, and is built from `Claim` and the Ω-shape,
since the Framework has no shape for a time complexity; the two halves of the tightness
are the `O` of the result and the `Ω` of the lower bound, which is the Framework's
`ThetaBound`):

```lean
/-- **Survey optimality**: the measure `time` of the variant "Asynchronous agents with whiteboards in a ring" is tight.  $\\Theta(n\\log n)$ moves; the constants differ by a factor of two. -/
def obligation_optimal_time_async_ring (M : Model) (hassumptions : M.assumptions = assumptions_async_ring) : Prop :=
  ThetaBound M (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.size w)))) (fun alg w => M.time alg w) (fun w => (M.size w * Nat.log2 (M.size w)))
```

The tightness of the agents and of the colours is now `AgentComplexityIs M c` and
`ColourComplexityIs M c`, with `c` the value the survey records: the value of the result the
survey records as *best*, confirmed by the note (see 2.7).  When the survey records a value
that is not a number (`Δ+1`, `f+2`, `2η+1`, `n`, `deg(v)`, `O(n/√log n)`, ...) no proposition
is stated, and the record is kept as a comment: the Framework's two complexity shapes take a
constant.

### 2.2 A measure the survey does not record stated as the constant `0`

`bound_expr()` mapped both the empty string and `"0"` to `Bound.exact 0`, and a measure the
survey does not record was passed as the empty string.  A "-" (the survey records no value)
was therefore read as "exactly zero".

Before (`black-hole-search`, variant `async-whiteboards`; the survey records the memory as
"-"):

```lean
def obligation_Dobrev2006Searching_async_whiteboards_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.finite)
```

After (the memory is unconstrained):

```lean
def obligation_Dobrev2006Searching_async_whiteboards_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  Claim M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2)))
```

Only a recorded "0" is `Bound.exact 0` now (29 times in the file: the memory and the colours
of the oblivious robots, and the times of the amoebot families).

### 2.3 The bounds of the results were lost

The parser of the size expressions could not read `O(n^2)` (the `^` was not in its alphabet),
`O(log n)` (its `LOG` placeholder was rejected), `O(min(m, kΔ))` (the braces of `\min`), and
`O(mn)` (`mn` was read as one name).  Worse, the LaTeX commands `\Omega(`, `\Theta(` and
`\omega(` were not recognised at all: only the Unicode `Ω(` was.  167 of the 637 measure
values the survey records for its results could not be read, and were left unconstrained.

Before (the same obligation; the time `O(n^2)` is lost, and the comment says so):

```lean
-- The bound(s) time O(n^2) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Dobrev2006Searching_async_whiteboards_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.finite)
```

After: the time is `Bound.bigO (fun w => (M.size w ^ 2))` (see 2.2 and section 6).

The fix is a small LaTeX-to-infix translator and a recursive-descent parser over the four
parameters the model has: the size `n`, the number of edges `m`, the number of agents `k` and
the maximum degree `Δ`.  It reads `^`, `·`, `/`, `\log`, `\log\log`, `\sqrt`, `\min`,
`\\max`, `\lfloor`, `\lceil`, `\frac`, and the products the survey writes without a sign
(`2n`, `mn`, `n\log n`).  A bound that mentions anything else (the number of faults `f`, a
diameter `D`, a path length `L`, a deficiency `φ`, an out-degree `Δ_out`, ...) is not a bound
the model can state: it is left unconstrained, with the survey's words in the comment.

### 2.4 Two hundred and three of the two hundred and eighty lower bounds were dropped

The generator emitted a lower bound only when its bound was a bare number
(`if not b.isdigit(): continue`).  Every Ω-bound, every "impossible" bound, and every bound on
the measures `moves` and `team` was therefore lost: the substance of the survey's lower
bounds.

Before: 77 `obligation_lb_*` declarations, of which every symbolic one was missing.  For
instance the time lower bound of `black-hole-search`/`async-whiteboards` (`Ω(n^2)`) had no
declaration at all.

After (all 280 lower bounds are read; a constant bound is the Framework's `Needs`, an
instance-dependent bound is the corresponding statement, and an "impossible" bound is the
negation of a claim):

```lean
/-- **Survey lower bound [Dobrev2006Searching]** on the measure `time`: at least \\Omega(n^2).  Bottleneck: asynchrony.   -/
-- The precondition: size-optimal generic solutions.
def obligation_lb_Dobrev2006Searching_async_whiteboards_1 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  NeedsOmega M (fun alg w => M.time alg w) (fun w => (M.size w ^ 2))
```

Three shapes are used for an instance-dependent bound, because the Framework's `Needs` takes a
constant:

* for the measures that do not depend on the instance (the number of agents and of colours),
  the bound is per instance: `∀ alg, ∀ w, M.agents alg < β w → ¬ M.Solves alg w`;
* for the measures that do (the time and the memory), the bound is a worst case over the
  instances: `∀ alg, (∀ w, M.Solves alg w) → ∃ w, β w ≤ M.time alg w`;
* a bound the survey writes with an `Ω` is the Framework's Ω-shape, which keeps the
  constant of the `Ω` (section 6).

### 2.5 The measures `moves` and `team` were ignored

The generator read only `agents`, `colours`, `memory` and `time` from a result, and only
`agents`, `colours`, `memory` and `time` from a lower bound.  The survey's `moves` (the work an
amoebot does) and `team` (the number of good agents needed) were dropped: the amoebot families
lost their work bound entirely, and the four `team` lower bounds of `gathering-graphs` were
lost.

Before (`alignment-amoebots`, whose family declares the measures *time* and *moves*; the
result records the time "eventually" and the moves are not recorded at all):

```lean
def obligation_Kedia2022Alignment_stochastic_0 (M : Model) (hassumptions : M.assumptions = assumptions_stochastic) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.exact 0) (Bound.finite)
```

After: the map of 2.1 sends `moves` to the model's time, so the work of an amoebot is the time
of the model, and `team` to the number of agents.  The lower bound of `coating-amoebots` on
the measure `moves`, which had no declaration at all, now has one:

```lean
/-- **Survey lower bound [Derakhshandeh2017Coating]** on the measure `moves`: at least \\Omega(n^2).  Bottleneck: distance.   -/
-- The precondition: Lemma 15.
def obligation_lb_Derakhshandeh2017Coating_universal_1 (M : Model) (hassumptions : M.assumptions = assumptions_universal) : Prop :=
  NeedsOmega M (fun alg w => M.time alg w) (fun w => (M.size w ^ 2))
```

Two results record **two** time-like measures (`centralised-transformations`/`sliding` and
`shape-formation-amoebots`/`deterministic`).  The model has one time measure, so each of
these two results is stated twice, once for each measure; the two extra declarations are
`obligation_Michail2019Transformation_sliding_0_moves` and
`obligation_DiLuna2020Shape_deterministic_0_moves`.

### 2.6 The open question "how many robots" stated as a question about the colours

`question_obligation()` returned the same answer for "how many robots" and "how many
colours", and the caller always wrote `∃ c, ColourComplexityIs M c`.

Before (`exploration-luminous`, variant `grid-fsync-stop`):

```lean
/-- **Open question of the survey**: How many robots are needed for terminating grid exploration under FSYNC with $\\varphi = 1$ and no chirality: three or four? -/
def open_grid_fsync_stop_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_fsync_stop) : Prop :=
  ∃ c, ColourComplexityIs M c
```

After: `∃ c, AgentComplexityIs M c` for a question about the number of robots, and
`∃ c, ColourComplexityIs M c` for a question about the number of colours.

### 2.7 The value of a tightness was taken from the first result and never checked

`optimal_value()` ignored the note, which is where the survey records the value, and took the
value of the first result of the variant.  A tightness that the survey records as "tight up to
a constant" (`two against three. The exact number is open.`) would have been stated as an
exact number.

The value is now the value of the result the survey records as *best*, and the note must
confirm it: the note must state a single number, and that number must be the value.  A note
that says the value is only known up to a constant, or only in the worst case over `n`, or
that states several numbers, leaves the tightness unstated (a comment).  This is why 22 of
the 238 tightnesses of the survey are recorded as text: the survey itself does not record an
exact value for them.

### 2.8 A question that names no colours stated as a question about zero colours

The generator wrote `Bound.atMost (fun _ => c or 0)` for the colours, so a question that does
not mention colours became a question about **zero** colours, which is trivially true and
says nothing.

Before (`exploration-luminous`, variant `grid-async-perpetual-phi2`):

```lean
def open_grid_async_perpetual_phi2_exploration_luminous_0 (M : Model) (hassumptions : M.assumptions = assumptions_grid_async_perpetual_phi2) : Prop :=
  Question M (Bound.atMost (fun _ => 3)) (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite
```

After: the colours are unconstrained:
`Question M (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite`.

### 2.9 A question that asks for a bound stated as a question about the existence of an algorithm

Any mention of a number of robots or of colours was enough to state the `Question` shape,
which is the negation of a claim.  For a question that asks for a bound, that is a different
question, and sometimes a false one.

Before (`evacuation`, variant `disk-two-speeds`; the question is "Optimal evacuation for
$1 < v < 2.75$, for more than two robots, and face-to-face"):

```lean
def open_disk_two_speeds_evacuation_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_speeds) : Prop :=
  Question M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite
```

which says "no algorithm with two robots evacuates", and is false.

After: the `Question` shape is used only for a question that asks whether there is such an
algorithm ("can ...", "is it possible", "solvable", ...); the others are recorded as text:

```lean
/-- **Open question of the survey**: Optimal evacuation for $1 < v < 2.75$, for more than two robots, and face-to-face [Lamprou2020Fast]. -/
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.
def open_disk_two_speeds_evacuation_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_speeds) : Prop :=
  True
```

The number of robots is read with the adjectives the survey puts between it and the noun
("four **oblivious** robots"), but not when another number intervenes ("between three and
six robots").

### 2.10 Smaller defects

* The docstring of a result printed `None agents` when the survey records no number of agents.
* A `Bound.atMost` was written without parentheses, so that `Claim M Bound.finite Bound.finite
  Bound.atMost (fun w => ...)` bound the `Bound.atMost` to the wrong argument.  Every bound is
  now parenthesised.
* A docstring that was followed by a comment and by no declaration was a parse error in Lean
  (`/-- ... -/` must be followed by a declaration).  Every record that yields no proposition
  is now a plain comment.

## 3. The counts

The table gives, for each family, what the JSON records and what the Lean file states
("JSON → Lean").  The columns are the variants, the results, the lower bounds, the
optimality claims and the open questions.  `python3 scripts/formalize.py --stats` prints it.

| family | variants | results | lower bounds | optimality | open questions |
|---|---|---|---|---|---|
| alignment-amoebots | 1 → 1 | 1 → 1 | 0 → 0 | 2 → 0 | 0 → 0 |
| bfs-agents | 1 → 1 | 1 → 1 | 0 → 0 | 2 → 0 | 0 → 0 |
| black-hole-search | 10 → 10 | 12 → 12 | 14 → 11 | 20 → 11 | 0 → 0 |
| bridging-amoebots | 1 → 1 | 2 → 2 | 0 → 0 | 2 → 0 | 0 → 0 |
| centralised-transformations | 2 → 2 | 3 → 4 | 2 → 2 | 4 → 2 | 3 → 3 |
| chauffeuring | 3 → 3 | 3 → 3 | 0 → 0 | 3 → 0 | 0 → 0 |
| circle-formation | 2 → 2 | 3 → 3 | 0 → 0 | 4 → 2 | 0 → 0 |
| coating-amoebots | 2 → 2 | 3 → 3 | 3 → 3 | 4 → 3 | 2 → 2 |
| collaborative-exploration | 11 → 11 | 18 → 18 | 9 → 3 | 22 → 4 | 8 → 8 |
| compression-amoebots | 1 → 1 | 1 → 1 | 0 → 0 | 2 → 0 | 1 → 1 |
| convergence | 3 → 3 | 4 → 4 | 0 → 0 | 6 → 3 | 2 → 2 |
| convex-hull-amoebots | 1 → 1 | 1 → 1 | 0 → 0 | 2 → 0 | 0 → 0 |
| decontamination | 3 → 3 | 3 → 3 | 2 → 2 | 6 → 0 | 0 → 0 |
| dispersion | 25 → 25 | 52 → 52 | 53 → 41 | 50 → 21 | 55 → 55 |
| dynamic-exploration | 2 → 2 | 4 → 4 | 2 → 1 | 4 → 1 | 1 → 1 |
| energy-distribution-amoebots | 1 → 1 | 2 → 2 | 1 → 0 | 1 → 0 | 0 → 0 |
| evacuation | 28 → 28 | 33 → 33 | 27 → 7 | 28 → 4 | 14 → 14 |
| exploration-luminous | 29 → 29 | 40 → 40 | 41 → 38 | 58 → 36 | 11 → 11 |
| exploration-recolourable | 9 → 9 | 10 → 10 | 14 → 13 | 27 → 15 | 11 → 11 |
| exploration | 17 → 17 | 23 → 23 | 15 → 9 | 34 → 9 | 12 → 12 |
| flocking | 1 → 1 | 1 → 1 | 0 → 0 | 2 → 1 | 0 → 0 |
| gathering-graphs | 5 → 5 | 8 → 8 | 4 → 1 | 10 → 0 | 2 → 2 |
| gathering | 26 → 26 | 32 → 32 | 22 → 20 | 52 → 26 | 16 → 16 |
| hybrid-shape-formation | 2 → 2 | 2 → 2 | 2 → 2 | 2 → 1 | 0 → 0 |
| k-grouping | 3 → 3 | 2 → 2 | 1 → 1 | 6 → 4 | 1 → 1 |
| leader-election-agents | 2 → 2 | 4 → 4 | 0 → 0 | 4 → 0 | 0 → 0 |
| leader-election-amoebots | 12 → 12 | 13 → 13 | 2 → 1 | 24 → 7 | 5 → 5 |
| leader-election-plane | 2 → 2 | 2 → 2 | 2 → 1 | 4 → 2 | 0 → 0 |
| linear-search | 6 → 6 | 6 → 6 | 6 → 1 | 6 → 1 | 1 → 1 |
| map-construction | 3 → 3 | 5 → 5 | 1 → 0 | 3 → 0 | 0 → 0 |
| mds-agents | 1 → 1 | 2 → 2 | 0 → 0 | 2 → 0 | 0 → 0 |
| mis-agents | 2 → 2 | 4 → 4 | 0 → 0 | 4 → 0 | 0 → 0 |
| mst-agents | 1 → 1 | 2 → 2 | 0 → 0 | 2 → 0 | 0 → 0 |
| mutual-visibility | 9 → 9 | 13 → 13 | 7 → 7 | 18 → 6 | 6 → 6 |
| near-gathering | 2 → 2 | 2 → 2 | 1 → 0 | 4 → 2 | 2 → 2 |
| oblivious-exploration | 5 → 5 | 8 → 8 | 14 → 11 | 10 → 3 | 8 → 8 |
| partitioning-plane | 1 → 1 | 1 → 1 | 0 → 0 | 2 → 1 | 1 → 1 |
| patrolling | 3 → 3 | 5 → 5 | 3 → 0 | 3 → 0 | 4 → 4 |
| pattern-formation | 11 → 11 | 12 → 12 | 3 → 1 | 22 → 8 | 3 → 3 |
| pattern-sequences | 3 → 3 | 3 → 3 | 3 → 1 | 6 → 1 | 3 → 3 |
| rendezvous | 8 → 8 | 12 → 12 | 7 → 2 | 16 → 1 | 3 → 3 |
| ring-deployment | 1 → 1 | 1 → 1 | 1 → 1 | 2 → 1 | 1 → 1 |
| scattering-amoebots | 1 → 1 | 1 → 1 | 0 → 0 | 2 → 0 | 0 → 0 |
| scattering | 4 → 4 | 4 → 4 | 5 → 3 | 8 → 6 | 1 → 1 |
| separation-amoebots | 1 → 1 | 1 → 1 | 0 → 0 | 2 → 0 | 1 → 1 |
| separation | 2 → 2 | 3 → 3 | 1 → 0 | 4 → 0 | 0 → 0 |
| shape-formation-amoebots | 4 → 4 | 4 → 5 | 4 → 3 | 8 → 5 | 3 → 3 |
| subgraph-counting-agents | 2 → 2 | 2 → 2 | 0 → 0 | 4 → 0 | 0 → 0 |
| treasure-hunt | 5 → 5 | 6 → 6 | 4 → 0 | 10 → 2 | 3 → 3 |
| uniform-circle-formation | 6 → 6 | 11 → 11 | 3 → 3 | 12 → 6 | 3 → 3 |
| universal-pattern-formation | 1 → 1 | 1 → 1 | 1 → 1 | 2 → 1 | 0 → 0 |
| **total** | **287 → 287** | **392 → 394** | **280 → 190** | **537 → 196** | **187 → 187** |

(The two extra results of the file are the ones of 2.5.)

The file therefore holds 1254 declarations, against 1068 before: 287 assumptions, 394
obligations for the results, 190 for the lower bounds, 196 for the optimality claims and 187
for the open questions.

### Why the counts differ

* **Results: 392 → 394.**  Every result has an obligation.  The two extra ones are the two
  results that record two time-like measures (2.5).
* **Lower bounds: 280 → 190.**  190 are stated; 76 name a quantity the model does not have
  (the number of faults `f`, a diameter `D`, a path length `L`, a deficiency `φ`, an
  out-degree `Δ_out`, a speed ratio `v`, ...) and are kept as comments; 14 are "impossible"
  under preconditions the model cannot state (a divisibility condition, a conditional, a
  restriction to a sub-family) and are kept as comments as well.
* **Optimality: 537 → 196.**  The 537 entries of the JSON include the ones that are *not*
  claims: 211 "unknown", 46 "gap" and 18 "near" are comments.  Of the 238 "tight" ones, 172
  are stated and 66 are not: 27 name a bound the model cannot state, 22 are not confirmed as
  exact by the note (2.7), and 17 record a value that is not a number (2.1).  The 24
  "impossible" ones are all stated.
* **Open questions: 187 → 187.**  Every question has a declaration; 17 of them say something
  about the measures (a `Question` or a complexity), and 170 are `True`, the survey's words
  being in the docstring.

## 4. Caveats

* **The model's one time measure.**  The Framework's model has one time measure; the survey
  has two time-like ones (`time` and `moves`) and, for two results, records both.  The two
  obligations of 2.5 are two claims about two different models (one whose time is the rounds,
  one whose time is the work).  The same conflation is in the lower bounds and in the
  tightnesses of the amoebot families: the bound of the measure `moves` is stated on
  `M.time`.
* **The "impossible" bounds.**  The survey records an impossibility under preconditions, and
  the preconditions are quoted in the docstring of the obligation.  When the model can state
  the restriction (on the number of agents or on the size of the instance), the obligation
  says that no algorithm *satisfying the restriction* meets the goal; for instance
  `exploration-luminous`/`ring-oblivious-async-stop`:

  ```lean
  def obligation_optimal_agents_ring_oblivious_async_stop (M : Model) (hassumptions : M.assumptions = assumptions_ring_oblivious_async_stop) : Prop :=
    ∀ alg : M.Algo, ∀ w : M.World, (M.agents alg < M.size w) → ¬ M.Solves alg w
  ```

  When the model cannot state the restriction, the obligation is the strongest reading, "no
  algorithm meets the goal of the variant", and the preconditions are part of the claim: the
  model must then be built for the family the preconditions describe.  Where the restriction
  is on the family itself (a divisibility condition, "for some initial configurations", "if
  $n$ is unknown"), no proposition is stated at all, and the record is a comment.
* **The size of the instance is a parameter of the model, not a fixed number.**  The bounds
  the survey writes in terms of `n`, `m`, `k` and `Δ` are read as the model's `size`, `edges`,
  `team` and `degree`.  A bound in terms of anything else is not stated.
* **The reading of the notes.**  The value of a tightness is read from the note, which is
  prose.  The rules are explicit (section 1 and 2.7) and conservative: when the note is
  ambiguous, no proposition is stated.
* **`verify/survey/STATUS.md` is now stale**: it counts 594 obligations, which is what the
  *old* generator produced (392 + 77 + 125).  It should read 780 (394 + 190 + 196), but that
  file is not mine to edit.
* `README.md` describes the generator in a sentence that is still true ("for every one of the
  51 problems and every one of its 287 variants, it states the results, the lower bounds, the
  optimality claims and the open questions as propositions over a model of the family"); it
  gives no count of obligations, so it needs no change.

## 5. What remains open

* The `Model` of the Framework has no parameter for the number of faults `f`, for a diameter,
  for a path length, for a speed ratio, and none for a knowledge condition ("$n$ is unknown").
  Every claim the survey records in terms of such a quantity is a comment.  Extending the
  Framework (which was not to be edited) would let 90 lower bounds and 66 optimality claims
  be stated.
* The Framework still has no shape for a *complexity* of the time or of the memory: a
  tightness of the time is built from `Claim` and the Ω-shape (`ThetaBound`), so the
  claim's other measures are the ones of the result the tightness is about, and the
  tightness is not a "complexity" in the sense of `AgentComplexityIs`.  A
  `TimeComplexityIs` and a `BitsComplexityIs` in the Framework would make those 66
  obligations uniform.
* The preconditions of a record are read as prose.  A family that records them in a
  structured way (the survey's `preconditions` are a list of strings) would let the model
  carry them, and would let the "impossible" bounds be stated without qualification.
* The survey's own ambiguity about the number of colours ("no light" is one colour in
  `exploration-luminous`, no colours in `k-grouping`) is read by the convention of each
  family; it is a reading, not a fact.

## 6. The asymptotic bounds keep their constant (the known issue, closed)

The known issue of 21 October 2026 was that an asymptotic bound was stated **without its
constant**: `O(n^2)` became `Bound.atMost (fun w => M.size w ^ 2)`, "at most n²", which is
stronger than the survey's claim and may be false; a Θ- or Ω-lower bound became "some
instance needs at least f", which is weaker.

### 6.1 The shapes of the Framework

`MobilityMatters/Formalization/Framework.lean` now has three shapes for an asymptotic
bound, and one lemma relating them.

* The **O-shape** is a new constructor of the bound type:

  ```lean
  inductive Bound (W : Type _) where
    | atMost (f : W → ℕ)
    | atLeast (f : W → ℕ)
    | bigO (f : W → ℕ)          -- the new one
    | exact (n : ℕ)
    | finite
    | impossible

  def Bound.holds {W : Type _} : Bound W → (W → ℕ) → Prop
    | .atMost f, g => ∀ w, g w ≤ f w
    | .atLeast f, g => ∀ w, f w ≤ g w
    | .bigO f, g => ∃ C, ∀ w, g w ≤ C * f w + C
    | ...
  ```

  So `Bound.bigO f` says that **one** constant `C` works for every instance of the family:
  the measure is at most `C · f w + C`.  This is what the survey's `O(n²)` says, and it is
  weaker than "at most n²", which is what the generator used to state.

* The **Ω-shape** is `NeedsOmega`, for a measure that depends on the instance (the time and
  the memory): no algorithm that meets the goal in every instance has its measure bounded
  above by `c · f` from some size on.  Concretely, for every such algorithm there is a
  constant `c > 0` and, for every `N`, an instance `w` of size at least `N` on which the
  measure is at least `c · f w`.

  ```lean
  def NeedsOmega (M : Model) (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ) : Prop :=
    ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) →
      ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w : M.World, M.size w ≥ N ∧ c * f w ≤ μ alg w
  ```

  This is the reading of `Ω(f)` that the survey uses: the bound holds up to a constant, in
  the worst case over the instances of the family, and on instances of arbitrarily large
  size.  The constant is what makes it an `Ω` and not an exact bound, and the size is what
  makes it a bound on a *family* of instances and not on one instance.

  For the measures that do **not** depend on the instance (the number of agents and the
  number of colours) the worst-case reading degenerates -- it would say that the number of
  agents grows with the instance, which the model cannot express -- so the Ω-shape there is
  the per-instance one, `NeedsOmegaEach`: there is a constant `c > 0` such that an
  algorithm that meets the goal in an instance `w` needs at least `f w / c` of the measure
  in it (`f w ≤ c · μ`).

* The **Θ-shape** is `ThetaBound`: the claim of the best result, whose bound on the
  measure is the `O(f)` of the result, together with the `Ω(f)` of the survey.  The
  survey's `Θ(f)` is exactly this: the measure is `f` up to a constant factor, both ways.

  ```lean
  def ThetaBound (M : Model) (a c b t : Bound M.World) (μ : M.Algo → M.World → ℕ)
      (f : M.World → ℕ) : Prop :=
    Claim M a c b t ∧ NeedsOmega M μ f
  ```

* The lemma that relates an exact bound to an asymptotic one is `Bound.atMost_bigO`: a
  measure that is at most `f` in every instance is at most `O(f)`, with the constant `1`.
  It is proved, and it is what says that the O-shape is the weaker of the two.

  ```lean
  theorem Bound.atMost_bigO {W : Type _} (f : W → ℕ) (g : W → ℕ) :
      Bound.holds (Bound.atMost f) g → Bound.holds (Bound.bigO f) g
  ```

Two sanity lemmas come with the shapes: `NeedsOmega.of_exact` (an exact worst-case lower
bound is an Ω-bound, with the constant `1`) and
`linearModel_needsOmega` (the Ω-shape is not vacuous: in a model whose instances are the
sizes `n` and whose algorithm takes `n` rounds, the time is `Ω(n)`).

### 6.2 What the generator emits now

`scripts/formalize.py` reads the symbol the survey writes:

| the survey writes | the generator emits |
|---|---|
| `O(f)`, `Õ(f)` | `Bound.bigO (fun w => f)` (an upper bound, up to a constant) |
| `Ω(f)`, `ω(f)` | the Ω-shape: `NeedsOmega` (the time, the memory) or `NeedsOmegaEach` (the agents, the colours) |
| `Θ(f)` | the O-shape for a result, the Ω-shape for a lower bound, and both -- `ThetaBound` -- for a tightness |
| `2n`, `Δ+1`, `4n-2`, `3` | `Bound.atMost` / `Bound.atLeast` / `Bound.exact`: an exact bound, with no constant to lose |

The number of declarations is unchanged: 179 of the results now carry an `O`-bound and 76 of
the lower bounds an `Ω`-bound; the 9 results and the 10 lower bounds that the survey
writes without an `O` or an `Ω` keep the exact shape.  No declaration was renamed, added
or removed.

### 6.3 An example, before and after

The time of the best result of `black-hole-search`/`async-whiteboards` is `O(n^2)`, and the
survey's lower bound on the same measure is `Ω(n^2)`.

Before (the `O` is read as an exact bound, which claims more than the survey does; the `Ω`
is read as "some instance needs at least n²", which claims less):

```lean
def obligation_Dobrev2006Searching_async_whiteboards_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  Claim M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) (Bound.finite) (Bound.atMost (fun w => (M.size w ^ 2)))

def obligation_lb_Dobrev2006Searching_async_whiteboards_1 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, ((M.size w ^ 2)) ≤ M.time alg w
```

After (the `O` keeps its constant, and the `Ω` keeps its constant, its worst case over the
instances and the size of the instances):

```lean
def obligation_Dobrev2006Searching_async_whiteboards_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  Claim M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2)))

def obligation_lb_Dobrev2006Searching_async_whiteboards_1 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  NeedsOmega M (fun alg w => M.time alg w) (fun w => (M.size w ^ 2))
```

And the tightness of that time -- the survey's `Θ(n^2)`, which is both halves -- is:

```lean
def obligation_optimal_time_async_whiteboards (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  ThetaBound M (Bound.atMost (fun w => (M.degree w + 1))) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2))) (fun alg w => M.time alg w) (fun w => (M.size w ^ 2))
```

### 6.4 One thing that changed besides the shapes

The tightness of a **memory** used to put the bound of the memory in the *time* slot of the
claim, because the claim has one slot for the time and the generator wrote the bound of
the measure it was about in that slot.  The bound now goes into the slot of its own
measure (`SLOT` in the generator), so the claim of a tightness of the memory constrains the
memory and leaves the time free.  This is the difference between

```lean
-- before: the claim part of the obligation, with the memory bound in the time slot
Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.atMost (fun w => Nat.log2 (Nat.log2 (M.size w))))
-- after: the memory bound in the memory slot, the time slot free
ThetaBound M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (Nat.log2 (M.size w)))) (Bound.finite) (fun alg w => M.bits alg w) (fun w => Nat.log2 (Nat.log2 (M.size w)))
```

The names of the declarations, and the number of them, are the same.

### 6.5 What is still missing

* The Ω-shape needs the size of the instance, and it uses `M.size w ≥ N`.  The model does
  not say that every size is realised by an instance, so the shape asks for instances of
  arbitrarily large size rather than for one instance of every size.
* A bound that the survey writes with an `O` *and* something else (`2n log n + O(n)`) is
  still not read: the parser reads one expression, not a sum with an asymptotic term.
* The tightness of the number of agents and of the number of colours is still only stated
  when the survey records an exact number (`AgentComplexityIs`, `ColourComplexityIs`); the
  `Θ(n/√log n)` agents of `exploration`/`hypercube` is a comment, because the model counts
  the agents of an algorithm and not of an instance.


### 6.4 Correction (main session, 21 October 2026)

The first version of the Ω-shapes put the constant on the wrong side: `c · f w ≤ μ` with
`c` a positive natural number forces `μ ≥ f`, which is an exact bound and claims more than
an `Ω` (a measure that is `f / 2` is `Ω(f)`, but fails it).  The constant now multiplies the
measure: `NeedsOmega` asks for `f w ≤ c · μ alg w`, `NeedsOmegaEach` rules out
`c · μ alg w < f w`.  The lemma `NeedsOmega.exists`, which relied on the wrong side, is
replaced by `NeedsOmega.of_exact`.

## 7. The real measures of the search families (21 October 2026)

The four families of the survey's model **search in geometric domains** -- `evacuation`,
`linear-search`, `patrolling` and `chauffeuring` -- are scored by a measure that is a
**real** number: the **competitive ratio** of the robot that searches for the target (the
time until it reaches the target, divided by the distance to the target), the
**evacuation time** of the disk, the **idle time** of the fence.  The Framework's model
had one measure, `time : Algo → World → ℕ`, a number of rounds, and the generator could
therefore not read those bounds off: it left them unconstrained ("could not be read off"),
and the proofs of those obligations proved less than the survey.

### 7.1 What the Framework gained

`MobilityMatters/Formalization/Framework.lean` now has a second, **real** measure, and the
shapes of a claim and of a lower bound on it.

```lean
structure Model where
  ...
  /-- the time the algorithm takes, in the instance -/
  time : Algo → World → ℕ
  /-- the **real** measure the algorithm achieves, in the instance: the competitive ratio
  of the search families, the evacuation time of the disk, the idle time of the fence.
  ...  By default the real measure *is* the time, read as a real number. -/
  cost : Algo → World → ℝ := fun alg w => (time alg w : ℝ)

/-- A **real bound** on a measure, as the survey records it for the families whose measure
is a real number ... -/
inductive RBound (W : Type _) where
  | atMost (r : ℝ)
  | atLeast (r : ℝ)
  | exact (r : ℝ)
  | finite

def RBound.holds {W : Type _} : RBound W → (W → ℝ) → Prop
  | .atMost r, g => ∀ w, g w ≤ r
  | .atLeast r, g => ∀ w, r ≤ g w
  | .exact r, g => ∀ w, g w = r
  | .finite, _ => True

/-- **A claim of the survey on a real measure** ... -/
def RClaim (M : Model) (a c b : Bound M.World) (t : RBound M.World) : Prop :=
  ∃ alg : M.Algo,
    Bound.holds a (fun _ => M.agents alg) ∧ Bound.holds c (fun _ => M.colours alg) ∧
    Bound.holds b (fun w => M.bits alg w) ∧ RBound.holds t (fun w => M.cost alg w) ∧
    ∀ w : M.World, M.Solves alg w

/-- **A lower bound of the survey on a real measure**: no algorithm that meets the goal in
*every* instance has a real measure below `r`. ... -/
def RNeeds (M : Model) (r : ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, r ≤ M.cost alg w
```

The shape of `RClaim` is the shape of `Claim`, with the bound of the time replaced by a
bound on the real measure: the same number of obligations, the same number of goals in a
proof.  `RNeeds` is the *worst-case* reading of a lower bound (the **adversary** chooses
the instance), and not the per-instance reading of `Needs`: "a strategy that claims less
than `r` fails in *every* instance" is a stronger claim, and not the statement of the
papers -- the survey's own files work around it in the same way
(`MobilityMatters/Survey/EvacuationLine.lean`, `NeedsRatio`).

The sanity lemmas are `RBound.exact_atMost`, `RBound.exact_atLeast`,
`RBound.exact_of_atMost_atLeast`, `RBound.finite_holds`, `RClaim.exact_atMost`,
`RClaim.exact_atLeast` and `RNeeds.of_le`, with the model `ratioModel` (the single robot
of the linear-search family, whose competitive ratio is the constant `9`) and its
lemmas `ratioModel_cost`, `ratioModel_rclaim` and `ratioModel_rneeds`: the real shapes are
not vacuous.  All of them depend on `propext`, `Classical.choice` and `Quot.sound` only.

### 7.2 The rules of the translation of a real bound

`scripts/formalize.py` reads the survey's value in closed form, with a small parser of its
own (`real_expr`), which reads

* the numbers -- an integer `9`, and a decimal `2.3367`, which is read as the exact
  rational `((23367 : ℝ) / 10000)`;
* `π` (`\pi`), the square roots (`\sqrt{3}`, `\sqrt 2`), and the arithmetic on them, with
  the products the survey writes without a sign (`2\pi`, `4\sqrt{3}`);
* the relation the survey writes in front of the value (`< 4.22` is an upper bound,
  `> 1 + 2π/3 + √3` a lower one).

A value that mentions a **parameter of the instance** is *not* read, and the obligation
keeps the natural shape it had before: the number of rays `m`
(`1 + 2m^m/(m-1)^{m-1}`), the number of robots `k` (`3 + π/k`, `√3 + 3/k`), the density
`f/k`, the speed ratio `v`, the parameter `σ` of the priority evacuation, the angle `α`
of the search-and-fetch, and every value the survey writes in words ("partition optimal
for `k = 2`", "matching", "NP-hard").

A value the survey writes as an **approximation** ("≈ 4.5911") is read as the paper's
value, rounded at the last digit, in the direction that keeps the statement true:

* for a **result**, the bound is `atMost` of the value rounded **up** (`4.5911` becomes
  `4.5912`), because a strategy that achieves `4.5912` may well be the one the paper
  reports;
* for a **lower bound**, the bound is `atLeast` of the value rounded **down** (`4.5911`
  becomes `4.5910`), because the paper's value is an approximation of the true one, and a
  lower bound rounded up might be false.

The docstring of every such obligation says so.  When the survey's **note** gives the exact
closed form of an approximate value, that form is used instead of the approximation.

### 7.3 Before and after

**The result of the variant "One robot on a line"** [BaezaYates1993Searching]: the
doubling strategy has competitive ratio `9`.

Before (the bound is on the *natural* measure, and the number of rounds is not the
competitive ratio):

```lean
def obligation_BaezaYates1993Searching_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.exact 9)
```

After (the bound is on the real measure `cost`):

```lean
def obligation_BaezaYates1993Searching_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost 9)
```

**The lower bound of the same variant** (no deterministic strategy has a competitive ratio
below `9`):

Before:

```lean
def obligation_lb_BaezaYates1993Searching_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  Needs M (fun alg w => M.time alg w) 9
```

After:

```lean
def obligation_lb_BaezaYates1993Searching_line_0 (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  RNeeds M 9
```

**The tightness of the same variant** (the competitive ratio is exactly `9`):

Before:

```lean
def obligation_optimal_time_line (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.exact 9) ∧ Needs M (fun alg w => M.time alg w) 9
```

After:

```lean
def obligation_optimal_time_line (M : Model) (hassumptions : M.assumptions = assumptions_line) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact 9) ∧ RNeeds M 9
```

**The result of the variant "Two wireless robots, disk"**
[Czyzowicz2014Evacuating]: the evacuation time is `1 + 2π/3 + √3`.

Before (the value could not be read off, so the measure was left unconstrained):

```lean
-- The bound(s) time 1+2\pi/3+\sqrt{3} could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Czyzowicz2014Evacuating_disk_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_wireless) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)
```

After:

```lean
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)).
def obligation_Czyzowicz2014Evacuating_disk_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_wireless) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)))
```

**The result of the variant "One randomized robot on a line"** [Kao1996Randomized]: the
expected competitive ratio is `≈ 4.5911`.

Before:

```lean
-- The bound(s) time \approx 4.5911 could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Kao1996Randomized_line_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_randomized) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)
```

After (the value rounded **up**, because it is the bound of a result):

```lean
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on the
-- model's real measure `cost`: the measure is at most ((45912 : ℝ) / 10000).
-- The survey writes the bound as an approximation (`\approx 4.5911`), so the value is
-- rounded **up** at the last digit -- the direction that keeps the claim
-- true of the paper's own value; the survey's value is in the text above.
def obligation_Kao1996Randomized_line_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_randomized) : Prop :=
  RClaim M (Bound.finite) (Bound.finite) (Bound.finite) (RBound.atMost ((45912 : ℝ) / 10000))
```

and its lower bound, rounded **down**, because it is the bound of a lower bound:

```lean
def obligation_lb_Kao1996Randomized_line_randomized_0 (M : Model) (hassumptions : M.assumptions = assumptions_line_randomized) : Prop :=
  RNeeds M ((45910 : ℝ) / 10000)
```

### 7.4 The count

Of the **123** records of the four search families (the results, the lower bounds and the
tightnesses), **57** now carry the survey's real bound -- and each of them is a
declaration, so 57 obligations of the survey now carry their bound, against **0** before.

| family | records | carrying their real bound |
|---|---|---|
| `linear-search` | 18 | **7** |
| `evacuation` | 88 | **47** |
| `patrolling` | 11 | **0** |
| `chauffeuring` | 6 | **3** |
| **total** | **123** | **57** |

`python3 scripts/formalize.py --stats` prints the count in a last column, "real bounds".

The 66 that do not carry their bound are the records whose value the survey writes with a
**parameter of the instance** -- the number of rays `m` (`1 + 2m^m/(m-1)^{m-1}`), the
number of robots `k` (`3 + π/k`, `√3 + 3/k`), the density `f/k`, the speed ratio `v`, the
parameter `σ` of the priority evacuation, the angle `α` of the search-and-fetch -- or in
**words** ("partition optimal for `k = 2`", "4/3 × partition", "(f+1)|E|/k",
"(f+1)·CPT(G)/k", "matching", "NP-hard", "optimal for every speed ratio"), together with
the tightnesses whose status is not "tight" (a "gap" or a "near"), which the generator
records as a comment in any case.  Every one of the **11** obligations of `patrolling` is
of that kind: the survey writes the idle time of the fence in words.

### 7.5 What the change broke, and what was done about it

The search families' models now set the real measure `cost`, and the obligations of those
families have a new shape; the files that state or prove them were adjusted.

| file | what changed |
|---|---|
| `MobilityMatters/Survey/LinearSearch.lean` | the obligation of the variant "One robot on a line" is proved with the real measure (`model_line.cost doublingStrategy w = 9`); the obligation of the variant "One randomized robot on a line" is now the survey's own value (`4.5912`), which the file does **not** prove: it is stated (`stmt_obligation_Kao1996Randomized_line_randomized_0`), and the weaker statement that a randomized strategy with a finite expected competitive ratio exists is proved (`randomSide_expectedRatio_le_9`, at most `9`) |
| `MobilityMatters/Survey/EvacuationLine.lean` | the models set `cost` to the competitive ratio `A.T` |
| `MobilityMatters/Survey/EvacuationDisk.lean` | the models set `cost` to the evacuation time `alg.T` |
| `MobilityMatters/Survey/Patrolling.lean` | the models set `cost` to the idle time (the one the goal asks for: `1` for the segment and the circle, `(f+1)·CPT(G)/k` for the graph) |
| `MobilityMatters/Assemble/Search.lean` | the assembled model sets `cost` to the bound the strategy claims, `alg.1.T` |
| `MobilityMatters/Survey/EvacuationPolygons.lean` | **not** one of the files of the brief, and it broke all the same: the obligations of the variants "Two face-to-face robots, equilateral triangle" and "Two face-to-face robots, square" now carry the real bound `2.3367` and `3.4645`, and the two lower bounds of the triangle carry `1 + 2/√3` and `√3`.  The file was adjusted in the same way: the models set `cost` to the evacuation time, the two "iff" characterisations now say the survey's bound (`A.T ≤ 23367 / 10000`, `A.T ≤ 34645 / 10000`), and the lower bound of the variant "Triangle, any number of face-to-face robots" -- which the file proved in the *rounded* natural measure, where the survey's `√3` was read as `Nat.sqrt 3 = 1` -- is now **stated** (`stmt_obligation_lb_Chuangpishit2020Triangles_triangle_many_f2f_0`), with the trivial lower bound it proved kept as `triangle_many_f2f_time_ge_dist` |

### 7.6 Caveats

* **The bounds that mention a parameter of the instance** (section 7.4) are still not
  stated.  They would need a real measure that depends on the instance -- the number of
  rays, the number of robots -- and the `RBound` of the Framework is a constant.  A
  `RBound` whose bound is a function of the instance would state them.
* **The lower bound is the worst-case one** (`RNeeds`), as the survey's own reading of a
  bound on the competitive ratio.  The per-instance reading of `Needs` is stronger, and
  the survey's files work around it (`NeedsRatio`).
* **The value of the measure is the one the strategy claims** (`A.T`), and not the time
  it really takes: the models' `Solves` says that the strategy reaches the exit in that
  time, so the claim is the survey's.
* **Two verification files are now stale**: `verify/survey/linear-search.md` says that the
  obligation of the variant "One randomized robot on a line" is *proved* (it is now
  stated), and `verify/survey/evacuation-polygons.md` describes the two lower bounds of
  the triangle as proved in the rounded natural measure.  Neither file is one of the files
  of this task.

## 8. The lower bound on a real measure is a **supremum** (21 October 2026)

### 8.1 What was wrong with the reading of `RNeeds`

Section 7 gave the Framework a **real** measure and the two shapes that go with it, `RClaim`
and `RNeeds`.  The reading of `RNeeds` was the *attained* one: every algorithm that meets
the goal in every instance has, in **some** instance, a real measure of at least `r`.

```lean
def RNeeds (M : Model) (r : ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, r ≤ M.cost alg w
```

That is **false** for the measure the survey means, the *real* competitive ratio of a
strategy, and it would be false for a bound the survey records as true.  A competitive
ratio is a *supremum* over the positions of the target, and it is very often not attained:
the doubling strategy on the line has competitive ratio `9`
[BaezaYates1993Searching, Theorem 2.1], but **no target gives exactly the ratio `9`** --
the target `4.1` on the right is found at the time `34.1`, and the ratio of the target
`2^(2n) + 1` is `9 - 10/(2^(2n) + 1)`, which comes arbitrarily close to `9` from below.
A reading that asks for an instance whose measure is at least `9` would therefore rule out
the very strategy the survey's bound is about.

### 8.2 What the Framework says now

The bound is read as a **supremum**: for every `ε > 0` there is an instance whose real
measure is at least `r - ε`.  This is what "the supremum of the measure over the instances
is at least `r`" says, and it is what the papers state.

```lean
def RNeeds (M : Model) (r : ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∀ ε > 0, ∃ w : M.World, r - ε ≤ M.cost alg w
```

The name, the type and the arity of `RNeeds` are unchanged, so **no obligation of the
survey changed shape and no name changed**: the 57 obligations that carry a real bound
(section 7.4) read exactly as before.  The old reading is kept, under a new name, and the
Framework says how the two relate.

```lean
/-- The attained reading of a lower bound of the survey on a real measure ... -/
def RNeeds.attained (M : Model) (r : ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.Solves alg w) → ∃ w : M.World, r ≤ M.cost alg w

/-- An attained lower bound is a supremum lower bound. -/
theorem RNeeds.of_attained {M : Model} {r : ℝ} (h : RNeeds.attained M r) : RNeeds M r

/-- A measure that does not depend on the instance: the two readings agree. -/
theorem RNeeds.of_const_cost {M : Model} {r : ℝ} (hw : Nonempty M.World)
    (hc : ∀ alg : M.Algo, ∀ w : M.World, M.cost alg w = M.cost alg (Classical.choice hw)) :
    RNeeds M r ↔ RNeeds.attained M r
```

`RNeeds.of_attained` is the requested implication: the old reading implies the new one.
`RNeeds.of_const_cost` says that the two readings coincide when the measure does not depend
on the instance -- which is the case for most of the models of the search families in this
library, where the real measure is the time the strategy claims (`A.T`).  The other sanity
lemmas of section 7 were adjusted to the new reading: `RNeeds.of_le` (a uniform lower bound
implies a supremum lower bound) and `ratioModel_rneeds` (the model of the constant ratio),
and the attained reading of the latter is now also stated (`ratioModel_rneeds_attained`).

### 8.3 The generator

The *shape* of the obligations did not change, so `scripts/formalize.py` needed no change
in what it emits; the **note** it puts on every lower bound with a real bound now says that
the bound is a supremum:

```lean
-- The measure of this family is a **real** number (the competitive
-- ratio, the evacuation time, the idle time), so the bound is stated on
-- the model's real measure `cost`: no algorithm that meets the goal in
-- every instance has a real measure below ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)).
-- The bound is a **supremum** (`RNeeds` reads it as
-- `∀ ε > 0, ∃ w, ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3)) - ε ≤ M.cost alg w`): a competitive
-- ratio is very often not attained, so the bound is not a maximum.
def obligation_lb_Czyzowicz2014Evacuating_disk_two_wireless_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_two_wireless) : Prop :=
  RNeeds M ((1 + ((2 * Real.pi) / 3)) + Real.sqrt (3))
```

`MobilityMatters/Formalization/Claims.lean` was regenerated with the new notes; the
propositions it contains are byte for byte the ones of section 7.

### 8.4 What the change broke, and what was done about it

| file | what changed |
|---|---|
| `MobilityMatters/Formalization/Framework.lean` | `RNeeds` is read as a supremum; `RNeeds.attained` (the old reading), `RNeeds.of_attained` and `RNeeds.of_const_cost` are added; `RNeeds.of_le` and `ratioModel_rneeds` are adjusted, and `ratioModel_rneeds_attained` is added |
| `MobilityMatters/Formalization/Claims.lean` | regenerated: the notes of the 57 real lower bounds say that the bound is a supremum.  **No proposition changed** |
| `MobilityMatters/Survey/EvacuationPolygons.lean` | the characterisation of the survey's lower bound for the variant "Two face-to-face robots, equilateral triangle" (`obligation_lb_Chuangpishit2020Triangles_triangle_two_f2f_0_iff`) unfolds `RNeeds`, so its **proof** was rewritten for the new shape.  Its **statement** is unchanged: the evacuation time of a strategy does not depend on the instance, so the two readings agree (`RNeeds.of_const_cost`) |
| `MobilityMatters/Survey/LinearSearch.lean` | the sanity check of section 8.5, and the docstrings of the lower bound and of the optimality claim of the variant "One robot on a line" |

### 8.5 The sanity check: the doubling strategy's ratio comes arbitrarily close to `9`

`MobilityMatters/Survey/LinearSearch.lean` now proves, about the **doubling strategy** of
[BaezaYates1993Searching]:

* `doubling_firstTime_right`: the time at which the strategy first reaches a target `x ≥ 1`
  on the right is `tripStart (evenTripIdx x) + x` -- the moment it reaches `x` on the first
  trip that turns beyond `x`;
* `evenTripIdx_turning`: the first trip on the right that turns beyond the target
  `2^(2n) + 1` is the trip `2n + 2`;
* `doubling_not_within`: **for every `ε > 0` there is a target `x` at distance at least 1
  that the robot reaches only after the time `(9 - ε) · |x|`**.  The witness is the target
  `2^(2n) + 1` with `n` large: it is found at the time `9 · (2^(2n) + 1) - 10`, so its ratio
  is `9 - 10/(2^(2n) + 1)`, which comes arbitrarily close to `9` from below;
* `doubling_sup_reading`: the same statement, as the sanity check of the sup reading;
* `doublingRatioAt`: the **competitive ratio of the strategy in the instance of the target
  `x`** -- the time at which the robot first reaches `x`, divided by the distance to it,
  which is the survey's own `MobilityMatters.Search.competitiveRatio`;
* `doublingRatioAt_le_9`: that ratio is at most `9` in every instance;
* `doublingRatioAt_turning`: the ratio in the instance of the target `2^(2n) + 1` is
  `9 - 10/(2^(2n) + 1)`, so it is always *below* `9`;
* `doublingRatioAt_tends_to_nine`: **for every `ε > 0` there is a target whose ratio is
  greater than `9 - ε`**;
* `doubling_satisfies_sup_reading`: the sup reading of `RNeeds` **over the model**
  `model_line` holds for the doubling strategy and `r = 9`: for every `ε > 0` there is an
  instance whose real measure is at least `9 - ε`.

The **supremum** of the doubling strategy's ratio over the instances is therefore exactly
`9`, and it is never attained -- which is the point: the lower bound of the survey is a
statement about a supremum, and the reading of `RNeeds` has to be the one of section 8.2.

### 8.6 Caveats

* **The obligations of the survey did not change.**  The reading of `RNeeds` changed, and
  the propositions of `Claims.lean` are the same; what the new reading buys is that the
  obligations are *true* where the survey records them as true.
* **In most of the models of this library the two readings agree** (section 8.2): the real
  measure is the time the strategy claims (`A.T`, the competitive ratio of a fixed
  strategy), and it does not depend on the instance.  The exceptions are the model of the
  variant "One robot on `m` rays", whose measure depends on the number of rays, and the
  graph fence of the patrolling family, whose measure depends on the fence.  A model whose
  measure is the *instance-level* competitive ratio -- the time at which the robot first
  reaches the target, divided by the distance to it -- would make the two readings differ,
  and the doubling strategy is the witness (`doubling_not_within`).
* The lower bound of the survey for the variant "One robot on a line" is still **not
  proved**: `stmt_obligation_lb_BaezaYates1993Searching_line_0` is stated, and the classical
  adversary argument of [BaezaYates1993Searching, Theorem 2.1] is not formalised.



## The inhabitation guard (5 Nov 2026)

The existence shapes of `Formalization/Framework.lean` now ask their witness to **admit an
instance**, as `QuestionOn` (and its witness `QuestionOn.Met`) already did:

* `Claim` and `RClaim`: `… ∧ (∃ w, M.admits alg w) ∧ ∀ w, M.admits alg w → M.Solves alg w`;
* the upper halves of `ColourComplexityIs` and `AgentComplexityIs` (the lower halves are
  unchanged); `ThetaBound` and `ThetaBoundTime` inherit the guard from `Claim`, and `Question`
  (`¬ Claim`) now reads "no algorithm within the bounds admits an instance and solves every
  instance it admits";
* the shapes the generator writes out itself: `approx_claim` (the approximation rows of
  `black-hole-search/sync-map`) and `degree_class` (the per-degree-class agent bounds of
  `black-hole-search`), which asks for an algorithm only for a non-empty degree class
  (`∀ d, (∃ w, M.degree w ≤ d) → ∃ alg, … ∧ (∃ w, M.admits alg w ∧ M.degree w ≤ d) ∧ …`).

Without the guard an algorithm that admits no instance -- a program written for a team or a
start the model has no instance of -- met every `Claim` vacuously (the program with no robot of
the generated ring models of `oblivious-exploration`, `GeneratedRingUpper.zeroProgram_not_witness`).
Every booked proof was given its witness; no booked row lost its status.  The generated
propositions that changed text are the six inline shapes above (four `degree_class` rows and
the two approximation rows of `black-hole-search`, all `STATED ONLY`); the others changed
through the Framework definitions.  `Model.excluding` (Framework) removes the instances a
family's sources exclude (`SOURCE_EXCLUSIONS` of `scripts/generate_models.py`, reported in
`00-models.md`).

## Program-class preconditions of lower bounds — 6 Nov 2026

A lower bound whose source holds only for a **class of programs** carried that precondition as
a `-- The precondition: …` comment above an obligation over every admitted program.  The audit
of every stated lower-bound row with such a comment (285 rows) is
`proof/generator-preconditions-2026-11-06.md`; 7 lower bounds and 3 optimality rows had a
program class that changes the statement.

* **Framework** (`Formalization/TeamFromInstance.lean`): `Model.onPrograms M P`, the model with
  only the programs of the class `P`; `Model.ProgramsMet M P` (a solver in the class, the
  non-vacuity witness of a restricted lower bound); `NeedsOmegaTime.onPrograms`,
  `NeedsOmegaTimeT.onPrograms`, `NeedsOmegaT.onPrograms`, `QuestionOnT.onPrograms` (the
  unrestricted bound implies the restricted one), `ClaimT.of_onPrograms`; the generic classes
  `TeamAtMostDegreeSucc` and `TeamBelowTwiceDegree`.  `Formalization/CollaborativeBounds.lean`:
  `Measures.onPrograms`, `CompetitiveLower.onPrograms`.
* **Generator** (`scripts/formalize.py`): the reviewed table `PROGRAM_CLASS`, keyed by
  obligation, checked against the survey's words, every entry used.  A generic class is written
  in the statement; a class that reads the family's own programs is a parameter
  `programs : M.Algo → Prop` of the obligation, supplied by the binding (as `measures` is).
* **Rows** (statement changed, status kept): `black-hole-search` `lb_Dobrev2006Searching_async_whiteboards_1`,
  `optimal_time_async_whiteboards`, `lb_Balamohan2016Tokens_tokens_1`; `collaborative-exploration`
  rows 8 and 9 (bound to `TreeSilentPrecondition.countBlindClass`, met by row 7's solver);
  `decontamination` `lb_Flocchini2008Hypercubes_hypercube_0`; `gathering` row 38 (PROVED for every
  class); `online-exploration` row 20; `scattering` rows 7 and 9.

## Instance preconditions and class `L` — 6 Nov 2026

Follow-up of the program-class lane (`proof/generator-preconditions-2026-11-06.md`, §10).

* **Generator** (`scripts/formalize.py`): a reviewed table `INSTANCE_CLASS`, keyed by
  obligation, checked against the survey's words, every entry used.  A precondition on the
  instances that the generic `Model` cannot state (it reads a parameter of the instance the
  generic model does not have) is a parameter `instances : M.World → Prop` of the obligation,
  supplied by the binding, as `programs` is for `PROGRAM_CLASS`; the generator refuses a
  statement that reads `instances` without an entry.
* **Rows** (statement changed, status kept):
  * `k-grouping` `lb_Efrima2009Partition_no_compass_0` and `optimal_time_no_compass`:
    `QuestionOn M instances …`, the class "`k > 1`" (`KGrouping.Instance.ManyGroups`:
    `1 < k < n`, `k ∣ n`); STATED ONLY, no model;
  * `gathering-oblivious-graphs` row 15 (`lb_Klasing2008Ring_ring_async_weak_1`): from "every
    two-robot start fails" to the team-two impossibility on every ring,
    `∀ n ≥ 3, QuestionOnT M (fun w => M.size w = n) (Bound.exact 2) …` ([Klasing2008Ring]
    Proposition 2.1(1); the start at odd distance is the adversary's); STATED ONLY (NO MODEL).
* **Class `L` defined** (`Survey/Gathering/TwoRobotNormalised.lean`, section `ClassL`):
  `ClassL` on the programs of `model_two_fcom_ssync`; `gathering` row 38 bound to it
  (`row38_classL`) and non-vacuous in it (`row38_classL_nonvacuous`: Algorithm 3 is an
  `L`-algorithm, and so is the one-colour idle program).  Status kept (PROVED).
* **Not defined**: the monotone decontamination strategies (the engine does not compute the
  contamination), forward-greedy (no model), bit-optimal (no random-bit measure).

## 11 Nov 2026: per-degree-class time lower bounds; the event model of `static-ring`

* **`PROGRAM_CLASS.per_degree`** (`scripts/formalize.py`): a lower bound whose class of programs
  is read in `Δ` is stated per degree class, `∃ d₀, ∀ d ≥ d₀, NeedsOmegaTimeT (M.onPrograms C_d)
  f_d (fun w => M.degree w ≤ d)` (the programs solve only the admitted instances of the class;
  `f_d` reads `M.degree w` as `d`).  Applied to `lb_Dobrev2006Searching_async_whiteboards_1`, the
  lower half of `optimal_time_async_whiteboards` (`C_d = agents ≤ d + 1`), and
  `lb_Balamohan2016Tokens_tokens_1` (`∃ p q, p < 2q ∧ …`, `C_d = q · agents ≤ p · d`).  The
  previous statements (solvers of every admitted instance, an empty class) are kept as
  `GeneratedShape.legacy_lb_*`.  Only these three obligations of `Claims.lean` changed.
* **`UDEPLOY_EVENT_MODELS`** (`scripts/generate_models.py`): `model_static_ring_fifo`, the event
  engine `Assemble/UniformDeploymentAsync.lean` (FIFO links, one atomic action at a time, local
  messages) for `uniform-deployment-graphs`/`static-ring`; `Claims.lean` unchanged.
