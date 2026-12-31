# One colour: no terminating ring exploration under SSYNC, for every team (`OneColourGap`)

Date: 6 November 2026. Lean: `MobilityMatters/Survey/ExplorationLuminous/OneColourGeneral.lean`.
Earlier work: `proof/ring-async-stop-one-colour.md` (the gap), `proof/ring-async-stop-k4-proof.md`
(the case `k = 4`, 247 leaves on `C_5`/`C_6`).

## 0. Status

* **Proved, and formalised, for every team.** Take a well-defined one-colour rule table for any
  number `k ≥ 1` of robots (`φ = 1`, exact counts, towers allowed, no chirality). Take any start
  on a ring `C_n` with `n ≥ (k + 1)(4k + 3)`. Then some fair SSYNC execution never visits some
  node. In particular it is neither a terminating nor a perpetual exploration.
* **Consequences, in Lean:**
  * `oneColourGap_ssync`: `OneColourGapSSYNC`;
  * `oneColourGap`: `OneColourGap`, the ASYNC version;
  * `optimal_colours_async_stop`: the row `optimal_colours_ring_async_stop` itself, through
    `GeneratedRingAsyncStop.optimal_colours_async_stop_of_gap`. The colour complexity of
    terminating ring exploration under ASYNC with `φ = 1` is two.
* **How long the proof is.** It uses no case analysis on rule tables and no search: one
  scheduler, one potential and one invariant. It supersedes the 247-leaf proof for `k = 4`,
  which stays valid. That proof uses the small rings `C_5` and `C_6`; this one uses large rings.

## 1. The model

It is the model of `Papers/Ooshita2022Ring.lean`, used by `OneColourGapSSYNC`:
* **Views.** A robot sees the numbers `l`, `o`, `r` of robots on its left neighbour, its own
  node and its right neighbour (written `l(o)r`). There is one colour and no chirality.
* **Rules.** A table is well-defined (`WellDefined`): `l(o)r` and `r(o)l` get mirrored rules. So
  a symmetric view `l(o)l` gets `none`, `stay` or `← ∨ →` (`RespectsSymmetry`).
* **Starts.** The start is any configuration, towers allowed, chosen by the algorithm on each
  ring.
* **Scheduler.** It is fair SSYNC (`Execution`): at each step a non-empty set of robots
  executes a full cycle. The scheduler fixes the side of every `← ∨ →`, robot by robot. Every
  robot is activated infinitely often.
* **Success.** Success is `ExploresTerminating`: every node is visited, and from some time on
  no robot is enabled.

## 2. The literature

The check of `proof/ring-async-stop-one-colour.md` §3 stands, and a short search was made for
this note:
* [Datta2013Local] (arXiv 1205.5003), Theorem 3.1, proves the SSYNC impossibility for protocols
  that must work from **every towerless** start. Its proof is a case analysis on the rules
  enabled in a towerless 1-block.
* [Ooshita2022Ring], Table 1, quotes that result.
* Grid results (Bramas–Devismes–Lafourcade; Durand et al.) prove visibility-one impossibilities
  on infinite grids. They concern another graph class.

Neither search found a result for designated starts with towers on rings, nor this potential
argument.

| paper | model | result | answers the question? |
|---|---|---|---|
| [Datta2013Local] Thm 3.1 | SSYNC, `φ = 1`, oblivious, every towerless start | no terminating exploration | no: it needs the protocol to work from every towerless start; here the start is designated and may have towers |
| [Datta2013Local] Thm 3.2 | FSYNC, `φ = 1` | 5 robots necessary for towerless starts | no; in this model 4 robots with a tower suffice under FSYNC (`walker4Ring_solves`) |
| [Ooshita2022Ring] | luminous, `φ = 1` | 2 colours suffice under ASYNC | upper half of the row |

**Verdict.** As far as these checks go, the impossibility for designated starts with towers
is new, and so is the potential argument. Confidence: moderate. The search was short, and was
not a full forward-citation sweep.

## 3. The method

The search for `k = 4` showed that an adversary that moves one robot per step already defeats
every table. Small runs of the existing tree builder with a weaker adversary are in the
scratchpad, not in the repo (about 12 CPU-minutes in total, including a `k = 5` run on
`C_6`). That adversary moves **whole towers, one node per step**. It defeated every `k = 4`
table on `C_6`–`C_9`.

That suggested looking at what such a scheduler preserves. With one colour a tower never
splits. So the configuration is a cyclic sequence of *gaps*, and the rules can only move a
tower in a few ways. A potential over the gaps settles the question.

## 4. The result and its proof

**Theorem** (`one_colour_unvisited`). Let `A` be a well-defined one-colour table, `k ≥ 1`, and
`n ≥ (k + 1)(4k + 3)`. From every configuration of `k` robots on `C_n`, some fair SSYNC
execution of `A` never visits some node.

### 4.1 The tower scheduler

**Steps.** Each step activates **all the robots of one node**. If their rule is `← ∨ →`, the
scheduler sends them all the same way.
* All the robots of a node see the same view, so they take the same action.
* Hence a tower moves as a whole, and it never splits.
* After a move, the node it left is empty. The tower either lands on an empty node or merges
  with the tower there.

The occupied nodes are called *towers*. The *gap* of a tower is the distance to the next tower
clockwise; gaps are at least `1`. A tower is *isolated* if both its gaps are at least `2`.

**What the rules allow.** Consider a tower whose rule moves it into an empty node.
* An isolated tower has a symmetric view `0(o)0`, so its rule is `none`, `stay` or `← ∨ →`.
* So a rule that does not depend on the scheduler moves a tower into an empty node only if
  the tower is not isolated (`det_not_isolated`).
* The tower then moves **away** from an adjacent tower: its gaps `(1, g)` become `(2, g − 1)`.

**The scheduler's choices** (`mainDec`). The main steps serve the robots in turn: main step `m`
serves robot `m mod k`. Let `x` be the node of the robot served.
1. If the robot's rule does not move it, only that robot is activated, and nothing changes.
2. If the rule moves it the same way whatever the scheduler chooses, the whole tower moves. The
   result is a merge or an *away move*.
3. If the rule is `← ∨ →`, the scheduler decides:
   * if a neighbour of `x` is occupied, it merges the tower into it;
   * else, if the tower is *squeezed* (gaps `(2, 2)`), it moves the tower either way;
   * else one gap is at least `3`. The scheduler moves the tower into that gap, and at the
     next step moves it back. This is a **shuttle** (`shuttle_back`).

     After the first move the tower is still isolated, and it sees what it saw before
     (`view_shuttle`), so `← ∨ →` lets it come back. The configuration is then exactly the
     one before the shuttle.

**Fairness.** Main steps happen at least every other step, and main step `m` activates robot
`m mod k`. So every robot is activated infinitely often (`fair_run`). Every activation set is
non-empty (`good_nonempty`).

### 4.2 The potential

Let `Om(c)` be the sum, over the towers, of `φ(gap)`, where `φ(1) = 2`, `φ(2) = 1` and
`φ(g) = 0` for `g ≥ 3` (`Om`). Locally, a tower on `y` contributes `2` if `y + 1` is occupied,
and `1` if `y + 1` is empty and `y + 2` is occupied.

A step changes at most two gaps, those of the moving tower (`om_local`, `om_right`,
`om_left`). This gives three facts.

* **Merge** (`om_merge`). The gap `1` disappears and the other gap `g` becomes `g + 1`. So `Om`
  drops by at least `2`.
* **Away move** (`om_rule`). The gaps `(1, g)` become `(2, g − 1)`, so `Om` changes by
  `−1 + φ(g − 1) − φ(g)`:
  * for `g = 2` or `g = 3` the change is `0`;
  * for `g ≥ 4` the change is `−1`.
* **Squeezed move** (`om_squeeze`). The gaps `(2, 2)` become `(3, 1)`, and the change is
  `−1 − 1 + 0 + 2 = 0`.

Shuttles restore the configuration. So `Om` never increases from one main step to the next.
Moreover `Om ≤ 2k` (`om_le`).

### 4.3 The invariant

Fix a node `z` and an integer `B ≥ 2`.

**Invariant** (`Inv`). No tower lies at distance less than `B + Om(c)` from `z`. Write
`R = B + Om(c)`.

**It is preserved** (`inv_merge`, `inv_rule`, `inv_squeeze`). Only a moving tower can come
closer to `z`; say it moves from `x` to `y = x ± 1`.
* **Merge.** The tower lands on a node that was already occupied, so no new node is occupied,
  and `R` drops.
* **Away move into a gap `g ≥ 4`.** `R` drops by `1`, and `y` is only one node closer to `z`
  than `x`, so `y` is at distance at least `R − 1` from `z`.
* **Away move into a gap of `2` or `3`.** `R` does not change.
  * Suppose `y` were at distance less than `R` from `z`, while `x` is not.
  * Then the window of radius `R ≥ 2` around `z` would contain `y` and the next two nodes past
    `y`.
  * One of those two nodes is the next tower, which is impossible.
* **Squeezed move.** `R` does not change.
  * Suppose `y` were in the window.
  * Its neighbours `x` and `x ± 2` are both towers, and a window of length `2R − 1 ≥ 3` that
    contains `y` contains one of its neighbours. That is impossible.
* **Shuttle.** The intermediate configuration does not occupy `z`, since `y` is adjacent to
  `x`, which is at distance at least `2` from `z` (`shuttle_clear`). The return step restores
  the configuration.

So in every configuration of the run, `z` is not occupied (`good_clear`).

### 4.4 The start

A start has at most `k` towers.
* Take the `k + 1` windows of `4k + 3` consecutive nodes centred at `i(4k + 3)`, for
  `i = 0, …, k`. They are disjoint because `n ≥ (k + 1)(4k + 3)`.
* So one of them is empty (`exists_clear`).
* Its centre `z` is at distance at least `2k + 2` from every tower.
* Set `B = 2k + 2 − Om(c₀)`. Then `B ≥ 2`, because `Om ≤ 2k`, and the invariant holds at the
  start. ∎

**Corollary** (`one_colour_fail`, `oneColourGap_ssync`, `oneColourGap`,
`optimal_colours_async_stop`).
* No one-colour algorithm, with any team, explores every ring `C_n` (`n ≥ 3`) and terminates
  under SSYNC, whatever start it designates on each ring. It fails on
  `C_{(k+1)(4k+3)}`.
* Hence it also fails under ASYNC (`solvesSSYNC_term_of_solvesASYNC`).
* With the upper half (two colours, the sequential variant of Algorithm 4), the colour
  complexity of the row is exactly two.

### 4.5 Why the argument needs one colour, SSYNC and no chirality

* **One colour.** With two colours, robots on one node can have different colours and
  different rules. A tower then splits *by rule*, which creates a new gap `1` and raises `Om`.
  The ASYNC algorithm with two colours does exactly that.
* **SSYNC.** Under FSYNC, two towers move at once (the `walker4Ring` crawler: a robot and a
  tower move together). Under the tower scheduler, one of them moves first, and the pair
  stalls.
* **No chirality.** With chirality, an isolated robot could move deterministically, say
  clockwise, and walk round the ring. Without it, its view is symmetric.

## 5. Computer checks

**Lean.**

| command | exit | time |
|---|---|---|
| `lake env lean MobilityMatters/Survey/ExplorationLuminous/OneColourGeneral.lean` | 0, no warnings | about 25 s |
| `lake build MobilityMatters.Survey.ExplorationLuminous.OneColourGeneral` | 0 | 1 min 50 s wall clock (including dependency checks) |

`#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for `one_colour_unvisited`,
`one_colour_fail`, `oneColourGap_ssync`, `oneColourGap` and `optimal_colours_async_stop`.
* There is no `sorry`, no `native_decide`, and no `decide +kernel`.
* The only `decide` calls are on Boolean identities with at most four variables (§4.2).

**Simulation** (scratchpad, not in the repo). The tower scheduler was run on random tables and
starts, for `k ≤ 9` on `C_{k(4k+5)}`: about 7,000 runs of 4,000–6,000 steps. `Om` never
increased. At most `3k` nodes were visited. The FSYNC walker of `RingStopFourOblivious` stops
after one step.

## 6. Caveats

* **Ring size.** The ring used is large: `(k + 1)(4k + 3)` nodes, 95 for `k = 4`. This is all
  the row needs, since an algorithm must work on every ring. The bound is not optimised.
* **Perpetual exploration too.** The theorem shows more than the row needs: one-colour robots
  with `φ = 1` cannot even explore perpetually under SSYNC on large rings, whatever the start.
  That matches what is known: two oblivious robots fail under FSYNC
  (`RingOneColour.two_robots_one_colour_not_perp`).
* **The model gives the scheduler per-robot sides for `← ∨ →`.** The proof uses only one side
  per node, which is the weaker assumption.

## 7. What remains open

Nothing for this row. The colour complexity of terminating ring exploration under ASYNC with
`φ = 1` is two, in this model, for every team.

A natural next question is the smallest ring on which every one-colour table fails, as a
function of `k`. For `k = 4` it is at most 6 (`C_5` or `C_6`, depending on the table), against
95 here.
