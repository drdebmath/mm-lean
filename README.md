# Mobility Matters in Lean

A Lean 4 + Mathlib formalisation of the survey
[*Mobility Matters*](https://debasishpattanayak.com/mobility-matters/) on mobile robots, mobile agents
and programmable matter: its models and assumptions, its results, lower bounds and open questions as
Lean statements, and machine-checked proofs of a growing part of them.
The website of the library is <https://debasishpattanayak.com/mm-lean/>.

## Status

On 31 December 2026, 975 of the 1,169 results and bounds of the survey (83.4%) are proved.

- The library builds without `sorry`, and every theorem uses only the axioms `propext`,
  `Classical.choice` and `Quot.sound`.
- **Proved** means: a Lean theorem has exactly the type of the row's generated statement. The row
  states a claim of a paper over the library's model of the variant.
- It does not always mean that the *paper's algorithm* is verified. Many upper bounds are proved with a
  program of our own, or with a repaired version of the published one. The docstring of each row's file
  names the source and lists the deviations, the parts not formalised and the readings chosen.
- Rows that are restricted, vacuous, refuted in the model or only stated are not counted. The status of
  every row, with the reason, is in `verify/survey/<family>.md`.
- Most of the Lean code was written by AI agents under the author's direction, and the statements were
  mostly reviewed by other agents. Lean checks the proofs; it cannot check that a statement says what its
  paper says. If you find one that does not, please open an issue.

## Where to start

- `MobilityMatters/Formalization/Claims.lean`: the generated statements, one per result, bound,
  optimality claim and open question.
- `MobilityMatters/Survey/<Family>/`: the models and proofs of each family of problems; the proved
  rows are mostly in `Rows/`.
- `MobilityMatters/Theorems/`: theorems that answer or sharpen questions of the survey.
- `Examples/`: small Lean files, one per assumption; run one with `lake env lean Examples/<name>.lean`.
- `DESIGN.md`: the architecture and the dependency rules.
- **[ASSUMPTIONS.md](ASSUMPTIONS.md)**: the catalogue. Every assumption, its atlas
  definition, its Lean definition (with a link), and the theorems that check the
  atlas's order on each axis. It is generated, so it stays in step with `../MobilityMatters/data`.
- **`result-preconditions.tsv`**: the preconditions of lower bounds, which describe
  proofs and instances rather than the model, so they are listed but not formalised.

## Representative problems

The assumptions are paired with **representative problems**: a catalogued setting of a problem that
makes the assumption, chosen by `scripts/representatives.py`. `MobilityMatters/Specs/` formalises what
each of these problems asks. `MobilityMatters/Representatives.lean` is generated: it names the Lean
definition of the assumption and the specification of its problem with double-backtick name literals, so
Lean rejects a link to a missing definition.

## Introduction and worked examples

- `site/lean-intro.html`: a basic introduction to how the assumptions are built in Lean
  (an assumption is a definition, levels are theorems, a problem is a specification,
  `Representatives.lean` pairs them, and `lake build` checks it all), following SSYNC.
- `Examples/<model-or-problem>--<axis>--<value>.lean`: one small file per assumption that
  asks Lean about the assumption, its problem, its entry in `Representatives.lean` and the
  theorems on its axis. Run one with `lake env lean Examples/<name>.lean`.
- `site/examples/`: one page per assumption explaining every line of that Lean code, the
  output Lean prints (recorded from real runs in `Examples/out/`), and what to expect,
  including the error a misspelt name produces. Build with `python3 site/build_examples.py`
  (it runs Lean only on example files that changed; delete `Examples/out/` to rerun all).
- `site/index.html` is the home page linking everything.
- `site/reports.html` is the index of the reports, one page per report, built from the Markdown
  of `proof/*.md` by `python3 site/build_reports.py`.

## Theorems

- **`Theorems/RendezvousSSync.lean`**: two oblivious robots cannot gather under SSYNC
  (Suzuki–Yamashita 1999). It holds even with rigid moves, a common unit, common
  chirality and fixed frames. The main theorem is `no_gathering_ssync`. `site/` holds a
  page that explains the proof; `python3 site/build.py` rebuilds it from the Lean source.

- **`Theorems/RingOblivious.lean`** answers a question the survey lists as open (*Exploration by
  luminous robots*, variant *Rings, ASYNC, perpetual, φ = 1*): three oblivious robots with
  visibility one **cannot** explore a ring perpetually under SSYNC, hence not under ASYNC, so two
  colours are necessary. `no_perpetual_exploration`: for every ring of `n ≥ 10` nodes, every
  algorithm and every starting configuration, the adversary has a fair SSYNC execution that never
  visits some node. It keeps each robot within one step of its start. The 430 adversary certificates
  (`RingOblivious/Certs.lean`, made by `search/emit_lean.py`) are checked by the kernel with
  `decide +kernel`; axioms are only `propext`, `Classical.choice`, `Quot.sound`. Rings of 5–9 nodes
  are covered by the exhaustive search `search/ring3.py` only; on 4 nodes some algorithms work.
  Explained in `site/new-result.html`.
  - **Proof by hand:** `proof/human-proof.md` (page `site/human-proof.html`, built by
    `python3 site/build_human_proof.py`). It covers `n ≥ 7`: six shapes, six lemmas, and the robots stay on
    at most 6 nodes. `search/human.py` runs that adversary against every algorithm and start.
  - **The proof by hand in Lean:** `Theorems/RingObliviousHand.lean`, theorem
    `Hand.no_perpetual_exploration (hn : 7 ≤ n)`. It follows the proof by hand lemma by lemma
    (`trapped_iso`, `trapped_pair`, `trapped_tower2`, `trapped_tower21`, `six_line`, `six_tower3`,
    and the case split `six_any`) and uses no certificates. Every round is checked by the tactic `rnd`.
    Axioms: `propext`, `Classical.choice` and `Quot.sound`. Explained in `site/hand-lean.html`
    (`python3 site/build_hand_lean.py`).
  - **Prior work:** for `n ≥ 9` the result already follows from Ooshita–Tixeuil
    (Inf. Comput. 2022, arXiv 1805.03965), Theorem 14 and Appendix B. With two colours, every configuration
    in which all robots have one colour is unsolvable, and an oblivious algorithm is a two-colour one that
    never changes colour. The paper does not state this consequence, and the survey lists the question
    as open.

- **`Theorems/RingCrash.lean`** answers the colour question left open by Ooshita et al. (OPODIS 2024)
  for crash-tolerant exploration (*Exploration by luminous robots*, rings, FSYNC, perpetual, up to `f`
  crashes): `f + 2` oblivious robots with visibility one **cannot** explore a ring perpetually when up
  to `f` robots may crash, so the optimal number of robots needs at least two colours.
  `no_perpetual_exploration (hn : 10 * (f + 2) ≤ n)`: for every `f`, every algorithm and every starting
  configuration, the adversary crashes `f` robots at time 0 and has an FSYNC execution that never
  visits some node. It formalises the proof by hand `proof/crash-colours.md` (page
  `site/crash-colours.html`): an empty arc of nine nodes, the adversary sends robots with symmetric
  views towards its ends, and invariant (J) keeps both correct robots out of its middle node. The
  invariant is checked by the kernel for all 81 decision tables (`check_all`, `decide +kernel`).
  Axioms: `propext`, `Classical.choice` and `Quot.sound`.

- **`Theorems/RingCrashTerminating.lean`** answers the other half of the same question: the
  **extra robot** of the OPODIS 2024 upper bound is necessary, for every `f`. `theoremA (f φ) (A) (P)`:
  for every `f`, every visibility `φ`, any number of colours, every algorithm for `f + 2` robots and
  every initial pattern, there are a time `T` and a size `N₀` such that on every ring of `n ≥ N₀`
  nodes either some fault-free execution is not a terminating exploration, or some execution in
  which at most `f` robots crash, all at time `T`, never visits some node. `not_solves` is the
  corollary: `f + 2` robots cannot solve crash-tolerant terminating exploration from a fixed pattern
  on all large rings, whatever the visibility and the colours. It formalises the proof by hand
  `proof/crash-terminating.md` (page `site/crash-terminating-lean.html`): the line run and Fact 1,
  the gap of `3 φ + 3` nodes, Lemma C (a lone robot can be kept inside), and the counting.
  Axioms: `propext`, `Classical.choice` and `Quot.sound`; no `sorry`.

## The survey's claims, formalised

`MobilityMatters/Formalization/` holds the systematic formalisation of the survey's claims.

- **`Framework.lean`** defines the interface every claim is stated over. A *model* of a
  family of problems carries the **assumptions of the variant it is for** (the value of each
  of the family's axes, as the survey records them), the instances, the algorithms, the goal,
  and the measures. On top of it: a **claim** ("some algorithm with these measures meets the
  goal in every instance"), a **lower bound** ("no algorithm using less of this measure
  does"), a lower bound with the other measures fixed (`NeedsWith`), and a **question** (the
  negation of a claim).
- **`Claims.lean`** is **generated** from the survey's data by `scripts/formalize.py`: for
  every problem family and every variant, it states the results, the
  lower bounds, the optimality claims and the open questions as propositions over a model of
  the family. The obligations are `def`s, so the file needs no `sorry`: it says what is to be
  proved, and Lean checks that every one of them is well formed. **Every obligation takes
  the assumptions of its own variant as a hypothesis**, so a claim made under one variant can
  never be used for another.
- **`Proved.lean`** carries the proofs that have been given, each stating its assumptions and
  its goal:
  - `myopic_berard_claim_negated` (compatibility alias `no_three_oblivious_explore_a_ring`)
    negates a generated proposition only in the historical one-hop SSYNC `ringModel`.
    It does **not** refute Bérard's corrected full-visibility protocol; that exact source row
    remains `STATED ONLY`. The canonical myopic result is
    `RingOblivious.Hand.exists_fair_execution_missing_node` (`n ≥ 7`), with the corollary
    `Hand.no_perpetual_exploration`. The older certificate proof (`n ≥ 10`) is retained as
    an alternative proof, not counted as another independent result;
  - `crash_tolerant_ring_needs_two_colours` answers the survey's open question "with `f + 2`
    robots under FSYNC, how many colours are necessary for crash-tolerant perpetual ring
    exploration?" in the negative for one colour: two are needed, for every `f`.

To regenerate: `python3 scripts/formalize.py`, then `lake build`.

## The reports

`proof/` holds one report per problem of the survey, each with the model, the literature check,
the method, the result with a full proof or a precise status, the computer checks, the caveats and
what remains open. A second agent read every report and wrote a referee report of its own
(`proof/*-review.md`). `site/reports.html` is the index of all of them, and
`site/build_reports.py` builds one page per report from its Markdown.

| report | question | answer |
|---|---|---|
| `dispersion-ring.md` | O(1)-bit terminating dispersion on rings | impossible if terminated agents are invisible, trivial if they are detectable |
| `dispersion-promise.md` | the same under the promise `k = n` | possible (Fenced-Settle); with no promise the success probability tends to 0 |
| `torus-two-colours.md` | three robots, two colours, on a torus | two colours suffice iff 3 does not divide both sides |
| `grid-three-robots.md` | terminating grid exploration | three robots with three colours suffice |
| `grid-two-robots.md` | the same, sharply | two robots are impossible; three robots with two colours suffice |
| `exploration-known-n.md` | memory for exploration when `n` is known | `Θ(log n)` bits, and at least `n` states |
| `crash-terminating.md` | crash-tolerant terminating ring exploration | the extra robot is necessary, for every `f` |
| `crash-colours.md` | crash-tolerant perpetual ring exploration | `f + 2` robots need two colours |
| `trees-known-n.md` | tree exploration with stop when `n` is known | `Ω(log log n)` bits are necessary, even on trees of maximum degree 3 |

### The structural attacks (no computation)

Five further reports attack the remaining open questions with mathematical arguments only:

| report | question | answer |
|---|---|---|
| `torus-two-colours-structural.md` | why the torus needs three colours | a correct algorithm must keep a rigid pair and a frozen third robot, and the sweep line advances by three nodes per cycle: this is where the factor 3 comes from. The reduction of *every* correct algorithm to that pattern is not yet complete. |
| `crash-terminating-colours.md` | how many colours do the `f + 3` robots need | at least `⌊(f+2)/2⌋ + 1`: two robots of the same colour are as immobile as one-colour robots, and the pigeonhole principle finds them. Two colours do not suffice for any `f ≥ 2`. |
| `grid-one-colour.md` | three robots, one colour, towers | not proved, but sharply narrowed: every interior view is mirror-symmetric, a tower is invisible to three robots, and the only viable configuration is a tower plus a lone robot on one line. |
| `trees-known-n-every-n.md` | an explicit bound for *every* large `n` | the single-size machinery is precise now; under one hypothesis the bound `Ω(log log n)` holds for every large `n`, and the remaining gap is one sentence. |
| `dispersion-promise-mid.md` | the regime `√n ≲ f(n) ≤ αn` | still open, but the promise `k ≥ 2` and the promise `n − k ≤ h` are both shown *not* to help, and the natural constructions are killed. |

`proof/torus-two-colours-structural-review.md` is the referee report on the first of these: it
checks the lemmas, corrects four steps in the report, and says exactly what is still missing.

A later round took four more of the survey's open questions, again with mathematical arguments
only:

| report | question | answer |
|---|---|---|
| `ring-starts.md` | which starts of a ring admit terminating exploration? | **Characterised** for three robots of three distinct colours, tower-free: solvable if and only if two of the robots are adjacent. The algorithm is a bouncing pair and a recolouring landmark, and every move is forced. |
| `dispersion-terminating.md` | can all agents terminate explicitly in O(k) rounds without knowing k, m or Delta? | **No** in the model where a terminated agent is invisible, and the obstruction is exactly the single-agent instance; in the model where it is visible the obstruction disappears and the completion signal is what remains open. |
| `crash-terminating-colours-f1.md` | can four robots with two colours terminate a ring while tolerating one crash? | **Yes** (`crash-terminating-f1-two-colours.md`, refereed): Ooshita-Tixeuil's Algorithm 2 started from G W W G tolerates one crash, so two colours are optimal for f = 1. This earlier report's Theorem F is false (erratum at its top). |
| `grid-one-colour-closure.md` | can three oblivious robots with towers explore a grid? | **Not settled**, two of three gaps closed; the frame lemma is what remains. |

The torus attack has since been carried six reports further, all without a search:
`torus-two-colours-structural.md` (the mechanism), `torus-two-colours-cluster.md` (the
cluster configurations), `torus-two-colours-meetings.md` (the meetings and the spacing of
the surviving pattern), `torus-two-colours-colours.md` (the colour-change bits, and a
parity obstruction), `torus-two-colours-branches.md` (the three branches left open) and
`torus-two-colours-final.md` (the last two recursions, with the bits),
`torus-two-colours-samepair.md` (the strong form of the same-coloured-pair lemma) and
`torus-two-colours-cycle.md` (the cycle that would have to exist, and does not).
**Statement S is proved**: on a torus with 3 | C and 3 | R, three robots with two colours
cannot explore perpetually. **`torus-two-colours-status.md` is the map**: the chain of
eight links, the forty-one corrections found on the way, and what is still open.

## Layout

| file | contents |
| --- | --- |
| `MobilityMatters/Basic.lean` | `AtlasAxis`: levels, the order "assumes less", proof that it is a partial order, and `Monotone` (stronger values imply weaker ones) |
| `Common/Schedule.lean` | FSYNC, SSYNC, sequential, ASYNC; epochs; LC-, Move-, CM-atomic and `k`-bounded asynchrony |
| `Graphs/Dynamics.lean` | temporal, 1-interval and `T`-interval connectivity, static graphs; directed/undirected; topologies (ring, tree, grid, complete, hypercube, bipartite) |
| `Graphs/Agents.lean` | number of agents, identifiers, randomness, the four fault models, communication (none, local, `h`-hop, global), whiteboards, port numbers, node labels, initial configurations |
| `Plane/Robots.lean` | fat/point robots, local frames (none, chirality, one axis, compass), rigid/non-rigid moves, multiplicity detection, visibility, opacity, lights (OBLOT, FSTA, FCOM, LUMI), faults, identifiers |
| `Matter/Amoebots.lean` | the triangular lattice, orientation, weak/strong/sequential schedulers, holes and simple connectivity, connectivity during execution, memory |
| `Search/Domains.lean` | speeds, face-to-face/sender–receiver/wireless, crash and Byzantine searchers, the disk, square, triangle, line, rays, fences |
| `Problems/Exploration.lean` | termination requirements, knowledge, pebbles and whiteboards, designer's ports and labels, recolourable exploration, cacti, luminous robots on graphs, team sizes |
| `Problems/Other.lean` | graph size, rendezvous start, treasure-hunt advice and pebbles, gathering teams, evacuation and search goals, exits, stationary amoebots, fcc vs triangular lattice, rotation/sliding modules |
| `Results.lean` | exclusivity, towers, self-inconsistent frames, fixed and common units, unfair sequential schedulers, knowledge of parameters, `n ≥ 3f+1` |
| `Formalization/` | the interface of the survey's claims, the generated obligations of every problem family, and the proofs given so far |
| `Theorems/RendezvousSSync.lean` | two oblivious robots cannot gather under SSYNC |
| `Theorems/RingOblivious.lean` | three oblivious robots cannot explore a ring perpetually |
| `Theorems/RingObliviousHand.lean` | the same, proved by hand and checked round by round |
| `Theorems/RingCrash.lean` | `f + 2` oblivious robots cannot explore a ring perpetually when `f` robots may crash |
| `Theorems/RingCrashTerminating.lean` | `f + 2` robots cannot explore a ring terminating when `f` robots may crash |

Each definition is tagged in the source with `-- atlas: <model or problem>/<axis>/<value>`
or `-- result: <text>`; `scripts/catalogue.py` reads the tags.

## What the formalisation found

Making the definitions precise checked the atlas's order and turned up these points.
The theorem names are in brackets.

1. **The topology axis is missing some implications.** `tree`, `grid` and `hypercube`
   sit on the same level as `bipartite`, as alternatives, but every tree, grid and
   hypercube is bipartite (`IsTreeTopology.isBipartite`, `IsGrid.isBipartite`,
   `IsHypercube.isBipartite`). The atlas's own definition of `bipartite` says "trees
   are a special case". So algorithms for bipartite graphs carry over to these classes,
   and the computed tree does not show it.
2. **Journeys with non-decreasing times make temporal connectivity weak.** With the
   atlas's definition, a single connected snapshot already gives a journey between any
   two nodes, so 1-interval connectivity implies temporal connectivity trivially
   (`OneIntervalConnected.temporallyConnected`). An agent that moves one edge per round
   needs *strict* journeys (`StrictJourney`). The atlas should say which one it means.
3. **The `homonymous` condition is vacuous.** `1 ≤ |{id(a)}| ≤ k` holds for every
   labelling of `k ≥ 1` agents; the real parameter is the number of labels `|L|`.
4. **Identifiers are a capability, not a property of the environment.** As properties
   of labellings, "anonymous" and "unique" exclude each other (`not_anonymous_of_unique`).
   The order is sound only when read as solvability (`Ids.solvable_mono`). Lights,
   multiplicity, visibility, communication and randomness work the same way: each
   weaker view can be computed from the stronger one (`weakSnapshot_of_strong`,
   `plainSnapshot_of_weak`, `hopReadable_mono`, …).
5. **Goal axes order requirements, not environments.** For `termination`, `goal` and
   similar axes, a lower level is a *harder* goal and implies the higher ones
   (`Termination.goal_anti`, `queenTime_le_evacTime`). The atlas convention ("higher
   is easier") still holds, but the implication runs the other way from environment
   axes.
6. **Confirmed claims.** One axis plus chirality is a common compass
   (`compass_iff_oneAxis_and_chirality`). On the lattice, a common direction plus
   chirality is a full orientation (`CommonDirection.full_of_chirality`). A map gives
   an upper bound on `n` (`KnowsMap.card_eq`). A tree is a cactus. Sequential and FSYNC
   schedules are both SSYNC and are incomparable when `n ≥ 2`. FSYNC rounds are a
   CM-atomic ASYNC schedule in which every round is an epoch. The triangular lattice
   embeds in the fcc lattice (`triToFCC_adj`), so planar hybrid structures really are a
   special case.
7. **Hidden assumptions surfaced.**
   - Crash ⇒ weak Byzantine needs crashed agents to keep reporting their true
     identifier (`CrashFaults.weakByzantine`, hypothesis `hrep`).
   - Crash-faulty searchers are assumed never to report a false target.
   - "Fat" means centres at distance at least 2.
   - FSTA and FCOM are incomparable in what Compute can read
     (`FSTA_FCOM_incomparable`); the finer comparison lives in the atlas's landscape.

## What is not formalised

- Rows that are `STATED ONLY` or `NOT STATED` in `verify/survey/`, and open questions, which are stated
  as propositions but not counted.
- Several stronger claims of the papers next to a proved row (for example termination, the number of moves or the
  memory of an algorithm). The docstring of the row's file says so.
- Lower-bound preconditions that describe a proof or an instance rather than the model
  (`result-preconditions.tsv`).

## Building

```sh
lake exe cache get      # Mathlib binaries (first time)
lake build              # checks every definition and theorem
```

The first full build compiles several thousand files and takes many CPU-hours. To check one result,
build its module only, for example
`lake build MobilityMatters.Survey.Exploration.Rows.DynamicRing`.

The toolchain is pinned in `lean-toolchain` (Lean 4.35.0-rc4, Mathlib `v4.35.0-rc4`).
The generators in `scripts/` and `site/` read the survey's data from a checkout of
[its repository](https://github.com/drdebmath/mobility-matters) next to this one, in `../MobilityMatters`.
The library itself builds without it.

## Licence and citation

The code is under the MIT licence (`LICENSE`), the text under CC BY 4.0 (`LICENSE-CONTENT.md`).
To cite the library, use `CITATION.cff`; for a result of the survey, cite the paper given for it.
