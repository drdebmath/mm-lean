# One colour, terminating ring exploration under ASYNC (`ring-async-stop`): status

Row: `exploration-luminous.obligation_optimal_colours_ring_async_stop` (`ColourComplexityIs M 2`
over `model_ring_async_stop`). Status: **STATED ONLY**. The upper half is proved. The lower half
is **reduced in Lean to one named gap**, and that gap is open in this model.

## 1. The model and the statement

`model_ring_async_stop` is `paperRingModel` (`Assemble/LuminousRing.lean`) with
`SolvesTermAsync`:
* an algorithm is a `RingAlgo`: number of colours, **team** `robots`, a well-defined rule table,
  and a **start for every `n`**. The start may contain towers. So the team and the start are
  the algorithm's, not the instance's;
* the instances are the rings `C_n` with `n ≥ 3`, and `admits` is `True`;
* "solves" means that every fair ASYNC execution (`Papers/Ooshita2022RingAsync*.lean`) visits
  every node, and from some instant on no robot is enabled and none has a pending action.

The lower half of `ColourComplexityIs M 2` is
`∀ alg, (∀ n ≥ 3, SolvesTermAsync alg n) → 2 ≤ alg.colours`. In words: **no one-colour
algorithm, with any team and any designated starts (towers allowed), explores every ring and
terminates under ASYNC.**

## 2. What is proved (Lean, `Survey/ExplorationLuminous/GeneratedRingAsyncStop.lean`)

| theorem | content |
|---|---|
| `colours_pos` | zero colours are impossible: a start of a positive team needs a colour in `Fin 0` |
| `fewer_than_four_fail_async_stop` (existing) | at most three robots fail, with any number of colours (bounce, Theorem 8, Theorem 15) |
| `lb_colours_async_stop_of_gap` | the lower half, given `OneColourGap` |
| `optimal_colours_async_stop_of_gap` | the row, given `OneColourGap` |
| `oneColourGap_of_ssync` | the SSYNC version of the gap implies the ASYNC one |

`OneColourGap` says that no algorithm with **one colour and at least four robots** explores every
ring and terminates under ASYNC. The axioms are `propext`, `Classical.choice` and `Quot.sound`.

## 3. Why the gap is not closed by the literature

* [Datta2013Local], Theorem 3.1 (SSYNC, hence ASYNC, `φ = 1`, oblivious robots, any `k < n`):
  Definition 2.1 asks a protocol to work from **every towerless** start. Lemmas 3.1–3.8 start
  from a single towerless 1.block. The argument rests on Theorem 2.1, whose proof has a gap
  (`proof/datta2013-local-notes.md`, kept from the removed `Papers/Datta2013Local.lean`).
* In this model the start is **designated** and may contain towers. That difference already
  changes the FSYNC answer: four one-colour robots from a start with a tower explore every ring
  and terminate (`RingStopFourOblivious.walker4Ring_solves`), against the five that
  [Datta2013Local] proves necessary for towerless starts. So the SSYNC/ASYNC impossibility does
  not transfer by citation.
* [Ooshita2022Ring], Table 1, quotes [Datta2013Local] ("impossible"). Its own lower bounds are
  for at most three robots with any number of colours. Those are in the library and cover teams
  of at most three.
* `proof/human-proof.md` §7 records a literature search on one-colour myopic ring exploration
  (Datta–Lamani–Larmore–Petit 2013/2015, Lamani et al., Blin et al., Nagahama–Ooshita–Inoue,
  Ooshita et al. 2024/2025). None of it treats designated starts with towers under SSYNC or
  ASYNC. No new search was done for this note.

## 4. What I learned about the gap (not proved)

* **No sequential crawler exists.** A one-colour pattern in which exactly one robot, alone on its
  node, is enabled at a time (as in `algorithm4Seq`) cannot travel. Tower robots would be
  disabled for ever. A towerless configuration has one asymmetric view, `0(1)1`. Its rule
  either isolates a robot (Lemma 3.1 of [Datta2013Local]) or builds a tower. So any one-colour
  ASYNC algorithm must at some point move robots **out of a tower**, and the scheduler can split
  a tower arbitrarily.
* **Small search.** This was an SSYNC game, with the scheduler choosing any subset of the enabled
  robots and the rule table assigned lazily, on the line, for perpetual travel only.
  * No crawler exists for 3 robots (span ≤ 8).
  * No crawler exists for 4 robots whose support stays within 3 consecutive nodes.
  * Larger teams and spans were not searched, to stay within the CPU budget (about 8 CPU-minutes
    used). Scripts: the scratchpad only (not kept in the repo).

This is evidence, not a proof. A proof for every team needs an SSYNC (or ASYNC) adversary that
keeps an arbitrary one-colour team, starting from an arbitrary designated configuration with
towers, within bounded distance of its start. It might instead turn out that some large team
with a clever tower start succeeds. Then the row would be **false in this model**, as the FSYNC
Datta row is.

## 5. What remains open

`OneColourGap`: one colour, at least four robots, designated start with towers, ASYNC (or the
stronger SSYNC version). Proving it closes the row: `optimal_colours_async_stop_of_gap`.
Refuting it would show the row false in the generated model, and the row would stay STATED ONLY
with a note, as for `lb_Datta2013Local_ring_fsync_stop_1`.

## Note, 6 November 2026: search results (Stages 0, 1, 2 and 4)

Plan: `proof/ring-async-stop-search-plan.md`. Results: `proof/ring-async-stop-search-results.md`.

* **Team size 4 is ruled out under SSYNC.** This is a computer result, not in Lean. Every one of
  the 139,968 stay-free one-colour tables for 4 robots fails on `C_5` or `C_6`: from every
  start, towers included, some fair SSYNC execution fails. 810 tables survive `C_5`, and all of
  them stop early on `C_6`. With the reductions W1/W2 and the count-level exactness argument
  (plan §1, §3.3), this gives `OneColourGapSSYNC`, and hence `OneColourGap`, **for `k = 4`**.
* Two independent enumerations agree (Python and C). The count-level oracle agrees with a
  labelled checker derived from `search/ring-odd-async/mc.c` on 161,920 starts.
* A centralised scheduler (one robot per step) already kills every `k = 4` table.
* `k = 5`: the pilot ran 570 CPU-s with no survivor. The full run extrapolates to 0.9–2.0 CPU-h
  and is not approved.
* The row stays **STATED ONLY**, because the gap quantifies over every `k ≥ 4`. A Lean proof for
  `k = 4` should come from a human case analysis on `C_5`/`C_6`. Formalising the search
  certificate does not look feasible: about 4 × 10^4 leaves and about 3 × 10^6 witness edges.
