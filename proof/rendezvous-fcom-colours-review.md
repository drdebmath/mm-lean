# Referee report: `proof/rendezvous-fcom-colours.md`

Referee, 22 October 2026. Scripts: `search/rendezvous-fcom/review/`. None of them imports the
authors' code. About 5 CPU-minutes on one core.

## Verdict

| claim | verdict |
|---|---|
| 1. With a common unit the answer is exactly 3 | **Upper bound false as argued.** FSVY16 Algorithm 5 does not solve rendezvous in the Masuzawa et al. model. It relies on `terminate`, which an FCOM robot cannot implement. Below is an explicit full-ASYNC execution, in fact an M-atomic one, that never meets. The lower bound 3 stands. With a common unit the honest status is **3 to 6**, and 3 under CM-atomic ASYNC by Masuzawa et al. App. N. |
| 2. Four 5-colour simplifications fail | **Correct.** I replayed all four executions independently with exact arithmetic. Small wording points below. |
| 3. CEGIS tool: accepts the 6-colour algorithm, refutes the 4-colour one | **Correct as stated.** An independent checker gives the same verdicts, and also confirms that the 4-colour algorithm passes under CM-atomic ASYNC. The model of ASYNC is sound as an under-approximation. |
| Literature | Adequate, with one omission: Masuzawa et al. Appendix N already treats the common-unit FCOM case. |

The report's headline "the gap is entirely about disagreeing units" (Section 4.2, *Consequence*;
Status item 1) must be withdrawn.

## (a) Claim 1

### What holds

- **Algorithm 5 is invariant under the frame changes.** FSVY16 Theorem 19 / Algorithm 5 (p. 14–15
  of `Flocchini2016Constant.pdf`) is an FCOM algorithm. Every destination has the form
  λ·(other's position), where λ depends on the colour seen and the distance. It is therefore
  invariant under the rotations and reflections applied at each Look.
- **Rigid moves are a special case.** A rigid execution is a non-rigid execution with parameter δ.
- **Knowing δ gives a common unit.** FSVY16 says so itself on p. 13.
- **The designated start colour matches.** Algorithm 5 starts in `Start`.
- **Light-update timing matches.** In both papers the update takes effect at the end of Compute.
- **Destinations do depend on the unit,** through δ/(2·dist). That is fine with a common unit.
- **The lower bound is correct.** Otaka–Frei–Wada Thm 1 (`Otaka2026TwoState.pdf`, p. 7–8)
  assumes rigid SSYNC, chirality, a shared unit, fixed frames and the designated colour A. Every
  such execution is admissible in VD+FUD with equal units under full ASYNC. Masuzawa et al.
  restate it as their Theorem 2(1) "even with … a common unit distance".

### The error

Line 20 of Algorithm 5 says `terminate`: a robot that sees `Come` at distance 0 writes `Come` and
halts. Neither model can implement this.

- An FCOM robot does not see its own light. It is oblivious otherwise: FSVY16 §2 says "by their
  next cycle they forget even the color of their own light".
- In Masuzawa et al. (§2.1–2.3) robots are activated forever, each action is a function of the
  snapshot only, and there is no halting state.

So `terminate` can only mean "stay in this cycle". With that reading the algorithm fails.
`review/alg5_trace.py` replays the following execution, with δ = 1, r at 0, s at 3/2, both in
`Start`:

1. r Looks, sees `Start` at 3/2 ∈ (1,2], becomes `Ready` and stays.
2. s Looks, sees `Ready` at 3/2 and writes `Come`, with destination the midpoint 3/4. **Its move is
   delayed.**
3. r Looks, sees `Come` at 3/2, writes `Ready` and moves to 3/2. s is still there.
4. r Looks: it sees `Come` at distance 0, so it computes `Come` ("terminate", that is, stay).
5. s now performs its delayed move to 3/4. r writes `Come`. Both robots are `Come`, idle, at
   distance 3/4.
6. From here both robots are activated together, forever:
   - (`Come`, `Come`, d = 3/4): both write `Ready` and move to the other robot, so they **swap**;
   - (`Ready`, `Ready`, d = 3/4 ≤ δ): both write `Come` and stay (line 15 needs d ∈ (δ,2δ]);
   - the pair is back at (`Come`, `Come`, 3/4).

The execution is fair and the robots never meet. No robot ever Looks during a peer's Move, so the
execution is even **M-atomic**. It is not CM-atomic, because of steps 2–4.

**Robustness check** (`review/alg5_check.py`, `alg5_fixes.py`):

- An exhaustive search over a discretised 1D full-ASYNC adversary finds this cycle at once. 1D is
  exact here, because every destination lies on the line through the two robots.
- If `terminate` is made a permanent halt (`alg5_check_term.py`), no bad cycle is found for grid
  sizes 1/4 and 1/8. That is evidence that the halting state is the only problem.
- Three one-line repairs that keep 3 colours still fail, among them "midpoint whenever
  d ≤ 2δ" and "`Come` at distance 0 writes `Ready`".

So FSVY16 Theorem 19 is valid only for robots with a permanent halting state, which is extra
private memory. That is not FCOM, and it is not the model of the question.

### Fixes required

1. Withdraw the Proposition of §4.2, Status item 1 and the "Consequence" paragraph.
2. Replace them with this: with a common unit, rigid moves and full ASYNC, the bounds are
   **3 ≤ c ≤ 6**.
   - Lower bound: Otaka–Frei–Wada.
   - Upper bound: Masuzawa Thm 10, specialised to equal units.
   - Under CM-atomic ASYNC with a common unit, 3 colours suffice (Masuzawa et al. App. N). They
     note explicitly that this does not extend to M-atomic ASYNC.
3. The common-unit case is therefore a natural *sub*-question, perhaps easier. It does not settle
   anything.
4. Optionally, record the counterexample to FSVY16 Thm 19 under the FCOM reading. That is a
   (small) finding in its own right.
5. Change caveat 1 in §6 accordingly.

## (b) Claim 2: the four simplifications

`review/variants_replay.py` replays each execution with an exact κ_x(d) = ⌊log₂(d/u_x)⌋ mod 3.

| case | units used | outcome | weakest scheduler needed |
|---|---|---|---|
| 1. start in C₀, no I | u_r = u_s = 1, D = 2 (both offset 1) | swap, then both see M and stay forever | FSYNC |
| 2. I + N merged into Y → (M,O) | any | swap, then dead in M | FSYNC |
| 3. I + M merged into X → (C_κ,S) | u_r = 1, u_s = 7/8, D = 3 (both κ = 1) | r halves forever; s rewrites a phase colour from a mid-move Look each time | genuine ASYNC (s Looks while r moves) |
| 4. no N | u_r = 1, u_s = 4, D = 5 (offsets (2,1)) | only r moves, by halves, forever | round-robin, all cycles atomic |

All four are valid. Minor points:

- **§4.3 case 4.** "Round-robin-like" undersells it: the execution is an actual RR execution, so
  the variant fails even in RR/SSYNC. "Whenever the units differ" should read "whenever
  κ_r(D) ≠ κ_s(D)". With units (0.31, 0.77) the tool reports `ok` for this variant.
- **§4.3 intro.** "The tool also finds each one" is too strong. `variants.py` finds *a*
  counterexample for each variant, but not always the hand execution. For `start_C0` its nogood
  goes through N rather than through the offset-1 swap.
- **Case 3.** Say explicitly that it needs both units in the same class at D, for example equal
  units.

## (c) Claim 3: the tool

I read `sim.py`. Its model of ASYNC is sound as an under-approximation:

- **Look** fixes the rule and an absolute target, so snapshots can be stale.
- **Write** is a separate event at the end of Compute, so a peer can see the old colour after the
  Look, or the new colour before the Move.
- **Move** stops at fractions {1/4, 1/2, 1} (or {1/2, 1}) of the remaining path, so a robot can be
  seen mid-move.
- **At distance 0** the rule is (Keep, S), as in Masuzawa et al. §2.4.3.
- **Normalisation by 2^m** keeps every class.
- **The counterexample criterion is sound.** In an SCC with Look-edges of both robots, a closed
  walk returns each robot to its own phase, so both complete infinitely many cycles.
- **Nogoods are sound.** The execution depends only on the rules it uses, for a fixed unit pair.
- **1D is exact** for S/H/O destinations, and reflections are irrelevant to them.

Independent re-check (`review/class_check.py`: exact κ, rational units, fractions {1/4, 1/2,
3/4, 1}, eight unit ratios including equal units):

| algorithm | full ASYNC | CM-atomic ASYNC |
|---|---|---|
| NS-FCOM-6-color | no bad cycle | no bad cycle |
| NS-FCOM-4-color | bad cycle for all 8 ratios | no bad cycle |

The 4-colour bad cycle is a genuine one: r Looks while s is part-way through its initial I-move,
and so sees C₀ at a different class.

I reran `known.py`, `variants.py` and `cand.py`, and their outputs match §5.

Gaps to state in §5/§6:

1. **Transitions are dropped silently.** Transitions whose denominators exceed 2^K are dropped and
   not counted. In my checker about 45–2,600 transitions are cut on the 6-colour runs, so
   "no counterexample" is a weak sanity check. The report already says it is not a proof; add the
   cut counts.
2. **The initial distance is fixed.** It is D = 1 with a_r = 0.31, so only one phase of D relative
   to r's class boundaries is tried.
3. **`known.py` uses fractions {1/2, 1}.** The {1/4, 1/2, 1}, K = 6 run for the 6-colour
   algorithm is the first line of `variants.py`. §5 should cite the right script.
4. **Wording.** "It accepts the published 6-colour algorithm" should read "finds no
   counterexample within the bounded adversary".

## (d) Literature

- **Search.** I re-ran an arXiv search (rendezvous ∧ lights ∧ robots, newest first) and found
  nothing after 2610.09713 that touches FCOM colour counts.
- **The verdict "3–6 open in VD+FUD" stands.**
- **Omission.** The table and §4.2 should cite **Masuzawa et al. Appendix N**. It already handles
  the common-unit FCOM case: 3 colours under CM-atomic ASYNC, and they warn that M-atomic is not
  covered. The claim that "neither paper states the consequence" is moot once claim 1 falls.
- **Otaka–Frei–Wada's proof is informal.** The four "subcases" are described with an apparent
  typo (subcases 3 and 4 read alike). The argument is nevertheless clear, and Masuzawa et al.
  adopt it.

## Summary of required corrections

1. §0 item 1, §4.2 and the "Consequence" paragraph: retract "exactly 3 with a common unit".
   State 3–6 for full ASYNC, and 3 under CM-atomic ASYNC (Masuzawa App. N). Add the
   Algorithm 5 counterexample.
2. §2: add Masuzawa App. N to the table. Mark FSVY16 Thm 19 as needing a halting state.
3. §4.3: the wording fixes for cases 3 and 4 and for "the tool also finds each one".
4. §5/§6: report the cut transitions and the fixed initial phase, and cite the right script for
   the {1/4, 1/2, 1} run.
5. §7: add the common-unit full-ASYNC case as an open sub-question.
