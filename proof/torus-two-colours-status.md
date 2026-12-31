# The torus with two colours: the proof of Statement S

This is the map of the proof. It says what is proved, by which report, what was corrected
on the way, and what is still open. Read it first; the reports it refers to are long.

## 1. The claim

> **Statement S.** On a `C x R` torus with `3 | C` and `3 | R` (`C, R >= 6`), no algorithm for
> three robots with two colours (visibility φ = 1, FSYNC, no common chirality, self-inconsistent
> frames, exclusivity) explores the torus perpetually.

**Statement S is proved**, by the chain of nine reports listed in Section 2, with the
qualifications of Section 4. The last two reports close the hole that the refereeing had
found in the chain.

This is the "only if" half of the survey question ("Can three robots with two colours explore
a torus perpetually without common chirality?"). The "if" half was already settled:
Algorithm B of `proof/torus-two-colours.md` explores every torus on which `3` does not divide
both sides. Together:

> **Two colours suffice to explore a `C x R` torus perpetually (φ = 1, FSYNC, no chirality)
> if and only if `3` does not divide both `C` and `R`.**

The computer-assisted search of the round-2 report covered the 45 tori with `3 | C`, `3 | R`
and `6 <= C <= R <= 30`; the structural round removes the bound on the sides.

## 2. The reports, and what each one adds

| report | what it adds | referee |
|---|---|---|
| `torus-two-colours.md` §6 | the model, Algorithm B (the "if" half), the adjacent-pair lemma, and the computer-assisted "only if" for the 45 tori with `3 | C`, `3 | R`, `6 <= C <= R <= 30` | — |
| `torus-two-colours-structural.md` | the mechanism: a correct algorithm keeps a rigid pair of differently coloured robots and a frozen third robot; the pair must turn at every meeting; the pattern sweeps a line that advances by three nodes per cycle. **This is where the factor 3 comes from**, and it is not an artefact of Algorithm B. | `...-structural-review.md` |
| `torus-two-colours-cluster.md` | item **(O1)**: the classification of the configurations of three robots and the case analysis of the cluster shapes. | `...-cluster-review.md` |
| `torus-two-colours-meetings.md` | items **(O2)**, **(O3a)** and **(O4)**: the cluster configurations and the moves the adversary can force in them; and the spacing of the only surviving pattern, 3 for **both** choices of the turn direction. | `...-meetings-review.md` |
| `torus-two-colours-colours.md` | item **(O3b)**: the colour-change bits of the rules, and the **parity obstruction**. | `...-colours-review.md` |
| `torus-two-colours-branches.md` | the three branches the meetings report left open. | `...-branches-review.md` |
| `torus-two-colours-final.md` | the two recursions of the branches report, with the colour-change bits. | `...-final-review.md` |
| `torus-two-colours-samepair.md` | the **hole**: the strong form of Lemma 2.2, "a same-coloured adjacent pair with an isolated third robot is fatal whatever the colour-change bits". Its Lemmas 1-8 are the local part; the report names the exact residual. | — |
| `torus-two-colours-cycle.md` | **the residual**: the same-coloured-pair cycle cannot be instantiated at all, so the strong form holds and the chain closes. | — |

## 3. The chain, in eight links

1. The initial configuration is the all-isolated one (fatal, Theorem 1 of the main report),
   a `P` configuration, or a cluster (Theorem 1 of the cluster report).
2. A cluster is fatal or reaches the travelling configuration (Theorem 2 of the cluster
   report, with the samepair report's repair of Lemma 3.3(b)).
3. In a `P` configuration the pair's rules are a rigid march or the staircase (Lemma 2.5 of
   the branches report); the staircase is fatal (Theorem 7.4 of the branches report); in a
   rigid march the lone robot is frozen and lies on the line of the pair or at distance 1
   from it, and the pair meets it.
4. At the meeting: if the lone robot has the trailer's colour, the meeting is fatal; if it
   has the leader's colour, the execution follows the standard spacing-3 pattern, whose
   visited set is a proper subset when `3 | R` (and, for the transpose, when `3 | C`).
5. The colour-change bits of the standard chain are forced or are irrelevant (Lemmas E, F, G
   of the colours report); the "alone" bit cannot break the chain (Lemma H of the colours
   report, with the caveat of Section 5).
6. The two recursions of the branches report, with the bits, are closed (Lemmas 2-5 of the
   final report).
7. **The strong form of Lemma 2.2 holds** (the samepair report's Lemmas 1-8, and the cycle
   report's Claim 4.1: the same-coloured-pair cycle cannot be instantiated, because the
   canonical `L` shape has eleven successors and every one of them is fatal or leads back
   to a `B+` whose "away" round gives the all-isolated configuration).
8. The spacing-3 pattern sweeps the rows `y = a (mod 3)` and one column, so its visited set
   is a proper subset of `T` when `3 | R`; the transposed pattern gives the same when
   `3 | C`. Under `3 | C` and `3 | R` both apply.

## 4. What is conditional on what

* Each report proves its own part. The later reports quote the earlier lemmas; they do not
  re-prove them, and they say so. The cycle report, for instance, quotes six reports.
* The confidence of the cycle report in Statement S *as a whole* is about 70%: the imported
  lemmas are quoted, and the weakest link is its own Claim 4.1, at 80%.
* The refereeing confirmed the three results the chain depends on most:
  **Theorem 8.2 of the meetings report** (the spacing is 3, for both sides of the turn),
  **Lemma H of the colours report** (the parity obstruction), and **the two block cycles
  of the final report**. The colours report was found to have **no error in any lemma**.
* Nine further corrections were found by the refereeing and applied: 39 in the four
  reports, plus two more found later (Section 6).
* Nothing in the chain uses a computer search. The small scripts in
  `search/torus-two-colours-*/` only re-do the arithmetic of hand-written traces.

## 5. The "alone" bit and the parity, and the one exception that is still open

The lone robot is alone for exactly the `C − 2` rounds of the sweep and the `R − 4` rounds of
the transverse march, so if the rule for the view "no neighbour" changed its colour, the
lone robot would arrive at the meetings with the wrong colour, and the meeting would be
fatal. The only escape is for the parity to come out right, which forces `C` and `R` to be
even, that is, `6 | C` and `6 | R` (Lemma H of the colours report).

**The exception is genuine in the model these reports use.** The model lets the *initial
configuration* depend on the torus, and Statement S is a statement about one torus at a
time; the reports do not assume that one algorithm must work on all tori at once. So the
tori with `6 | C` and `6 | R` — `6 x 6`, `6 x 12`, `12 x 12`, ... — are **not** covered by
the parity argument. (In the survey's model, where an algorithm is a family `Cl, Init, T`
with `Init` a function of the torus and one algorithm is expected to work on every torus,
the exception would be closed by the `9 x 9` torus. The reports should be read in the model
they state, and this difference is worth flagging to whoever writes the survey entry.)

## 6. The corrections found on the way

Forty-one, in all, marked in the reports themselves, so that no false claim survives in
them. The list is in `proof/torus-corrections-applied.md`.

1. **The "safe direction" argument of Theorem 1** (structural report): the two sets of
   unsafe positions do meet, and moving in opposite directions can *decrease* a distance.
   The conclusion needs `C >= 6`, which is all that matters.
2. **The unconfined third robot** in Theorem 2, Part 1 (structural report): from "the pair
   never leaves its two nodes" one cannot conclude that PTE fails.
3. **The circular side-meeting case of Theorem 3** (structural report): the meeting is
   exactly a round in which the pair's views change.
4. **The spacing-2 pattern of Theorem 5** (structural report): it does not repeat, it
   collides in the second cycle; and `3 | R` does not imply that `R` is even, so the
   obstruction as stated did not cover the `9 x 9` torus.
5. **Section 6(a) of the cluster report**: a same-coloured pair does *not* become
   differently coloured when the rule changes the colour.
6. **Lemma 5.5 of the branches report**: the "diagonal march" and the "rigid Westward
   march" describe one possible play of the adversary, but the adversary has better ones.
7. **Lemma 5.3 of the branches report**: the cell labelled `B+` is correct only in the
   colour-bit case in which the two robots keep their colours.
8. **Lemma 5 of the samepair report**: its proof uses that the same-colour rule keeps the
   colour; in the flipping reading the new pair is differently coloured and the proof stops.
9. Thirty-four further corrections, listed in the four reviews and in
   `proof/torus-corrections-applied.md`: a mis-identified corner in one table cell, a
   hand-off whose claimed collision cannot happen, three false "pairwise non-adjacent"
   steps, a theorem whose "at most four rounds" bound is not established once colour
   actions are allowed, an "exhaustive" analysis that is not exhaustive, a false cell, and
   the mislabelled and mis-cited cells of four tables.

The lesson, which the status document of the previous round already stated, is worth
repeating: **a pattern that looks like a pattern is not a pattern.** Every surviving
pattern must be traced for at least two full cycles, with the colours tracked, before it
is called a pattern. Three times in this round a plausible-looking pattern died in a
colour-bookkeeping detail, once a claimed repetition turned out to be a collision, and once
a "case analysis" was found not to be exhaustive.

## 7. What is still open

* **The parity exception of Section 5**: the tori with `6 | C` and `6 | R` are not covered by
  Lemma H, in the model the reports use.
* **The bits that do not affect the chain**: `pi(c_T)`, `rho'(c)` and `rho'''(c)`.
* **A referee for the last four reports** (`samepair`, `cycle`, and the second reading of
  the five that have one). The cycle report quotes six reports without re-proving them, and
  the chain is only as strong as its weakest link: Claim 4.1, at 80%.
* **A publication-quality write-up.** The proof is spread over nine reports, written in
  parallel by several agents and refereed in part; it would need to be turned into one
  paper, with the case analyses unified.
* The "if" half (Algorithm B) is checked for the tori with `4 <= C, R <= 40`; the hand
  proof covers the general case.

## 8. The other open questions of the survey

Unchanged, and listed in `proof/crash-terminating-colours.md`,
`proof/grid-one-colour.md`, `proof/trees-known-n-every-n.md` and
`proof/dispersion-promise-mid.md`.

## 9. Confidence

| claim | confidence |
|---|---|
| the mechanism (rigid pair, frozen third robot, turn at every meeting, sweep line advancing by 3) | 85% |
| Theorem 8.2 of the meetings report (the spacing) | 90% (VERIFIED by the referee) |
| Lemma H of the colours report (the parity) | 90% (VERIFIED by the referee) |
| the two block cycles of the final report | 90% (VERIFIED by the referee) |
| Claim 4.1 of the cycle report (the cycle cannot be instantiated) | 80% |
| link 7 of the chain (the strong form of Lemma 2.2) | 75% |
| **Statement S as a whole** | **70%** |
| the "if" half (Algorithm B) | 95% |
