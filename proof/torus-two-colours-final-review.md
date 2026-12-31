# Referee report on `proof/torus-two-colours-final.md`

Subject: the closing of the two recursions (`diag` and `march`) of the two-colour torus
analysis with the colour-change bits, for every reading of the three bits, and the claim
that Statement S follows.

Referee: independent agent, 21 October 2026. Report checked: `proof/torus-two-colours-final.md`
(about 830 lines). Context read first: `proof/torus-two-colours-status.md`,
`proof/torus-two-colours-structural.md` (with its four corrections),
`proof/torus-two-colours-structural-review.md`, `proof/torus-two-colours-cluster.md`,
`proof/torus-two-colours-meetings.md`, `proof/torus-two-colours-colours.md`, and
`proof/torus-two-colours-branches.md` (which I refereed separately; my review of it is
`proof/torus-two-colours-branches-review.md` and is referred to below as *the branches
review*).

**No search was used, and no output of any script is a step of any proof.** The computations
are listed in Section 7; they re-do the arithmetic of the hand-written traces and of the
colour bookkeeping.

---

## 1. Overall verdict

The report's own mathematics - the two block cycles and the enumeration of the eight
readings of the three bits - is **correct**, and I verified it independently. The report is
also honest about what it imports.

But the headline of Section 0, "**The residual is closed**", is **not established as it
stands**, for one reason: twelve of the sixteen (state, reading) pairs are closed by the
cluster report's Theorem 2, and the final report uses that theorem in a **stronger form
than any imported file establishes** - namely "from a cluster configuration, the adversary
reaches a fatal configuration or the travelling configuration, *whatever the
colour-change bits*". The report is explicit that it uses the strong form (Section 8), but
it attributes it to "the status document ... after the correction to its Section 6(a) and
after Lemma 2.2 of the branches report". As the branches review documents, **Lemma 2.2 of
the branches report is not proved**: its "away" bullet and its "`Idle`" bullet are both
false, and the gap is precisely the one that the strong form of Theorem 2 needs. The colours
report says the same thing in a careful form (its Remark 5.2 and Section 9, item 4): the
conditionality of the cluster report is removed **only in the regime in which both `tau`
rules are "`Idle` + change the colour"**, which is the regime of the standard chain and
*not* the regime of the six "cluster successor" readings of the final report (whose rules
are `tau(alpha)`, `sigma(gamma)` and `rho(alpha)`, i.e. three entries about which nothing
is known).

| item | verdict | reason |
|---|---|---|
| the model (Section 1) and the view table | **VERIFIED** | the six view types of the main report's Lemma 1, with `Idle` added |
| Definition 2.1 (the canonical `L` shape) and the table of the three rules | **VERIFIED** | the three robots use three *different* table entries |
| Definition 2.2 (the two states `diag` and `march`) | **VERIFIED** | they agree with the cells of the branches report's tables of Lemmas 5.1 and 5.2 that they are meant to replace |
| Definition 2.3 (the three bits) and Observation 2.4 | **VERIFIED** | exactly three free bits per state; the three entries are distinct, so the bits are independent |
| Observation 2.5 (the colour patterns of a successor) | **VERIFIED** | the three patterns are exhaustive for two colours |
| Lemma 2 (the `diag` state is confined to a `2 x 2` block) | **VERIFIED** | the 4-round cycle recomputed; every round legal; the visited set is the four nodes |
| Lemma 3 (the `march` state is confined to a `2 x 3` block) | **VERIFIED** | the 8-round cycle recomputed; every round legal; the visited set is the six nodes |
| Remark 2.1 (the correction of the branches report's Lemma 5.5(a)) | **VERIFIED** | the diagonal march is not forced; the `2 x 2` cycle is better |
| Remark 3.1 (the correction of the branches report's Lemma 5.5(b)) | **VERIFIED** | the "rigid Westward march" trace is indeed wrong from round 3 on |
| Lemma 4 (the `diag` state is fatal whatever the bits) | **NOT VERIFIED** | the two readings that are closed directly are correct; the other six rest on the strong form of the cluster report's Theorem 2, which is not established (Section 4) |
| Lemma 5 (the `march` state is fatal whatever the bits) | **NOT VERIFIED** | as Lemma 4 |
| Remark 5.4 (why Theorem 2 and not the stronger lemmas) | **CORRECTION NEEDED** | the bit-robustness of Theorem 5.1 of the meetings report is asserted but the "frozen" outcome is not stable under the bits (Section 5.2) |
| Remark 6.1 (the branches report's Lemma 5.1, one cell) | **VERIFIED** | the cell is indeed `I+` and not `I2` |
| Remark 6.2 (the cluster report's Lemma 5.6, one cell) | **CORRECTION NEEDED** | the cell it quotes does not exist in that form: the cluster report already says "bent" and cites Lemma 5.4 (Section 5.3) |
| Section 3 (the chain) | **CORRECTION NEEDED** | step 2 and step 11 need the strong form of Theorem 2; step 2 should say so |
| Section 7 (what the two recursions were used for) | **VERIFIED** | both uses survive the correction |
| Section 8 (is Statement S proved?) | **CORRECTION NEEDED** | the *form* of the hedge ("complete modulo the imported lemmas, which are quoted, not re-proved") is right, but the report should not present the strong form of Theorem 2 as "the status the status document records for it" - the colours report records the opposite |
| the confidence figures of Section 11 | reasonable | 90% for the two traces is fair; 85% for the two recursions is optimistic; 75% for Statement S is fair |

**Confidence.** That Lemmas 2 and 3 (the two traces) are correct as stated: **95%**. That the
sixteen landings of Lemmas 4 and 5 are correct *given* the strong form of the cluster
report's Theorem 2: **90%**. That Lemmas 4 and 5 are established by the material in the
repository as it stands: **55%**. Statement S as a whole: **about 75%**, unchanged by this
report - the two recursions are a real advance, but the residual they were meant to close
turns out to be the same residual that the branches report's Lemma 2.2 was meant to close.

---

## 2. The enumeration of the bits (the brief's item 1)

**VERIFIED, and the enumeration is complete.**

In the state `diag` the three robots use three distinct table entries:

| robot | view | table entry | bit |
|---|---|---|---|
| the corner `K` (colour `gamma`) | own `gamma`, two perpendicular neighbours of **different** colours | `rho(gamma)` (a `V2p-diff` entry) | `r` |
| the `alpha`-arm `A` (colour `alpha`) | own `alpha`, one neighbour (`K`) of the **other** colour | `sigma(alpha)` (a `V1-other` entry) | `s` |
| the `gamma`-arm `B` (colour `gamma`) | own `gamma`, one neighbour (`K`) of the **same** colour | `tau(gamma)` (a `V1-same` entry) | `t` |

The three keys are distinct (`(gamma, V2p-diff)`, `(alpha, V1-other)`, `(gamma, V1-same)`),
so the three colour actions are three independent bits - the report's Definition 2.3 is
right, and there is no fourth bit to consider *in the state itself*. The same holds for the
state `march` (the same three entries, with different moves).

I checked that the eight readings are exactly the eight combinations of `(s,t,r)` and that
the successor's colour pattern in each of them is as tabulated (my own re-implementation of
the model, Section 7). The tables of Lemmas 4 and 5 reproduce the report's tables exactly.

One point of substance is worth recording, because it is the reason the enumeration is
*complete* rather than merely exhaustive: in the readings `(0,0,0)` and `(1,1,0)` the
successor applies **the same three table entries** as the state, with the same bits, so the
recursion of Lemmas 2 and 3 (resp. the 2-cycle) applies again. I verified this by computing
the three table keys of the successor in the reading `(0,0,0)`: they are
`(gamma, V2p-diff)`, `(alpha, V1-other)`, `(gamma, V1-same)` again, i.e. the same state in a
rotated frame. In the other six readings the successor applies three *other* entries
(`tau(alpha)`, `sigma(gamma)`, `rho(alpha)`), whose bits are not among `s,t,r` - which is
precisely why those six cannot be closed by the recursion and have to be handed to the
cluster report. So the report's split of the sixteen readings into "two recursive" and "six
imported" is exactly right.

---

## 3. The two traces (the brief's item 2)

**VERIFIED.** I recomputed both cycles with my own implementation of the model (Section 7)
and with the report's own script; the positions, the periods, the legality and the visited
sets are as stated.

* **`diag` (Lemma 2).** The 4-round cycle

  | round | `K` | `A` | `B` |
  |---|---|---|---|
  | 0 | `P` | `P+u` | `P+v` |
  | 1 | `P+v` | `P` | `P+v+u` |
  | 2 | `P+v+u` | `P+v` | `P+u` |
  | 3 | `P+u` | `P+v+u` | `P` |
  | 4 | `P` | `P+u` | `P+v` |

  is correct: in each round the corner takes the `gamma`-arm's node (the `gamma`-arm having
  stepped sideways out of the way), the `alpha`-arm takes the corner's vacated node, and the
  `gamma`-arm steps sideways to the side that keeps the cluster inside the block. Every
  round is legal: no two robots end on the same node, and no two robots exchange their
  nodes (the report's paragraph on legality checks this case by case, and it is right).
  The visited set is the four nodes of the block `{P, P+u, P+v, P+u+v}`, so it is finite on
  every torus, with no hypothesis on `C, R` (the four nodes are distinct as soon as
  `C, R >= 2`). **The report's Remark 2.1 is therefore right**: the diagonal march of the
  branches report is one possible play of the adversary, not a forced one, and the `gcd`
  hypothesis is not needed.

* **`march` (Lemma 3).** The 8-round cycle

  | round | `K` | `A` | `B` |
  |---|---|---|---|
  | 0 | `P` | `P+u` | `P+v` |
  | 1 | `P+u` | `P+u+v` | `P` |
  | 2 | `P+u+v` | `P+v` | `P+u` |
  | 3 | `P+v` | `P` | `P+u+v` |
  | 4 | `P` | `P-u` | `P+v` |
  | 5 | `P-u` | `P-u+v` | `P` |
  | 6 | `P-u+v` | `P+v` | `P-u` |
  | 7 | `P+v` | `P` | `P-u+v` |
  | 8 | `P` | `P+u` | `P+v` |

  is correct, all eight rounds are legal, and the visited set is the six nodes of the
  `2 x 3` block `{P + k u + j v : k in {-1,0,1}, j in {0,1}}` - finite, hence fatal, with no
  hypothesis on `C, R` beyond `C >= 3`. **Remark 3.1 is right**: the branches report's
  "rigid Westward march" trace is wrong (after round 3 the corner is at `(0,1)`, not at
  `(4,1)`), and the `2 x 3` cycle is the better adversary play. I also checked the cluster
  report's own cell for this state (`B2(to_N, towards, perp)`: "a collision in three
  rounds"), which is a *third* fatal outcome - consistent with the final report's remark.

* **The two 2-cycles of the reading `(1,1,0)`.** Both are correct. For `diag`, the
  configuration after round 2 is already the initial one (so the period is 2 and the
  visited set is the four nodes of the block); the report computes rounds 2 and 3 and says
  "after round 3 the configuration is the one after round 1, so the two rounds repeat for
  ever", which is true but hides the shorter period - the report's final statement about the
  visited set (four nodes) is right. For `march`, the configuration after round 2 is the
  initial one, with the colours included, as the report says. Legality of all rounds
  checked.

---

## 4. The landings (the brief's item 3): the crux

For each state, the eight readings land as follows (my own computation; the tables of the
report are correct):

| reading | the successor | the successor's colour pattern | how the report closes it | my verdict |
|---|---|---|---|---|
| `(0,0,0)` | the same state in a rotated frame | canonical | Lemma 2 (resp. Lemma 3) applies at the successor | **VERIFIED** |
| `(1,1,0)` | a 2-cycle | canonical | the two rounds repeat | **VERIFIED** |
| `(0,1,0)` | a bent cluster | the two arms the same colour | Theorem 5.1 of the meetings report (stronger), *or* Theorem 2 of the cluster report | **NOT VERIFIED** (the stronger lemma has a bit-stability gap; Theorem 2 in the strong form is not established) |
| `(0,1,1)` | a bent cluster | all three the same colour | Lemma 5.3 of the cluster report (stronger), *or* Theorem 2 | **NOT VERIFIED** (as above) |
| `(1,0,0)` | a bent cluster | all three the same colour | as above | **NOT VERIFIED** |
| `(1,0,1)` | a bent cluster | the two arms the same colour | as above | **NOT VERIFIED** |
| `(0,0,1)` | a bent cluster | canonical (corner and one arm the same colour) | Theorem 2 of the cluster report | **NOT VERIFIED** |
| `(1,1,1)` | a bent cluster | canonical | Theorem 2 of the cluster report | **NOT VERIFIED** |

So **four of the sixteen** (the two recursive readings of each state) are closed by the
report's own argument, and **twelve** are handed to the cluster report.

### 4.1 What I verified myself

* The successors really are **bent clusters** (a path of three robots) in all sixteen cases -
  the shape is `L` in every case, and the two ends are at distance 2 - so the cluster
  report's Theorem 2 (which is stated for straight and bent clusters alike) is the right
  import.
* In the six non-recursive readings the three rules that apply in the successor are *not*
  the three of the state, and their colour actions are not among `s,t,r`. The report gives
  them for the two "canonical" readings (`(0,0,1)` and `(1,1,1)`): `tau(alpha)`,
  `sigma(gamma)`, `rho(alpha)` - three entries about which it knows nothing. I checked the
  other four as well, and they are again three different entries: in the readings
  `(0,1,0)` and `(1,0,1)` (the two arms of the successor have the same colour) the rules are
  `sigma(alpha)`, `sigma(alpha)`, `rho'(gamma)` resp. `sigma(gamma)`, `sigma(gamma)`,
  `rho(alpha)`, and in the two readings in which all three robots have the same colour
  (`(0,1,1)`, `(1,0,0)`) they are `tau(alpha)`, `tau(alpha)`, `rho'(alpha)` resp.
  `tau(gamma)`, `tau(gamma)`, `rho'(gamma)`. So in no case does the successor re-use the
  three entries whose bits the report has enumerated: this is exactly why the enumeration
  cannot be closed by the recursion, and why the import is needed.
* The correspondence with the cluster report's tables: the successor of the `diag`/`march`
  state is a **B2** configuration in the cluster report's terminology (the corner and one end
  share their colour), i.e. the family analysed by the cluster report's Lemma 5.6, which is
  one of the two lemmas behind its Theorem 2. So the import is the right one.

### 4.2 What I took on trust, and why it is not enough

The cluster report's Theorem 2 is stated conditionally in the report's own summary:

> In case 4 the conclusion is *conditional* in one respect: if the adjacent pair has the
> **same** colour, the configuration is fatal by Theorem 2, Part 1 of the main report,
> **unless** the rule for the view "own colour `c`, one neighbour of colour `c`" is
> "`Idle` **and** change the colour".

The cluster report's Section 6(a) then *corrects* the original argument and claims to
remove the conditionality ("the `B+` lines are **fatal**, and not merely 'fatal or the
travelling configuration'"). The corrected argument is: the pair has the same view, hence
the same colour action, hence both robots flip simultaneously; the pair therefore *stays*
same-coloured; "the configuration is therefore again a Type B configuration with a
same-coloured pair, and the same argument applies to the next round: the pair never moves."

That last sentence is the step that does not follow: after the flip the pair applies
`tau(c')` (the entry of the *new* colour), which need not be `Idle`; the pair may then move
apart, and the configuration is no longer the one the argument was about. The branches report
was supposed to close exactly this, with Lemma 2.2; the branches review shows that
Lemma 2.2's "away" bullet (the case in which the pair moves apart) and its "`Idle`" bullet
are both false as stated, and that a recursion to a further `P` configuration is left
unanalysed.

The colours report is explicit about this, and the final report cites the colours report:

> **Remark 5.2.** ... the `B+` lines of the tables of Lemmas 5.5 and 5.6 of the cluster
> report are closed **in the regime in which the two same-colour rules are "`Idle` + change
> the colour"**, which is the regime of the standard chain and the only regime in which the
> tables are used in the arguments of Section 6. If the *other* same-colour rule (`tau` of the
> colour that is not the pair's) is `away` or `perpendicular`, the cluster report's
> conditionality is not removed by this file; see Section 9, item 4.

and

> **Section 9, item 4.** The general statements of Lemmas B, C, D (same-coloured pair /
> cluster with *arbitrary* bits), and with them the *full* removal of the cluster report's
> conditionality: ... the other readings (`away`, `perpendicular`) of the same-colour rule of
> the *other* colour were not carried through in general.

The six "cluster successor" readings of the final report are **not** in the "standard chain"
regime: the rules that apply there are `tau(alpha)`, `sigma(gamma)` and `rho(alpha)`, and
nothing is known about the *readings* of `tau(1)` and `tau(2)`. So the strong form of
Theorem 2 that the final report needs is **not** established by the imported files, and the
attribution in the final report's Section 8 -

> That is the status the status document (`proof/torus-two-colours-status.md`, Section 3,
> item (O1)) records for it after the correction to its Section 6(a) and after Lemma 2.2 of
> the branches report

- is not correct as it stands: the status document's link 2 says "A cluster is fatal or
reaches the travelling configuration (Theorem 2 of the cluster report, unconditional)", but
the unconditionality was *asserted* by the cluster report and by the branches report, and it
rests on Lemma 2.2, which is not proved. The colours report (which the status document also
lists) records the conditional form.

**Consequence for the final report.** Lemmas 4 and 5 are correct *given* the strong form of
Theorem 2, and the strong form is a plausible statement (the colours report's Section 9,
item 4 names it as the missing piece), but it is not proved. The final report's Section 8
should therefore say so explicitly, in the same terms as the colours report: "the six
cluster-successor readings of each state rest on the *general* statement that a
same-coloured adjacent pair (or cluster) is fatal for arbitrary bits; that statement is the
open item (O3b) of the structural report and is proved in this repository only in the
regime of the standard chain (the colours report's Lemmas B-D)."

**This is corroborated by the other two referee reports written in parallel.** The referee
of the cluster report finds, independently and in more detail, the very same gap in the
cluster report's Section 6(a) ("the pair never moves" is not justified after the flip, and
"the adversary moves `Z` East in every round ... stays at distance `>= 2` from the pair" is
false in general: in a Type B configuration the lone robot may be **on** the line of the
pair or at distance `1` from it) - see its Errors 7, 8 and 10. It also finds that
Theorem 2's "at most four rounds" bound is not established once colour actions are
allowed, and it proposes a repair: a four-case analysis of the *other* same-colour rule
(`Idle` / `towards` / `away` / `perp`), which would make Theorem 2 unconditional. That
repair is exactly the missing piece of the branches report's Lemma 2.2 (see the branches
review, gaps G1-G3), and it is therefore the shortest route to closing the twelve landings
below. I have not checked that repair myself.

### 4.3 What would close the twelve landings

One of the following:

1. **Prove the general statement** that a same-coloured adjacent pair with an isolated third
   robot is fatal for arbitrary readings of `tau` and arbitrary colour actions (the
   branches report's Lemma 2.2, repaired; see the branches review, gaps G1-G3). This is the
   cheapest route: the final report's own two lemmas would then be closed by the branches
   report's Lemma 2.2.
2. **Show that the six cluster successors do not reach a `B+` line.** In the successor the
   rules are `tau(alpha)`, `sigma(gamma)`, `rho(alpha)`; if one could show that the
   cluster report's tables never produce a `B+` line for those three rules, the import
   would not be needed. This looks unlikely to be true (the `B+` lines are a substantial
   part of the tables), but it has not been checked.
3. **Restrict the claim** of Lemmas 4 and 5 to the regime in which both `tau` rules are
   "`Idle` + flip" (the standard-chain regime), where the colours report's Lemmas B-D
   apply and the import is sound. This would leave the six readings per state open, but it
   would make the report's claim true as stated.

---

## 5. Other findings in the final report

### 5.1 Section 3 (the chain) - two cells need the strong form

The chain's step 2 ("from a cluster: fatal, or the travelling configuration | Theorem 2 (+
its Section 6, the colour actions)") should carry the asterisk: it holds unconditionally
only in the standard-chain regime (Section 4.2 above). Step 11 ("the two recursions ...
Lemmas 2-5") inherits it. The other ten steps are correctly cited; I checked each of them
against the statement in the file named.

### 5.2 Remark 5.4 - the bit-robustness of Theorem 5.1 of the meetings report

The remark asserts that Theorem 5.1 of the meetings report "is stated for arbitrary rules and
its proof only uses the *moves*, so it is valid with the bits on (its outcomes are a
collision, the all-isolated configuration, **a frozen configuration**, or a `P` configuration
...)". The first three outcomes are indeed colour-independent, but the "frozen configuration"
outcome is not stable under the bits: in that sub-case the two arms apply `sigma(alpha) =
Idle` and the corner applies `rho'(gamma) = Idle`; if the arms' colour action is on, they
flip, the corner's view changes from `V2p-eq` to `V2p-diff`, and the configuration of the
next round is a *different* one - so "nothing ever moves" does not follow. (This is exactly
the objection the remark itself raises for Lemma 5.3 of the cluster report, and it applies
here as well.)

The remark's *conclusion* - that the proof does not need the stronger lemmas, and that
Theorem 2 is used instead - is unaffected. But the four table entries that the report marks
as "fatal (Theorem 5.1 of the meetings report); **in any case** Theorem 2 of the cluster
report applies" are, as things stand, closed only by the (not established) strong form of
Theorem 2; the remark should not present them as independently closed.

### 5.3 Remark 6.2 - a mis-correction

The remark says:

> **Remark 6.2 (the cluster report's Lemma 5.6, one cell).** In the table of the cluster
> report's Lemma 5.6, the cell "`m = from_N`, `r = Idle`, `s = towards`" is described as
> "the resulting **straight** cluster has its two ends of the same colour: **fatal** (Lemma
> 5.2)". The resulting cluster is in fact **bent** ..., so the right citation is **Lemma 5.4
> of the cluster report** ...

There is no such description in the cluster report. The cell in question reads

> | `from_N` | `Idle` | `towards` | the resulting bent cluster has its two ends of the same
> colour: **fatal** (Lemma 5.4) |

and the verification of the same case says "a bent cluster with corner `N` ... whose ends `K`
and `W` share their colour `c`: **fatal** by Lemma 5.4". So the cell is already correct,
and the "straight ... Lemma 5.2" wording belongs to a *different* cell - the one in the
cluster report's **Lemma 5.5** (the straight cluster), row `from_W`, column `Idle`, value
`towards`, which reads "the resulting straight cluster has its two ends of the same colour:
**fatal** (Lemma 5.2)" and is also correct.

*Recommendation.* Delete Remark 6.2, or rewrite it to say that the two cells in question
(one in Lemma 5.5 and one in Lemma 5.6) are correctly labelled in the cluster report. The
conclusion of the remark ("the entry is not used in the proof above") is unaffected. The
status document's correction 7 ("two slips in imported tables, recorded in the final report:
one cell of the branches report's Lemma 5.1 and one cell of the cluster report's Lemma 5.6")
should be corrected as well: only the first of the two exists.

### 5.4 Remark 6.1 - correct

The remark's correction of the branches report's Lemma 5.1 (the cell "corner `from_B`,
`tau(gamma) = Idle`") is right: the successor is `K`@`(0,-1)`, `A`@`(0,0)`, `B`@`(0,1)`, so
the two *ends* (`K` and `B`) have the colour `gamma`; the label is `I+`, not `I2`, and the
right citation is Theorem 6.1 of the meetings report. I confirmed this with my own
implementation. The report's remark that "the entry is not used in the proof above" is right.

### 5.5 Section 8, the hedging

The form of the hedge is right: the report says "the proof is complete modulo the imported
lemmas, which are quoted, not re-proved", lists what it checked itself, and gives 75% for
Statement S. Two amendments:

* the sentence "One imported statement is used in a stronger form than its author stated"
  should add: "...and that stronger form is **not** established elsewhere in the repository;
  it is the open item (O3b) of the structural report, in the version the colours report's
  Section 9, item 4, describes."
* the list "the known slips in the imported files are listed in Section 6 (two)" should
  become "(one)" until Remark 6.2 is fixed.

---

## 6. My own verdict on Statement S

Statement S (no algorithm for three robots with two colours explores a `C x R` torus with
`3 | C` and `3 | R` perpetually) is **not proved** by the material in the repository as it
stands, and this report does not change that - but it removes one of the two open items of
its own Section 13 (the two recursions with the bits) and it replaces the two marches of the
branches report by two clean block cycles, which is a genuine simplification.

The two remaining holes, in the order of their importance:

1. **The general statement about a same-coloured adjacent pair with an isolated third robot**
   (the branches report's Lemma 2.2, in the version needed by the final report's Lemmas 4
   and 5 and by the cluster report's Theorem 2). This is a single, well-posed finite case
   analysis, and it is the last real obstacle.
2. The geometric slips in the branches report's tables (the labels `P*`, the `B+` cells, the
   `I2`/`I+` cell), the missing sub-case of Theorem 7.4, and the incorrect "Correction"
   note of Theorem 6.1 (see the branches review). These are all repairable and none of them
   changes a conclusion, but three of them are load-bearing for the chain.

**Confidence in Statement S as a whole: about 75%** (unchanged). The mechanism, the chain
and the obstruction are all credible; what is missing is a finite case analysis that has
been done three times and has not yet been done correctly. I would not claim more.

---

## 7. The checks I ran

All of them are arithmetic only; no output is a step of any proof.

1. **The report's own script** `search/torus-two-colours-final/check_final.py`, run as
   published: the two traces on the `6x6`, `6x9`, `9x9` and `12x12` tori, the two 2-cycles,
   and the colour bookkeeping of the sixteen readings. All its checks pass; its traces
   coincide with the tables of Section 4 of the report, which I also checked by hand.
2. **My own implementation** of the model (written for this review in a temporary
   directory): the six view types, the colour-relative rules with their colour actions, the
   adversary's choices, the collision and swap tests. With it I checked
   * the two block cycles, round by round, including the legality of each round and the
     visited sets (4 resp. 6 nodes), on the `6 x 6` torus;
   * the two 2-cycles of the reading `(1,1,0)`, including the colours;
   * the table keys of the three robots in the successor of each of the sixteen readings
     (this is what shows that the six non-recursive readings apply three *other* table
     entries, and hence that the enumeration is complete and the import is necessary);
   * the colour pattern of each of the sixteen successors (against the tables of the
     report).
3. **Hand traces**: the staircase's 4-round cycle and the `2 x 3` cycle's second half; the
   frame change `(u',v') = (-v,u)` resp. `(v,-u)` and the resulting blocks (the report's
   sets `{P+v,P,P+u,P+u+v}` resp. `{P,P+u,P+v,P+u+v,P-v,P+u-v}` are right).
4. **Reading against the imported reports**: the cluster report's Theorem 2 and its Section
   6, the colours report's Lemmas A, B, C, D, E, F, G, H and its Remarks 5.1, 5.2, 6.1, 7.3
   and Section 9, the meetings report's Theorems 5.1, 6.1, 8.1, 8.2, the branches report's
   Lemma 2.2 and its tables, and the status document's chain.

---

## 8. Summary of the recommendations

| # | where | what |
|---|---|---|
| R1 | Lemmas 4 and 5, Section 8 | state explicitly that the six cluster-successor readings per state rest on the *general* same-coloured-pair statement (the open item (O3b)), which is proved in the repository only in the standard-chain regime; do not present the strong form of Theorem 2 as established |
| R2 | Section 3, step 2 | mark the cell with the same asterisk |
| R3 | Remark 5.4 | drop the claim that Theorem 5.1 of the meetings report is automatically valid with the bits on (the "frozen" outcome is not stable), and note that the four entries in question are closed by the import, not by the stronger lemmas |
| R4 | Remark 6.2 | delete or rewrite: the cell it quotes does not say what the remark says; the cluster report's Lemma 5.6 cell is already correct |
| R5 | Section 8, the list of known slips | "two" becomes "one" until R4 is applied; and the status document's correction 7 should be corrected accordingly |
| R6 | Section 11 | the confidence for Lemmas 4 and 5 should be lowered to about 60%, or raised after R1 is implemented and the import is proved |
