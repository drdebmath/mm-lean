# One colour on a ring, visibility one, SSYNC: literature check

Date: 10 November 2026. Subject: the result of `proof/ring-async-stop-general-proof.md`
(Lean: `MobilityMatters/Survey/ExplorationLuminous/OneColourGeneral.lean`, commit `c428e17`),
together with its context in `proof/ring-async-stop-one-colour.md`. This note is a literature check
only. No experiment was run.

## 0. Verdict in one paragraph

* **Teams of at most three robots: known.** For `k ≤ 3` the statement follows from Ooshita and
  Tixeuil [OT].
  * `k = 1`: §3.1 of [OT].
  * `k = 2`: Theorem 12 of [OT].
  * `k = 3`: Theorem 14 of [OT] with its the appendix (Lemmas 25–29), for `n ≥ 9`. Every
    one-colour configuration, towers included, is unsolvable for perpetual exploration under
    SSYNC by any algorithm with any number of colours. This was already noted in
    `proof/human-proof.md` §7.
* **Every `k ≥ 4`, with designated starts that may contain towers: new**, as far as this search
  can tell.
  * No paper states it, and none implies it.
  * The only published one-colour impossibility for `φ = 1` under SSYNC/ASYNC on rings is
    Theorem 3.1 of [DLLP]. It is weaker on three axes:
    * it is about **terminating** exploration only;
    * the protocol must work from **every towerless** start, and the proof uses several such
      starts to rule out rules;
    * its key Theorem 2.1 has a gap (`proof/datta2013-local-notes.md`, kept from the removed `Papers/Datta2013Local.lean`).
* **Confidence: high (about 85%)** that the result for `k ≥ 4` is not in the literature. The
  remaining doubt comes from the sources I could not read (§5). The most relevant is a 2025
  *SN Computer Science* paper on myopic oblivious robots on rings. Its model has a target node,
  so it is unlikely to apply.
* **The corollary**, that one colour is not enough for terminating exploration under ASYNC with
  designated starts and towers, is also new in that model.
  * For towerless starts it is the (gapped) Corollary 3.2 of [DLLP].
  * The survey currently justifies the colour optimality of `ring-async-stop` by [DLLP] alone,
    which does not cover designated starts with towers.

## 1. Our statement and model, in the survey's terminology

**Model** (`Papers/Ooshita2022Ring.lean`, i.e. the model of [OT] §2 with one colour):

| axis | our model |
|---|---|
| graph | anonymous, unoriented ring `C_n` |
| robots | `k ≥ 1` anonymous robots, one colour (= oblivious: no light, no persistent memory) |
| visibility | `φ = 1`: a robot sees its own node and its two neighbours |
| multiplicity | **strong local** multiplicity detection: the exact number of robots on each of the three nodes (in [OT] the view is the multiset of colours; with one colour, a count). *The brief says "local weak multiplicity"; the reports and the Lean model use exact counts. Exact counts are a stronger robot, so the impossibility also holds with weak multiplicity detection.* |
| chirality | none. A symmetric view `l(o)l` gets `stay`, no rule, or `← ∨ →`, with the side chosen by the scheduler. The rule table is well-defined: `l(o)r` and `r(o)l` get mirrored rules |
| scheduler | fair SSYNC: each step activates a non-empty set of robots, which execute an atomic Look–Compute–Move cycle, and every robot is activated infinitely often. Every SSYNC execution is an ASYNC one, so the result transfers to ASYNC |
| initial configuration | **any** configuration of `k` robots, **towers allowed**. In particular, any start the algorithm designates on each ring |
| exclusivity | not required. Towers may form. An exclusive algorithm is a special case, so the impossibility covers exclusive algorithms too |
| goal | perpetual exploration (every node visited infinitely often). A fortiori terminating exploration |

**Theorem** (`one_colour_unvisited`). Let `A` be a well-defined one-colour rule table and `k ≥ 1`.
Let `n ≥ (k+1)(4k+3)`. From **every** configuration of `k` robots on `C_n`, some fair SSYNC
execution of `A` never visits some node.

**Consequences** (Lean):
* no one-colour algorithm, with any team and any designated starts, explores every ring
  perpetually or terminates under SSYNC, and hence under ASYNC
  (`oneColourGap_ssync`, `oneColourGap`);
* with the two-colour ASYNC algorithms of [OT] (Algorithm 3 for perpetual, Algorithm 4 for
  terminating), the colour complexity of ring exploration with `φ = 1` under SSYNC/ASYNC is
  exactly 2, for perpetual and for terminating exploration (`optimal_colours_async_stop`).

**The method.**
* A scheduler activates one whole tower at a time, so a one-colour tower never splits.
* Rules that the scheduler cannot steer can only push a tower *away* from an adjacent tower.
* A symmetric rule `← ∨ →` is resolved as a merge, or as a there-and-back *shuttle*.
* The potential `Om = Σ φ(gap)`, with `φ(1)=2`, `φ(2)=1` and `φ(g ≥ 3)=0`, never increases.
* The invariant "no tower within distance `B + Om` of `z`" keeps a fixed node `z` empty for ever.

## 2. Method of the search

* **Local PDFs read in full** with `pdftotext`, against the model and the theorem statements:
  * [DLLP] (arXiv 1205.5003 v1, and the SAFECOMP/ASCoMS 2012 version);
  * [OT] (arXiv 1805.03965 v1);
  * [ONI23] (Nagahama, Ooshita, Inoue, IC 2023);
  * [O24] (Ooshita et al., OPODIS 2024);
  * [O25] (Ooshita et al., CANDAR-W 2025);
  * [BDDLL] (Bramas et al., TCS 2026, asynchronous grid);
  * [BDL-IGE] and [BDL-Poleless] (infinite grids);
  * [BLD23] (Bramas et al., TCS 2023);
  * [RBDLL21] (Rauch et al., NETYS 2021);
  * Darwich et al. 2023 (torus);
  * Nagahama et al. 2022 (grid);
  * the Ilcinkas book chapter (HAL copy, downloaded);
  * Sharma–Goswami–Sau (arXiv 2407.05678).
* **Survey entries:**
  * `exploration-luminous.json`: variants `ring-fsync-perpetual`, `ring-fsync-stop`,
    `ring-async-perpetual`, `ring-async-stop` and `ring-oblivious-async-stop`;
  * `oblivious-exploration.json`;
  * `references.json`.
* **Forward citations** from the Semantic Scholar API:
  * of arXiv 1805.03965 [OT]: 27 citing papers, to 2026;
  * of arXiv 1205.5003 and ICDCS 2013 [DLLP]: 21;
  * of IPDPSW 2015 [DLLP15]: 16;
  * of OPODIS 2024 [O24]: 1;
  * of SSS 2013 [DLLP-SSS]: 4.

  Every ring or exploration title among them was checked.
* **Keyword searches:**
  * OpenAlex: "myopic robots ring exploration", "perpetual exploration ring oblivious robots",
    "ring exploration luminous robots", "oblivious robots limited visibility ring",
    "exploration myopic oblivious robots semi-synchronous", all from 2013 on;
  * Crossref, for the journal versions;
  * the HAL API, for the abstract of [DLLP15];
  * web search, standard and extended mode, for the 2015 and 2025 papers and for Lamani's
    thesis.
* The DBLP API returned nothing (non-JSON responses), so DBLP was covered only through the
  other indexes.

## 3. Table

Columns (a)–(e) of the brief:
* (a) covers `φ = 1`;
* (b) covers starts with towers (designated);
* (c) covers every team size;
* (d) adversary no stronger than SSYNC (an impossibility proved only for ASYNC would not imply
  ours);
* (e) covers perpetual exploration.

"Implies ours?" asks whether the paper's impossibility implies our statement, which needs all
five.

| paper | model | result | (a) | (b) | (c) | (d) | (e) | answers or implies ours? |
|---|---|---|---|---|---|---|---|---|
| **[DLLP]** Datta, Lamani, Larmore, Petit, ICDCS 2013 (arXiv 1205.5003, §3.1, Thm 3.1, Cor 3.2) | ring, oblivious, `φ = 1`, strong local multiplicity, no chirality, SSYNC (ATOM) and ASYNC (CORDA); Def. 2.1: the protocol must terminate and explore from **every towerless** start | no terminating exploration for `1 ≤ k < n` | yes | **no**: towerless starts only, and the protocol must handle all of them (Lemmas 3.9 and 3.10 use starts with two 1-blocks or isolated robots to exclude rules) | yes | yes | **no**: the contradiction is with termination (Thm 2.1: two indistinguishable configurations contradict termination) | **No.** Weaker on (b) and (e), and Thm 2.1 has a gap. It does not say that an algorithm with one designated start fails. |
| [DLLP] §3.1, Thm 3.2 | same, FSYNC | 5 robots are necessary for terminating exploration, `n > 7` | — | — | — | FSYNC | no | No (another scheduler; in FSYNC one colour *works*). |
| [DLLP-SSS] SSS 2013 BA, LNCS 8255:363–366 | oblivious, `φ = 2, 3`, ASYNC | bounds for `φ = 2, 3` | no | — | — | — | no | No. |
| [DLLP15] IPDPSW 2015, pp. 490–499 (abstract via the HAL API) | oblivious, `φ = 2, 3`, ASYNC, terminating | 5 robots necessary for `φ = 3`; algorithms for `φ = 2, 3`. For `φ = 1` it only recalls [DLLP]: "assuming f = 1, the problem can be deterministically solved with synchronous robots only" | restates [DLLP] | no | — | — | no | No. |
| **[OT]** Ooshita, Tixeuil, SSS 2018 / Inf. Comput. 285 (2022) (arXiv v1) | ring, luminous (multiset of colours, so strong local multiplicity), `φ = 1`, no chirality, designated starts, towers allowed | Thm 12: `k = 2`, SSYNC, perpetual impossible with any number of colours. Thm 14 with its appendix: `k = 3`, `{G, W}`, `n ≥ 9`, SSYNC; every configuration outside the 8 listed two-colour ones (all one-colour ones among them, towers included: Lemmas 25–29) is unsolvable | yes | yes | **no: `k ≤ 3` only** | yes | yes | **Implies ours for `k ≤ 3`** (and on all `n ≥ 9` for `k = 3`, better than our ring size). Not for `k ≥ 4`. Table 1 lists no one-colour perpetual row and no one-colour row with towers. |
| [OT] Lemma 4 (territories) | as above, any scheduler | robots on pairwise non-adjacent nodes, same colour on each node, can be kept in their territories for ever | yes | yes | any `k`, but only for configurations in which **every** tower is already isolated | yes | yes | No. It is the special case `Om = 0` of our invariant. Our proof also handles adjacent towers, which can move by rule, through the potential. |
| [ONI23] Nagahama, Ooshita, Inoue, IC 292 (2023) | ring, luminous, `φ ≥ 2` | 2 and 3 robots for perpetual and terminating exploration, any scheduler | no | — | — | — | — | No. Its Table 1 again lists only [DLLP] for one colour. |
| [O24] Ooshita et al., OPODIS 2024, LIPIcs 324:12 | ring, luminous, `φ ≥ 1`, `f` crashes | SSYNC/ASYNC, `φ = 1`: `3f + 3` robots necessary and sufficient for perpetual exploration (Thm 14, Cor. 16/17), for any number of colours | yes | yes | lower bounds on the **number of robots**, not on colours | yes | yes | No: its lower bounds hold for any number of colours and are about team size; with `f = 0` they give 3 (= [OT]). Its Table 1 has no one-colour row. |
| [O25] Ooshita, Kakugawa, Kamei, Shibata, CANDAR-W 2025 | ring, `φ = 1`, **FSYNC**, strong multiplicity, crashes | `6f + 3` robots with **one colour** explore perpetually (start with a tower); "1 (optimal)" | yes | yes | — | **no (FSYNC)** | yes | No. It is the contrast: with `f = 0`, three one-colour robots, starting as a tower and a robot, explore perpetually under FSYNC. Our result says this is impossible under SSYNC for every team. It asks about weak multiplicity detection, not SSYNC. |
| Ilcinkas, "Oblivious robots on graphs: exploration", LNCS 11340, 2019 (HAL hal-02127691) | survey chapter | §3 ("Exploration with stop") restates [DLLP]: "there are no deterministic algorithms working in the Ssync model, for any number k < n of robots" (towerless starts, terminating) and [OT] | — | — | — | — | — | No new result; same scope as [DLLP]. |
| [FIPS] Flocchini, Ilcinkas, Pelc, Santoro, Algorithmica 2013; Lamani, Potop-Butucaru, Tixeuil, SIROCCO 2010; Devismes, Petit, Tixeuil, TCS 2013; Devismes, WRAS 2010 | ring, oblivious, **full visibility** (`φ = ∞`), towerless starts, terminating | number of robots (for example `k ∤ n`, 4 or 5 robots) | no | no | — | — | no | No. Full visibility is a stronger robot model on visibility but those results concern specific `k` and `n` and terminating exploration. |
| Blin, Milani, Potop-Butucaru, Tixeuil, DISC 2010; Bérard et al., Dist. Comp. 2016 | ring, oblivious, full visibility, **exclusive** perpetual | 3 robots for `n ≥ 10`, `3 ∤ n` | no | no (towers forbidden) | — | — | yes | No: full visibility, exclusive, algorithms exist. |
| [BDDLL] Bramas, Devismes, Durand, Lafourcade, Lamani, SSS 2024 / TCS 1082 (2026), Thm 2 | **finite grids**, luminous, ASYNC, exclusive | perpetual exploration impossible with `φ = 1` for any number of robots and colours, by the "test of the fence" | yes | n/a | yes | **no (ASYNC)** | yes | No: another graph, and the result is false on rings (two colours suffice there, [OT] Thm 13). The ASYNC adversary is stronger than SSYNC. |
| [BDL-Poleless] Bramas, Lafourcade, Devismes, FUN 2021 / DAM 2025, Thm 2; [BDL-IGE] NETYS 2020, quoted in [RBDLL21] | **infinite grid**, one colour, `φ = 1`, FSYNC, exclusive, no chirality | no exploration, any number of robots | yes | n/a | yes | FSYNC | — | No: another graph, and on rings one colour works under FSYNC. It is the closest *structural* analogue: an any-team-size impossibility for one colour and `φ = 1`, by a fence argument. |
| [BLD23], [RBDLL21], Darwich et al. TCS 2023, Nagahama et al. IJNC 2022, Das–Goswami–Sau 2024/2025 (triangular grids) | grids, tori, triangular grids | various one-colour bounds | — | — | — | — | — | No: other graphs. |
| Sharma, Goswami, Sau, ICDCN 2025 (arXiv 2407.05678) | OBLOT/FSTA/FCOM/LUMI on graphs, full visibility, FSYNC/SSYNC | model comparison | no | — | — | — | — | No. |
| Sadhu, Mukhopadhyaya, *SN Computer Science* 2025, doi 10.1007/s42979-025-04331-4 | ring, oblivious, asynchronous, myopic, random deployment, a **target node** (from snippets only; full text not accessible) | target search, gathering at the target, exploration | ? | ? | ? | ASYNC | ? | **Not checked.** The target node is a landmark, so the model is different. An algorithm there would not contradict ours unless it works on an unmarked ring with `φ = 1`, which the snippets do not suggest. |

## 4. Verdict

**New, for every team of at least four robots. High confidence (about 85%).**

What is known, and how it compares:
1. For `k ≤ 3`, the perpetual SSYNC impossibility with one colour, from any start with or without
   towers, is a direct consequence of [OT]:
   * `k = 1`: [OT] §3.1 and [O24] Lemma 12;
   * `k = 2`: [OT] Theorem 12, `n ≥ 6`;
   * `k = 3`: [OT] Theorem 14 with its appendix, `n ≥ 9`. A one-colour algorithm is a
     two-colour algorithm that never uses `G`, and the configurations of Lemmas 25–29 are
     unsolvable by *every* algorithm.

   [OT] does not state this one-colour corollary (`proof/human-proof.md` §7).
2. For `k ≥ 4` the only candidate is [DLLP] Theorem 3.1, and it does not imply ours:
   * **Terminating only.** The whole §3.1 argument ends in Theorem 2.1, whose contradiction is
     with termination. A protocol that cycles through indistinguishable configurations while
     visiting every node is not excluded by it.
   * **Towerless starts, all of them.** Definition 2.1 requires the protocol to work from every
     towerless start. Lemmas 3.9 and 3.10 exclude rules by running the protocol from other
     towerless starts. So the theorem says nothing about an algorithm that designates a single
     start.
     * The difference matters: under FSYNC four one-colour robots from a start with a tower
       terminate (`RingStopFourOblivious.walker4Ring_solves`), against the five that [DLLP]
       Thm 3.2 needs from towerless starts;
     * and three one-colour robots from a tower start explore perpetually ([O25] with
       `f = 0`).
   * **A gap.** The proof of Theorem 2.1 replays actions at an indistinguishable configuration
     and claims a non-terminating execution. The replayed execution may terminate too
     (`proof/datta2013-local-notes.md`, kept from the removed `Papers/Datta2013Local.lean`, "Gaps and errors").
3. No later paper has a one-colour impossibility for rings with `φ = 1` under SSYNC or ASYNC.
   This holds for forward citations of [DLLP] and [OT] to 2026 and for the keyword searches.
   * The tables of [OT] (Table 1), [ONI23] (Table 1) and [O24] (Table 1) all list [DLLP] as
     the only one-colour entry, for terminating exploration.
   * The survey's variant `ring-async-perpetual` records the colour complexity as "unknown",
     and its open question (three oblivious robots, perpetual, SSYNC/ASYNC) is the case
     `k = 3`.
4. **Does it follow easily from known results? No.** None of the known techniques covers
   one-colour teams of arbitrary size whose start contains adjacent towers:
   * the territory lemma, [OT] Lemma 4, needs every tower isolated from the start;
   * the separation arguments, [OT] Theorems 12 and 15 and [O24] Theorem 14, are for at most
     three robots, or are inductions on crashes;
   * the fences, [BDDLL] and [BDL-Poleless], are on grids.

   Our potential `Om` is what lets adjacent towers, which may move by rule, be handled. It
   reduces to Lemma 4 when `Om = 0`.

**Corollary.** That one colour does not suffice for terminating exploration under ASYNC with
designated starts that may contain towers is new in that model. So the two-colour algorithms of
[OT] (Algorithm 4, four robots, terminating; Algorithm 3, three robots, perpetual) are
colour-optimal for every team size. Before, this was justified only by [DLLP], for towerless
starts and terminating exploration.

**Possible consequences for the survey** (not edited; for the coordinator):
* variant `ring-async-perpetual`: the colour optimality changes from `unknown` to tight, 2, for
  every team, on the family of all rings. The open question about three oblivious robots is
  answered, already by [OT] for `n ≥ 9`;
* variant `ring-async-stop`: the colour optimality note should cite this result for designated
  starts with towers. [DLLP] covers towerless starts only.

## 5. What I could not access

* **Sadhu and Mukhopadhyaya**, "Target Searching and Exploration on Ring by Myopic Robots",
  *SN Computer Science* 2025.
  * Springer returned a login or bot challenge; Crossref, OpenAlex and Semantic Scholar have no
    abstract.
  * From search snippets: anonymous, oblivious, asynchronous robots deployed at random on a ring
    with a target node.
  * It is the main residual risk, though a target node changes the model.
* **[DLLP15]** (IPDPSW 2015): only the abstract (HAL API). HAL blocked the full text. The
  abstract shows that it is about `φ = 2, 3` and terminating exploration.
* **[DLLP-SSS]** (SSS 2013 brief announcement, 4 pages): not read. By its title it covers
  `φ = 2, 3` only.
* **The journal version of [OT]** (Information and Computation 285, 2022): not read. The arXiv v1
  was used; its Table 1 matches the table that [ONI23] (IC 2023) reproduces.
* **Anissa Lamani's PhD thesis** (Université de Picardie Jules Verne, about 2011): not found in
  HAL or OpenAlex. It predates the arXiv version of [DLLP] (May 2012).
* **A journal version of [DLLP].** `proof/datta2013-local-notes.md`, kept from the removed `Papers/Datta2013Local.lean` says "the journal version is
  *Theoretical Computer Science* 561:47–68 (2014)". Crossref has no such record: a search of TCS
  (ISSN 0304-3975) for the authors and title found nothing. The survey's `references.json` also
  lists only ICDCS 2013. **This reference in the Lean file looks wrong and should be checked.**
* DBLP's search API did not respond; Google Scholar was not queried directly. Semantic Scholar,
  OpenAlex, Crossref, the HAL API and web search were used instead.

## 6. Closest prior statements, quoted

* [DLLP] (arXiv 1205.5003 v1), §2, Definition 2.1: "P is a deterministic (terminating)
  exploration protocol if and only if every computation c of P starting from any towerless
  configuration, the k robots collectively explore the ring, i.e., (i) c terminates in finite
  time, (ii) Every node is visited by at least one robot during c."
* [DLLP] §3.1, Theorem 3.1: "No deterministic exploration protocol exists in the
  semi-synchronous model (ATOM) for φ = 1, n > 1, and 1 ≤ k < n." Corollary 3.2: the same in
  CORDA (ASYNC).
* [DLLP] §2, Theorem 2.1: "If P is a deterministic exploration protocol, then for every pair of
  distinct configurations γi and γj in any execution c of P, γi and γj are distinguished." (The
  proof concludes by contradiction with termination.)
* [OT] (arXiv 1805.03965 v1), §4.1, Theorem 12: "In case of φ = 1 and k = 2, no algorithm solves
  perpetual exploration in the SSYNC model. This holds even if robots can use an infinite number
  of colors."
* [OT] §4.2, Theorem 14: "In case of φ = 1, k = 3, and Col = {G, W}, Algorithm 3 is universal
  with respect to perpetual exploration for n ≥ 9 in the SSYNC and ASYNC models." It is preceded
  by: "We can also show that other initial configurations are unsolvable for n ≥ 9 in the SSYNC
  model."
* [OT] appendix, Lemma 25: "Assume n ≥ 6. Let C be a configuration such that two or three
  robots with the same color stay at a single node. In this case, C is unsolvable in the SSYNC
  model."
* [OT] §3.1, Lemma 4 (territories): "Consider a configuration C such that no two nodes in Vr(C)
  are neighbors and, for every node v ∈ Vr(C), robots on v have the same color. If there exists a
  territory set T such that T is independent and every node in Vr(C) belongs to some territory in
  T, robots on v ∈ Vr(C) cannot go out of their territory in T after configuration C in the
  FSYNC, SSYNC, and ASYNC models."
* [OT] §1.2: "Note that robots with no light are equivalent to robots with a single color light."
  Table 1 has a single one-colour row with `φ = 1` under SSYNC and ASYNC: "[8] terminating SSYNC
  & ASYNC 1 1 impossible".
* [O25] Table I ("Crash-tolerant perpetual ring exploration in the FSYNC model"): "6f + 3 [robots]
  1 (optimal) [colors]". Its conclusion asks: "What changes if we assume weak instead of strong
  multiplicity detection?" It does not ask about SSYNC.
* Ilcinkas (2019), §3 ("Exploration with stop"): "When the visibility radius ρ is 1, even a limited amount of asynchrony
  renders the problem impossible to solve: there are no deterministic algorithms working in the
  Ssync model, for any number k < n of robots [Datta et al.]." This is in the context of
  terminating exploration from towerless starts (§2 of the chapter).

## References

* [DLLP] A. K. Datta, A. Lamani, L. L. Larmore, F. Petit. *Ring exploration by oblivious agents
  with local vision.* ICDCS 2013, pp. 347–356, doi 10.1109/ICDCS.2013.55; arXiv 1205.5003
  ("Ring Exploration with Oblivious Myopic Robots", 2012).
* [DLLP-SSS] Same authors. *Ring exploration by oblivious robots with vision limited to 2 or 3.*
  SSS 2013, LNCS 8255, pp. 363–366, doi 10.1007/978-3-319-03089-0_31.
* [DLLP15] Same authors. *Enabling ring exploration with myopic oblivious robots.* IPDPS
  Workshops 2015, pp. 490–499, doi 10.1109/IPDPSW.2015.137; HAL hal-01347444.
* [OT] F. Ooshita, S. Tixeuil. *Ring exploration with myopic luminous robots.* SSS 2018;
  Information and Computation 285:104702 (2022); arXiv 1805.03965.
* [ONI23] S. Nagahama, F. Ooshita, M. Inoue. *Ring exploration of myopic luminous robots with
  visibility more than one.* Information and Computation 292:105036 (2023).
* [O24] F. Ooshita, N. Kitamura, R. Eguchi, M. Inoue, H. Kakugawa, S. Kamei, M. Shibata, Y. Sudo.
  *Crash-tolerant perpetual exploration with myopic luminous robots on rings.* OPODIS 2024,
  LIPIcs 324, 12:1–12:16.
* [O25] F. Ooshita, H. Kakugawa, S. Kamei, M. Shibata. *Crash-tolerant perpetual exploration of
  myopic luminous robots with fewer colors on rings.* CANDAR Workshops 2025, pp. 166–172.
* [BDDLL] Q. Bramas, S. Devismes, A. Durand, P. Lafourcade, A. Lamani. *Optimal asynchronous
  perpetual finite grid exploration.* SSS 2024; TCS 1082:116072 (2026).
* [BDL-Poleless] Q. Bramas, P. Lafourcade, S. Devismes. *Infinite grid exploration with
  synchronous myopic robots without chirality* (FUN 2021, "Finding water on Poleless…"); DAM
  375:193–214 (2025).
* [BDL-IGE] Q. Bramas, S. Devismes, P. Lafourcade. *Infinite grid exploration by disoriented
  robots.* NETYS 2020.
* [BLD23] Q. Bramas, P. Lafourcade, S. Devismes. *Optimal exclusive perpetual grid exploration by
  luminous myopic opaque robots with common chirality.* TCS 977:114162 (2023).
* [RBDLL21] A. Rauch, Q. Bramas, S. Devismes, P. Lafourcade, A. Lamani. *Optimal exclusive
  perpetual grid exploration by luminous myopic robots without common chirality.* NETYS 2021.
* D. Ilcinkas. *Oblivious robots on graphs: exploration.* In *Distributed Computing by Mobile
  Entities*, LNCS 11340, pp. 218–233 (2019); HAL hal-02127691.
* A. K. Sadhu, S. Mukhopadhyaya. *Target searching and exploration on ring by myopic robots.* SN
  Computer Science (2025), doi 10.1007/s42979-025-04331-4 (not read).
