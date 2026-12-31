module

public import MobilityMatters.Formalization.Bound.GatheringGraphs.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.LearnCheck
public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.GroupMeet
public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.MergeAll
public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.LearnLemmas

@[expose] public section

/-!
# Polynomial-time Byzantine gathering with a strong team: [Bouchard2022Polynomial], Theorem 4.1

Hub task #7168. The file puts the proved pieces of *our repaired version of Algorithm GATHER* together and
proves the bound row of Theorem 4.1. No theorem here has a hypothesis.

**What is proved, in words.** There are numbers `c`, `d` and one family of programs such that, for every
bound `N`, every fault budget `f`, every connected port graph with at most `N` nodes and every team with at
least `5f^2 + 6f + 2` good agents (shared starts allowed, the team may be larger than `N`), the programs with
the advice `⌈log log N⌉` gather all good agents on one node, against at most `f` strongly Byzantine agents and
every wake-up of the adversary, in at most `c * (N + |l_min| + 1) ^ d` rounds after the first good agent wakes.
In the strict form, all good agents moreover declare for the first time in one common round, and stop.

**The program is not the printed algorithm.** Theorem 4.1 says "Algorithm GATHER solves ...". The program here
is `Design.gatherAlgo`, our repaired version of GATHER, so the row holds as a statement about the existence of an
algorithm with these bounds; it is not a proof that the printed algorithm is correct. The clauses that differ
and the reasons R1 to R5 are in `Design.lean`:
* R1: Theorem 3.1 (p. 19) is false as printed, by a hand counterexample (`f = 1`, oriented ring with 8 nodes),
  which is NOT FORMALISED. It does not refute Theorem 4.1.
* R2, R3, R4: the bound on the updates of a follower (p. 17), its way back (p. 11), and the choice of the
  follower in Claim 3 (p. 16).
* R5: the printed searcher (p. 9) and MERGE (p. 21) store the labels they read, so their register is unbounded
  in our model. Our program stores no foreign label above its own and has a different MERGE. This is a remark on
  the model, not an error of the paper.

**Deviations of the statement from the source** (D1 to D5 of `StrongTeamRows.lean`).

| Deviation | bound row and `bouchard41` | `bouchard41Strict` |
| --- | --- | --- |
| D1: the common declaration need not be the first one (weaker) | kept | repaired |
| D2: the programs know the port bound `D` and see the arrival ports (weaker) | kept | kept |
| D3: the register is bounded over all runs of the instance (stronger) | kept | kept |
| D4: label `0` admitted, at most `f` Byzantine agents instead of exactly `f` (stronger) | kept | kept |
| D5: "polynomial" is `c * (N + \|l_min\| + 1) ^ d`, `c`, `d` before `f`, `N` and the graph | kept | kept |

So the row keeps all five; the theorem `bouchard41Strict` of this file, from which the row follows, is without D1.

**Not vacuous.** The row itself asks for an admitted strong team, and `StrongTeamRows.lean` proves that there is
one for every `f` and every large `N` (`strongTeam_inhabited`), also with shared starts and with more agents than
nodes; a program that declares at once fails (`declare_fails_disp`).

## Status

Pages are those of `Bouchard2022Polynomial.pdf`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 3.5, 3.6, 4.1, 4.3, 4.4, 4.5, Theorem 3.2 and the rules of LEARN and CHECK-GATHERING, for our repaired GATHER (pp. 15-33) | `obligations` | PROVED, for the repaired program; assembled from #7154 to #7159 |
| Theorem 4.1, p. 34, with the simultaneous stop | `bouchard41Strict` | PROVED, by the repaired program; weaker than the source by D2 |
| Theorem 4.1, p. 34 | `bouchard41` | PROVED, by the repaired program; weaker than the source by D1 and D2 |
| Theorem 4.1, p. 34, the bound row | `obligation_Bouchard2022Polynomial_byzantine_2` | PROVED, by the repaired program; weaker than the source by D1 and D2 |
| Theorem 4.1 for the printed Algorithm GATHER | none | NOT FORMALISED |
| Theorems 3.1 (p. 19) and 3.2 (p. 21) as printed | none | NOT FORMALISED; 3.1 is false as printed (R1) |
| Theorem 5.1, p. 36, the lower bound on the advice | none | NOT STATED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.GatheringGraphs.StrongTeam.Row

open MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design

/-- **All obligations of our repaired GATHER hold**, without a hypothesis: the pieces of hub tasks #7154 to
#7159. -/
theorem obligations : Obligations where
  lemma41 := timeline_lemma41
  halfClock := timeline_halfClock
  registers := timeline_registers
  lemma35 := groupMeet_lemma35
  lemma36 := groupTowers_lemma36
  theorem32 := mergeAll_theorem32
  learnRule := LearnCheck.learnRule
  checkRule := LearnCheck.checkRule
  lemma43 := learnLemmas_lemma43 timeline_lemma41 timeline_halfClock timeline_registers groupMeet_lemma35
    groupTowers_lemma36 mergeAll_theorem32 LearnCheck.learnRule
  lemma44 := learnLemmas_lemma44 timeline_lemma41 timeline_halfClock timeline_registers groupMeet_lemma35
    groupTowers_lemma36 mergeAll_theorem32 LearnCheck.learnRule
  lemma45 := learnLemmas_lemma45 timeline_lemma41 timeline_halfClock timeline_registers groupMeet_lemma35
    groupTowers_lemma36 mergeAll_theorem32 LearnCheck.learnRule LearnCheck.checkRule

/-- **[Bouchard2022Polynomial], Theorem 4.1 (p. 34), with the simultaneous stop**: in every run the good agents
declare for the first time in one common round, on one node, and stop. The program is our repaired version of
GATHER, not the printed one. Weaker than the source by D2 only. -/
theorem bouchard41Strict : StrongTeamRows.bouchard41Strict :=
  bouchard41Strict_of_obligations obligations

/-- **[Bouchard2022Polynomial], Theorem 4.1 (p. 34)**, by our repaired version of GATHER. Weaker than the source
by D1 and D2. -/
theorem bouchard41 : StrongTeamRows.bouchard41 :=
  StrongTeamRows.bouchard41_of_strict bouchard41Strict

/-- **[Bouchard2022Polynomial], Theorem 4.1 (p. 34)**, at the bound row, by our repaired version of GATHER. The
step from `bouchard41` is `RowsByzantineTeam.bouchard2022_at_model_iff`, written out here because the file of that
equivalence imports the proofs of six other rows. -/
theorem obligation_Bouchard2022Polynomial_byzantine_2 :
    Claims.gathering_graphs.obligation_Bouchard2022Polynomial_byzantine_2_at_model :=
  let ⟨c, d, a, h, r⟩ := bouchard41
  ⟨c, d, a, congrFun h, r⟩

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.Row
