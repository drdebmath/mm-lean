module

public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Proved
public import MobilityMatters.Theorems.RingObliviousHand
public import MobilityMatters.Theorems.RingExclusiveLowerBounds
public import MobilityMatters.Papers.Lamani2010Ring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import MobilityMatters.Formalization.Claims.ObliviousExploration.Ring
public import MobilityMatters.Formalization.Claims.ObliviousExploration.RingExclusivePerpetual
public import MobilityMatters.Formalization.Claims.ObliviousExploration.RingSsync

@[expose] public section

/-!
# The obligations of the family `oblivious-exploration`

This file settles the obligations of the family `oblivious-exploration` over models of
its variants, and records what the library cannot settle.

## The three kinds of statement in this file

1. **The content of the lower bounds**, read in the models of the library
   (`MobilityMatters.Theorems.RingOblivious`, `MobilityMatters.Theorems.RingExclusiveLowerBounds`,
   and the paper files `MobilityMatters.Papers.Flocchini2013Ring`,
   `MobilityMatters.Papers.Lamani2010Ring`).
   These are the *impossibilities* themselves: no three oblivious robots explore a ring
   perpetually, no two oblivious robots explore a ring exclusively and perpetually from
   the evenly spaced start, and so on.  They do not depend on the generated models and
   they survive any change of them.

2. **The obligations discharged in a model of the library.**  The shape of the
   Framework's `Needs` asks that the algorithm fail in *every* instance; the theorems of
   the library say that it fails on the large rings, or from a given start.  The
   discharge is therefore **vacuous** whenever the model fixes the team, and the theorems
   are named `_vacuous` for that reason, exactly as in
   `MobilityMatters.Formalization.ObligationsRing`.

3. **The diagnosis of the generated models** recorded in `verify/survey/oblivious-exploration.md`
   (§2.1) concerned the models the assembler built before their redesign: the instance carried
   the number of robots of the team (so no algorithm met the goal in every instance) and a crash
   budget that the fault-free environment forbids (so the goal was met vacuously in the
   instances that allowed a crash).  The generated models
   (`MobilityMatters.Survey.ObliviousExploration.Models`) have since been redesigned, and several
   rows are now proved over them in other files (`GeneratedRing`, `GeneratedRingUpper`,
   `GeneratedGrid`, `DivisibilityExport`, `PeriodicBridge`); the table below names them.  The
   theorems of this file do not use the generated models.

## What is settled, and what is not

| obligation of the family | status | where |
|---|---|---|
| `obligation_Blin2010Exclusive_ring_exclusive_perpetual_0` (three agents suffice) | **PROVED over the generated model** `ring-exclusive-perpetual`: the existence claim `ClaimTOn M (10 ≤ n ∧ ¬ 3 ∣ n) (atMost 3) …`, met by the corrected Bérard program `Variants.ObliviousExploration.CorrectedThree.program` (Blin's published rule RC5 is not correct under ASYNC) | `MobilityMatters.Survey.ObliviousExploration.GeneratedRingUpper.blin_generated` (via `blin_claimOn`). The theorem `MobilityMatters.Formalization.ObligationsRing.myopic_blin_claim_negated` (legacy alias `blin_claim_refuted`) is a negation in the myopic (one-hop) reading, not a refutation of this row |
| `obligation_Berard2016Formal_ring_exclusive_perpetual_1` (three agents suffice) | **PROVED over the generated model** `ring-exclusive-perpetual`, by the corrected full-visibility program `Variants.ObliviousExploration.CorrectedThree.program` | `MobilityMatters.Survey.ObliviousExploration.GeneratedRingUpper.berard_generated` (via `berard_claimOn`). The theorem `MobilityMatters.Formalization.Proved.myopic_berard_claim_negated` (legacy alias `no_three_oblivious_explore_a_ring`) is a negation in the myopic (one-hop) reading, not a refutation of this row |
| `obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0` (at least three agents; uniform `QuestionOn` since the audit of 24 Oct) | **PROVED over the generated model**, not vacuously; also proved, vacuously, in the model of this file | `GeneratedRing.lb_blin_exclusive`; `lb_agents_ring_exclusive_perpetual_vacuous` below |
| `obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1` (three agents do not suffice on the small rings; uniform `QuestionOn` since 24 Oct; kept IDENTICAL by hub task 99) | **PROVED (uniform consequence only)** over the generated model, not vacuously: no three-robot program explores every admitted ring of fewer than 10 nodes, witness n = 9 (`GeneratedRing.blin_small_inhabited`); also proved, vacuously, in the `k ∣ n` sub-family in the model of this file. **STATED ONLY**: [Blin2010Exclusive] Theorem 1 per ring size (report inria-00464206, printed p.16), the final conjunct of the accepted preview of hub task 59 (`Previews/ObliviousExploration/RingSizeClasses.lean`, n = 4..9 in the generated domain). In the contributor's reading (hub task 99, not independently re-checked) the report argues n = 4, 5, omits n = 7, 8, and cites Lemma 13 for n = 6 | `GeneratedRing.lb_blin_exclusive_small`; `lb_agents_ring_exclusive_perpetual_small_vacuous` below |
| `obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2` (periodic exclusive impossibility) | **PROVED over the generated model** | `PeriodicBridge.obligation_periodic_exclusive` |
| `obligation_lb_Lamani2010Ring_ring_1`, `obligation_lb_Lamani2010Ring_ring_ssync_1` (at least five agents; uniform `QuestionOn` since 24 Oct) | **PROVED over the generated models** `ring`, `ring-ssync` (uniform reading, by Lemma 2.1 of [Flocchini2013Ring] on the 12-node ring; weaker than [Lamani2010Ring] Lemma 1 / [Devismes2013Probabilistic] Cor. 2; per-n content in `obligation_optimal_agents_ring`); also proved on the sub-family `SixFamily` (`n ≥ 12`, `6 ∣ n`) in the paper's model, not vacuous | `GeneratedRing.lb_lamani_ring`, `GeneratedRing.lb_lamani_ring_ssync`; `lb_agents_ring_lamani_sixFamily`, `lb_agents_ring_ssync_lamani_sixFamily` below |
| `obligation_lb_Devismes2013Probabilistic_ring_0`, `obligation_lb_Devismes2013Probabilistic_ring_ssync_0` (at least four agents, deterministic case) | **PROVED over the generated models** `ring`, `ring-ssync` (uniform reading, by Lemma 2.1 of [Flocchini2013Ring] on the 12-node ring; weaker than [Lamani2010Ring] Lemma 1 / [Devismes2013Probabilistic] Cor. 2; per-n content in `obligation_optimal_agents_ring`); also proved on `SixFamily` in the paper's model | `GeneratedRing.lb_devismes_ring`, `GeneratedRing.lb_devismes_ring_ssync`; `lb_agents_ring_devismes_sixFamily`, `lb_agents_ring_ssync_devismes_sixFamily` below |
| `obligation_lb_Flocchini2013Ring_ring_2`, `obligation_lb_Flocchini2013Ring_ring_ssync_2` (`k ∣ n` impossibility) | **PROVED over the generated models** `ring`, `ring-ssync` | `DivisibilityExport.obligation_ring`, `DivisibilityExport.obligation_ring_ssync` |
| `obligation_lb_Flocchini2013Ring_ring_3`, `obligation_lb_Flocchini2013Ring_ring_ssync_3` (`Ω(log n)` agents for infinitely many `n`; `NeedsOmegaOften` since 24 Oct) | **PROVED over the generated models** `ring`, `ring-ssync`; also proved on the sub-family `LcmFamily` (`n = lcm(1..m)`), constant `8`, in the paper's model, not vacuous | `GeneratedRing.lb_flocchini_ring`, `GeneratedRing.lb_flocchini_ring_ssync`; `lb_agents_ring_flocchini_lcmFamily`, `lb_agents_ring_ssync_flocchini_lcmFamily` below |
| `obligation_lb_Devismes2012Grid_grid_0` (at least three agents on grids) | **PROVED over the generated model** `grid` | `GeneratedGrid.lb_devismes_grid` |
| `obligation_lb_Lamani2010Ring_ring_4` (`Ω(n)` moves), `obligation_optimal_time_ring` | **NOT STATED** since hub task 297 (no move measure); their old shapes, written out, are false over the generated model `ring` (shape diagnostics, not results about the source) | `GeneratedRingUpper.lamani_time_shape_diagnostic`, `GeneratedRingUpper.optimal_time_shape_diagnostic` |
| the upper bounds of `ring` and `ring-ssync` (`obligation_Flocchini2013Ring_ring_0`, `obligation_Lamani2010Ring_ring_1`, `obligation_Lamani2010Ring_ring_ssync_0`) | `ring`: **STATED ONLY**, restated by hub task 297 (`obligation_Flocchini2013Ring_ring_0` per (n, k) with `TeamSolvesAt`; `obligation_Lamani2010Ring_ring_1` as `ClaimTOn` on the rings of size coprime with 5); both over `model_ring`, which is stronger than the sources (robots know `n`, exact-count multiplicity, atomic ASYNC): a proof would hold in a stronger model; `ring-ssync`: **STATED ONLY**, restated by hub task 99 (`obligation_Lamani2010Ring_ring_ssync_0` as `ClaimTOn` on the rings of odd size > 7, `atMost 4`: [Lamani2010Ring] Appendix A pp.14-15 and Lemmas 13-14 pp.22-23, Exploration-odd under ATOM from every tower-free start; with the PROVED Devismes row (k ≤ 3 fails) `atMost 4` is equivalent to exactly four robots here). The old reading over every ring is refuted in the generated model by `GeneratedRing.lb_lamani_ring_ssync` (row 10, which implies its negation; witness n = 12); the source's reason is its Lemma 1 (p.4, four robots fail on even rings). Exploration-odd's correctness is not formalised. The six-node witnesses `GeneratedRing.ring_met`, `GeneratedRing.ring_ssync_met` only show that the generated models are not vacuous, and prove no row | — |
| `obligation_DAngelo2015Unified_ring_exclusive_perpetual_2`, the grid upper bound `obligation_Devismes2012Grid_grid_0`, and the rows of `ring-randomized-ssync` (no generated model) | **not settled** | — |
| the other optimality claims (`obligation_optimal_agents_grid`, `obligation_optimal_agents_ring_randomized_ssync`) | **not settled**: their upper halves are not settled | — |
| the open questions | **not settled**: the library has no algorithm for the goals of the family | — |

Names without a namespace prefix in the third column are in
`MobilityMatters.Survey.ObliviousExploration`.  The lower bounds proved in this file are read
in `paperRingModel`, the model of `Papers/Flocchini2013Ring.lean` (full view with
multiplicities `0`/`1`/`2`, start chosen by the adversary, synchronous executions), and not in
the generated model of the variant; the reasons are in the status file
(`verify/survey/oblivious-exploration.md`, §1.2).
-/

namespace MobilityMatters.Survey.ObliviousExploration.Proofs

open MobilityMatters.Formalization

/-! ## The content: the impossibilities of the library, read for this family -/

/-- **Three myopic oblivious robots cannot explore a ring perpetually under SSYNC.**
A specialization of the canonical hand theorem (`RingOblivious.Hand.no_perpetual_exploration`)
to `n ≥ 10`, not an independent result. The one-hop model is not the full-visibility
exclusive-perpetual source model. A stronger exclusive goal does not bridge that capability
difference; this wrapper does not refute Blin or Bérard. -/
theorem no_three_oblivious_explore :
    ∀ alg : MobilityMatters.Theorems.RingOblivious.Algo,
      ∀ n : {m : ℕ // 10 ≤ m}, ∀ c₀ : MobilityMatters.Theorems.RingOblivious.Config n.1,
        ¬ ∀ e : MobilityMatters.Theorems.RingOblivious.Execution alg c₀,
            MobilityMatters.Theorems.RingOblivious.ExploresPerpetually e := by
  intro alg n c₀ hsol
  obtain ⟨e, hnot⟩ := MobilityMatters.Theorems.RingOblivious.Hand.no_perpetual_exploration
    (by have := n.2; omega) alg c₀
  exact hnot (hsol e)

/-- **Two oblivious robots cannot explore a ring exclusively and perpetually from the
evenly spaced start of an even ring.**

This is the theorem of the library
(`MobilityMatters.Theorems.RingExclusiveLowerBounds.no_perpetual_exploration_evenlySpaced`),
which is the survey's own lower bound for the variant "Rings, ASYNC, exclusive perpetual"
-- Lemma 1 of [Ilcinkas2019Exploration], adapted to the goal of this family ("every robot
visits every node"): if `k ∣ n` and `k < n`, then `k` robots fail.  The case `k = 2` is
the one of the two-robot lower bound of [Blin2010Exclusive]. -/
theorem no_two_oblivious_explore_exclusive (n : ℕ) (hn : 4 ≤ n) (he : Even n)
    (A : MobilityMatters.Theorems.RingExclusiveLowerBounds.Algo 2) :
    ∃ e : MobilityMatters.Theorems.RingExclusiveLowerBounds.Execution (hk := by omega) A
        (MobilityMatters.Theorems.RingExclusiveLowerBounds.evenlySpaced n 2 (by omega) (n / 2)
          (Nat.mul_div_cancel' (Even.two_dvd he))),
      ¬ MobilityMatters.Theorems.RingExclusiveLowerBounds.ExclusivePerpetualExploration e := by
  obtain ⟨e, hnot⟩ :=
    MobilityMatters.Theorems.RingExclusiveLowerBounds.no_perpetual_exploration_evenlySpaced
      (k := 2) (by omega) (by omega) (Even.two_dvd he) (by omega) A
  exact ⟨e, hnot⟩

/-- **Three oblivious robots cannot explore a ring exclusively and perpetually from the
evenly spaced start of a ring whose size is a multiple of three.**

This is the theorem of the library
(`MobilityMatters.Theorems.RingExclusiveLowerBounds.no_perpetual_exploration_evenlySpaced`)
in the case `k = 3`: it is the `k ∣ n` case of the survey's lower bound for the variant
"Rings, ASYNC, exclusive perpetual" -- the case of the rings of six and nine nodes that
the survey's precondition refers to the `k ∣ n` lemma. -/
theorem no_three_oblivious_explore_exclusive (n : ℕ) (hn : 6 ≤ n) (hdiv : 3 ∣ n)
    (A : MobilityMatters.Theorems.RingExclusiveLowerBounds.Algo 3) :
    ∃ e : MobilityMatters.Theorems.RingExclusiveLowerBounds.Execution (hk := by omega) A
        (MobilityMatters.Theorems.RingExclusiveLowerBounds.evenlySpaced n 3 (by omega) (n / 3)
          (Nat.mul_div_cancel' hdiv)),
      ¬ MobilityMatters.Theorems.RingExclusiveLowerBounds.ExclusivePerpetualExploration e := by
  obtain ⟨e, hnot⟩ :=
    MobilityMatters.Theorems.RingExclusiveLowerBounds.no_perpetual_exploration_evenlySpaced
      (k := 3) (by omega) (by omega) hdiv (by omega) A
  exact ⟨e, hnot⟩

/-! ## The model of the variant "Rings, ASYNC, exclusive perpetual" -/

/-- **The model of the variant "Rings, ASYNC, exclusive perpetual" of this family, over
the executions of `MobilityMatters.Theorems.RingExclusiveLowerBounds`, with two
robots, on an even ring of at least four nodes, from the evenly spaced start.**

The goal is the survey's: every robot visits every node for ever, no two robots are ever
on the same node and no two cross one edge in opposite directions
(`ExclusivePerpetualExploration`).  The measures are the survey's: the team is two
robots, they have no lights (one colour), no memory and no bound on the time.

**Why this model, and not the generated one.**  The generated model of this variant is
`MobilityMatters.Survey.ObliviousExploration.Models.model_ring_exclusive_perpetual`; its
executions are the ones of the Look-Compute-Move engine of `Common/Round.lean`, not the
ones of `MobilityMatters.Theorems.RingExclusiveLowerBounds` on which the theorem of the
library is stated, and its instances are the rings with a starting configuration, not the
evenly spaced starts.  The model above is the one of the library, read as a model of the
variant. -/
def exclusivePerpetualModel : Model where
  assumptions := Claims.oblivious_exploration.assumptions_ring_exclusive_perpetual
  World := {m : ℕ // 4 ≤ m ∧ Even m}
  Algo := MobilityMatters.Theorems.RingExclusiveLowerBounds.Algo 2
  goal A w := ∀ e : MobilityMatters.Theorems.RingExclusiveLowerBounds.Execution (hk := by omega) A
      (MobilityMatters.Theorems.RingExclusiveLowerBounds.evenlySpaced w.1 2 (by omega) (w.1 / 2)
        (Nat.mul_div_cancel' (Even.two_dvd w.2.2))),
      MobilityMatters.Theorems.RingExclusiveLowerBounds.ExclusivePerpetualExploration e
  Solves A w := ∀ e : MobilityMatters.Theorems.RingExclusiveLowerBounds.Execution (hk := by omega) A
      (MobilityMatters.Theorems.RingExclusiveLowerBounds.evenlySpaced w.1 2 (by omega) (w.1 / 2)
        (Nat.mul_div_cancel' (Even.two_dvd w.2.2))),
      MobilityMatters.Theorems.RingExclusiveLowerBounds.ExclusivePerpetualExploration e
  team _ := 2
  size w := w.1
  edges w := w.1
  degree _ := 2
  agents _ := 2
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-- **The assumptions of the model `exclusivePerpetualModel`**: the survey's, for the
variant "Rings, ASYNC, exclusive perpetual". -/
theorem exclusivePerpetualModel_assumptions :
    exclusivePerpetualModel.assumptions =
      Claims.oblivious_exploration.assumptions_ring_exclusive_perpetual := rfl

/-- **No algorithm of the model `exclusivePerpetualModel` explores the ring exclusively
and perpetually.**  This is the theorem of the library, read in the model. -/
theorem no_exclusive_perpetual_algorithm_solves (alg : exclusivePerpetualModel.Algo)
    (w : exclusivePerpetualModel.World) : ¬ exclusivePerpetualModel.Solves alg w := by
  intro hsol
  obtain ⟨e, hnot⟩ := no_two_oblivious_explore_exclusive w.1 w.2.1 w.2.2 alg
  exact hnot (hsol e)

/-- **The survey's lower bound on the number of agents, for the variant "Rings, ASYNC,
exclusive perpetual": at least three — discharged VACUOUSLY.**

The obligation is the uniform one since the audit of 24 Oct (`QuestionOn`): no algorithm
that uses at most two agents meets the goal in every instance it admits.

**The discharge is vacuous**, and the theorem is named `_vacuous` for that reason: the
model `exclusivePerpetualModel` fixes the team at two robots, so the case of a smaller
team is empty in it, and no algorithm of the model meets the goal in any instance.

**Fidelity.**  The *content* of the bound is not empty: it is the theorem
`no_two_oblivious_explore_exclusive` above -- two oblivious robots cannot explore a ring
exclusively and perpetually from the evenly spaced start of an even ring -- which is the
survey's own lower bound (Lemma 1 of [Ilcinkas2019Exploration], the case `k = 2` of
[Blin2010Exclusive]).  Before the audit of 24 Oct the generated obligation had the shape of
the Framework's `Needs`, which asks the algorithm to fail in *every* instance, the small
rings and the other starts included, while the library's theorem says only that it fails
from the evenly spaced start of the even rings; the uniform obligation asks only for the
latter. -/
theorem lb_agents_ring_exclusive_perpetual_vacuous :
    Claims.oblivious_exploration.obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0
      exclusivePerpetualModel rfl :=
  QuestionOn.of_never_solves no_exclusive_perpetual_algorithm_solves

/-- **The model of the variant "Rings, ASYNC, exclusive perpetual" of this family, over
the executions of `MobilityMatters.Theorems.RingExclusiveLowerBounds`, with three
robots, on a ring of at least six nodes whose size is a multiple of three, from the
evenly spaced start.** -/
def exclusivePerpetualThreeModel : Model where
  assumptions := Claims.oblivious_exploration.assumptions_ring_exclusive_perpetual
  World := {m : ℕ // 6 ≤ m ∧ 3 ∣ m}
  Algo := MobilityMatters.Theorems.RingExclusiveLowerBounds.Algo 3
  goal A w := ∀ e : MobilityMatters.Theorems.RingExclusiveLowerBounds.Execution (hk := by omega) A
      (MobilityMatters.Theorems.RingExclusiveLowerBounds.evenlySpaced w.1 3 (by omega) (w.1 / 3)
        (Nat.mul_div_cancel' w.2.2)),
      MobilityMatters.Theorems.RingExclusiveLowerBounds.ExclusivePerpetualExploration e
  Solves A w := ∀ e : MobilityMatters.Theorems.RingExclusiveLowerBounds.Execution (hk := by omega) A
      (MobilityMatters.Theorems.RingExclusiveLowerBounds.evenlySpaced w.1 3 (by omega) (w.1 / 3)
        (Nat.mul_div_cancel' w.2.2)),
      MobilityMatters.Theorems.RingExclusiveLowerBounds.ExclusivePerpetualExploration e
  team _ := 3
  size w := w.1
  edges w := w.1
  degree _ := 2
  agents _ := 3
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-- **The assumptions of the model `exclusivePerpetualThreeModel`**: the survey's, for
the variant "Rings, ASYNC, exclusive perpetual". -/
theorem exclusivePerpetualThreeModel_assumptions :
    exclusivePerpetualThreeModel.assumptions =
      Claims.oblivious_exploration.assumptions_ring_exclusive_perpetual := rfl

/-- **No algorithm of the model `exclusivePerpetualThreeModel` explores the ring
exclusively and perpetually.**  This is the theorem of the library, read in the model. -/
theorem no_exclusive_perpetual_three_algorithm_solves (alg : exclusivePerpetualThreeModel.Algo)
    (w : exclusivePerpetualThreeModel.World) :
    ¬ exclusivePerpetualThreeModel.Solves alg w := by
  intro hsol
  obtain ⟨e, hnot⟩ := no_three_oblivious_explore_exclusive w.1 w.2.1 w.2.2 alg
  exact hnot (hsol e)

/-- **The survey's lower bound on the number of agents, for the variant "Rings, ASYNC,
exclusive perpetual", on the small rings: three agents do not suffice — discharged
VACUOUSLY, in the `k ∣ n` sub-family.**

The obligation is the uniform one since the audit of 24 Oct (`QuestionOn` on the rings of
fewer than ten nodes, with three agents): no algorithm with three agents meets the goal in
every instance of fewer than ten nodes that it admits.

**The discharge is vacuous**, and the theorem is named `_vacuous` for that reason: the
model `exclusivePerpetualThreeModel` fixes the team at three robots, and no algorithm of
the model meets the goal in any instance.

**Fidelity.**  The model restricts the instances to the rings whose size is a multiple of
three -- the case of the survey's own precondition that refers to the `k ∣ n` lemma --
and the *content* of the bound is the theorem `no_three_oblivious_explore_exclusive`
above.  The rings of four, five, seven and eight nodes are **not** covered by the
library (the uniform obligation does not need them: it asks for one defeating instance of the
class). -/
theorem lb_agents_ring_exclusive_perpetual_small_vacuous :
    Claims.oblivious_exploration.obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1
      exclusivePerpetualThreeModel rfl :=
  QuestionOn.of_never_solves no_exclusive_perpetual_three_algorithm_solves


/-! ## The papers [Flocchini2013Ring] and [Lamani2010Ring], read for the variants `ring` and `ring-ssync`

The lower bounds below are the theorems of `MobilityMatters.Papers.Flocchini2013Ring`
(Lemma 2.1, Theorem 4.1 part 2) and `MobilityMatters.Papers.Lamani2010Ring` (Lemma 1), read
in a model of the variant built on the **paper's** model (`paperRingModel`), and **not** in
the generated model `Models.model_ring`: since S5 the two agree on the start policy (the
adversary's tower-free start), but they disagree on the view and the executions, and the generated obligation over every ring is stronger than the survey's
claim (see `verify/survey/oblivious-exploration.md`, rows 4, 5, 10, 11).  The instances are
restricted to the sub-family named by the survey's precondition. -/

section PaperRing

open MobilityMatters.Papers.Flocchini2013Ring Finset

section Hole
variable {n : ℕ}

/-- A positive number below `n` is not `0` in `ZMod n`. -/
lemma natCast_ne_zero_of_lt {a : ℕ} (ha0 : 0 < a) (han : a < n) : ((a : ℕ) : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd ha0 h) (by omega)

/-- `1 ≠ 0` on a ring of at least two nodes. -/
lemma one_ne_zero' (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  have := natCast_ne_zero_of_lt (n := n) (a := 1) (by omega) (by omega)
  simpa using this

/-- `2 ≠ 0` on a ring of at least three nodes. -/
lemma two_ne_zero' (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  have := natCast_ne_zero_of_lt (n := n) (a := 2) (by omega) (by omega)
  simpa using this

/-- **The hole algorithm** (not in the paper; a non-degeneracy witness): a robot whose
neighbour on one side is empty, with a single robot two nodes away on that side, and whose
neighbour on the other side holds a single robot, moves into the empty node.  With `n - 1`
robots and one hole, the two robots next to the hole move into it and form a tower; every
robot then stays. -/
def holeAlgo (n : ℕ) : Algo n where
  dec a b := if b 1 = 0 ∧ b 2 = 1 ∧ a 1 = 1 then .snd
    else if a 1 = 0 ∧ a 2 = 1 ∧ b 1 = 1 then .fst else .stay
  consistent a b _ := by
    by_cases h1 : b 1 = 0 ∧ b 2 = 1 ∧ a 1 = 1
    · simp [h1, Dec.swap]
    · by_cases h2 : a 1 = 0 ∧ a 2 = 1 ∧ b 1 = 1
      · simp [h2, Dec.swap]
      · simp [h1, h2, Dec.swap]

/-- `n - 1` robots on distinct nodes of an `n`-node ring leave exactly one node empty. -/
lemma exists_hole' [NeZero n] (hn2 : 2 ≤ n) (c : Config n (n - 1)) (hc : Function.Injective c) :
    ∃ h, (∀ i, c i ≠ h) ∧ ∀ y, y ≠ h → ∃ i, c i = y := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have himg : (univ.image c).card = n - 1 := by rw [card_image_of_injective _ hc]; simp
  obtain ⟨h, hh⟩ : ∃ h, h ∉ univ.image c := by
    by_contra H
    push Not at H
    have := congrArg card (eq_univ_of_forall H)
    rw [himg, card_univ, ZMod.card] at this
    omega
  refine ⟨h, fun i hi => hh (mem_image.mpr ⟨i, mem_univ _, hi⟩), ?_⟩
  intro y hy
  by_contra hne
  push Not at hne
  have hsub : univ.image c ⊆ (univ.erase h).erase y := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨hne i, fun e => hh (by rw [← e]; exact mem_image_of_mem c (mem_univ i))⟩
  have := card_le_card hsub
  rw [himg, card_erase_of_mem (by simp [hy]), card_erase_of_mem (mem_univ _), card_univ,
    ZMod.card] at this
  omega

/-- The multiplicities of a placement with one hole. -/
lemma mult_hole' {k : ℕ} {c : Config n k} (hc : Function.Injective c) {h : ZMod n}
    (hh : ∀ i, c i ≠ h) (hall : ∀ y, y ≠ h → ∃ i, c i = y) (y : ZMod n) :
    mult c y = if y = h then 0 else 1 := by
  unfold mult
  split_ifs with hy
  · subst hy; rw [cnt_eq_zero hh]; rfl
  · obtain ⟨i, hi⟩ := hall y hy
    have h1 := cnt_le_one hc y
    have h2 := cnt_pos hi
    have : cnt c y = 1 := by omega
    rw [this]; rfl

/-- The first two entries of the readings. -/
lemma readF_one {k : ℕ} (c : Config n k) (x : ZMod n) : readF c x 1 = mult c (x + 1) := by simp [readF]
/-- The second entry of the forward reading at `x` is the multiplicity of the node `x + 2`.
Used in `hole_step` and `holeAlgo_explores` to unfold the hole algorithm's guards. -/
lemma readF_two {k : ℕ} (c : Config n k) (x : ZMod n) : readF c x 2 = mult c (x + 2) := by simp [readF]
/-- The first entry of the backward reading at `x` is the multiplicity of the node `x - 1`.
Used in `hole_step` and `holeAlgo_explores`. -/
lemma readB_one {k : ℕ} (c : Config n k) (x : ZMod n) : readB c x 1 = mult c (x - 1) := by simp [readB]
/-- The second entry of the backward reading at `x` is the multiplicity of the node `x - 2`.
Used in `hole_step` and `holeAlgo_explores`. -/
lemma readB_two {k : ℕ} (c : Config n k) (x : ZMod n) : readB c x 2 = mult c (x - 2) := by simp [readB]

/-- First round: the two robots next to the hole move into it; the others stay. -/
lemma hole_step (hn : 4 ≤ n) {c : Config n (n - 1)} (hc : Function.Injective c) {h : ZMod n}
    (hh : ∀ i, c i ≠ h) (hall : ∀ y, y ≠ h → ∃ i, c i = y) (i : Fin (n - 1)) (d : ZMod n) :
    moveOf (holeAlgo n) c i d = if c i = h + 1 ∨ c i = h - 1 then h else c i := by
  have hm := mult_hole' hc hh hall
  have h1 := one_ne_zero' (n := n) (by omega)
  have h2 := two_ne_zero' (n := n) (by omega)
  unfold moveOf decOf
  by_cases hp1 : c i = h + 1
  · have e1 : c i + 1 ≠ h := by rw [hp1]; intro H; exact h2 (by linear_combination H)
    have e2 : c i - 1 = h := by rw [hp1]; ring
    have e3 : c i - 2 ≠ h := by rw [hp1]; intro H; exact h1 (by linear_combination -H)
    have hd : (holeAlgo n).dec (readF c (c i)) (readB c (c i)) = .snd := by
      simp only [holeAlgo, readF_one, readF_two, readB_one, readB_two, hm, ite_eq_right e1,
        ite_eq_left e2, ite_eq_right e3]; simp
    have hne : readF c (c i) ≠ readB c (c i) := by
      intro e; have := congrFun e 1
      rw [readF_one, readB_one, hm, hm, ite_eq_right e1, ite_eq_left e2] at this
      exact one_ne_zero this
    simp only [hd, hne, ite_false, ite_eq_left (Or.inl hp1 : c i = h + 1 ∨ c i = h - 1)]
    exact e2
  · by_cases hp2 : c i = h - 1
    · have e1 : c i + 1 = h := by rw [hp2]; ring
      have e2 : c i + 2 ≠ h := by rw [hp2]; intro H; exact h1 (by linear_combination H)
      have e3 : c i - 1 ≠ h := by rw [hp2]; intro H; exact h2 (by linear_combination -H)
      have hd : (holeAlgo n).dec (readF c (c i)) (readB c (c i)) = .fst := by
        simp only [holeAlgo, readF_one, readF_two, readB_one, readB_two, hm, ite_eq_left e1,
          ite_eq_right e2, ite_eq_right e3]; simp
      have hne : readF c (c i) ≠ readB c (c i) := by
        intro e; have := congrFun e 1
        rw [readF_one, readB_one, hm, hm, ite_eq_left e1, ite_eq_right e3] at this
        exact zero_ne_one this
      simp only [hd, hne, ite_false, ite_eq_left (Or.inr hp2 : c i = h + 1 ∨ c i = h - 1)]
      exact e1
    · have e1 : c i + 1 ≠ h := by intro H; exact hp2 (by linear_combination H)
      have e3 : c i - 1 ≠ h := by intro H; exact hp1 (by linear_combination H)
      have hd : (holeAlgo n).dec (readF c (c i)) (readB c (c i)) = .stay := by
        simp only [holeAlgo, readF_one, readB_one, hm, ite_eq_right e1, ite_eq_right e3]; simp
      have hno : ¬ (c i = h + 1 ∨ c i = h - 1) := by tauto
      simp only [hd, ite_eq_right hno]

/-- The hole algorithm: `n - 1` robots explore the `n`-node ring and stop, from every
placement without towers, against every synchronous adversary. -/
theorem holeAlgo_explores (hn : 4 ≤ n) (e : FsyncExec (holeAlgo n) (n - 1))
    (he : Function.Injective (e.pos 0)) : Explores e := by
  have : NeZero n := ⟨by omega⟩
  have h1 := one_ne_zero' (n := n) (by omega)
  have h2 := two_ne_zero' (n := n) (by omega)
  obtain ⟨h, hh, hall⟩ := exists_hole' (by omega) (e.pos 0) he
  have hs : ∀ i, e.pos 1 i = if e.pos 0 i = h + 1 ∨ e.pos 0 i = h - 1 then h else e.pos 0 i :=
    fun i => by rw [e.step]; exact hole_step hn he hh hall i _
  have hpm : h + 1 ≠ h - 1 := by intro H; exact h2 (by linear_combination H)
  have hp : h + 1 ≠ h := by intro H; exact h1 (by linear_combination H)
  have hmn : h - 1 ≠ h := by intro H; exact h1 (by linear_combination -H)
  obtain ⟨i₁, hi₁⟩ := hall (h + 1) hp
  obtain ⟨i₂, hi₂⟩ := hall (h - 1) hmn
  -- the multiplicities after the first round
  have hempty : ∀ z, (z = h + 1 ∨ z = h - 1) → mult (e.pos 1) z = 0 := by
    intro z hz
    unfold mult
    rw [cnt_eq_zero]; · rfl
    intro j hj
    rw [hs j] at hj
    split_ifs at hj with hc
    · rcases hz with rfl | rfl
      · exact hp hj.symm
      · exact hmn hj.symm
    · exact hc (hj ▸ hz)
  have htower : mult (e.pos 1) h = 2 := by
    classical
    have hne : i₁ ≠ i₂ := by intro H; apply hpm; rw [← hi₁, ← hi₂, H]
    have hsub : ({i₁, i₂} : Finset (Fin (n - 1))) ⊆ univ.filter fun j => e.pos 1 j = h := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      simp only [mem_filter, mem_univ, true_and, hs j]
      rcases hj with rfl | rfl
      · rw [ite_eq_left (Or.inl hi₁)]
      · rw [ite_eq_left (Or.inr hi₂)]
    have := card_le_card hsub
    rw [card_pair hne] at this
    unfold mult cnt
    omega
  have hzero : ∀ z, mult (e.pos 1) z = 0 → z = h + 1 ∨ z = h - 1 := by
    intro z hz
    by_contra hno
    by_cases hzh : z = h
    · rw [hzh, htower] at hz; omega
    obtain ⟨j, hj⟩ := hall z hzh
    have : e.pos 1 j = z := by
      rw [hs j, ite_eq_right (by rw [hj]; exact hno)]; exact hj
    have := cnt_pos this
    unfold mult at hz
    omega
  refine ⟨fun x => ?_, 1, fun i => ?_⟩
  · by_cases hx : x = h
    · refine ⟨1, i₁, ?_⟩
      rw [hs, ite_eq_left (Or.inl hi₁), hx]
    · obtain ⟨j, hj⟩ := hall x hx
      exact ⟨0, j, hj⟩
  · unfold decOf
    by_cases hc : e.pos 0 i = h + 1 ∨ e.pos 0 i = h - 1
    · have hq : e.pos 1 i = h := by rw [hs, ite_eq_left hc]
      have ha : readF (e.pos 1) (e.pos 1 i) 1 = 0 := by
        rw [readF_one, hq]; exact hempty _ (Or.inl rfl)
      have hb : readB (e.pos 1) (e.pos 1 i) 1 = 0 := by
        rw [readB_one, hq]; exact hempty _ (Or.inr rfl)
      simp [holeAlgo, ha, hb]
    · have hq : e.pos 1 i = e.pos 0 i := by rw [hs, ite_eq_right hc]
      set q := e.pos 1 i with hqdef
      have hqh : q ≠ h := by rw [hq]; exact hh i
      have c1 : ¬ (readB (e.pos 1) q 1 = 0 ∧ readB (e.pos 1) q 2 = 1 ∧
          readF (e.pos 1) q 1 = 1) := by
        rintro ⟨hb1, hb2, -⟩
        rw [readB_one] at hb1
        rcases hzero _ hb1 with H | H
        · have : q - 2 = h := by linear_combination H
          rw [readB_two, this, htower] at hb2; omega
        · exact hqh (by linear_combination H)
      have c2 : ¬ (readF (e.pos 1) q 1 = 0 ∧ readF (e.pos 1) q 2 = 1 ∧
          readB (e.pos 1) q 1 = 1) := by
        rintro ⟨ha1, ha2, -⟩
        rw [readF_one] at ha1
        rcases hzero _ ha1 with H | H
        · exact hqh (by linear_combination H)
        · have : q + 2 = h := by linear_combination H
          rw [readF_two, this, htower] at ha2; omega
      simp only [holeAlgo, ite_eq_right c1, ite_eq_right c2]

end Hole

/-! ### The model of the papers, read as a model of the variants `ring` and `ring-ssync` -/

/-- **An algorithm of the papers' model**: a team of `k` robots, and for every size `n` of
the ring the protocol `A n` of `Papers/Flocchini2013Ring.lean` (the full view of the ring
with multiplicities `0`, `1`, `2`, unoriented, the adversary choosing the edge of a robot
with a symmetric view).  The protocol may depend on `n` and on `k`, as in the paper; the
team is a measure of the **algorithm**, not of the instance. -/
structure RingAlgo where
  /-- the number of robots -- the measure `k` -/
  k : ℕ
  /-- the protocol on the ring of `n` nodes -/
  A : ∀ n, Algo n

/-- **The algorithm explores the `n`-node ring and stops**, in the papers' sense: from
**every** placement without towers (the adversary chooses the start), against every
synchronous adversary, every node is visited and a configuration in which every robot
stays is reached. -/
def RingAlgo.Solves (alg : RingAlgo) (n : ℕ) : Prop :=
  ∀ e : FsyncExec (alg.A n) alg.k, Function.Injective (e.pos 0) → Explores e

/-- **The bridge**: an algorithm that meets the goal of the model on the ring of `n` nodes
is the paper's `Explorable n k`. -/
lemma RingAlgo.explorable {alg : RingAlgo} {n : ℕ} (h : alg.Solves n) :
    Explorable n alg.k :=
  ⟨alg.A n, h⟩

/-- **The model of the papers [Flocchini2013Ring] and [Lamani2010Ring], over the rings
whose size satisfies `P`**, with the assumptions `asm` of a variant.

* the instances are the rings of `n` nodes with `P n` (the sub-family of the survey's
  precondition);
* an algorithm is a `RingAlgo`; its team is the measure `agents`;
* the model **admits** an algorithm on the rings with more nodes than robots (`k < n`),
  which is the paper's standing assumption; a larger team has no placement without towers,
  and would meet the goal vacuously;
* the goal is `RingAlgo.Solves`: the adversary chooses the start, the view is the paper's.

**The scheduler.**  The goal quantifies over the *synchronous* executions only, which are
among the executions of the semi-synchronous and of the asynchronous adversaries of the
survey's variants `ring-ssync` and `ring` (the inclusion is by the definition of those
adversaries; it is the caveat of the paper file, and it is not formalised).  An algorithm
that meets the goal of the variant therefore meets the goal of this model, so an
**impossibility** in this model is one in the variant.  The model is for the lower bounds
only: a "some algorithm suffices" claim read in it would be about synchronous executions. -/
def paperRingModel (asm : Assumptions) (P : ℕ → Prop) : Model where
  assumptions := asm
  World := {n : ℕ // P n}
  Algo := RingAlgo
  goal alg w := alg.Solves w.1
  Solves alg w := alg.Solves w.1
  team _ := 0
  size w := w.1
  edges w := w.1
  degree _ := 2
  agents alg := alg.k
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0
  admits alg w := alg.k < w.1

/-- The rings of the lower bound of [Lamani2010Ring] that the library covers: `n` even and
at least `8` (Lemma 1), and a multiple of `3`, so that three robots are excluded by
Lemma 2.1 of [Flocchini2013Ring] (`3 ∣ n`); the three-robot impossibility on the other even
rings is the result of [Devismes2013Probabilistic], not formalised. -/
def SixFamily (n : ℕ) : Prop := 12 ≤ n ∧ 6 ∣ n

/-- The rings of the lower bound of [Flocchini2013Ring], Theorem 4.1 part 2: the sizes
`lcm(1, …, m)`, which every `k ≤ m` divides (the survey's precondition "for infinitely many
`n`: `n = lcm(1, …, m)`"). -/
def LcmFamily (n : ℕ) : Prop := ∃ m, 3 ≤ m ∧ n = Nat.lcmUpto m

/-- **Fewer than five robots cannot explore a ring of the family `SixFamily`** (content):
no robot at all; one, two and three robots by Lemma 2.1 of [Flocchini2013Ring] (`k ∣ n`);
four robots by Lemma 1 of [Lamani2010Ring] (`n` even, `n ≥ 8`). -/
theorem not_explorable_lt_five {n k : ℕ} (hn : SixFamily n) (hk : k < 5) :
    ¬ Explorable n k := by
  obtain ⟨h12, h6⟩ := hn
  interval_cases k
  · exact not_explorable_zero (by omega)
  · exact lemma2_1 (by omega) (one_dvd n)
  · exact lemma2_1 (by omega) (dvd_trans (by norm_num) h6)
  · exact lemma2_1 (by omega) (dvd_trans (by norm_num) h6)
  · obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h := dvd_trans (by norm_num) h6
    exact MobilityMatters.Papers.Lamani2010Ring.lemma1 (by omega)

/-- `log₂ lcm(1, …, m) ≤ 8 m`: from Chebyshev's bound `ψ(m) ≤ (log 4 + 4) m` and
`log 2 > 2/3`. -/
lemma log2_lcmUpto_le (m : ℕ) : Nat.log2 (Nat.lcmUpto m) ≤ 8 * m := by
  rw [Nat.log2_eq_log_two]
  set b := Nat.log 2 (Nat.lcmUpto m)
  have hpos : 0 < Nat.lcmUpto m := Nat.lcmUpto_pos m
  have hpow : 2 ^ b ≤ Nat.lcmUpto m := Nat.pow_log_le_self 2 hpos.ne'
  have hpsi := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hpsi
  have h1 : (b : ℝ) * Real.log 2 ≤ Real.log (Nat.lcmUpto m) := by
    have h2 : ((2 : ℝ) ^ b) ≤ (Nat.lcmUpto m : ℝ) := by exact_mod_cast hpow
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow] at this
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hm : (0 : ℝ) ≤ m := by positivity
  have : (b : ℝ) ≤ 8 * m := by
    by_contra H
    push Not at H
    nlinarith [mul_pos (sub_pos.mpr H) (show (0 : ℝ) < Real.log 2 by linarith),
      mul_nonneg hm (show (0 : ℝ) ≤ 6 * Real.log 2 - 4 by norm_num at hl2; linarith)]
  exact_mod_cast this

/-- **On the ring of `lcm(1, …, m)` nodes, a team that explores has `8 k ≥ log₂ n`**
(content): it has more than `m` robots (Theorem 4.1 part 2 of [Flocchini2013Ring], through
Lemma 2.1), and `log₂ lcm(1, …, m) ≤ 8 m`. -/
theorem log2_le_of_explorable_lcm {m k : ℕ} (hkn : k < Nat.lcmUpto m)
    (h : Explorable (Nat.lcmUpto m) k) : Nat.log2 (Nat.lcmUpto m) ≤ 8 * k := by
  have hdiv : ∀ i, 1 ≤ i → i ≤ m → i ∣ Nat.lcmUpto m := fun i h1 h2 =>
    Finset.dvd_lcm (s := Finset.Icc 1 m) (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hmk := lt_of_explorable_of_dvd hdiv (Nat.lcmUpto_pos m) hkn h
  have := log2_lcmUpto_le m
  omega

/-- **The model is not degenerate on `SixFamily`**: an algorithm with fewer than five robots
is admitted on every instance (the smaller values exist), and some admitted algorithm meets
the goal -- the hole algorithm, eleven robots on the ring of twelve nodes. -/
theorem paperRingModel_sixFamily_nonvacuous (asm : Assumptions) :
    (∀ w : (paperRingModel asm SixFamily).World,
      ∃ alg, (paperRingModel asm SixFamily).admits alg w ∧
        (paperRingModel asm SixFamily).agents alg = 4) ∧
    ∃ alg w, (paperRingModel asm SixFamily).admits alg w ∧
      (paperRingModel asm SixFamily).Solves alg w := by
  refine ⟨fun w => ⟨⟨4, holeAlgo⟩, ?_, rfl⟩,
    ⟨11, holeAlgo⟩, ⟨12, by norm_num [SixFamily]⟩, show 11 < 12 by norm_num,
    fun e he => holeAlgo_explores (n := 12) (by norm_num) e he⟩
  show 4 < w.1
  have := w.2.1
  omega

/-- `lcm(1, 2, 3) = 6`. -/
theorem lcmUpto_three : Nat.lcmUpto 3 = 6 := by decide

/-- **The model is not degenerate on `LcmFamily`**: an algorithm with a single robot is
admitted on every instance, and some admitted algorithm meets the goal -- the hole
algorithm, five robots on the ring of `lcm(1, 2, 3) = 6` nodes. -/
theorem paperRingModel_lcmFamily_nonvacuous (asm : Assumptions) :
    (∀ w : (paperRingModel asm LcmFamily).World,
      ∃ alg, (paperRingModel asm LcmFamily).admits alg w ∧
        (paperRingModel asm LcmFamily).agents alg = 1) ∧
    ∃ alg w, (paperRingModel asm LcmFamily).admits alg w ∧
      (paperRingModel asm LcmFamily).Solves alg w := by
  refine ⟨fun w => ⟨⟨1, holeAlgo⟩, ?_, rfl⟩,
    ⟨5, holeAlgo⟩, ⟨6, 3, le_rfl, lcmUpto_three.symm⟩, show 5 < 6 by norm_num,
    fun e he => holeAlgo_explores (n := 6) (by norm_num) e he⟩
  obtain ⟨n, m, hm, hn⟩ := w
  show 1 < n
  have h2 : 2 ∣ Nat.lcmUpto m :=
    Finset.dvd_lcm (s := Finset.Icc 1 m) (f := id) (Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩)
  have := Nat.le_of_dvd (Nat.lcmUpto_pos m) h2
  omega

/-! ### The obligations

Since the audit of 24 Oct the generated lower bounds of these rows are the **uniform** ones
(`QuestionOn`: no algorithm with fewer robots meets the goal on every ring it admits;
`NeedsOmegaOften` for the `Ω(log n)` bound, on infinitely many rings).  The per-instance
statements below -- the shape the obligations had before -- are true on the sub-families, and
give the uniform obligations (`Needs.questionOn_agents`). -/

/-- **Fewer than five robots fail on every ring of `SixFamily`**, per instance, in the papers'
model: no admitted algorithm with fewer than five robots explores a ring of the family. -/
theorem lb_agents_ring_sixFamily_perInstance (asm : Assumptions) :
    Needs (paperRingModel asm SixFamily)
      (fun alg _ => (paperRingModel asm SixFamily).agents alg) 5 := by
  rintro alg ⟨n, hn⟩ _ hlt hsol
  exact not_explorable_lt_five hn hlt (RingAlgo.explorable hsol)

/-- **Fewer than four robots fail on every ring of `SixFamily`**, per instance (`k ∈ {1, 2, 3}`
divides `n`: Lemma 2.1 of [Flocchini2013Ring]). -/
theorem lb_agents_ring_sixFamily_four_perInstance (asm : Assumptions) :
    Needs (paperRingModel asm SixFamily)
      (fun alg _ => (paperRingModel asm SixFamily).agents alg) 4 := by
  rintro alg ⟨n, hn⟩ _ hlt hsol
  exact not_explorable_lt_five hn (by change alg.k < 4 at hlt; omega) (RingAlgo.explorable hsol)

/-- **The survey's lower bound [Lamani2010Ring] for the variant "Rings, ASYNC, terminating":
at least five agents — PROVED on the rings of `SixFamily` (`n ≥ 12`, `6 ∣ n`).**

The obligation is the uniform one (`QuestionOn`), read in `paperRingModel` over `SixFamily`: no
admitted algorithm with at most four robots explores every ring of the family it admits; it
follows from the per-instance bound (`lb_agents_ring_sixFamily_perInstance`).  The model is not
degenerate (`paperRingModel_sixFamily_nonvacuous`).  The rings that are even and not multiples
of `3`, and the ring of six nodes, are not in the sub-family (see the status row). -/
theorem lb_agents_ring_lamani_sixFamily :
    Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_1
      (paperRingModel Claims.oblivious_exploration.assumptions_ring SixFamily) rfl :=
  Needs.questionOn_agents (k := 4) (lb_agents_ring_sixFamily_perInstance _)

/-- **The same lower bound for the variant "Rings, SSYNC, terminating"** — PROVED on the
rings of `SixFamily`; the synchronous executions are semi-synchronous ones. -/
theorem lb_agents_ring_ssync_lamani_sixFamily :
    Claims.oblivious_exploration.obligation_lb_Lamani2010Ring_ring_ssync_1
      (paperRingModel Claims.oblivious_exploration.assumptions_ring_ssync SixFamily) rfl :=
  Needs.questionOn_agents (k := 4) (lb_agents_ring_sixFamily_perInstance _)

/-- **`Ω(log n)` agents on infinitely many rings**, in the papers' model over `LcmFamily`, with
the constant `8`: for every `N`, the ring of `lcm(1, …, N + 512)` nodes has at least `N` nodes,
the one-robot algorithm is admitted on it and is below the bound (`8 < log₂ n`, as
`2⁹ ≤ n`), and no admitted algorithm with `8 k < log₂ n` explores it (Theorem 4.1 part 2 of
[Flocchini2013Ring], through Lemma 2.1: `log2_le_of_explorable_lcm`). -/
theorem paperRing_needsOmegaOften_lcm (asm : Assumptions) :
    NeedsOmegaOften (paperRingModel asm LcmFamily)
      (fun alg _ => (paperRingModel asm LcmFamily).agents alg)
      (fun w => Nat.log2 ((paperRingModel asm LcmFamily).size w)) := by
  refine ⟨8, by norm_num, fun N => ?_⟩
  have hdiv : N + 512 ∣ Nat.lcmUpto (N + 512) :=
    Finset.dvd_lcm (s := Finset.Icc 1 (N + 512)) (f := id)
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hle : N + 512 ≤ Nat.lcmUpto (N + 512) := Nat.le_of_dvd (Nat.lcmUpto_pos _) hdiv
  have hlog : 9 ≤ Nat.log2 (Nat.lcmUpto (N + 512)) :=
    (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  refine ⟨⟨Nat.lcmUpto (N + 512), N + 512, by omega, rfl⟩, ?_, ⟨⟨1, holeAlgo⟩, ?_, ?_⟩, ?_⟩
  · show N ≤ Nat.lcmUpto (N + 512)
    omega
  · show 1 < Nat.lcmUpto (N + 512)
    omega
  · show 8 * 1 < Nat.log2 (Nat.lcmUpto (N + 512))
    omega
  · intro alg hadm hlt hsol
    have := log2_le_of_explorable_lcm hadm (RingAlgo.explorable hsol)
    change 8 * alg.k < Nat.log2 (Nat.lcmUpto (N + 512)) at hlt
    omega

/-- **The survey's lower bound [Flocchini2013Ring] for the variant "Rings, ASYNC,
terminating": `Ω(log n)` agents, for infinitely many `n` — PROVED on the rings of `LcmFamily`,
with the constant `8`.**

The obligation is the Framework's `NeedsOmegaOften` since the audit of 24 Oct (before, the
per-instance `NeedsOmegaEach`, which is false on the whole family: on prime rings `n > 17`,
seventeen robots suffice, Theorem 3.4 of the paper), read in `paperRingModel` over
`LcmFamily` (`paperRing_needsOmegaOften_lcm`).  The model is not degenerate
(`paperRingModel_lcmFamily_nonvacuous`). -/
theorem lb_agents_ring_flocchini_lcmFamily :
    Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_3
      (paperRingModel Claims.oblivious_exploration.assumptions_ring LcmFamily) rfl :=
  paperRing_needsOmegaOften_lcm _

/-- **The same lower bound for the variant "Rings, SSYNC, terminating"** — PROVED on the
rings of `LcmFamily`, with the constant `8`. -/
theorem lb_agents_ring_ssync_flocchini_lcmFamily :
    Claims.oblivious_exploration.obligation_lb_Flocchini2013Ring_ring_ssync_3
      (paperRingModel Claims.oblivious_exploration.assumptions_ring_ssync LcmFamily) rfl :=
  paperRing_needsOmegaOften_lcm _

/-- **The `k ∣ n` impossibility of [Flocchini2013Ring] (Lemma 2.1)**, which the generator
records as text only (§5 of the status file): `k < n` robots with `k ∣ n` cannot explore
the `n`-node ring and stop.  This is the paper's theorem, re-exported. -/
theorem no_explore_of_dvd {n k : ℕ} (hkn : k < n) (hdvd : k ∣ n) : ¬ Explorable n k :=
  lemma2_1 hkn hdvd


/-- **Row 3 in the paper's model**: no admitted algorithm with at most three robots explores
every ring of `SixFamily` (`k ∈ {1, 2, 3}` divides `n`: Lemma 2.1 of [Flocchini2013Ring]).  The
deterministic case of the bound on the sub-family `n ≥ 12`, `6 ∣ n` (the survey's precondition
is "every `n > k`", which needs the enumeration of [Devismes2013Probabilistic] for `n = 4`).
The obligation is the uniform one since the audit of 24 Oct; it follows from the per-instance
bound `lb_agents_ring_sixFamily_four_perInstance`. -/
theorem lb_agents_ring_devismes_sixFamily :
    Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_0
      (paperRingModel Claims.oblivious_exploration.assumptions_ring SixFamily) rfl :=
  Needs.questionOn_agents (k := 3) (lb_agents_ring_sixFamily_four_perInstance _)

/-- **Row 9 in the paper's model** (the variant `ring-ssync`). -/
theorem lb_agents_ring_ssync_devismes_sixFamily :
    Claims.oblivious_exploration.obligation_lb_Devismes2013Probabilistic_ring_ssync_0
      (paperRingModel Claims.oblivious_exploration.assumptions_ring_ssync SixFamily) rfl :=
  Needs.questionOn_agents (k := 3) (lb_agents_ring_sixFamily_four_perInstance _)

end PaperRing

end MobilityMatters.Survey.ObliviousExploration.Proofs
