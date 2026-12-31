module

public import MobilityMatters.Formalization.Claims.ObliviousExploration.Ring
public import MobilityMatters.Formalization.Claims.ObliviousExploration.RingSsync
public import MobilityMatters.Formalization.Claims.ObliviousExploration.RingExclusivePerpetual
public import MobilityMatters.Formalization.RingSizeClasses
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# Statement preview: least team per ring size, `oblivious-exploration` (task #59, step 2a, 16 Nov 2026)

NOT GENERATED.  The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator:
`SIZE_CLASS_OPTIMALITY` and `emit_size_class_optimality`) for the three optimality rows on the
measure `agents` that the coordinator approved (APPROVAL #59 (1/2)-(2/2) and the coordinator
decision on Blin's Theorem 1, notes of 16 Nov 2026), into
`Formalization/Claims/ObliviousExploration/{Ring,RingSsync,RingExclusivePerpetual}.lean`,
namespace `Claims.oblivious_exploration`, each in place of the comment block "The survey does not
record an exact value for this measure ...".  They are written here in the namespace
`Previews.oblivious_exploration` so that they do not clash with the generated names.  They are
statements only: no proof is given (status STATED ONLY).

Shapes: `TeamSolvesAt`, `TeamFailsAt`, `LeastTeamAt` (`Formalization/RingSizeClasses.lean`, new,
additive) and, for the worst-case `Θ(log n)` halves, references to the existing rows (change C2),
so that the halves cannot drift.  No variant model is touched; every existing declaration of the
three files stays IDENTICAL.

Pages are PDF pages, with the printed page number where it differs.

| entry | source | Lean | status |
|---|---|---|---|
| ring, optimality agents | [Flocchini2013Ring] Lemma 2.1, Thm 3.4, Thm 4.1; [Lamani2010Ring] abstract, Lemma 1; [Devismes2013Probabilistic] Cor 2 | `obligation_optimal_agents_ring` | STATED ONLY |
| ring-ssync, optimality agents | the same, and [Lamani2010Ring] Appendix A (ATOM, odd `n > 7`) | `obligation_optimal_agents_ring_ssync` | STATED ONLY |
| ring-exclusive-perpetual, optimality agents | [Berard2016Formal] Thms 2, 3; [Blin2010Exclusive] Lemma 12, Cor 1, Thm 1; [Ilcinkas2019Exploration] Lemma 1 | `obligation_optimal_agents_ring_exclusive_perpetual` | STATED ONLY |

**Schedulers** (change C4).  A lower bound proved under SSYNC (ATOM) or FSYNC carries over to ASYNC:
the adversary's schedule is an ASYNC schedule.  Each half names its source's scheduler.

**ASYNC to SSYNC** (change (i)).  The SSYNC upper halves taken from ASYNC algorithms
(ring-ssync (a) upper, (c) upper, (d) upper) rest on the inclusion "every SSYNC execution is an
ASYNC one, so an ASYNC algorithm is correct under SSYNC".  No source states this for these
algorithms; the survey asserts it ("as in the ASYNC setting", "the ASYNC algorithm of
[Lamani2010Ring]").  A proof of these halves must establish the inclusion in the engine
(`Scheduler.holds`: `ssync` against `fair ∧ AsyncRun`).

**Second-pass reading** (16 Nov 2026, against the PDFs):
* [Lamani2010Ring] (arXiv v1): abstract p.1, "no deterministic exploration is feasible with less
  than five robots whenever the size of the ring is even, and that five robots are sufficient for
  any n that is coprime with five" (CORDA, i.e. ASYNC, p.2); Lemma 1 p.4, "no deterministic protocol
  for exploring a ring of an even size (n) with four robots", written for ATOM (p.2: "This
  impossibility result is written for the ATOM model"); Appendix A p.14, "using only four robots in
  the ATOM model. We consider rings of odd size n such that n > 7".
* [Flocchini2013Ring]: p.7 (printed 6) "we always assume that k < n"; Lemma 2.1 p.7 (printed 6),
  "Let k < n. If k|n then the exploration ... is not possible", proof with a synchronous scheduler;
  Thm 3.4 p.19 (printed 18), "Let 17 ≤ k < n ... provided gcd(n, k) = 1" (ASYNC); Thm 4.1 p.20
  (printed 19), "ρ(n) ∈ O(log n)" and "for infinitely many n, ρ(n) ≥ c log n".
* [Devismes2013Probabilistic] (report RR-6838): Cor 2 p.18 (printed 15), "∀k, 0 ≤ k < 4, ∀n > k,
  there is no exploration protocol (even probabilistic) of a n-size ring with k robots"; atomic
  cycles with a distributed fair scheduler (SSYNC, p.8, printed 5).
* [Blin2010Exclusive] (2010 report): Lemma 12 p.16 (printed 15), one robot, `n ≥ 3`; Cor 1 p.17
  (printed 16), two robots; Thm 1 p.17 (printed 16), three robots, `n < 10`.
* [Berard2016Formal]: Thm 2 p.24 (printed 23) and Thm 3 p.26 (printed 25), "a ring of size
  n ≥ 10, co-prime with 3", ASYNC.
* [Ilcinkas2019Exploration]: Lemma 1 p.6, "n ≥ 3 and k < n/2 ... k divides n", perpetual exclusive
  exploration, even in FSYNC.
-/

namespace Previews

open MobilityMatters.Formalization

namespace oblivious_exploration

open Claims.oblivious_exploration

/-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, terminating" is
tight.  The survey: "Tight only in the worst case over $n$: $\Theta(\log n)$ [Flocchini2013Ring].
For a given $n$: exactly 5 when $n$ is even and not a multiple of 5; 4 or 5 when $n$ is odd and not
a multiple of 5 (gap of one robot); for multiples of 5 (five robots impossible) the best algorithm
uses the least $k \ge 17$ co-prime with $n$, against at least 4 robots (at least 6 when
$10 \mid n$)."

The conjuncts, in order:
* (a) worst case `Θ(log n)`, by reference to the existing rows (change C2):
  `obligation_Flocchini2013Ring_ring_0` (upper, [Flocchini2013Ring] Thm 4.1 part 1, p.20, ASYNC)
  and `obligation_lb_Flocchini2013Ring_ring_3` (lower, Thm 4.1 part 2, p.20, via Lemma 2.1, which
  holds under FSYNC).  Their faithfulness is that of those rows.
* (b) even `n`, `5 ∤ n`, `5 < n`: exactly five.  Upper: [Lamani2010Ring] abstract p.1 (ASYNC,
  "coprime with five"; `5 < n` is the sources' `k < n`).  Lower: `k ≤ 3`,
  [Devismes2013Probabilistic] Cor 2 p.18 (SSYNC, `n > k`); `k = 4`, [Lamani2010Ring] Lemma 1 p.4
  (ATOM, even `n`).
* (c) odd `n`, `5 ∤ n`, `5 < n`: five suffice ([Lamani2010Ring], as in (b)) and `k ≤ 3` fail
  ([Devismes2013Probabilistic] Cor 2).  The record's gap (4 or 5) is KEPT OPEN: nothing is stated
  about four robots on odd rings (the variant's open question `open_ring_oblivious_exploration_0`).
* (d) `5 ∣ n`: the least `f ≥ 17` co-prime with `n` suffices when `f < n`
  ([Flocchini2013Ring] Thm 3.4 p.19, ASYNC; `f < n` is that theorem's hypothesis `k < n`).
* (e) `5 ∣ n`, `5 < n`: five fail ([Flocchini2013Ring] Lemma 2.1 p.7, `5 ∣ n`, `5 < n`), `k ≤ 3`
  fail ([Devismes2013Probabilistic] Cor 2), and four fail when `10 ∣ n` ([Lamani2010Ring] Lemma 1,
  even `n`).  That is "at least 4, at least 6 when `10 ∣ n`"; the minimum is NOT claimed (the
  variant's open question `open_ring_oblivious_exploration_2`).

Not stated: the exact minimum when `5 ∣ n`, four robots on odd rings, and `n ≤ 5`; the record
keeps the first two open and says nothing about the third. -/
def obligation_optimal_agents_ring (M : Model)
    (hassumptions : M.assumptions = assumptions_ring) : Prop :=
  (obligation_Flocchini2013Ring_ring_0 M hassumptions ∧
    obligation_lb_Flocchini2013Ring_ring_3 M hassumptions) ∧
  (∀ n : ℕ, Even n → ¬ 5 ∣ n → 5 < n → LeastTeamAt M n 5) ∧
  (∀ n : ℕ, Odd n → ¬ 5 ∣ n → 5 < n →
    TeamSolvesAt M n 5 ∧ ∀ k : ℕ, 0 < k → k < 4 → TeamFailsAt M n k) ∧
  (∀ n f : ℕ, 5 ∣ n → IsLeast {k : ℕ | 17 ≤ k ∧ Nat.Coprime k n} f → f < n →
    TeamSolvesAt M n f) ∧
  (∀ n : ℕ, 5 ∣ n → 5 < n →
    TeamFailsAt M n 5 ∧ (∀ k : ℕ, 0 < k → k < 4 → TeamFailsAt M n k) ∧
      (10 ∣ n → TeamFailsAt M n 4))

/-- **Survey optimality**: the measure `agents` of the variant "Rings, SSYNC, terminating" is
tight.  The survey: "Worst case over $n$: $\Theta(\log n)$, as in the ASYNC setting. For a given
$n$: exactly four for odd $n > 7$; exactly five for even $n$ not a multiple of 5 (the ASYNC
algorithm of [Lamani2010Ring]); for $10 \mid n$ at least six, against the least $k \ge 17$
co-prime with $n$ [Flocchini2013Ring]."

The conjuncts, in order:
* (a) worst case `Θ(log n)`.  Upper: the `ClaimT` `bigO log₂` shape of
  `obligation_Flocchini2013Ring_ring_0`; the algorithm is [Flocchini2013Ring]'s ASYNC one (Thm 3.4,
  Thm 4.1 part 1, p.20), carried to SSYNC by the scheduler inclusion: an INFERENCE NO SOURCE STATES
  (change (i); see the module docstring).  Lower: by reference to
  `obligation_lb_Flocchini2013Ring_ring_ssync_3` (Thm 4.1 part 2, via Lemma 2.1, which holds under
  FSYNC).
* (b) odd `n > 7`: exactly four.  Upper: [Lamani2010Ring] Appendix A p.14 (ATOM, i.e. SSYNC, "odd
  size n such that n > 7").  Lower: [Devismes2013Probabilistic] Cor 2 p.18 (SSYNC, `k ≤ 3`, `n > k`).
* (c) even `n`, `5 ∤ n`, `5 < n`: exactly five.  Upper: the ASYNC algorithm of [Lamani2010Ring]
  (abstract p.1), carried to SSYNC by the inclusion (change (i)).  Lower: [Devismes2013Probabilistic]
  Cor 2 and [Lamani2010Ring] Lemma 1 p.4 (ATOM: the symmetric robots are activated together).
* (d) `10 ∣ n`, `5 < n`: every team of 1 to 5 robots fails (`k ≤ 3` [Devismes2013Probabilistic]
  Cor 2; `k = 4` [Lamani2010Ring] Lemma 1; `k = 5` [Flocchini2013Ring] Lemma 2.1 p.7, which needs
  `5 < n`), and the least `f ≥ 17` co-prime with `n` suffices when `f < n` ([Flocchini2013Ring]
  Thm 3.4 p.19, ASYNC, carried to SSYNC by the inclusion, change (i)).  The minimum stays open (the
  variant's open question `open_ring_ssync_oblivious_exploration_0`).

Not stated: odd `n ≤ 7` and even `n ≤ 5`; the record says nothing about them.  (Odd multiples of
5 above 7 fall under (b); even multiples of 5 are the multiples of 10, under (d).) -/
def obligation_optimal_agents_ring_ssync (M : Model)
    (hassumptions : M.assumptions = assumptions_ring_ssync) : Prop :=
  (ClaimT M (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.finite) (Bound.finite) (Bound.finite) ∧
    obligation_lb_Flocchini2013Ring_ring_ssync_3 M hassumptions) ∧
  (∀ n : ℕ, Odd n → 7 < n → LeastTeamAt M n 4) ∧
  (∀ n : ℕ, Even n → ¬ 5 ∣ n → 5 < n → LeastTeamAt M n 5) ∧
  (∀ n : ℕ, 10 ∣ n → 5 < n →
    (∀ k : ℕ, 0 < k → k < 6 → TeamFailsAt M n k) ∧
      ∀ f : ℕ, IsLeast {k : ℕ | 17 ≤ k ∧ Nat.Coprime k n} f → f < n → TeamSolvesAt M n f)

/-- **Survey optimality**: the measure `agents` of the variant "Rings, ASYNC, exclusive
perpetual" is tight.  The survey: "Three, for $n \ge 10$ with $3 \nmid n$ (two robots never
suffice). Three robots are impossible for $n < 10$ (claimed; proofs for $n = 7, 8$ omitted in the
report read) and for $3 \mid n$ when $n > 6$ (Lemma 1 of [Ilcinkas2019Exploration])."

The conjuncts, in order:
* (a) `10 ≤ n`, `3 ∤ n`: exactly three.  Upper: [Berard2016Formal] Thm 2 p.24 and Thm 3 p.26 (ASYNC,
  "a ring of size n ≥ 10, co-prime with 3"), the corrected algorithm; [Blin2010Exclusive]'s own
  algorithm is not the source, since it is incorrect as published (a collision at `n = 10`).
  Lower: one robot, [Blin2010Exclusive] Lemma 12 p.16 (`n ≥ 3`); two robots, Cor 1 p.17.
  Two points (change C3):
  - Cor 1's proof covers only odd `n` ("if n is coprime with 2, no robot can have a symmetric
    view"), although the corollary is stated for every `n`;
  - the library proves the `k ≤ 2` failure and the three-robot success for `10 ≤ n`, `3 ∤ n` under
    fair SSYNC (`Survey/ObliviousExploration/RepairedRingThreshold.fixed_ring_threshold`).  This is
    supporting evidence, not a source.
* (b) `3 ∣ n`, `6 < n`: three fail.  [Ilcinkas2019Exploration] Lemma 1 p.6 (`k ∣ n`, `k < n/2`;
  for `k = 3` that is `n > 6`), even under FSYNC.  It is `PeriodicRingQuestion` at `k = 3`.
* (c) `3 < n < 10`: three fail, as [Blin2010Exclusive] Thm 1 p.17 (printed 16) claims for every
  such `n` ("perpetual exploration with three robots is impossible whenever n < 10").  CLAIM WITH
  OMITTED PROOFS (coordinator decision, 16 Nov 2026: the statement follows the theorem, not the
  proofs present):
  - `n = 4, 5`: proved in the report;
  - `n = 7, 8`: omitted ("The cases n = 7 and n = 8 are treated similarly ... skipped in this
    extended abstract", p.17, printed 16);
  - `n = 6`: rests only on the report's appeal to its Lemma 13, which is [Flocchini2013Ring]'s
    possibility result for terminating exploration, not an impossibility;
  - `n = 9`: also follows from (b).
  `n = 3` is excluded: the team would fill the ring (`k = n`, outside the sources' `k < n`). -/
def obligation_optimal_agents_ring_exclusive_perpetual (M : Model)
    (hassumptions : M.assumptions = assumptions_ring_exclusive_perpetual) : Prop :=
  (∀ n : ℕ, 10 ≤ n → ¬ 3 ∣ n → LeastTeamAt M n 3) ∧
  (∀ n : ℕ, 3 ∣ n → 6 < n → TeamFailsAt M n 3) ∧
  (∀ n : ℕ, 3 < n → n < 10 → TeamFailsAt M n 3)

end oblivious_exploration

end Previews
