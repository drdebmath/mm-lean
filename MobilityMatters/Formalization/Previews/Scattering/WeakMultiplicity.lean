module

public import MobilityMatters.Assemble.Plane.ExpectedTime

@[expose] public section

/-!
# Statement preview: the lower bound 0 of `scattering/weak-multiplicity` (task #66, step 2a,
16 Nov 2026)

NOT GENERATED. The definition that `scripts/formalize.py` emits since 25 Dec 2026 (step 2b) into
`Formalization/Claims/Scattering/WeakMultiplicity.lean`, namespace `Claims.scattering`, for the entry
the coordinator approved (APPROVAL #66, notes of 16 Nov 2026, E1). It is written here in the
namespace `Previews.scattering` so that it does not clash with the generated name. Statement only:
the proof is in `Survey/Scattering/WeakMultiplicityLower.lean`.

The statement is **plane-specific** (APPROVAL #66): it is not over a `Model` and does not use the
engine's `Solves`, which no program meets on this family (the engine has no coins for oblivious
robots, `planeState .oblivious = Unit`), so a shape over `Solves` would hold vacuously. It is over
the coin-driven runs of `Assemble/Plane/RandomizedRuns.lean` and the expected time of
`Assemble/Plane/ExpectedTime.lean`.

| entry | source | Lean | status |
|---|---|---|---|
| weak-multiplicity, lower bound 0 (time not `O(1)`) | [Bramas2017RandomBit] Thm 4.1, p.14 (proof pp.14-15) | `obligation_lb_Bramas2017RandomBit_weak_multiplicity_0` | PROVED (`Survey/Scattering/WeakMultiplicityLower.lean`, hub task #7062) |
-/

namespace Previews

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane.CoinRuns

namespace scattering

/-- **Survey lower bound [Bramas2017RandomBit]** on the measure `time`: not `O(1)`. Bottleneck:
symmetry breaking.
Preconditions: Theorem 4.1: no algorithm runs in `O(1)` expected rounds without strong multiplicity
detection.
Source: [Bramas2017RandomBit] (arXiv), **Theorem 4.1, p.14**: "There exists no scattering algorithm
with O(1) expected rounds complexity that uses only global weak multiplicity detection." The proof
(pp.14-15) supposes "there exists E ∈ ℕ, such that for every n ∈ ℕ, the expected number of rounds
needed by A to scatter n robots is less than E", and uses that "the image of `k_A` is finite".
Model (§2, pp.3-5): `n` anonymous oblivious point robots running one program, unlimited visibility,
**global weak** multiplicity detection (`CoinProgram .weak`, `Visibility.unlimited`); each robot
sees the others "relative to its own location and coordinate system" (frames centred at the robot,
any orientation and unit, chosen by the adversary in every round); the scheduler is fair SSYNC,
FSYNC included ("Lower bounds naturally extend to SSYNC", p.4); moves are non-rigid ("by a non-zero
distance but without always reaching it", p.4); time in asynchronous rounds (epochs, p.4).
Reading:
* `A` is **uniform**: one program for every `n`, which does not read `n` (robots "are not aware of
  the actual number n of robots unless they are capable of global strong multiplicity detection",
  p.4; p.14 contrasts the strong-multiplicity algorithm, which computes `n`).
* `expRounds` is the lintegral, under independent fair coins drawn afresh at every activation, of
  the epochs until the first configuration with pairwise distinct positions (`⊤` if none); the
  adversary (schedule, frames, stops) is fixed before the coins.
* `FiniteRange A` (finitely many destinations per view; "robots cannot use an infinite number of
  random bits in a single execution", p.5) is a hypothesis: without it the claim is false.
* Non-rigid moves are the engine's `Movement.nonRigid δ` (a robot travels at least `δ` or reaches
  its destination), for **every** `δ > 0`. Every such adversary may also let every move reach its
  destination, and the paper's "non-zero distance" allows more adversaries than "at least `δ`", so
  this reading is at least as strong as the paper's. No measurability of `A` in its coins is
  assumed (the lintegral is then a lower integral), which also only strengthens the statement.
Non-vacuity (PROVED): the idle program is in the class (`idle_finiteRange`) and a scattered start
takes `0` expected epochs (`expRounds_eq_zero_of_scattered`). -/
def obligation_lb_Bramas2017RandomBit_weak_multiplicity_0 : Prop :=
  ∀ δ : ℝ, 0 < δ → ¬ ∃ A : CoinProgram .weak, FiniteRange A ∧ ∃ E : ℕ,
    ∀ (n : ℕ) (s : Config n) (adv : CoinAdv n), IsSSync adv.sched →
      expRounds .unlimited (.nonRigid δ) A s adv ≤ E

/-- The class of the statement is inhabited, and the time is not stuck at `⊤`: the idle program
has finitely many destinations, and on a scattered start every program takes `0` expected
epochs. -/
theorem weak_multiplicity_0_nonvacuous (δ : ℝ) :
    FiniteRange (idle .weak) ∧
      ∀ (A : CoinProgram .weak) (n : ℕ) (s : Config n) (adv : CoinAdv n),
        MobilityMatters.Survey.Scattering.IsScattered s →
          expRounds .unlimited (.nonRigid δ) A s adv = 0 :=
  ⟨idle_finiteRange .weak, fun A _ _ adv hs => expRounds_eq_zero_of_scattered _ _ A hs adv⟩

end scattering

end Previews
