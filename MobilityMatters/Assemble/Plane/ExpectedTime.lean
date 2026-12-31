module

public import MobilityMatters.Assemble.Plane.RandomizedRuns
public import MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract

@[expose] public section

/-!
# Expected time of coin-driven runs in the plane (task #66, 16 Nov 2026)

ADDITIVE MODULE: no existing declaration is changed.  The expected-time layer for the coin-driven
runs of `Assemble/Plane/RandomizedRuns.lean`, for [Bramas2017RandomBit] Theorem 4.1 (p.14), which
is about the **expected** number of asynchronous rounds to scatter.

* `coinLaw k`: the law of the coins, independent fair bits, one for every round, robot and bit
  index: the product (`Measure.infinitePi`) of the library's fair coin
  `Survey.ObliviousExploration.ProbabilisticContract.fairCoin` (reused, not redefined).
* `expRounds`: the expected number of epochs until the run is first scattered, the lintegral of
  `scatterEpochs` under `coinLaw` (`⊤` if the run is never scattered on a set of positive measure).
  No measurability of the program is assumed: for a program that is not measurable in its coins
  the lintegral is the lower integral, which is at most the expectation of a measurable version;
  a lower bound on it ("no program has `expRounds ≤ E`") is then **stronger**, not weaker, than
  the paper's claim, whose programs choose uniformly among finitely many destinations (p.6).
* `FiniteRange A`: for every view, the destination takes finitely many values over the coins.  This
  is the paper's "robots cannot use an infinite number of random bits in a single execution" (p.5)
  and the proof's "the image of `k_A` is finite" (p.14-15).  It is a **hypothesis of the
  statement**: a program choosing among infinitely many (e.g. continuum-many) destinations
  scatters any start in one round almost surely, and the theorem would be false without it.

Sanity facts (PROVED): `coinLaw` is a probability measure; the idle program has finite range; a
scattered start has `expRounds = 0` for every program.
-/

namespace MobilityMatters.Assemble.Plane.CoinRuns

open MeasureTheory
open scoped ENNReal
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Survey.Scattering

noncomputable section

/-- The **law of the coins**: independent fair bits, one for every round, robot and bit index
(the library's `fairCoin`, made a product by `Measure.infinitePi`). -/
def coinLaw (k : ℕ) : Measure (CoinOutcome k) :=
  Measure.infinitePi (fun _ : ℕ × Fin k × ℕ =>
    MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract.fairCoin)

instance coinLaw_probability (k : ℕ) : IsProbabilityMeasure (coinLaw k) := by
  unfold coinLaw
  infer_instance

/-- **Finitely many destinations per view** ([Bramas2017RandomBit] p.5, p.14-15). -/
def FiniteRange {d : Multiplicity} (A : CoinProgram d) : Prop :=
  ∀ v : Plane.View d, (Set.range (A v)).Finite

/-- The idle program has one destination per view. -/
theorem idle_finiteRange (d : Multiplicity) : FiniteRange (idle d) := by
  intro v
  apply (Set.finite_singleton v.own).subset
  rintro _ ⟨c, rfl⟩
  rfl

/-- The **expected number of epochs until the first scattered configuration** of the coin-driven
run of `A` from `s` against `adv`, under the fair-coin law. -/
def expRounds {d : Multiplicity} (vis : Visibility) (mv : Movement) (A : CoinProgram d) {k : ℕ}
    (s : Config k) (adv : CoinAdv k) : ℝ≥0∞ :=
  ∫⁻ ω, ((scatterEpochs adv.sched (coinRun vis mv A s adv ω) : ℕ∞) : ℝ≥0∞) ∂(coinLaw k)

/-- **Non-vacuity**: on a scattered start every program takes `0` expected epochs. -/
theorem expRounds_eq_zero_of_scattered {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} {s : Config k} (hs : IsScattered s) (adv : CoinAdv k) :
    expRounds vis mv A s adv = 0 := by
  unfold expRounds
  have h : ∀ ω, ((scatterEpochs adv.sched (coinRun vis mv A s adv ω) : ℕ∞) : ℝ≥0∞) = 0 := by
    intro ω
    rw [scatterEpochs_eq_zero adv.sched (run := coinRun vis mv A s adv ω) hs]
    simp
  simp [h]

end

end MobilityMatters.Assemble.Plane.CoinRuns
