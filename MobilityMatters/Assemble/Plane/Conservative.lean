module

public import MobilityMatters.Assemble.Plane.RandomizedRuns

@[expose] public section

/-!
# Conservative programs of robots with unit limited visibility (task #66, 16 Nov 2026)

ADDITIVE MODULE: no existing declaration is changed.  The model of [Izumi2018Connectivity] §2.1
(p.44) on the coin-driven runs of `Assemble/Plane/RandomizedRuns.lean`, and its class of
**conservative** programs (§2.2, p.45), for the lower bound of Theorem 4 (p.51).

* The runs (`limitedRun`): unit limited visibility (`Visibility.limited 1`: a robot sees the robots
  at distance at most `1`), **rigid** moves, oblivious robots with fresh coins at every activation,
  weak multiplicity detection.  The paper's detection is *local* weak (p.44); the views of
  `CoinProgram .weak` mark the multiplicity of every visible point (global weak), a **richer view**:
  a statement over all such programs is then stronger than the paper's.
* The adversary (`UnitSSync`): a fair SSYNC schedule (`IsSSync`) and, in every round, frames of
  **unit scale** (the agreed unit distance, p.44) with any orthogonal orientation (no agreement on
  the north, no chirality assumed), centred at the robot (`CoinAdv.frameAt`).
* `visDiam s`: the diameter (in hops) of the visibility graph of the start
  (`Survey.Scattering.visibilityGraph 1`, the closed unit disc, Definition 1 p.45), the paper's `D`
  and the survey's `g`.
* `Conservative A` (p.45, "an algorithm is called conservative if in any execution of the algorithm
  `E(t) ⊆ E(t+1)` holds for any `t ≥ 0`"): from every start with a connected visibility graph,
  against every admissible adversary, for every coin outcome, no visibility edge is lost from round
  `t` to round `t + 1`.

Sanity facts (PROVED): the idle program is conservative; a fully synchronous adversary with unit
frames exists for every team of at least one robot (`fsyncUnitAdv`).
-/

namespace MobilityMatters.Assemble.Plane.CoinRuns

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.Scattering

noncomputable section

/-- The **diameter of the visibility graph** of a configuration, in hops, at the visibility radius
`1` ([Izumi2018Connectivity]'s `D`, the survey's `g`). -/
def visDiam {k : ℕ} (s : Config k) : ℕ := (visibilityGraph 1 s).diam

/-- The coin-driven runs of the model of [Izumi2018Connectivity] p.44: unit limited visibility and
rigid moves. -/
def limitedRun {d : Multiplicity} (A : CoinProgram d) {k : ℕ} (s : Config k) (adv : CoinAdv k)
    (ω : CoinOutcome k) : ℕ → Config k :=
  coinRun (.limited 1) .rigid A s adv ω

/-- The **admissible adversaries** of [Izumi2018Connectivity] p.44: a fair SSYNC schedule, and
frames of the agreed unit distance (`scale = 1`) in every round. -/
def UnitSSync {k : ℕ} (adv : CoinAdv k) : Prop :=
  IsSSync adv.sched ∧ ∀ t i, (adv.frames t i).scale = 1

/-- A program is **conservative** ([Izumi2018Connectivity] §2.2, p.45): in every execution from a
start with a connected visibility graph, no edge of the visibility graph is ever deleted. -/
def Conservative {d : Multiplicity} (A : CoinProgram d) : Prop :=
  ∀ (k : ℕ) (s : Config k), (visibilityGraph 1 s).Connected →
    ∀ adv : CoinAdv k, UnitSSync adv → ∀ (ω : CoinOutcome k) (t : ℕ),
      visibilityGraph 1 (limitedRun A s adv ω t) ≤ visibilityGraph 1 (limitedRun A s adv ω (t + 1))

/-- **Non-vacuity of the class**: the idle program is conservative (it never moves). -/
theorem idle_conservative (d : Multiplicity) : Conservative (idle d) := by
  intro k s _ adv _ ω t
  simp only [limitedRun, coinRun_idle, le_refl]

/-- The fully synchronous adversary with the global axes as every robot's orientation and unit. -/
def fsyncUnitAdv (k : ℕ) : CoinAdv k where
  sched := fun _ => Set.univ
  frames := fun _ _ => compassFrame
  travel := fun _ _ => 1

/-- With at least one robot, the fully synchronous unit adversary is admissible. -/
theorem fsyncUnitAdv_unitSSync {k : ℕ} (hk : 0 < k) : UnitSSync (fsyncUnitAdv k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨IsFSync.isSSync (fun _ => rfl), fun _ _ => rfl⟩

end

end MobilityMatters.Assemble.Plane.CoinRuns
