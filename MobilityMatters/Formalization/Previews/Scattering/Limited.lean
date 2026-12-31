module

public import MobilityMatters.Assemble.Plane.Conservative

@[expose] public section

/-!
# Statement preview: the lower bound 1 of `scattering/limited` (task #66, step 2a, 16 Nov 2026)

NOT GENERATED. The definition that `scripts/formalize.py` emits since 25 Dec 2026 (step 2b) into
`Formalization/Claims/Scattering/Limited.lean`, namespace `Claims.scattering`, for the entry the
coordinator approved (APPROVAL #66, notes of 16 Nov 2026, E2 and D1 (ii)). It is written here in
the namespace `Previews.scattering` so that it does not clash with the generated name. Statement
only: the proof is in `Survey/Scattering/LimitedLower.lean`.

The statement is **plane-specific** (APPROVAL #66): it is not over a `Model`, does not use
`model_limited` (whose axes, non-rigid moves and no multiplicity detection, differ from p.44) and
does not use the engine's `Solves`, which no program meets on this family (the library proves the
`NeedsOmegaTimeT` rows of the family vacuous, `obligation_lb_Izumi2018Connectivity_limited_0_vacuous`).
It is over the coin-driven runs of `Assemble/Plane/RandomizedRuns.lean` and the conservative class
of `Assemble/Plane/Conservative.lean`. No solver is assumed.

| entry | source | Lean | status |
|---|---|---|---|
| limited, lower bound 1 (time `Ω(g²)`, conservative only), over scattering time | [Izumi2018Connectivity] Thm 4 p.51; abstract p.42; p.43; conclusion p.51 | `obligation_lb_Izumi2018Connectivity_limited_1` | PROVED (`Survey/Scattering/LimitedLower.lean`, hub task #7064) |
| limited, the same over the time until no robot is blocked (reading (i)) | [Izumi2018Connectivity] Thm 4 p.51 as written | none | NOT STATED (report-only, APPROVAL #66 D1) |
-/

namespace Previews

open MobilityMatters.Plane
open MobilityMatters.Survey.Scattering
open MobilityMatters.Assemble.Plane.CoinRuns

namespace scattering

/-- **Survey lower bound [Izumi2018Connectivity]** on the measure `time`: at least
`\\Omega(g^2)`. Bottleneck: locality.
Preconditions: only for conservative algorithms.
Source: [Izumi2018Connectivity] (TCS 738, 2018), **Theorem 4, p.51**: "For any D, there exists a
configuration C_BAD(D) with the visibility graph of diameter D such that in any execution of
conservative algorithms starting from C_BAD(D) requires Ω(D²) rounds to make all the robots
non-blocked." The scattering reading is the paper's own: abstract (p.42); p.43, "Any conservative
scattering algorithm takes Ω(D²) rounds in the worst case"; conclusion (p.51), "matching time lower
bounds". `g` is `D`, the diameter of the initial visibility graph (`visDiam`).
**Gap recorded (APPROVAL #66 D1):** Theorem 4 and its Lemma 4 bound only the time until no robot is
blocked (Definition 1, p.45); the paper never derives the scattering bound from Lemma 4, and
C_BAD(D) (pp.49-50, Fig. 7 for `D² = 3`) shows only single locations (the text, p.50, puts `R_1`
at `(1,0), (0,−1)`, the figure at `(±1,0)`). The step from non-blocked time to scattering time is
the paper's discussion, not a proved theorem. The text before Theorem 4 says the diameter is "at
most 2D" (a constant factor).
Shape (as Theorem 4 and Lemma 4): the start and the adversary come **before** the algorithm; the
start has a connected visibility graph and an arbitrarily large diameter; the adversary is one fair
SSYNC schedule with unit frames (Lemma 4 uses a round-robin one); then every conservative program,
for **every** coin outcome ("any execution"), takes at least `D²/c − 1` epochs (asynchronous rounds,
p.44) before any scattered configuration.
Model (§2.1, p.44): anonymous oblivious robots, one program independent of `n`, fresh coins at
every activation; SSYNC, fair; rigid moves; unit limited visibility (`visibilityGraph 1`, the closed
unit disc of Definition 1); no common orientation; a common unit. Two readings are richer than
p.44, and make the statement **stronger** than the paper's: the views mark the multiplicity of every
visible point (global weak, `CoinProgram .weak`), where the paper has local weak detection; and a
program may read unboundedly many coins per activation, where the paper allows `O(1)` random bits.
`Conservative A` (§2.2, p.45: "E(t) ⊆ E(t+1)" in any execution) is a hypothesis of the statement.
Non-vacuity of the class (PROVED): the idle program is conservative (`idle_conservative`); "CPS is
conservative and scatters" (Theorems 1-2) is not formalised. -/
def obligation_lb_Izumi2018Connectivity_limited_1 : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ (k : ℕ) (s : Config k),
    (visibilityGraph 1 s).Connected ∧ N ≤ visDiam s ∧
    ∃ adv : CoinAdv k, UnitSSync adv ∧
      ∀ A : CoinProgram .weak, Conservative A →
        ∀ (ω : CoinOutcome k) (t : ℕ), IsScattered (limitedRun A s adv ω t) →
          visDiam s ^ 2 ≤ c * epochsUpTo adv.sched t + c

/-- The class of the statement is inhabited (the idle program is conservative), and admissible
adversaries exist for every team of at least one robot. -/
theorem limited_1_nonvacuous :
    Conservative (idle .weak) ∧ ∀ k : ℕ, 0 < k → UnitSSync (fsyncUnitAdv k) :=
  ⟨idle_conservative .weak, fun _ hk => fsyncUnitAdv_unitSSync hk⟩

end scattering

end Previews
