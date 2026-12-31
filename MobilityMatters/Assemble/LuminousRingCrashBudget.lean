module

public import MobilityMatters.Assemble.LuminousRingCrash

@[expose] public section

/-!
# The FSYNC crash-tolerant luminous ring model with a variable crash budget `f` (task #42, 15 Nov 2026)

`Assemble/LuminousRingCrash.lean` puts the variant `ring-fsync-perpetual-crash` of
`exploration-luminous` on the paper's model ([Ooshita2022Ring], extended with crashes by
[Ooshita2024Crash] §2.1, p.12:4), with the budget fixed at `f = 1` (`assemblePerpetual`).  The
survey's bounds for this variant are in `f` ([Ooshita2024Crash] Thm 2, p.12:5: `f + 2` robots
are necessary; Thm 10, p.12:11: `f + 2` robots suffice on rings with `n ≥ 4`).  This module
gives the **family of models indexed by the budget**: `assemblePerpetualF f` is the same paper
model (same executions `CrashExec`, same goal `ExploresPerpetuallyLive`: every node is visited
infinitely often by a robot that has not crashed), with **at most `f`** crashes.

The model has visibility `φ = 1` (the views of [Ooshita2022Ring]).  Theorem 2 of
[Ooshita2024Crash] holds for every `φ` and Theorem 10 is proved for `φ = 1`, so both are about
this model with `φ = 1` as a special case of the paper's statements (APPROVAL #42, R2).

Additive: no existing declaration changes; `assemblePerpetualF 1` is the existing model
(`assemblePerpetualF_one`, by `rfl`).

| statement | Lean name | status |
|---|---|---|
| the model with budget `f` | `assemblePerpetualF` | DEFINED |
| at `f = 1` it is the existing model of the variant | `assemblePerpetualF_one` | PROVED |
| its assumptions are the variant's | `assemblePerpetualF_assumptions` | PROVED |
| a larger budget is a stronger adversary | `solvesPerpCrash_mono` | PROVED |
-/

namespace MobilityMatters.Assemble.LuminousRingCrashBudget

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Assemble.LuminousRingCrash

/-- The **assumptions** of `ring-fsync-perpetual-crash`, in the survey's (alphabetical) order. -/
def assumptionsPerpetualCrash : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"),
    ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "fsync")]

/-- **The model of `ring-fsync-perpetual-crash` with at most `f` crashes**: the paper's model
on every ring `C_n`, `n ≥ 3`. -/
def assemblePerpetualF (f : ℕ) : Model :=
  paperRingModel assumptionsPerpetualCrash (fun n => 3 ≤ n) (SolvesPerpCrash f)

/-- At the budget `f = 1` the family gives the existing model of the variant. -/
theorem assemblePerpetualF_one : assemblePerpetualF 1 = LuminousRingCrash.assemblePerpetual := rfl

/-- For every crash budget `f`, the model `assemblePerpetualF f` carries exactly the assumptions of `ring-fsync-perpetual-crash`, `assumptionsPerpetualCrash`; the budget enters only the goal, not the assumption list. Proved by `rfl`. -/
theorem assemblePerpetualF_assumptions (f : ℕ) :
    (assemblePerpetualF f).assumptions = assumptionsPerpetualCrash := rfl

/-- An FSYNC execution with at most `f` crashes is one with at most `g ≥ f` crashes. -/
def widen {G : Type} [CommRing G] [DecidableEq G] {Col : Type} {k : ℕ}
    {A : MobilityMatters.Papers.Ooshita2022Ring.Algo Col}
    {c₀ : MobilityMatters.Papers.Ooshita2022Ring.Config G Col k} {f g : ℕ} (h : f ≤ g)
    (e : CrashExec A c₀ f) : CrashExec A c₀ g :=
  { e with budget := e.budget.trans h }

/-- **A larger budget is a stronger adversary**: an algorithm that tolerates `g` crashes
tolerates `f ≤ g`. -/
theorem solvesPerpCrash_mono {f g : ℕ} (h : f ≤ g) {alg : RingAlgo} {n : ℕ}
    (hs : SolvesPerpCrash g alg n) : SolvesPerpCrash f alg n :=
  fun e => hs (widen h e)

end MobilityMatters.Assemble.LuminousRingCrashBudget
