module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Framework.Omega

@[expose] public section

/-!
# The team from the instance: Programs

Split from `Formalization/TeamFromInstance.lean` on 12 Nov 2026; `TeamFromInstance.lean`
imports every part.  A new shape goes into a new small file, never into the core.
-/

namespace MobilityMatters.Formalization

/-! ## Lower bounds on a class of programs (6 Nov 2026)

Some lower bounds of the survey are proved for a **class of programs** only: "each agent knows
only what it explored itself" ([Fraigniaud2006Collective]), "size-optimal generic solutions"
([Dobrev2006Searching]), "colour-only (class `L`) algorithms" ([Okumura2023External]).  A
precondition on the *instances* is a class of instances (`QuestionOn`, `QuestionOnT`, the `P` of
`NeedsOmegaT`); a precondition on the *programs* is a predicate `P : M.Algo → Prop`, and the
lower bound is stated over `M.onPrograms P`: the same model, with only the programs of the class.
Every lower-bound shape applies to it unchanged.

* The unrestricted lower bound implies the restricted one (`NeedsOmegaTime.onPrograms`,
  `NeedsOmegaTimeT.onPrograms`, `NeedsOmegaT.onPrograms`, `QuestionOnT.onPrograms`), so a booked
  unrestricted proof keeps its status; a claim in the class is a claim (`ClaimT.of_onPrograms`).
* A restricted lower bound counts only with a solver **in the class** (`Model.ProgramsMet`): the
  class of no solver makes every lower bound true for no reason.

The reviewed table of the classes is `PROGRAM_CLASS` of `scripts/formalize.py`; the audit is
`proof/generator-preconditions-2026-11-06.md`. -/

/-- **The model restricted to the programs of the class `P`**: the algorithms are the programs
of `M` that satisfy `P`; the instances, the goal and every measure are those of `M`. -/
def Model.onPrograms (M : Model) (P : M.Algo → Prop) : Model where
  assumptions := M.assumptions
  World := M.World
  Algo := {alg : M.Algo // P alg}
  goal alg w := M.goal alg.1 w
  Solves alg w := M.Solves alg.1 w
  team := M.team
  size := M.size
  edges := M.edges
  degree := M.degree
  agents alg := M.agents alg.1
  colours alg := M.colours alg.1
  bits alg w := M.bits alg.1 w
  time alg w := M.time alg.1 w
  cost alg w := M.cost alg.1 w
  admits alg w := M.admits alg.1 w
  timeBounded alg w := M.timeBounded alg.1 w
  teamAt alg w := M.teamAt alg.1 w
  coloursAt alg w := M.coloursAt alg.1 w
  diameter := M.diameter
  minLabel := M.minLabel
  labelSpace := M.labelSpace
  realParam := M.realParam
  moves alg w := M.moves alg.1 w
  movesBounded alg w := M.movesBounded alg.1 w

@[simp] theorem Model.onPrograms_assumptions (M : Model) (P : M.Algo → Prop) :
    (M.onPrograms P).assumptions = M.assumptions := rfl

/-- **The class has a solver** (the non-vacuity witness of a restricted lower bound): some
program of the class is admitted on an instance and meets the goal on every instance it
admits. -/
def Model.ProgramsMet (M : Model) (P : M.Algo → Prop) : Prop :=
  ∃ alg : M.Algo, P alg ∧ (∃ w, M.admits alg w) ∧ ∀ w, M.admits alg w → M.Solves alg w

/-- The restricted model has a solver exactly when the class has one. -/
theorem Model.programsMet_iff (M : Model) (P : M.Algo → Prop) :
    M.ProgramsMet P ↔ ∃ alg : (M.onPrograms P).Algo, (∃ w, (M.onPrograms P).admits alg w) ∧
      ∀ w, (M.onPrograms P).admits alg w → (M.onPrograms P).Solves alg w :=
  ⟨fun ⟨alg, hP, hw, hs⟩ => ⟨⟨alg, hP⟩, hw, hs⟩, fun ⟨alg, hw, hs⟩ => ⟨alg.1, alg.2, hw, hs⟩⟩

/-- **The unrestricted `Ω` time bound implies the restricted one.** -/
theorem NeedsOmegaTime.onPrograms {M : Model} {f : M.World → ℕ} (h : NeedsOmegaTime M f)
    (P : M.Algo → Prop) : NeedsOmegaTime (M.onPrograms P) f :=
  fun alg hs => h alg.1 hs

/-- **The unrestricted `Ω` time bound (option A) implies the restricted one.** -/
theorem NeedsOmegaTimeT.onPrograms {M : Model} {f : M.World → ℕ} {Q : M.World → Prop}
    (h : NeedsOmegaTimeT M f Q) (P : M.Algo → Prop) : NeedsOmegaTimeT (M.onPrograms P) f Q :=
  fun alg hs => h alg.1 hs

/-- **The unrestricted `Ω` bound (option A) implies the restricted one.** -/
theorem NeedsOmegaT.onPrograms {M : Model} {μ : M.Algo → M.World → ℕ} {f : M.World → ℕ}
    {Q : M.World → Prop} (h : NeedsOmegaT M μ f Q) (P : M.Algo → Prop) :
    NeedsOmegaT (M.onPrograms P) (fun alg w => μ alg.1 w) f Q :=
  fun alg hs => h alg.1 hs

/-- **The unrestricted impossibility implies the restricted one.** -/
theorem QuestionOnT.onPrograms {M : Model} {Q : M.World → Prop} {a c b t : Bound M.World}
    (h : QuestionOnT M Q a c b t) (P : M.Algo → Prop) :
    QuestionOnT (M.onPrograms P) Q a c b t := by
  rintro ⟨alg, C, hin, hc, hb, ht, hs⟩
  refine h ⟨alg.1, C, hin, hc, hb, ?_, hs⟩
  cases t <;> exact ht

/-- **A claim in the class is a claim.** -/
theorem ClaimT.of_onPrograms {M : Model} {P : M.Algo → Prop} {a c b t : Bound M.World}
    (h : ClaimT (M.onPrograms P) a c b t) : ClaimT M a c b t := by
  obtain ⟨alg, C, hin, hc, hb, ht, hs⟩ := h
  refine ⟨alg.1, C, hin, hc, hb, ?_, hs⟩
  cases t <;> exact ht

/-- **Size-optimal teams** ([Dobrev2006Searching], "size-optimal generic solutions"): the team
of the program is at most `Δ + 1` on every instance it admits. -/
def TeamAtMostDegreeSucc (M : Model) (alg : M.Algo) : Prop :=
  ∀ w, M.admits alg w → M.teamAt alg w ≤ M.degree w + 1

/-- **Teams of at most `(2 − ε) Δ` agents** ([Balamohan2016Tokens], Theorem 3), for one
constant `ε > 0`, written as a ratio `p / q < 2`: on every instance it admits, the team of the
program is at most `(p / q) Δ`. -/
def TeamBelowTwiceDegree (M : Model) (alg : M.Algo) : Prop :=
  ∃ p q : ℕ, p < 2 * q ∧ ∀ w, M.admits alg w → q * M.teamAt alg w ≤ p * M.degree w

end MobilityMatters.Formalization
