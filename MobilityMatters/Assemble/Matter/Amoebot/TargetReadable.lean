module

public import MobilityMatters.Assemble.Matter.Amoebot

@[expose] public section

/-!
# Programmable matter: target-readable programs (engine finding TB1)

Hub task 1406 (Step-1 contract of 11 Dec 2026, item D1, approved by the coordinator the same
day; audit #317, contract-317.md finding 1, engine finding TB1).  A `MatterProgram` has no
target field and `toAlgorithm p n` reads only `p` and `n` (`Amoebot/Base.lean`), and
`Readings.runAdmissible` reads only `w.init` and the environment (`Amoebot.lean`): the admitted
runs of a program do not depend on the target.  So no program solves two admitted instances with
one start whose targets cannot both be met by one run (`not_solves_both`), and a claim whose class
lets the target vary over such a pair is false (`claimT_false_of_target_blind`,
`claimTOn_false_of_target_blind`).

The papers' programs read the target: in [Derakhshandeh2016Universal] the leader stores the
constant-size shape S in its constant memory (p. 291), so the program, its number of states and
its `O`-constant depend on S.  This file makes that reading available **additively**, without
changing `Base.lean` or `Amoebot.lean` (every existing model stays identical): a claim made per
target, `∀ S, G S → ClaimTOn M (Q S) …`, is exactly a **target-readable** program, a family of
algorithms and constants indexed by the target that meets every class instance
(`perTarget_iff_targetReadable`); the program that reads the target of its instance and runs the
member for it meets the goal on every covered instance (`TargetReadable.solves`).

| source | Lean | status |
|---|---|---|
| TB1: admitted runs do not read the target | `runAdmissible_target_indep`, `solves_withTarget_iff` | PROVED |
| TB1: no program solves two instances with one start and incompatible targets | `not_solves_both` | PROVED |
| TB1: a target-uniform claim over such a pair is false | `claimT_false_of_target_blind`, `claimTOn_false_of_target_blind` | PROVED |
| the program reads the target (the leader stores S, p. 291) | `TargetReadable`, `perTarget_iff_targetReadable`, `TargetReadable.solves` | DEFINED / PROVED |

The restated rows of the variant `universal` (R1 `∀ S, UniversalTarget S → ∃ n₀, ClaimTOn …`,
R2 `∀ S, … → ∀ n₀, NeedsOmegaTimeT …`) use this per-target reading; they stay CONDITIONAL on hub
task 144 (engine finding E1: no communication) and are not booked here.
-/

namespace MobilityMatters.Assemble.Matter.Amoebot

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter

/-! ## The admitted runs do not read the target -/

/-- **TB1, runs**: the admitted runs of a program on an instance and on the same instance with
another target are the same runs. -/
theorem runAdmissible_target_indep (R : Readings) {k q : ℕ} (p : MatterProgram k q)
    (w : MatterInstance) (S : Set Node)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) :
    R.runAdmissible p { w with target := S } e ↔ R.runAdmissible p w e := Iff.rfl

/-- **TB1, correctness**: a program solves the instance with another target exactly when it has
an admitted run on the start and every admitted run of the start meets the condition, the
movement and the task for the other target. -/
theorem solves_withTarget_iff (R : Readings) {k q : ℕ} (p : MatterProgram k q)
    (w : MatterInstance) (S : Set Node) :
    R.solves p { w with target := S } ↔
      (∃ e, R.runAdmissible p w e) ∧
        ∀ e, R.runAdmissible p w e →
          R.conn p.bound (fun t => occupiedNodes (fun i => (e.conf t i).1.1)) ∧
          R.mov _ (fun t i => (e.conf t i).1.1) ∧ R.task _ _ p { w with target := S } e :=
  Iff.rfl

/-- **TB1**: no algorithm of an assembled amoebot model solves both an instance and the same
instance with the target `S`, when no admitted run meets the task for both targets. -/
theorem not_solves_both (ax : MatterAxes) (g : MatterGoal) (P : Parts)
    (u : (assembleT ax g P).Algo) (w : MatterInstance) (S : Set Node)
    (hdis : ∀ {k q : ℕ} (p : MatterProgram k q)
      (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)),
      P.readings.runAdmissible p w e → P.goal.task p w e →
        P.goal.task p { w with target := S } e → False) :
    ¬ ((assembleT ax g P).Solves u w ∧ (assembleT ax g P).Solves u { w with target := S }) := by
  rintro ⟨h1, h2⟩
  have h1' : P.readings.solves (Uniform.run (setParticles P) u w.n).2.2.1 w := h1
  have h2' : P.readings.solves (Uniform.run (setParticles P) u w.n).2.2.1
      { w with target := S } := h2
  obtain ⟨⟨e, he⟩, hall⟩ := h1'
  exact hdis _ e he (hall e he).2.2 (h2'.2 e he).2.2

/-- **TB1, claims**: a claim with the team class `finite` is false over an assembled amoebot
model as soon as an instance and the same instance with the target `S` are both admitted and no
admitted run meets the task for both. -/
theorem claimT_false_of_target_blind (ax : MatterAxes) (g : MatterGoal) (P : Parts)
    (w : MatterInstance) (S : Set Node)
    (hw : ∀ u, (assembleT ax g P).admits u w)
    (hw' : ∀ u, (assembleT ax g P).admits u { w with target := S })
    (hdis : ∀ {k q : ℕ} (p : MatterProgram k q)
      (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)),
      P.readings.runAdmissible p w e → P.goal.task p w e →
        P.goal.task p { w with target := S } e → False)
    (c b t : Bound (assembleT ax g P).World) :
    ¬ ClaimT (assembleT ax g P) Bound.finite c b t := by
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact not_solves_both ax g P u w S hdis
    ⟨hall w ⟨hw u, trivial⟩, hall { w with target := S } ⟨hw' u, trivial⟩⟩

/-- **TB1, claims on a class**: the same for a class `Q` holding both instances. -/
theorem claimTOn_false_of_target_blind (ax : MatterAxes) (g : MatterGoal) (P : Parts)
    (Q : MatterInstance → Prop) (w : MatterInstance) (S : Set Node)
    (hw : ∀ u, (assembleT ax g P).admits u w)
    (hw' : ∀ u, (assembleT ax g P).admits u { w with target := S })
    (hQ : Q w) (hQ' : Q { w with target := S })
    (hdis : ∀ {k q : ℕ} (p : MatterProgram k q)
      (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)),
      P.readings.runAdmissible p w e → P.goal.task p w e →
        P.goal.task p { w with target := S } e → False)
    (c b t : Bound (assembleT ax g P).World) :
    ¬ ClaimTOn (assembleT ax g P) Q Bound.finite c b t := by
  rintro ⟨u, C, -, -, -, -, hall⟩
  exact not_solves_both ax g P u w S hdis
    ⟨hall w ⟨⟨hw u, trivial⟩, hQ⟩, hall { w with target := S } ⟨⟨hw' u, trivial⟩, hQ'⟩⟩

/-! ## Target-readable programs -/

/-- **A target-readable program** for the targets `G` and the classes `Q S`: for every target
`S` with `G S`, an algorithm `A S` and an `O`-constant `C S` that meet the goal and the bounds on
every covered instance of the class `Q S` (and the class has one).  With `Q S w` forcing the
target of `w` to be `S`, the program that reads the target of its instance and runs `A` for it is
the papers' program whose leader stores the target ([Derakhshandeh2016Universal], p. 291). -/
def TargetReadable (M : Model) (G : Set Node → Prop) (Q : Set Node → M.World → Prop)
    (a c b t : Bound M.World) : Prop :=
  ∃ (A : ∀ S, G S → M.Algo) (C : ∀ S, G S → ℕ), ∀ S (hS : G S),
    MeetsOn M (fun w => Covers M a (C S hS) (A S hS) w ∧ Q S w) c b t (A S hS)

/-- **Per-target claims are target-readable programs**: a claim made for each target (the
target fixed in the class, the algorithm and the constant chosen per target) is the same as one
target-indexed family of algorithms and constants. -/
theorem perTarget_iff_targetReadable (M : Model) (G : Set Node → Prop)
    (Q : Set Node → M.World → Prop) (a c b t : Bound M.World) :
    (∀ S, G S → ClaimTOn M (Q S) a c b t) ↔ TargetReadable M G Q a c b t := by
  constructor
  · intro h
    have h' : ∀ S, G S → ∃ alg : M.Algo, ∃ C : ℕ,
        MeetsOn M (fun w => Covers M a C alg w ∧ Q S w) c b t alg := h
    choose A C hAC using h'
    exact ⟨A, C, hAC⟩
  · rintro ⟨A, C, h⟩ S hS
    exact ⟨A S hS, C S hS, h S hS⟩

/-- **The target-reading program solves every covered instance**: on an instance `w` whose
target `tgt w` is in `G`, the member for `tgt w` meets the goal when `w` is in its class. -/
theorem TargetReadable.solves {M : Model} {G : Set Node → Prop} {Q : Set Node → M.World → Prop}
    {a c b t : Bound M.World} (tgt : M.World → Set Node)
    (A : ∀ S, G S → M.Algo) (C : ∀ S, G S → ℕ)
    (h : ∀ S (hS : G S),
      MeetsOn M (fun w => Covers M a (C S hS) (A S hS) w ∧ Q S w) c b t (A S hS))
    (w : M.World) (hG : G (tgt w))
    (hw : Covers M a (C (tgt w) hG) (A (tgt w) hG) w ∧ Q (tgt w) w) :
    M.Solves (A (tgt w) hG) w :=
  (h (tgt w) hG).2.2.2.2 w hw

end MobilityMatters.Assemble.Matter.Amoebot
