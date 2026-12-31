module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# A model with a class of instances outside the family (task #43, step 2a, 16 Nov 2026)

NOT GENERATED. An additive shape file (APPROVAL #43, 15 Nov 2026): nothing in `Framework/Core.lean`
or in `Model` changes.

Some impossibility results of the survey are stated on instances that the variant's model does
**not** admit: [Italiano2022Directed] Theorem 2 (p. 4) is an impossibility on digraphs that are not
strongly connected, while the directed engine admits only strongly connected instances
(`DirectedAgents.InstanceOk`). Rather than add a field to `Model` (which would change
`Framework/Core.lean` and every generated model), a model is **extended** with the class of the
instances outside the family that the result speaks of (`ModelWithClass.outside`); the model
itself (`ModelWithClass.toModel`) is unchanged, so every statement over it stays identical.

| Lean | reading | status |
|---|---|---|
| `ModelWithClass` | a model with a class `outside` of instances | definition |
| `ImpossibleOnClassT M` | the class is non-empty and no algorithm meets the goal on any of its instances | shape |
-/

namespace MobilityMatters.Formalization

/-- **A model with a class of instances outside the family**: the model `toModel`, unchanged,
and a class `outside` of its instances (typically instances that the model does not admit) on
which a result of the survey is stated. -/
structure ModelWithClass extends Model where
  /-- the class of instances outside the family that the result speaks of -/
  outside : World → Prop

/-- **Impossible on the class** (`\text{impossible}` with a precondition that leaves the
family): the class `M.outside` has an instance, and **no** algorithm meets the goal
(`M.Solves`) on **any** instance of the class. The shape does not read `admits`: the class is
the precondition, and its instances need not be admitted by the variant's model. The first
conjunct excludes the vacuous reading of an empty class. -/
def ImpossibleOnClassT (M : ModelWithClass) : Prop :=
  (∃ w, M.outside w) ∧ ∀ (alg : M.Algo) (w : M.World), M.outside w → ¬ M.Solves alg w

end MobilityMatters.Formalization
