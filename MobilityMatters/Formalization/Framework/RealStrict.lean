module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# Strict real lower bounds (`RNeeds.strict`)

Hub task 386 (from the acceptance ruling of task 224, item 3).  Some lower bounds of the
survey's search families are **strict per algorithm**: "the evacuation time of *any* algorithm
… is *strictly bigger* than `B`".  `RNeeds M B` (`Framework/Real.lean`) reads a lower bound as a
supremum, "the measure comes arbitrarily close to `B`", and `RNeeds.attained M B` as "some
instance has a measure of at least `B`"; neither says *strictly more* than `B`.  This file adds
that shape.

## The shape

`RNeeds.strict M B`: every algorithm that meets the goal in every admitted instance has an
admitted instance whose real measure is **strictly above** `B`.  For a measure read as the
worst case over the admitted instances (the adversary places the exit), this is exactly
"the supremum of the measure is strictly above `B`": the supremum exceeds `B` if and only if
some instance exceeds `B`.

It is **new**: it is not derivable from `RNeeds` or `RNeeds.attained` (an algorithm whose
measure is `B` in every instance satisfies both for `B`, and not `RNeeds.strict` for `B`).
It implies both (`RNeeds.attained_of_strict`, `RNeeds.of_strict`).

## Table

| Source | Lean name | Status |
|---|---|---|
| shape of a strict lower bound (e.g. [Georgiou2022Asymmetric] Thm 12, p. 12) | `RNeeds.strict` | definition |
| strict implies attained | `RNeeds.attained_of_strict` | PROVED |
| strict implies the supremum reading | `RNeeds.of_strict` | PROVED |
| a strict bound holds for every smaller value | `RNeeds.strict.mono` | PROVED |
| a constant measure `B` refutes the strict bound at `B` | `RNeeds.not_strict_of_const` | PROVED |

The restatement of the row `Claims.evacuation.obligation_lb_Georgiou2022Asymmetric_disk_two_sr_0`
with this shape was applied at the coordinator's step 2b of task 386 (25 Nov 2026, `STRICT_LOWER` in
`scripts/formalize.py`); the row is STATED ONLY.  This file proves no row.
-/

namespace MobilityMatters.Formalization

/-- **A strict lower bound on a real measure, per algorithm**: every algorithm that meets the
goal in every admitted instance has an admitted instance in which its real measure is
strictly above `B` -- equivalently, the supremum of its measure over the admitted instances is
strictly above `B`.  This is the reading of "the evacuation time of any algorithm is strictly
bigger than `B`" ([Georgiou2022Asymmetric] Theorem 12). -/
def RNeeds.strict (M : Model) (B : ℝ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
    ∃ w : M.World, M.admits alg w ∧ B < M.cost alg w

/-- **A strict lower bound is attained**: an instance whose measure is strictly above `B`
has a measure of at least `B`. -/
theorem RNeeds.attained_of_strict {M : Model} {B : ℝ} (h : RNeeds.strict M B) :
    RNeeds.attained M B := by
  intro alg hsol
  obtain ⟨w, -, hw⟩ := h alg hsol
  exact ⟨w, hw.le⟩

/-- **A strict lower bound is a supremum lower bound** (`RNeeds`). -/
theorem RNeeds.of_strict {M : Model} {B : ℝ} (h : RNeeds.strict M B) : RNeeds M B :=
  RNeeds.of_attained (RNeeds.attained_of_strict h)

/-- **A strict lower bound holds for every smaller value.** -/
theorem RNeeds.strict.mono {M : Model} {B B' : ℝ} (h : RNeeds.strict M B) (hB : B' ≤ B) :
    RNeeds.strict M B' := by
  intro alg hsol
  obtain ⟨w, hadm, hw⟩ := h alg hsol
  exact ⟨w, hadm, lt_of_le_of_lt hB hw⟩

/-- **A measure equal to `B` everywhere refutes the strict bound at `B`**: if some algorithm
meets the goal in every admitted instance and has measure exactly `B` in every instance, then
`RNeeds.strict M B` fails (while `RNeeds.attained` holds for that algorithm at `B`).  So the
strict shape is not derivable from `RNeeds.attained` or `RNeeds`. -/
theorem RNeeds.not_strict_of_const {M : Model} {B : ℝ} (alg : M.Algo)
    (hsol : ∀ w : M.World, M.admits alg w → M.Solves alg w)
    (hc : ∀ w : M.World, M.cost alg w = B) : ¬ RNeeds.strict M B := by
  intro h
  obtain ⟨w, -, hw⟩ := h alg hsol
  rw [hc w] at hw
  exact lt_irrefl _ hw

end MobilityMatters.Formalization
