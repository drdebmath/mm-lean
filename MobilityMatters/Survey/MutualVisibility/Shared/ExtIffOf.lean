module

public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Shared helper: equal filtered finsets give equivalent predicates (hub task #5132)

Status: PROVED. No survey claim. Factors the identical proof of
`Hull.Quiet.ext_iff_of` and `Hull.Spread.ext_iff_eq` (extreme sets of two configurations are
`Finset.univ.filter` of `ExtIn`).

| source | Lean name | status |
|---|---|---|
| equal filtered sets give equivalent predicates | `iff_of_filter_eq` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

/-- If two predicates cut out the same subset of a finite type, they are equivalent. -/
theorem iff_of_filter_eq {ι : Type*} [Fintype ι] (p q : ι → Prop) [DecidablePred p]
    [DecidablePred q] (h : Finset.univ.filter p = Finset.univ.filter q) (i : ι) :
    p i ↔ q i := by
  constructor
  · intro hi
    have hm : i ∈ Finset.univ.filter p := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [h] at hm
    exact (Finset.mem_filter.1 hm).2
  · intro hi
    have hm : i ∈ Finset.univ.filter q := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [← h] at hm
    exact (Finset.mem_filter.1 hm).2

end MobilityMatters.Survey.MutualVisibility.Shared
