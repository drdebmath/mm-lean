module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSub

@[expose] public section

/-!
# Uniform circle formation: `E(S)` determines the smallest enclosing disk

Shared helper for the ASYNC files (`fr_sed_super`, `ft_sed_super`, `au_sed_super`,
`na_sed_super` are thin applications of it). The smallest enclosing disk of `S` is passed as a
hypothesis, so each caller supplies its own `isSED_center` (or `su_isSED_center`) and this file
needs no import above `FrSedSub`.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 p. 19 (SED), engine support | `ucf_sed_super` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- `E(S)` determines `SED(S)`: if `(center S, radius S)` is a smallest enclosing disk of `S`,
then any set `T` between `E(S)` and that disk has the same smallest enclosing disk. -/
theorem ucf_sed_super {S T : Finset P} (h : IsSED S (center S) (radius S)) (hE : extPts S ⊆ T)
    (hT : ∀ t ∈ T, dist t (center S) ≤ radius S) : IsSED T (center S) (radius S) := by
  classical
  have hEs := ucf_sed_sub h (Finset.filter_subset _ S)
    (fun x hx hd => Finset.mem_filter.2 ⟨hx, hd⟩)
  exact ⟨hT, fun c' ρ' hcov => hEs.2 c' ρ' fun x hx => hcov x (hE hx)⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
