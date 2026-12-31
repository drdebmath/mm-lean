module

public import Mathlib.Logic.Equiv.Set

@[expose] public section

/-!
# The coordinate permutation that permutes four directions sends `D i` to `D (τ i)`

Shared helper factored out of five `HypercubeUPath3Claw*` files (task #4950). Each of them defines
`sig hinj τ := τ.extendDomain (Equiv.ofInjective _ hinj)` (with `open Classical`) and proved
`sig_dir` by the same two lines; they now apply `SigDir.sig_dir_aux`, which is stated on the
unfolded definition, so every local `sig` specialises to it by `rfl`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no paper statement) | `SigDir.sig_dir_aux` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.SigDir

/-- **Extending a permutation of four directions.** For injective directions `D`, the permutation
of the `d` coordinates that permutes `D 0, …, D 3` as `τ` permutes `0, …, 3` (and fixes the other
coordinates) sends the direction `D i` to `D (τ i)`. The decidability instance of `Set.range D`
is a parameter, so the lemma applies whichever instance a file's `sig` picked up. -/
theorem sig_dir_aux {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    [DecidablePred fun l => l ∈ Set.range D]
    (τ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    τ.extendDomain (Equiv.ofInjective _ hinj) (D i) = D (τ i) := by
  have := Equiv.Perm.extendDomain_apply_image τ (Equiv.ofInjective _ hinj) i
  simpa [Equiv.ofInjective_apply] using this

end MobilityMatters.Survey.GatheringObliviousGraphs.SigDir
