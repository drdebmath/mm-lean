module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom

@[expose] public section

/-!
# SED centre shift (#771 piece L1)

A plane fact for the crash-tolerant gathering route of hub task #771 ([Pattanayak2019Crash],
Alg. 3 / Thm 2; contract of 8 Dec 2026). It is not a numbered result of the paper: it is the step
that bounds how far the centre of the smallest enclosing disk (SED) can lie from any disk that
covers the robots, in terms of the drop of the squared radius.

If every point of `S` lies within `ρ` of `c` and `(c', ρ')` is the smallest enclosing disk of `S`
(`IsSED S c' ρ'`, AsyncCircleClasses §4.1), then `dist c c' ^ 2 ≤ 2 * (ρ ^ 2 - ρ' ^ 2)`. In
particular `ρ' ≤ ρ`, and a covering disk whose radius is close to `ρ'` has its centre close to the
SED centre. The planned phase-Z potential of #771 (pieces L2/L4, not yet written; see
`Survey/Gathering/Rows/Crash.lean`) is to use it to turn a decrease of the radius into control of
the SED centre.

| Source | Lean name | Status |
| --- | --- | --- |
| #771 route, piece L1 (centre-shift bound; no paper number) | `sed_shift` | PROVED |

Proof: the midpoint `m = (c + c') / 2` satisfies, by the parallelogram law,
`dist x m ^ 2 = (dist x c ^ 2 + dist x c' ^ 2) / 2 - dist c c' ^ 2 / 4
  ≤ (ρ ^ 2 + ρ' ^ 2) / 2 - dist c c' ^ 2 / 4` for every `x ∈ S`; minimality of `ρ'` then gives
`ρ' ^ 2 ≤ (ρ ^ 2 + ρ' ^ 2) / 2 - dist c c' ^ 2 / 4`. This is the argument of `isSED_unique`
(AsyncCircleFrameGeom) with one disk replaced by an arbitrary covering disk. Imports only
AsyncCircleFrameGeom (for `IsSED`, `isSED_nonempty`). Axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace MobilityMatters.Survey.Gathering.CrashSecShift

open MobilityMatters.Plane MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- **SED centre shift.** If `hin` says the closed disk of centre `c` and radius `ρ` contains
every point of `S`, and `h'` says `(c', ρ')` is a smallest enclosing disk of `S` (every point within
`ρ'` of `c'`, and `ρ'` at most the radius of any covering disk), then the squared distance between
the two centres is at most twice the drop of the squared radius:
`dist c c' ^ 2 ≤ 2 * (ρ ^ 2 - ρ' ^ 2)`.

`S` is nonempty by `isSED_nonempty h'`, so `ρ' ≥ 0`; no sign hypothesis on `ρ` is needed (it
follows from `hin` at a point of `S`). Taking `ρ = ρ'` gives `c = c'`, the centre part of
`isSED_unique`.

Proof: every `x ∈ S` is within `√((ρ ^ 2 + ρ' ^ 2) / 2 - dist c c' ^ 2 / 4)` of the midpoint of
`c` and `c'` (parallelogram law, step `key`); minimality of `ρ'` bounds `ρ'` by that radius
(`hmin`), and squaring gives the claim. Role: piece L1 of the #771 phase-Z potential. -/
theorem sed_shift {S : Finset P} {c c' : P} {ρ ρ' : ℝ} (hin : ∀ x ∈ S, dist x c ≤ ρ)
    (h' : IsSED S c' ρ') : dist c c' ^ 2 ≤ 2 * (ρ ^ 2 - ρ' ^ 2) := by
  obtain ⟨x0, hx0⟩ := isSED_nonempty h'
  have key : ∀ x ∈ S, dist x ((2⁻¹ : ℝ) • (c + c')) ^ 2 ≤
      (ρ ^ 2 + ρ' ^ 2) / 2 - dist c c' ^ 2 / 4 := by
    intro x hx
    have h1 := hin x hx
    have h2 := h'.1 x hx
    have hpl := parallelogram_law_with_norm ℝ (x - c) (x - c')
    have e1 : x - (2⁻¹ : ℝ) • (c + c') = (2⁻¹ : ℝ) • ((x - c) + (x - c')) := by module
    have e2 : (x - c) - (x - c') = c' - c := by abel
    rw [e2, ← dist_eq_norm c' c, dist_comm c' c, ← dist_eq_norm x c, ← dist_eq_norm x c'] at hpl
    rw [dist_eq_norm, e1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have n1 : 0 ≤ dist x c := dist_nonneg
    have n2 : 0 ≤ dist x c' := dist_nonneg
    nlinarith [mul_le_mul h1 h1 n1 (le_trans n1 h1), mul_le_mul h2 h2 n2 (le_trans n2 h2)]
  have hX : 0 ≤ (ρ ^ 2 + ρ' ^ 2) / 2 - dist c c' ^ 2 / 4 := le_trans (sq_nonneg _) (key x0 hx0)
  have hmin := h'.2 ((2⁻¹ : ℝ) • (c + c')) (Real.sqrt ((ρ ^ 2 + ρ' ^ 2) / 2 - dist c c' ^ 2 / 4))
    (fun x hx => by
      rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist x ((2⁻¹ : ℝ) • (c + c')))]
      exact Real.sqrt_le_sqrt (key x hx))
  have hρ0 : 0 ≤ ρ' := le_trans dist_nonneg (h'.1 x0 hx0)
  have hsq := Real.sq_sqrt hX
  nlinarith [mul_le_mul hmin hmin hρ0 (Real.sqrt_nonneg _)]

end MobilityMatters.Survey.Gathering.CrashSecShift
