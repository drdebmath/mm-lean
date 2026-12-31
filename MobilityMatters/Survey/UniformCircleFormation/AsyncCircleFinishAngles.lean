module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FaComm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishSamesectorIff
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishOrderTransport

@[expose] public section

/-!
# UCF ASYNC (#1002 A): angles along a chord in an occupied sector

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 | `finish_sameSector_iff` | PROVED |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 | `finish_sector_segment` | PROVED |

Proof notes. Clockwise angles are cut at an external point `e`: `θ p = cw c e p`, and
`cw c p q = θ q - θ p` or `θ q - θ p + 2π` (`ucf_cw_ge`, `ucf_cw_lt`).
A main sector spans less than `π`: otherwise every external point lies strictly on one side of the
line through `c` and `x`, against `ft_antipodal`. On the chord `p • x + q • d` the complex vector
from the centre is `X * (p + q ω)` with `X * ω = D`; `p + q ω` stays in the slit plane with
argument between `arg ω` and `0` (`Complex.arg_mul`), and the intermediate value theorem on
`s ↦ arg ((1 - s) + s ω)` gives every intermediate angle.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The vector from `c` to `p` as a complex number (the argument of `argAt c p`). -/
def fa_z (c p : P) : ℂ := ⟨(p - c).ofLp 0, (p - c).ofLp 1⟩

/-- The vector from `c` to `c` itself is the zero vector, so its complex representative `fa_z c c` is `0`. -/
theorem fa_z_self (c : P) : fa_z c c = 0 := by
  apply Complex.ext <;> simp [fa_z]

/-- Under `hpq : p + q = 1`, `fa_z c` respects the affine combination `p • x + q • d`: the complex vector from `c` to the combination is `(p : ℂ) * fa_z c x + (q : ℂ) * fa_z c d`, checked coordinatewise using `hpq`. -/
theorem fa_z_comb (c x d : P) {p q : ℝ} (hpq : p + q = 1) :
    fa_z c (p • x + q • d) = (p : ℂ) * fa_z c x + (q : ℂ) * fa_z c d := by
  apply Complex.ext
  · simp [fa_z]
    linear_combination (c.ofLp 0) * hpq
  · simp [fa_z]
    linear_combination (c.ofLp 1) * hpq

/-- Being in the same main sector is symmetric: `SameSector c E x y` holds exactly when `SameSector c E y x` holds, since the definition is a disjunction of the two clockwise-order alternatives and `or_comm` swaps them. -/
theorem fa_comm {c : P} {E : Finset P} {x y : P} :
    SameSector c E x y ↔ SameSector c E y x :=
  sameSector_comm

/-- For `e ∈ E` and `x`, `y` ordered by `cw c e x ≤ cw c e y`, `x` and `y` lie in the same main sector of `E` around `c` if and only if no point `z ∈ E` has its clockwise angle from `e` in the closed interval between `cw c e x` and `cw c e y`: the sector between `x` and `y` contains no external point. -/
theorem fa_iff_le {c e : P} {E : Finset P} (he : e ∈ E) {x y : P}
    (hab : cw c e x ≤ cw c e y) :
    SameSector c E x y ↔ ∀ z ∈ E, cw c e z ∉ Set.Icc (cw c e x) (cw c e y) := by
  exact fsi_iff_le he hab

/-- If `x ≠ c` and `Q ≠ 0`, the clockwise angle from `x` to `y` about `c` is determined solely by the complex multiplier `Q` in `fa_z c y = fa_z c x * Q`: it is `-Complex.arg Q`, reduced modulo `2 * Real.pi` into the half-open interval starting at `0`. -/
theorem fa_cw_of_mul {c x y : P} {Q : ℂ} (hx : x ≠ c) (hQ : Q ≠ 0)
    (h : fa_z c y = fa_z c x * Q) :
    cw c x y = toIcoMod Real.two_pi_pos 0 (-Complex.arg Q) :=
  fot_cw_of_mul hx hQ h

/-- The core step, with the sector read clockwise from `x` to `d`. -/
theorem fa_core {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e x d : P} (he : e ∈ extPts S) (hx : x ≠ center S) (hd : d ≠ center S)
    (h1 : ∀ z ∈ extPts S, cw (center S) x d < cw (center S) x z) :
    cw (center S) e x ≤ cw (center S) e d ∧
    (∀ y ∈ segment ℝ x d, y ≠ center S ∧
        cw (center S) e y ∈ Set.Icc (cw (center S) e x) (cw (center S) e d)) ∧
    Set.Icc (cw (center S) e x) (cw (center S) e d) ⊆ (cw (center S) e) '' segment ℝ x d :=
  fot_fa_core hS hr he hx hd h1

/-- The unordered form of `fa_iff_le`: for `e ∈ E`, `x` and `y` lie in the same main sector of `E` around `c` if and only if no point `z ∈ E` has its clockwise angle from `e` in the closed interval between `cw c e x` and `cw c e y`, with the endpoints ordered by `min` and `max`. -/
theorem finish_sameSector_iff {c e : P} {E : Finset P} (he : e ∈ E) (x y : P) :
    SameSector c E x y ↔ ∀ z ∈ E,
      cw c e z ∉ Set.Icc (min (cw c e x) (cw c e y)) (max (cw c e x) (cw c e y)) := by
  exact fsi_sameSector_iff he x y

/-- For a nonempty set `S` of positive radius, with `e` an external point (`e ∈ extPts S`), `x` and `d` both different from `center S`, and `x`, `d` in the same main sector of `extPts S` around `center S`: every point of the segment `segment ℝ x d` is different from `center S` and lies in the same main sector as `x`, and the image of the segment under `cw (center S) e` is exactly the closed interval between `cw (center S) e x` and `cw (center S) e d`, endpoints ordered by `min` and `max`. -/
theorem finish_sector_segment {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e x d : P} (he : e ∈ extPts S) (hx : x ≠ center S) (hd : d ≠ center S)
    (hsector : SameSector (center S) (extPts S) x d) :
    (∀ y ∈ segment ℝ x d, y ≠ center S ∧ SameSector (center S) (extPts S) x y) ∧
      (cw (center S) e) '' (segment ℝ x d) =
        Set.Icc (min (cw (center S) e x) (cw (center S) e d))
          (max (cw (center S) e x) (cw (center S) e d)) :=
  fot_finish_sector_segment hS hr he hx hd hsector

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
