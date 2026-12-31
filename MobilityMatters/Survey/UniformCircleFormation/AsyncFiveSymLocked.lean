module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedShape
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedWalkers
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedMiddle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTValid
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTNonconsec
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTUnsat

@[expose] public section

/-!
# Five robots in ASYNC: Locked case triggers the Bi finish rule

Source: Flocchini2017Uniform (arXiv), proof of Theorem 5.4.3, pp. 73-75 (symmetric case), with
§4.1-4.2. A locked five-point set on `SEC` with an axis is `a, b, c, c', b'` with `a` on the axis,
`b` on its target (`2π/5` from `a`) and `c` at `θ ∈ (π/2, π)`, `θ ≠ 4π/5`; its walkers are `b, b'`.
Moved to `SEC/3`, they relocate to the sector midpoints `θ/2`, `2π - θ/2` (non-consecutive), and
the consecutive analogous pair `c, c'` of the relocated set is unsatisfied: `FiveBiFinishCase`.

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_link_sym_locked_guard` | PROVED (from subtasks #1678-#1686) |
| shape of a symmetric five-point set | `fsl_axis_shape` (#1678) | PROVED (subtask) |
| targets of that set | `fsl_axis_targets` (#1679) | PROVED (subtask) |
| locked: `b` satisfied, `c` not | `fsl_locked_angles` (#1680) | PROVED (subtask) |
| walkers `{b, b'}` | `fsl_locked_walkers` (#1681) | PROVED (subtask) |
| principal relocation of `M` | `fsl_middle_reloc` (#1682) | PROVED (subtask) |
| relocated set Valid, SED | `fsl_T_valid` (#1683) | PROVED (subtask) |
| relocated set Bi-aperiodic | `fsl_T_bi` (#1684) | PROVED (subtask) |
| relocated pair non-consecutive | `fsl_T_nonconsec` (#1685) | PROVED (subtask) |
| consecutive analogous pair unsatisfied | `fsl_T_unsat` (#1686) | PROVED (subtask) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem five_link_sym_locked_guard {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P} (hv : IsAxis A v)
    (hl : IsLocked A) :
    let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
    FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M) := by
  obtain ⟨hcard, hS, hsec, -, -⟩ := h
  obtain ⟨a, b, c, β, θ, hA, ha, hb, hc, hc', hb', hβ, hβθ, hθ1, hθ2⟩ :=
    fsl_axis_shape hcard hS hsec hv
  obtain ⟨hta, hton, htb, htc, htc', htb'⟩ :=
    fsl_axis_targets hcard hS hsec hv hA ha hb hc hc' hb' hβ hβθ hθ1 hθ2
  obtain ⟨hβ5, hθ3⟩ := fsl_locked_angles hcard hS hsec hv hA ha hb hc hc' hb' hβ hβθ hθ1 hθ2
    hta hton htb htc htc' htb' hl
  subst hβ5
  have hW := fsl_locked_walkers hcard hS hsec hv hA ha hb hc hc' hb' hθ1 hθ2 hθ3 hl
  obtain ⟨hcM, hrM, hext, p, hpon, hp, hp', hPr⟩ :=
    fsl_middle_reloc hcard hS hsec hv hA ha hb hc hc' hb' hβ hβθ hθ1 hθ2
  intro M
  have hM : M = (A \ {b, reflect (center A) v b}) ∪
      ({b, reflect (center A) v b} : Finset P).image (antiFoot A) := by
    simp only [M, hW]
  rw [hM, hext, hPr]
  have hr := ft_radius_pos hS
  have haA : a ∈ A := by rw [hA]; simp
  have hcA : c ∈ A := by rw [hA]; simp
  have hao : dist a (center A) = radius A := hsec a haA
  have hco : dist c (center A) = radius A := hsec c hcA
  have hpo : dist p (center A) = radius A := hpon
  have hTdef : ({a, c, reflect (center A) v c} ∪ {p, reflect (center A) v p} : Finset P) =
      {a, p, c, reflect (center A) v c, reflect (center A) v p} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨hTc, hTv, hTo, hTr⟩ := fsl_T_valid hr hv.1 hao hpo hco ha hp hc hc' hp' hθ1 hθ2 hTdef
  have hbi := fsl_T_bi hr hv.1 hao hpo hco ha hp hc hc' hp' hθ1 hθ2 hθ3 hTdef hTc hTv hTo hTr
  refine ⟨hbi, ?_, fsl_T_nonconsec hr hv.1 hao hpo hco ha hp hc hc' hp' hθ1 hθ2 hTdef hTc hTv
    hTo hTr, fsl_T_unsat hr hv.1 hao hpo hco ha hp hc hc' hp' hθ1 hθ2 hθ3 hTdef hTc hTv hTo hTr hbi⟩
  have hne : p ≠ reflect (center A) v p := by
    intro he
    rw [← he, hp] at hp'
    linarith [Real.pi_pos]
  exact Finset.card_pair hne

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
