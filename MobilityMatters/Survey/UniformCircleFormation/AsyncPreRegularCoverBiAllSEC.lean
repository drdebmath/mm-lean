module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiAllSECStruct
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiAllSECPairs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiAllSECCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiAllSECSed

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular Pre-regular sets with two strong classes on SEC (Lemma 5.2.17)

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.2.15, 5.2.16, 5.2.17 pp. 44-45, with
Lemma 5.2.1, Obs. 5.2.6, Lemmas 5.2.7-5.2.9, Obs. 5.2.13 and Obs. 4.1.1 (pp. 41-44). Subtask of
#1286 (#1128, #1108, Thm 5.2.19 case (a)).

Lemma 5.2.17: if `T` is both Biangular and Pre-regular (not Co-radial, as assumed throughout §5.2.3
p. 44) and two points on `SEC(T)` are not strongly analogous (different clockwise angle sequences
`alphaSeq`), then every point of `T` lies on `SEC(T)`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.17 (via Lemmas 5.2.15, 5.2.16) | `bi_preRegular_all_on_sec` | PROVED (via `bas_struct`, `bas_pairs`, `bas_core`, `bas_sed`, subtasks #1671-#1674) |

Proof (a different route from the paper's, analytic). Read `T` clockwise from `x`:
`z l = cwSeq T x l`. `bas_struct`: `z (l+2)` is `z l` rotated clockwise by `4π/n` about the centre,
and the points of even index are those with the angle sequence of `x`, so `y` has odd index.
`bas_pairs` (Lemmas 5.2.7, 5.2.15): the companion pairs are consecutive and lie on the marked edge
lines, visited clockwise. `bas_sed` (Obs. 4.1.1): the `SEC` points are in no open half-plane
through the centre. `bas_core` then gives every point on `SEC`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Lemma 5.2.17 (pp. 44-45): a Biangular Pre-regular set with two non-strongly-analogous points on
`SEC` has all its points on `SEC`. -/
theorem bi_preRegular_all_on_sec {T : Finset P} (h6 : 6 ≤ T.card) (hC : ¬ IsCoRadial T)
    (hc : center T ∉ T) (hH : ¬ IsHalfDisk T) (hB : IsBiangular T) (hpre : IsPreRegular T)
    {x y : P} (hx : x ∈ T) (hy : y ∈ T) (hxs : OnSEC T x) (hys : OnSEC T y)
    (hxy : alphaSeq T x ≠ alphaSeq T y) :
    ∀ p ∈ T, OnSEC T p := by
  obtain ⟨hev, hper, hmem, hcov, hpar, hgap, hrot⟩ := bas_struct h6 hC hc hH hB hx
  obtain ⟨o, h, ψ, q, hq, hin, hline, hsmall⟩ := bas_pairs h6 hC hc hH hB hpre hx
  obtain ⟨hle, hsec⟩ := bas_sed ⟨x, hx⟩
  obtain ⟨j, hj⟩ := hcov y hy
  have hjodd : Odd j := by
    rcases Nat.even_or_odd j with he | ho
    · exfalso
      apply hxy
      have hh := (hpar j).2 he
      rw [hj] at hh
      exact hh.symm
    · exact ho
  have hne : ∀ l, cwSeq T x l ≠ center T := by
    intro l hl
    apply hc
    rw [← hl]
    exact hmem l
  have hsec' : ∀ v : P, ∃ l, dist (cwSeq T x l) (center T) = radius T ∧
      0 ≤ inner ℝ (cwSeq T x l - center T) v := by
    intro v
    obtain ⟨p, hp, hpS, hpv⟩ := hsec v
    obtain ⟨l, hl⟩ := hcov p hp
    refine ⟨l, ?_, ?_⟩
    · rw [hl]; exact hpS
    · rw [hl]; exact hpv
  have hz0 : dist (cwSeq T x 0) (center T) = radius T := hxs
  have hzj : dist (cwSeq T x j) (center T) = radius T := by rw [hj]; exact hys
  have hall := bas_core (z := cwSeq T x) (c := center T) (o := o) (N := T.card) (q := q)
    (i := 0) (j := j) (R := radius T) (h := h) (ψ := ψ) h6 hev hq hper hne
    (fun l => hle _ (hmem l)) hrot hgap hin hline hsmall hsec' (by decide) hjodd hz0 hzj
  intro p hp
  obtain ⟨l, hl⟩ := hcov p hp
  rw [← hl]
  exact hall l

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
