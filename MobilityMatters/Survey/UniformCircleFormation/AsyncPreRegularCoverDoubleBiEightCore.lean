module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightStill
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightLead
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightFlat

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the n = 8 Double-biangular completions (Lemma 5.2.21)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.21 pp. 48-49 (n = 8: the robots
`c, d, g, h` of one analogy class stay on SEC; the formable Pre-regular configurations in which
`c, d` are companions put the movers `a, b, e, f` on closed segments `A, B, E, F`, mirror and
centrally symmetric about the centre `x`; the family is one-parameter), Lemmas 5.2.3, 5.2.7,
Obs. 5.2.13. Subtask of #1282 (#1127, #1109).

Definitions used by the n = 8 class rule `Ck8 S = pcritOf (d8_sel S)` of #1282:
`d8_seg` is `segCompletions` of `AsyncPreRegularCoverDoubleBiFinite` verbatim (that file cannot be
imported here: it imports #1282); `d8_lead` is the least distance of a moving point of `T` (a point
of `T` outside the still set `S \ M`) to the endpoint of its trajectory (`foot`, `dir = true`;
`antiFoot`, `dir = false`), `d8_flat` says all moving points of `T` are at the same such distance,
`d8_nc` is the non-companion predicate of `dbf_noncomp_finite` (Lemma 5.2.20). `d8_sel S` selects,
among the completions of the cautious job of `S`, the non-companion ones, those whose lead equals
the current lead of `S` (paper: the critical set `{a(t), b2, c, d, e1, f1, g, h}` built from the
mover `a` closest to the endpoint), and the flat ones (paper: `{a*, b*, c, d, e*, f*, g, h}`).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.2.1 trajectories / Lemma 5.2.21 selection | `d8_end`, `d8_seg`, `d8_lead`, `d8_flat`, `d8_nc`, `d8_selOf`, `d8_sel` | DEFINITION |
| Lemma 5.2.21 (companion completions: finitely many with given lead, or flat) | `d8_comp_finite` | PROVED from `d8_still_symm` (#1824), `d8_lead_fin` (#1825), `d8_flat_fin` (#1826) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- End point of the trajectory of the point `x` of `S`: `foot S x` when `dir = true`, `antiFoot S x` when `dir = false`. -/
def d8_end (S : Finset P) (dir : Bool) (x : P) : P := if dir then foot S x else antiFoot S x

/-- Completions of `S` in which only the points of `M` move: the set of Pre-regular finsets `T` that are the image of `S` under a map `g` injective on `S`, with `g x = x` for every `x ∈ S \ M` and `g x` on the closed segment from `x` to `d8_end S dir x` for every `x ∈ M`. This is `segCompletions` of `AsyncPreRegularCoverDoubleBiFinite`, restated here. -/
def d8_seg (S M : Finset P) (dir : Bool) : Set (Finset P) :=
  {T | IsPreRegular T ∧ ∃ g : P → P, Set.InjOn g S ∧ T = S.image g ∧
    (∀ x ∈ S, x ∉ M → g x = x) ∧
    ∀ x ∈ M, g x ∈ segment ℝ x (if dir then foot S x else antiFoot S x)}

/-- Lead of `T` relative to `S` and `M`: the least distance `dist y (d8_end S dir y)` over the moving points `y ∈ T \ (S \ M)`, as an element of `WithTop ℝ` (`⊤` when there is no moving point). -/
def d8_lead (S M : Finset P) (dir : Bool) (T : Finset P) : WithTop ℝ :=
  ((T \ (S \ M)).image fun y => dist y (d8_end S dir y)).min

/-- `T` is flat: all moving points `y ∈ T \ (S \ M)` of `T` are at the same distance `dist y (d8_end S dir y)` from the endpoint of their trajectory. -/
def d8_flat (S M : Finset P) (dir : Bool) (T : Finset P) : Prop :=
  ∀ y ∈ T \ (S \ M), ∀ z ∈ T \ (S \ M), dist y (d8_end S dir y) = dist z (d8_end S dir z)

/-- Non-companion predicate of `dbf_noncomp_finite` (Lemma 5.2.20): there are a centre `o`, radius `ρ`, phase `φ` and offset `pm` such that `T` is marked supporting (`IsMarkedSupporting T o ρ φ pm`) and no two distinct non-moving points `p, q ∈ S \ M` lie on the same supporting edge `supEdge o ρ φ T.card (2 * i + pm)`, for any `i`. -/
def d8_nc (S M T : Finset P) : Prop :=
  ∃ (o : P) (ρ φ : ℝ) (pm : ℕ), IsMarkedSupporting T o ρ φ pm ∧
    ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
      p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q

def d8_selOf (S M : Finset P) (dir : Bool) : Set (Finset P) :=
  {T | T ∈ d8_seg S M dir ∧
    (d8_nc S M T ∨ d8_lead S M dir T = d8_lead S M dir S ∨ d8_flat S M dir T)}

def d8_sel (S : Finset P) : Set (Finset P) :=
  (cautiousJob stdWalker stdFinish S).elim ∅ fun o => d8_selOf S o.2 o.1

theorem d8_comp_finite {S M : Finset P} (dir : Bool) (h8 : S.card = 8) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hH : ¬ IsHalfDisk S) (hMS : M ⊆ S)
    (hMc : ∃ z ∈ S, M = analogyClass S z) (hF : ∀ x ∈ S, x ∉ M → OnSEC S x) :
    {T : Finset P | T ∈ pfsComp S M ∧ center T = center S ∧ radius T = radius S ∧
      ¬ d8_nc S M T ∧ (d8_lead S M dir T = d8_lead S M dir S ∨ d8_flat S M dir T)}.Finite := by
  obtain ⟨hK, hsym⟩ := d8_still_symm h8 hC h2 hMS hMc hF
  refine ((d8_lead_fin dir h8 hH hMS hK (d8_lead S M dir S)).union
    (d8_flat_fin dir h8 hH hMS hK hsym)).subset ?_
  rintro T ⟨hT, -, -, hnc, hl | hf⟩
  · exact Or.inl ⟨hT, hnc, hl⟩
  · exact Or.inr ⟨hT, hnc, hf⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
