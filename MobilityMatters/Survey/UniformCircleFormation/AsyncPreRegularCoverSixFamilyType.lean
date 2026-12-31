module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggardAnchor
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyTypeNorm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyTypePair

@[expose] public section

/-!
# n = 6 companion continuum: all supporting hexagons have one combinatorial type (#1204 piece U)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54, Lemma 5.2.31 pp. 54-55.
Subtask of #1204 (#1185 G2, handoff outline (i): uniqueness of the pairing from the cyclic order
of the six rays).

| Source | Lean name | Status |
| --- | --- | --- |
| every companion completion has a marked hexagon with the same orientation `φ0`, the same two still pairs on edges 0, 2 and the movers on edge 4 | `SixHexType`, `sixFamily_type` | PROVED (via `sixType_norm` #1299 and `sixType_pair` #1300, both proved) |
| two hexagons with the same two points on edge 0 and one point strictly inside both edge-0 lines have the same phase | `sixType_phase` | PROVED |

Proof of `sixFamily_type`. Some companion completion `T0` exists (else every radial completion
is a non-companion one, finite by `sixNonCompanion_finite`). Normalise its hexagon
(`sixType_norm`: marking 0, movers on edge 4, still points two each on edges 0, 2) and let `A1`,
`A2` be the still points on its edges 0, 2. For any companion `T`, normalise likewise; the still
points of edge 0 are the same (`sixType_pair`), so the two points of `A1` lie on edge 0 of both
hexagons; with the centre strictly inside both edge-0 lines, the outward unit normals agree
(`sixType_unit`: two unit vectors orthogonal to `c - d`, both positive on `c - z`), so the phases
agree modulo `2π` and `T`'s hexagon has phase `φ0` (`sixType_phase`). Then `A2` (not on edge 0)
lies on edge 2, the movers on edge 4.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The combinatorial type shared by all companion completions: the still points split as
`A1 ∪ A2` (two each) and every companion completion `T` has a marked hexagon `(o, ρ, φ0)` (marking
0) with `A1` on edge 0, `A2` on edge 2 and the moved points on edge 4. -/
def SixHexType (S M : Finset P) (φ0 : ℝ) (A1 A2 : Finset P) : Prop :=
  A1.card = 2 ∧ A2.card = 2 ∧ A1 ∪ A2 = S \ M ∧
    ∀ T ∈ sixCompanion S M, ∃ (o : P) (ρ : ℝ), IsMarkedSupporting T o ρ φ0 0 ∧
      (∀ x ∈ A1, x ∈ supEdge o ρ φ0 6 0) ∧ (∀ x ∈ A2, x ∈ supEdge o ρ φ0 6 2) ∧
      (∀ x ∈ T \ (S \ M), x ∈ supEdge o ρ φ0 6 4)

theorem sixType_inner (v : P) (x y : ℝ) : inner ℝ v (!₂[x, y] : P) = v 0 * x + v 1 * y := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Two unit vectors orthogonal to one nonzero vector, both positive on another vector, agree. -/
theorem sixType_unit {v w : P} {α β : ℝ} (hv : v ≠ 0)
    (h1 : inner ℝ v (!₂[Real.cos α, Real.sin α] : P) = 0)
    (h2 : inner ℝ v (!₂[Real.cos β, Real.sin β] : P) = 0)
    (h3 : 0 < inner ℝ w (!₂[Real.cos α, Real.sin α] : P))
    (h4 : 0 < inner ℝ w (!₂[Real.cos β, Real.sin β] : P)) :
    Real.cos α = Real.cos β ∧ Real.sin α = Real.sin β := by
  rw [sixType_inner] at h1 h2 h3 h4
  have hu := Real.cos_sq_add_sin_sq α
  have hu' := Real.cos_sq_add_sin_sq β
  set a := Real.cos α
  set b := Real.sin α
  set a' := Real.cos β
  set b' := Real.sin β
  have hx : (a * b' - a' * b) * v 0 = 0 := by linear_combination b' * h1 - b * h2
  have hy : (a * b' - a' * b) * v 1 = 0 := by linear_combination a * h2 - a' * h1
  have hcr : a * b' - a' * b = 0 := by
    by_contra hne
    apply hv
    have e0 := (mul_eq_zero.1 hx).resolve_left hne
    have e1 := (mul_eq_zero.1 hy).resolve_left hne
    ext i
    fin_cases i <;> simp [e0, e1]
  have hs : (a * a' + b * b') ^ 2 = 1 := by
    linear_combination (a' ^ 2 + b' ^ 2) * hu + hu' - (a * b' - a' * b) * hcr
  have hs' : (a * a' + b * b' - 1) * (a * a' + b * b' + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.1 hs' with h | h
  · have e : (a - a') ^ 2 + (b - b') ^ 2 = 0 := by linear_combination hu + hu' - 2 * h
    have ea : (a - a') ^ 2 = 0 := by linarith [sq_nonneg (a - a'), sq_nonneg (b - b')]
    have eb : (b - b') ^ 2 = 0 := by linarith [sq_nonneg (a - a'), sq_nonneg (b - b')]
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ea),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 eb)⟩
  · exfalso
    have e : (a + a') ^ 2 + (b + b') ^ 2 = 0 := by linear_combination hu + hu' + 2 * h
    have ea : (a + a') ^ 2 = 0 := by linarith [sq_nonneg (a + a'), sq_nonneg (b + b')]
    have eb : (b + b') ^ 2 = 0 := by linarith [sq_nonneg (a + a'), sq_nonneg (b + b')]
    have ea' : a' = -a := by linarith [pow_eq_zero_iff two_ne_zero |>.1 ea]
    have eb' : b' = -b := by linarith [pow_eq_zero_iff two_ne_zero |>.1 eb]
    rw [ea', eb'] at h4
    have : w 0 * -a + w 1 * -b = -(w 0 * a + w 1 * b) := by ring
    linarith

/-- Two hexagons whose edge 0 holds the same two distinct points, with one point strictly inside
both edge-0 lines, have the same phase modulo `2π`. -/
theorem sixType_phase {o o' z c d : P} {ρ ρ' φ φ' : ℝ} (hcd : c ≠ d)
    (hc : c ∈ supEdge o ρ φ 6 0) (hd : d ∈ supEdge o ρ φ 6 0)
    (hc' : c ∈ supEdge o' ρ' φ' 6 0) (hd' : d ∈ supEdge o' ρ' φ' 6 0)
    (hz : inner ℝ (z - o) (polyEdgesNormal φ 6 0) < ρ * Real.cos (Real.pi / 6))
    (hz' : inner ℝ (z - o') (polyEdgesNormal φ' 6 0) < ρ' * Real.cos (Real.pi / 6)) :
    polyVertex o' ρ' φ 6 = polyVertex o' ρ' φ' 6 := by
  have e1 := supUnique_sv_eq o ρ φ 6 0 hc
  have e2 := supUnique_sv_eq o ρ φ 6 0 hd
  have e3 := supUnique_sv_eq o' ρ' φ' 6 0 hc'
  have e4 := supUnique_sv_eq o' ρ' φ' 6 0 hd'
  simp only [Nat.cast_ofNat] at e1 e2 e3 e4
  have h1 : inner ℝ (c - d) (polyEdgesNormal φ 6 0) = 0 := by
    rw [show c - d = (c - o) - (d - o) by abel, inner_sub_left, e1, e2, sub_self]
  have h2 : inner ℝ (c - d) (polyEdgesNormal φ' 6 0) = 0 := by
    rw [show c - d = (c - o') - (d - o') by abel, inner_sub_left, e3, e4, sub_self]
  have h3 : 0 < inner ℝ (c - z) (polyEdgesNormal φ 6 0) := by
    rw [show c - z = (c - o) - (z - o) by abel, inner_sub_left, e1]
    linarith
  have h4 : 0 < inner ℝ (c - z) (polyEdgesNormal φ' 6 0) := by
    rw [show c - z = (c - o') - (z - o') by abel, inner_sub_left, e3]
    linarith
  obtain ⟨hcos, hsin⟩ : Real.cos (φ + Real.pi * (2 * ((0 : ℕ) : ℝ) + 1) / ((6 : ℕ) : ℝ)) =
      Real.cos (φ' + Real.pi * (2 * ((0 : ℕ) : ℝ) + 1) / ((6 : ℕ) : ℝ)) ∧
      Real.sin (φ + Real.pi * (2 * ((0 : ℕ) : ℝ) + 1) / ((6 : ℕ) : ℝ)) =
      Real.sin (φ' + Real.pi * (2 * ((0 : ℕ) : ℝ) + 1) / ((6 : ℕ) : ℝ)) :=
    sixType_unit (sub_ne_zero.2 hcd) h1 h2 h3 h4
  funext i
  have hφ : ∀ ψ : ℝ, ψ + 2 * Real.pi * (i : ℝ) / ((6 : ℕ) : ℝ) =
      (ψ + Real.pi * (2 * ((0 : ℕ) : ℝ) + 1) / ((6 : ℕ) : ℝ)) +
        (2 * Real.pi * i / 6 - Real.pi / 6) := fun ψ => by push_cast; ring
  simp only [polyVertex]
  rw [hφ φ, hφ φ', Real.cos_add _ (2 * Real.pi * i / 6 - Real.pi / 6),
    Real.cos_add _ (2 * Real.pi * i / 6 - Real.pi / 6),
    Real.sin_add _ (2 * Real.pi * i / 6 - Real.pi / 6),
    Real.sin_add _ (2 * Real.pi * i / 6 - Real.pi / 6), hcos, hsin]

/-- n = 6, class 4, infinitely many radial completions: all companion completions have the same
hexagon type. Proof route in the brief of #1204 piece U (empty cones around the centre). -/
theorem sixFamily_type {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) :
    ∃ (φ0 : ℝ) (A1 A2 : Finset P), SixHexType S M φ0 A1 A2 := by
  have hne : ∃ T0, T0 ∈ sixCompanion S M := by
    by_contra hno
    push Not at hno
    apply hinf
    refine (sixNonCompanion_finite h6 hC h4 hjob).subset ?_
    intro T hT
    exact ⟨hT, fun h => hno T ⟨hT, h⟩⟩
  obtain ⟨T0, hT0⟩ := hne
  obtain ⟨o0, ρ0, φ0, hM0, hm0, hx0, hc0, hc2, hin0⟩ := sixType_norm h6 hC h4 hjob hinf hT0
  refine ⟨φ0, (S \ M).filter (fun x => x ∈ supEdge o0 ρ0 φ0 6 0),
    (S \ M).filter (fun x => x ∈ supEdge o0 ρ0 φ0 6 2), hc0, hc2, ?_, ?_⟩
  · rw [← Finset.filter_or]
    refine Finset.filter_true_of_mem fun x hx => ?_
    by_cases h : x ∈ supEdge o0 ρ0 φ0 6 0
    · exact Or.inl h
    · exact Or.inr (not_not.1 (mt (hx0 x hx).2 h))
  · intro T hT
    obtain ⟨o, ρ, φ, hM, hm, hx, -, -, hin⟩ := sixType_norm h6 hC h4 hjob hinf hT
    have hpair : ∀ x ∈ S \ M, (x ∈ supEdge o0 ρ0 φ0 6 0 ↔ x ∈ supEdge o ρ φ 6 0) :=
      fun x hx => sixType_pair h6 hC h4 hjob hinf hT0 hT hM0 hM hm0 hm hx
    obtain ⟨c, d, hcd, hA⟩ := Finset.card_eq_two.1 hc0
    have hcA : c ∈ (S \ M).filter (fun x => x ∈ supEdge o0 ρ0 φ0 6 0) := by
      rw [hA]; exact Finset.mem_insert_self _ _
    have hdA : d ∈ (S \ M).filter (fun x => x ∈ supEdge o0 ρ0 φ0 6 0) := by
      rw [hA]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.mem_filter] at hcA hdA
    have hv : polyVertex o ρ φ0 6 = polyVertex o ρ φ 6 :=
      sixType_phase hcd hcA.2 hdA.2 ((hpair c hcA.1).1 hcA.2) ((hpair d hdA.1).1 hdA.2)
        (hin0 0) (hin 0)
    have hE : ∀ k, supEdge o ρ φ0 6 k = supEdge o ρ φ 6 k := fun k => by
      simp only [supEdge, hv]
    have hcard : T.card = 6 := by
      obtain ⟨⟨-, g, hinj, hTe, -⟩, -⟩ := hT
      rw [hTe, Finset.card_image_of_injOn hinj, h6]
    refine ⟨o, ρ, ?_, ?_, ?_, ?_⟩
    · have hv' : polyVertex o ρ φ0 T.card = polyVertex o ρ φ T.card := by rw [hcard]; exact hv
      unfold IsMarkedSupporting EdgePair EdgeEmpty at hM ⊢
      rw [hv']
      exact hM
    · intro x hxA
      rw [Finset.mem_filter] at hxA
      rw [hE]
      exact (hpair x hxA.1).1 hxA.2
    · intro x hxA
      rw [Finset.mem_filter] at hxA
      rw [hE]
      have h1 : x ∉ supEdge o0 ρ0 φ0 6 0 := fun h => ((hx0 x hxA.1).1 h) hxA.2
      have h2 : x ∉ supEdge o ρ φ 6 0 := fun h => h1 ((hpair x hxA.1).2 h)
      exact not_not.1 (mt (hx x hxA.1).2 h2)
    · intro x hxT
      rw [hE]
      exact hm x hxT

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
