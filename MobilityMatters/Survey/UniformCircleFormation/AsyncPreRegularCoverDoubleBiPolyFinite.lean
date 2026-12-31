module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiAdj
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiDegen
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiZeros

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.2.20, finitely many supporting polygons (non-companion case)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.20 pp. 46-47 (with Lemma 5.2.3,
Lemma 5.2.7, Obs. 5.2.13). Subtask of #1281 (#1127, #1109).

Proof: fix two clockwise-consecutive still points `p`, `q = cwNext S p` (`dbf_still_adj`, #1675).
For a completion `T` with centred marked supporting polygon `(c, ρ, φ, pm)`, `p` and `q` lie on
marked edges `A`, `B` (`supUnique_cover`), so `⟪p - c, N_φ(A)⟫ = ρ cos(π/n) = ⟪q - c, N_φ(B)⟫`.
The equation in the phase is not identically satisfied (`dbf_degenerate`, #1676, the paper's
case `p0q0 = p1q1`), hence has finitely many solutions in `[0, 2π)` (`dbf_zeros_finite`, #1677);
the phase reduced mod `2π` is one of them, and `ρ = ⟪p - c, N_φ(A)⟫ / cos(π/n)`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.20 (non-companion case: finitely many centred supporting polygons) | `dbf_poly_finite` | PROVED (via subtasks #1675 `dbf_still_adj`, #1676 `dbf_degenerate`, #1677 `dbf_zeros_finite`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Polygon vertices are unchanged by a phase shift of a multiple of `2π`. -/
theorem dbf_vertex_shift (o : P) (ρ φ : ℝ) (k : ℤ) (n i : ℕ) :
    polyVertex o ρ (φ + (k : ℝ) * (2 * Real.pi)) n i = polyVertex o ρ φ n i := by
  unfold polyVertex
  rw [show φ + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi * (i : ℝ) / (n : ℝ) =
      (φ + 2 * Real.pi * (i : ℝ) / (n : ℝ)) + (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Edge normals are unchanged by a phase shift of a multiple of `2π`. -/
theorem dbf_normal_shift (φ : ℝ) (k : ℤ) (n A : ℕ) :
    polyEdgesNormal (φ + (k : ℝ) * (2 * Real.pi)) n A = polyEdgesNormal φ n A := by
  unfold polyEdgesNormal
  rw [show φ + (k : ℝ) * (2 * Real.pi) + Real.pi * (2 * (A : ℝ) + 1) / (n : ℝ) =
      (φ + Real.pi * (2 * (A : ℝ) + 1) / (n : ℝ)) + (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Marked supporting polygons are unchanged by a phase shift of a multiple of `2π`. -/
theorem dbf_ms_shift {T : Finset P} {o : P} {ρ φ : ℝ} {pm : ℕ} (k : ℤ)
    (h : IsMarkedSupporting T o ρ φ pm) :
    IsMarkedSupporting T o ρ (φ + (k : ℝ) * (2 * Real.pi)) pm := by
  simp only [IsMarkedSupporting, EdgePair, EdgeEmpty, dbf_vertex_shift] at h ⊢
  exact h

/-- The candidate phases for edges `A`, `B`: solutions in `[0, 2π)` of a nontrivial equation. -/
def dbfF (c p q : P) (n A B : ℕ) : Set ℝ :=
  {ψ | ψ ∈ Set.Ico 0 (2 * Real.pi) ∧
    (∃ ψ0 : ℝ, inner ℝ (p - c) (polyEdgesNormal ψ0 n A) ≠
      inner ℝ (q - c) (polyEdgesNormal ψ0 n B)) ∧
    inner ℝ (p - c) (polyEdgesNormal ψ n A) = inner ℝ (q - c) (polyEdgesNormal ψ n B)}

/-- The polygon parameters `(ρ, ψ)` determined by the phase `ψ` and the edge `A` of `p`. -/
def dbfG (c p : P) (n A : ℕ) (ψ : ℝ) : ℝ × ℝ :=
  (inner ℝ (p - c) (polyEdgesNormal ψ n A) / Real.cos (Real.pi / n), ψ)

theorem dbfF_finite (c p q : P) (n A B : ℕ) : (dbfF c p q n A B).Finite := by
  by_cases hd : ∃ ψ0 : ℝ, inner ℝ (p - c) (polyEdgesNormal ψ0 n A) ≠
      inner ℝ (q - c) (polyEdgesNormal ψ0 n B)
  · exact (dbf_zeros_finite (p - c) (q - c) n A B hd).subset fun ψ hψ => ⟨hψ.1, hψ.2.2⟩
  · refine Set.Finite.subset Set.finite_empty ?_
    intro ψ hψ
    obtain ⟨-, h, -⟩ := hψ
    exact (hd h).elim

/-- Lemma 5.2.20, second step: the non-companion Pre-regular completions of a Double-biangular
set have marked supporting polygons centred at the centre of `SED(S)` with finitely many
(radius, rotation) pairs. -/
theorem dbf_poly_finite {S M : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hH : ¬ IsHalfDisk S) (hMS : M ⊆ S)
    (hMc : ∃ z ∈ S, M = analogyClass S z) (hF : ∀ x ∈ S, x ∉ M → OnSEC S x) :
    ∃ Φ : Set (ℝ × ℝ), Φ.Finite ∧ ∀ (T : Finset P) (ρ φ : ℝ) (pm : ℕ), T ∈ pfsComp S M →
      center T = center S → radius T = radius S → IsMarkedSupporting T (center S) ρ φ pm →
      (∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
        p ∈ supEdge (center S) ρ φ T.card (2 * i + pm) →
          q ∈ supEdge (center S) ρ φ T.card (2 * i + pm) → p = q) →
      ∃ q ∈ Φ, ∃ pm' : ℕ, IsMarkedSupporting T (center S) q.1 q.2 pm' := by
  obtain ⟨p, hpS, hpM, hqM⟩ := dbf_still_adj h5 hC h2 hMS hMc
  have hqS : cwNext S p ∈ S := fc_next_mem hpS
  refine ⟨⋃ A ∈ Set.Iio S.card, ⋃ B ∈ Set.Iio S.card,
    dbfG (center S) p S.card A '' dbfF (center S) p (cwNext S p) S.card A B, ?_, ?_⟩
  · exact Set.Finite.biUnion (Set.finite_Iio _) fun A _ =>
      Set.Finite.biUnion (Set.finite_Iio _) fun B _ =>
        (dbfF_finite (center S) p (cwNext S p) S.card A B).image _
  intro T ρ φ pm hT hcT hrT hms hst
  have hcard : T.card = S.card := pfs_card hT
  have hn6 : 6 ≤ T.card := by omega
  have hpos : 0 < S.card := by omega
  obtain ⟨g, -, hTe, hfix, -⟩ := pfs_mem hT
  have hpT : p ∈ T := hTe ▸ Finset.mem_image.2 ⟨p, hpS, hfix p hpS hpM⟩
  have hqT : cwNext S p ∈ T :=
    hTe ▸ Finset.mem_image.2 ⟨cwNext S p, hqS, hfix _ hqS hqM⟩
  obtain ⟨a, ha⟩ := supUnique_cover hn6 hms hpT
  obtain ⟨b, hb⟩ := supUnique_cover hn6 hms hqT
  have hA := supUnique_sv_eq (center S) ρ φ T.card (2 * a + pm) ha
  have hB := supUnique_sv_eq (center S) ρ φ T.card (2 * b + pm) hb
  have hnd : ∃ ψ0 : ℝ, inner ℝ (p - center S) (polyEdgesNormal ψ0 S.card (2 * a + pm)) ≠
      inner ℝ (cwNext S p - center S) (polyEdgesNormal ψ0 S.card (2 * b + pm)) := by
    by_contra hcon
    push Not at hcon
    exact dbf_degenerate h5 hC h2 hH hMS hMc hF hT hcT hrT hms hst hpS hpM hqM ha hb
      (by rw [hcard]; exact hcon)
  rw [hcard] at hA hB
  have hNA : ∀ ψ : ℝ, polyEdgesNormal ψ S.card (2 * a + pm) =
      polyEdgesNormal ψ S.card ((2 * a + pm) % S.card) := fun ψ =>
    supUnique_normal_mod ψ hpos _
  have hNB : ∀ ψ : ℝ, polyEdgesNormal ψ S.card (2 * b + pm) =
      polyEdgesNormal ψ S.card ((2 * b + pm) % S.card) := fun ψ =>
    supUnique_normal_mod ψ hpos _
  set d : ℤ := toIcoDiv Real.two_pi_pos 0 φ with hd
  have hφ' : toIcoMod Real.two_pi_pos 0 φ = φ + ((-d : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  have hsh : ∀ k : ℕ, polyEdgesNormal (toIcoMod Real.two_pi_pos 0 φ) S.card k =
      polyEdgesNormal φ S.card k := fun k => by
    rw [hφ']
    exact dbf_normal_shift φ (-d) S.card k
  have hIco : toIcoMod Real.two_pi_pos 0 φ ∈ Set.Ico 0 (2 * Real.pi) := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 φ
    rwa [zero_add] at this
  have hcos : 0 < Real.cos (Real.pi / S.card) := by
    have hle : Real.pi / S.card ≤ Real.pi / 6 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast (by omega : 6 ≤ S.card))
    have hp0 : 0 < Real.pi / S.card := div_pos Real.pi_pos (by exact_mod_cast hpos)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨(ρ, toIcoMod Real.two_pi_pos 0 φ), ?_, pm, ?_⟩
  · simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_image]
    refine ⟨(2 * a + pm) % S.card, Nat.mod_lt _ hpos, (2 * b + pm) % S.card, Nat.mod_lt _ hpos,
      toIcoMod Real.two_pi_pos 0 φ, ⟨hIco, ?_, ?_⟩, ?_⟩
    · obtain ⟨ψ0, h⟩ := hnd
      exact ⟨ψ0, by rw [← hNA ψ0, ← hNB ψ0]; exact h⟩
    · rw [← hNA, ← hNB, hsh, hsh, hA, hB]
    · refine Prod.ext ?_ rfl
      show inner ℝ (p - center S) (polyEdgesNormal (toIcoMod Real.two_pi_pos 0 φ) S.card
        ((2 * a + pm) % S.card)) / Real.cos (Real.pi / S.card) = ρ
      rw [← hNA, hsh, hA]
      exact mul_div_cancel_right₀ ρ hcos.ne'
  · rw [hφ']
    exact dbf_ms_shift (-d) hms

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
