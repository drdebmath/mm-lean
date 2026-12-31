module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverRadialSmall
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiJob

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Lemma 5.2.20, every marked edge holds a still point

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.20 pp. 46-47 (counting). Subtask of #1803.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.20 (each marked edge holds a still point) | `dbc_one_still` | PROVED |

Proof. `T` is `S` with the points of `M` moved along their rays, so `S \ M ⊆ T`. By counting
(`supUnique_cover`) every point of `T` lies on a marked edge `2a + pm`; reducing `a` modulo
`|T|/2` (`dbs_edge_mod`, edges are `|T|`-periodic) gives a map from `S \ M` to `range (|T|/2)`,
injective by `hnc`. `M` is one of the two analogy classes of the Double-biangular set `S`, which
both have `|S|/2` points (`dbj_card`), so `|S \ M| = |T|/2` and the map is onto (pigeonhole).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Marked edge `2a + pm` is marked edge `2 (a mod h) + pm` when `n = 2h`. -/
theorem dbs_edge_mod (o : P) (ρ φ : ℝ) {n h : ℕ} (hn : n = 2 * h) (hh : 0 < h) (a pm : ℕ) :
    supEdge o ρ φ n (2 * a + pm) = supEdge o ρ φ n (2 * (a % h) + pm) := by
  have e : 2 * a + pm = (2 * (a % h) + pm) + n * (a / h) := by
    have := Nat.mod_add_div a h
    rw [hn]
    nlinarith [this]
  apply supUnique_edge_mod o ρ φ (by omega)
  rw [e, Nat.add_mul_mod_self_left]

set_option linter.unusedVariables false in
/-- Lemma 5.2.20, counting: in a non-companion Pre-regular completion of a Double-biangular set,
every marked edge `2j + pm` holds a point of `S \ M` (a still point). The hypotheses `hH`, `hF`,
`hcT`, `hrT` of the fixed statement are not needed for the counting. -/
theorem dbc_one_still {S M T : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h2 : ucfClass S = 2) (hH : ¬ IsHalfDisk S) (hMS : M ⊆ S)
    (hMc : ∃ z ∈ S, M = analogyClass S z) (hF : ∀ x ∈ S, x ∉ M → OnSEC S x)
    (hT : T ∈ pfsComp S M) (hcT : center T = center S) (hrT : radius T = radius S)
    {o : P} {ρ φ : ℝ} {pm : ℕ} (hms : IsMarkedSupporting T o ρ φ pm)
    (hnc : ∀ (i : ℕ) (p q : P), p ∈ S → q ∈ S → p ∉ M → q ∉ M →
      p ∈ supEdge o ρ φ T.card (2 * i + pm) → q ∈ supEdge o ρ φ T.card (2 * i + pm) → p = q) :
    ∀ j : ℕ, ∃ p ∈ S, p ∉ M ∧ p ∈ supEdge o ρ φ T.card (2 * j + pm) := by
  have hD : IsDoubleBiangular S := by
    unfold ucfClass at h2
    split_ifs at h2 with h0 h1 hd <;> first | exact hd | omega
  obtain ⟨z, hz, hMz⟩ := hMc
  have hMcard : 2 * M.card = S.card := hMz ▸ dbj_card h5 hC hD hz
  obtain ⟨g, -, hTe, hfix, -⟩ := pfs_mem hT
  have hc : T.card = S.card := pfs_card hT
  obtain ⟨h, hh⟩ := hms.2.1
  set n := T.card with hndef
  have hn : n = 2 * h := by omega
  have hh0 : 0 < h := by omega
  set N := S \ M with hNdef
  have hNcard : N.card = h := by
    have : (S \ M).card + M.card = S.card := Finset.card_sdiff_add_card_eq_card hMS
    rw [← hNdef] at this
    omega
  have hNT : ∀ p ∈ N, p ∈ T := by
    intro p hp
    obtain ⟨hpS, hpM⟩ := Finset.mem_sdiff.1 hp
    rw [hTe, ← hfix p hpS hpM]
    exact Finset.mem_image_of_mem g hpS
  have hcov : ∀ p ∈ N, ∃ a, p ∈ supEdge o ρ φ n (2 * a + pm) := fun p hp =>
    supUnique_cover (by omega) hms (hNT p hp)
  let f : P → ℕ := fun p =>
    if hp : ∃ a, p ∈ supEdge o ρ φ n (2 * a + pm) then hp.choose % h else 0
  have hf : ∀ p ∈ N, f p < h ∧ p ∈ supEdge o ρ φ n (2 * f p + pm) := by
    intro p hp
    have hex := hcov p hp
    simp only [f, dite_eq_left hex]
    refine ⟨Nat.mod_lt _ hh0, ?_⟩
    rw [← dbs_edge_mod o ρ φ hn hh0]
    exact hex.choose_spec
  have hinj : Set.InjOn f N := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.1 hp
    have hq' := Finset.mem_coe.1 hq
    obtain ⟨hpS, hpM⟩ := Finset.mem_sdiff.1 hp'
    obtain ⟨hqS, hqM⟩ := Finset.mem_sdiff.1 hq'
    have e1 := (hf p hp').2
    have e2 := (hf q hq').2
    rw [hpq] at e1
    exact hnc (f q) p q hpS hqS hpM hqM e1 e2
  have himg : N.image f = Finset.range h := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_range.2 (hf p hp).1
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj, hNcard]
  intro j
  have hjr : j % h ∈ N.image f := by rw [himg]; exact Finset.mem_range.2 (Nat.mod_lt _ hh0)
  obtain ⟨p, hp, hpj⟩ := Finset.mem_image.1 hjr
  obtain ⟨hpS, hpM⟩ := Finset.mem_sdiff.1 hp
  refine ⟨p, hpS, hpM, ?_⟩
  rw [dbs_edge_mod o ρ φ hn hh0, ← hpj]
  exact (hf p hp).2

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
