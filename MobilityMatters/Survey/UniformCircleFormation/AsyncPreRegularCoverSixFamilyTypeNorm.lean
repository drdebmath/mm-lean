module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverNonCompanion
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixLaggardAnchor
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyPair

@[expose] public section

/-!
# n = 6 companion completion: normalised hexagon (#1240 piece U1)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54, Lemma 5.2.31 pp. 54-55.
Subtask of #1240 (#1204 piece U: `sixFamily_type`).

| Source | Lean name | Status |
| --- | --- | --- |
| normalised supporting hexagon of a companion completion (marking 0, movers on edge 4, still points two each on edges 0, 2, centre strictly inside) | `sixType_norm` | PROVED |

Proof. Let `(o, ρ, φ, p, j)` witness `OnMarkedEdge T (T \ (S \ M))`. Rotating the phase by
`2π s / 6` with `s = 2j + p + 2` re-indexes the vertices, `i ↦ i + s` (`stn_vert`), so the
marked edges `2i + p` become the edges `2i` (marking 0) and the movers' edge `2j + p` becomes
edge `4` (mod 6, `supUnique_edge_mod`). `M = {a, b}` (`sixFamily_pair`) and `M ⊆ S`
(`apf_job`, `apf_select`, `apf_walker`), so the four still points `S \ M` lie in `T` and the two
moved points fill marked edge 4 (`EdgePair`). The marked edges `0, 2, 4` share no point
(`supUnique_idx`), so marked edges 0 and 2 (two points each) lie in `S \ M` and cover its four
points (`stn_count`). The centre is strictly inside every edge line by `apf_inside`.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Rotating the phase of a hexagon by `2π s / 6` shifts the vertex indices by `s`. -/
theorem stn_vert (o : P) (ρ φ : ℝ) (s i : ℕ) :
    polyVertex o ρ (φ + 2 * Real.pi * (s : ℝ) / 6) 6 i = polyVertex o ρ φ 6 (i + s) := by
  have h : φ + 2 * Real.pi * (s : ℝ) / 6 + 2 * Real.pi * (i : ℝ) / ((6 : ℕ) : ℝ) =
      φ + 2 * Real.pi * ((i + s : ℕ) : ℝ) / ((6 : ℕ) : ℝ) := by
    push_cast; ring
  unfold polyVertex
  rw [h]

/-- Rotating the phase of a hexagon by `2π s / 6` shifts the supporting edge index by `s`: edge `k` of the rotated hexagon is edge `k + s` of the original. Edge-level form of `stn_vert`, used to move the movers' edge to edge 4 in `sixType_norm`. -/
theorem stn_supEdge (o : P) (ρ φ : ℝ) (s k : ℕ) :
    supEdge o ρ (φ + 2 * Real.pi * (s : ℝ) / 6) 6 k = supEdge o ρ φ 6 (k + s) := by
  unfold supEdge
  rw [stn_vert, stn_vert, show k + 1 + s = k + s + 1 by omega]

/-- For a 6-point set `T`, `EdgePair` (two points of `T` on the edge) at the phase rotated by `2π s / 6` and index `k` is equivalent to `EdgePair` at the original phase and index `k + s`. Used in `sixType_norm` to re-index the marked edges when proving `IsMarkedSupporting` with marking 0. -/
theorem stn_edgePair {T : Finset P} (hc : T.card = 6) {o : P} {ρ φ : ℝ} {s k : ℕ} :
    EdgePair T o ρ (φ + 2 * Real.pi * (s : ℝ) / 6) k ↔ EdgePair T o ρ φ (k + s) := by
  unfold EdgePair
  rw [hc, stn_vert, stn_vert, show k + 1 + s = k + s + 1 by omega]

/-- For a 6-point set `T`, `EdgeEmpty` (no point of `T` on the edge) at the phase rotated by `2π s / 6` and index `k` is equivalent to `EdgeEmpty` at the original phase and index `k + s`. Companion of `stn_edgePair` for the unmarked edges in `sixType_norm`. -/
theorem stn_edgeEmpty {T : Finset P} (hc : T.card = 6) {o : P} {ρ φ : ℝ} {s k : ℕ} :
    EdgeEmpty T o ρ (φ + 2 * Real.pi * (s : ℝ) / 6) k ↔ EdgeEmpty T o ρ φ (k + s) := by
  unfold EdgeEmpty
  rw [hc, stn_vert, stn_vert, show k + 1 + s = k + s + 1 by omega]

/-- Counting on a marking-0 hexagon: two moved points fill edge 4, so the four still points are
the points of marked edges 0 and 2, two on each. -/
theorem stn_count {S M T : Finset P} {o : P} {ρ ψ : ℝ} (hc : T.card = 6) (hρ : 0 < ρ)
    (hE : ∀ a, (T.filter fun x => x ∈ supEdge o ρ ψ 6 (2 * a)).card = 2)
    (hB : S \ M ⊆ T) (hBc : (S \ M).card = 4)
    (hA : ∀ x ∈ T \ (S \ M), x ∈ supEdge o ρ ψ 6 4) :
    (∀ x ∈ S \ M, (x ∈ supEdge o ρ ψ 6 0 ↔ x ∉ supEdge o ρ ψ 6 2)) ∧
      ((S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 0)).card = 2 ∧
      ((S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 2)).card = 2 := by
  have hidx : ∀ a b : ℕ, ∀ x : P, a < 3 → b < 3 → x ∈ supEdge o ρ ψ 6 (2 * a) →
      x ∈ supEdge o ρ ψ 6 (2 * b) → a = b := by
    intro a b x ha hb h1 h2
    have e := supUnique_idx o ψ (n := 6) (by norm_num) (by norm_num) hρ (k := 2 * a)
      (l := 2 * b) (by omega) h1 h2
    omega
  have hAc : (T \ (S \ M)).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hB
    omega
  have hE4 : T \ (S \ M) = T.filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 2)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hx).1, hA x hx⟩
    · rw [hE 2, hAc]
  have hsub : ∀ a, a < 2 → T.filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * a)) ⊆ S \ M := by
    intro a ha x hx
    rw [Finset.mem_filter] at hx
    by_contra hxB
    have hxA : x ∈ T \ (S \ M) := Finset.mem_sdiff.2 ⟨hx.1, hxB⟩
    have h4 : x ∈ supEdge o ρ ψ 6 (2 * 2) := by
      rw [hE4] at hxA
      exact (Finset.mem_filter.1 hxA).2
    have := hidx a 2 x (by omega) (by omega) hx.2 h4
    omega
  have hfil : ∀ a, a < 2 → (S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * a)) =
      T.filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * a)) := by
    intro a ha
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hB h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hsub a ha (Finset.mem_filter.2 ⟨h1, h2⟩), h2⟩
  have hc0 : ((S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 0))).card = 2 := by
    rw [hfil 0 (by norm_num)]
    exact hE 0
  have hc1 : ((S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 1))).card = 2 := by
    rw [hfil 1 (by norm_num)]
    exact hE 1
  have hdis : Disjoint ((S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 0)))
      ((S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 1))) := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have := hidx 0 1 x (by norm_num) (by norm_num) (Finset.mem_filter.1 h0).2
      (Finset.mem_filter.1 h1).2
    omega
  have hun : (S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 0)) ∪
      (S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 1)) = S \ M := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · have h := Finset.card_union_add_card_inter
        ((S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 0)))
        ((S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 1)))
      rw [Finset.disjoint_iff_inter_eq_empty.1 hdis, Finset.card_empty] at h
      omega
  refine ⟨fun x hx => ⟨fun h0 h2 => ?_, fun h2 => ?_⟩, hc0, hc1⟩
  · have := hidx 0 1 x (by norm_num) (by norm_num) h0 h2
    omega
  · have hx' : x ∈ (S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 0)) ∪
        (S \ M).filter (fun x => x ∈ supEdge o ρ ψ 6 (2 * 1)) := by
      rw [hun]
      exact hx
    rcases Finset.mem_union.1 hx' with h | h
    · exact (Finset.mem_filter.1 h).2
    · exact absurd (Finset.mem_filter.1 h).2 h2

/-- n = 6 companion completion, normalised hexagon: marking 0, the moved points on edge 4, every
still point on exactly one of edges 0 and 2, two still points on each, and the centre of `SED(S)`
strictly inside every edge line. -/
theorem sixType_norm {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) {T : Finset P} (hT : T ∈ sixCompanion S M) :
    ∃ (o : P) (ρ φ : ℝ), IsMarkedSupporting T o ρ φ 0 ∧
      (∀ x ∈ T \ (S \ M), x ∈ supEdge o ρ φ 6 4) ∧
      (∀ x ∈ S \ M, (x ∈ supEdge o ρ φ 6 0 ↔ x ∉ supEdge o ρ φ 6 2)) ∧
      ((S \ M).filter (fun x => x ∈ supEdge o ρ φ 6 0)).card = 2 ∧
      ((S \ M).filter (fun x => x ∈ supEdge o ρ φ 6 2)).card = 2 ∧
      ∀ k : ℕ, inner ℝ (center S - o) (polyEdgesNormal φ 6 k) < ρ * Real.cos (Real.pi / 6) := by
  obtain ⟨hrc, o, ρ, φ, p, j, hms, hA⟩ := hT
  have hc : T.card = 6 := (apf_card hrc).trans h6
  have hρ : 0 < ρ := hms.1
  obtain ⟨hH, hMc⟩ := apf_job hjob
  have hcen : center S ∉ S := (pcd_job hjob).1
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hinjα := apf_alpha_inj h4 hSne
  have hMS : M ⊆ S := by
    rcases hMc with rfl | rfl
    · exact (apf_select hinjα h4).1
    · exact (apf_walker hSne hC hcen hinjα).1
  obtain ⟨a, -, b, -, hab, hMe⟩ := sixFamily_pair h6 hC h4 hjob hinf
  have hM2 : M.card = 2 := by
    rw [hMe]
    exact Finset.card_pair hab
  have hBc : (S \ M).card = 4 := by
    have := Finset.card_sdiff_add_card_eq_card hMS
    omega
  obtain ⟨g, -, hTe, hfix, -⟩ := apf_mem hrc
  have hB : S \ M ⊆ T := by
    intro x hx
    obtain ⟨hxS, hxM⟩ := Finset.mem_sdiff.1 hx
    rw [hTe]
    exact Finset.mem_image.2 ⟨x, hxS, hfix x hxS hxM⟩
  have hms' : IsMarkedSupporting T o ρ (φ + 2 * Real.pi * ((2 * j + p + 2 : ℕ) : ℝ) / 6) 0 := by
    refine ⟨hρ, hms.2.1, fun i => ⟨?_, ?_⟩⟩
    · rw [stn_edgePair hc, show 2 * i + 0 + (2 * j + p + 2) = 2 * (i + j + 1) + p by omega]
      exact (hms.2.2 _).1
    · rw [stn_edgeEmpty hc, show 2 * i + 0 + 1 + (2 * j + p + 2) = 2 * (i + j + 1) + p + 1 by omega]
      exact (hms.2.2 _).2
  have hA' : ∀ x ∈ T \ (S \ M),
      x ∈ supEdge o ρ (φ + 2 * Real.pi * ((2 * j + p + 2 : ℕ) : ℝ) / 6) 6 4 := by
    intro x hx
    rw [stn_supEdge, supUnique_edge_mod o ρ φ (by norm_num : 0 < 6) (l := 4 + (2 * j + p + 2))
      (k := 2 * j + p) (by omega)]
    have h := hA x hx
    rw [hc] at h
    exact h
  have hE : ∀ a, (T.filter fun x =>
      x ∈ supEdge o ρ (φ + 2 * Real.pi * ((2 * j + p + 2 : ℕ) : ℝ) / 6) 6 (2 * a)).card = 2 := by
    intro a
    have h := (hms'.2.2 a).1
    unfold EdgePair at h
    rw [hc, add_zero] at h
    exact h
  obtain ⟨h1, h2, h3⟩ := stn_count hc hρ hE hB hBc hA'
  refine ⟨o, ρ, _, hms', hA', h1, h2, h3, fun k => ?_⟩
  have h := apf_inside (by omega) hH hrc hms' k
  rw [hc] at h
  exact_mod_cast h

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
