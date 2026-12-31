module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsLine
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsDecoder
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsSight
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsFlank

@[expose] public section

/-!
# Phase 2, round 2: the round-2 snapshot has exactly one side line

Hub task #2074 split (Sharma et al. 2016, pp. 339–342).

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 339–342 (a side pair exists) | `ends_pair_exists` | PROVED |
| Sharma et al. (2016), pp. 339–342 (the side line is unique) | `ends_unique` | PROVED |

Proof (hub task #2089). The stationary points of the round-2 snapshot are the original
positions of seen non-scouts (`eu_stat`); the flanking robots of `ends_flank` are among them
(`eu_mem`) and span the edge line, which has the scout strictly outside and every stationary
point weakly on the other side. For uniqueness, an off-line point `p r` of a side pair gives the
crossing `c` of `[p r, X i]` (`ends_cross`), which lies between the flanking robots, hence weakly
opposite the scout (`eu_wopp_seg`), yet strictly on the scout's side (`sSameSide_lineMap_left`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

variable {k : ℕ} {p : Fin k → P}

/-- A seen (or own) robot that is not a scout contributes its original position as a
stationary point. -/
theorem eu_mem (D : Phase2Layout p) {i u : Fin k} (hu : u = i ∨ SeesOpaque (endsPos D) i u)
    (h2 : (D.state 2 u).2 ≠ 2) : p u ∈ endsStat (endsSnap D i) := by
  have hm : D.state 2 u ∈ endsSnap D i := by
    simp only [endsSnap, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, hu, rfl⟩
  show (p u, (0 : Fin 4)) ∈ endsSnap D i ∨ (p u, (1 : Fin 4)) ∈ endsSnap D i
  by_cases hc : u ∈ D.corners
  · left
    have e : D.state 2 u = (p u, 0) := by simp [Phase2Layout.state, hc]
    rwa [e] at hm
  · by_cases hs : D.scout u
    · exact (h2 (by simp [Phase2Layout.state, hc, hs])).elim
    · right
      have e : D.state 2 u = (p u, 1) := by simp [Phase2Layout.state, hc, hs]
      rwa [e] at hm

/-- Every stationary point of the scout's round-2 snapshot is the original position of a seen
robot that is not a scout. -/
theorem eu_stat (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) {x : P}
    (hx : x ∈ endsStat (endsSnap D i)) :
    ∃ j, j ≠ i ∧ SeesOpaque (endsPos D) i j ∧ x = p j ∧ ¬D.scout j := by
  have key : ∀ c : Fin 4, c ≠ 2 → (x, c) ∈ endsSnap D i →
      ∃ j, j ≠ i ∧ SeesOpaque (endsPos D) i j ∧ x = p j ∧ ¬D.scout j := by
    intro c hc hm
    simp only [endsSnap, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨j, hj', hjx⟩ := hm
    have hns : ¬D.scout j := by
      intro hs
      apply hc
      have h2 : (D.state 2 j).2 = 2 := by simp [Phase2Layout.state, hs.1, hs]
      rw [hjx] at h2
      exact h2
    have hxj : x = p j := by
      have h1 : (D.state 2 j).1 = p j := (fl_still D hns).1
      rw [hjx] at h1
      exact h1
    have hji : j ≠ i := fun h => hns (by rw [h]; exact hi)
    exact ⟨j, hji, hj'.resolve_left hji, hxj, hns⟩
  have hx' : (x, (0 : Fin 4)) ∈ endsSnap D i ∨ (x, (1 : Fin 4)) ∈ endsSnap D i := hx
  rcases hx' with h | h
  · exact key 0 (by decide) h
  · exact key 1 (by decide) h

/-- Weakly opposite sides are preserved along an open segment (observer off the subspace). -/
theorem eu_wopp_seg {s : AffineSubspace ℝ P} {X a b c : P} (hX : X ∉ s)
    (ha : s.WOppSide X a) (hb : s.WOppSide X b) (hc : c ∈ openSegment ℝ a b) :
    s.WOppSide X c := by
  obtain ⟨p₁, hp₁, -⟩ := id ha
  rcases (AffineSubspace.wOppSide_iff_exists_left hp₁).1 ha with h | ⟨p₂, hp₂, h2⟩
  · exact absurd h hX
  rcases (AffineSubspace.wOppSide_iff_exists_left hp₁).1 hb with h | ⟨p₃, hp₃, h3⟩
  · exact absurd h hX
  have hne : X -ᵥ p₁ ≠ 0 := fun h => hX (by rw [vsub_eq_zero_iff_eq] at h; rw [h]; exact hp₁)
  obtain ⟨α, hα, hα'⟩ := h2.exists_nonneg_left hne
  obtain ⟨β, hβ, hβ'⟩ := h3.exists_nonneg_left hne
  obtain ⟨t1, t2, ht1, ht2, ht, rfl⟩ := hc
  refine (AffineSubspace.wOppSide_iff_exists_left hp₁).2
    (Or.inr ⟨AffineMap.lineMap p₂ p₃ t2, AffineMap.lineMap_mem _ hp₂ hp₃, ?_⟩)
  rw [vsub_eq_sub, vsub_eq_sub] at hα' hβ'
  have e1 : p₂ = a + α • (X - p₁) := by rw [hα']; abel
  have e2 : p₃ = b + β • (X - p₁) := by rw [hβ']; abel
  have e3 : AffineMap.lineMap p₂ p₃ t2 -ᵥ (t1 • a + t2 • b) = (t1 * α + t2 * β) • (X -ᵥ p₁) := by
    obtain rfl : t1 = 1 - t2 := by linarith
    rw [AffineMap.lineMap_apply_module, vsub_eq_sub, vsub_eq_sub, e1, e2]
    module
  rw [e3]
  exact SameRay.sameRay_nonneg_smul_right _ (by positivity)

/-- An off-line point of a side pair contradicts the flanking robots. -/
theorem eu_contra (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) {x y : P}
    (h : EndsSidePair (endsPos D i) (endsSnap D i) x y) {r : Fin k}
    (hr : p r ∈ line[ℝ, x, y]) (hneg : (D.sideEdge i).height (p r) < 0) : False := by
  obtain ⟨c, hcseg, hc0, hcnear⟩ := ends_cross D hi r hneg
  obtain ⟨u, w, -, -, hu2, hw2, hus, hws, -, -, hfl⟩ := ends_flank D hi
  have hcuw := hfl c hc0 hcnear
  have hXL := h.2.2.2.1
  have hu := h.2.2.2.2 (p u) (eu_mem D (Or.inr hus) hu2)
  have hw := h.2.2.2.2 (p w) (eu_mem D (Or.inr hws) hw2)
  have hopp := eu_wopp_seg hXL hu hw hcuw
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hcseg
  have hb0 : 0 < b := by
    rcases hb.lt_or_eq with hb' | hb'
    · exact hb'
    · exfalso
      rw [← hb', show a = 1 by linarith, one_smul, zero_smul, add_zero] at hcomb
      rw [← hcomb] at hc0
      linarith
  have hss := AffineSubspace.sSameSide_lineMap_left hr hXL hb0
  have hlm : AffineMap.lineMap (p r) (endsPos D i) b = c := by
    rw [AffineMap.lineMap_apply_module, ← hcomb, show 1 - b = a by linarith]
  rw [hlm] at hss
  exact hss.not_wOppSide (AffineSubspace.wOppSide_comm.1 hopp)

/-- The flanking robots give a side pair. -/
theorem ends_pair_exists (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) :
    ∃ x y, EndsSidePair (endsPos D i) (endsSnap D i) x y := by
  obtain ⟨u, w, -, hwi, hu2, hw2, hus, hws, hu0, hw0, hfl⟩ := ends_flank D hi
  have hpi : p i ∈ openSegment ℝ (p u) (p w) :=
    hfl (p i) (sc_side D hi.1).1 (fun l hl => by
      rw [sub_self, abs_zero]
      exact dist_pos.2 fun h => hl.1 (sc_inj D h))
  have huw : p u ≠ p w := by
    intro h
    rw [h, openSegment_same] at hpi
    exact hwi (sc_inj D (Set.mem_singleton_iff.1 hpi)).symm
  have hL := ends_line_of_mem (D.sideEdge i) huw hu0 hw0
  refine ⟨p u, p w, eu_mem D (Or.inr hus) hu2, eu_mem D (Or.inr hws) hw2, huw, ?_, ?_⟩
  · rw [hL, ends_mem_line]
    exact (ends_scout_up D hi).ne'
  · intro z hz
    obtain ⟨j, -, -, rfl, -⟩ := eu_stat D hi hz
    rw [hL, ends_wOppSide_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (ends_scout_up D hi).le ((D.sideEdge i).supports j)

/-- **The side line is the only one.** Every side pair of the round-2 snapshot spans the
scout's original side line: a competing line through an off-side robot would be crossed by the
segment to the scout between the flanking robots (`ends_cross`, `ends_flank`). -/
theorem ends_unique (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) {x y : P}
    (h : EndsSidePair (endsPos D i) (endsSnap D i) x y) :
    line[ℝ, x, y] = line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] := by
  obtain ⟨r1, -, -, rfl, -⟩ := eu_stat D hi h.1
  obtain ⟨r2, -, -, rfl, -⟩ := eu_stat D hi h.2.1
  have h1 : (D.sideEdge i).height (p r1) ≤ 0 := (D.sideEdge i).supports r1
  have h2 : (D.sideEdge i).height (p r2) ≤ 0 := (D.sideEdge i).supports r2
  rcases h1.lt_or_eq with h1 | h1
  · exact (eu_contra D hi h (left_mem_affineSpan_pair ℝ _ _) h1).elim
  rcases h2.lt_or_eq with h2 | h2
  · exact (eu_contra D hi h (right_mem_affineSpan_pair ℝ _ _) h2).elim
  exact ends_line_of_mem (D.sideEdge i) h.2.2.1 h1 h2

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
