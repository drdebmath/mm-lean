module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsLine
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsFrame
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsUnique
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsOtherEnd

@[expose] public section

/-!
# Phase 2, round 2: the scout view determines its side's endpoints

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 339–342 | `phase2_view_ends` | PROVED from subtasks #2083–#2089 (parabolic construction) |

Proof (hub task #2074). The decoder `endsDecode` (`EndsDecoder.lean`) reads the scout's own
position and its coloured snapshot: the side line is the unique line through two seen stationary
robots (colour `0`/`1`) with the scout strictly on one side and every seen stationary robot weakly
on the other (`ends_unique`, `ends_pair_exists`); the endpoints are the seen corners on it, or a
seen corner and the point where the line from the scout through the other scout of the side meets
it (`ends_other_end`). `ends_good` checks the decoder's hypotheses in global coordinates,
`endsGood_frame` moves them to the frame, and `ends_view_snap` identifies the view with the image
of the global snapshot. Equal views therefore give equal decoded endpoints.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

open Classical in
/-- The round-2 state of robot `j` unfolds to: `(p j, 0)` for a corner, `(p j + scoutHeight j • (sideEdge j).n, 2)` for a scout that is not a corner, and `(p j, 1)` otherwise. -/
theorem ends_state2 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (j : Fin k) :
    D.state 2 j = if j ∈ D.corners then (p j, 0)
      else if D.scout j then (p j + D.scoutHeight j • (D.sideEdge j).n, 2) else (p j, 1) := rfl

/-- If the round-2 state of `j` is `(x, 0)` (colour `0`), then `j` is a corner and `x = p j`. -/
theorem ends_col0 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k} {x : P} (h : D.state 2 j = (x, 0)) :
    j ∈ D.corners ∧ x = p j := by
  rw [ends_state2] at h
  by_cases h1 : j ∈ D.corners
  · rw [ite_eq_left h1] at h; exact ⟨h1, (Prod.mk.inj h).1.symm⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : D.scout j
    · rw [ite_eq_left h2] at h; exact absurd (Prod.mk.inj h).2 (by decide)
    · rw [ite_eq_right h2] at h; exact absurd (Prod.mk.inj h).2 (by decide)

/-- If the round-2 state of `j` is `(x, 2)` (colour `2`), then `j` is a scout and `x = endsPos D j`. -/
theorem ends_col2 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k} {x : P} (h : D.state 2 j = (x, 2)) :
    D.scout j ∧ x = endsPos D j := by
  have hx : endsPos D j = x := by simp only [endsPos, h]
  rw [ends_state2] at h
  by_cases h1 : j ∈ D.corners
  · rw [ite_eq_left h1] at h; exact absurd (Prod.mk.inj h).2 (by decide)
  · rw [ite_eq_right h1] at h
    by_cases h2 : D.scout j
    · exact ⟨h2, hx.symm⟩
    · rw [ite_eq_right h2] at h; exact absurd (Prod.mk.inj h).2 (by decide)

/-- A corner `j` has round-2 state `(p j, 0)`: its own position with colour `0`. -/
theorem ends_state_corner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k} (hj : j ∈ D.corners) :
    D.state 2 j = (p j, 0) := by
  rw [ends_state2, ite_eq_left hj]

/-- A scout `j` has round-2 state `(endsPos D j, 2)`: its round-2 position with colour `2`. -/
theorem ends_state_scout {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k} (hj : D.scout j) :
    D.state 2 j = (endsPos D j, 2) :=
  Prod.ext rfl (by rw [ends_state2, ite_eq_right hj.1, ite_eq_left hj])

/-- A pair `w` lies in the snapshot `endsSnap D i` of robot `i` iff it is the round-2 state of some robot `j` that is `i` itself or is seen by `i` under the opaque visibility for the positions `endsPos D`. -/
theorem ends_mem_snap {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) (w : P × Fin 4) :
    w ∈ endsSnap D i ↔ ∃ j, (j = i ∨ SeesOpaque (endsPos D) i j) ∧ D.state 2 j = w := by
  simp only [endsSnap, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For `α + β = 1`, the height above the edge `e` of the affine combination `α • x + β • y` is `α * e.height x + β * e.height y`; height is affine. -/
theorem ends_height_comb {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {x y : P} {α β : ℝ} (h : α + β = 1) :
    e.height (α • x + β • y) = α * e.height x + β * e.height y := by
  unfold Phase2Edge.height
  have hs : α • x + β • y - p e.a = α • (x - p e.a) + β • (y - p e.a) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, h, one_smul]
  rw [hs, inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- The decoder's hypotheses hold for the round-2 snapshot of a scout, in global coordinates. -/
theorem ends_good {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) :
    ∃ c c' : Fin k, ((c = (D.sideEdge i).a ∧ c' = (D.sideEdge i).b) ∨
      (c = (D.sideEdge i).b ∧ c' = (D.sideEdge i).a)) ∧
      EndsGood (endsPos D i) (endsSnap D i) (p c) (p c') := by
  obtain ⟨c, hcC, hnc, hsc, hcab⟩ := ends_near_corner D hi
  have hup := ends_scout_up D hi
  have hpab : p (D.sideEdge i).a ≠ p (D.sideEdge i).b := by
    intro h
    have h2 := (D.sideEdge i).stop
    rw [← h] at h2
    have h3 : (D.sideEdge i).length • (D.sideEdge i).u = 0 := by
      have := congrArg (· - p (D.sideEdge i).a) h2
      simpa using this.symm
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact (D.sideEdge i).length_pos.ne' h4
    · have := (D.sideEdge i).unit_u
      rw [h4, norm_zero] at this
      exact zero_ne_one this
  have hab : (D.sideEdge i).a ≠ (D.sideEdge i).b := fun h => hpab (by rw [h])
  have hcc : (c = (D.sideEdge i).a ∧
        (if c = (D.sideEdge i).a then (D.sideEdge i).b else (D.sideEdge i).a) =
          (D.sideEdge i).b) ∨
      (c = (D.sideEdge i).b ∧
        (if c = (D.sideEdge i).a then (D.sideEdge i).b else (D.sideEdge i).a) =
          (D.sideEdge i).a) := by
    rcases hcab with h | h
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right (by rw [h]; exact hab.symm)⟩
  generalize hc'def : (if c = (D.sideEdge i).a then (D.sideEdge i).b else (D.sideEdge i).a) = c'
    at hcc
  have hother := ends_other_end D hi hcC hnc
  rw [hc'def] at hother
  refine ⟨c, c', hcc, line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b], ends_pair_exists D hi,
    fun x y h => ends_unique D hi h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hpab
    · exact hpab.symm
  · rcases hcc with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _
  · rcases hcc with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
    · exact right_mem_affineSpan_pair _ _ _
    · exact left_mem_affineSpan_pair _ _ _
  · intro x hx hxL
    obtain ⟨j, -, hj⟩ := (ends_mem_snap D i _).1 hx
    obtain ⟨hjC, rfl⟩ := ends_col0 D hj
    have hh := (ends_mem_line (D.sideEdge i) (p j)).1 hxL
    have hj2 := (D.corner_on_edge (D.edgeAt i) j hjC).1 hh
    rcases hj2 with h | h <;> rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Phase2Layout.sideEdge] at h h1 h2 <;> simp [h, h1, h2]
  · exact (ends_mem_snap D i _).2 ⟨c, Or.inr hsc, ends_state_corner D hcC⟩
  · have hc'C : c' ∈ D.corners := by
      rcases hcc with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
      · exact (D.ends (D.edgeAt i)).2
      · exact (D.ends (D.edgeAt i)).1
    have hc'0 : (D.sideEdge i).height (p c') = 0 := by
      rcases hcc with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
      · exact (ends_mem_line _ _).1 (right_mem_affineSpan_pair _ _ _)
      · exact (ends_mem_line _ _).1 (left_mem_affineSpan_pair _ _ _)
    rcases hother with hs | ⟨z, hzi, hz, hsz, hseg, huq⟩
    · exact Or.inl ((ends_mem_snap D i _).2 ⟨c', Or.inr hs, ends_state_corner D hc'C⟩)
    · right
      obtain ⟨α, β, hα, hβ, hαβ, hX⟩ := hseg
      have hzpos : 0 < (D.sideEdge i).height (endsPos D z) := by
        rw [← hX, ends_height_comb _ hαβ, hc'0, mul_zero, add_zero]
        exact mul_pos hα hup
      refine ⟨endsPos D z, (ends_mem_snap D i _).2 ⟨z, Or.inr hsz, ends_state_scout D hz⟩,
        ?_, (ends_sSameSide_iff _ _ _).2 (mul_pos hup hzpos), ?_, ?_⟩
      · intro h
        have hsub := seg_sub_aux hαβ hX
        rw [h, sub_self] at hsub
        rcases smul_eq_zero.1 hsub.symm with h4 | h4
        · exact hβ.ne' h4
        · rw [sub_eq_zero] at h4
          rw [h4] at hc'0
          linarith
      · have hsub := seg_sub_aux hαβ hX
        have hl : AffineMap.lineMap (endsPos D i) (endsPos D z) β⁻¹ = p c' := by
          rw [AffineMap.lineMap_apply, vsub_eq_sub, hsub, smul_smul, inv_mul_cancel₀ hβ.ne',
            one_smul, vadd_eq_add, sub_add_cancel]
        rw [← hl]
        exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
      · intro z' hz' hne hss
        obtain ⟨j, hj, hjs⟩ := (ends_mem_snap D i _).1 hz'
        obtain ⟨hjsc, rfl⟩ := ends_col2 D hjs
        have hji : j ≠ i := by rintro rfl; exact hne rfl
        have hpos : 0 < (D.sideEdge i).height (endsPos D j) :=
          (pos_iff_pos_of_mul_pos ((ends_sSameSide_iff _ _ _).1 hss)).1 hup
        rw [huq j hji hjsc (hj.resolve_left hji) hpos]

open Classical in
/-- The others-lights of the round-2 view of `i` in frame `F` is the image of the global snapshot `endsSnap D i` under `(x, c) ↦ (F.toLocal x, c)`. -/
theorem ends_view_snap {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k) :
    (viewOf F (D.state 2) i).othersLights =
      (endsSnap D i).image fun w => (F.toLocal w.1, w.2) := by
  ext w
  rw [sc_mem_others, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, -, hs, h⟩)
    · exact ⟨D.state 2 i, (ends_mem_snap D i _).2 ⟨i, Or.inl rfl, rfl⟩, h.symm⟩
    · exact ⟨D.state 2 j, (ends_mem_snap D i _).2 ⟨j, Or.inr hs, rfl⟩, h⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (ends_mem_snap D i _).1 hv
    by_cases hji : j = i
    · subst hji; exact Or.inl rfl
    · exact Or.inr ⟨j, hji, hj.resolve_left hji, rfl⟩

/-- The decoder applied to a scout's round-2 view returns its side's endpoints, locally. -/
theorem ends_view_decode {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k} (hi : D.scout i) :
    endsDecode (viewOf F (D.state 2) i).own (viewOf F (D.state 2) i).othersLights =
      {F.toLocal (p (D.sideEdge i).a), F.toLocal (p (D.sideEdge i).b)} := by
  obtain ⟨c, c', hcc, hg⟩ := ends_good D hi
  have h1 : (viewOf F (D.state 2) i).own = F.toLocal (endsPos D i) := rfl
  rw [h1, ends_view_snap, endsDecode_of_good (endsGood_frame F hg)]
  rcases hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Set.pair_comm _ _

/-- Two scout views in round 2 that coincide carry the same endpoints of the scout's original
side in the local frame. -/
theorem phase2_view_ends {k k' : ℕ} {p : Fin k → P} {p' : Fin k' → P}
    (D : Phase2Layout p) (D' : Phase2Layout p') (F F' : Frame) (i : Fin k) (i' : Fin k')
    (hi : D.scout i) (hi' : D'.scout i')
    (hv : viewOf F (D.state 2) i = viewOf F' (D'.state 2) i') :
    ({F.toLocal (p (D.sideEdge i).a), F.toLocal (p (D.sideEdge i).b)} : Set P) =
      {F'.toLocal (p' (D'.sideEdge i').a), F'.toLocal (p' (D'.sideEdge i').b)} := by
  rw [← ends_view_decode D F hi, ← ends_view_decode D' F' hi', hv]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
