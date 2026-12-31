module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsSight

@[expose] public section

/-!
# Phase 2, round 2: near endpoint seen; far endpoint seen or hidden behind the other scout

Hub task #2074 split (Sharma et al. 2016, pp. 339–342).

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 339–342 (near endpoint seen) | `ends_near_corner` | PROVED |
| Sharma et al. (2016), pp. 339–342 (far endpoint seen or hidden by the other scout) | `ends_other_end` | PROVED |

Proof (hub task #2088). In round 2 the only robots strictly outside a scout's side line are the
scouts of that side (`eo_pos`, from `ends_other_scout_in`). Two distinct side robots of one side
cannot both be next to the same corner (`eo_conflict`), so every other scout of the side is next
to the far endpoint (`eo_far`) and there is at most one. A robot blocking the segment from the
scout's round-2 position to an endpoint has positive height, hence is a scout of the side; for the
near endpoint its old position would block the old line of sight, and for the far endpoint it is
the other scout, which nothing can hide.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

variable {k : ℕ} {p : Fin k → P}

/-- A point is determined by its edge coordinates. -/
theorem eo_ext (e : Phase2Edge p) {w w' : P} (ha : e.along w = e.along w')
    (hh : e.height w = e.height w') : w = w' := by
  have := sc_rel e w w'
  simp only [ha, hh, sub_self, zero_smul, add_zero, sub_eq_zero] at this
  exact this

/-- If three points on the side line (height `0`) have strictly increasing edge coordinate `along x < along y < along z`, then `y` lies in the open segment from `x` to `z`. -/
theorem eo_between_lt (e : Phase2Edge p) {x y z : P} (hx : e.height x = 0)
    (hy : e.height y = 0) (hz : e.height z = 0)
    (h : e.along x < e.along y ∧ e.along y < e.along z) : y ∈ openSegment ℝ x z := by
  obtain ⟨h1, h2⟩ := h
  have hd : 0 < e.along z - e.along x := by linarith
  have hab : (e.along z - e.along y) / (e.along z - e.along x) +
      (e.along y - e.along x) / (e.along z - e.along x) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hd.ne']
    ring
  refine ⟨(e.along z - e.along y) / (e.along z - e.along x),
    (e.along y - e.along x) / (e.along z - e.along x),
    div_pos (by linarith) hd, div_pos (by linarith) hd, hab, ?_⟩
  apply eo_ext e
  · rw [es_along_comb e hab, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hd.ne']
    ring
  · rw [es_height_comb e hab, hx, hy, hz]
    ring

/-- Version of `eo_between_lt` for either orientation: three points of height `0` with `y` strictly between `x` and `z` in the `along` coordinate (in either order) give `y ∈ openSegment ℝ x z`. -/
theorem eo_between (e : Phase2Edge p) {x y z : P} (hx : e.height x = 0)
    (hy : e.height y = 0) (hz : e.height z = 0)
    (h : (e.along x < e.along y ∧ e.along y < e.along z) ∨
      (e.along z < e.along y ∧ e.along y < e.along x)) : y ∈ openSegment ℝ x z := by
  rcases h with h | h
  · exact eo_between_lt e hx hy hz h
  · rw [openSegment_symm]
    exact eo_between_lt e hz hy hx h

/-- In round 2 only the scouts of a side are strictly outside its line. -/
theorem eo_pos (D : Phase2Layout p) {i l : Fin k} (hi : D.scout i)
    (h : 0 < (D.sideEdge i).height (endsPos D l)) :
    D.scout l ∧ D.edgeAt l = D.edgeAt i := by
  by_cases hc : l ∈ D.corners
  · exfalso
    have he : endsPos D l = p l := by simp [endsPos, Phase2Layout.state, hc]
    rw [he] at h
    have := (D.sideEdge i).supports l
    unfold Phase2Edge.height at h
    linarith
  by_cases hs : D.scout l
  · refine ⟨hs, ?_⟩
    by_contra hne
    have := ends_other_scout_in D hi hs hne
    linarith
  · exfalso
    have he : endsPos D l = p l := by simp [endsPos, Phase2Layout.state, hc, hs]
    rw [he] at h
    have := (D.sideEdge i).supports l
    unfold Phase2Edge.height at h
    linarith

/-- Two robots with the same edge (`edgeAt l = edgeAt i`) have the same side edge, `sideEdge l = sideEdge i`. -/
theorem eo_side_eq (D : Phase2Layout p) {i l : Fin k} (he : D.edgeAt l = D.edgeAt i) :
    D.sideEdge l = D.sideEdge i := by
  unfold Phase2Layout.sideEdge
  rw [he]

/-- Two distinct side robots of one side are not both next to the same corner. -/
theorem eo_conflict (D : Phase2Layout p) {i l c : Fin k} (hil : i ≠ l) (hi : i ∉ D.corners)
    (hl : l ∉ D.corners) (he : D.edgeAt l = D.edgeAt i) (hc : c ∈ D.corners)
    (hni : D.near i c) (hnl : D.near l c) : False := by
  have hse := eo_side_eq D he
  obtain ⟨hi0, hiα0, hiαL⟩ := sc_side D hi
  obtain ⟨hl0, hlα0, hlαL⟩ := sc_side D hl
  rw [hse] at hl0 hlα0 hlαL
  have hc0 : (D.sideEdge i).height (p c) = 0 := hni.2.1
  have hcα : (D.sideEdge i).along (p c) = 0 ∨
      (D.sideEdge i).along (p c) = (D.sideEdge i).length := by
    obtain h | h : c = (D.sideEdge i).a ∨ c = (D.sideEdge i).b :=
      (D.corner_on_edge (D.edgeAt i) c hc).1 hc0
    · left; rw [h]; exact (sc_edge_a _).1
    · right; rw [h]; exact (sc_edge_b _).1
  have hne : (D.sideEdge i).along (p i) ≠ (D.sideEdge i).along (p l) :=
    fun h => hil (sc_inj D (eo_ext _ h (by rw [hi0, hl0])))
  have hsi := hni.2.2
  have hsl := hnl.2.2
  have hic : i ≠ c := hni.1
  have hlc : l ≠ c := hnl.1
  rcases lt_or_gt_of_ne hne with h | h <;> rcases hcα with hα | hα
  · exact hsl i hil hic (eo_between _ hl0 hi0 hc0 (Or.inr ⟨by linarith, h⟩))
  · exact hsi l (Ne.symm hil) hlc (eo_between _ hi0 hl0 hc0 (Or.inl ⟨h, by linarith⟩))
  · exact hsi l (Ne.symm hil) hlc (eo_between _ hi0 hl0 hc0 (Or.inr ⟨by linarith, h⟩))
  · exact hsl i hil hic (eo_between _ hl0 hi0 hc0 (Or.inl ⟨h, by linarith⟩))

/-- Every other scout of the side is next to the far endpoint. -/
theorem eo_far (D : Phase2Layout p) {i l c : Fin k} (hi : D.scout i) (hl : D.scout l)
    (hli : l ≠ i) (he : D.edgeAt l = D.edgeAt i) (hc : c ∈ D.corners) (hn : D.near i c) :
    D.near l (if c = (D.sideEdge i).a then (D.sideEdge i).b else (D.sideEdge i).a) := by
  obtain ⟨hlc, j, hj, hnj⟩ := hl
  have hse := eo_side_eq D he
  have hj0 : (D.sideEdge i).height (p j) = 0 := by rw [← hse]; exact hnj.2.1
  have hjc : j ≠ c := by
    rintro rfl
    exact eo_conflict D (Ne.symm hli) hi.1 hlc he hc hn hnj
  obtain h | h : j = (D.sideEdge i).a ∨ j = (D.sideEdge i).b :=
    (D.corner_on_edge (D.edgeAt i) j hj).1 hj0
  · obtain h' | h' : c = (D.sideEdge i).a ∨ c = (D.sideEdge i).b :=
      (D.corner_on_edge (D.edgeAt i) c hc).1 hn.2.1
    · exact absurd (h.trans h'.symm) hjc
    · have hca : ¬c = (D.sideEdge i).a := fun hca => hjc (h.trans hca.symm)
      simp only [hca, ↓reduceIte]
      rw [← h]
      exact hnj
  · obtain h' | h' : c = (D.sideEdge i).a ∨ c = (D.sideEdge i).b :=
      (D.corner_on_edge (D.edgeAt i) c hc).1 hn.2.1
    · simp only [h', ↓reduceIte]
      rw [← h]
      exact hnj
    · exact absurd (h.trans h'.symm) hjc

/-- The scout sees an endpoint of its side next to which it stood. -/
theorem ends_near_corner (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) :
    ∃ c ∈ D.corners, D.near i c ∧ SeesOpaque (endsPos D) i c ∧
      (c = (D.sideEdge i).a ∨ c = (D.sideEdge i).b) := by
  obtain ⟨c, hc, hn⟩ := hi.2
  refine ⟨c, hc, hn, ?_, (D.corner_on_edge (D.edgeAt i) c hc).1 hn.2.1⟩
  intro l hli hlc hmem
  have hcp : endsPos D c = p c := by simp [endsPos, Phase2Layout.state, hc]
  rw [hcp] at hmem
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem
  have hX := es_up_rel D hi
  have hh := es_h_pos D hi
  have hc0 : (D.sideEdge i).height (p c) = 0 := hn.2.1
  have hlpos : 0 < (D.sideEdge i).height (endsPos D l) := by
    rw [← hcomb, es_height_comb _ hab, hX.1, hc0]
    have := mul_pos ha hh
    linarith
  obtain ⟨hls, hle⟩ := eo_pos D hi hlpos
  have hse := eo_side_eq D hle
  have hXl := es_up_rel D hls
  rw [hse] at hXl
  have hl0 := (sc_side D hls.1).1
  rw [hse] at hl0
  apply hn.2.2 l hli hlc
  refine ⟨a, b, ha, hb, hab, ?_⟩
  apply eo_ext (D.sideEdge i)
  · rw [es_along_comb _ hab, ← hXl.2, ← hcomb, es_along_comb _ hab, hX.2]
  · rw [es_height_comb _ hab, (sc_side D hi.1).1, hc0, hl0]
    ring

/-- The other endpoint is seen, or it is hidden behind the other scout of the side, which is
then the only scout seen strictly outside the side line. -/
theorem ends_other_end (D : Phase2Layout p) {i c : Fin k} (hi : D.scout i)
    (hc : c ∈ D.corners) (hn : D.near i c) :
    SeesOpaque (endsPos D) i
        (if c = (D.sideEdge i).a then (D.sideEdge i).b else (D.sideEdge i).a) ∨
      ∃ z, z ≠ i ∧ D.scout z ∧ SeesOpaque (endsPos D) i z ∧
        endsPos D z ∈ openSegment ℝ (endsPos D i)
          (p (if c = (D.sideEdge i).a then (D.sideEdge i).b else (D.sideEdge i).a)) ∧
        ∀ z', z' ≠ i → D.scout z' → SeesOpaque (endsPos D) i z' →
          0 < (D.sideEdge i).height (endsPos D z') → z' = z := by
  have hfar := fun {l : Fin k} (hl : D.scout l) (hli : l ≠ i) (he : D.edgeAt l = D.edgeAt i) =>
    eo_far D hi hl hli he hc hn
  set q := (if c = (D.sideEdge i).a then (D.sideEdge i).b else (D.sideEdge i).a) with hq
  have hcq : q ∈ D.corners := by
    rw [hq]
    split_ifs
    exacts [(D.ends _).2, (D.ends _).1]
  have hq0 : (D.sideEdge i).height (p q) = 0 := by
    rw [hq]
    split_ifs
    exacts [(sc_edge_b _).2, (sc_edge_a _).2]
  by_cases hs : SeesOpaque (endsPos D) i q
  · exact Or.inl hs
  right
  have hqp : endsPos D q = p q := by simp [endsPos, Phase2Layout.state, hcq]
  unfold SeesOpaque at hs
  push Not at hs
  obtain ⟨l, hli, hlq, hmem⟩ := hs
  have hseg := hmem
  rw [hqp] at hseg
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := id hseg
  have hX := es_up_rel D hi
  have hh := es_h_pos D hi
  have hlpos : 0 < (D.sideEdge i).height (endsPos D l) := by
    rw [← hcomb, es_height_comb _ hab, hX.1, hq0]
    have := mul_pos ha hh
    linarith
  obtain ⟨hls, hle⟩ := eo_pos D hi hlpos
  have hnl : D.near l q := hfar hls hli hle
  refine ⟨l, hli, hls, ?_, hseg, ?_⟩
  · intro w hwi hwl hw
    obtain ⟨a', b', ha', hb', hab', hcomb'⟩ := hw
    have hXl := es_up_rel D hls
    rw [eo_side_eq D hle] at hXl
    have hhl := es_h_pos D hls
    have hwpos : 0 < (D.sideEdge i).height (endsPos D w) := by
      rw [← hcomb', es_height_comb _ hab', hX.1, hXl.1]
      nlinarith [mul_pos ha' hh, mul_pos hb' hhl]
    obtain ⟨hws, hwe⟩ := eo_pos D hi hwpos
    have hnw : D.near w q := hfar hws hwi hwe
    exact eo_conflict D hwl hws.1 hls.1 (hle.trans hwe.symm) hcq hnw hnl
  · intro z' hz'i hz's _ hz'pos
    obtain ⟨-, hz'e⟩ := eo_pos D hi hz'pos
    have hnz : D.near z' q := hfar hz's hz'i hz'e
    by_contra hne
    exact eo_conflict D hne hz's.1 hls.1 (hle.trans hz'e.symm) hcq hnz hnl

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
