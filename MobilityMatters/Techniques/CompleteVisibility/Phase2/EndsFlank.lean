module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2.EndsSight

@[expose] public section

/-!
# Phase 2, round 2: the round-2 scout sees two stationary flanking robots

Hub task #2074 split (Sharma et al. 2016, pp. 339–342).

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 339–342 (flanking robots of a scout) | `ends_flank` | PROVED |

Proof (hub task #2087). In round 2 only scouts of the side line `e` are strictly outside it
(`fl_up`). On each side of the scout `i` take its old neighbour `l` if `l` is no scout; otherwise
`l` is the other scout of `e`, its far neighbour `l'` is a corner, and `l` is off the segment from
`i`'s round-2 position to `l'`: both scout heights share the second factor of `scoutHeight`
(`extra` makes the denominators equal), and collinearity would force
`min(t D, s D) = s · min(t D, d)` with `s + t = 1`, impossible (`fl_real`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

variable {k : ℕ} {p : Fin k → P}

/-- A point `z` on the line of the edge `e` (height `0`) is the edge start `p e.a` plus its coordinate `e.along z` times the unit direction `e.u`. -/
theorem fl_pt (e : Phase2Edge p) (z : P) (hz : e.height z = 0) :
    z = p e.a + e.along z • e.u := by
  have h := sc_rel e z (p e.a)
  rw [(sc_edge_a e).1, (sc_edge_a e).2, hz] at h
  simp only [sub_zero, zero_smul, add_zero] at h
  rw [← h, add_sub_cancel]

/-- If `x`, `z`, `w` lie on the line of `e` and their coordinates along `e` satisfy `along x < along z < along w`, then `z` is in the open segment from `x` to `w`. -/
theorem fl_open (e : Phase2Edge p) {x z w : P} (hx : e.height x = 0) (hz : e.height z = 0)
    (hw : e.height w = 0) (h1 : e.along x < e.along z) (h2 : e.along z < e.along w) :
    z ∈ openSegment ℝ x w := by
  have hd : 0 < e.along w - e.along x := by linarith
  have ht0 : 0 < (e.along z - e.along x) / (e.along w - e.along x) := div_pos (by linarith) hd
  have ht1 : (e.along z - e.along x) / (e.along w - e.along x) < 1 :=
    (div_lt_one hd).2 (by linarith)
  have htz : e.along z = e.along x +
      (e.along z - e.along x) / (e.along w - e.along x) * (e.along w - e.along x) := by
    rw [div_mul_cancel₀ _ hd.ne']; ring
  refine ⟨1 - (e.along z - e.along x) / (e.along w - e.along x),
    (e.along z - e.along x) / (e.along w - e.along x), by linarith, ht0, by ring, ?_⟩
  have ex := fl_pt e x hx
  have ew := fl_pt e w hw
  have ez := fl_pt e z hz
  generalize (e.along z - e.along x) / (e.along w - e.along x) = t at htz ⊢
  calc (1 - t) • x + t • w =
        (1 - t) • (p e.a + e.along x • e.u) + t • (p e.a + e.along w • e.u) := by
          rw [← ex, ← ew]
    _ = p e.a + (e.along x + t * (e.along w - e.along x)) • e.u := by module
    _ = z := by rw [← htz, ← ez]

/-- For edges `e`, `f` and a point `c` on the line of `f`, the height of `c` over `e`, scaled by `f.length`, is the convex combination of the heights of the endpoints `p f.a`, `p f.b` over `e` with weights `f.length - along c` and `along c`. -/
theorem fl_key (e f : Phase2Edge p) (c : P) (hc : f.height c = 0) :
    f.length * e.height c = (f.length - f.along c) * e.height (p f.a) +
      f.along c * e.height (p f.b) := by
  have hcf := sc_rel f c (p f.a)
  rw [(sc_edge_a f).1, (sc_edge_a f).2, hc] at hcf
  simp only [sub_zero, zero_smul, add_zero] at hcf
  have hE1 := sc_inner_n e c (p f.a)
  rw [hcf, real_inner_smul_right] at hE1
  have hb' : p f.b - p f.a = f.length • f.u := by rw [f.stop, add_sub_cancel_left]
  have hE2 := sc_inner_n e (p f.b) (p f.a)
  rw [hb', real_inner_smul_right] at hE2
  linear_combination (-f.length) * hE1 + f.along c * hE2

/-- A side robot on the side line of `i` belongs to the same edge. -/
theorem fl_edge (D : Phase2Layout p) {i l : Fin k} (hl : l ∉ D.corners)
    (h0 : (D.sideEdge i).height (p l) = 0) : D.edgeAt l = D.edgeAt i := by
  by_contra hne
  obtain ⟨hf0, hα0, hαL⟩ := sc_side D hl
  have key := fl_key (D.sideEdge i) (D.sideEdge l) (p l) hf0
  rw [h0, mul_zero] at key
  have hsa : (D.sideEdge i).height (p (D.sideEdge l).a) ≤ 0 := (D.sideEdge i).supports _
  have hsb : (D.sideEdge i).height (p (D.sideEdge l).b) ≤ 0 := (D.sideEdge i).supports _
  have hlt : 0 < (D.sideEdge l).length - (D.sideEdge l).along (p l) := by linarith
  rcases D.unique_edge (D.edgeAt l) (D.edgeAt i) hne with h | h
  · have h' : (D.sideEdge i).height (p (D.sideEdge l).a) < 0 := h
    nlinarith [mul_neg_of_pos_of_neg hlt h', mul_nonpos_of_nonneg_of_nonpos hα0.le hsb]
  · have h' : (D.sideEdge i).height (p (D.sideEdge l).b) < 0 := h
    nlinarith [mul_neg_of_pos_of_neg hα0 h', mul_nonpos_of_nonneg_of_nonpos hlt.le hsa]

/-- Two robots with the same edge `edgeAt` have the same side edge. -/
theorem fl_se (D : Phase2Layout p) {i l : Fin k} (h : D.edgeAt l = D.edgeAt i) :
    D.sideEdge l = D.sideEdge i := by
  unfold Phase2Layout.sideEdge; rw [h]

/-- A robot that is not a scout stays at its position in round 2 (`endsPos D r = p r`) and its round-2 light is not `2`. -/
theorem fl_still (D : Phase2Layout p) {r : Fin k} (hr : ¬D.scout r) :
    endsPos D r = p r ∧ (D.state 2 r).2 ≠ 2 := by
  by_cases hc : r ∈ D.corners
  · simp [endsPos, Phase2Layout.state, hc]
  · simp [endsPos, Phase2Layout.state, hc, hr]

/-- In round 2 only scouts of the same edge are strictly outside the side line. -/
theorem fl_up (D : Phase2Layout p) {i r : Fin k} (hi : D.scout i)
    (hr : 0 < (D.sideEdge i).height (endsPos D r)) : D.scout r ∧ D.edgeAt r = D.edgeAt i := by
  by_cases hrs : D.scout r
  · refine ⟨hrs, ?_⟩
    by_contra hne
    have := ends_other_scout_in D hi hrs hne
    linarith
  · exfalso
    rw [(fl_still D hrs).1] at hr
    exact absurd hr (not_lt.2 ((D.sideEdge i).supports r))

/-- The scout `i` sees (opaquely) a non-scout `w` on its side line, provided no other scout of the same edge has its round-2 position in the open segment from `i` to `w`: any robot blocking the segment would be strictly outside the side line, hence a scout of that edge. -/
theorem fl_sees (D : Phase2Layout p) {i w : Fin k} (hi : D.scout i) (_hwi : w ≠ i)
    (hw : ¬D.scout w) (hw0 : (D.sideEdge i).height (p w) = 0)
    (hq : ∀ q, q ≠ i → D.scout q → D.edgeAt q = D.edgeAt i →
      endsPos D q ∈ openSegment ℝ (endsPos D i) (p w) → False) :
    SeesOpaque (endsPos D) i w := by
  intro r hri hrw hr
  rw [(fl_still D hw).1] at hr
  have hup : 0 < (D.sideEdge i).height (endsPos D r) := by
    obtain ⟨s, t, hs, ht, hst, hx⟩ := hr
    rw [← hx, es_height_comb _ hst, hw0, mul_zero, add_zero]
    exact mul_pos hs (ends_scout_up D hi)
  obtain ⟨hrs, hre⟩ := fl_up D hi hup
  exact hq r hri hrs hre hr

/-- If a scout `q` of the edge of scout `i` has its round-2 position in the open segment from `endsPos D i` to a point `z` of the side line, then there are weights `s, t > 0` with `s + t = 1` such that `scoutHeight q = s * scoutHeight i` and the coordinate of `p q` along the side edge is `s` times that of `p i` plus `t` times that of `z`. -/
theorem fl_drop (D : Phase2Layout p) {i q : Fin k} (hi : D.scout i) (hq : D.scout q)
    (he : D.edgeAt q = D.edgeAt i) {z : P} (hz : (D.sideEdge i).height z = 0)
    (h : endsPos D q ∈ openSegment ℝ (endsPos D i) z) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ D.scoutHeight q = s * D.scoutHeight i ∧
      (D.sideEdge i).along (p q) =
        s * (D.sideEdge i).along (p i) + t * (D.sideEdge i).along z := by
  have hse := fl_se D he
  obtain ⟨s, t, hs, ht, hst, hx⟩ := h
  have hH := es_height_comb (D.sideEdge i) hst (endsPos D i) z
  have hA := es_along_comb (D.sideEdge i) hst (endsPos D i) z
  rw [hx] at hH hA
  obtain ⟨hqh, hqa⟩ := es_up_rel D hq
  obtain ⟨hih, hia⟩ := es_up_rel D hi
  rw [hse] at hqh hqa
  refine ⟨s, t, hs, ht, hst, ?_, ?_⟩
  · rw [← hqh, hH, hih, hz]; ring
  · rw [← hqa, hA, hia]

/-- Robots `x`, `y`, `z` on the line of `e`, where `x` sees `z`, with `y` different from both: the coordinate of `y` cannot lie strictly between those of `x` and `z` (in either order), otherwise `y` would block the view. -/
theorem fl_btw (e : Phase2Edge p) {x y z : Fin k} (hx : e.height (p x) = 0)
    (hy : e.height (p y) = 0) (hz : e.height (p z) = 0) (hs : SeesOpaque p x z)
    (hyx : y ≠ x) (hyz : y ≠ z)
    (h : (e.along (p x) < e.along (p y) ∧ e.along (p y) < e.along (p z)) ∨
      (e.along (p z) < e.along (p y) ∧ e.along (p y) < e.along (p x))) : False := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hs y hyx hyz (fl_open e hx hy hz h1 h2)
  · exact hs y hyx hyz (by rw [openSegment_symm]; exact fl_open e hz hy hx h1 h2)

/-- Variant of `fl_btw` with a sign factor `c`: if `x` sees `z`, all three are on the line of `e`, and both `(along y - along x) * c` and `(along z - along y) * c` are positive, a contradiction follows. -/
theorem fl_btw2 (e : Phase2Edge p) {x y z : Fin k} (hx : e.height (p x) = 0)
    (hy : e.height (p y) = 0) (hz : e.height (p z) = 0) (hs : SeesOpaque p x z) {c : ℝ}
    (h1 : 0 < (e.along (p y) - e.along (p x)) * c)
    (h2 : 0 < (e.along (p z) - e.along (p y)) * c) : False := by
  have hyx : y ≠ x := by rintro rfl; simp at h1
  have hyz : y ≠ z := by rintro rfl; simp at h2
  rcases mul_pos_iff.1 h1 with ⟨a1, c1⟩ | ⟨a1, c1⟩ <;>
    rcases mul_pos_iff.1 h2 with ⟨b1, c2⟩ | ⟨b1, c2⟩
  · exact fl_btw e hx hy hz hs hyx hyz (Or.inl ⟨by linarith, by linarith⟩)
  · linarith
  · linarith
  · exact fl_btw e hx hy hz hs hyx hyz (Or.inr ⟨by linarith, by linarith⟩)

/-- Two robots on the line of `e` with the same coordinate along `e` are the same robot, since robot positions are injective. -/
theorem fl_eq (D : Phase2Layout p) (e : Phase2Edge p) {x y : Fin k} (hx : e.height (p x) = 0)
    (hy : e.height (p y) = 0) (h : e.along (p x) = e.along (p y)) : x = y := by
  apply sc_inj D
  rw [fl_pt e (p x) hx, fl_pt e (p y) hy, h]

/-- Two old neighbours `x`, `y` of a non-corner robot `j` that lie on the same side of `j` along its side edge (the product of their offsets from `j` is positive) are equal. -/
theorem fl_same (D : Phase2Layout p) {j x y : Fin k} (hj : j ∉ D.corners)
    (hx : D.near j x) (hy : D.near j y)
    (h : 0 < ((D.sideEdge j).along (p x) - (D.sideEdge j).along (p j)) *
      ((D.sideEdge j).along (p y) - (D.sideEdge j).along (p j))) : x = y := by
  have hj0 := (sc_side D hj).1
  by_contra hxy
  rcases lt_trichotomy ((D.sideEdge j).along (p x)) ((D.sideEdge j).along (p y))
    with hlt | heq | hgt
  · rcases mul_pos_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
    · exact fl_btw (D.sideEdge j) hj0 hx.2.1 hy.2.1 hy.2.2 (Ne.symm hx.1) hxy
        (Or.inl ⟨by linarith, hlt⟩)
    · exact fl_btw (D.sideEdge j) hj0 hy.2.1 hx.2.1 hx.2.2 (Ne.symm hy.1) (Ne.symm hxy)
        (Or.inr ⟨hlt, by linarith⟩)
  · exact hxy (fl_eq D _ hx.2.1 hy.2.1 heq)
  · rcases mul_pos_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
    · exact fl_btw (D.sideEdge j) hj0 hy.2.1 hx.2.1 hx.2.2 (Ne.symm hy.1) (Ne.symm hxy)
        (Or.inl ⟨by linarith, hgt⟩)
    · exact fl_btw (D.sideEdge j) hj0 hx.2.1 hy.2.1 hy.2.2 (Ne.symm hx.1) hxy
        (Or.inr ⟨hgt, by linarith⟩)

/-- A side robot has at most two old neighbours. -/
theorem fl_three (D : Phase2Layout p) {j x y z : Fin k} (hj : j ∉ D.corners)
    (hx : D.near j x) (hy : D.near j y) (hz : D.near j z) : x = y ∨ x = z ∨ y = z := by
  have hd : ∀ w, D.near j w → (D.sideEdge j).along (p w) - (D.sideEdge j).along (p j) ≠ 0 :=
    fun w hw h => hw.1 (fl_eq D _ (sc_side D hj).1 hw.2.1 (by linarith))
  rcases lt_or_gt_of_ne (mul_ne_zero (hd x hx) (hd y hy)) with h | h
  · rcases lt_or_gt_of_ne (mul_ne_zero (hd x hx) (hd z hz)) with h' | h'
    · right; right
      apply fl_same D hj hy hz
      have h3 := mul_pos_of_neg_of_neg h h'
      have h4 := mul_self_pos.2 (hd x hx)
      nlinarith
    · exact Or.inr (Or.inl (fl_same D hj hx hz h'))
  · exact Or.inl (fl_same D hj hx hy h)

/-- If a non-corner robot `j` has two distinct old neighbours `x`, `y`, then the infimum of the distances from `j` to its old neighbours is the minimum of `dist (p j) (p x)` and `dist (p j) (p y)`. -/
theorem fl_A (D : Phase2Layout p) {j x y : Fin k} (hj : j ∉ D.corners) (hx : D.near j x)
    (hy : D.near j y) (hxy : x ≠ y) :
    sInf {d : ℝ | ∃ l, D.near j l ∧ d = dist (p j) (p l)} =
      min (dist (p j) (p x)) (dist (p j) (p y)) := by
  have : {d : ℝ | ∃ l, D.near j l ∧ d = dist (p j) (p l)} =
      {dist (p j) (p x), dist (p j) (p y)} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, hl, rfl⟩
      rcases fl_three D hj hl hx hy with h | h | h
      · left; rw [h]
      · right; rw [h]
      · exact absurd h hxy
    · rintro (rfl | rfl)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨y, hy, rfl⟩
  rw [this, csInf_pair]

/-- Real-arithmetic contradiction: for `R, D > 0`, `s, t > 0`, `s + t = 1`, the equation `min (t*D) (s*D) * R = s * (min (t*D) d1 * R)` is impossible. -/
theorem fl_real {R s t D d1 : ℝ} (hR : 0 < R) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hD : 0 < D) (h : min (t * D) (s * D) * R = s * (min (t * D) d1 * R)) : False := by
  have hm : min (t * D) d1 ≤ t * D := min_le_left _ _
  have hm' : min (t * D) d1 * R ≤ t * D * R := mul_le_mul_of_nonneg_right hm hR.le
  rcases le_total (t * D) (s * D) with hle | hle
  · rw [min_eq_left hle] at h
    have h1 : 0 < t * (t * D * R) := mul_pos ht (mul_pos (mul_pos ht hD) hR)
    have h2 : s * (min (t * D) d1 * R) ≤ s * (t * D * R) := mul_le_mul_of_nonneg_left hm' hs.le
    have hs' : s = 1 - t := by linarith
    subst hs'
    nlinarith
  · rw [min_eq_right hle] at h
    have h2 : s * (D * R) ≤ s * (t * D * R) := by
      calc s * (D * R) = s * (min (t * D) d1 * R) := by rw [← h]; ring
        _ ≤ s * (t * D * R) := mul_le_mul_of_nonneg_left hm' hs.le
    have h3 : 0 < s * (s * (D * R)) := mul_pos hs (mul_pos hs (mul_pos hD hR))
    have ht' : t = 1 - s := by linarith
    subst ht'
    nlinarith

/-- One side of the scout: a stationary robot it sees, at or beyond its old neighbour `l`. -/
theorem fl_side (D : Phase2Layout p) {i l o : Fin k} (hi : D.scout i) (hl : D.near i l)
    (ho : D.near i o)
    (hlo : ((D.sideEdge i).along (p l) - (D.sideEdge i).along (p i)) *
      ((D.sideEdge i).along (p o) - (D.sideEdge i).along (p i)) < 0)
    (hoc : D.scout l → o ∈ D.corners) :
    ∃ w, w ≠ i ∧ (D.state 2 w).2 ≠ 2 ∧ SeesOpaque (endsPos D) i w ∧
      (D.sideEdge i).height (p w) = 0 ∧
      0 ≤ ((D.sideEdge i).along (p w) - (D.sideEdge i).along (p l)) *
        ((D.sideEdge i).along (p l) - (D.sideEdge i).along (p i)) := by
  have hi0 := (sc_side D hi.1).1
  have hδ : (D.sideEdge i).along (p l) - (D.sideEdge i).along (p i) ≠ 0 := fun h => by
    rw [h, zero_mul] at hlo; exact lt_irrefl _ hlo
  have P1 := mul_self_pos.2 hδ
  have hlo_ne : l ≠ o := by
    rintro rfl; nlinarith
  by_cases hls : D.scout l
  swap
  · refine ⟨l, Ne.symm hl.1, (fl_still D hls).2, ?_, hl.2.1, by simp⟩
    apply fl_sees D hi (Ne.symm hl.1) hls hl.2.1
    intro q hqi hqs hqe hq
    obtain ⟨s, t, hs0, ht0, hst, -, hqa⟩ := fl_drop D hi hqs hqe hl.2.1 hq
    obtain rfl : s = 1 - t := by linarith
    have hq0 : (D.sideEdge i).height (p q) = 0 := by
      have := (sc_side D hqs.1).1; rwa [fl_se D hqe] at this
    exact fl_btw2 (D.sideEdge i) hi0 hq0 hl.2.1 hl.2.2
      (c := (D.sideEdge i).along (p l) - (D.sideEdge i).along (p i))
      (by rw [hqa]; nlinarith [mul_pos ht0 P1]) (by rw [hqa]; nlinarith [mul_pos hs0 P1])
  · have hlc : l ∉ D.corners := hls.1
    have hse := fl_se D (fl_edge D hlc hl.2.1)
    have hoc' := hoc hls
    obtain ⟨l', hl', hfar⟩ : ∃ l', D.near l l' ∧
        0 < ((D.sideEdge i).along (p l') - (D.sideEdge i).along (p l)) *
          ((D.sideEdge i).along (p l) - (D.sideEdge i).along (p i)) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.1 hδ) with h | h
      · obtain ⟨l', hl', -, h1⟩ := es_nb_lo D hlc
        rw [hse] at h1
        exact ⟨l', hl', mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 h)⟩
      · obtain ⟨l', hl', h1, -⟩ := es_nb_hi D hlc
        rw [hse] at h1
        exact ⟨l', hl', mul_pos (sub_pos.2 h1) (sub_pos.2 h)⟩
    have hli : D.near l i := ⟨Ne.symm hl.1, by rw [hse]; exact hi0,
      fun r h1 h2 hr => hl.2.2 r h2 h1 (by rw [openSegment_symm]; exact hr)⟩
    have hl'0 : (D.sideEdge i).height (p l') = 0 := by rw [← hse]; exact hl'.2.1
    have hl'i : l' ≠ i := by
      rintro rfl; nlinarith
    have hl'c : l' ∈ D.corners := by
      obtain ⟨c, hcC, hcn⟩ := hls.2
      rcases fl_three D hlc hcn hli hl' with h | h | h
      · exact absurd (by rw [← h]; exact hcC) hi.1
      · rw [← h]; exact hcC
      · exact absurd h.symm hl'i
    have hl's : ¬D.scout l' := fun h => h.1 hl'c
    -- the two scout heights share their second factor
    have hEi : ∀ j, scEg D i j = |scXg D i j - scXg D i l| + |scXg D i l| := by
      intro j
      unfold scEg
      rw [Finset.sum_eq_single l]
      · rw [ite_eq_left ⟨hl, hlc⟩]
      · intro x _ hxl
        rw [ite_eq_right]
        rintro ⟨hx, hxc⟩
        rcases fl_three D hi.1 hx hl ho with h | h | h
        · exact hxl h
        · exact hxc (by rw [h]; exact hoc')
        · exact hlo_ne h
      · intro h; exact absurd (Finset.mem_univ l) h
    have hEl : ∀ j, scEg D l j = |scXg D l j - scXg D l i| + |scXg D l i| := by
      intro j
      unfold scEg
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left ⟨hli, hi.1⟩]
      · intro x _ hxi
        rw [ite_eq_right]
        rintro ⟨hx, hxc⟩
        rcases fl_three D hlc hx hli hl' with h | h | h
        · exact hxi h
        · exact hxc (by rw [h]; exact hl'c)
        · exact hl'i h.symm
      · intro h; exact absurd (Finset.mem_univ i) h
    have hY : ∀ j, scYg D l j = scYg D i j := fun j => by simp only [scYg, hse]
    have hden : ∀ j, scYg D l j + |scXg D l j| + scEg D l j =
        scYg D i j + |scXg D i j| + scEg D i j := by
      intro j
      rw [hEl j, hEi j, hY j]
      simp only [scXg, hse]
      generalize (D.sideEdge i).along (p j) = J
      generalize (D.sideEdge i).along (p i) = I
      generalize (D.sideEdge i).along (p l) = L
      rw [show J - L - (I - L) = J - I by ring, show J - I - (L - I) = J - L by ring,
        abs_sub_comm I L]
      ring
    have hB : sInf {r : ℝ | ∃ j, 0 < scYg D l j ∧
        r = scYg D l j / (2 * (scYg D l j + |scXg D l j| + scEg D l j))} =
        sInf {r : ℝ | ∃ j, 0 < scYg D i j ∧
          r = scYg D i j / (2 * (scYg D i j + |scXg D i j| + scEg D i j))} := by
      simp only [hden]
      simp only [hY]
    refine ⟨l', hl'i, (fl_still D hl's).2, ?_, hl'0, hfar.le⟩
    apply fl_sees D hi hl'i hl's hl'0
    intro q hqi hqs hqe hq
    obtain ⟨s, t, hs0, ht0, hst, hsh, hqa⟩ := fl_drop D hi hqs hqe hl'0 hq
    obtain rfl : s = 1 - t := by linarith
    have hq0 : (D.sideEdge i).height (p q) = 0 := by
      have := (sc_side D hqs.1).1; rwa [fl_se D hqe] at this
    rcases lt_trichotomy (((D.sideEdge i).along (p q) - (D.sideEdge i).along (p l)) *
        ((D.sideEdge i).along (p l) - (D.sideEdge i).along (p i))) 0 with hc | hc | hc
    · exact fl_btw2 (D.sideEdge i) hi0 hq0 hl.2.1 hl.2.2
        (c := (D.sideEdge i).along (p l) - (D.sideEdge i).along (p i))
        (by rw [hqa]; nlinarith [mul_pos ht0 (add_pos P1 hfar)]) (by linarith)
    · have hql : (D.sideEdge i).along (p q) = (D.sideEdge i).along (p l) := by
        rcases mul_eq_zero.1 hc with h | h
        · linarith
        · exact absurd h hδ
      have hq_l := fl_eq D (D.sideEdge i) hq0 hl.2.1 hql
      rw [hq_l] at hsh hqa
      rw [sc_scoutHeight, sc_scoutHeight, hB, fl_A D hlc hli hl' (Ne.symm hl'i),
        fl_A D hi.1 hl ho hlo_ne] at hsh
      have d1 : dist (p l) (p i) =
          |(D.sideEdge i).along (p i) - (D.sideEdge i).along (p l)| := by
        have := es_dist D hlc hli.2.1; rwa [hse] at this
      have d2 : dist (p l) (p l') =
          |(D.sideEdge i).along (p l') - (D.sideEdge i).along (p l)| := by
        have := es_dist D hlc hl'.2.1; rwa [hse] at this
      have d3 := es_dist D hi.1 hl.2.1
      have hLI : (D.sideEdge i).along (p l) - (D.sideEdge i).along (p i) =
          t * ((D.sideEdge i).along (p l') - (D.sideEdge i).along (p i)) := by
        rw [hqa]; ring
      have hML : (D.sideEdge i).along (p l') - (D.sideEdge i).along (p l) =
          (1 - t) * ((D.sideEdge i).along (p l') - (D.sideEdge i).along (p i)) := by
        rw [hqa]; ring
      rw [d1, d2, d3, abs_sub_comm ((D.sideEdge i).along (p i)) ((D.sideEdge i).along (p l)),
        hLI, hML] at hsh
      simp only [abs_mul, abs_of_pos ht0, abs_of_pos hs0] at hsh
      have hDpos : 0 < |(D.sideEdge i).along (p l') - (D.sideEdge i).along (p i)| :=
        abs_pos.2 (sub_ne_zero.2 fun h => hl'i (fl_eq D _ hl'0 hi0 h))
      exact fl_real (es_B_pos D i) hs0 ht0 (by ring) hDpos hsh
    · exact fl_btw2 (D.sideEdge i) hl.2.1 hq0 hl'0 hl'.2.2
        (c := (D.sideEdge i).along (p l) - (D.sideEdge i).along (p i))
        (by linarith) (by rw [hqa]; nlinarith [mul_pos hs0 (add_pos P1 hfar)])

/-- **Flanking robots.** In round 2 the scout sees two stationary robots `u`, `w` on its side
line whose open segment contains every point of the side line closer to the scout's old
position than its old neighbours. (One side robot: the endpoints; two: the endpoints, the other
scout being off the line of sight by the shared denominator of `scoutHeight`; three or more:
the near corner and the next side robot.) -/
theorem ends_flank (D : Phase2Layout p) {i : Fin k} (hi : D.scout i) :
    ∃ u w : Fin k, u ≠ i ∧ w ≠ i ∧ (D.state 2 u).2 ≠ 2 ∧ (D.state 2 w).2 ≠ 2 ∧
      SeesOpaque (endsPos D) i u ∧ SeesOpaque (endsPos D) i w ∧
      (D.sideEdge i).height (p u) = 0 ∧ (D.sideEdge i).height (p w) = 0 ∧
      ∀ c, (D.sideEdge i).height c = 0 →
        (∀ l, D.near i l →
          |(D.sideEdge i).along c - (D.sideEdge i).along (p i)| < dist (p i) (p l)) →
        c ∈ openSegment ℝ (p u) (p w) := by
  have hic := hi.1
  obtain ⟨l1, hl1, -, h1⟩ := es_nb_lo D hic
  obtain ⟨l2, hl2, h2, -⟩ := es_nb_hi D hic
  have hprod : ((D.sideEdge i).along (p l1) - (D.sideEdge i).along (p i)) *
      ((D.sideEdge i).along (p l2) - (D.sideEdge i).along (p i)) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have h12 : l1 ≠ l2 := fun h => by rw [h] at h1; linarith
  obtain ⟨c0, hcC, hcn⟩ := hi.2
  have hcor1 : D.scout l1 → l2 ∈ D.corners := by
    intro hs1
    rcases fl_three D hic hcn hl1 hl2 with h | h | h
    · exact absurd (by rw [← h]; exact hcC) hs1.1
    · rw [← h]; exact hcC
    · exact absurd h h12
  have hcor2 : D.scout l2 → l1 ∈ D.corners := by
    intro hs2
    rcases fl_three D hic hcn hl1 hl2 with h | h | h
    · rw [← h]; exact hcC
    · exact absurd (by rw [← h]; exact hcC) hs2.1
    · exact absurd h h12
  obtain ⟨u, hui, hu2, hus, hu0, hufar⟩ := fl_side D hi hl1 hl2 hprod hcor1
  obtain ⟨w, hwi, hw2, hws, hw0, hwfar⟩ :=
    fl_side D hi hl2 hl1 (by rw [mul_comm]; exact hprod) hcor2
  refine ⟨u, w, hui, hwi, hu2, hw2, hus, hws, hu0, hw0, ?_⟩
  intro c hc0 hcl
  have hc1 := hcl l1 hl1
  have hc2 := hcl l2 hl2
  rw [es_dist D hic hl1.2.1, abs_of_neg (sub_neg.2 h1)] at hc1
  rw [es_dist D hic hl2.2.1, abs_of_pos (sub_pos.2 h2)] at hc2
  have a1 := (abs_lt.1 hc1).1
  have a2 := (abs_lt.1 hc2).2
  have hu_le : (D.sideEdge i).along (p u) ≤ (D.sideEdge i).along (p l1) := by nlinarith
  have hw_ge : (D.sideEdge i).along (p l2) ≤ (D.sideEdge i).along (p w) := by nlinarith
  exact fl_open (D.sideEdge i) hu0 hc0 hw0 (by linarith) (by linarith)

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
