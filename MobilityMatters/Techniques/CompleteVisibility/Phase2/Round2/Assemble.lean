module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Anchor
public import Mathlib.Analysis.Convex.Side

@[expose] public section

/-!
# Phase 2, round 2 (hub task #2073 split): the corner decoder dcCorners reads the original corners from the view

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `dc_assemble` | PROVED (from the premises P1–P5) |

Proof (hub task #2082). The frame map `F.toLocal` is the injective affine map `anAff F`, so it
carries lines to lines (`AffineSubspace.map_span`) and preserves membership and the weak/strict
side relations. In round 2 the colour-`0` robots are exactly the corners (at their original
positions), the observer has colour `2`, and every robot of colour other than `2` stands at its
original position. The side line is `{z | e.height z = 0}` (`as_mem_L`). `⊇`: a seen corner is a
colour-`0` entry; a hidden corner lies on the side line, and the line through the observer and
its scout (P4) meets the side line at it. `⊆`: P3 identifies the line of any `dcSide` pair with the
side line; as at most one colour-`0` entry lies on it, an endpoint is hidden, P4 gives its scout,
P5 identifies the colour-`2` robot of the decoder with that scout, and two lines through the
observer (off the side line) meet the side line at most once (`as_unique`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- A stationary (colour `0` or `1`) robot position seen in a round-2 view. -/
def dcStat (v : CView 4) (z : P) : Prop := ∃ c : Fin 4, (z, c) ∈ v.othersLights ∧ c ≠ 2

/-- A line through two seen stationary positions that every seen stationary position lies
weakly beyond, while the observer lies strictly before it. -/
def dcSide (v : CView 4) (A B : P) : Prop :=
  dcStat v A ∧ dcStat v B ∧ A ≠ B ∧ v.own ∉ line[ℝ, A, B] ∧
    ∀ z, dcStat v z → line[ℝ, A, B].WOppSide v.own z

/-- The corners read off a round-2 scout view: the seen colour-`0` positions, and, when the
side line carries at most one of them, the point where the line through the observer and the
other colour-`2` robot on its side meets the side line. -/
def dcCorners (v : CView 4) : Set P :=
  {z | (z, (0 : Fin 4)) ∈ v.othersLights} ∪
    {X | ∃ A B, dcSide v A B ∧ X ∈ line[ℝ, A, B] ∧
      (∀ Y Z, (Y, (0 : Fin 4)) ∈ v.othersLights → (Z, (0 : Fin 4)) ∈ v.othersLights →
        Y ∈ line[ℝ, A, B] → Z ∈ line[ℝ, A, B] → Y = Z) ∧
      ∃ S, (S, (2 : Fin 4)) ∈ v.othersLights ∧ S ≠ v.own ∧
        line[ℝ, A, B].SSameSide v.own S ∧ X ∈ line[ℝ, v.own, S]}

/-- Parametrisation of a line: `z` lies on the line through `a` and `b` iff `z = a + r • (b - a)` for some real `r`. -/
theorem as_mem_line (a b z : P) : z ∈ line[ℝ, a, b] ↔ ∃ r : ℝ, z = a + r • (b - a) := by
  have h : z = (z - a) +ᵥ a := by rw [vadd_eq_add, sub_add_cancel]
  constructor
  · intro hz
    rw [h, vadd_left_mem_affineSpan_pair] at hz
    obtain ⟨r, hr⟩ := hz
    refine ⟨r, ?_⟩
    rw [vsub_eq_sub] at hr
    rw [← sub_eq_iff_eq_add', hr]
  · rintro ⟨r, hr⟩
    rw [h, vadd_left_mem_affineSpan_pair]
    exact ⟨r, by rw [vsub_eq_sub, hr, add_sub_cancel_left]⟩

/-- For a phase-2 edge `e`, a point lies on the side line through `p e.a` and `p e.b` iff its height over the edge is `0`. -/
theorem as_mem_L {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) (z : P) :
    z ∈ line[ℝ, p e.a, p e.b] ↔ e.height z = 0 := by
  rw [as_mem_line]
  constructor
  · rintro ⟨r, rfl⟩
    rw [an_height_line, (sc_edge_a e).2, (sc_edge_b e).2]
    ring
  · intro hz
    refine ⟨e.along z / e.length, ?_⟩
    rw [e.stop, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ e.length_pos.ne']
    exact an_on_line e z hz

/-- The two endpoints `p e.a` and `p e.b` of a phase-2 edge are distinct, since the edge has positive length along a unit direction. -/
theorem as_ne {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) : p e.a ≠ p e.b := by
  intro h
  have hs := e.stop
  rw [← h] at hs
  have h2 : e.length • e.u = 0 := by
    calc e.length • e.u = (p e.a + e.length • e.u) - p e.a := by abel
      _ = 0 := by rw [← hs, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact e.length_pos.ne' h3
  · have := e.unit_u
    rw [h3, norm_zero] at this
    exact zero_ne_one this

/-- Two lines through a point off the side line meet the side line at most once. -/
theorem as_unique {k : ℕ} {p : Fin k → P} (e : Phase2Edge p) {o w X Y : P}
    (ho : e.height o ≠ 0) (hX : e.height X = 0) (hY : e.height Y = 0)
    (hXl : X ∈ line[ℝ, o, w]) (hYl : Y ∈ line[ℝ, o, w]) : X = Y := by
  obtain ⟨s, rfl⟩ := (as_mem_line _ _ _).1 hXl
  obtain ⟨r, rfl⟩ := (as_mem_line _ _ _).1 hYl
  rw [an_height_line] at hX hY
  have hd : e.height w - e.height o ≠ 0 := by
    intro hd
    rw [hd, mul_zero, add_zero] at hX
    exact ho hX
  have : s = r := mul_right_cancel₀ hd (by linear_combination hX - hY)
  rw [this]

/-- If `w` lies in the open segment from `o` to `z`, then `z` lies on the line through `o` and `w`. -/
theorem as_seg_line {o w z : P} (h : w ∈ openSegment ℝ o z) : z ∈ line[ℝ, o, w] := by
  obtain ⟨a, b, ha, hb, hab, hw⟩ := h
  rw [as_mem_line]
  refine ⟨1 / b, ?_⟩
  have ha' : a = 1 - b := by linarith
  subst ha'
  rw [← hw, show (1 - b) • o + b • z - o = b • (z - o) by module, smul_smul, one_div,
    inv_mul_cancel₀ hb.ne', one_smul]
  abel

/-- In round 2 of a phase-2 layout, a corner `j` stands at its original position `p j`. -/
theorem as_q_corner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (hj : j ∈ D.corners) : (D.state 2 j).1 = p j := by
  simp [Phase2Layout.state, hj]

/-- In round 2 of a phase-2 layout, every corner has colour `0`. -/
theorem as_c_corner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (hj : j ∈ D.corners) : (D.state 2 j).2 = 0 := by
  simp [Phase2Layout.state, hj]

/-- In round 2 of a phase-2 layout, a robot of colour `0` is a corner (converse of `as_c_corner`). -/
theorem as_col0 {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (h : (D.state 2 j).2 = 0) : j ∈ D.corners := by
  by_contra hj
  simp only [Phase2Layout.state, hj, ite_false] at h
  split_ifs at h <;> simp at h

/-- In round 2 of a phase-2 layout, every robot whose colour is not `2` stands at its original position `p j`. -/
theorem as_q_stat {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (h : (D.state 2 j).2 ≠ 2) : (D.state 2 j).1 = p j := by
  simp only [Phase2Layout.state] at h ⊢
  split_ifs at h ⊢ <;> first | rfl | simp at h

/-- In round 2 of a phase-2 layout, a scout robot has colour `2`. -/
theorem as_col_scout {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k}
    (hi : D.scout i) : (D.state 2 i).2 = 2 := by
  simp [Phase2Layout.state, hi.1, hi]

/-- Corner decoding in round 2. For a scout `i` of the phase-2 layout `D` with frame `F`, assume premises P1–P5: P1 the observer lies off its side line and every non-colour-`2` robot is weakly on the other side; P2 two seen stationary robots span the side line; P3 any seen, non-collinear stationary pair with all seen stationary robots weakly beyond it spans the side line; P4 a corner not seen lies on the side line and has a seen colour-`2` scout on the observer's side strictly between the observer and the corner; P5 at most one colour-`2` robot other than `i` is strictly on the observer's side. Then the corners `dcCorners` decoded from the local view of `i` are exactly the image under `F.toLocal` of the original corner points `D.cornerPoints`. -/
theorem dc_assemble {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k)
    (hi : D.scout i)
    (P1 : (D.state 2 i).1 ∉ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] ∧
      ∀ j, (D.state 2 j).2 ≠ 2 →
        line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b].WOppSide (D.state 2 i).1 (D.state 2 j).1)
    (P2 : ∃ j1 j2, j1 ≠ i ∧ SeesOpaque (fun l => (D.state 2 l).1) i j1 ∧
      j2 ≠ i ∧ SeesOpaque (fun l => (D.state 2 l).1) i j2 ∧
      (D.state 2 j1).2 ≠ 2 ∧ (D.state 2 j2).2 ≠ 2 ∧ (D.state 2 j1).1 ≠ (D.state 2 j2).1 ∧
      line[ℝ, (D.state 2 j1).1, (D.state 2 j2).1] =
        line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b])
    (P3 : ∀ A B, A ≠ i → SeesOpaque (fun l => (D.state 2 l).1) i A →
      B ≠ i → SeesOpaque (fun l => (D.state 2 l).1) i B →
      (D.state 2 A).2 ≠ 2 → (D.state 2 B).2 ≠ 2 → (D.state 2 A).1 ≠ (D.state 2 B).1 →
      (D.state 2 i).1 ∉ line[ℝ, (D.state 2 A).1, (D.state 2 B).1] →
      (∀ j, j ≠ i → SeesOpaque (fun l => (D.state 2 l).1) i j → (D.state 2 j).2 ≠ 2 →
        line[ℝ, (D.state 2 A).1, (D.state 2 B).1].WOppSide (D.state 2 i).1 (D.state 2 j).1) →
      line[ℝ, (D.state 2 A).1, (D.state 2 B).1] =
        line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b])
    (P4 : ∀ c ∈ D.corners, ¬ SeesOpaque (fun l => (D.state 2 l).1) i c →
      p c ∈ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] ∧
      ∃ j, j ≠ i ∧ SeesOpaque (fun l => (D.state 2 l).1) i j ∧ (D.state 2 j).2 = 2 ∧
        line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b].SSameSide (D.state 2 i).1
          (D.state 2 j).1 ∧
        (D.state 2 j).1 ∈ openSegment ℝ (D.state 2 i).1 (p c))
    (P5 : ∀ j j', j ≠ i → j' ≠ i → (D.state 2 j).2 = 2 → (D.state 2 j').2 = 2 →
      line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b].SSameSide (D.state 2 i).1 (D.state 2 j).1 →
      line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b].SSameSide (D.state 2 i).1
        (D.state 2 j').1 → j = j') :
    dcCorners (viewOf F (D.state 2) i) = F.toLocal '' D.cornerPoints := by
  classical
  have hinj := sc_toLocal_injective F
  have hfinj : Function.Injective (anAff F) := hinj
  have hline : ∀ a b : P,
      line[ℝ, F.toLocal a, F.toLocal b] = (line[ℝ, a, b]).map (anAff F) := by
    intro a b
    rw [AffineSubspace.map_span, Set.image_pair]
    rfl
  have hmemL : ∀ a b z : P,
      F.toLocal z ∈ line[ℝ, F.toLocal a, F.toLocal b] ↔ z ∈ line[ℝ, a, b] := by
    intro a b z
    rw [hline]
    exact AffineSubspace.mem_map_iff_mem_of_injective hfinj
  have hwopp : ∀ a b x y : P,
      line[ℝ, F.toLocal a, F.toLocal b].WOppSide (F.toLocal x) (F.toLocal y) ↔
        line[ℝ, a, b].WOppSide x y := by
    intro a b x y
    rw [hline]
    exact hfinj.wOppSide_map_iff (s := line[ℝ, a, b]) (x := x) (y := y)
  have hcoli := as_col_scout D hi
  -- colour-0 entries are the seen corners
  have h0 : ∀ z, (z, (0 : Fin 4)) ∈ (viewOf F (D.state 2) i).othersLights ↔
      ∃ j, j ≠ i ∧ SeesOpaque (fun l => (D.state 2 l).1) i j ∧ j ∈ D.corners ∧
        F.toLocal (p j) = z := by
    intro z
    rw [sc_mem_others]
    constructor
    · rintro (h | ⟨j, hj, hs, h⟩)
      · simp only [Prod.mk.injEq] at h
        rw [hcoli] at h
        exact absurd h.2 (by decide)
      · simp only [Prod.mk.injEq] at h
        have hc := as_col0 D h.2
        exact ⟨j, hj, hs, hc, by rw [← h.1, as_q_corner D hc]⟩
    · rintro ⟨j, hj, hs, hc, rfl⟩
      exact Or.inr ⟨j, hj, hs, by rw [as_q_corner D hc, as_c_corner D hc]⟩
  -- stationary entries
  have hstat : ∀ z, dcStat (viewOf F (D.state 2) i) z ↔
      ∃ j, j ≠ i ∧ SeesOpaque (fun l => (D.state 2 l).1) i j ∧ (D.state 2 j).2 ≠ 2 ∧
        F.toLocal (D.state 2 j).1 = z := by
    intro z
    unfold dcStat
    constructor
    · rintro ⟨c, hm, hc⟩
      rw [sc_mem_others] at hm
      rcases hm with h | ⟨j, hj, hs, h⟩
      · simp only [Prod.mk.injEq] at h
        rw [hcoli] at h
        exact absurd h.2 hc
      · simp only [Prod.mk.injEq] at h
        exact ⟨j, hj, hs, by rw [h.2]; exact hc, h.1⟩
    · rintro ⟨j, hj, hs, hc, rfl⟩
      exact ⟨(D.state 2 j).2, (sc_mem_others F (D.state 2) i _).2 (Or.inr ⟨j, hj, hs, rfl⟩), hc⟩
  have hea : (D.sideEdge i).a ∈ D.corners := (D.ends (D.edgeAt i)).1
  have heb : (D.sideEdge i).b ∈ D.corners := (D.ends (D.edgeAt i)).2
  have hpaL : p (D.sideEdge i).a ∈ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] :=
    left_mem_affineSpan_pair _ _ _
  have hpbL : p (D.sideEdge i).b ∈ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] :=
    right_mem_affineSpan_pair _ _ _
  have hab := as_ne (D.sideEdge i)
  -- corners on the side line are its endpoints
  have hends : ∀ c ∈ D.corners, p c ∈ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] →
      c = (D.sideEdge i).a ∨ c = (D.sideEdge i).b := fun c hc hcL =>
    (D.corner_on_edge (D.edgeAt i) c hc).1 ((as_mem_L _ _).1 hcL)
  have hqiL : (D.sideEdge i).height (D.state 2 i).1 ≠ 0 := fun h => P1.1 ((as_mem_L _ _).2 h)
  ext X
  constructor
  · rintro (hX | ⟨A, B, hside, hXL, huniq, S, hS, hSo, hSs, hXS⟩)
    · obtain ⟨j, -, -, hc, rfl⟩ := (h0 X).1 hX
      exact ⟨p j, ⟨j, hc, rfl⟩, rfl⟩
    · obtain ⟨hA, hB, hAB, hoA, hW⟩ := hside
      obtain ⟨a', ha', hsa, hca, rfl⟩ := (hstat A).1 hA
      obtain ⟨b', hb', hsb, hcb, rfl⟩ := (hstat B).1 hB
      have hqab : (D.state 2 a').1 ≠ (D.state 2 b').1 := fun h => hAB (by rw [h])
      have hqo : (D.state 2 i).1 ∉ line[ℝ, (D.state 2 a').1, (D.state 2 b').1] :=
        fun h => hoA ((hmemL _ _ _).2 h)
      have hW' : ∀ j, j ≠ i → SeesOpaque (fun l => (D.state 2 l).1) i j →
          (D.state 2 j).2 ≠ 2 →
          line[ℝ, (D.state 2 a').1, (D.state 2 b').1].WOppSide (D.state 2 i).1
            (D.state 2 j).1 :=
        fun j hj hs hc => (hwopp _ _ _ _).1 (hW _ ((hstat _).2 ⟨j, hj, hs, hc, rfl⟩))
      have hLeq := P3 a' b' ha' hsa hb' hsb hca hcb hqab hqo hW'
      have hLA : line[ℝ, F.toLocal (D.state 2 a').1, F.toLocal (D.state 2 b').1] =
          (line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b]).map (anAff F) := by
        rw [hline, hLeq]
      have hmapL : ∀ z, z ∈ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] →
          F.toLocal z ∈ line[ℝ, F.toLocal (D.state 2 a').1, F.toLocal (D.state 2 b').1] := by
        intro z hz
        rw [hLA]
        exact (AffineSubspace.mem_map_iff_mem_of_injective hfinj).2 hz
      have hhid : ∃ c ∈ D.corners,
          p c ∈ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] ∧
            ¬ SeesOpaque (fun l => (D.state 2 l).1) i c := by
        by_contra hcon'
        have hcon : ∀ c ∈ D.corners,
            p c ∈ line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b] →
              SeesOpaque (fun l => (D.state 2 l).1) i c :=
          fun c hc hcL => by_contra fun h => hcon' ⟨c, hc, hcL, h⟩
        have hna : (D.sideEdge i).a ≠ i := fun h => hi.1 (h ▸ hea)
        have hnb : (D.sideEdge i).b ≠ i := fun h => hi.1 (h ▸ heb)
        apply hab
        apply hinj
        exact huniq _ _ ((h0 _).2 ⟨_, hna, hcon _ hea hpaL, hea, rfl⟩)
          ((h0 _).2 ⟨_, hnb, hcon _ heb hpbL, heb, rfl⟩) (hmapL _ hpaL) (hmapL _ hpbL)
      obtain ⟨c, hc, hcL, hns⟩ := hhid
      obtain ⟨-, j, hj, hsj, hcj, hssj, hseg⟩ := P4 c hc hns
      have hSj : S = F.toLocal (D.state 2 j).1 := by
        rw [sc_mem_others] at hS
        rcases hS with h | ⟨j', hj', hsj', h⟩
        · simp only [Prod.mk.injEq] at h
          exact absurd h.1 hSo
        · simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1
          rw [hLA] at hSs
          have hss' := (hfinj.sSameSide_map_iff
            (s := line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b])
            (x := (D.state 2 i).1) (y := (D.state 2 j').1)).1 hSs
          rw [P5 j' j hj' hj h2 hcj hss' hssj]
      rw [hLA] at hXL
      obtain ⟨X0, hX0L, rfl⟩ := AffineSubspace.mem_map.1 hXL
      rw [hSj] at hXS
      have hX0S : X0 ∈ line[ℝ, (D.state 2 i).1, (D.state 2 j).1] := (hmemL _ _ X0).1 hXS
      have hX0 : X0 = p c := as_unique (D.sideEdge i) hqiL ((as_mem_L _ _).1 hX0L)
        ((as_mem_L _ _).1 hcL) hX0S (as_seg_line hseg)
      exact ⟨p c, ⟨c, hc, rfl⟩, by rw [hX0]; rfl⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have hc' : c ∈ D.corners := hc
    have hci : c ≠ i := fun h => hi.1 (h ▸ hc')
    by_cases hs : SeesOpaque (fun l => (D.state 2 l).1) i c
    · exact Set.mem_union_left _ ((h0 _).2 ⟨c, hci, hs, hc', rfl⟩)
    · obtain ⟨hcL, j, hj, hsj, hcj, hssj, hseg⟩ := P4 c hc' hs
      obtain ⟨j1, j2, h1, hs1, h2, hs2, hc1, hc2, hne, hl⟩ := P2
      have hLA : line[ℝ, F.toLocal (D.state 2 j1).1, F.toLocal (D.state 2 j2).1] =
          (line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b]).map (anAff F) := by
        rw [hline, hl]
      have hcab := hends c hc' hcL
      refine Set.mem_union_right _ ⟨F.toLocal (D.state 2 j1).1, F.toLocal (D.state 2 j2).1,
        ⟨(hstat _).2 ⟨j1, h1, hs1, hc1, rfl⟩, (hstat _).2 ⟨j2, h2, hs2, hc2, rfl⟩,
          fun h => hne (hinj h), ?_, ?_⟩, ?_, ?_, F.toLocal (D.state 2 j).1, ?_, ?_, ?_, ?_⟩
      · intro h
        exact P1.1 (by rw [← hl]; exact (hmemL _ _ _).1 h)
      · intro z hz
        obtain ⟨j', -, -, hc', rfl⟩ := (hstat z).1 hz
        exact (hwopp _ _ _ _).2 (by rw [hl]; exact P1.2 j' hc')
      · exact (hmemL _ _ _).2 (by rw [hl]; exact hcL)
      · intro Y Z hY hZ hYL hZL
        obtain ⟨y, -, hsy, hyc, rfl⟩ := (h0 Y).1 hY
        obtain ⟨z, -, hsz, hzc, rfl⟩ := (h0 Z).1 hZ
        have hyab := hends y hyc (by rw [← hl]; exact (hmemL _ _ _).1 hYL)
        have hzab := hends z hzc (by rw [← hl]; exact (hmemL _ _ _).1 hZL)
        rcases hyab with rfl | rfl <;> rcases hzab with rfl | rfl <;>
          rcases hcab with rfl | rfl <;>
          first | rfl | exact absurd hsy hs | exact absurd hsz hs
      · exact (sc_mem_others F (D.state 2) i _).2 (Or.inr ⟨j, hj, hsj, by rw [hcj]⟩)
      · intro h
        have h' : F.toLocal (D.state 2 j).1 = F.toLocal (D.state 2 i).1 := h
        have hq := hinj h'
        rw [hq] at hseg
        have := left_mem_openSegment_iff.1 hseg
        exact P1.1 (this ▸ hcL)
      · rw [hLA]
        exact (hfinj.sSameSide_map_iff (s := line[ℝ, p (D.sideEdge i).a, p (D.sideEdge i).b])
          (x := (D.state 2 i).1) (y := (D.state 2 j).1)).2 hssj
      · exact (hmemL (D.state 2 i).1 (D.state 2 j).1 (p c)).2 (as_seg_line hseg)

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
