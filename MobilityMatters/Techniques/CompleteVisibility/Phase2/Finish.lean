module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Anchor

@[expose] public section

/-!
# Phase 2 of complete visibility: place every remaining side robot on the parabola in round 4

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `phase2_finish` | PROVED (parabolic construction) |

Proof (hub task #1963). The rule `fiRule` reads only the opaque coloured view in the robot's
frame. Robots of colour `0`, `2` and `3` stay and turn `0`. A robot of colour `1` finds its side
line from two stationary seen robots (colour `0` or `1`) on opposite rays (`fiBase`): every
stationary robot lies in the closed half-plane of each edge, so both lie on the side line
(`fi_decode_base`). The moved robots of its side (colour `2` or `3`) are those separated from a
stationary seen robot by that line (`fiOuter`); moved robots of other sides stay strictly inside
this side's half-plane (`an_other_height`). Every moved robot of the side is in sight
(`fi_seen`): a blocker would be a moved robot of the same side, and the concavity of
`x ↦ x (L - x)` with a positive value at the observer's coordinate rules that out. The side has
two scouts and at least one anchor besides the robot (`fi_anchor_exists`: the side robot of
colour `1` nearest to an endpoint is an anchor), so three distinct parabola points are in sight.
The three-node Lagrange interpolation at the robot's own coordinate (`fi_lagrange`) returns its
parabola point; it uses ratios of inner products and an affine combination only, so it commutes
with every similarity frame, reflections included (`fi_target_loc`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-! ## Interpolation -/

/-- Lagrange interpolation at the observer `o` (ratio `0` on the line from `o` to `B`) through
three points with ratios `s₀`, `s₁`, `s₂`. -/
noncomputable def fiTarget (o B S0 S1 S2 : P) : P :=
  let s0 := anRatio B o S0
  let s1 := anRatio B o S1
  let s2 := anRatio B o S2
  o + ((s1 * s2 / ((s0 - s1) * (s0 - s2))) • (S0 - o) +
    (s0 * s2 / ((s1 - s0) * (s1 - s2))) • (S1 - o) +
    (s0 * s1 / ((s2 - s0) * (s2 - s1))) • (S2 - o))

/-- `fiTarget` commutes with every frame: computing the interpolation on the local coordinates of `o`, `B`, `S0`, `S1`, `S2` gives the local coordinates of the global interpolation point. It uses only ratios of inner products and an affine combination, so it holds for every similarity frame, reflections included. -/
theorem fi_target_loc (F : Frame) (o B S0 S1 S2 : P) :
    fiTarget (F.toLocal o) (F.toLocal B) (F.toLocal S0) (F.toLocal S1) (F.toLocal S2) =
      F.toLocal (fiTarget o B S0 S1 S2) := by
  simp only [fiTarget, an_ratio_loc, sc_toLocal_sub, an_toLocal_add, map_add, map_smul]

/-- **Three-node Lagrange interpolation is exact on the parabola.** -/
theorem fi_lagrange (Q u n : P) (hu : ‖u‖ = 1) (hnu : inner ℝ n u = 0) (c L xo xB x0 x1 x2 : ℝ)
    (hB : xB ≠ xo) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) {o B S0 S1 S2 : P}
    (ho : o = Q + xo • u) (hBe : B = Q + xB • u)
    (hS0 : S0 = Q + x0 • u + (c * x0 * (L - x0)) • n)
    (hS1 : S1 = Q + x1 • u + (c * x1 * (L - x1)) • n)
    (hS2 : S2 = Q + x2 • u + (c * x2 * (L - x2)) • n) :
    fiTarget o B S0 S1 S2 = Q + xo • u + (c * xo * (L - xo)) • n := by
  subst ho hBe hS0 hS1 hS2
  have hd : xB - xo ≠ 0 := sub_ne_zero.2 hB
  have hr : ∀ x q : ℝ, anRatio (Q + xB • u) (Q + xo • u) (Q + x • u + q • n) =
      (x - xo) / (xB - xo) := by
    intro x q
    unfold anRatio
    rw [show Q + x • u + q • n - (Q + xo • u) = (x - xo) • u + q • n by module,
      show Q + xB • u - (Q + xo • u) = (xB - xo) • u by module]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hnu, norm_smul, Real.norm_eq_abs, sq_abs,
      one_pow, mul_one, mul_zero, add_zero]
    field_simp
  simp only [fiTarget, hr]
  generalize hs0 : (x0 - xo) / (xB - xo) = s0
  generalize hs1 : (x1 - xo) / (xB - xo) = s1
  generalize hs2 : (x2 - xo) / (xB - xo) = s2
  have ex0 : x0 = xo + s0 * (xB - xo) := by rw [← hs0, div_mul_cancel₀ _ hd]; ring
  have ex1 : x1 = xo + s1 * (xB - xo) := by rw [← hs1, div_mul_cancel₀ _ hd]; ring
  have ex2 : x2 = xo + s2 * (xB - xo) := by rw [← hs2, div_mul_cancel₀ _ hd]; ring
  subst ex0 ex1 ex2
  have d01 : s0 - s1 ≠ 0 := by intro h; apply h01; rw [show s0 = s1 by linarith]
  have d02 : s0 - s2 ≠ 0 := by intro h; apply h02; rw [show s0 = s2 by linarith]
  have d12 : s1 - s2 ≠ 0 := by intro h; apply h12; rw [show s1 = s2 by linarith]
  have d10 : s1 - s0 ≠ 0 := by intro h; apply d01; linarith
  have d20 : s2 - s0 ≠ 0 := by intro h; apply d02; linarith
  have d21 : s2 - s1 ≠ 0 := by intro h; apply d12; linarith
  have E0 : s1 * s2 / ((s0 - s1) * (s0 - s2)) + s0 * s2 / ((s1 - s0) * (s1 - s2)) +
      s0 * s1 / ((s2 - s0) * (s2 - s1)) = 1 := by
    field_simp
    ring
  have E1 : s1 * s2 / ((s0 - s1) * (s0 - s2)) * s0 + s0 * s2 / ((s1 - s0) * (s1 - s2)) * s1 +
      s0 * s1 / ((s2 - s0) * (s2 - s1)) * s2 = 0 := by
    field_simp
    ring
  have E2 : s1 * s2 / ((s0 - s1) * (s0 - s2)) * s0 ^ 2 +
      s0 * s2 / ((s1 - s0) * (s1 - s2)) * s1 ^ 2 +
      s0 * s1 / ((s2 - s0) * (s2 - s1)) * s2 ^ 2 = 0 := by
    field_simp
    ring
  have key1 : s1 * s2 / ((s0 - s1) * (s0 - s2)) * (xo + s0 * (xB - xo) - xo) +
      s0 * s2 / ((s1 - s0) * (s1 - s2)) * (xo + s1 * (xB - xo) - xo) +
      s0 * s1 / ((s2 - s0) * (s2 - s1)) * (xo + s2 * (xB - xo) - xo) = 0 := by
    linear_combination (xB - xo) * E1
  have key2 : s1 * s2 / ((s0 - s1) * (s0 - s2)) *
        (c * (xo + s0 * (xB - xo)) * (L - (xo + s0 * (xB - xo)))) +
      s0 * s2 / ((s1 - s0) * (s1 - s2)) *
        (c * (xo + s1 * (xB - xo)) * (L - (xo + s1 * (xB - xo)))) +
      s0 * s1 / ((s2 - s0) * (s2 - s1)) *
        (c * (xo + s2 * (xB - xo)) * (L - (xo + s2 * (xB - xo)))) = c * xo * (L - xo) := by
    linear_combination (c * xo * (L - xo)) * E0 + (c * (xB - xo) * (L - 2 * xo)) * E1 -
      (c * (xB - xo) ^ 2) * E2
  linear_combination (norm := module) key1 • u + key2 • n

/-! ## Round 4 -/

/-- In round 4 the own position in the view of robot `i` through frame `F` is the local image of its position `(D.state 4 i).1` (by definition). -/
theorem fi_view_own {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) (i : Fin k) :
    (viewOf F (D.state 4) i).own = F.toLocal (D.state 4 i).1 := rfl

/-- Case split of the round-4 configuration: every robot `j` either is stationary at its start `p j` with colour `0` or `1`, or is a side robot (not a corner) that has moved to its parabola point `D.arcPoint j` with colour `2` or `3`. -/
theorem fi_cases {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (j : Fin k) :
    ((D.state 4 j).1 = p j ∧ ((D.state 4 j).2 = 0 ∨ (D.state 4 j).2 = 1)) ∨
      (j ∉ D.corners ∧ (D.state 4 j).1 = D.arcPoint j ∧
        ((D.state 4 j).2 = 2 ∨ (D.state 4 j).2 = 3)) := by
  rw [an_state4]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · exact Or.inr ⟨h1, rfl, Or.inl rfl⟩
  · exact Or.inr ⟨h1, rfl, Or.inr rfl⟩
  · exact Or.inl ⟨rfl, Or.inr rfl⟩

/-- A robot of colour `0` or `1` in round 4 is at its start position `p j`. -/
theorem fi_stat {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (h : (D.state 4 j).2 = 0 ∨ (D.state 4 j).2 = 1) : (D.state 4 j).1 = p j := by
  rcases fi_cases D j with ⟨h1, -⟩ | ⟨-, -, h2⟩
  · exact h1
  · exfalso
    rcases h with h | h <;> rcases h2 with h2 | h2 <;> rw [h] at h2 <;>
      exact absurd h2 (by decide)

/-- A robot of colour `2` or `3` in round 4 is not a corner and stands at its parabola point `D.arcPoint j`. -/
theorem fi_mov {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {j : Fin k}
    (h : (D.state 4 j).2 = 2 ∨ (D.state 4 j).2 = 3) :
    j ∉ D.corners ∧ (D.state 4 j).1 = D.arcPoint j := by
  rcases fi_cases D j with ⟨-, h1⟩ | ⟨hc, h2, -⟩
  · exfalso
    rcases h with h | h <;> rcases h1 with h1 | h1 <;> rw [h] at h1 <;>
      exact absurd h1 (by decide)
  · exact ⟨hc, h2⟩

/-- A robot whose round-4 position lies on a segment between two start positions `p j1` and `p j2` is stationary: it is at `p l` with colour `0` or `1` (parabola points avoid such segments, `an_arc_ne_seg`). -/
theorem fi_seg_stat {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {l j1 j2 : Fin k}
    (h : (D.state 4 l).1 ∈ segment ℝ (p j1) (p j2)) :
    (D.state 4 l).1 = p l ∧ ((D.state 4 l).2 = 0 ∨ (D.state 4 l).2 = 1) := by
  rcases fi_cases D l with h1 | ⟨hc, h2, -⟩
  · exact h1
  · rw [h2] at h
    exact absurd h (an_arc_ne_seg D l hc j1 j2)

/-- A positive height above a side line in round 4 is a moved robot of that side. -/
theorem fi_pos_height {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i j : Fin k)
    (h : 0 < (D.sideEdge i).height (D.state 4 j).1) :
    j ∉ D.corners ∧ D.edgeAt j = D.edgeAt i ∧ (D.state 4 j).1 = D.arcPoint j := by
  rcases fi_cases D j with ⟨h1, -⟩ | ⟨hc, h2, -⟩
  · rw [h1] at h
    exact absurd h (not_lt.2 ((D.sideEdge i).supports j))
  · refine ⟨hc, ?_, h2⟩
    by_contra hE
    have := an_other_height D j hc (D.edgeAt i) hE
    change (D.sideEdge i).height (D.arcPoint j) < 0 at this
    rw [h2] at h
    linarith

/-- For a side robot `m`, the height of its parabola point above its side line is `D.coeff * x * (L - x)`, where `x` is the coordinate of `p m` along the side and `L` the side length. -/
theorem fi_arc_height {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (m : Fin k)
    (hm : m ∉ D.corners) :
    (D.sideEdge m).height (D.arcPoint m) = D.coeff * (D.sideEdge m).along (p m) *
      ((D.sideEdge m).length - (D.sideEdge m).along (p m)) := by
  rw [an_arc_eq, an_normal_shift, (sc_side D hm).1, real_inner_self_eq_norm_sq,
    (D.sideEdge m).unit_n]
  ring

/-- Every moved robot of the observer's side is in sight in round 4 (concavity). -/
theorem fi_seen {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i m : Fin k}
    (hi : i ∉ D.corners) (hi4 : (D.state 4 i).1 = p i) (hmc : m ∉ D.corners)
    (hmE : D.edgeAt m = D.edgeAt i) (hm4 : (D.state 4 m).1 = D.arcPoint m) :
    SeesOpaque (fun l => (D.state 4 l).1) i m := by
  intro l hli hlm hmem
  dsimp only at hmem
  rw [hi4, hm4] at hmem
  obtain ⟨a, b, ha, hb, hab, hq⟩ := hmem
  have hsm : D.sideEdge m = D.sideEdge i := an_sideEdge_eq D hmE
  obtain ⟨hi0, hxi0, hxiL⟩ := sc_side D hi
  have hmh := fi_arc_height D m hmc
  have hma := an_arc_along D m
  obtain ⟨-, hxm0, hxmL⟩ := sc_side D hmc
  rw [hsm] at hmh hma hxm0 hxmL
  have hc := an_coeff_pos D
  have hpos : 0 < (D.sideEdge i).height (D.arcPoint m) := by
    rw [hmh]; exact mul_pos (mul_pos hc hxm0) (sub_pos.2 hxmL)
  have hlh : 0 < (D.sideEdge i).height (D.state 4 l).1 := by
    rw [← hq, an_height_comb _ _ _ a b hab, hi0, mul_zero, zero_add]
    exact mul_pos hb hpos
  obtain ⟨hlc, hlE, hl4⟩ := fi_pos_height D i l hlh
  have hsl : D.sideEdge l = D.sideEdge i := an_sideEdge_eq D hlE
  have hlh' := fi_arc_height D l hlc
  have hla := an_arc_along D l
  rw [hsl] at hlh' hla
  rw [hl4] at hq
  have eh := congrArg (D.sideEdge i).height hq
  have ea := congrArg (D.sideEdge i).along hq
  rw [an_height_comb _ _ _ a b hab, hi0, hmh, hlh'] at eh
  rw [an_along_comb _ _ _ a b hab, hma, hla] at ea
  rw [← ea] at eh
  obtain rfl : a = 1 - b := by linarith
  have key : D.coeff * ((1 - b) * ((D.sideEdge i).along (p i) *
      ((D.sideEdge i).length - (D.sideEdge i).along (p i))) +
      (1 - b) * b * ((D.sideEdge i).along (p i) - (D.sideEdge i).along (p m)) ^ 2) = 0 := by
    linear_combination -eh
  have : 0 < D.coeff * ((1 - b) * ((D.sideEdge i).along (p i) *
      ((D.sideEdge i).length - (D.sideEdge i).along (p i))) +
      (1 - b) * b * ((D.sideEdge i).along (p i) - (D.sideEdge i).along (p m)) ^ 2) :=
    mul_pos hc (add_pos_of_pos_of_nonneg (mul_pos ha (mul_pos hxi0 (sub_pos.2 hxiL)))
      (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)))
  linarith

/-- The first robot from `p i` towards a stationary robot `J` is stationary and in sight. -/
theorem fi_first {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k}
    (hi4 : (D.state 4 i).1 = p i) (J : Fin k) (hJi : p J ≠ p i)
    (hJ4 : (D.state 4 J).1 = p J) :
    ∃ l, l ≠ i ∧ SeesOpaque (fun l => (D.state 4 l).1) i l ∧
      ((D.state 4 l).2 = 0 ∨ (D.state 4 l).2 = 1) ∧ (D.state 4 l).1 = p l ∧
      ∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ a + b = 1 ∧ a • p i + b • p J = p l := by
  obtain ⟨l, hli, hsee, hseg, hne⟩ := an_first (fun l => (D.state 4 l).1) i J (p J)
    (by rw [hJ4, hi4]; exact right_mem_segment _ _ _)
    (by rw [hJ4, hi4]; exact hJi)
  rw [hi4] at hseg hne
  obtain ⟨hl4, hcol⟩ := fi_seg_stat D hseg
  rw [hl4] at hseg hne
  obtain ⟨a, b, ha, hb, hab, hq⟩ := hseg
  have hbpos : 0 < b := by
    rcases hb.lt_or_eq with hb' | hb'
    · exact hb'
    · exfalso
      apply hne
      rw [← hq, ← hb', show a = 1 by linarith]
      simp
  exact ⟨l, hli, hsee, hcol, hl4, a, b, ha, hbpos, hab, hq⟩

/-- A stationary robot strictly inside the side's half-plane is in sight. -/
theorem fi_inner_seen {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k}
    (hi : i ∉ D.corners) (hi4 : (D.state 4 i).1 = p i) :
    ∃ l, l ≠ i ∧ SeesOpaque (fun l => (D.state 4 l).1) i l ∧
      ((D.state 4 l).2 = 0 ∨ (D.state 4 l).2 = 1) ∧ (D.state 4 l).1 = p l ∧
      (D.sideEdge i).height (p l) < 0 := by
  obtain ⟨c, hc, hneg⟩ := an_corner_neg D (D.edgeAt i)
  change (D.sideEdge i).height (p c) < 0 at hneg
  have hc4 : (D.state 4 c).1 = p c := by rw [an_state4, ite_eq_left hc]
  have hci : p c ≠ p i := fun h => hi (sc_inj D h ▸ hc)
  obtain ⟨l, hli, hsee, hcol, hl4, a, b, ha, hb, hab, hq⟩ := fi_first D hi4 c hci hc4
  refine ⟨l, hli, hsee, hcol, hl4, ?_⟩
  rw [← hq, an_height_comb _ _ _ a b hab, (sc_side D hi).1, mul_zero, zero_add]
  exact mul_neg_of_pos_of_neg hb hneg

/-! ## The rule -/

/-- A stationary seen robot `B`, not the observer, with a stationary seen robot on the
opposite ray. -/
def fiBase (v : CView 4) (B : P) : Prop :=
  B ≠ v.own ∧ (∃ c, (B, c) ∈ v.othersLights ∧ (c = 0 ∨ c = 1)) ∧
    ∃ r c, (r, c) ∈ v.othersLights ∧ (c = 0 ∨ c = 1) ∧ v.own ∈ openSegment ℝ B r

/-- A seen moved robot separated by the line through the observer and `B` from a stationary
seen robot. -/
def fiOuter (v : CView 4) (B S : P) : Prop :=
  (∃ c, (S, c) ∈ v.othersLights ∧ (c = 2 ∨ c = 3)) ∧
    ∃ r c, (r, c) ∈ v.othersLights ∧ (c = 0 ∨ c = 1) ∧
      ∃ y ∈ openSegment ℝ S r, ∃ μ : ℝ, y = v.own + μ • (B - v.own)

/-- A good tuple `(B, S0, S1, S2)` in a view: `B` is a base (`fiBase`), and `S0`, `S1`, `S2` are three pairwise distinct moved robots separated from a stationary seen robot by the line through the observer and `B` (`fiOuter`). -/
def fiGood (v : CView 4) (t : P × P × P × P) : Prop :=
  fiBase v t.1 ∧ fiOuter v t.1 t.2.1 ∧ fiOuter v t.1 t.2.2.1 ∧ fiOuter v t.1 t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2

open Classical in
/-- The round-4 rule. A robot of colour `1` that sees a good tuple chooses one (`Classical.epsilon`) and moves to the Lagrange interpolation `fiTarget` at its own position through the three moved robots, turning colour `0`; every other robot stays and turns colour `0`. -/
noncomputable def fiRule (v : CView 4) : P × Fin 4 :=
  if v.ownLight = some 1 ∧ ∃ t, fiGood v t then
    (fiTarget v.own (Classical.epsilon (fiGood v)).1 (Classical.epsilon (fiGood v)).2.1
      (Classical.epsilon (fiGood v)).2.2.1 (Classical.epsilon (fiGood v)).2.2.2, 0)
  else (v.own, 0)

/-- If robot `i` is stationary with colour `1` in round 4, every entry of colour `0` or `1` among the other lights of its view is the local image `F.toLocal (p j)` of some start position. -/
theorem fi_stat_mem {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi4 : D.state 4 i = (p i, 1)) {z : P} {c : Fin 4}
    (hz : (z, c) ∈ (viewOf F (D.state 4) i).othersLights) (hc : c = 0 ∨ c = 1) :
    ∃ j, z = F.toLocal (p j) := by
  rcases (sc_mem_others F (D.state 4) i (z, c)).1 hz with h | ⟨j, -, -, heq⟩
  · rw [hi4] at h
    exact ⟨i, (Prod.mk.inj h).1⟩
  · refine ⟨j, ?_⟩
    rw [← (Prod.mk.inj heq).1, fi_stat D (by rw [(Prod.mk.inj heq).2]; exact hc)]

/-- Decoding the base: for a side robot `i` at `p i` with colour `1`, a point `B` satisfying `fiBase` in its round-4 view is the local image of a start position `p jb` on the side line of `i` (height `0`) with `p jb ≠ p i`. Both stationary robots lie in the closed half-plane of the side, and `p i` is strictly between them, so both are on the line. -/
theorem fi_decode_base {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hi4 : D.state 4 i = (p i, 1)) {B : P}
    (h : fiBase (viewOf F (D.state 4) i) B) :
    ∃ jb, B = F.toLocal (p jb) ∧ (D.sideEdge i).height (p jb) = 0 ∧ p jb ≠ p i := by
  obtain ⟨hBo, ⟨c, hB, hc⟩, r, c', hr, hc', ho⟩ := h
  have hown : (viewOf F (D.state 4) i).own = F.toLocal (p i) := by
    rw [fi_view_own, hi4]
  rw [hown] at hBo ho
  obtain ⟨jb, rfl⟩ := fi_stat_mem D F hi4 hB hc
  obtain ⟨jr, rfl⟩ := fi_stat_mem D F hi4 hr hc'
  rw [an_mem_openSegment] at ho
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := ho
  have h1 := an_height_comb (D.sideEdge i) (p jb) (p jr) a b hab
  rw [hcomb, (sc_side D hi).1] at h1
  have hA0 : (D.sideEdge i).height (p jb) ≤ 0 := (D.sideEdge i).supports jb
  have hR0 : (D.sideEdge i).height (p jr) ≤ 0 := (D.sideEdge i).supports jr
  have hpa := mul_nonpos_of_nonneg_of_nonpos ha.le hA0
  have hpb := mul_nonpos_of_nonneg_of_nonpos hb.le hR0
  have h0 : a * (D.sideEdge i).height (p jb) = 0 := by linarith
  exact ⟨jb, rfl, (mul_eq_zero.1 h0).resolve_left ha.ne', fun h => hBo (by rw [h])⟩

/-- Decoding an outer robot: for a side robot `i` at `p i` with colour `1` and a start position `p jb` on its side line, every `S` satisfying `fiOuter` relative to `F.toLocal (p jb)` is the local image of the parabola point of a non-corner robot `m` of the same side (`D.sideEdge m = D.sideEdge i`). Moved robots of other sides lie strictly inside the half-plane (`an_other_height`), so they cannot be separated from a stationary robot by the side line. -/
theorem fi_decode_outer {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hi4 : D.state 4 i = (p i, 1)) {jb : Fin k}
    (hjb0 : (D.sideEdge i).height (p jb) = 0) {S : P}
    (h : fiOuter (viewOf F (D.state 4) i) (F.toLocal (p jb)) S) :
    ∃ m, m ∉ D.corners ∧ D.sideEdge m = D.sideEdge i ∧ S = F.toLocal (D.arcPoint m) := by
  obtain ⟨⟨c, hS, hc⟩, r, c', hr, hc', y, hy, μ, hμ⟩ := h
  have hown : (viewOf F (D.state 4) i).own = F.toLocal (p i) := by
    rw [fi_view_own, hi4]
  rcases (sc_mem_others F (D.state 4) i (S, c)).1 hS with h | ⟨m, -, -, heq⟩
  · rw [hi4] at h
    have h1 : c = 1 := (Prod.mk.inj h).2
    rcases hc with rfl | rfl <;> exact absurd h1 (by decide)
  obtain ⟨hmc, hpm⟩ := fi_mov D (by rw [(Prod.mk.inj heq).2]; exact hc)
  have hS' : S = F.toLocal (D.arcPoint m) := by rw [← (Prod.mk.inj heq).1, hpm]
  obtain ⟨jr, rfl⟩ := fi_stat_mem D F hi4 hr hc'
  have hyg : y = F.toLocal (F.toGlobal y) := (F.toLocal_toGlobal y).symm
  rw [hyg, hS', an_mem_openSegment] at hy
  rw [hyg, hown, an_line] at hμ
  have hy0 : (D.sideEdge i).height (F.toGlobal y) = 0 := by
    rw [hμ, an_height_line, (sc_side D hi).1, hjb0]
    ring
  have hE : D.edgeAt m = D.edgeAt i := by
    by_contra hE
    have hneg : (D.sideEdge i).height (D.arcPoint m) < 0 :=
      an_other_height D m hmc (D.edgeAt i) hE
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hy
    have := an_height_comb (D.sideEdge i) (D.arcPoint m) (p jr) a b hab
    rw [hcomb, hy0] at this
    have hR0 : (D.sideEdge i).height (p jr) ≤ 0 := (D.sideEdge i).supports jr
    have h1 := mul_neg_of_pos_of_neg ha hneg
    have h2 := mul_nonpos_of_nonneg_of_nonpos hb.le hR0
    linarith
  exact ⟨m, hmc, an_sideEdge_eq D hE, hS'⟩

/-- Correctness of the target: for a side robot `i` at `p i` with colour `1` and a good tuple `(B, S0, S1, S2)` in its round-4 view, the global image of `fiTarget` at its own local position is its parabola point `D.arcPoint i`. The tuple decodes to a point on the side line and three distinct parabola points of the side, and the three-node interpolation is exact (`fi_lagrange`). -/
theorem fi_correct {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hi4 : D.state 4 i = (p i, 1)) {B S0 S1 S2 : P}
    (hg : fiGood (viewOf F (D.state 4) i) (B, S0, S1, S2)) :
    F.toGlobal (fiTarget (F.toLocal (p i)) B S0 S1 S2) = D.arcPoint i := by
  obtain ⟨hb, ho0, ho1, ho2, h01, h02, h12⟩ := hg
  obtain ⟨jb, rfl, hjb0, hjbi⟩ := fi_decode_base D F hi hi4 hb
  obtain ⟨m0, hm0c, hs0, rfl⟩ := fi_decode_outer D F hi hi4 hjb0 ho0
  obtain ⟨m1, hm1c, hs1, rfl⟩ := fi_decode_outer D F hi hi4 hjb0 ho1
  obtain ⟨m2, hm2c, hs2, rfl⟩ := fi_decode_outer D F hi hi4 hjb0 ho2
  rw [fi_target_loc, F.toGlobal_toLocal]
  obtain ⟨hi0, -, -⟩ := sc_side D hi
  have harc : ∀ m, m ∉ D.corners → D.sideEdge m = D.sideEdge i →
      D.arcPoint m = p (D.sideEdge i).a + (D.sideEdge i).along (p m) • (D.sideEdge i).u +
        (D.coeff * (D.sideEdge i).along (p m) *
          ((D.sideEdge i).length - (D.sideEdge i).along (p m))) • (D.sideEdge i).n := by
    intro m hmc hm
    have hm0 := (sc_side D hmc).1
    rw [hm] at hm0
    rw [an_arc_eq, hm]
    have := an_on_line (D.sideEdge i) (p m) hm0
    linear_combination (norm := module) this
  have hne : ∀ m m', m ∉ D.corners → m' ∉ D.corners → D.sideEdge m = D.sideEdge i →
      D.sideEdge m' = D.sideEdge i → F.toLocal (D.arcPoint m) ≠ F.toLocal (D.arcPoint m') →
      (D.sideEdge i).along (p m) ≠ (D.sideEdge i).along (p m') := by
    intro m m' hm hm' hs hs' hn h
    apply hn
    rw [harc m hm hs, harc m' hm' hs', h]
  have hxB : (D.sideEdge i).along (p jb) ≠ (D.sideEdge i).along (p i) := by
    intro h
    apply hjbi
    have e1 := an_on_line (D.sideEdge i) (p jb) hjb0
    have e2 := an_on_line (D.sideEdge i) (p i) hi0
    rw [h] at e1
    exact e1.trans e2.symm
  rw [harc i hi rfl]
  exact fi_lagrange _ _ _ (D.sideEdge i).unit_u (sc_nu _) D.coeff (D.sideEdge i).length _ _ _ _ _
    hxB (hne m0 m1 hm0c hm1c hs0 hs1 h01) (hne m0 m2 hm0c hm2c hs0 hs2 h02)
    (hne m1 m2 hm1c hm2c hs1 hs2 h12) (an_on_line _ _ hi0) (an_on_line _ _ hjb0)
    (harc m0 hm0c hs0) (harc m1 hm1c hs1) (harc m2 hm2c hs2)

/-- Existence of a base: a side robot `i` at `p i` with colour `1` in round 4 sees a stationary robot `p jb` on its side line with a different coordinate along the side, satisfying `fiBase` in its view. The first robots from `p i` towards the two corner ends of the side are stationary, in sight and on opposite sides of `p i`. -/
theorem fi_base_exists {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hi4 : D.state 4 i = (p i, 1)) :
    ∃ jb, (D.sideEdge i).height (p jb) = 0 ∧
      (D.sideEdge i).along (p jb) ≠ (D.sideEdge i).along (p i) ∧
      fiBase (viewOf F (D.state 4) i) (F.toLocal (p jb)) := by
  have hi4' : (D.state 4 i).1 = p i := by rw [hi4]
  obtain ⟨hi0, hxi0, hxiL⟩ := sc_side D hi
  have hends : (D.sideEdge i).a ∈ D.corners ∧ (D.sideEdge i).b ∈ D.corners :=
    D.ends (D.edgeAt i)
  have hA4 : (D.state 4 (D.sideEdge i).a).1 = p (D.sideEdge i).a := by
    rw [an_state4, ite_eq_left hends.1]
  have hB4 : (D.state 4 (D.sideEdge i).b).1 = p (D.sideEdge i).b := by
    rw [an_state4, ite_eq_left hends.2]
  have hAi : p (D.sideEdge i).a ≠ p i := fun h => hi (sc_inj D h ▸ hends.1)
  have hBi : p (D.sideEdge i).b ≠ p i := fun h => hi (sc_inj D h ▸ hends.2)
  obtain ⟨la, hlai, hseea, hcola, hla4, a, b, ha, hb, hab, hqa⟩ := fi_first D hi4' _ hAi hA4
  obtain ⟨lb, hlbi, hseeb, hcolb, hlb4, a', b', ha', hb', hab', hqb⟩ :=
    fi_first D hi4' _ hBi hB4
  have hla0 : (D.sideEdge i).height (p la) = 0 := by
    rw [← hqa, an_height_comb _ _ _ a b hab, hi0, (sc_edge_a _).2]; ring
  have hlb0 : (D.sideEdge i).height (p lb) = 0 := by
    rw [← hqb, an_height_comb _ _ _ a' b' hab', hi0, (sc_edge_b _).2]; ring
  have hxla : (D.sideEdge i).along (p la) < (D.sideEdge i).along (p i) := by
    rw [← hqa, an_along_comb _ _ _ a b hab, (sc_edge_a _).1, show a = 1 - b by linarith]
    nlinarith [mul_pos hb hxi0]
  have hxlb : (D.sideEdge i).along (p i) < (D.sideEdge i).along (p lb) := by
    rw [← hqb, an_along_comb _ _ _ a' b' hab', (sc_edge_b _).1, show a' = 1 - b' by linarith]
    nlinarith [mul_pos hb' (sub_pos.2 hxiL)]
  refine ⟨la, hla0, hxla.ne, ?_, ⟨(D.state 4 la).2, ?_, hcola⟩, F.toLocal (p lb),
    (D.state 4 lb).2, ?_, hcolb, ?_⟩
  · rw [fi_view_own, hi4']
    intro h
    have := sc_toLocal_injective F h
    rw [this] at hxla
    exact lt_irrefl _ hxla
  · exact (sc_mem_others F (D.state 4) i _).2 (Or.inr ⟨la, hlai, hseea, by rw [hla4]⟩)
  · exact (sc_mem_others F (D.state 4) i _).2 (Or.inr ⟨lb, hlbi, hseeb, by rw [hlb4]⟩)
  · rw [fi_view_own, hi4', an_mem_openSegment]
    exact an_open_line' (D.sideEdge i) _ _ _ hi0 hla0 hlb0 (Or.inl ⟨hxla, hxlb⟩)

/-- Every moved robot `m ≠ i` of the observer's side (not a corner, at its parabola point, colour `2` or `3`) satisfies `fiOuter` in the round-4 view of a side robot `i` at `p i` with colour `1`, relative to a base `p jb` on the side line with a different coordinate than `p i`. The robot `m` is in sight (`fi_seen`), and the segment from it to a seen stationary robot strictly inside the half-plane (`fi_inner_seen`) crosses the line through `p i` and `p jb`. -/
theorem fi_outer_exists {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hi4 : D.state 4 i = (p i, 1)) {jb : Fin k}
    (hjb0 : (D.sideEdge i).height (p jb) = 0)
    (hxB : (D.sideEdge i).along (p jb) ≠ (D.sideEdge i).along (p i)) {m : Fin k}
    (hmc : m ∉ D.corners) (hmE : D.edgeAt m = D.edgeAt i)
    (hm4 : (D.state 4 m).1 = D.arcPoint m)
    (hcol : (D.state 4 m).2 = 2 ∨ (D.state 4 m).2 = 3) (hmi : m ≠ i) :
    fiOuter (viewOf F (D.state 4) i) (F.toLocal (p jb)) (F.toLocal (D.arcPoint m)) := by
  have hi4' : (D.state 4 i).1 = p i := by rw [hi4]
  obtain ⟨l, hli, hseel, hcoll, hpl, hneg⟩ := fi_inner_seen D hi hi4'
  have hsee := fi_seen D hi hi4' hmc hmE hm4
  refine ⟨⟨(D.state 4 m).2,
      (sc_mem_others F (D.state 4) i _).2 (Or.inr ⟨m, hmi, hsee, by rw [hm4]⟩), hcol⟩,
    F.toLocal (p l), (D.state 4 l).2,
    (sc_mem_others F (D.state 4) i _).2 (Or.inr ⟨l, hli, hseel, by rw [hpl]⟩), hcoll, ?_⟩
  have hsm : D.sideEdge m = D.sideEdge i := an_sideEdge_eq D hmE
  have hS : 0 < (D.sideEdge i).height (D.arcPoint m) := by
    have := an_own_height D m hmc; rwa [hsm] at this
  set hSv := (D.sideEdge i).height (D.arcPoint m) with hSdef
  set hRv := (D.sideEdge i).height (p l) with hRdef
  have hden : 0 < hSv - hRv := by linarith
  set ν := hSv / (hSv - hRv) with hν
  have hν0 : 0 < ν := div_pos hS hden
  have hν1 : ν < 1 := (div_lt_one hden).2 (by linarith)
  set y := D.arcPoint m + ν • (p l - D.arcPoint m) with hydef
  have hy0 : (D.sideEdge i).height y = 0 := by
    rw [hydef, an_height_line, ← hSdef, ← hRdef, hν]
    field_simp
    ring
  refine ⟨F.toLocal y, ?_, ((D.sideEdge i).along y - (D.sideEdge i).along (p i)) /
    ((D.sideEdge i).along (p jb) - (D.sideEdge i).along (p i)), ?_⟩
  · rw [an_mem_openSegment]
    exact ⟨1 - ν, ν, by linarith, hν0, by ring, by rw [hydef]; module⟩
  · rw [fi_view_own, hi4', an_line]
    have hY := an_on_line (D.sideEdge i) y hy0
    have hI := an_on_line (D.sideEdge i) (p i) (sc_side D hi).1
    have hJ := an_on_line (D.sideEdge i) (p jb) hjb0
    set μ := ((D.sideEdge i).along y - (D.sideEdge i).along (p i)) /
      ((D.sideEdge i).along (p jb) - (D.sideEdge i).along (p i)) with hμ
    have hμ' : μ * ((D.sideEdge i).along (p jb) - (D.sideEdge i).along (p i)) =
        (D.sideEdge i).along y - (D.sideEdge i).along (p i) := by
      rw [hμ]; field_simp [sub_ne_zero.2 hxB]
    linear_combination (norm := module) hY - hI - μ • hJ + μ • hI - hμ' • (D.sideEdge i).u

/-- A side robot of colour `1` in round 4 has an anchor of its side other than itself. -/
theorem fi_anchor_exists {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) (ha : ¬ D.anchor i) :
    ∃ j, D.anchor j ∧ D.edgeAt j = D.edgeAt i ∧ j ≠ i := by
  classical
  let T : Finset (Fin k) := Finset.univ.filter
    (fun j => j ∉ D.corners ∧ ¬ D.scout j ∧ D.edgeAt j = D.edgeAt i)
  have hT : T.Nonempty := ⟨i, by simp [T, hi, hs]⟩
  obtain ⟨j, hjT, hmin⟩ := T.exists_min_image (fun j => (D.sideEdge i).along (p j)) hT
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hjT
  obtain ⟨hjc, hjs, hjE⟩ := hjT
  have hsj : D.sideEdge j = D.sideEdge i := an_sideEdge_eq D hjE
  have hanc : D.anchor j := by
    refine ⟨hjc, hjs, (D.sideEdge i).a, (D.ends (D.edgeAt i)).1, ?_, ?_⟩
    · rw [hsj]; exact (sc_edge_a _).2
    · intro l hlj hla hls hmem
      obtain ⟨hj0, hxj0, hxjL⟩ := sc_side D hjc
      rw [hsj] at hj0 hxj0 hxjL
      obtain ⟨a, b, ha, hb, hab, hq⟩ := hmem
      have hl0 : (D.sideEdge i).height (p l) = 0 := by
        rw [← hq, an_height_comb _ _ _ a b hab, hj0, (sc_edge_a _).2]; ring
      have hxl : (D.sideEdge i).along (p l) = a * (D.sideEdge i).along (p j) := by
        rw [← hq, an_along_comb _ _ _ a b hab, (sc_edge_a _).1]; ring
      have hxl0 : 0 < (D.sideEdge i).along (p l) := by rw [hxl]; exact mul_pos ha hxj0
      have hxlj : (D.sideEdge i).along (p l) < (D.sideEdge i).along (p j) := by
        rw [hxl, show a = 1 - b by linarith]
        nlinarith [mul_pos hb hxj0]
      have hlc : l ∉ D.corners := by
        intro hlc
        have hce : l = (D.sideEdge i).a ∨ l = (D.sideEdge i).b :=
          (D.corner_on_edge (D.edgeAt i) l hlc).1 hl0
        rcases hce with rfl | rfl
        · linarith [(sc_edge_a (D.sideEdge i)).1]
        · linarith [(sc_edge_b (D.sideEdge i)).1]
      have hlE : D.edgeAt l = D.edgeAt i := an_edgeAt D (D.edgeAt i) l hlc hl0
      have := hmin l (by simp [T, hlc, hls, hlE])
      linarith
  refine ⟨j, hanc, hjE, ?_⟩
  rintro rfl
  exact ha hanc

/-- Two distinct non-corner robots of the same side have distinct parabola points, in every frame. -/
theorem fi_arc_ne {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {m m' : Fin k}
    (hm : m ∉ D.corners) (hm' : m' ∉ D.corners) (hE : D.edgeAt m = D.edgeAt m')
    (hne : m ≠ m') : F.toLocal (D.arcPoint m) ≠ F.toLocal (D.arcPoint m') := by
  intro h
  have h' := sc_toLocal_injective F h
  have hsE : D.sideEdge m' = D.sideEdge m := an_sideEdge_eq D hE.symm
  have ea := congrArg (D.sideEdge m).along h'
  have e2 := an_arc_along D m'
  rw [hsE] at e2
  rw [an_arc_along, e2] at ea
  have h0 := (sc_side D hm).1
  have h0' := (sc_side D hm').1
  rw [hsE] at h0'
  have e1 := an_on_line (D.sideEdge m) (p m) h0
  have e3 := an_on_line (D.sideEdge m) (p m') h0'
  rw [ea] at e1
  exact hne (sc_inj D (e1.trans e3.symm))

/-- A side robot of colour `1` in round 4 (not a corner, scout or anchor) sees a good tuple: a base from `fi_base_exists`, the two scouts of its side (`an_scout_seen`) and an anchor other than itself (`fi_anchor_exists`), all distinct. -/
theorem fi_exists {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame) {i : Fin k}
    (hi : i ∉ D.corners) (hs : ¬ D.scout i) (ha : ¬ D.anchor i) :
    ∃ t, fiGood (viewOf F (D.state 4) i) t := by
  have hi4 : D.state 4 i = (p i, 1) := by rw [an_state4, ite_eq_right hi, ite_eq_right hs, ite_eq_right ha]
  obtain ⟨hi0, hxi0, hxiL⟩ := sc_side D hi
  obtain ⟨jb, hjb0, hxB, hbase⟩ := fi_base_exists D F hi hi4
  obtain ⟨m1, hm1c, hm1s, hm1E, hm1x, -⟩ :=
    an_scout_seen D hi hs (J := (D.sideEdge i).a) (Or.inl rfl)
  obtain ⟨m2, hm2c, hm2s, hm2E, hm2x, -⟩ :=
    an_scout_seen D hi hs (J := (D.sideEdge i).b) (Or.inr rfl)
  rw [(sc_edge_a _).1] at hm1x
  rw [(sc_edge_b _).1] at hm2x
  obtain ⟨j, hja, hjE, hji⟩ := fi_anchor_exists D hi hs ha
  have hm14 : D.state 4 m1 = (D.arcPoint m1, 2) := by rw [an_state4, ite_eq_right hm1c, ite_eq_left hm1s]
  have hm24 : D.state 4 m2 = (D.arcPoint m2, 2) := by rw [an_state4, ite_eq_right hm2c, ite_eq_left hm2s]
  have hj4 : D.state 4 j = (D.arcPoint j, 3) := by
    rw [an_state4, ite_eq_right hja.1, ite_eq_right hja.2.1, ite_eq_left hja]
  have hm1i : m1 ≠ i := fun h => hs (h ▸ hm1s)
  have hm2i : m2 ≠ i := fun h => hs (h ▸ hm2s)
  have hjm1 : j ≠ m1 := fun h => hja.2.1 (h ▸ hm1s)
  have hjm2 : j ≠ m2 := fun h => hja.2.1 (h ▸ hm2s)
  have hm12 : m1 ≠ m2 := by
    intro h
    rw [h] at hm1x
    rcases hm1x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hm2x with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  exact ⟨(F.toLocal (p jb), F.toLocal (D.arcPoint m1), F.toLocal (D.arcPoint m2),
      F.toLocal (D.arcPoint j)), hbase,
    fi_outer_exists D F hi hi4 hjb0 hxB hm1c hm1E (by rw [hm14]) (by rw [hm14]; simp) hm1i,
    fi_outer_exists D F hi hi4 hjb0 hxB hm2c hm2E (by rw [hm24]) (by rw [hm24]; simp) hm2i,
    fi_outer_exists D F hi hi4 hjb0 hxB hja.1 hjE (by rw [hj4]) (by rw [hj4]; simp) hji,
    fi_arc_ne D F hm1c hm2c (hm1E.trans hm2E.symm) hm12,
    fi_arc_ne D F hm1c hja.1 (hm1E.trans hjE.symm) hjm1.symm,
    fi_arc_ne D F hm2c hja.1 (hm2E.trans hjE.symm) hjm2.symm⟩

/-- Round 4 of phase 2 is realised by an opaque rule (`fiRule`): from the round-4 state, every robot reaches its round-5 state in every frame. Corners stay at `p i`; scouts and anchors stay at their parabola points; and each remaining side robot of colour `1` moves to its parabola point (`fi_exists`, `fi_correct`); all turn colour `0`. Sharma et al. (2016), pp. 332, 339–342. -/
theorem phase2_finish : ∃ rule, Phase2Realizes 4 rule := by
  refine ⟨fiRule, ?_⟩
  intro k p D F i
  show (F.toGlobal (fiRule (viewOf F (D.state 4) i)).1, (fiRule (viewOf F (D.state 4) i)).2) =
    D.state 5 i
  have hlight : (viewOf F (D.state 4) i).ownLight = some (D.state 4 i).2 := rfl
  have hown := fi_view_own D F i
  by_cases hc : i ∈ D.corners
  · have h4 : D.state 4 i = (p i, 0) := by rw [an_state4, ite_eq_left hc]
    have h5 : D.state 5 i = (p i, 0) := by simp [Phase2Layout.state, hc]
    have hn : ¬((viewOf F (D.state 4) i).ownLight = some 1 ∧
        ∃ t, fiGood (viewOf F (D.state 4) i) t) := by
      rw [hlight, h4]; simp
    rw [h5, fiRule, ite_eq_right hn, hown, h4]
    simp [F.toGlobal_toLocal]
  have h5 : D.state 5 i = (D.arcPoint i, 0) := by simp [Phase2Layout.state, hc]
  by_cases hs : D.scout i
  · have h4 : D.state 4 i = (D.arcPoint i, 2) := by rw [an_state4, ite_eq_right hc, ite_eq_left hs]
    have hn : ¬((viewOf F (D.state 4) i).ownLight = some 1 ∧
        ∃ t, fiGood (viewOf F (D.state 4) i) t) := by
      rw [hlight, h4]; simp
    rw [h5, fiRule, ite_eq_right hn, hown, h4]
    simp [F.toGlobal_toLocal]
  by_cases ha : D.anchor i
  · have h4 : D.state 4 i = (D.arcPoint i, 3) := by
      rw [an_state4, ite_eq_right hc, ite_eq_right hs, ite_eq_left ha]
    have hn : ¬((viewOf F (D.state 4) i).ownLight = some 1 ∧
        ∃ t, fiGood (viewOf F (D.state 4) i) t) := by
      rw [hlight, h4]; simp
    rw [h5, fiRule, ite_eq_right hn, hown, h4]
    simp [F.toGlobal_toLocal]
  have h4 : D.state 4 i = (p i, 1) := by rw [an_state4, ite_eq_right hc, ite_eq_right hs, ite_eq_right ha]
  have hl1 : (viewOf F (D.state 4) i).ownLight = some 1 := by rw [hlight, h4]
  have hex := fi_exists D F hc hs ha
  have hspec := Classical.epsilon_spec hex
  rw [h5, fiRule, ite_eq_left (And.intro hl1 hex)]
  generalize Classical.epsilon (fiGood (viewOf F (D.state 4) i)) = t at hspec ⊢
  obtain ⟨B, S0, S1, S2⟩ := t
  refine Prod.ext ?_ rfl
  dsimp only
  rw [hown, h4]
  exact fi_correct D F hc h4 hspec

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
