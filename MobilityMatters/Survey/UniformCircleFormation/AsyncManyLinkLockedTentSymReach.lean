module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LctReflectFixedOnLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedTargetAlignment
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe

@[expose] public section

/-!
# Locked symmetric link: walker targets forming a relocation are reachable

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.12 pp. 68–69 (first bullet: "if T is a
relocation of I(S*), it means that the points of W can reach their targets in S"), targets
pp. 25–26, Proposition 4.1.18 p. 27. Subtask of #1034.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.12 pp. 68–69, symmetric bullet | `many_link_locked_sym_walkers_reach` | PROVED |
| Lemma 5.3.12 pp. 68–69, symmetric bullet, given an angular cut on an axis | `lsr_main` | PROVED |
| targets pp. 25–26 (fourth guard): the cut origin lies on an axis | `lac_cut_axis` (`AsyncManyLinkAxisCut`) | PROVED |

`lsr_main` proves the row from one extra hypothesis: when no robot lies on an axis, the target map
preserves the clockwise order read from some point of an axis. `lac_cut_axis`
(`AsyncManyLinkAxisCut`, added for hub #1106) proves that hypothesis, so the row is
`lsr_main … (lac_cut_axis …)`.

Proof (`lsr_main`, `lsr_core`). `W = stdWalker A` is an analogy class (`hm.movable`) and no walker
is its own target (`hm.some_unsatisfied`, `lct_transport`). Take an axis `v` and an angular origin
`a` on it at which the target map preserves the clockwise order: a robot on an axis (fixed, as all
axis robots are) or `lac_cut_axis`. No walker lies on the axis, so some walker `w` has clockwise
angle in `(0, π)` from `a`; its mirror image is the other walker (`lcl_bi_axis`, Bi-aperiodic by
`locked_sec_aperiodic` and the reflection), and targets commute with the reflection
(`lte_equivariant`). The cut puts the target `t` of `w` before its mirror image, so `t` is also in
`(0, π)`. The relocation places `t` or its mirror image in the sector of the anti-footprint of `w`,
which is that of `w` (`mlg_anti_sub`, `mlg_arg`); with the reflection invariance of `E(M) = A \ W`,
every case leaves no external point between `w` and `t` (`lsr_core`), and the other walker lies in
`(π, 2π)`. So `w` reaches `t`, and every walker does by `lct_transport`.
Axioms of `lsr_main`: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Clockwise angles read from a common origin -/

/-- The clockwise angle from `x` to `y` about `c`, read from the common origin `a`, is the difference `cw c a y - cw c a x` when `cw c a x ≤ cw c a y`, and that difference plus `2 * Real.pi` when `cw c a y < cw c a x`. -/
theorem lsr_cw_cases (c a x y : P) :
    (cw c x y = cw c a y - cw c a x ∧ cw c a x ≤ cw c a y) ∨
      (cw c x y = cw c a y - cw c a x + 2 * Real.pi ∧ cw c a y < cw c a x) := by
  rcases le_or_gt (cw c a x) (cw c a y) with h | h
  · exact Or.inl ⟨ucf_cw_ge h, h⟩
  · exact Or.inr ⟨ucf_cw_lt h, h⟩

/-! ## The reflection in an axis -/

/-- A nonzero direction `v` has nonzero self-dot-product: if `v ≠ 0` then `dot v v ≠ 0`. -/
theorem lsr_dot_ne {v : P} (hv : v ≠ 0) : dot v v ≠ 0 := by
  exact ucf_dot_self_ne hv

/-- A point fixed by the reflection `reflect c v` lies on the line through `c` with direction `v`: if `reflect c v p = p` then `OnLine c v p`. -/
theorem lsr_fix_line {c v p : P} (h : reflect c v p = p) : OnLine c v p := by
  exact ucf_reflect_fixed_on_line h

/-- Seen from a point of the axis, the reflection negates the clockwise angle. -/
theorem lsr_refl_cw {c v a y : P} (hs : dot v v ≠ 0) (hl : OnLine c v a) (ha : a ≠ c)
    (hy : y ≠ c) :
    cw c a (reflect c v y) = toIcoMod Real.two_pi_pos 0 (-cw c a y) := by
  have hG := frame_cw (mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)) c a y ha hy
  have hd : ¬ 0 < (mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)).R.det := mlgRef_det hs rfl
  rw [mlgFrame_center, mlgRef_reflect hs a, mlgRef_reflect hs y, lss_reflect_fix hs hl] at hG
  simp only [hd, ↓reduceIte] at hG
  rw [hG, ucf_cw_trans c a y a, fc_cw_self, zero_sub]

/-! ## Target maps of a Valid set on `SEC` with an axis -/

/-- For a Valid set `S` (`hv`), all of whose points lie on the SEC (`hsec`: `dist x (center S) = radius S` for `x ∈ S`), and which has an axis (`ha`), the canonical map `target S` is a target map, `IsTargetMap S (target S)`. -/
theorem lsr_actual {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (ha : HasAxis S) : IsTargetMap S (target S) := by
  have hex : ∃ τ, IsTargetMap S τ := lct_axis_exists_target hv hsec ha
  have heq : target S = Classical.choose hex := by
    funext x
    unfold target
    simp only [hex, ↓reduceDIte]
  rw [heq]
  exact Classical.choose_spec hex

/-- Under `0 < radius S` (`hr`), every point of `S` on the SEC (`hsec`), and a target map `τ` (`hτ`), a point `p ∈ S` lying on some axis of `S` (`ha : OnSomeAxis S p`) is fixed by `τ`: `τ p = p`. -/
theorem lsr_fixed_on_axis {S : Finset P} (hr : 0 < radius S)
    (hsec : ∀ x ∈ S, OnSEC S x) {τ : P → P} (hτ : IsTargetMap S τ)
    {p : P} (hp : p ∈ S) (ha : OnSomeAxis S p) : τ p = p :=
  lct_fixed_on_axis hr hsec hτ hp ha

/-- Under `0 < radius S` (`hr`), every point of `S` on the SEC (`hsec`), and a target map `τ` (`hτ`), there is a phase `φ` such that `τ` is an order isomorphism (`IsOrderIso`: bijective on the finite sets and preserving the clockwise successor) from `S` onto the `S.card`-vertex regular polygon `polyVertex (center S) (radius S) φ`. -/
theorem lsr_map_data {S : Finset P} (hr : 0 < radius S) (hsec : ∀ x ∈ S, OnSEC S x)
    {τ : P → P} (hτ : IsTargetMap S τ) :
    ∃ φ : ℝ, IsOrderIso S
      ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)) τ := by
  exact lct_map_data hr hsec hτ

/-- For `x ∈ S` (`hx`), `x` precedes `y` clockwise about `center S` from the origin `a` exactly when strictly fewer points of `S` precede `x` than precede `y`: `cw (center S) a x < cw (center S) a y` iff the filtered cardinalities of `{z ∈ S | cw (center S) a z < cw (center S) a x}` and `{z ∈ S | cw (center S) a z < cw (center S) a y}` compare the same way. -/
theorem lsr_rank_lt {S : Finset P} {a x y : P} (hx : x ∈ S) :
    cw (center S) a x < cw (center S) a y ↔
      (S.filter fun z => cw (center S) a z < cw (center S) a x).card <
      (S.filter fun z => cw (center S) a z < cw (center S) a y).card :=
  lct_rank_lt hx

/-- If `S` is Valid (`hv`), all its points lie on the SEC (`hsec`), `τ` is a target map (`hτ`), and `a ∈ S` (`ha`) is fixed by `τ` (`hfix`), then `τ` preserves clockwise order read from `a` about `center S` for all `x y ∈ S`: `cw (center S) a x < cw (center S) a y` iff `cw (center S) a (τ x) < cw (center S) a (τ y)`. -/
theorem lsr_fixed_cut {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {τ : P → P} (hτ : IsTargetMap S τ) {a : P} (ha : a ∈ S) (hfix : τ a = a) :
    ∀ x ∈ S, ∀ y ∈ S, cw (center S) a x < cw (center S) a y ↔
      cw (center S) a (τ x) < cw (center S) a (τ y) := by
  exact lct_fixed_cut hv hsec hτ ha hfix

/-! ## The angular core -/

/-- The core of the symmetric case. Angles are read clockwise from a point `a` of the axis;
`w` and its target `t` lie in the open half `(0, π)`; the external points `E` are closed under
the reflection; the relocation puts `t` or its mirror image in the sector of `w`. Then `t` is in
the sector of `w` among `X` (the other robots: points of `E` or in the other half). -/
theorem lsr_core {c a : P} {E X : Finset P} {σ : P → P} {w t : P}
    (hσE : ∀ e ∈ E, σ e ∈ E)
    (hσθ : ∀ e ∈ E, cw c a (σ e) = toIcoMod Real.two_pi_pos 0 (-cw c a e))
    (hw0 : 0 < cw c a w) (hwπ : cw c a w < Real.pi)
    (ht0 : 0 < cw c a t) (htπ : cw c a t < Real.pi)
    (hX : ∀ e ∈ X, e ∈ E ∨ Real.pi < cw c a e)
    (hrel : ∃ u, (cw c a u = cw c a t ∨ cw c a u = 2 * Real.pi - cw c a t) ∧
      SameSector c E w u) :
    SameSector c X w t := by
  have hpi := Real.pi_pos
  obtain ⟨u, hu, hss⟩ := hrel
  have hkey : ∀ e ∈ E, ¬ ((cw c a w ≤ cw c a e ∧ cw c a e ≤ cw c a t) ∨
      (cw c a t ≤ cw c a e ∧ cw c a e ≤ cw c a w)) := by
    intro e he hcon
    have hσe := hσE e he
    have he0 : 0 < cw c a e := by rcases hcon with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    have heπ : cw c a e < Real.pi := by rcases hcon with ⟨-, h1⟩ | ⟨-, h1⟩ <;> linarith
    have hθ : cw c a (σ e) = 2 * Real.pi - cw c a e := by
      rw [hσθ e he, ucf_tm_neg (by linarith) (by linarith)]
      ring
    obtain ⟨mu0, mu1⟩ := ucf_cw_mem c a u
    obtain ⟨ms0, ms1⟩ := ucf_cw_mem c a (σ e)
    rcases hss with hD | hD
    · have h1 := hD e he
      have h2 := hD (σ e) hσe
      rcases lsr_cw_cases c a w u with ⟨q1, r1⟩ | ⟨q1, r1⟩ <;>
      rcases lsr_cw_cases c a w e with ⟨q2, r2⟩ | ⟨q2, r2⟩ <;>
      rcases lsr_cw_cases c a w (σ e) with ⟨q3, r3⟩ | ⟨q3, r3⟩ <;>
      rcases hu with hu | hu <;> rcases hcon with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      linarith
    · have h1 := hD e he
      have h2 := hD (σ e) hσe
      rcases lsr_cw_cases c a u w with ⟨q1, r1⟩ | ⟨q1, r1⟩ <;>
      rcases lsr_cw_cases c a u e with ⟨q2, r2⟩ | ⟨q2, r2⟩ <;>
      rcases lsr_cw_cases c a u (σ e) with ⟨q3, r3⟩ | ⟨q3, r3⟩ <;>
      rcases hu with hu | hu <;> rcases hcon with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
      linarith
  rcases le_or_gt (cw c a w) (cw c a t) with hwt | hwt
  · left
    intro e he
    obtain ⟨m0, m1⟩ := ucf_cw_mem c a e
    rw [ucf_cw_ge hwt]
    rcases lsr_cw_cases c a w e with ⟨q, r⟩ | ⟨q, r⟩
    · rw [q]
      rcases hX e he with hE | hπ
      · by_contra hc
        exact hkey e hE (Or.inl ⟨r, by linarith⟩)
      · linarith
    · rw [q]
      linarith
  · right
    intro e he
    obtain ⟨m0, m1⟩ := ucf_cw_mem c a e
    rw [ucf_cw_ge hwt.le]
    rcases lsr_cw_cases c a t e with ⟨q, r⟩ | ⟨q, r⟩
    · rw [q]
      rcases hX e he with hE | hπ
      · by_contra hc
        exact hkey e hE (Or.inr ⟨r, by linarith⟩)
      · linarith
    · rw [q]
      linarith

/-! ## The symmetric locked link -/

/-- Lemma 5.3.12, symmetric bullet, given an angular cut on an axis when no robot lies on an
axis (supplied by `lac_cut_axis` in `AsyncManyLinkAxisCut`). -/
theorem lsr_main {n : ℕ} {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hl : IsLocked A) (ha : HasAxis A)
    (hR : IsRelocation (manyLinkMiddle A) ((stdWalker A).image (target A)))
    (hcutAx : (¬ ∃ x ∈ A, OnSomeAxis A x) → ∃ v a : P, IsAxis A v ∧
      OnLine (center A) v a ∧ a ≠ center A ∧ ∀ x ∈ A, ∀ y ∈ A,
        cw (center A) a x < cw (center A) a y ↔
          cw (center A) a (target A x) < cw (center A) a (target A y)) :
    ∀ w ∈ stdWalker A, Reachable A w (target A w) := by
  have hpi := Real.pi_pos
  have hv : IsValid A := h.2.1
  have hsec : ∀ x ∈ A, OnSEC A x := h.2.2.1
  have hr : 0 < radius A := ft_radius_pos hv
  have hC : ¬ IsCoRadial A := hv.2.1
  have hne : A.Nonempty := Finset.card_pos.1 (by have := hv.1; omega)
  have hτ : IsTargetMap A (target A) := lsr_actual hv hsec ha
  have hWA : ∀ x ∈ stdWalker A, x ∈ A := fun x hx => by
    unfold stdWalker at hx
    exact (Finset.mem_filter.1 hx).1
  -- the walkers form one analogy class, and none is its own target
  obtain ⟨x0, -, hWcl⟩ := hm.movable.1
  have hWmu : ∀ w ∈ stdWalker A, mu A w = mu A x0 := fun w hw => by
    rw [hWcl] at hw
    exact (Finset.mem_filter.1 hw).2
  have hWmem : ∀ y ∈ A, mu A y = mu A x0 → y ∈ stdWalker A := fun y hy hmu => by
    rw [hWcl]
    exact Finset.mem_filter.2 ⟨hy, hmu⟩
  obtain ⟨w0, hw0, hns⟩ := hm.some_unsatisfied
  have hnf : ∀ w ∈ stdWalker A, target A w ≠ w := by
    intro w hw heq
    apply hns
    have h1 := (lct_transport hv hsec hτ (hWA w hw) (hWA w0 hw0)
      ((hWmu w hw).trans (hWmu w0 hw0).symm)).1
    unfold Satisfied
    rw [mlg_foot_self hr (hsec w0 (hWA w0 hw0))]
    exact (h1.1 heq).symm
  -- an axis and an angular cut at a point of it
  obtain ⟨v, a, hax, hline, hac, hcut⟩ : ∃ v a : P, IsAxis A v ∧
      OnLine (center A) v a ∧ a ≠ center A ∧ ∀ x ∈ A, ∀ y ∈ A,
        cw (center A) a x < cw (center A) a y ↔
          cw (center A) a (target A x) < cw (center A) a (target A y) := by
    by_cases hocc : ∃ x ∈ A, OnSomeAxis A x
    · obtain ⟨p, hp, v, hvax, hpl⟩ := hocc
      have hpfix : target A p = p := lsr_fixed_on_axis hr hsec hτ hp ⟨v, hvax, hpl⟩
      exact ⟨v, p, hvax, hpl, lss_ne_center hv hp, lsr_fixed_cut hv hsec hτ hp hpfix⟩
    · exact hcutAx hocc
  have hs : dot v v ≠ 0 := lsr_dot_ne hax.1
  let G := mlgFrame (center A) (mlgRef v v) (mlgRef_orth hs rfl)
  have hG : ∀ z, G.toLocal z = reflect (center A) v z := mlgRef_reflect hs
  have hGfun : G.toLocal = reflect (center A) v := funext hG
  have hGA : A.image G.toLocal = A := by
    rw [hGfun]
    exact hax.2
  have hσA : ∀ x ∈ A, reflect (center A) v x ∈ A := fun x hx => by
    have h1 := Finset.mem_image_of_mem (reflect (center A) v) hx
    rwa [hax.2] at h1
  have hσmu : ∀ x ∈ A, mu A (reflect (center A) v x) = mu A x := fun x hx => by
    have h1 := mu_frame G hne hC hx
    rw [hGA, hG] at h1
    exact h1
  have hequi : ∀ x ∈ A,
      target A (reflect (center A) v x) = reflect (center A) v (target A x) := fun x hx => by
    have h1 := lte_equivariant hv hsec hτ G hGA x hx
    rw [hGfun] at h1
    exact h1
  have hθσ : ∀ y, y ≠ center A → cw (center A) a (reflect (center A) v y) =
      toIcoMod Real.two_pi_pos 0 (-cw (center A) a y) := fun y hy =>
    lsr_refl_cw hs hline hac hy
  have hnorm : ∀ x ∈ A, ‖x - center A‖ = radius A := fun x hx => by
    rw [← dist_eq_norm]
    exact hsec x hx
  -- no walker lies on the axis
  have hpos : ∀ w ∈ stdWalker A, 0 < cw (center A) a w ∧ cw (center A) a w ≠ Real.pi := by
    intro w hw
    have hwA := hWA w hw
    have hfix_of : reflect (center A) v w = w → False := fun heq =>
      hnf w hw (lsr_fixed_on_axis hr hsec hτ hwA ⟨v, hax, lsr_fix_line heq⟩)
    have hθ := hθσ w (lss_ne_center hv hwA)
    have hnn : ‖reflect (center A) v w - center A‖ = ‖w - center A‖ :=
      (hnorm _ (hσA w hwA)).trans (hnorm w hwA).symm
    obtain ⟨m0, -⟩ := ucf_cw_mem (center A) a w
    constructor
    · rcases m0.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        apply hfix_of
        apply mlg_eq_of_cw (p := a) hnn
        rw [hθ, ← heq, neg_zero, ucf_tm_nonneg le_rfl Real.two_pi_pos]
    · intro heq
      apply hfix_of
      apply mlg_eq_of_cw (p := a) hnn
      rw [hθ, heq, ucf_tm_neg (by linarith) (by linarith)]
      ring
  -- a walker in the open half `(0, π)`
  obtain ⟨w1, hw1, hw1pos, hw1π⟩ : ∃ w1 ∈ stdWalker A,
      0 < cw (center A) a w1 ∧ cw (center A) a w1 < Real.pi := by
    obtain ⟨h0, hπ⟩ := hpos w0 hw0
    obtain ⟨-, m1⟩ := ucf_cw_mem (center A) a w0
    rcases lt_or_gt_of_ne hπ with hlt | hgt
    · exact ⟨w0, hw0, h0, hlt⟩
    · refine ⟨reflect (center A) v w0,
        hWmem _ (hσA w0 (hWA w0 hw0)) ((hσmu w0 (hWA w0 hw0)).trans (hWmu w0 hw0)), ?_, ?_⟩ <;>
        rw [hθσ w0 (lss_ne_center hv (hWA w0 hw0)), ucf_tm_neg (by linarith) (by linarith)] <;>
        linarith
  have hw1A := hWA w1 hw1
  have hw2A : reflect (center A) v w1 ∈ A := hσA w1 hw1A
  have hθw2 : cw (center A) a (reflect (center A) v w1) = 2 * Real.pi - cw (center A) a w1 := by
    rw [hθσ w1 (lss_ne_center hv hw1A), ucf_tm_neg (by linarith) (by linarith)]
    ring
  -- the walkers are `w1` and its mirror image (Bi-aperiodic classes)
  have hAp : IsAperiodic A := locked_sec_aperiodic hv hsec hl
  have hB : alphaMin A = betaMin A := by
    apply lcl_min_eq hne
    apply lcl_img_eq hC hw1A hw2A
    have h1 := alphaSeq_frame G hne hC hw1A
    have hd : ¬ 0 < G.R.det := mlgRef_det hs rfl
    rw [hGA, hG] at h1
    simp only [hd, ↓reduceIte] at h1
    exact h1
  obtain ⟨v0, -, hcl⟩ := lcl_bi_axis hv hsec ⟨hAp, hB⟩
  have hσne : reflect (center A) v w1 ≠ w1 := by
    intro heq
    rw [heq] at hθw2
    linarith
  have hpair : ∀ w ∈ stdWalker A, w = w1 ∨ w = reflect (center A) v w1 := by
    intro w hw
    have hwcl : w ∈ analogyClass A w1 :=
      Finset.mem_filter.2 ⟨hWA w hw, (hWmu w hw).trans (hWmu w1 hw1).symm⟩
    have hσcl : reflect (center A) v w1 ∈ analogyClass A w1 :=
      Finset.mem_filter.2 ⟨hw2A, hσmu w1 hw1A⟩
    rw [hcl w1 hw1A] at hwcl hσcl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwcl hσcl
    rcases hwcl with h1 | h1
    · exact Or.inl h1
    · rcases hσcl with h2 | h2
      · exact absurd h2 hσne
      · exact Or.inr (h1.trans h2.symm)
  -- targets: on the circle, and the target of `w1` is in `(0, π)`
  obtain ⟨φ, hiso⟩ := lsr_map_data hr hsec hτ
  have hτne : ∀ x ∈ A, target A x ≠ center A := by
    intro x hx heq
    have hmem : target A x ∈ (Finset.range A.card).image
        (polyVertex (center A) (radius A) φ A.card) :=
      Finset.mem_coe.1 (hiso.1.mapsTo (Finset.mem_coe.2 hx))
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
    have h1 : ‖polyVertex (center A) (radius A) φ A.card j - center A‖ = radius A :=
      acc_norm_polar (center A) hr.le _
    rw [hj, heq, sub_self, norm_zero] at h1
    linarith
  have ht1 := hτne w1 hw1A
  have ht2eq := hequi w1 hw1A
  have hlt : cw (center A) a (target A w1) <
      cw (center A) a (target A (reflect (center A) v w1)) :=
    (hcut w1 hw1A _ hw2A).1 (by rw [hθw2]; linarith)
  rw [ht2eq, hθσ _ ht1] at hlt
  obtain ⟨mt0, mt1⟩ := ucf_cw_mem (center A) a (target A w1)
  have ht1pos : 0 < cw (center A) a (target A w1) := by
    rcases mt0.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, neg_zero, ucf_tm_nonneg le_rfl Real.two_pi_pos] at hlt
      exact absurd hlt (lt_irrefl _)
  rw [ucf_tm_neg (by linarith) (by linarith)] at hlt
  have ht1π : cw (center A) a (target A w1) < Real.pi := by linarith
  -- the relocation puts a walker target in the sector of `w1`
  obtain ⟨f, ⟨-, hfmap⟩, hfimg⟩ := hR
  have haf : antiFoot A w1 ∈ intPts (manyLinkMiddle A) := by
    rw [hm.internal]
    exact Finset.mem_image_of_mem _ hw1
  obtain ⟨-, hfss⟩ := hfmap _ haf
  rw [hm.center_eq, hm.external] at hfss
  have hfmem : f (antiFoot A w1) ∈ (stdWalker A).image (target A) := by
    rw [hfimg]
    exact Finset.mem_image_of_mem _ haf
  obtain ⟨w, hw, hwf⟩ := Finset.mem_image.1 hfmem
  have harg : argAt (center A) (antiFoot A w1) = argAt (center A) w1 :=
    mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) (mlg_anti_sub hr (hsec w1 hw1A))
  have hss : SameSector (center A) (A \ stdWalker A) w1 (f (antiFoot A w1)) := by
    unfold SameSector cw at hfss ⊢
    rw [harg] at hfss
    exact hfss
  have hreach : Reachable A w1 (target A w1) := by
    unfold Reachable
    refine lsr_core (E := A \ stdWalker A) (σ := reflect (center A) v) ?_ ?_ hw1pos hw1π
      ht1pos ht1π ?_ ⟨f (antiFoot A w1), ?_, hss⟩
    · intro e he
      obtain ⟨heA, hnW⟩ := Finset.mem_sdiff.1 he
      refine Finset.mem_sdiff.2 ⟨hσA e heA, fun hW => hnW ?_⟩
      exact hWmem e heA ((hσmu e heA).symm.trans (hWmu _ hW))
    · intro e he
      exact hθσ e (lss_ne_center hv (Finset.mem_sdiff.1 he).1)
    · intro e he
      obtain ⟨hne', heA⟩ := Finset.mem_erase.1 he
      by_cases heW : e ∈ stdWalker A
      · right
        rcases hpair e heW with rfl | rfl
        · exact absurd rfl hne'
        · rw [hθw2]
          linarith
      · left
        exact Finset.mem_sdiff.2 ⟨heA, heW⟩
    · rw [← hwf]
      rcases hpair w hw with rfl | rfl
      · exact Or.inl rfl
      · right
        rw [ht2eq, hθσ _ ht1, ucf_tm_neg (by linarith) (by linarith)]
        ring
  intro w hw
  have hmu : mu A w1 = mu A w := (hWmu w1 hw1).trans (hWmu w hw).symm
  exact (lct_transport hv hsec hτ hw1A (hWA w hw) hmu).2.1 hreach

/-- Lemma 5.3.12, symmetric bullet. For `5 < n` (`hn`), a Valid chain link `h` from `A` to `B` for `stdWalker`/`stdFinish` with `A.card = n` and all points of `A` on the SEC, radial facts `hm` for `A`, `A` Locked (`hl`: more than one analogy class, none improvable), an axis (`ha`), and the walker targets forming a relocation `hR` of `manyLinkMiddle A`, every walker `w ∈ stdWalker A` reaches its target: `Reachable A w (target A w)`. -/
theorem many_link_locked_sym_walkers_reach {n : ℕ} (hn : 5 < n) {A B : Finset P}
    (h : ValidChainLink stdWalker stdFinish n A B)
    (hm : ManyLinkRadialFacts A) (hl : IsLocked A) (ha : HasAxis A)
    (hR : IsRelocation (manyLinkMiddle A) ((stdWalker A).image (target A))) :
    ∀ w ∈ stdWalker A, Reachable A w (target A w) := by
  -- `hn` (n > 5) is part of the fixed stub; the argument does not need it.
  exact (fun _ : 5 < n =>
    lsr_main h hm hl ha hR (lac_cut_axis h.2.1 h.2.2.1 (lsr_actual h.2.1 h.2.2.1 ha) ha)) hn

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
