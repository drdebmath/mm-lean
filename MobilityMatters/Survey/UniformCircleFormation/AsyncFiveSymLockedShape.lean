module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkAxisTargetFix

@[expose] public section

/-!
# Five robots in ASYNC, locked symmetric case: symmetric five-point set on SEC: one point on the axis, angle labels

Part of `five_link_sym_locked_guard` (hub #1322). Source: Flocchini2017Uniform, proof of
Theorem 5.4.3, pp. 73-75, with §4.1-4.2.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric locked case (pp. 74-75) | `fsl_axis_shape` | PROVED |
| helper: `cw c x p = 2π - cw c p x` | `fsas_swap` | PROVED |
| helper: the antipode of an axis point is on the axis | `fsas_fix_anti` | PROVED |
| helper: counting around an axis point `p` | `fsas_gen` | PROVED |

Proof. Let `o` be the centre and `R` the reflection in the axis. `R` permutes `A` and reverses
clockwise angles (`axf_cw`), so for an axis point `p` on `SEC` and `x ∈ A` with `cw o p x ≠ 0`,
`cw o p (R x) = 2π - cw o p x`. Hence `R` maps the points at angle in `(0, π)` from `p` onto those
in `(π, 2π)`, and the points at angle `0` or `π` are among `p` and its antipode (`fsas_gen`).
With `|A| = 5` odd, exactly one point `a` of `A` lies on the axis (the antipode of `a` is not in
`A`), and two points `b, c` lie in `(0, π)` from `a`; the other two are `R c`, `R b`. If
`θ = cw o a c ≤ π/2`, every point `x` of `A` has `dot (a - o) (x - o) ≥ 0`, so `A` is Half-disk,
which Valid excludes.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Swapping the endpoints of a clockwise angle: if the clockwise angle `cw c p x` from `p` to `x` about `c` is nonzero, then `cw c x p = 2π - cw c p x`. -/
theorem fsas_swap {c p x : P} (h : cw c p x ≠ 0) : cw c x p = 2 * Real.pi - cw c p x := by
  obtain ⟨h0, h1⟩ := fc_cw_mem c p x
  have hpos : 0 < cw c p x := lt_of_le_of_ne h0 (Ne.symm h)
  rw [fc_cw_trans c p x p, fc_cw_self, fc_tm_neg (by linarith) (by linarith)]
  ring

/-- The antipode of a point fixed by an axis reflection is fixed too. -/
theorem fsas_fix_anti {c v p : P} (hs : dot v v ≠ 0) (h : reflect c v p = p) :
    reflect c v (c - (p - c)) = c - (p - c) := by
  have hl := axf_line h
  apply axf_fix hs
  unfold OnLine cross at hl ⊢
  simp only [PiLp.sub_apply] at hl ⊢
  linarith

/-- Counting around a point `p` of the axis on `SEC`: the points at angle `0` or `π` from `p`
are `p` or its antipode, the reflection sends angle `d ≠ 0` to `2π - d`, and the points at
angle in `(0, π)` are half of the rest. -/
theorem fsas_gen {A : Finset P} (hS : IsValid A) (hsec : ∀ x ∈ A, OnSEC A x) {v : P}
    (hv : IsAxis A v) {p : P} (hp : ‖p - center A‖ = radius A)
    (hRp : reflect (center A) v p = p) :
    (A.filter (fun x => cw (center A) p x = 0 ∨ cw (center A) p x = Real.pi)).card
        + 2 * (A.filter (fun x => 0 < cw (center A) p x ∧ cw (center A) p x < Real.pi)).card
        = A.card ∧
      (∀ x ∈ A, (cw (center A) p x = 0 ∨ cw (center A) p x = Real.pi) →
        x = p ∨ x = center A - (p - center A)) ∧
      (∀ x ∈ A, cw (center A) p x ≠ 0 →
        cw (center A) p (reflect (center A) v x) = 2 * Real.pi - cw (center A) p x) := by
  set o := center A with ho
  have hr := ft_radius_pos hS
  have hs := axf_dot_ne hv.1
  have hpo : p ≠ o := by
    intro h
    rw [h, sub_self, norm_zero] at hp
    linarith
  have hnorm : ∀ x ∈ A, ‖x - o‖ = radius A := by
    intro x hx
    rw [← dist_eq_norm]
    exact hsec x hx
  have hxo : ∀ x ∈ A, x ≠ o := fun x hx => axf_ne_center hsec hr hx
  have hkey : ∀ x ∈ A, cw o p x ≠ 0 →
      cw o p (reflect o v x) = 2 * Real.pi - cw o p x := by
    intro x hx h
    have h1 := axf_cw (c := o) (v := v) hs hpo (hxo x hx)
    rw [hRp] at h1
    rw [h1, fsas_swap h]
  refine ⟨?_, ?_, hkey⟩
  · set A0 := A.filter (fun x => 0 < cw o p x ∧ cw o p x < Real.pi) with hA0
    set A1 := A.filter (fun x => Real.pi < cw o p x) with hA1
    have hsplit : A.filter (fun x => ¬ (cw o p x = 0 ∨ cw o p x = Real.pi)) = A0 ∪ A1 := by
      ext x
      simp only [hA0, hA1, Finset.mem_filter, Finset.mem_union]
      obtain ⟨m0, m1⟩ := fc_cw_mem o p x
      constructor
      · rintro ⟨hx, hn⟩
        push Not at hn
        rcases lt_or_gt_of_ne hn.2 with h | h
        · exact Or.inl ⟨hx, lt_of_le_of_ne m0 (Ne.symm hn.1), h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1⟩)
        · exact ⟨hx, by
            rintro (h | h) <;> linarith⟩
        · exact ⟨hx, by
            rintro (h | h) <;> linarith [Real.pi_pos]⟩
    have hdisj : Disjoint A0 A1 := by
      rw [hA0, hA1]
      exact Finset.disjoint_filter.2 (fun x _ h1 h2 => by linarith [h1.2])
    have hinj : Function.Injective (reflect o v) :=
      Function.LeftInverse.injective (axf_invol hs)
    have himg : A1 = A0.image (reflect o v) := by
      ext y
      simp only [hA0, hA1, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hy, h1⟩
        obtain ⟨-, m1⟩ := fc_cw_mem o p y
        have hk := hkey y hy (by linarith [Real.pi_pos])
        refine ⟨reflect o v y, ⟨axf_mem hv hy, ?_, ?_⟩, axf_invol hs y⟩
        · rw [hk]; linarith
        · rw [hk]; linarith
      · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
        refine ⟨axf_mem hv hx, ?_⟩
        rw [hkey x hx (ne_of_gt h1)]
        linarith
    have hc1 : A1.card = A0.card := by
      rw [himg, Finset.card_image_of_injective _ hinj]
    have htot := Finset.card_filter_add_card_filter_not (s := A)
      (fun x => cw o p x = 0 ∨ cw o p x = Real.pi)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1] at htot
    omega
  · intro x hx hQx
    rcases hQx with h | h
    · left
      exact mlg_eq_of_cw (p := p) (by rw [hnorm x hx, hp]) (by rw [h, fc_cw_self])
    · right
      refine mlg_eq_of_cw (p := p) ?_ (by rw [h, mht_cw_pi hpo])
      rw [hnorm x hx, show o - (p - o) - o = -(p - o) by abel, norm_neg, hp]

/-- Shape of a valid five-point set `A` on `SEC` with an axis `v` (the locked symmetric case of Theorem 5.4.3). There are `a, b, c ∈ A` and angles `β < θ` such that `A = {a, b, c, R c, R b}` with `R` the reflection in the axis, `a` fixed by `R`, `cw o a b = β`, `cw o a c = θ`, and `R c`, `R b` at angles `2π - θ`, `2π - β` from `a`, where `o` is the centre; moreover `0 < β < θ`, `π/2 < θ < π`. The bound `π/2 < θ` holds because otherwise `A` would be Half-disk, which Valid excludes. -/
theorem fsl_axis_shape {A : Finset P} (hcard : A.card = 5) (hS : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) {v : P} (hv : IsAxis A v) :
    ∃ a b c : P, ∃ β θ : ℝ,
      A = {a, b, c, reflect (center A) v c, reflect (center A) v b} ∧
      reflect (center A) v a = a ∧
      cw (center A) a b = β ∧ cw (center A) a c = θ ∧
      cw (center A) a (reflect (center A) v c) = 2 * Real.pi - θ ∧
      cw (center A) a (reflect (center A) v b) = 2 * Real.pi - β ∧
      0 < β ∧ β < θ ∧ Real.pi / 2 < θ ∧ θ < Real.pi := by
  set o := center A with ho
  have hr := ft_radius_pos hS
  have hs := axf_dot_ne hv.1
  have hnorm : ∀ x ∈ A, ‖x - o‖ = radius A := by
    intro x hx
    rw [← dist_eq_norm]
    exact hsec x hx
  have hxo : ∀ x ∈ A, x ≠ o := fun x hx => axf_ne_center hsec hr hx
  -- a point of the axis on `SEC`
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv.1
  set p0 : P := o + (radius A / ‖v‖) • v with hp0
  have hp0n : ‖p0 - o‖ = radius A := by
    rw [hp0, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hvn), div_mul_cancel₀ _ (ne_of_gt hvn)]
  have hRp0 : reflect o v p0 = p0 := by
    apply axf_fix hs
    unfold OnLine cross
    rw [hp0, add_sub_cancel_left]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  -- exactly one point of `A` on the axis
  obtain ⟨g1, g2, -⟩ := fsas_gen hS hsec hv hp0n hRp0
  rw [← ho] at g1 g2
  have hle2 : ∀ q : P, ∀ q' : P, ∀ F : Finset P, F ⊆ {q, q'} → F.card ≤ 2 := by
    intro q q' F hF
    exact (Finset.card_le_card hF).trans Finset.card_le_two
  have hF0 : (A.filter (fun x => cw o p0 x = 0 ∨ cw o p0 x = Real.pi)) ⊆
      {p0, o - (p0 - o)} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases g2 x hx.1 hx.2 with h | h <;> simp [h]
  have hc0 := hle2 _ _ _ hF0
  have hpos : 0 < (A.filter (fun x => cw o p0 x = 0 ∨ cw o p0 x = Real.pi)).card := by
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
  have haA : a ∈ A := (Finset.mem_filter.1 ha).1
  have hRa : reflect o v a = a := by
    rcases g2 a haA (Finset.mem_filter.1 ha).2 with h | h
    · rw [h]; exact hRp0
    · rw [h]; exact fsas_fix_anti hs hRp0
  have hao := hxo a haA
  -- the analysis around `a`
  obtain ⟨k1, k2, k3⟩ := fsas_gen hS hsec hv (hnorm a haA) hRa
  rw [← ho] at k1 k2 k3
  have hFa : (A.filter (fun x => cw o a x = 0 ∨ cw o a x = Real.pi)) ⊆
      {a, o - (a - o)} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases k2 x hx.1 hx.2 with h | h <;> simp [h]
  have hca := hle2 _ _ _ hFa
  have hc1 : (A.filter (fun x => cw o a x = 0 ∨ cw o a x = Real.pi)).card = 1 := by omega
  have hc2 : (A.filter (fun x => 0 < cw o a x ∧ cw o a x < Real.pi)).card = 2 := by omega
  have hQa : ∀ x ∈ A, (cw o a x = 0 ∨ cw o a x = Real.pi) → x = a := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hc1
    have haz : a ∈ A.filter (fun x => cw o a x = 0 ∨ cw o a x = Real.pi) :=
      Finset.mem_filter.2 ⟨haA, Or.inl (fc_cw_self o a)⟩
    intro x hx hQ
    have hxz : x ∈ A.filter (fun x => cw o a x = 0 ∨ cw o a x = Real.pi) :=
      Finset.mem_filter.2 ⟨hx, hQ⟩
    rw [hz, Finset.mem_singleton] at haz hxz
    rw [hxz, haz]
  obtain ⟨x1, x2, hx12, hX⟩ := Finset.card_eq_two.1 hc2
  have hmemX : ∀ x, x ∈ A.filter (fun x => 0 < cw o a x ∧ cw o a x < Real.pi) ↔
      x ∈ A ∧ 0 < cw o a x ∧ cw o a x < Real.pi := fun x => Finset.mem_filter
  have hx1 : x1 ∈ A ∧ 0 < cw o a x1 ∧ cw o a x1 < Real.pi := by
    rw [← hmemX, hX]; simp
  have hx2 : x2 ∈ A ∧ 0 < cw o a x2 ∧ cw o a x2 < Real.pi := by
    rw [← hmemX, hX]; simp
  have hsub : ∀ x ∈ A, 0 < cw o a x → cw o a x < Real.pi → x = x1 ∨ x = x2 := by
    intro x hx h1 h2
    have : x ∈ A.filter (fun x => 0 < cw o a x ∧ cw o a x < Real.pi) :=
      (hmemX x).2 ⟨hx, h1, h2⟩
    rw [hX] at this
    simpa using this
  -- the main construction, for `b`, `c` ordered by angle
  have main : ∀ b c : P, (b = x1 ∧ c = x2 ∨ b = x2 ∧ c = x1) →
      cw o a b < cw o a c →
      ∃ a b c : P, ∃ β θ : ℝ,
        A = {a, b, c, reflect o v c, reflect o v b} ∧
        reflect o v a = a ∧
        cw o a b = β ∧ cw o a c = θ ∧
        cw o a (reflect o v c) = 2 * Real.pi - θ ∧
        cw o a (reflect o v b) = 2 * Real.pi - β ∧
        0 < β ∧ β < θ ∧ Real.pi / 2 < θ ∧ θ < Real.pi := by
    intro b c hbc hlt
    have hb : b ∈ A ∧ 0 < cw o a b ∧ cw o a b < Real.pi := by
      rcases hbc with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hx1
      · exact hx2
    have hc : c ∈ A ∧ 0 < cw o a c ∧ cw o a c < Real.pi := by
      rcases hbc with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hx2
      · exact hx1
    have hsub' : ∀ x ∈ A, 0 < cw o a x → cw o a x < Real.pi → x = b ∨ x = c := by
      intro x hx h1 h2
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsub x hx h1 h2
      · exact (hsub x hx h1 h2).symm
    have hRb := k3 b hb.1 (ne_of_gt hb.2.1)
    have hRc := k3 c hc.1 (ne_of_gt hc.2.1)
    have hA : A = {a, b, c, reflect o v c, reflect o v b} := by
      apply Finset.Subset.antisymm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hQ : cw o a x = 0 ∨ cw o a x = Real.pi
        · exact Or.inl (hQa x hx hQ)
        · push Not at hQ
          obtain ⟨m0, m1⟩ := fc_cw_mem o a x
          rcases lt_or_gt_of_ne hQ.2 with h | h
          · rcases hsub' x hx (lt_of_le_of_ne m0 (Ne.symm hQ.1)) h with h' | h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr (Or.inl h'))
          · have hy := axf_mem hv hx
            have hk := k3 x hx hQ.1
            have hxy : x = reflect o v (reflect o v x) := (axf_invol hs x).symm
            rcases hsub' _ hy (by rw [hk]; linarith) (by rw [hk]; linarith) with h' | h'
            · rw [h'] at hxy
              exact Or.inr (Or.inr (Or.inr (Or.inr hxy)))
            · rw [h'] at hxy
              exact Or.inr (Or.inr (Or.inr (Or.inl hxy)))
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact haA
        · exact hb.1
        · exact hc.1
        · exact axf_mem hv hc.1
        · exact axf_mem hv hb.1
    have hθ : Real.pi / 2 < cw o a c := by
      by_contra hθ
      push Not at hθ
      apply hS.2.2.1
      set u := a - o with hu
      have hu0 : u ≠ 0 := sub_ne_zero.2 hao
      refine ⟨!₂[-(u.ofLp 1), u.ofLp 0], ?_, ?_⟩
      · intro h0
        apply hu0
        have e0 := congrArg (fun z : P => z.ofLp 0) h0
        have e1 := congrArg (fun z : P => z.ofLp 1) h0
        simp at e0 e1
        ext i
        fin_cases i
        · simpa using e1
        · simpa using e0
      · intro x hx
        have hcos : 0 ≤ Real.cos (cw o a x) := by
          have hpi := Real.pi_pos
          rw [hA] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · rw [fc_cw_self, Real.cos_zero]; norm_num
          · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb.2.1], by linarith⟩
          · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hc.2.1], by linarith⟩
          · rw [hRc, ← Real.cos_neg, neg_sub, Real.cos_sub_two_pi]
            exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hc.2.1], by linarith⟩
          · rw [hRb, ← Real.cos_neg, neg_sub, Real.cos_sub_two_pi]
            exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb.2.1], by linarith⟩
        obtain ⟨A', B', hA', hB', -, hdt⟩ := cw_cross_dot_trig o a x
        have hd : 0 ≤ dot u (x - o) := by
          rw [hu, hdt]; exact mul_nonneg (mul_nonneg hA' hB') hcos
        unfold dot at hd
        unfold cross
        simp
        simp only [PiLp.sub_apply] at hd
        rw [← ho]
        linarith
    exact ⟨a, b, c, cw o a b, cw o a c, hA, hRa, rfl, rfl, hRc, hRb, hb.2.1, hlt, hθ, hc.2.2⟩
  have hne : cw o a x1 ≠ cw o a x2 := by
    intro h
    exact hx12 (mlg_eq_of_cw (p := a) (by rw [hnorm x1 hx1.1, hnorm x2 hx2.1]) h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact main x1 x2 (Or.inl ⟨rfl, rfl⟩) h
  · exact main x2 x1 (Or.inr ⟨rfl, rfl⟩) h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
