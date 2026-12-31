module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# SEC deletion and consecutive non-movable points

Flocchini2017Uniform, §4.1, pp. 22–28. Supporting lemmas for task #1011.

Proof notes. For points on a circle of centre `c` and radius `r`, `(c, r)` is the smallest
enclosing disk exactly when no strict half-plane through `c` contains them all (`lcl_sed_iff`:
`ft_move` one way, `ft_dist_sq` the other). In polar form `dot d (x - c)` is a positive multiple of
`cos (u - cw c p x)` (`lcl_dot_cos`, `lcl_sign`), and the points of `[0, 2π)` where such a cosine is
positive form one arc (`lcl_arc`). Removing `c` merges the gaps `p → c → cwNext S c`; all other
gaps are unchanged. A set that is not a Half-disk has a point outside every strict half-plane
(`lcl_not_all_pos`), which places the removed point; two such removed points are consecutive
(`lcl_two_halfplanes`).

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 4.1.10, p. 24 | `lcl_nonmovable_halfplane`, `lcl_erase_sed_iff` | PROVED |
| Prop. 4.1.17, p. 27 | `lcl_nonmovable_singletons_consecutive` | PROVED |
| helpers (SED on a circle, polar form, arcs, two half-planes) | `lcl_sed_iff`, `lcl_polar`, `lcl_cw_eq`, `lcl_dot_cos`, `lcl_sign`, `lcl_arc`, `lcl_not_all_pos`, `lcl_two_halfplanes` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Points on a circle: the circle is their smallest enclosing disk exactly when no strict
half-plane through its centre contains them all. -/
theorem lcl_sed_iff {Q : Finset P} {c : P} {r : ℝ} (hQ : ∀ x ∈ Q, dist x c = r) :
    IsSED Q c r ↔ ¬ ∃ d : P, ∀ x ∈ Q, 0 < dot d (x - c) := by
  constructor
  · rintro h ⟨d, hd⟩
    exact ft_move h (fun e he _ => hd e he)
  · intro hno
    push Not at hno
    refine ⟨fun x hx => (hQ x hx).le, fun c' ρ' hcov => ?_⟩
    obtain ⟨x, hx, hxd⟩ := hno (c' - c)
    have hsq := ft_dist_sq x c (c' - c) 1
    rw [one_smul, add_sub_cancel, hQ x hx] at hsq
    have h1 := hcov x hx
    have hdd := ft_dot_self_nonneg (c' - c)
    have hd0 := dist_nonneg (x := x) (y := c')
    by_contra hlt
    push Not at hlt
    nlinarith [mul_self_lt_mul_self hd0 (lt_of_le_of_lt h1 hlt)]

/-- Polar coordinates of `x - c`. -/
theorem lcl_polar {x c : P} (h : x ≠ c) :
    (x - c).ofLp 0 = ‖x - c‖ * Real.cos (argAt c x) ∧
      (x - c).ofLp 1 = ‖x - c‖ * Real.sin (argAt c x) := by
  have hz := ft_cplx_ne h
  have hn := mlg_cplx_norm (x - c)
  set z : ℂ := ⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ with hzdef
  have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have ha : argAt c x = Complex.arg z := rfl
  rw [ha, Complex.cos_arg hz, Complex.sin_arg, ← hn]
  have e0 : ‖z‖ * (z.re / ‖z‖) = z.re := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hn0, mul_one]
  have e1 : ‖z‖ * (z.im / ‖z‖) = z.im := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hn0, mul_one]
  exact ⟨e0.symm, e1.symm⟩

theorem lcl_cw_eq (c a b : P) : ∃ k : ℤ,
    cw c a b = argAt c a - argAt c b - (k : ℝ) * (2 * Real.pi) :=
  ⟨toIcoDiv Real.two_pi_pos 0 (argAt c a - argAt c b), by unfold cw; rw [toIcoMod, zsmul_eq_mul]⟩

/-- `dot d (x - c)` in polar form, angles measured clockwise from a reference point `p`. -/
theorem lcl_dot_cos {c d x : P} {ρ ψ : ℝ} (hd0 : d.ofLp 0 = ρ * Real.cos ψ)
    (hd1 : d.ofLp 1 = ρ * Real.sin ψ) (hx : x ≠ c) (p : P) :
    dot d (x - c) = ρ * ‖x - c‖ * Real.cos ((argAt c p - ψ) - cw c p x) := by
  obtain ⟨hx0, hx1⟩ := lcl_polar hx
  obtain ⟨k, hk⟩ := lcl_cw_eq c p x
  rw [hk, show argAt c p - ψ - (argAt c p - argAt c x - (k : ℝ) * (2 * Real.pi)) =
    (argAt c x - ψ) + (k : ℝ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi, Real.cos_sub]
  unfold dot
  rw [hd0, hd1, hx0, hx1]
  ring

/-- On `SEC(S)` the sign of `dot d (x - center S)` is that of a cosine of the clockwise angle
from `p`. -/
theorem lcl_sign {S : Finset P} (hr : 0 < radius S) (hsec : ∀ x ∈ S, OnSEC S x) {d : P}
    (hd : d ≠ 0) (p : P) {x : P} (hx : x ∈ S) :
    0 < dot d (x - center S) ↔
      0 < Real.cos ((argAt (center S) p - argAt 0 d) - cw (center S) p x) := by
  have hxr : ‖x - center S‖ = radius S := by rw [← dist_eq_norm]; exact hsec x hx
  have hxc : x ≠ center S := by
    intro h; rw [h, sub_self, norm_zero] at hxr; linarith
  obtain ⟨hd0, hd1⟩ := lcl_polar (x := d) (c := 0) hd
  simp only [sub_zero] at hd0 hd1
  rw [lcl_dot_cos hd0 hd1 hxc p, hxr]
  have hk : 0 < ‖d‖ * radius S := mul_pos (norm_pos_iff.2 hd) hr
  constructor
  · intro h
    rcases le_or_gt (Real.cos ((argAt (center S) p - argAt 0 d) - cw (center S) p x)) 0 with
      hc | hc
    · nlinarith
    · exact hc
  · intro h
    exact mul_pos hk h

/-- The `t ∈ [0, 2π)` with `cos (w - t) > 0` form one open arc of length `π`. -/
theorem lcl_arc (w : ℝ) : ∃ α : ℝ, 0 ≤ α ∧ α < 2 * Real.pi ∧ ∀ t : ℝ, 0 ≤ t → t < 2 * Real.pi →
    (0 < Real.cos (w - t) ↔ (α < t ∧ t < α + Real.pi) ∨ t < α - Real.pi) := by
  have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 (w - Real.pi / 2)
  rw [Set.mem_Ico, zero_add] at hm
  refine ⟨toIcoMod Real.two_pi_pos 0 (w - Real.pi / 2), hm.1, hm.2, fun t ht0 ht1 => ?_⟩
  have hk : w - t = (toIcoMod Real.two_pi_pos 0 (w - Real.pi / 2) + Real.pi / 2 - t) +
      ((toIcoDiv Real.two_pi_pos 0 (w - Real.pi / 2) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [toIcoMod, zsmul_eq_mul]; ring
  rw [hk, Real.cos_add_int_mul_two_pi]
  generalize toIcoMod Real.two_pi_pos 0 (w - Real.pi / 2) = α at hm ⊢
  obtain ⟨hm0, hm2⟩ := hm
  have hpi := Real.pi_pos
  constructor
  · intro hc
    rcases lt_or_ge t (α - Real.pi) with h | h
    · exact Or.inr h
    left
    by_contra hn
    rcases le_or_gt t α with h2 | h2
    · have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := α + Real.pi / 2 - t)
        (by linarith) (by linarith)
      linarith
    · have h3 : α + Real.pi ≤ t := by
        by_contra h4
        exact hn ⟨h2, by linarith⟩
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(α + Real.pi / 2 - t))
        (by linarith) (by linarith)
      rw [Real.cos_neg] at this
      linarith
  · rintro (⟨h1, h2⟩ | h)
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · rw [← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- A set that is not a Half-disk is not inside any strict half-plane through its centre. -/
theorem lcl_not_all_pos {S : Finset P} (hH : ¬ IsHalfDisk S) (hne : S.Nonempty) (d : P) :
    ∃ x ∈ S, dot d (x - center S) ≤ 0 := by
  by_contra hall
  push Not at hall
  have e0 : (WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0] : P).ofLp 0 = -(d.ofLp 1) := rfl
  have e1 : (WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0] : P).ofLp 1 = d.ofLp 0 := rfl
  apply hH
  refine ⟨WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0], ?_, fun x hx => ?_⟩
  · intro hv
    obtain ⟨x0, hx0⟩ := hne
    have h0 : (WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0] : P).ofLp 0 = 0 := by rw [hv]; simp
    have h1 : (WithLp.toLp 2 ![-(d.ofLp 1), d.ofLp 0] : P).ofLp 1 = 0 := by rw [hv]; simp
    have hd0 : d.ofLp 0 = 0 := e1.symm.trans h1
    have hd1 : d.ofLp 1 = 0 := neg_eq_zero.1 (e0.symm.trans h0)
    have := hall x0 hx0
    unfold dot at this
    rw [hd0, hd1] at this
    simp at this
  · have := hall x hx
    unfold dot at this
    unfold cross
    rw [e0, e1]
    linarith

/-- The complement of a proper analogy class loses the disk exactly when it is contained
in a strict half-plane through the original centre. -/
theorem lcl_nonmovable_halfplane {S C : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hC : IsAnalogyClass S C) (hproper : C ≠ S) :
    ¬ IsMovable S C ↔ ∃ d : P, ∀ x ∈ S \ C, 0 < dot d (x - center S) := by
  -- `hS` is part of the fixed statement; the criterion holds for any set on its circle.
  have _hS5 : 5 ≤ S.card := hS.1
  have hsub : C ⊆ S := by
    obtain ⟨x, -, rfl⟩ := hC
    exact Finset.filter_subset _ _
  have hQ : (S \ C).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    exact hproper (Finset.Subset.antisymm hsub h)
  have hon : ∀ x ∈ S \ C, dist x (center S) = radius S :=
    fun x hx => hsec x (Finset.sdiff_subset hx)
  have key : IsMovable S C ↔ IsSED (S \ C) (center S) (radius S) := by
    constructor
    · rintro ⟨-, -, hc, hr⟩
      rw [← hc, ← hr]
      exact isSED_center hQ
    · intro h
      obtain ⟨hc, hr⟩ := isSED_unique (isSED_center hQ) h
      exact ⟨hC, hproper, hc, hr⟩
  rw [key, lcl_sed_iff hon, not_not]

/-- Removing a single point keeps the disk exactly when its merged clockwise gap is at most π. -/
theorem lcl_erase_sed_iff {S : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) {p c : P} (hp : p ∈ S) (hc : c ∈ S)
    (hpc : cwNext S p = c) :
    IsSED (S.erase c) (center S) (radius S) ↔ cw (center S) p (cwNext S c) ≤ Real.pi := by
  have hr := ft_radius_pos hS
  have hC := hS.2.1
  have hH := hS.2.2.1
  have h5 := hS.1
  have hpi := Real.pi_pos
  have hQ : ∀ x ∈ S.erase c, dist x (center S) = radius S :=
    fun x hx => hsec x (Finset.mem_of_mem_erase hx)
  rw [lcl_sed_iff hQ, ← not_lt]
  apply not_congr
  have hepn : (S.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp]; omega
  obtain ⟨hcm, hminp⟩ := fc_next_spec hepn
  rw [hpc] at hcm hminp
  have hcp : c ≠ p := Finset.ne_of_mem_erase hcm
  have hecn : (S.erase c).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hc]; omega
  obtain ⟨hqm, hminc⟩ := fc_next_spec hecn
  obtain ⟨q, hqdef⟩ : ∃ q, cwNext S c = q := ⟨_, rfl⟩
  rw [hqdef] at hqm hminc ⊢
  have hqc : q ≠ c := Finset.ne_of_mem_erase hqm
  have hqS : q ∈ S := Finset.mem_of_mem_erase hqm
  have mc := fc_cw_mem (center S) p c
  have ha_pos : 0 < cw (center S) p c := by
    rcases mc.1.lt_or_eq with h | h
    · exact h
    · exact absurd (fc_inj hC hp hc h.symm) hcp.symm
  have hshift : ∀ x ∈ S, x ≠ p →
      cw (center S) c x = cw (center S) p x - cw (center S) p c := by
    intro x hx hxp
    have h1 := hminp x (Finset.mem_erase.2 ⟨hxp, hx⟩)
    have h2 := (fc_cw_mem (center S) p x).2
    rw [fc_cw_trans (center S) p c x,
      fc_tm_nonneg (d := cw (center S) p x - cw (center S) p c) (by linarith) (by linarith)]
  have hqp : q ≠ p := by
    intro hqp'
    obtain ⟨z, hz⟩ : ((S.erase p).erase c).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hcp, hc⟩),
        Finset.card_erase_of_mem hp]
      omega
    have hzc := Finset.ne_of_mem_erase hz
    have hz' := Finset.mem_of_mem_erase hz
    have hzp := Finset.ne_of_mem_erase hz'
    have hzS := Finset.mem_of_mem_erase hz'
    have h1 := hminc z (Finset.mem_erase.2 ⟨hzc, hzS⟩)
    have hcpv : cw (center S) c p = 2 * Real.pi - cw (center S) p c := by
      rw [fc_cw_trans (center S) p c p, fc_cw_self, zero_sub,
        fc_tm_neg (d := -cw (center S) p c) (by linarith) (by linarith)]
      ring
    rw [hqp', hcpv, hshift z hzS hzp] at h1
    linarith [(fc_cw_mem (center S) p z).2]
  have hcq_pos : 0 < cw (center S) c q := by
    rcases (fc_cw_mem (center S) c q).1.lt_or_eq with h | h
    · exact h
    · exact absurd (fc_inj hC hc hqS h.symm) hqc.symm
  have hTq : cw (center S) p q = cw (center S) p c + cw (center S) c q := by
    rw [hshift q hqS hqp]; ring
  have hge : ∀ x ∈ S, x ≠ p → x ≠ c → cw (center S) p q ≤ cw (center S) p x := by
    intro x hx hxp hxc
    have h1 := hminc x (Finset.mem_erase.2 ⟨hxc, hx⟩)
    rw [hshift x hx hxp, hshift q hqS hqp] at h1
    linarith
  constructor
  · rintro ⟨d, hd⟩
    have hpQ : p ∈ S.erase c := Finset.mem_erase.2 ⟨hcp.symm, hp⟩
    have hd0 : d ≠ 0 := by
      rintro rfl
      have := hd p hpQ
      simp [dot] at this
    obtain ⟨x, hx, hxd⟩ := lcl_not_all_pos hH ⟨p, hp⟩ d
    have hxc : x = c := by
      by_contra hne
      exact absurd (hd x (Finset.mem_erase.2 ⟨hne, hx⟩)) (not_lt.2 hxd)
    rw [hxc] at hxd
    obtain ⟨α, hα0, hα2, harc⟩ := lcl_arc (argAt (center S) p - argAt 0 d)
    have sp := (lcl_sign hr hsec hd0 p hp).1 (hd p hpQ)
    rw [fc_cw_self, harc 0 le_rfl Real.two_pi_pos] at sp
    have mq := fc_cw_mem (center S) p q
    have sq := (lcl_sign hr hsec hd0 p hqS).1 (hd q (Finset.mem_erase.2 ⟨hqc, hqS⟩))
    rw [harc _ mq.1 mq.2] at sq
    have sc : ¬ ((α < cw (center S) p c ∧ cw (center S) p c < α + Real.pi) ∨
        cw (center S) p c < α - Real.pi) := by
      intro h
      exact not_lt.2 hxd ((lcl_sign hr hsec hd0 p hc).2 ((harc _ mc.1 mc.2).2 h))
    by_contra hg
    push Not at hg
    rcases sp with ⟨h1, -⟩ | h1
    · linarith
    rcases sq with ⟨h2, -⟩ | h2
    · linarith
    · exact sc (Or.inr (by linarith))
  · intro hg
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = argAt (center S) p - (cw (center S) p q / 2 + Real.pi) :=
      ⟨_, rfl⟩
    obtain ⟨d, hd0, hd1⟩ : ∃ d : P, d.ofLp 0 = 1 * Real.cos ψ ∧ d.ofLp 1 = 1 * Real.sin ψ :=
      ⟨WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ], by simp, by simp⟩
    refine ⟨d, fun x hx => ?_⟩
    have hxS := Finset.mem_of_mem_erase hx
    have hxc := Finset.ne_of_mem_erase hx
    have hxr : ‖x - center S‖ = radius S := by rw [← dist_eq_norm]; exact hsec x hxS
    have hxne : x ≠ center S := by
      intro h; rw [h, sub_self, norm_zero] at hxr; linarith
    rw [lcl_dot_cos hd0 hd1 hxne p, hxr,
      show argAt (center S) p - ψ = cw (center S) p q / 2 + Real.pi by rw [hψ]; ring]
    apply mul_pos (mul_pos one_pos hr)
    have mq := fc_cw_mem (center S) p q
    by_cases hxp : x = p
    · rw [hxp, fc_cw_self, ← Real.cos_sub_two_pi]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    · have h1 := hge x hxS hxp hxc
      have h2 := (fc_cw_mem (center S) p x).2
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- If every point but `p` lies in a strict half-plane through the centre, and every point but
`q` in another one, then `p` and `q` are consecutive. -/
theorem lcl_two_halfplanes {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {p q : P} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) {dp dq : P}
    (hdp : ∀ x ∈ S.erase p, 0 < dot dp (x - center S))
    (hdq : ∀ x ∈ S.erase q, 0 < dot dq (x - center S)) : Consecutive S p q := by
  have hr := ft_radius_pos hS
  have hC := hS.2.1
  have hH := hS.2.2.1
  have hpi := Real.pi_pos
  have hqE : q ∈ S.erase p := Finset.mem_erase.2 ⟨hpq.symm, hq⟩
  have hpE : p ∈ S.erase q := Finset.mem_erase.2 ⟨hpq, hp⟩
  have hdp0 : dp ≠ 0 := by
    rintro rfl
    have := hdp q hqE
    simp [dot] at this
  have hdq0 : dq ≠ 0 := by
    rintro rfl
    have := hdq p hpE
    simp [dot] at this
  have hpn : ¬ 0 < dot dp (p - center S) := by
    intro hpos
    obtain ⟨x, hx, hxd⟩ := lcl_not_all_pos hH ⟨p, hp⟩ dp
    by_cases hxp : x = p
    · rw [hxp] at hxd; linarith
    · linarith [hdp x (Finset.mem_erase.2 ⟨hxp, hx⟩)]
  have hqn : ¬ 0 < dot dq (q - center S) := by
    intro hpos
    obtain ⟨x, hx, hxd⟩ := lcl_not_all_pos hH ⟨q, hq⟩ dq
    by_cases hxq : x = q
    · rw [hxq] at hxd; linarith
    · linarith [hdq x (Finset.mem_erase.2 ⟨hxq, hx⟩)]
  obtain ⟨α, hα0, hα2, harcp⟩ := lcl_arc (argAt (center S) p - argAt 0 dp)
  obtain ⟨β, hβ0, hβ2, harcq⟩ := lcl_arc (argAt (center S) p - argAt 0 dq)
  have hP : ∀ x ∈ S, 0 < dot dp (x - center S) ↔
      ((α < cw (center S) p x ∧ cw (center S) p x < α + Real.pi) ∨
        cw (center S) p x < α - Real.pi) := by
    intro x hx
    rw [lcl_sign hr hsec hdp0 p hx]
    exact harcp _ (fc_cw_mem _ _ _).1 (fc_cw_mem _ _ _).2
  have hQ : ∀ x ∈ S, 0 < dot dq (x - center S) ↔
      ((β < cw (center S) p x ∧ cw (center S) p x < β + Real.pi) ∨
        cw (center S) p x < β - Real.pi) := by
    intro x hx
    rw [lcl_sign hr hsec hdq0 p hx]
    exact harcq _ (fc_cw_mem _ _ _).1 (fc_cw_mem _ _ _).2
  have hα : α ≤ Real.pi := by
    by_contra h
    push Not at h
    exact hpn ((hP p hp).2 (Or.inr (by rw [fc_cw_self]; linarith)))
  have hpos : ∀ x ∈ S, x ≠ p →
      α < cw (center S) p x ∧ cw (center S) p x < α + Real.pi := by
    intro x hx hxp
    rcases (hP x hx).1 (hdp x (Finset.mem_erase.2 ⟨hxp, hx⟩)) with h | h
    · exact h
    · exfalso
      linarith [(fc_cw_mem (center S) p x).1]
  have hβ : Real.pi < β := by
    have h := (hQ p hp).1 (hdq p hpE)
    rw [fc_cw_self] at h
    rcases h with ⟨h1, -⟩ | h1 <;> linarith
  have mq := fc_cw_mem (center S) p q
  have hqn' : ¬ ((β < cw (center S) p q ∧ cw (center S) p q < β + Real.pi) ∨
      cw (center S) p q < β - Real.pi) := fun h => hqn ((hQ q hq).2 h)
  have hq1 : β - Real.pi ≤ cw (center S) p q := by
    by_contra h
    push Not at h
    exact hqn' (Or.inr h)
  have hq2 : cw (center S) p q ≤ β := by
    by_contra h
    push Not at h
    exact hqn' (Or.inl ⟨h, by linarith⟩)
  have hothers : ∀ x ∈ S, x ≠ p → x ≠ q →
      β < cw (center S) p x ∨ cw (center S) p x < β - Real.pi := by
    intro x hx hxp hxq
    rcases (hQ x hx).1 (hdq x (Finset.mem_erase.2 ⟨hxq, hx⟩)) with h | h
    · exact Or.inl h.1
    · exact Or.inr h
  refine ⟨hpq, ?_⟩
  rcases le_or_gt (β - Real.pi) α with hcase | hcase
  · left
    apply fc_next_eq hC hqE
    intro z hz
    have hzp := Finset.ne_of_mem_erase hz
    have hzS := Finset.mem_of_mem_erase hz
    by_cases hzq : z = q
    · subst hzq; exact le_refl _
    · have h1 := (hpos z hzS hzp).1
      rcases hothers z hzS hzp hzq with h | h
      · linarith
      · linarith
  · right
    apply fc_next_eq hC hpE
    intro z hz
    have hzq := Finset.ne_of_mem_erase hz
    have hzS := Finset.mem_of_mem_erase hz
    by_cases hzp : z = p
    · subst hzp; exact le_refl _
    · have h1 := hpos z hzS hzp
      have hqp := hpos q hq hpq.symm
      have mz := fc_cw_mem (center S) p z
      have hz2 : cw (center S) p z < β - Real.pi := by
        rcases hothers z hzS hzp hzq with h | h
        · exfalso; linarith [h1.2]
        · exact h
      rw [fc_cw_trans (center S) p q p, fc_cw_self, zero_sub,
        fc_tm_neg (d := -cw (center S) p q) (by linarith) (by linarith),
        fc_cw_trans (center S) p q z,
        fc_tm_neg (d := cw (center S) p z - cw (center S) p q) (by linarith) (by linarith)]
      linarith

/-- Two distinct non-movable singleton analogy classes lie at consecutive points. -/
theorem lcl_nonmovable_singletons_consecutive {S : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) {p q : P} (hp : p ∈ S) (hq : q ∈ S)
    (hpcl : analogyClass S p = {p}) (hqcl : analogyClass S q = {q})
    (hpn : ¬ IsMovable S {p}) (hqn : ¬ IsMovable S {q}) (hpq : p ≠ q) :
    Consecutive S p q := by
  have h5 := hS.1
  have hd : ∀ {u : P}, u ∈ S → analogyClass S u = {u} → ¬ IsMovable S {u} →
      ∃ d : P, ∀ x ∈ S.erase u, 0 < dot d (x - center S) := by
    intro u hu hucl hun
    have hcl : IsAnalogyClass S {u} := ⟨u, hu, hucl.symm⟩
    have hne : ({u} : Finset P) ≠ S := by
      intro h; rw [← h] at h5; simp at h5
    obtain ⟨d, hd⟩ := (lcl_nonmovable_halfplane hS hsec hcl hne).1 hun
    exact ⟨d, fun x hx => hd x (by rw [Finset.sdiff_singleton_eq_erase]; exact hx)⟩
  obtain ⟨dp, hdp⟩ := hd hp hpcl hpn
  obtain ⟨dq, hdq⟩ := hd hq hqcl hqn
  exact lcl_two_halfplanes hS hsec hp hq hpq hdp hdq

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
