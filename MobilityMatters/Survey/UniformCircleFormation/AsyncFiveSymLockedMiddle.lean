module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-!
# Five robots in ASYNC, locked symmetric case: after the walkers move to SEC/3, the principal relocation is the pair of sector midpoints

Part of `five_link_sym_locked_guard` (hub #1322). Source: Flocchini2017Uniform, proof of
Theorem 5.4.3, pp. 73-75, with §4.1-4.2.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric locked case (pp. 74-75) | `fsl_middle_reloc` | PROVED |
| helper: a point inside a clockwise arc shorter than `π` is positive for a linear form positive at both ends | `fslm_dot_pos` | PROVED |

Proof. `M = {a, c, c', b̃, b̃'}` with `b̃ = antiFoot A b` on the ray of `b` at distance `ρ/3`.
`SED(M)` is the disk of `A`: a smaller disk covering `a, c, c'` would make the linear form
`dot (c₁ - o)` positive at `a, c, c'`, hence (`fslm_dot_pos`, arcs `a→b→c` and `c'→b'→a` shorter
than `π`) at every point of `A`, contradicting `ft_move` for `SED(A)`. So `E(M) = {a, c, c'}`,
`I(M) = {b̃, b̃'}`. `M` is Valid: five distinct clockwise angles from `a` (no co-radial pair), a
principal line of `M` is one of `A` (the internal points are positive multiples), and Waiting since
the reflection frame of the axis maps `M` onto itself and `b̃` to `b̃'` (`mu_frame`). Hence
`principalReloc M` is a principal relocation (`std_principalReloc_spec`) `{q₁, q₂}` with `q₁` in
the sector `(0, θ)` and `q₂` in `(2π - θ, 2π)` (`mht_sector_iff`); in `T = E(M) ∪ {q₁, q₂}`
the neighbours of `q₁` are `a, c` and those of `q₂` are `c', a`, so `mht_mid` gives the sector
midpoints `θ/2` and `2π - θ/2`; the reflection reverses clockwise angles (`frame_cw`), so
`reflect q₁ = q₂`. No paper theorem is assumed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A point strictly inside a clockwise arc of length `< π` is a positive combination of its
ends, so a positive linear form on both ends is positive on it. -/
theorem fslm_dot_pos {o x y z d : P} (hx : x ≠ o) (hy : y ≠ o) (hz : z ≠ o)
    (h1 : 0 < cw o x y) (h2 : cw o x y < cw o x z) (h3 : cw o x z < Real.pi)
    (hdx : 0 < dot d (x - o)) (hdz : 0 < dot d (z - o)) : 0 < dot d (y - o) := by
  have hyz : cw o y z = cw o x z - cw o x y := mht_cw_ge h2.le
  have sneg : ∀ {e p : P}, e ≠ o → p ≠ o → 0 < cw o e p → cw o e p < Real.pi →
      cross (e - o) (p - o) < 0 := by
    intro e p he hp h0 h1
    have hs := ft_sin_cw he hp
    have hsin : 0 < Real.sin (cw o e p) := Real.sin_pos_of_pos_of_lt_pi h0 h1
    have hpos : 0 < ‖(⟨(e - o).ofLp 0, (e - o).ofLp 1⟩ : ℂ)‖ *
        ‖(⟨(p - o).ofLp 0, (p - o).ofLp 1⟩ : ℂ)‖ :=
      mul_pos (norm_pos_iff.2 (ft_cplx_ne he)) (norm_pos_iff.2 (ft_cplx_ne hp))
    nlinarith [mul_pos hsin hpos]
  have cxy := sneg hx hy h1 (by linarith)
  have cxz := sneg hx hz (by linarith) h3
  have cyz := sneg hy hz (by rw [hyz]; linarith) (by rw [hyz]; linarith)
  have key : cross (x - o) (z - o) * dot d (y - o) =
      cross (y - o) (z - o) * dot d (x - o) + cross (x - o) (y - o) * dot d (z - o) := by
    simp only [cross, dot, PiLp.sub_apply]; ring
  by_contra hneg
  push Not at hneg
  have m1 := mul_le_mul_of_nonpos_left hneg cxz.le
  have m2 := mul_neg_of_neg_of_pos cyz hdx
  have m3 := mul_neg_of_neg_of_pos cxy hdz
  linarith

theorem fsl_middle_reloc {A : Finset P} (hcard : A.card = 5) (hS : IsValid A)
    (hsec : ∀ x ∈ A, OnSEC A x) {v : P} (hv : IsAxis A v) {a b c : P} {β θ : ℝ}
    (hA : A = {a, b, c, reflect (center A) v c, reflect (center A) v b})
    (ha : reflect (center A) v a = a)
    (hb : cw (center A) a b = β) (hc : cw (center A) a c = θ)
    (hc' : cw (center A) a (reflect (center A) v c) = 2 * Real.pi - θ)
    (hb' : cw (center A) a (reflect (center A) v b) = 2 * Real.pi - β)
    (hβ : 0 < β) (hβθ : β < θ) (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi) :
    let M := (A \ {b, reflect (center A) v b}) ∪
      ({b, reflect (center A) v b} : Finset P).image (antiFoot A)
    center M = center A ∧ radius M = radius A ∧
      extPts M = {a, c, reflect (center A) v c} ∧
      ∃ p : P, OnSEC A p ∧ cw (center A) a p = θ / 2 ∧
        cw (center A) a (reflect (center A) v p) = 2 * Real.pi - θ / 2 ∧
        principalReloc M = {p, reflect (center A) v p} := by
  intro M
  have hMdef : M = (A \ {b, reflect (center A) v b}) ∪
      ({b, reflect (center A) v b} : Finset P).image (antiFoot A) := rfl
  clear_value M
  have hr : 0 < radius A := ft_radius_pos hS
  have hpi := Real.pi_pos
  have hAne : A.Nonempty := ft_valid_nonempty hS
  have hSEDA := isSED_center hAne
  have hHA := hS.2.2.1
  generalize ho : center A = o at *
  generalize hc'd : reflect o v c = c' at *
  generalize hb'd : reflect o v b = b' at *
  -- points of `A`
  have hmemA : ∀ x, x ∈ A ↔ x = a ∨ x = b ∨ x = c ∨ x = c' ∨ x = b' := by
    intro x; rw [hA]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have haA : a ∈ A := (hmemA a).2 (Or.inl rfl)
  have hbA : b ∈ A := (hmemA b).2 (Or.inr (Or.inl rfl))
  have hcA : c ∈ A := (hmemA c).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hc'A : c' ∈ A := (hmemA c').2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hb'A : b' ∈ A := (hmemA b').2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hd : ∀ x ∈ A, dist x o = radius A := fun x hx => by
    have h := hsec x hx; unfold OnSEC at h; rwa [ho] at h
  have hne_o : ∀ {x : P}, dist x o = radius A → x ≠ o := fun h e => by
    rw [e, dist_self] at h; linarith
  have hao := hne_o (hd a haA)
  have hbo := hne_o (hd b hbA)
  have hco := hne_o (hd c hcA)
  have hc'o := hne_o (hd c' hc'A)
  have hb'o := hne_o (hd b' hb'A)
  have hneq : ∀ {x y : P}, cw o a x ≠ cw o a y → x ≠ y := fun h e => h (by rw [e])
  have hcwa : cw o a a = 0 := fc_cw_self o a
  -- the anti-footprints
  have hbt_sub : antiFoot A b - o = (1 / 3 : ℝ) • (b - o) := by
    have h := mlg_anti_sub hr (hsec b hbA); rwa [ho] at h
  have hb't_sub : antiFoot A b' - o = (1 / 3 : ℝ) • (b' - o) := by
    have h := mlg_anti_sub hr (hsec b' hb'A); rwa [ho] at h
  have hdist3 : ∀ {x y : P}, dist x o = radius A → y - o = (1 / 3 : ℝ) • (x - o) →
      dist y o = radius A / 3 := by
    intro x y hx hy
    rw [dist_eq_norm, hy, norm_smul, ← dist_eq_norm, hx, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    ring
  have hdbt := hdist3 (hd b hbA) hbt_sub
  have hdb't := hdist3 (hd b' hb'A) hb't_sub
  have hbto : antiFoot A b ≠ o := fun e => by rw [e, dist_self] at hdbt; linarith
  have hb'to : antiFoot A b' ≠ o := fun e => by rw [e, dist_self] at hdb't; linarith
  have hcwbt : cw o a (antiFoot A b) = β := by
    have h := mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) hbt_sub
    rw [← hb]; unfold cw; rw [h]
  have hcwb't : cw o a (antiFoot A b') = 2 * Real.pi - β := by
    have h := mlg_arg (by norm_num : (0 : ℝ) < 1 / 3) hb't_sub
    rw [← hb']; unfold cw; rw [h]
  -- distinctness
  have hab : a ≠ b := hneq (by rw [hcwa, hb]; intro h; linarith)
  have hab' : a ≠ b' := hneq (by rw [hcwa, hb']; intro h; linarith)
  have hcb : c ≠ b := hneq (by rw [hc, hb]; intro h; linarith)
  have hcb' : c ≠ b' := hneq (by rw [hc, hb']; intro h; linarith)
  have hc'b : c' ≠ b := hneq (by rw [hc', hb]; intro h; linarith)
  have hc'b' : c' ≠ b' := hneq (by rw [hc', hb']; intro h; linarith)
  have hac : a ≠ c := hneq (by rw [hcwa, hc]; intro h; linarith)
  have hac' : a ≠ c' := hneq (by rw [hcwa, hc']; intro h; linarith)
  have habt : a ≠ antiFoot A b := hneq (by rw [hcwa, hcwbt]; intro h; linarith)
  have hab't : a ≠ antiFoot A b' := hneq (by rw [hcwa, hcwb't]; intro h; linarith)
  have hcc' : c ≠ c' := hneq (by rw [hc, hc']; intro h; linarith)
  have hcbt : c ≠ antiFoot A b := hneq (by rw [hc, hcwbt]; intro h; linarith)
  have hcb't : c ≠ antiFoot A b' := hneq (by rw [hc, hcwb't]; intro h; linarith)
  have hc'bt : c' ≠ antiFoot A b := hneq (by rw [hc', hcwbt]; intro h; linarith)
  have hc'b't : c' ≠ antiFoot A b' := hneq (by rw [hc', hcwb't]; intro h; linarith)
  have hbtb't : antiFoot A b ≠ antiFoot A b' := hneq (by rw [hcwbt, hcwb't]; intro h; linarith)
  -- the points of `M`
  have hmemM : ∀ x, x ∈ M ↔ x = a ∨ x = c ∨ x = c' ∨ x = antiFoot A b ∨ x = antiFoot A b' := by
    intro x
    rw [hMdef]
    simp only [Finset.mem_union, Finset.mem_sdiff, hmemA, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (⟨h | h | h | h | h, hn⟩ | ⟨y, hy | hy, hyx⟩)
      · exact Or.inl h
      · exact absurd (Or.inl h) hn
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd (Or.inr h) hn
      · rw [hy] at hyx; exact Or.inr (Or.inr (Or.inr (Or.inl hyx.symm)))
      · rw [hy] at hyx; exact Or.inr (Or.inr (Or.inr (Or.inr hyx.symm)))
    · rintro (h | h | h | h | h)
      · rw [h]; exact Or.inl ⟨Or.inl rfl, by rintro (e | e) <;> [exact hab e; exact hab' e]⟩
      · rw [h]; exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)),
          by rintro (e | e) <;> [exact hcb e; exact hcb' e]⟩
      · rw [h]; exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          by rintro (e | e) <;> [exact hc'b e; exact hc'b' e]⟩
      · exact Or.inr ⟨b, Or.inl rfl, h.symm⟩
      · exact Or.inr ⟨b', Or.inr rfl, h.symm⟩
  have hMeq : M = {a, c, c', antiFoot A b, antiFoot A b'} := by
    ext x; rw [hmemM]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have haM : a ∈ M := (hmemM a).2 (Or.inl rfl)
  have hcM : c ∈ M := (hmemM c).2 (Or.inr (Or.inl rfl))
  have hc'M : c' ∈ M := (hmemM c').2 (Or.inr (Or.inr (Or.inl rfl)))
  have hbtM : antiFoot A b ∈ M := (hmemM _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hb'tM : antiFoot A b' ∈ M := (hmemM _).2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hMne : M.Nonempty := ⟨a, haM⟩
  -- the disk of `M`
  have hSED : IsSED M o (radius A) := by
    refine ⟨fun x hx => ?_, fun c₁ ρ hcov => ?_⟩
    · rcases (hmemM x).1 hx with h | h | h | h | h <;> rw [h]
      · exact (hd a haA).le
      · exact (hd c hcA).le
      · exact (hd c' hc'A).le
      · rw [hdbt]; linarith
      · rw [hdb't]; linarith
    · by_contra hlt
      push Not at hlt
      have key : ∀ e, dist e o = radius A → e ∈ M → 0 < dot (c₁ - o) (e - o) := by
        intro e hde heM
        have h1 := hcov e heM
        have hsq := ft_dist_sq e o (c₁ - o) 1
        rw [one_smul, add_sub_cancel, hde] at hsq
        have hdd := ft_dot_self_nonneg (c₁ - o)
        have h0 := dist_nonneg (x := e) (y := c₁)
        have hlt2 : dist e c₁ < radius A := lt_of_le_of_lt h1 hlt
        nlinarith
      apply ft_move hSEDA (d := c₁ - o)
      intro e he _
      have ka := key a (hd a haA) haM
      have kc := key c (hd c hcA) hcM
      have kc' := key c' (hd c' hc'A) hc'M
      rcases (hmemA e).1 he with h | h | h | h | h <;> rw [h]
      · exact ka
      · exact fslm_dot_pos hao hbo hco (by rw [hb]; exact hβ) (by rw [hb, hc]; exact hβθ)
          (by rw [hc]; exact hθ2) ka kc
      · exact kc
      · exact kc'
      · have e1 : cw o c' b' = θ - β := by
          rw [mht_cw_ge (c := o) (e := a) (p := c') (q := b') (by rw [hc', hb']; linarith),
            hc', hb']; ring
        have e2 : cw o c' a = θ := by
          rw [mht_cw_lt (c := o) (e := a) (p := c') (q := a) (by rw [hc', hcwa]; linarith),
            hc', hcwa]; ring
        exact fslm_dot_pos hc'o hb'o hao (by rw [e1]; linarith) (by rw [e1, e2]; linarith)
          (by rw [e2]; exact hθ2) kc' ka
  obtain ⟨hcM', hrM⟩ := isSED_unique (isSED_center hMne) hSED
  -- external and internal points
  have hext : extPts M = {a, c, c'} := by
    ext x
    simp only [extPts, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmemM,
      OnSEC, hcM', hrM]
    constructor
    · rintro ⟨h | h | h | h | h, hdx⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h, hdbt] at hdx; linarith
      · rw [h, hdb't] at hdx; linarith
    · rintro (h | h | h) <;> rw [h]
      · exact ⟨Or.inl rfl, hd a haA⟩
      · exact ⟨Or.inr (Or.inl rfl), hd c hcA⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hd c' hc'A⟩
  have hint : intPts M = {antiFoot A b, antiFoot A b'} := by
    ext x
    simp only [intPts, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmemM,
      OnSEC, hcM', hrM]
    constructor
    · rintro ⟨h | h | h | h | h, hdx⟩
      · rw [h] at hdx; exact absurd (hd a haA) hdx
      · rw [h] at hdx; exact absurd (hd c hcA) hdx
      · rw [h] at hdx; exact absurd (hd c' hc'A) hdx
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h) <;> rw [h]
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [hdbt]; intro e; linarith⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [hdb't]; intro e; linarith⟩
  -- `M` is Valid
  have hcardM : M.card = 5 := by
    rw [hMeq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair hbtb't]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hc'bt, hc'b't⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hcc', hcbt, hcb't⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hac, hac', habt, hab't⟩
  have hinjM : ∀ x ∈ M, ∀ y ∈ M, cw o a x = cw o a y → x = y := by
    intro x hx y hy h
    rcases (hmemM x).1 hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases (hmemM y).1 hy with rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [hcwa, hc, hc', hcwbt, hcwb't] at h; linarith)
  have hMo : ∀ x ∈ M, x ≠ o := by
    intro x hx
    rcases (hmemM x).1 hx with h | h | h | h | h <;> rw [h]
    exacts [hao, hco, hc'o, hbto, hb'to]
  have hMC : ¬ IsCoRadial M := by
    rintro ⟨x, hx, y, hy, hxy, hray⟩
    rw [hcM'] at hray
    obtain ⟨r₁, r₂, h1, h2, heq⟩ :=
      hray.exists_pos (sub_ne_zero.2 (hMo x hx)) (sub_ne_zero.2 (hMo y hy))
    have hyx : y - o = (r₁ / r₂) • (x - o) := by
      rw [div_eq_inv_mul, mul_smul, heq, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
    have harg := mlg_arg (div_pos h1 h2) hyx
    exact hxy (hinjM x hx y hy (by unfold cw; rw [harg]))
  have hMH : ¬ IsHalfDisk M := by
    rintro ⟨w, hw0, hw⟩
    apply hHA
    refine ⟨w, hw0, fun x hx => ?_⟩
    rw [ho]
    have hwM : ∀ y ∈ M, cross w (y - o) ≤ 0 := fun y hy => by
      have h := hw y hy; rwa [hcM'] at h
    have hsc : ∀ {y z : P}, z - o = (1 / 3 : ℝ) • (y - o) → cross w (z - o) ≤ 0 →
        cross w (y - o) ≤ 0 := by
      intro y z hz h
      rw [hz] at h
      simp only [cross, PiLp.smul_apply, smul_eq_mul] at h ⊢
      linarith
    rcases (hmemA x).1 hx with h | h | h | h | h <;> rw [h]
    · exact hwM a haM
    · exact hsc hbt_sub (hwM _ hbtM)
    · exact hwM c hcM
    · exact hwM c' hc'M
    · exact hsc hb't_sub (hwM _ hb'tM)
  -- the reflection
  have hs : dot v v ≠ 0 := by
    rw [← mlg_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv.1)
  obtain ⟨F, hFR, hFo, hFdet, hFs⟩ : ∃ F : Frame, (∀ z, F.toLocal z = reflect o v z) ∧
      F.toLocal o = o ∧ ¬ 0 < F.R.det ∧ F.scale = 1 :=
    ⟨mlgFrame o (mlgRef v v) (mlgRef_orth hs rfl), mlgRef_reflect hs,
      mlgFrame_center _ _ _, mlgRef_det hs rfl, rfl⟩
  have hcwR : ∀ z, z ≠ o → cw o a (reflect o v z) = cw o z a := by
    intro z hz
    have h := frame_cw F o a z hao hz
    rw [hFo, hFR a, hFR z, ha] at h
    simpa only [hFdet, ite_false] using h
  have hdR : ∀ z, dist (reflect o v z) o = dist z o := by
    intro z
    have h := frame_dist F z o
    rw [hFo, hFR, hFs, one_mul] at h
    exact h
  have hpt : ∀ {x y : P}, dist x o = dist y o → cw o a x = cw o a y → x = y := by
    intro x y h1 h2
    exact mlg_eq_of_cw (by rw [← dist_eq_norm, ← dist_eq_norm, h1]) h2
  have hswap : ∀ {z : P}, 0 < cw o a z → cw o z a = 2 * Real.pi - cw o a z := by
    intro z hz
    rw [mht_cw_lt (c := o) (e := a) (p := z) (q := a) (by rw [hcwa]; exact hz), hcwa]; ring
  have hRc' : reflect o v c' = c :=
    hpt (by rw [hdR, hd c' hc'A, hd c hcA])
      (by rw [hcwR c' hc'o, hswap (by rw [hc']; linarith), hc', hc]; ring)
  have hRbt : reflect o v (antiFoot A b) = antiFoot A b' :=
    hpt (by rw [hdR, hdbt, hdb't])
      (by rw [hcwR _ hbto, hswap (by rw [hcwbt]; linarith), hcwbt, hcwb't])
  have hRb't : reflect o v (antiFoot A b') = antiFoot A b :=
    hpt (by rw [hdR, hdbt, hdb't])
      (by rw [hcwR _ hb'to, hswap (by rw [hcwb't]; linarith), hcwb't, hcwbt]; ring)
  have himg : M.image F.toLocal = M := by
    rw [hMeq]
    simp only [Finset.image_insert, Finset.image_singleton, hFR, ha, hc'd, hRc', hRbt, hRb't]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true]
  have hWait : IsWaiting M := by
    refine ⟨fun x hx h3 => ?_, fun x hx y hy => ?_⟩
    · unfold InInt3 at h3
      rw [hcM', hrM] at h3
      rcases (hmemM x).1 hx with h | h | h | h | h <;> rw [h] at h3
      · rw [hd a haA] at h3; linarith
      · rw [hd c hcA] at h3; linarith
      · rw [hd c' hc'A] at h3; linarith
      · rw [hdbt] at h3; linarith
      · rw [hdb't] at h3; linarith
    · have hmu : mu M (antiFoot A b') = mu M (antiFoot A b) := by
        have h := mu_frame F hMne hMC hbtM
        rwa [himg, hFR, hRbt] at h
      rw [hint, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [rfl, hmu.symm, hmu, rfl]
  have hMv : IsValid M := ⟨by omega, hMC, hMH, Or.inr hWait⟩
  -- the principal relocation
  obtain ⟨⟨f, hf, hPr⟩, hmid⟩ := std_principalReloc_spec hMv
  rw [hPr] at hmid
  have hbtI : antiFoot A b ∈ intPts M := by rw [hint]; simp
  have hb'tI : antiFoot A b' ∈ intPts M := by rw [hint]; simp
  obtain ⟨hon1, hss1⟩ := hf.2 _ hbtI
  obtain ⟨hon2, hss2⟩ := hf.2 _ hb'tI
  have hq1R : f (antiFoot A b) ∈ (intPts M).image f := Finset.mem_image_of_mem f hbtI
  have hq2R : f (antiFoot A b') ∈ (intPts M).image f := Finset.mem_image_of_mem f hb'tI
  have hTv := (std_relocation_valid hMv ⟨f, hf, rfl⟩).1
  obtain ⟨hcT, -⟩ := ft_center_radius hMne (T := extPts M ∪ (intPts M).image f)
    Finset.subset_union_left (fc_union_onSEC hf)
  have hmemT : ∀ x, x ∈ extPts M ∪ (intPts M).image f ↔
      x = a ∨ x = c ∨ x = c' ∨ x = f (antiFoot A b) ∨ x = f (antiFoot A b') := by
    intro x
    rw [hext, hint]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.image_insert,
      Finset.image_singleton, or_assoc]
  have hmid1 := hmid _ hq1R
  have hmid2 := hmid _ hq2R
  have hq1T : f (antiFoot A b) ∈ extPts M ∪ (intPts M).image f := Finset.mem_union_right _ hq1R
  have hq2T : f (antiFoot A b') ∈ extPts M ∪ (intPts M).image f := Finset.mem_union_right _ hq2R
  rw [hcM', hext] at hss1 hss2
  unfold OnSEC at hon1 hon2
  rw [hcM', hrM] at hon1 hon2
  rw [hcM'] at hcT
  have hTC := hTv.2.1
  generalize hq1d : f (antiFoot A b) = q1 at *
  generalize hq2d : f (antiFoot A b') = q2 at *
  generalize hET : extPts M ∪ (intPts M).image f = T at *
  have hq1o := hne_o hon1
  have hq2o := hne_o hon2
  -- the sectors of `q1` and `q2`
  have hsec1 := (mht_sector_iff (c := o) (e := a) (E := {a, c, c'}) (by simp) _ _).1 hss1
  have hsec2 := (mht_sector_iff (c := o) (e := a) (E := {a, c, c'}) (by simp) _ _).1 hss2
  have s1a := hsec1 a (by simp)
  have s1c := hsec1 c (by simp)
  have s2c' := hsec2 c' (by simp)
  rw [hcwa, hcwbt] at s1a
  rw [hc, hcwbt] at s1c
  rw [hc', hcwb't] at s2c'
  simp only [Set.mem_Icc, not_and_or, not_le, lt_min_iff, max_lt_iff] at s1a s1c s2c'
  have hφ1 : 0 < cw o a q1 ∧ cw o a q1 < θ := by
    constructor
    · rcases s1a with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    · rcases s1c with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  have hφ2 : 2 * Real.pi - θ < cw o a q2 ∧ cw o a q2 < 2 * Real.pi := by
    refine ⟨?_, (fc_cw_mem o a q2).2⟩
    rcases s2c' with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  obtain ⟨hφ1a, hφ1b⟩ := hφ1
  obtain ⟨hφ2a, hφ2b⟩ := hφ2
  -- clockwise angles seen from `q1` and `q2`
  have kq1a : cw o q1 a = 2 * Real.pi - cw o a q1 := hswap hφ1a
  have kq1c : cw o q1 c = θ - cw o a q1 := by
    rw [mht_cw_ge (c := o) (e := a) (p := q1) (q := c) (by linarith), hc]
  have kq1c' : cw o q1 c' = 2 * Real.pi - θ - cw o a q1 := by
    rw [mht_cw_ge (c := o) (e := a) (p := q1) (q := c') (by linarith), hc']
  have kq1q2 : cw o q1 q2 = cw o a q2 - cw o a q1 :=
    mht_cw_ge (c := o) (e := a) (p := q1) (q := q2) (by linarith)
  have kcq1 : cw o c q1 = cw o a q1 - θ + 2 * Real.pi := by
    rw [mht_cw_lt (c := o) (e := a) (p := c) (q := q1) (by linarith), hc]
  have kc'q1 : cw o c' q1 = cw o a q1 - (2 * Real.pi - θ) + 2 * Real.pi := by
    rw [mht_cw_lt (c := o) (e := a) (p := c') (q := q1) (by linarith), hc']
  have kq2a : cw o q2 a = 2 * Real.pi - cw o a q2 := hswap (by linarith)
  have kq2c : cw o q2 c = θ - cw o a q2 + 2 * Real.pi := by
    rw [mht_cw_lt (c := o) (e := a) (p := q2) (q := c) (by linarith), hc]
  have kq2c' : cw o q2 c' = 2 * Real.pi - θ - cw o a q2 + 2 * Real.pi := by
    rw [mht_cw_lt (c := o) (e := a) (p := q2) (q := c') (by linarith), hc']
  have kq2q1 : cw o q2 q1 = cw o a q1 - cw o a q2 + 2 * Real.pi :=
    mht_cw_lt (c := o) (e := a) (p := q2) (q := q1) (by linarith)
  have kcq2 : cw o c q2 = cw o a q2 - θ := by
    rw [mht_cw_ge (c := o) (e := a) (p := c) (q := q2) (by linarith), hc]
  have kc'q2 : cw o c' q2 = cw o a q2 - (2 * Real.pi - θ) := by
    rw [mht_cw_ge (c := o) (e := a) (p := c') (q := q2) (by linarith), hc']
  -- distinctness in `T`
  have hcq1 : c ≠ q1 := hneq (by rw [hc]; intro h; linarith)
  have haq1 : a ≠ q1 := hneq (by rw [hcwa]; intro h; linarith)
  have hc'q1 : c' ≠ q1 := hneq (by rw [hc']; intro h; linarith)
  have haq2 : a ≠ q2 := hneq (by rw [hcwa]; intro h; linarith)
  have hcq2 : c ≠ q2 := hneq (by rw [hc]; intro h; linarith)
  have hc'q2 : c' ≠ q2 := hneq (by rw [hc']; intro h; linarith)
  -- clockwise successors in `T`
  have hn1 : cwNext T q1 = c := by
    refine fc_next_eq hTC (Finset.mem_erase.2 ⟨hcq1, (hmemT c).2 (Or.inr (Or.inl rfl))⟩)
      (fun z hz => ?_)
    obtain ⟨hzq, hzT⟩ := Finset.mem_erase.1 hz
    rw [hcT]
    rcases (hmemT z).1 hzT with h | h | h | h | h
    · rw [h, kq1a, kq1c]; linarith
    · rw [h]
    · rw [h, kq1c', kq1c]; linarith
    · exact absurd h hzq
    · rw [h, kq1q2, kq1c]; linarith
  have hn2 : cwNext T q2 = a := by
    refine fc_next_eq hTC (Finset.mem_erase.2 ⟨haq2, (hmemT a).2 (Or.inl rfl)⟩)
      (fun z hz => ?_)
    obtain ⟨hzq, hzT⟩ := Finset.mem_erase.1 hz
    rw [hcT]
    rcases (hmemT z).1 hzT with h | h | h | h | h
    · rw [h]
    · rw [h, kq2a, kq2c]; linarith
    · rw [h, kq2a, kq2c']; linarith
    · rw [h, kq2a, kq2q1]; linarith
    · exact absurd h hzq
  have hET' : extPts M ⊆ T := by rw [← hET]; exact Finset.subset_union_left
  have hpv : ∀ q, q = q1 ∨ q = q2 → ∀ p ∈ T, cwNext T p = q → p ∈ extPts M := by
    intro q hq p hp hpn
    rw [hext]
    rcases (hmemT p).1 hp with h | h | h | h | h
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · rw [h, hn1] at hpn
      rcases hq with rfl | rfl
      · exact absurd hpn hcq1
      · exact absurd hpn hcq2
    · rw [h, hn2] at hpn
      rcases hq with rfl | rfl
      · exact absurd hpn haq1
      · exact absurd hpn haq2
  have hq1E : q1 ∉ extPts M := by
    rw [hext]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨haq1.symm, hcq1.symm, hc'q1.symm⟩
  have hq2E : q2 ∉ extPts M := by
    rw [hext]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨haq2.symm, hcq2.symm, hc'q2.symm⟩
  have hM1 := mht_mid hTv hET' hq1T hq1E hmid1 (by rw [hn1, hext]; simp) (hpv q1 (Or.inl rfl))
  have hM2 := mht_mid hTv hET' hq2T hq2E hmid2 (by rw [hn2, hext]; simp) (hpv q2 (Or.inr rfl))
  rw [hcT, hext] at hM1 hM2
  -- the midpoint conditions
  have hθ1' : cw o a q1 = θ / 2 := by
    obtain ⟨u, hu, w, hw, hum, hwm, huw⟩ := hM1
    have hu1 := hum c (by simp)
    have hw1 := hwm a (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with h | h | h <;> rw [h] at hu1 huw <;>
      rcases hw with h' | h' | h' <;> rw [h'] at hw1 huw <;>
      simp only [kq1a, kq1c, kq1c', kcq1, kc'q1] at hu1 hw1 huw <;> linarith
  have hθ2' : cw o a q2 = 2 * Real.pi - θ / 2 := by
    obtain ⟨u, hu, w, hw, hum, hwm, huw⟩ := hM2
    have hu1 := hum a (by simp)
    have hw1 := hwm c' (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with h | h | h <;> rw [h] at hu1 huw <;>
      rcases hw with h' | h' | h' <;> rw [h'] at hw1 huw <;>
      simp only [kq2a, kq2c, kq2c', kcq2, kc'q2] at hu1 hw1 huw <;> linarith
  have hRq : reflect o v q1 = q2 :=
    hpt (by rw [hdR, hon1, hon2]) (by rw [hcwR q1 hq1o, kq1a, hθ1', hθ2'])
  refine ⟨hcM', hrM, hext, q1, ?_, hθ1', ?_, ?_⟩
  · unfold OnSEC; rw [ho]; exact hon1
  · rw [hRq, hθ2']
  · rw [hPr, hint, Finset.image_insert, Finset.image_singleton, hq1d, hq2d, hRq]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
