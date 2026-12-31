module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymLockedTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Five robots in ASYNC, locked symmetric case: the consecutive analogous pair c, c' is not satisfied

Part of `five_link_sym_locked_guard` (hub #1322). Source: Flocchini2017Uniform, proof of
Theorem 5.4.3, pp. 73-75, with §4.1-4.2.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric locked case (pp. 74-75) | `fsl_T_unsat` | PROVED |
| helper: the reflection is an involution | `ucf_reflect_reflect` (in `Shared/Helpers05`) | PROVED |
| helper: the reflection keeps the distance to the centre | `fslu_reflect_dist` | PROVED |

Proof. `T` lies on `SEC(T)` and is symmetric in the axis `v`, so `mu T` is invariant under the
reflection (`mu_frame`), and `c, c'` and `p, p'` have equal angle sequences. `T` is Bi-aperiodic,
so every analogy class has at most two points (`lcl_bi_axis`); hence the classes are `{a}`,
`{p, p'}`, `{c, c'}`. `p, p'` are not consecutive (`cwNext p = c`, `cwNext p' = a`), so a
consecutive analogous pair is `c, c'`. The foot of a point on `SEC` is itself, and the targets
of `c, c'` are at `4π/5`, `6π/5` from `a` (`fsl_axis_targets`, with `b = p`, `β = θ/2`); as
`θ ≠ 4π/5`, neither `c` nor `c'` is satisfied.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The reflection in a line through `o` keeps the distance to `o`. -/
theorem fslu_reflect_dist (o v x : P) (hv : dot v v ≠ 0) :
    dist (reflect o v x) o = dist x o := by
  set k := 2 * dot (x - o) v / dot v v with hk
  have h1 : reflect o v x - o = k • v - (x - o) := by unfold reflect; rw [← hk]; abel
  have e : dot (k • v - (x - o)) (k • v - (x - o)) =
      k * (k * dot v v - 2 * dot (x - o) v) + dot (x - o) (x - o) := by
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hk2 : k * dot v v = 2 * dot (x - o) v := by rw [hk]; field_simp
  have hsq : dist (reflect o v x) o ^ 2 = dist x o ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mlg_norm_sq, mlg_norm_sq, h1, e, hk2, sub_self, mul_zero,
      zero_add]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq

/-- Five robots in ASYNC, locked symmetric case (Flocchini2017Uniform, proof of Thm 5.4.3, pp. 74-75).

Hypotheses: `T = {a, p, c, c', p'}` has five distinct points on one circle of centre `o` and radius `r`, where `c' = reflect o v c` and `p' = reflect o v p` are the reflections in the axis through `o` with direction `v ≠ 0`, and `a` lies on that axis. Measured clockwise from `a` about `o`, `p`, `c`, `c'`, `p'` are at angles `θ/2`, `θ`, `2π - θ`, `2π - θ/2`, with `π/2 < θ < π` and `θ ≠ 4π/5`. `T` is valid, has centre `o` and radius `r` (so every point is on `SEC(T)`), and is Bi-aperiodic.

Result: whenever `x, y ∈ T` are consecutive and have the same view `mu T x = mu T y` (an analogous consecutive pair), neither `x` nor `y` is `Satisfied`. The proof shows the only such pair is `c, c'`, whose targets are at `4π/5` and `6π/5` from `a`, not at `θ` and `2π - θ`. -/
theorem fsl_T_unsat {o v a p c : P} {r θ : ℝ} (hr : 0 < r) (hv : v ≠ 0)
    (hao : dist a o = r) (hpo : dist p o = r) (hco : dist c o = r)
    (ha : reflect o v a = a) (hp : cw o a p = θ / 2) (hc : cw o a c = θ)
    (hc' : cw o a (reflect o v c) = 2 * Real.pi - θ)
    (hp' : cw o a (reflect o v p) = 2 * Real.pi - θ / 2)
    (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi) (hθ3 : θ ≠ 4 * Real.pi / 5)
    {T : Finset P} (hT : T = {a, p, c, reflect o v c, reflect o v p})
    (hcard : T.card = 5) (hval : IsValid T) (hcen : center T = o) (hrad : radius T = r)
    (hbi : IsBiAperiodic T) :
    ∀ x ∈ T, ∀ y ∈ T, Consecutive T x y → mu T x = mu T y →
      ¬ Satisfied T x ∧ ¬ Satisfied T y := by
  have hpi := Real.pi_pos
  have hs : dot v v ≠ 0 := by
    intro h
    apply hv
    simp only [dot] at h
    have h0 : v.ofLp 0 = 0 := by nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    have h1 : v.ofLp 1 = 0 := by nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    exact mlg_pt_ext (by rw [h0]; rfl) (by rw [h1]; rfl)
  have haT : a ∈ T := by rw [hT]; simp
  have hpT : p ∈ T := by rw [hT]; simp
  have hcT : c ∈ T := by rw [hT]; simp
  have hc'T : reflect o v c ∈ T := by rw [hT]; simp
  have hp'T : reflect o v p ∈ T := by rw [hT]; simp
  have hmem : ∀ z ∈ T, z = a ∨ z = p ∨ z = c ∨ z = reflect o v c ∨ z = reflect o v p := by
    intro z hz
    rw [hT] at hz
    simpa using hz
  have hon : ∀ z ∈ T, OnSEC T z := by
    intro z hz
    unfold OnSEC
    rw [hcen, hrad]
    rcases hmem z hz with h | h | h | h | h <;> rw [h]
    exacts [hao, hpo, hco, (fslu_reflect_dist o v c hs).trans hco,
      (fslu_reflect_dist o v p hs).trans hpo]
  have hRT : T.image (reflect o v) = T := by
    rw [hT]
    simp only [Finset.image_insert, Finset.image_singleton, ha, ucf_reflect_reflect o v _ hs]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hne : T.Nonempty := ⟨a, haT⟩
  have hmuR : ∀ z ∈ T, mu T (reflect o v z) = mu T z := by
    intro z hz
    have hFT : T.image (mlgFrame o (mlgRef v v) (mlgRef_orth hs rfl)).toLocal = T :=
      (Finset.image_congr (fun w _ => mlgRef_reflect hs w)).trans hRT
    have h := mu_frame (mlgFrame o (mlgRef v v) (mlgRef_orth hs rfl)) hne hval.2.1 hz
    rwa [hFT, mlgRef_reflect hs] at h
  subst hcen hrad
  have hC : ¬ IsCoRadial T := hval.2.1
  obtain ⟨w, -, hcl⟩ := lcl_bi_axis hval hon hbi
  have htriple : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      mu T x = mu T y → mu T x = mu T z → False := by
    intro x hx y hy z hz hxy hxz hyz h1 h2
    have hsub : ({x, y, z} : Finset P) ⊆ analogyClass T x := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [analogyClass, Finset.mem_filter]
      rcases hu with h | h | h <;> rw [h]
      exacts [⟨hx, rfl⟩, ⟨hy, h1.symm⟩, ⟨hz, h2.symm⟩]
    have h3 : ({x, y, z} : Finset P).card = 3 := Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have h4 := Finset.card_le_card hsub
    rw [hcl x hx, h3] at h4
    have := Finset.card_le_two (a := x) (b := reflect (center T) w x)
    omega
  have ha0 : cw (center T) a a = 0 := fc_cw_self _ _
  have hd : ∀ z1 z2 : P, cw (center T) a z1 < cw (center T) a z2 → z1 ≠ z2 := by
    intro z1 z2 h e
    rw [e] at h
    exact lt_irrefl _ h
  have dap : a ≠ p := hd _ _ (by rw [ha0, hp]; linarith)
  have dac : a ≠ c := hd _ _ (by rw [ha0, hc]; linarith)
  have dac' : a ≠ reflect (center T) v c := hd _ _ (by rw [ha0, hc']; linarith)
  have dap' : a ≠ reflect (center T) v p := hd _ _ (by rw [ha0, hp']; linarith)
  have dpc : p ≠ c := hd _ _ (by rw [hp, hc]; linarith)
  have dpc' : p ≠ reflect (center T) v c := hd _ _ (by rw [hp, hc']; linarith)
  have dpp' : p ≠ reflect (center T) v p := hd _ _ (by rw [hp, hp']; linarith)
  have dcc' : c ≠ reflect (center T) v c := hd _ _ (by rw [hc, hc']; linarith)
  have dcp' : c ≠ reflect (center T) v p := hd _ _ (by rw [hc, hp']; linarith)
  have dc'p' : reflect (center T) v c ≠ reflect (center T) v p :=
    hd _ _ (by rw [hc', hp']; linarith)
  have hmc := hmuR c hcT
  have hmp := hmuR p hpT
  have hap : mu T a ≠ mu T p := fun h =>
    htriple a haT p hpT _ hp'T dap dap' dpp' h (h.trans hmp.symm)
  have hap' : mu T a ≠ mu T (reflect (center T) v p) := fun h =>
    htriple a haT _ hp'T p hpT dap' dap dpp'.symm h (h.trans hmp)
  have hac : mu T a ≠ mu T c := fun h =>
    htriple a haT c hcT _ hc'T dac dac' dcc' h (h.trans hmc.symm)
  have hac' : mu T a ≠ mu T (reflect (center T) v c) := fun h =>
    htriple a haT _ hc'T c hcT dac' dac dcc'.symm h (h.trans hmc)
  have hpc : mu T p ≠ mu T c := fun h =>
    htriple p hpT c hcT _ hc'T dpc dpc' dcc' h (h.trans hmc.symm)
  have hpc' : mu T p ≠ mu T (reflect (center T) v c) := fun h =>
    htriple p hpT _ hc'T c hcT dpc' dpc dcc'.symm h (h.trans hmc)
  have hp'c : mu T (reflect (center T) v p) ≠ mu T c := fun h =>
    htriple _ hp'T c hcT _ hc'T dcp'.symm dc'p'.symm dcc' h (h.trans hmc.symm)
  have hp'c' : mu T (reflect (center T) v p) ≠ mu T (reflect (center T) v c) := fun h =>
    htriple _ hp'T _ hc'T c hcT dc'p'.symm dcp'.symm dcc'.symm h (h.trans hmc)
  -- the clockwise successors needed
  have n2 : cwNext T p = c := by
    refine fslt_next hC (e := a) hpT hcT (by rw [hp, hc]; linarith) (fun z hz hlt => ?_)
    rcases hmem z hz with h | h | h | h | h <;> rw [h] at hlt ⊢ <;>
      simp only [ha0, hp, hc, hc', hp'] at hlt ⊢ <;> linarith
  have hcwp' : ∀ z ∈ T, z ≠ reflect (center T) v p →
      cw (center T) (reflect (center T) v p) z = cw (center T) a z - (2 * Real.pi - θ / 2) +
        2 * Real.pi := by
    intro z hz hzp
    have hlt : cw (center T) a z < cw (center T) a (reflect (center T) v p) := by
      rcases hmem z hz with h | h | h | h | h <;>
        first
        | exact absurd h hzp
        | (rw [h]; simp only [ha0, hp, hc, hc', hp']; linarith)
    rw [mht_cw_lt hlt, hp']
  have n5 : cwNext T (reflect (center T) v p) = a := by
    refine fc_next_eq hC (Finset.mem_erase.2 ⟨dap', haT⟩) (fun z hz => ?_)
    obtain ⟨hzp, hzT⟩ := Finset.mem_erase.1 hz
    rw [hcwp' a haT dap', hcwp' z hzT hzp, ha0]
    linarith [(fc_cw_mem (center T) a z).1]
  have hpp : ¬ Consecutive T p (reflect (center T) v p) := by
    rintro ⟨-, h | h⟩
    · rw [n2] at h; exact dcp' h
    · rw [n5] at h; exact dap h
  have hpp2 : ¬ Consecutive T (reflect (center T) v p) p := by
    rintro ⟨-, h | h⟩
    · rw [n5] at h; exact dap h
    · rw [n2] at h; exact dcp' h
  -- the targets of `c` and `c'`
  obtain ⟨-, -, -, htc, htc', -⟩ :=
    fsl_axis_targets hcard hval hon ⟨hv, hRT⟩ hT ha hp hc hc' hp' (by linarith) (by linarith)
      hθ1 hθ2
  have hfoot : ∀ z ∈ T, foot T z = z := by
    intro z hz
    unfold foot
    rw [show dist z (center T) = radius T from hon z hz, div_self hr.ne', one_smul]
    abel
  have hnc : ¬ Satisfied T c := by
    intro h
    unfold Satisfied at h
    rw [hfoot c hcT] at h
    rw [← h, hc] at htc
    exact hθ3 htc
  have hnc' : ¬ Satisfied T (reflect (center T) v c) := by
    intro h
    unfold Satisfied at h
    rw [hfoot _ hc'T] at h
    rw [← h, hc'] at htc'
    exact hθ3 (by linarith)
  -- the analogy classes
  have hclc : ∀ z ∈ T, mu T z = mu T c → z = c ∨ z = reflect (center T) v c := by
    intro z hz h
    by_contra hn
    push Not at hn
    exact htriple c hcT z hz _ hc'T hn.1.symm dcc' hn.2 h.symm hmc.symm
  have hclp : ∀ z ∈ T, mu T z = mu T p → z = p ∨ z = reflect (center T) v p := by
    intro z hz h
    by_contra hn
    push Not at hn
    exact htriple p hpT z hz _ hp'T hn.1.symm dpp' hn.2 h.symm hmp.symm
  have hcla : ∀ z ∈ T, mu T z = mu T a → z = a := by
    intro z hz h
    rcases hmem z hz with e | e | e | e | e
    · exact e
    · rw [e] at h; rcases hclp a haT h.symm with e' | e'
      · exact absurd e' dap
      · exact absurd e' dap'
    · rw [e] at h; rcases hclc a haT h.symm with e' | e'
      · exact absurd e' dac
      · exact absurd e' dac'
    · rw [e, hmc] at h; rcases hclc a haT h.symm with e' | e'
      · exact absurd e' dac
      · exact absurd e' dac'
    · rw [e, hmp] at h; rcases hclp a haT h.symm with e' | e'
      · exact absurd e' dap
      · exact absurd e' dap'
  intro x hx y hy hcons hmu
  rcases hmem x hx with h1 | h1 | h1 | h1 | h1 <;> rw [h1] at hcons hmu ⊢
  · exact absurd (hcla y hy hmu.symm).symm hcons.1
  · rcases hclp y hy hmu.symm with h2 | h2 <;> rw [h2] at hcons
    · exact absurd rfl hcons.1
    · exact absurd hcons hpp
  · rcases hclc y hy hmu.symm with h2 | h2 <;> rw [h2] at hcons ⊢
    · exact absurd rfl hcons.1
    · exact ⟨hnc, hnc'⟩
  · rw [hmc] at hmu
    rcases hclc y hy hmu.symm with h2 | h2 <;> rw [h2] at hcons ⊢
    · exact ⟨hnc', hnc⟩
    · exact absurd rfl hcons.1
  · rw [hmp] at hmu
    rcases hclp y hy hmu.symm with h2 | h2 <;> rw [h2] at hcons
    · exact absurd hcons hpp2
    · exact absurd rfl hcons.1

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
