module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Shared.ExtIffOf
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Step
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Invariant
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Eligible
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.TargetSafe
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.CornerPersist
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.NoLanding
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Spread
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Normals
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.KeepTarget

@[expose] public section

/-!
# hullProg (hub task #1844, stage 2, piece of #1931): after the extreme set is stable, eventually no robot moves

Status: PROVED, using the pieces `NoLanding.no_landing` (#1936), `Spread.spread_round`,
`Spread.eventually_small` (#1937), `Normals.normals_gap` (#1938) and `KeepTarget.keep_target`
(#1939), all proved (reviewed ok, coordinator acceptance pending). New program (#1844), no paper attribution and no row
credit (coordinator ruling 28 Nov 2026).

**Proof (hub task #1933).** After `T0` every move is an R3 move towards a target, stopping short of
it (`no_landing`) after at least `1` (`mover_data`). The potential is the spread
`Φ = Σ ‖p_i - p_j‖²` over the robots that are not extreme: it never decreases and is bounded
(`spread_round`, `eventually_small`), so from some round `T2` any two such robots move almost alike.
A move is along a unit normal of a line through two corners, a finite family (`normals_gap`), so in
every moving round after `T2` all non-extreme robots move, in one direction, from one level
(`pair_dir`, `TargetSafe.toward_nonpos`); comparing two consecutive moving rounds in the plane
(`cross`, `CornerPersist.lagrange`) such a round is a rigid translation. A rigid or idle round keeps
the target edge of a robot (`keep_target`), so its distance to its target drops by at least `1`
between moving rounds and never rises: moving rounds cannot recur forever. (The sum of the distances
to the hull boundary is not monotone; the spread is.)

| source | Lean name | status |
|---|---|---|
| after `T0`, eventually no robot moves (new program, #1844) | `quiet` | PROVED (via #1936-#1939) |
| a move after `T0` is an R3 move of length `≥ 1` short of its target | `mover_data` | PROVED (via #1936) |
| `Ext` colours persist; a move is along a corner-line normal | `col_ext`, `dir_mem` | PROVED |
| two almost equal moves are parallel; consecutive moving rounds are rigid | `pair_dir`, `cross` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Quiet

open MobilityMatters MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- Equal extreme sets give the same extreme robots. -/
theorem ext_iff_of {k : ℕ} {c c0 : Config k} (h : extSet c = extSet c0) (i : Fin k) :
    ExtIn c i ↔ ExtIn c0 i := by
  classical
  exact MobilityMatters.Survey.MutualVisibility.Shared.iff_of_filter_eq _ _ h i

/-- **An `Ext` robot stays `Ext`** (R1 on an extreme robot, `view_ext`). -/
theorem col_ext {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start)
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (he : RunAdmitted inst e) (t : ℕ) (j : Fin k) (hj : col e t j = cExt) :
    col e (t + 1) j = cExt := by
  have hI := inv_of_stmts Invariant.round_inv Step.step_stmt hk hinj e he t
  have hv : IsExt (pos e t j) (pts (gview (pos e t) (col e t) j)) :=
    (ViewExt.view_ext k (pos e t) hI.1 (col e t) j).2 (hI.2 j hj)
  have h := (Step.step_stmt k inst hk e he).2 t hI.1 j
  by_cases hs : j ∈ e.sched t
  · obtain ⟨D, θ, hA, -⟩ := h.2 hs
    rcases hA with h1 | h1 | h1 | h1
    · exact (Prod.mk.inj h1.2).1
    · exact absurd hv h1.1
    · exact absurd hv h1.1
    · exact absurd hv h1.1
  · rw [(h.1 hs).2]
    exact hj

/-- **A move after `T0`** is an R3 move towards a target `f` that stops short of it, by at
least `1`. -/
theorem mover_data {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start)
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (he : RunAdmitted inst e) (T0 : ℕ)
    (hT0 : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) ∧
      ∀ i, (∃ a b n, Bdry (pos e t i) (pts (gview (pos e t) (col e t) i)) a b n) →
        pos e (t + 1) i = pos e t i)
    (t : ℕ) (ht : T0 ≤ t) (i : Fin k) (hmv : pos e (t + 1) i ≠ pos e t i) :
    ∃ (f : P) (θ : ℝ), Target (pos e t i) (gview (pos e t) (col e t) i) f ∧ 0 < θ ∧ θ < 1 ∧
      pos e (t + 1) i - pos e t i = θ • (f - pos e t i) ∧
      1 ≤ ‖pos e (t + 1) i - pos e t i‖ := by
  have hI := inv_of_stmts Invariant.round_inv Step.step_stmt hk hinj e he t
  have h := (Step.step_stmt k inst hk e he).2 t hI.1 i
  by_cases hs : i ∈ e.sched t
  · obtain ⟨D, θ, hA, hθ0, hθ1, hpos, hland⟩ := h.2 hs
    have hT : Target (pos e t i) (gview (pos e t) (col e t) i) D := by
      rcases hA with h1 | h1 | h1 | h1
      · exfalso
        apply hmv
        rw [hpos, (Prod.mk.inj h1.2).2, sub_self, smul_zero, add_zero]
      · exfalso
        obtain ⟨-, a, b, n, hb, -⟩ := h1
        exact hmv ((hT0 t ht).2 i ⟨a, b, n, hb⟩)
      · exact h1.2.2.1
      · exfalso
        apply hmv
        rw [hpos, (Prod.mk.inj h1.2.2.2).2, sub_self, smul_zero, add_zero]
    have hnl := NoLanding.no_landing hk hinj e he T0 hT0 t ht i D hT
    have hθ : θ < 1 := by
      rcases hθ1.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        apply hnl
        rw [hpos, h1, one_smul, add_sub_cancel]
    refine ⟨D, θ, hT, hθ0, hθ, by rw [hpos, add_sub_cancel_left], ?_⟩
    rcases hland with h1 | h1
    · exact absurd h1 hnl
    · rw [dist_eq_norm, norm_sub_rev] at h1
      exact h1
  · exact absurd (h.1 hs).1 hmv

/-- **A move is along a normal of a line through two corners** of round `T0`. -/
theorem dir_mem {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start)
    (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst)
    (he : RunAdmitted inst e) (T0 : ℕ)
    (hX : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0))
    (t : ℕ) (ht : T0 ≤ t) (i : Fin k) {f : P} {θ : ℝ}
    (hT : Target (pos e t i) (gview (pos e t) (col e t) i) f) :
    ∃ c ∈ Finset.univ.image (pos e T0), ∃ d ∈ Finset.univ.image (pos e T0), c ≠ d ∧
      inner ℝ (θ • (f - pos e t i)) (d - c) = 0 := by
  have hI := inv_of_stmts Invariant.round_inv Step.step_stmt hk hinj e he t
  obtain ⟨c0, d0, hC, hf, -⟩ := hT
  have hfix : ∀ x, (x, cExt) ∈ gview (pos e t) (col e t) i →
      x ∈ Finset.univ.image (pos e T0) := by
    intro x hx
    obtain ⟨a, ha⟩ := Eligible.of_mem_gview hx
    obtain ⟨hxa, hca⟩ := Prod.mk.inj ha
    have hE : ExtIn (pos e t) a := hI.2 a hca.symm
    have hE0 : ExtIn (pos e T0) a := (ext_iff_of (hX t ht) a).1 hE
    have hst := (ext_stays Invariant.round_inv Step.step_stmt hk hinj e he hE0 (t - T0)).1
    rw [Nat.add_sub_cancel' ht] at hst
    rw [hxa, hst]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨c0, hfix _ hC.1, d0, hfix _ hC.2.1, hC.2.2.1, ?_⟩
  rw [real_inner_smul_left, hf, Eligible.foot_perp hC.2.2.1, mul_zero]

/-- The normalised vector of a nonzero vector has norm one. -/
theorem norm_unit {a : P} (ha : a ≠ 0) : ‖‖a‖⁻¹ • a‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]

/-- **Two moves of one round with almost equal displacements are parallel**: unless their
directions are (nearly) the same, the difference of the displacements is at least `κ`. -/
theorem pair_dir {a b : P} {κ ε : ℝ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) (hab : ‖b - a‖ ^ 2 < ε)
    (hε1 : ε ≤ 1) (hεκ : ε ≤ κ)
    (hgap : inner ℝ (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) ^ 2 < 1 →
      κ ≤ 1 - inner ℝ (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) ^ 2) :
    ∃ lam : ℝ, 0 < lam ∧ b = lam • a := by
  have hA : 0 < ‖a‖ := lt_of_lt_of_le one_pos ha
  have hB : 0 < ‖b‖ := lt_of_lt_of_le one_pos hb
  have hc : inner ℝ (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) = ‖a‖⁻¹ * ‖b‖⁻¹ * inner ℝ a b := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hc] at hgap
  have hcs : |inner ℝ a b| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
  have hnorm : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * inner ℝ a b + ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  generalize hg : inner ℝ a b = g at hgap hcs hnorm
  generalize hAd : ‖a‖ = A at hA ha hgap hcs hnorm
  generalize hBd : ‖b‖ = B at hB hb hgap hcs hnorm
  have hAB : 0 < A * B := mul_pos hA hB
  have hgc : g = (A⁻¹ * B⁻¹ * g) * (A * B) := by field_simp
  generalize hcd : A⁻¹ * B⁻¹ * g = c at hgap hgc
  rw [hgc] at hcs hnorm
  have hcabs : |c| ≤ 1 := by
    rw [abs_mul, abs_of_pos hAB] at hcs
    nlinarith
  have hc2 : c ^ 2 ≤ 1 := by
    have := sq_abs c
    nlinarith [abs_nonneg c]
  have h11 := abs_le.1 hcabs
  have hAB1 : 1 ≤ A * B := by nlinarith
  rw [hnorm] at hab
  by_cases hlt : c ^ 2 < 1
  · exfalso
    have hk := hgap hlt
    nlinarith [sq_nonneg (A - B), mul_nonneg (sub_nonneg.2 h11.2) (sub_nonneg.2 hAB1),
      sq_nonneg (1 - c)]
  · have hc1 : c ^ 2 = 1 := le_antisymm hc2 (not_lt.1 hlt)
    have hcpm : c = 1 ∨ c = -1 := by
      have : (c - 1) * (c + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases hcpm with h1 | h1
    · refine ⟨A⁻¹ * B, mul_pos (inv_pos.2 hA) hB, ?_⟩
      have h0 : ‖B • a - A • b‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hA, abs_of_pos hB, hg, hAd, hBd, hgc, h1]
        ring
      have h2 : B • a - A • b = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
        exact norm_eq_zero.1 this
      have h3 : A • b = B • a := (sub_eq_zero.1 h2).symm
      calc b = A⁻¹ • (A • b) := by rw [smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
        _ = (A⁻¹ * B) • a := by rw [h3, smul_smul]
    · exfalso
      rw [h1] at hab
      nlinarith

/-- **Two consecutive moving rounds**: with `v ⊥ a` and `v + d a ⊥ b`, and the directions of `a`
and `b` normals of the finite family, `d = 0` unless `‖d a‖²` is at least `δ κ`. -/
theorem cross {a b v : P} {d κ δ ε : ℝ} (hκ : 0 ≤ κ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hva : inner ℝ v a = 0) (hvb : inner ℝ (v + d • a) b = 0) (hv : δ ≤ ‖v‖ ^ 2)
    (hsm : ‖d • a‖ ^ 2 < ε) (hεδκ : ε ≤ δ * κ)
    (hgap : inner ℝ (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) ^ 2 < 1 →
      κ ≤ 1 - inner ℝ (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) ^ 2) : d = 0 := by
  have hA : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hB : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hu := norm_unit ha
  have hu2 := norm_unit hb
  have hvu : inner ℝ v (‖a‖⁻¹ • a) = 0 := by rw [real_inner_smul_right, hva, mul_zero]
  have hlag := CornerPersist.lagrange hvu hu hu2
  generalize hcd : inner ℝ (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) = c at hgap hlag
  have hcabs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm (‖a‖⁻¹ • a) (‖b‖⁻¹ • b)
    rw [hu, hu2, hcd] at this
    linarith
  have hc2 : c ^ 2 ≤ 1 := by
    have := sq_abs c
    nlinarith [abs_nonneg c]
  -- ⟪v, u2⟫ = - d ‖a‖ c
  have hvu2 : inner ℝ v (‖b‖⁻¹ • b) = -(d * ‖a‖ * c) := by
    have h1 : inner ℝ (v + d • a) (‖b‖⁻¹ • b) = 0 := by
      rw [real_inner_smul_right, hvb, mul_zero]
    have h2 : d • a = (d * ‖a‖) • (‖a‖⁻¹ • a) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hA.ne', mul_one]
    rw [inner_add_left, h2, real_inner_smul_left, hcd] at h1
    linarith
  rw [hvu2] at hlag
  have hda : ‖d • a‖ ^ 2 = d ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hda] at hsm
  have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  rw [hvv] at hlag
  by_cases hlt : c ^ 2 < 1
  · exfalso
    have hk := hgap hlt
    have h1 : δ * κ ≤ ‖v‖ ^ 2 * (1 - c ^ 2) := by
      exact mul_le_mul hv hk hκ (by positivity)
    have h2 : (d * ‖a‖ * c) ^ 2 ≤ d ^ 2 * ‖a‖ ^ 2 := by
      have : (d * ‖a‖ * c) ^ 2 = d ^ 2 * ‖a‖ ^ 2 * c ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (d * ‖a‖)]
    have h3 : (-(d * ‖a‖ * c)) ^ 2 = (d * ‖a‖ * c) ^ 2 := by ring
    linarith
  · have hc1 : c ^ 2 = 1 := le_antisymm hc2 (not_lt.1 hlt)
    -- u2 = c • u
    have hpar : ‖b‖⁻¹ • b = c • (‖a‖⁻¹ • a) := by
      have h0 : ‖‖b‖⁻¹ • b - c • (‖a‖⁻¹ • a)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu2, norm_smul, hu, real_inner_smul_right,
          real_inner_comm (‖a‖⁻¹ • a) (‖b‖⁻¹ • b), hcd, Real.norm_eq_abs, mul_one, sq_abs]
        nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    have h1 : inner ℝ v (‖b‖⁻¹ • b) = 0 := by
      rw [hpar, real_inner_smul_right, hvu, mul_zero]
    rw [hvu2] at h1
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at hc1
      norm_num at hc1
    have : d * ‖a‖ * c = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact h'
      · exact absurd h' hA.ne'
    · exact absurd h hc0

/-- **The potential lemma**: once the extreme set is constant and no boundary robot moves (from
`T0` on), there is a round `T ≥ T0` from which no robot moves. -/
theorem quiet {k : ℕ} {inst : PlaneInstance k} (hk : 2 ≤ k)
    (hinj : Function.Injective inst.start) (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst) (he : RunAdmitted inst e) (T0 : ℕ)
    (hT0 : ∀ t, T0 ≤ t → extSet (pos e t) = extSet (pos e T0) ∧
      ∀ i, (∃ a b n, Bdry (pos e t i) (pts (gview (pos e t) (col e t) i)) a b n) →
        pos e (t + 1) i = pos e t i) :
    ∃ T : ℕ, T0 ≤ T ∧ ∀ t, T ≤ t → ∀ i, pos e (t + 1) i = pos e t i := by
  classical
  have hR := Invariant.round_inv
  have hS := Step.step_stmt
  have hinv := inv_of_stmts hR hS hk hinj e he
  have hX : ∀ t, T0 ≤ t → ∀ i, ExtIn (pos e t) i ↔ ExtIn (pos e T0) i :=
    fun t ht i => ext_iff_of (hT0 t ht).1 i
  have hfixE : ∀ t i, ExtIn (pos e t) i → pos e (t + 1) i = pos e t i :=
    fun t i h => (ext_stays hR hS hk hinj e he h 1).1
  have hmvI : ∀ t, T0 ≤ t → ∀ i, pos e (t + 1) i ≠ pos e t i → ¬ ExtIn (pos e T0) i :=
    fun t ht i hmv hE => hmv (hfixE t i ((hX t ht i).2 hE))
  by_contra hcon
  have hmoving : ∀ T, ∃ t, T ≤ t ∧ ∃ i, pos e (t + 1) i ≠ pos e t i := by
    intro T
    by_contra hno
    push Not at hno
    exact hcon ⟨max T T0, le_max_right _ _, fun t ht i => hno t (le_trans (le_max_left _ _) ht) i⟩
  -- the constants: the angle gap, the least distance, the threshold
  obtain ⟨κ, hκ, hκle⟩ := Normals.normals_gap (Finset.univ.image (pos e T0))
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin k, i ≠ j →
      δ ≤ ‖pos e T0 i - pos e T0 j‖ ^ 2 := by
    by_cases hs : (Finset.univ.filter (fun x : Fin k × Fin k => x.1 ≠ x.2)).Nonempty
    · obtain ⟨x, hx, hmin⟩ := (Finset.univ.filter (fun x : Fin k × Fin k => x.1 ≠ x.2)).exists_min_image
        (fun x => ‖pos e T0 x.1 - pos e T0 x.2‖ ^ 2) hs
      have hx' := (Finset.mem_filter.1 hx).2
      have hne : pos e T0 x.1 - pos e T0 x.2 ≠ 0 :=
        sub_ne_zero.2 (fun h => hx' ((hinv T0).1 h))
      exact ⟨_, pow_pos (norm_pos_iff.2 hne) 2, fun i j hij =>
        hmin (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)⟩
    · exact ⟨1, one_pos, fun i j hij =>
        absurd ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩ hs⟩
  have hmono : ∀ t, T0 ≤ t → ∀ i j, ¬ ExtIn (pos e T0) i → ¬ ExtIn (pos e T0) j →
      ‖pos e T0 i - pos e T0 j‖ ^ 2 ≤ ‖pos e t i - pos e t j‖ ^ 2 := by
    intro t ht i j hi hj
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have h := Spread.spread_round hk hinj e he T0 hT0 t ht i j
        (fun h => hi ((hX t ht i).1 h)) (fun h => hj ((hX t ht j).1 h))
      nlinarith [sq_nonneg ‖(pos e (t + 1) i - pos e t i) - (pos e (t + 1) j - pos e t j)‖]
  obtain ⟨ε, hε, hε1, hεκ, hεδκ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ κ ∧ ε ≤ δ * κ :=
    ⟨min 1 (min κ (δ * κ)), lt_min one_pos (lt_min hκ (mul_pos hδ hκ)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨T2, hT2, hsmall⟩ := Spread.eventually_small hk hinj e he T0 hT0 ε hε
  -- a mover's direction is one of the finitely many normals
  have hdir : ∀ t, T0 ≤ t → ∀ i, pos e (t + 1) i ≠ pos e t i →
      1 ≤ ‖pos e (t + 1) i - pos e t i‖ ∧
      ‖‖pos e (t + 1) i - pos e t i‖⁻¹ • (pos e (t + 1) i - pos e t i)‖ = 1 ∧
      ∃ c ∈ Finset.univ.image (pos e T0), ∃ d ∈ Finset.univ.image (pos e T0), c ≠ d ∧
        inner ℝ (‖pos e (t + 1) i - pos e t i‖⁻¹ • (pos e (t + 1) i - pos e t i)) (d - c) = 0 := by
    intro t ht i hmv
    obtain ⟨f, θ, hT, -, -, hΔ, hn⟩ := mover_data hk hinj e he T0 hT0 t ht i hmv
    have hne : pos e (t + 1) i - pos e t i ≠ 0 := sub_ne_zero.2 hmv
    obtain ⟨c, hc, d, hd, hcd, hin⟩ :=
      dir_mem hk hinj e he T0 (fun t ht => (hT0 t ht).1) t ht i (θ := θ) hT
    refine ⟨hn, norm_unit hne, c, hc, d, hd, hcd, ?_⟩
    rw [real_inner_smul_left, hΔ, hin, mul_zero]
  have hgapOf : ∀ t, T0 ≤ t → ∀ i, pos e (t + 1) i ≠ pos e t i → ∀ t', T0 ≤ t' → ∀ i',
      pos e (t' + 1) i' ≠ pos e t' i' →
      inner ℝ (‖pos e (t + 1) i - pos e t i‖⁻¹ • (pos e (t + 1) i - pos e t i))
          (‖pos e (t' + 1) i' - pos e t' i'‖⁻¹ • (pos e (t' + 1) i' - pos e t' i')) ^ 2 < 1 →
        κ ≤ 1 - inner ℝ (‖pos e (t + 1) i - pos e t i‖⁻¹ • (pos e (t + 1) i - pos e t i))
          (‖pos e (t' + 1) i' - pos e t' i'‖⁻¹ • (pos e (t' + 1) i' - pos e t' i')) ^ 2 := by
    intro t ht i hm t' ht' i' hm'
    obtain ⟨-, hu, hN⟩ := hdir t ht i hm
    obtain ⟨-, hu', hN'⟩ := hdir t' ht' i' hm'
    exact hκle _ _ hu hu' hN hN'
  -- in a moving round after `T2` all interior robots move alike, at one level
  have hround : ∀ t, T2 ≤ t → ∀ i, pos e (t + 1) i ≠ pos e t i → ∀ j, ¬ ExtIn (pos e T0) j →
      pos e (t + 1) j ≠ pos e t j ∧ ∃ lam : ℝ, 0 < lam ∧
        pos e (t + 1) j - pos e t j = lam • (pos e (t + 1) i - pos e t i) ∧
        inner ℝ (pos e t j - pos e t i) (pos e (t + 1) i - pos e t i) = 0 := by
    intro t ht i hmi j hj
    have ht0 : T0 ≤ t := hT2.trans ht
    have hi := hmvI t ht0 i hmi
    by_cases hji : j = i
    · subst hji
      exact ⟨hmi, 1, one_pos, (one_smul _ _).symm, by rw [sub_self, inner_zero_left]⟩
    obtain ⟨f, θ, hT, hθ0, -, hΔ, hn⟩ := mover_data hk hinj e he T0 hT0 t ht0 i hmi
    have hsm := hsmall t ht j i hj hi
    have hmj : pos e (t + 1) j ≠ pos e t j := by
      intro h0
      rw [h0, sub_self, zero_sub, norm_neg] at hsm
      nlinarith
    obtain ⟨f', θ', hT', hθ0', -, hΔ', -⟩ := mover_data hk hinj e he T0 hT0 t ht0 j hmj
    obtain ⟨hnj, -, -⟩ := hdir t ht0 j hmj
    obtain ⟨lam, hlam, hb⟩ := pair_dir hn hnj hsm hε1 hεκ (hgapOf t ht0 i hmi t ht0 j hmj)
    refine ⟨hmj, lam, hlam, hb, ?_⟩
    have hjv : ¬ IsExt (pos e t j) (pts (gview (pos e t) (col e t) j)) := fun h =>
      hj ((hX t ht0 j).1 ((ViewExt.view_ext k _ (hinv t).1 _ j).1 h))
    have hiv : ¬ IsExt (pos e t i) (pts (gview (pos e t) (col e t) i)) := fun h =>
      hi ((hX t ht0 i).1 ((ViewExt.view_ext k _ (hinv t).1 _ i).1 h))
    have h1 := TargetSafe.toward_nonpos (hinv t) hji hjv hT
    have h2 := TargetSafe.toward_nonpos (hinv t) (Ne.symm hji) hiv hT'
    have e1 : inner ℝ (pos e t j - pos e t i) (pos e (t + 1) i - pos e t i) ≤ 0 := by
      rw [hΔ, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hθ0.le h1
    have e2 : inner ℝ (pos e t i - pos e t j) (pos e (t + 1) j - pos e t j) ≤ 0 := by
      rw [hΔ', real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hθ0'.le h2
    rw [hb, real_inner_smul_right, show pos e t i - pos e t j = -(pos e t j - pos e t i) by abel,
      inner_neg_left] at e2
    have e3 : 0 ≤ inner ℝ (pos e t j - pos e t i) (pos e (t + 1) i - pos e t i) := by
      by_contra hneg
      push Not at hneg
      nlinarith
    linarith
  -- the next moving round
  have hnext : ∀ t, ∃ t2, t < t2 ∧ (∃ i, pos e (t2 + 1) i ≠ pos e t2 i) ∧
      ∀ s, t < s → s < t2 → ∀ i, pos e (s + 1) i = pos e s i := by
    intro t
    have hex : ∃ t2, t < t2 ∧ ∃ i, pos e (t2 + 1) i ≠ pos e t2 i := by
      obtain ⟨t2, h1, h2⟩ := hmoving (t + 1)
      exact ⟨t2, h1, h2⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
    intro s hs1 hs2 i
    by_contra hne
    exact Nat.find_min hex hs2 ⟨hs1, i, hne⟩
  have hidle : ∀ t t2, (∀ s, t < s → s < t2 → ∀ i, pos e (s + 1) i = pos e s i) →
      ∀ s, t + 1 ≤ s → s ≤ t2 → pos e s = pos e (t + 1) := by
    intro t t2 hid s hs1 hs2
    induction s, hs1 using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      funext i
      rw [hid s (by omega) (by omega) i, ih (by omega)]
  -- a moving round after `T2` is a rigid translation of the interior robots
  have hrigid : ∀ t, T2 ≤ t → ∀ i, pos e (t + 1) i ≠ pos e t i → ∀ j, ¬ ExtIn (pos e T0) j →
      pos e (t + 1) j - pos e t j = pos e (t + 1) i - pos e t i := by
    intro t ht i hmi j hj
    have ht0 : T0 ≤ t := hT2.trans ht
    have hi := hmvI t ht0 i hmi
    by_cases hji : j = i
    · rw [hji]
    obtain ⟨t2, htt, ⟨i2, hm2⟩, hid⟩ := hnext t
    obtain ⟨-, lam, -, hΔj, hlev⟩ := hround t ht i hmi j hj
    have hmi2 : pos e (t2 + 1) i ≠ pos e t2 i := (hround t2 (by omega) i2 hm2 i hi).1
    obtain ⟨-, -, -, -, hlev2⟩ := hround t2 (by omega) i hmi2 j hj
    have hgap := hgapOf t ht0 i hmi t2 (by omega) i hmi2
    have hpos2 := hidle t t2 hid t2 (by omega) le_rfl
    rw [hpos2] at hlev2 hgap hmi2
    have hv : pos e (t + 1) j - pos e (t + 1) i =
        (pos e t j - pos e t i) + (lam - 1) • (pos e (t + 1) i - pos e t i) := by
      rw [sub_smul, one_smul, ← hΔj]
      abel
    rw [hv] at hlev2
    have hsm := hsmall t ht j i hj hi
    have e' : lam • (pos e (t + 1) i - pos e t i) - (pos e (t + 1) i - pos e t i) =
        (lam - 1) • (pos e (t + 1) i - pos e t i) := by rw [sub_smul, one_smul]
    rw [hΔj, e'] at hsm
    have hvd : δ ≤ ‖pos e t j - pos e t i‖ ^ 2 :=
      (hδle j i hji).trans (hmono t ht0 j i hj hi)
    have hd := cross hκ.le (sub_ne_zero.2 hmi) (sub_ne_zero.2 hmi2) hlev hlev2 hvd hsm hεδκ hgap
    rw [hΔj, show lam = 1 by linarith, one_smul]
  -- the target distance of a fixed interior robot drops by `1` between moving rounds
  obtain ⟨t1, ht1, i0, hm0⟩ := hmoving T2
  have hi0 := hmvI t1 (hT2.trans ht1) i0 hm0
  have hstep : ∀ t, T2 ≤ t → (∃ i, pos e (t + 1) i ≠ pos e t i) →
      ∀ f, Target (pos e t i0) (gview (pos e t) (col e t) i0) f →
      ∃ t2, t < t2 ∧ (∃ i, pos e (t2 + 1) i ≠ pos e t2 i) ∧
        ∃ f2, Target (pos e t2 i0) (gview (pos e t2) (col e t2) i0) f2 ∧
          dist (pos e t2 i0) f2 + 1 ≤ dist (pos e t i0) f := by
    intro t ht hmv f hT
    obtain ⟨i1, hm1⟩ := hmv
    have ht0 : T0 ≤ t := hT2.trans ht
    have hmi0 : pos e (t + 1) i0 ≠ pos e t i0 := (hround t ht i1 hm1 i0 hi0).1
    obtain ⟨f1, θ, hT1, hθ0, hθ1, hΔ, hn1⟩ := mover_data hk hinj e he T0 hT0 t ht0 i0 hmi0
    have hdeq : dist (pos e t i0) f1 = dist (pos e t i0) f := by
      obtain ⟨c1, d1, hC1, hf1, hmin1⟩ := id hT1
      obtain ⟨c2, d2, hC2, hf2, hmin2⟩ := id hT
      have h1 := hmin1 c2 d2 hC2
      have h2 := hmin2 c1 d1 hC1
      rw [← hf2] at h1
      rw [← hf1] at h2
      linarith
    have hnD : ‖pos e (t + 1) i0 - pos e t i0‖ = θ * dist (pos e t i0) f1 := by
      rw [hΔ, norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, dist_eq_norm, norm_sub_rev]
    have hcol : ∀ s j, col e s j = cExt → col e (s + 1) j = cExt :=
      fun s j h => col_ext hk hinj e he s j h
    -- the rigid round
    obtain ⟨g, hg, hgd⟩ := KeepTarget.keep_target (hinv t) (hinv (t + 1)) (fun j hj => hfixE t j hj)
      (hcol t) (w := pos e (t + 1) i0 - pos e t i0)
      (fun j hj => by
        have := hrigid t ht i0 hmi0 j (fun h => hj ((hX t ht0 j).2 h))
        rw [← this]
        abel)
      (fun h => hi0 ((hX t ht0 i0).1 h)) hT1 hθ0.le hθ1 hΔ
    obtain ⟨t2, htt, hm2, hid⟩ := hnext t
    -- the idle rounds keep a target, no farther
    have hkeep : ∀ s, t + 1 ≤ s → s ≤ t2 → ∃ g', Target (pos e s i0) (gview (pos e s) (col e s) i0) g' ∧
        dist (pos e s i0) g' ≤ (1 - θ) * dist (pos e t i0) f1 := by
      intro s hs1 hs2
      induction s, hs1 using Nat.le_induction with
      | base => exact ⟨g, hg, hgd⟩
      | succ s hs ih =>
        obtain ⟨g', hg', hgd'⟩ := ih (by omega)
        have hidl := hid s (by omega) (by omega)
        obtain ⟨g'', hg'', hgd''⟩ := KeepTarget.keep_target (hinv s) (hinv (s + 1))
          (fun j _ => hidl j) (hcol s) (w := 0) (fun j _ => by rw [hidl j, add_zero])
          (fun h => hi0 ((hX s (by omega) i0).1 h)) hg' le_rfl one_pos (by rw [zero_smul])
        exact ⟨g'', hg'', by linarith⟩
    obtain ⟨f2, hf2, hfd⟩ := hkeep t2 (by omega) le_rfl
    refine ⟨t2, htt, hm2, f2, hf2, ?_⟩
    have : θ * dist (pos e t i0) f1 ≥ 1 := by rw [← hnD]; exact hn1
    nlinarith
  have hbound : ∀ n : ℕ, ∀ t, T2 ≤ t → (∃ i, pos e (t + 1) i ≠ pos e t i) →
      ∀ f, Target (pos e t i0) (gview (pos e t) (col e t) i0) f →
      (n : ℝ) ≤ dist (pos e t i0) f := by
    intro n
    induction n with
    | zero =>
      intro t _ _ f _
      simp only [Nat.cast_zero]
      exact dist_nonneg
    | succ n ih =>
      intro t ht hmv f hT
      obtain ⟨t2, htt, hm2, f2, hT2', hd⟩ := hstep t ht hmv f hT
      have := ih t2 (by omega) hm2 f2 hT2'
      push_cast
      linarith
  obtain ⟨f0, -, hTf0, -⟩ := mover_data hk hinj e he T0 hT0 t1 (hT2.trans ht1) i0 hm0
  obtain ⟨n, hn⟩ := exists_nat_gt (dist (pos e t1 i0) f0)
  exact absurd (hbound n t1 ht1 ⟨i0, hm0⟩ f0 hTf0) (not_le.2 hn)

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Quiet
