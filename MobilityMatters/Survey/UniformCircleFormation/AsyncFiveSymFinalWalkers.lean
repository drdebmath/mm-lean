module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOnePair
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePolyEdges
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Five robots in ASYNC: the antipodal pair is the walker class

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 73–75 | `five_sym_final_walkers` | PROVED |
| helper: three pentagon vertices `k, k+1, k+3` have the centre as a positive combination | `fsw_poly_id` | PROVED |
| helper: such three points on a circle fix the smallest enclosing circle | `fsw_sed3` | PROVED |
| helper: reflections are involutions; their fixed points on a circle | `ucf_reflect_reflect` (in `Shared/Helpers05`), `fsw_reflect_fix` | PROVED |
| helper: an order isomorphism fixing both neighbours of `x` gives a reachable image | `fsw_reach` | PROVED |

Proof. All points lie on `SEC`, so `footSet A = A` and the footprints are the identity. The axis
gives `alphaMin = betaMin` (`fac_axis_min`), so `A` is not Uni-aperiodic; three points are
satisfied, so `A` is not `FiveBiWalkerCase`; hence `walkersOnSEC5 A = walkersOnSEC A`. An
antipodal pair is never consecutive (its gap is `π`, `mlg_gap_lt_pi`), so in the clockwise order
`a = s₀, …, s₄` the antipode `b` is `s₂` or `s₃`. The target map is an order isomorphism of `A`
onto a regular pentagon fixing the three satisfied points; the satisfied points are then
pentagon vertices `k, k+1, k+3`, whose positive combination `V_k + V_{k+1} + 2cos(π/5) V_{k+3}`
is the centre, so they alone keep `SED(A)` and the pair is movable; each point of the pair has
both neighbours fixed, so it reaches its target. Equal `μ` gives an isometry of `A`
(`mlg_iso`), which carries antipodal points to antipodal points, so the analogy class of `a` is
inside the pair; the axis reflection keeps `μ` and swaps `a` and `b` (fixing both would leave a
fixed-point-free involution on the three other points). The pair is therefore the only
improvable class, `A` is not locked, `numClasses A > 1`, and `pickClass` returns the pair.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane


/-- The identity `V_k + V_{k+1} + 2 cos(π/5) V_{k+3} = 0` around the centre of a pentagon. -/
theorem fsw_poly_id (c : P) (r φ : ℝ) (k : ℕ) :
    (polyVertex c r φ 5 k - c) + (polyVertex c r φ 5 (k + 1) - c) +
      (2 * Real.cos (Real.pi / 5)) • (polyVertex c r φ 5 (k + 3) - c) = 0 := by
  set t := φ + 2 * Real.pi * k / 5 + Real.pi / 5 with ht
  have e1 : φ + 2 * Real.pi * (k : ℝ) / 5 = t - Real.pi / 5 := by rw [ht]; ring
  have e2 : φ + 2 * Real.pi * ((k : ℝ) + 1) / 5 = t + Real.pi / 5 := by rw [ht]; ring
  have e3 : φ + 2 * Real.pi * ((k : ℝ) + 3) / 5 = t + Real.pi := by rw [ht]; ring
  have h0 : ∀ j : ℕ, (polyVertex c r φ 5 j - c).ofLp 0 =
      r * Real.cos (φ + 2 * Real.pi * (j : ℝ) / 5) := by
    intro j; simp [polyVertex]
  have h1 : ∀ j : ℕ, (polyVertex c r φ 5 j - c).ofLp 1 =
      r * Real.sin (φ + 2 * Real.pi * (j : ℝ) / 5) := by
    intro j; simp [polyVertex]
  apply mlg_pt_ext
  · rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h0, h0]
    push_cast
    rw [e1, e2, e3, Real.cos_sub t (Real.pi / 5), Real.cos_add t (Real.pi / 5),
      Real.cos_add_pi]
    simp only [PiLp.zero_apply]
    ring
  · rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, h1, h1]
    push_cast
    rw [e1, e2, e3, Real.sin_sub t (Real.pi / 5), Real.sin_add t (Real.pi / 5),
      Real.sin_add_pi]
    simp only [PiLp.zero_apply]
    ring

/-- Three points of `X` on the circle `(c, r)` with `c` a positive combination of them: the
circle is the smallest enclosing circle of `X`. -/
theorem fsw_sed3 {X : Finset P} {c : P} {r : ℝ} (hr : 0 < r) (hall : ∀ x ∈ X, dist x c ≤ r)
    {p q s : P} (hp : p ∈ X) (hq : q ∈ X) (hs : s ∈ X) (hdp : ‖p - c‖ = r) (hdq : ‖q - c‖ = r)
    (hds : ‖s - c‖ = r) {κ : ℝ} (hκ : 0 < κ) (hid : (p - c) + (q - c) + κ • (s - c) = 0) :
    IsSED X c r := by
  refine ⟨hall, fun c' ρ' hcov => ?_⟩
  set d := c' - c
  have hin := congrArg (fun z => inner ℝ z d) hid
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hin
  have key : ∀ x ∈ X, ‖x - c‖ = r → inner ℝ (x - c) d ≤ 0 → r ≤ ρ' := by
    intro x hx hxr hneg
    have e : x - c' = (x - c) - d := by simp only [d]; abel
    have h2 := norm_sub_sq_real (x - c) d
    rw [← e, hxr] at h2
    have h3 : dist x c' ≤ ρ' := hcov x hx
    rw [dist_eq_norm] at h3
    have h4 : r ^ 2 ≤ ‖x - c'‖ ^ 2 := by nlinarith [sq_nonneg ‖d‖]
    nlinarith [norm_nonneg (x - c')]
  by_cases h1 : inner ℝ (p - c) d ≤ 0
  · exact key p hp hdp h1
  by_cases h2 : inner ℝ (q - c) d ≤ 0
  · exact key q hq hdq h2
  apply key s hs hds
  by_contra h3
  push Not at h1 h2 h3
  nlinarith [mul_pos hκ h3]

/-- A point of the axis at the distance of another point of the axis is that point or its
antipode. -/
theorem fsw_reflect_fix {c v x a : P} (hv : dot v v ≠ 0) (hx : reflect c v x = x)
    (ha : reflect c v a = a) (hn : ‖x - c‖ = ‖a - c‖) : x = a ∨ x = c - (a - c) := by
  have comp : ∀ y : P, reflect c v y = y →
      v.ofLp 0 * (y.ofLp 1 - c.ofLp 1) = v.ofLp 1 * (y.ofLp 0 - c.ofLp 0) := by
    intro y hy
    have e0 := congrArg (fun p : P => p.ofLp 0) hy
    have e1 := congrArg (fun p : P => p.ofLp 1) hy
    simp only [reflect, dot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at e0 e1 hv
    set k := 2 * ((y.ofLp 0 - c.ofLp 0) * v.ofLp 0 + (y.ofLp 1 - c.ofLp 1) * v.ofLp 1) /
      (v.ofLp 0 * v.ofLp 0 + v.ofLp 1 * v.ofLp 1)
    have f0 : k * v.ofLp 0 = 2 * (y.ofLp 0 - c.ofLp 0) := by linarith
    have f1 : k * v.ofLp 1 = 2 * (y.ofLp 1 - c.ofLp 1) := by linarith
    linear_combination (v.ofLp 1 * f0 - v.ofLp 0 * f1) / 2
  have cx := comp x hx
  have ca := comp a ha
  set X0 := x.ofLp 0 - c.ofLp 0
  set X1 := x.ofLp 1 - c.ofLp 1
  set Y0 := a.ofLp 0 - c.ofLp 0
  set Y1 := a.ofLp 1 - c.ofLp 1
  have hcr : X0 * Y1 - X1 * Y0 = 0 := by
    have hv' : v.ofLp 0 ≠ 0 ∨ v.ofLp 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      simp only [dot, h.1, h.2]; ring
    rcases hv' with h | h
    · apply mul_left_cancel₀ h
      linear_combination X0 * ca - Y0 * cx
    · apply mul_left_cancel₀ h
      linear_combination X1 * ca - Y1 * cx
  have hn2 : X0 ^ 2 + X1 ^ 2 = Y0 ^ 2 + Y1 ^ 2 := by
    have := congrArg (fun t => t ^ 2) hn
    simp only [mlg_norm_sq, dot, PiLp.sub_apply] at this
    linear_combination this
  have lag : ((X0 - Y0) ^ 2 + (X1 - Y1) ^ 2) * ((X0 + Y0) ^ 2 + (X1 + Y1) ^ 2) = 0 := by
    linear_combination ((X0 ^ 2 + X1 ^ 2) - (Y0 ^ 2 + Y1 ^ 2)) * hn2 + 4 * (X0 * Y1 - X1 * Y0) * hcr
  rcases mul_eq_zero.1 lag with h | h
  · left
    obtain ⟨g0, g1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    replace g0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 g0
    replace g1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 g1
    apply mlg_pt_ext
    · simp only [X0, Y0] at g0; linarith
    · simp only [X1, Y1] at g1; linarith
  · right
    obtain ⟨g0, g1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    replace g0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 g0
    replace g1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 g1
    apply mlg_pt_ext
    · simp only [PiLp.sub_apply]; simp only [X0, Y0] at g0; linarith
    · simp only [PiLp.sub_apply]; simp only [X1, Y1] at g1; linarith

/-- The image under an order isomorphism onto points of the circle, with the two neighbours of
`x` fixed, is reachable by `x`. -/
theorem fsw_reach {A Tg : Finset P} {g : P → P} (hg : IsOrderIso A Tg g)
    (hcT : center Tg = center A) (hnT : ∀ t ∈ Tg, ‖t - center A‖ = radius A)
    (hC : ¬ IsCoRadial A) {u x w : P}
    (hu : u ∈ A) (hx : x ∈ A) (hw : w ∈ A) (hux : cwNext A u = x) (hxw : cwNext A x = w)
    (hux' : u ≠ x) (hxw' : x ≠ w) (huw : u ≠ w) (hgu : g u = u) (hgw : g w = w) :
    Reachable A x (g x) := by
  set c := center A
  have ht : g x ∈ Tg := hg.1.mapsTo hx
  have hwT : w ∈ Tg := by rw [← hgw]; exact hg.1.mapsTo hw
  have huT : u ∈ Tg := by rw [← hgu]; exact hg.1.mapsTo hu
  have hut : cwNext Tg u = g x := by
    have := hg.2 u hu
    rw [hux, hgu] at this
    exact this.symm
  have htu : g x ≠ u := fun h => hux' (hg.1.injOn hu hx (by rw [hgu, h]))
  have htw : g x ≠ w := fun h => hxw' (hg.1.injOn hx hw (by rw [hgw, h]))
  -- angles in `Tg`
  have hct1 : cw c u (g x) ≤ cw c u w := by
    have := wop_next_le hut hwT (Ne.symm huw)
    rwa [hcT] at this
  have hct2 : cw c u (g x) ≠ cw c u w := fun h =>
    htw (mlg_eq_of_cw (by rw [hnT _ ht, hnT _ hwT]) h)
  have hct0 : 0 < cw c u (g x) := by
    rcases (fc_cw_mem c u (g x)).1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply htu
      exact (mlg_eq_of_cw (p := u) (by rw [hnT _ huT, hnT _ ht])
        (by rw [fc_cw_self]; exact h)).symm
  -- angles in `A`
  have hca1 : cw c u x ≤ cw c u w := wop_next_le hux hw (Ne.symm huw)
  have hca2 : cw c u x ≠ cw c u w := fun h => hxw' (fc_theta_inj hC hx hw h)
  have hca0 : 0 < cw c u x := by
    rcases (fc_cw_mem c u x).1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hux'
      exact fc_theta_inj hC hu hx (by rw [fc_cw_self]; exact h)
  have huE : u ∈ A.erase x := Finset.mem_erase.2 ⟨hux', hu⟩
  unfold Reachable
  rw [mht_sector_iff huE]
  intro z hz
  have hzA := Finset.mem_of_mem_erase hz
  have hzx := Finset.ne_of_mem_erase hz
  rw [Set.mem_Icc, not_and_or]
  by_cases hzu : z = u
  · left
    rw [hzu, fc_cw_self]
    exact not_le.2 (lt_min hca0 hct0)
  · right
    have h1 : cw c u x ≤ cw c u z := wop_next_le hux hzA hzu
    have h2 : cw c x z = cw c u z - cw c u x := mht_cw_ge h1
    have h3 : cw c x w = cw c u w - cw c u x := mht_cw_ge hca1
    have h4 : cw c x w ≤ cw c x z := wop_next_le hxw hzA hzx
    have h5 : cw c u w ≤ cw c u z := by linarith
    exact not_le.2 (lt_of_lt_of_le (max_lt (lt_of_le_of_ne hca1 hca2)
      (lt_of_le_of_ne hct1 hct2)) h5)

/-- Flocchini2017Uniform, Thm 5.4.3, pp. 73–75: five robots on the smallest enclosing circle, final walkers.

Hypotheses: `A` has five points and is valid; every point lies on `SEC(A)` (`hon`); `A` has an axis `v` of symmetry (`hvA`); exactly two points are antipodal (`hpair`); and a point is satisfied exactly when it is not in the antipodal pair (`hsat`, so three points are satisfied).

Result: `fiveWalker A` is the antipodal pair `antipodalPts A`. The proof shows the pair is the only improvable analogy class (it is movable, each of its points reaches its target, and the three satisfied points alone keep `SED(A)`), so `pickClass` returns it and the walker set on `SEC` is the pair. -/
theorem five_sym_final_walkers {A : Finset P} (hA5 : A.card = 5) (hA : IsValid A)
    (hon : ∀ x ∈ A, OnSEC A x) {v : P} (hvA : IsAxis A v)
    (hpair : (antipodalPts A).card = 2)
    (hsat : ∀ x ∈ A, Satisfied A x ↔ x ∉ antipodalPts A) :
    fiveWalker A = antipodalPts A := by
  have hr := ft_radius_pos hA
  have hC := hA.2.1
  have hH := hA.2.2.1
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  set c := center A with hc
  set r := radius A with hrr
  have hfoot : ∀ x ∈ A, foot A x = x := fun x hx => mlg_foot_self hr (hon x hx)
  have hfs : footSet A = A := by
    show A.image (foot A) = A
    rw [Finset.image_congr (g := id) (fun x hx => hfoot x hx), Finset.image_id]
  have hnA : ∀ x ∈ A, ‖x - c‖ = r := fun x hx => (dist_eq_norm x c).symm.trans (hon x hx)
  obtain ⟨a, ha, b, hb, hab, hbe, hAP⟩ := wop_pair hA hon hpair
  have hsub : antipodalPts A ⊆ A := Finset.filter_subset _ _
  have haP : a ∈ antipodalPts A := by rw [hAP]; exact Finset.mem_insert_self a {b}
  have hbP : b ∈ antipodalPts A := by
    rw [hAP]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hnotP : ∀ x, x ≠ a → x ≠ b → x ∉ antipodalPts A := by
    intro x hxa hxb h
    rw [hAP, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hxa h
    · exact hxb h
  have hantiMem : ∀ y ∈ A, antipode A y ∈ A → y ∈ antipodalPts A := by
    intro y hy h
    refine Finset.mem_filter.2 ⟨hy, antipode A y, h, hon y hy, hon _ h, ?_⟩
    unfold antipode; abel
  have hba : antipode A a = b := by rw [hbe]; rfl
  have hab' : antipode A b = a := by rw [hbe]; unfold antipode; abel
  -- not consecutive
  have hnc : ∀ x ∈ A, cwNext A x ≠ antipode A x := by
    intro x hx h
    have hne' : (A.erase x).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hx]; omega)
    have h1 := mlg_gap_lt_pi hC hH hx hne'
    rw [h, show antipode A x = c - (x - c) from rfl,
      mht_cw_pi (fc_sec_ne hr (hon x hx))] at h1
    exact lt_irrefl _ h1
  -- the clockwise sequence from `a`
  set s : ℕ → P := cwSeq A a with hs
  have hsmem : ∀ i, s i ∈ A := fun i => fc_seq_mem ha i
  have hsucc : ∀ i, cwNext A (s i) = s (i + 1) := fun i => (fc_seq_succ A a i).symm
  have hs5 : s 5 = a := by
    have := lcl_seq_mul hC ha 1
    rw [hA5] at this
    exact this
  have hsinj : ∀ i j, i < 5 → j < 5 → s i = s j → i = j := by
    intro i j hi hj h
    have h1 := fc_seq_rank hC ha i (by omega)
    rw [show cwSeq A a i = s i from rfl, h, show s j = cwSeq A a j from rfl,
      fc_seq_rank hC ha j (by omega)] at h1
    exact h1.symm
  have hs0 : s 0 = a := rfl
  obtain ⟨ib, hib, hsb⟩ := mlg_seq_surj hC ha hb
  rw [hA5] at hib
  have hib1 : ib ≠ 1 := by
    rintro rfl
    apply hnc a ha
    rw [hba, ← hsb]
    exact hsucc 0
  have hib4 : ib ≠ 4 := by
    rintro rfl
    apply hnc b hb
    rw [hab', ← hsb]
    show cwNext A (s 4) = a
    rw [hsucc 4, hs5]
  have hib0 : ib ≠ 0 := by
    rintro rfl
    exact hab hsb
  have hsb' : s ib = b := hsb
  -- the target map
  have hnsa : ¬ Satisfied A a := fun h => (hsat a ha).1 h haP
  have hex : ∃ τ, IsTargetMap A τ := by
    by_contra hex
    apply hnsa
    show foot A a = target A a
    rw [hfoot a ha]
    unfold target
    rw [dite_eq_right hex]
  have htgt : ∀ x, target A x = Classical.choose hex x := fun x => by
    unfold target; rw [dite_eq_left hex]
  obtain ⟨σ, φ, τ', hσ, hσfix, hτ, hcomp, -⟩ := Classical.choose_spec hex
  have hσid : ∀ x ∈ A, σ x = x := fun x hx => hσfix x (Finset.mem_filter.2 ⟨hx, hon x hx⟩)
  have hT : primeSet A = A := by
    apply Finset.coe_injective
    rw [← hσ.1.image_eq]
    exact (Set.image_congr (g := id) (fun x hx => hσid x hx)).trans (Set.image_id _)
  set Tg := (Finset.range 5).image (polyVertex c r φ 5) with hTg
  have hτA : IsOrderIso A Tg τ' := by
    have h := hτ
    rw [hT, hA5] at h
    exact h
  have hg : IsOrderIso A Tg (target A) :=
    mlg_iso_congr hτA (fun x hx => by rw [htgt x, hcomp x hx, hσid x hx])
  have hTgc := acc_poly_center c hr φ (n := 5) (by norm_num)
  have hnT : ∀ t ∈ Tg, ‖t - c‖ = r := by
    intro t ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    exact acc_poly_norm c hr.le φ 5 j
  have hfix : ∀ x ∈ A, x ≠ a → x ≠ b → target A x = x := by
    intro x hx hxa hxb
    have h := (hsat x hx).2 (hnotP x hxa hxb)
    rw [← h, hfoot x hx]
  obtain ⟨m, hm, hma⟩ : ∃ m < 5, polyVertex c r φ 5 m = target A a := by
    obtain ⟨m, hm, e⟩ := Finset.mem_image.1 (hg.1.mapsTo ha)
    exact ⟨m, Finset.mem_range.1 hm, e⟩
  have hts : ∀ i < 5, target A (s i) = polyVertex c r φ 5 ((m + 5 - i) % 5) := by
    intro i hi
    rw [show s i = cwSeq A a i from rfl, mlg_seq_iso hg ha i, ← hma]
    exact rgc_poly_seq c hr φ (by norm_num) hm hi
  have hV : ∀ i j, i % 5 = j % 5 → polyVertex c r φ 5 i = polyVertex c r φ 5 j := by
    intro i j h
    rw [polyVertex_mod c r φ (n := 5) (by norm_num) i,
      polyVertex_mod c r φ (n := 5) (by norm_num) j, h]
  have hsne : ∀ i j, i < 5 → j < 5 → i ≠ j → s i ≠ s j :=
    fun i j hi hj hij h => hij (hsinj i j hi hj h)
  have hsfix : ∀ i < 5, i ≠ 0 → i ≠ ib → target A (s i) = s i := by
    intro i hi h0 hb'
    refine hfix _ (hsmem i) ?_ ?_
    · rw [← hs0]; exact hsne i 0 hi (by norm_num) h0
    · rw [← hsb']; exact hsne i ib hi hib hb'
  have hcos : 0 < 2 * Real.cos (Real.pi / 5) := by
    have := Real.cos_pos_of_mem_Ioo (x := Real.pi / 5)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have hdA : ∀ x ∈ A \ antipodalPts A, dist x c ≤ r :=
    fun x hx => (hon x (Finset.mem_sdiff.1 hx).1).le
  have hmemR : ∀ i < 5, i ≠ 0 → i ≠ ib → s i ∈ A \ antipodalPts A := by
    intro i hi h0 hb'
    refine Finset.mem_sdiff.2 ⟨hsmem i, hnotP _ ?_ ?_⟩
    · rw [← hs0]; exact hsne i 0 hi (by norm_num) h0
    · rw [← hsb']; exact hsne i ib hi hib hb'
  have hpt : ∀ i < 5, i ≠ 0 → i ≠ ib → ∀ k, (m + 5 - i) % 5 = k % 5 →
      s i = polyVertex c r φ 5 k := by
    intro i hi h0 hb' k hk
    rw [← hsfix i hi h0 hb', hts i hi]
    exact hV _ _ (by rw [Nat.mod_mod]; exact hk)
  have hreach : ∀ u x w : P, u ∈ A → x ∈ A → w ∈ A → cwNext A u = x → cwNext A x = w →
      u ≠ x → x ≠ w → u ≠ w → target A u = u → target A w = w → Reachable A x (target A x) :=
    fun u x w hu hx hw h1 h2 h3 h4 h5 h6 h7 =>
      fsw_reach hg hTgc.1 hnT hC hu hx hw h1 h2 h3 h4 h5 h6 h7
  have hreach_a : Reachable A a (target A a) := by
    refine hreach (s 4) a (s 1) (hsmem 4) ha (hsmem 1) (by rw [hsucc 4, hs5]) (hsucc 0)
      ?_ ?_ (hsne 4 1 (by norm_num) (by norm_num) (by norm_num))
      (hsfix 4 (by norm_num) (by norm_num) (Ne.symm hib4))
      (hsfix 1 (by norm_num) (by norm_num) (Ne.symm hib1))
    · rw [← hs0]; exact hsne 4 0 (by norm_num) (by norm_num) (by norm_num)
    · rw [← hs0]; exact hsne 0 1 (by norm_num) (by norm_num) (by norm_num)
  have hmain : IsSED (A \ antipodalPts A) c r ∧ Reachable A b (target A b) := by
    have hib23 : ib = 2 ∨ ib = 3 := by omega
    rcases hib23 with rfl | rfl
    · refine ⟨fsw_sed3 hr hdA (hmemR 4 (by norm_num) (by norm_num) (by norm_num))
        (hmemR 3 (by norm_num) (by norm_num) (by norm_num))
        (hmemR 1 (by norm_num) (by norm_num) (by norm_num))
        (hnA _ (hsmem 4)) (hnA _ (hsmem 3)) (hnA _ (hsmem 1)) hcos ?_, ?_⟩
      · rw [hpt 4 (by norm_num) (by norm_num) (by norm_num) (m + 1) (by omega),
          hpt 3 (by norm_num) (by norm_num) (by norm_num) (m + 1 + 1) (by omega),
          hpt 1 (by norm_num) (by norm_num) (by norm_num) (m + 1 + 3) (by omega)]
        exact fsw_poly_id c r φ (m + 1)
      · rw [← hsb']
        exact hreach (s 1) (s 2) (s 3) (hsmem 1) (hsmem 2) (hsmem 3) (hsucc 1) (hsucc 2)
          (hsne 1 2 (by norm_num) (by norm_num) (by norm_num))
          (hsne 2 3 (by norm_num) (by norm_num) (by norm_num))
          (hsne 1 3 (by norm_num) (by norm_num) (by norm_num))
          (hsfix 1 (by norm_num) (by norm_num) (by norm_num))
          (hsfix 3 (by norm_num) (by norm_num) (by norm_num))
    · refine ⟨fsw_sed3 hr hdA (hmemR 2 (by norm_num) (by norm_num) (by norm_num))
        (hmemR 1 (by norm_num) (by norm_num) (by norm_num))
        (hmemR 4 (by norm_num) (by norm_num) (by norm_num))
        (hnA _ (hsmem 2)) (hnA _ (hsmem 1)) (hnA _ (hsmem 4)) hcos ?_, ?_⟩
      · rw [hpt 2 (by norm_num) (by norm_num) (by norm_num) (m + 3) (by omega),
          hpt 1 (by norm_num) (by norm_num) (by norm_num) (m + 3 + 1) (by omega),
          hpt 4 (by norm_num) (by norm_num) (by norm_num) (m + 3 + 3) (by omega)]
        exact fsw_poly_id c r φ (m + 3)
      · rw [← hsb']
        exact hreach (s 2) (s 3) (s 4) (hsmem 2) (hsmem 3) (hsmem 4) (hsucc 2) (hsucc 3)
          (hsne 2 3 (by norm_num) (by norm_num) (by norm_num))
          (hsne 3 4 (by norm_num) (by norm_num) (by norm_num))
          (hsne 2 4 (by norm_num) (by norm_num) (by norm_num))
          (hsfix 2 (by norm_num) (by norm_num) (by norm_num))
          (hsfix 4 (by norm_num) (by norm_num) (by norm_num))
  -- the axis reflection keeps `μ`
  obtain ⟨hv, hvS⟩ := hvA
  have hvv : dot v v ≠ 0 := by
    intro h0
    apply hv
    unfold dot at h0
    exact mlg_pt_ext (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
      (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
  obtain ⟨F, hF⟩ : ∃ F : Frame, F = mlgFrame c (mlgRef v v) (mlgRef_orth hvv rfl) :=
    ⟨_, rfl⟩
  have hFv : ∀ z, F.toLocal z = reflect c v z := by
    intro z
    rw [hF]
    exact mlgRef_reflect hvv z
  have hFS : A.image F.toLocal = A := by
    conv_rhs => rw [← hvS]
    exact Finset.image_congr (fun z _ => hFv z)
  have hdet : ¬ 0 < F.R.det := by rw [hF]; exact mlgRef_det hvv rfl
  have hFmem : ∀ x ∈ A, F.toLocal x ∈ A := fun x hx => by
    rw [← hFS]; exact Finset.mem_image_of_mem _ hx
  have hFanti : ∀ x, antipode A (F.toLocal x) = F.toLocal (antipode A x) := by
    intro x
    have := antipode_frame F hne x
    rwa [hFS] at this
  have hFmu : ∀ x ∈ A, mu A (F.toLocal x) = mu A x := by
    intro x hx
    have hal : alphaSeq A (F.toLocal x) = betaSeq A x := by
      have := alphaSeq_frame F hne hC hx
      rwa [ite_eq_right hdet, hFS] at this
    unfold mu
    rw [show betaSeq A (F.toLocal x) = alphaSeq A x by
      unfold betaSeq; rw [hal]; unfold betaSeq; exact List.reverse_reverse _, hal]
    exact min_comm _ _
  have hmuab : mu A b = mu A a := by
    have hFaP : F.toLocal a ∈ antipodalPts A := by
      apply hantiMem _ (hFmem a ha)
      rw [hFanti, hba]
      exact hFmem b hb
    rw [hAP, Finset.mem_insert, Finset.mem_singleton] at hFaP
    rcases hFaP with h | h
    · exfalso
      have hFb : F.toLocal b = b := by rw [← hba, ← hFanti, h]
      have hinj := frame_injective F
      have hRa : reflect c v a = a := by rw [← hFv]; exact h
      have hfree : ∀ t ∈ (A.erase a).erase b, F.toLocal t ∈ (A.erase a).erase b ∧
          F.toLocal t ≠ t := by
        intro t ht
        have htb := Finset.ne_of_mem_erase ht
        have hta := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
        have htA := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
        refine ⟨Finset.mem_erase.2 ⟨fun e => htb (hinj (e.trans hFb.symm)),
          Finset.mem_erase.2 ⟨fun e => hta (hinj (e.trans h.symm)), hFmem t htA⟩⟩, ?_⟩
        intro e
        rw [hFv] at e
        rcases fsw_reflect_fix hvv e hRa (by rw [hnA t htA, hnA a ha]) with e2 | e2
        · exact hta e2
        · exact htb (e2.trans hbe.symm)
      have hinv : ∀ t, F.toLocal (F.toLocal t) = t := fun t => by
        rw [hFv, hFv]; exact ucf_reflect_reflect c v t hvv
      have h3 : ((A.erase a).erase b).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩),
          Finset.card_erase_of_mem ha, hA5]
      obtain ⟨x, y, z, hxy, hxz, hyz, hR⟩ := Finset.card_eq_three.1 h3
      have hx : x ∈ (A.erase a).erase b := by rw [hR]; simp
      have hy : y ∈ (A.erase a).erase b := by rw [hR]; simp
      have hz : z ∈ (A.erase a).erase b := by rw [hR]; simp
      have mem3 : ∀ t ∈ (A.erase a).erase b, t = x ∨ t = y ∨ t = z := by
        intro t ht; rw [hR] at ht; simpa using ht
      obtain ⟨hFx, hFx'⟩ := hfree x hx
      obtain ⟨hFy, hFy'⟩ := hfree y hy
      obtain ⟨hFz, hFz'⟩ := hfree z hz
      rcases mem3 _ hFx with e | e | e
      · exact hFx' e
      · have ey : F.toLocal y = x := by rw [← e, hinv]
        rcases mem3 _ hFz with f | f | f
        · exact hyz (hinj (ey.trans f.symm))
        · exact hxz (hinj (e.trans f.symm))
        · exact hFz' f
      · have ez : F.toLocal z = x := by rw [← e, hinv]
        rcases mem3 _ hFy with f | f | f
        · exact hyz (hinj (f.trans ez.symm))
        · exact hFy' f
        · exact hxy (hinj (e.trans f.symm))
    · rw [← h, hFmu a ha]
  -- the analogy class of the pair
  have hcls : analogyClass A a = antipodalPts A := by
    ext y
    simp only [analogyClass, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hmu⟩
      obtain ⟨G, hGA, hGa⟩ := mlg_iso hA hon ha hy hmu.symm
      apply hantiMem y hy
      have := antipode_frame G hne a
      rw [hGA, hGa, hba] at this
      rw [this, ← hGA]
      exact Finset.mem_image_of_mem _ hb
    · intro hy
      have hyA := hsub hy
      rw [hAP, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ⟨hyA, rfl⟩
      · exact ⟨hyA, hmuab⟩
  have hclsx : ∀ x ∈ antipodalPts A, analogyClass A x = antipodalPts A := by
    intro x hx
    have hmx : mu A x = mu A a := by
      have := hx; rw [← hcls] at this; exact (Finset.mem_filter.1 this).2
    rw [← hcls]
    unfold analogyClass
    rw [hmx]
  -- the pair is improvable
  have hmov : IsMovable A (antipodalPts A) := by
    have hne' : (A \ antipodalPts A).Nonempty :=
      ⟨s 1, hmemR 1 (by norm_num) (by norm_num) (Ne.symm hib1)⟩
    obtain ⟨h1, h2⟩ := isSED_unique (isSED_center hne') hmain.1
    refine ⟨⟨a, ha, hcls.symm⟩, fun h => ?_, h1, h2⟩
    rw [h] at hpair; omega
  have himp : IsImprovable A (antipodalPts A) := by
    refine ⟨hmov, ⟨a, haP, hnsa⟩, fun x hx => ?_⟩
    rw [hAP, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hreach_a
    · exact hmain.2
  -- the improvable classes are exactly the pair
  have hfl : (A.filter fun x => IsImprovable A (analogyClass A x)) = antipodalPts A := by
    ext x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, ⟨-, ⟨z, hz, hzs⟩, -⟩⟩
      have hzA := (Finset.mem_filter.1 hz).1
      have hzP : z ∈ antipodalPts A := by
        by_contra hzP; exact hzs ((hsat z hzA).2 hzP)
      have h1 : mu A z = mu A x := (Finset.mem_filter.1 hz).2
      have h2 : mu A z = mu A a := by
        rw [← hcls] at hzP; exact (Finset.mem_filter.1 hzP).2
      rw [← hcls]
      exact Finset.mem_filter.2 ⟨hx, h1.symm.trans h2⟩
    · intro hx
      exact ⟨hsub hx, by rw [hclsx x hx]; exact himp⟩
  have hpick : pickClass A (IsImprovable A) = antipodalPts A := by
    unfold pickClass
    have hnef : (A.filter fun x => IsImprovable A (analogyClass A x)).Nonempty := by
      rw [hfl]; exact ⟨a, haP⟩
    rw [dite_eq_left hnef]
    have hmin : ((A.filter fun x => IsImprovable A (analogyClass A x)).image (mu A)).min'
        (hnef.image _) = mu A a := by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hnef.image (mu A)))
      rw [← hxe]
      rw [hfl] at hx
      rw [← hcls] at hx
      exact (Finset.mem_filter.1 hx).2
    rw [hmin, ← hcls]
    rfl
  have hnum : 1 < numClasses A := by
    have hs1 := hmemR 1 (by norm_num) (by norm_num) (Ne.symm hib1)
    refine Finset.one_lt_card.2 ⟨mu A a, Finset.mem_image_of_mem _ ha, mu A (s 1),
      Finset.mem_image_of_mem _ (hsmem 1), fun e => ?_⟩
    have : s 1 ∈ analogyClass A a := Finset.mem_filter.2 ⟨hsmem 1, e.symm⟩
    rw [hcls] at this
    exact (Finset.mem_sdiff.1 hs1).2 this
  have hnl : ¬ IsLocked A := fun h => h.2 ⟨_, himp⟩
  have hW : walkersOnSEC A = antipodalPts A := by
    unfold walkersOnSEC
    rw [ite_eq_right (by omega), ite_eq_left hnl, hpick]
  have hUA : ¬ IsUniAperiodic A := fun h => h.2 (fac_axis_min hA hne ⟨v, hv, hvS⟩)
  have hsatc : (A.filter (Satisfied A)).card = 3 := by
    have hns : (A.filter fun x => ¬ Satisfied A x) = antipodalPts A := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hn⟩
        by_contra hP; exact hn ((hsat x hx).2 hP)
      · intro hx
        exact ⟨hsub hx, fun h => (hsat x (hsub hx)).1 h hx⟩
    have := Finset.card_filter_add_card_filter_not (s := A) (Satisfied A)
    rw [hns, hpair, hA5] at this
    omega
  have hBi : ¬ FiveBiWalkerCase A := fun h => by have := h.2.1; omega
  have hW5 : walkersOnSEC5 A = antipodalPts A := by
    unfold walkersOnSEC5
    rw [ite_eq_right (fun h => hUA h.2), ite_eq_right (fun h => hBi h.2), hW]
  unfold fiveWalker
  rw [hfs, hW5]
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    rwa [hfoot x hx] at h
  · intro hx
    exact ⟨hsub hx, by rw [hfoot x (hsub hx)]; exact hx⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
