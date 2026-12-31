module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.Shared.HxeArgPos
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupHfrCrossNeg

@[expose] public section

/-!
# The initial frozen line and its enclosing disk

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_disk_of_diameter`, `halfShort_initial` | PROVED |

Proof. `halfShort_disk_of_diameter`: the two antipodal points `c ± ρ v` force every enclosing
disk to have radius at least `ρ` (`rif_dist_sq` at both points), so `c, ρ` is a smallest
enclosing disk and `isSED_unique` gives it. `halfShort_initial`: the collinear Half-disk case A
(procedure Half-disk, p. 36) gives a principal direction `v0` with every robot on the line and a
principal ray with fewer than three robots. Normalising `v0` so that this ray is the negative
one gives a unit axis `v`; every robot is `c + a v` (`hs_on_line`), and the extremal robots are
`c ± R v` (else `rif_move` shrinks the disk). The short ray contains `c - R v`, so it has one or
two robots. A pending radial leg `x → d` with `d ≠ x` and `d - c` on the ray of `x - c` puts its
nominal end `q` (on `SEC/3`) on the line, so `q` and `x` each have the direction of one of the
two endpoints `c ± R v`, which are other robots (`x` is inside `SED/3`). Then `q` is not in the
same open main sector as `x` (`hs_not_sameSector`), so every leg is trivial and the swarm is
frozen.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A non-Central collinear disk, with the short ray oriented negatively. -/
structure HalfShortLine (S : Finset P) (v : P) (k : ℕ) : Prop where
  unit_axis : ‖v‖ = 1
  radius_pos : 0 < radius S
  left_mem : center S - radius S • v ∈ S
  right_mem : center S + radius S • v ∈ S
  on_line : ∀ x ∈ S, ∃ a : ℝ, x = center S + a • v
  not_central : ¬ IsCentral S
  short_card : (rayPts S v (-1)).card = k
  short_size : k = 1 ∨ k = 2

/-- The first turning Look is pending. All other robots have stationary trajectories. -/
structure HalfShortTurn {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (t : ℕ) (v : P) (k : ℕ) (i : Fin n) (q : P) : Prop where
  line : HalfShortLine (cfgAt r t) v k
  closest : ClosestIn (cfgAt r t) (rayPts (cfgAt r t) v 1) (r.posAt t i)
  inside : InSED3 (cfgAt r t) (r.posAt t i)
  nominal : q ∈ turnPts (cfgAt r t) (r.posAt t i) (Real.pi / 3)
  pending : pcPend r t i ∈ segment ℝ (r.posAt t i) q
  pending_ne : pcPend r t i ≠ r.posAt t i
  others_frozen : ∀ j, j ≠ i → pcPend r t j = r.posAt t j

/-! ## Helpers -/

/-- For vectors `v w : P` and a real `l`, the planar cross product is linear in the left argument: `cross (l • v) w = l * cross v w`. -/
theorem hs_cross_smul_left (v w : P) (l : ℝ) : cross (l • v) w = l * cross v w := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- For vectors `v w : P` and a real `l`, the dot product is homogeneous in the left argument: `dot (l • v) w = l * dot v w`. -/
theorem hs_dot_smul_left (v w : P) (l : ℝ) : dot (l • v) w = l * dot v w := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  ring

/-- For vectors `v w : P` and a real `l`, the dot product is homogeneous in the right argument: `dot v (l • w) = l * dot v w`. -/
theorem hs_dot_smul_right (v w : P) (l : ℝ) : dot v (l • w) = l * dot v w := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The dot product of a vector `v : P` with itself is the square of its norm: `dot v v = ‖v‖ ^ 2`. -/
theorem hs_dot_self (v : P) : dot v v = ‖v‖ ^ 2 :=
  dup_dot_self v

/-- If `v` has unit norm (`‖v‖ = 1`), the distance from the point `c + a • v` on the line through `c` to the base point `c` is `|a|`. -/
theorem hs_dist_line (c v : P) (a : ℝ) (hv : ‖v‖ = 1) : dist (c + a • v) c = |a| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]

theorem hs_dist_sub (c v : P) (a : ℝ) (hv : ‖v‖ = 1) : dist (c - a • v) c = |a| := by
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hv, mul_one, Real.norm_eq_abs]

/-- A point on the line through `c` with unit direction `v`. -/
theorem hs_on_line (c v z : P) (hv : ‖v‖ = 1) (h : cross v (z - c) = 0) :
    z = c + dot v (z - c) • v := by
  have hd := rif_dist_sq z c v (dot v (z - c))
  have hvv : dot v v = 1 := by rw [hs_dot_self, hv]; norm_num
  have hzz : dist z c ^ 2 = dot (z - c) (z - c) := by rw [dist_eq_norm, hs_dot_self]
  have hL : dot (z - c) (z - c) = dot v (z - c) ^ 2 + cross v (z - c) ^ 2 := by
    simp only [dot, cross] at hvv ⊢
    linear_combination (-((z - c).ofLp 0 * (z - c).ofLp 0 + (z - c).ofLp 1 * (z - c).ofLp 1)) * hvv
  have h2 : dist z (c + dot v (z - c) • v) ^ 2 = 0 := by
    rw [hd, hzz, hL, h, hvv]; ring
  exact dist_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h2)

theorem hs_arg_pos {c y e : P} {κ : ℝ} (hκ : 0 < κ) (h : y - c = κ • (e - c)) :
    argAt c y = argAt c e :=
  ucf_arg_pos hκ h

/-- A point off `c` on the line `c + ℝ v` has the direction of `c + R v` or of `c - R v`. -/
theorem hs_dir (c v : P) (R μ : ℝ) (hR : 0 < R) (hμ : μ ≠ 0) (y : P) (hy : y - c = μ • v) :
    argAt c y = argAt c (c + R • v) ∨ argAt c y = argAt c (c - R • v) := by
  rcases lt_or_gt_of_ne hμ with h | h
  · right
    apply hs_arg_pos (κ := -μ / R) (div_pos (neg_pos.2 h) hR)
    rw [hy, sub_sub_cancel_left, smul_neg, smul_smul, div_mul_cancel₀ (-μ) hR.ne', neg_smul,
      neg_neg]
  · left
    apply hs_arg_pos (κ := μ / R) (div_pos h hR)
    rw [hy, add_sub_cancel_left, smul_smul, div_mul_cancel₀ μ hR.ne']

/-- Two points in the same open main sector of `E` are not both in directions of points of `E`. -/
theorem hs_not_sameSector {c x q : P} {E : Finset P} (h : SameSector c E x q)
    (hq : ∃ e ∈ E, argAt c e = argAt c q) (hx : ∃ e ∈ E, argAt c e = argAt c x) : False := by
  obtain ⟨e1, he1, h1⟩ := hq
  obtain ⟨e2, he2, h2⟩ := hx
  rcases h with h | h
  · have := h e1 he1
    unfold cw at this
    rw [h1] at this
    exact lt_irrefl _ this
  · have := h e2 he2
    unfold cw at this
    rw [h2] at this
    exact lt_irrefl _ this

/-- The collinear Half-disk case A gives the oriented line. -/
theorem hs_line_exists {S : Finset P} (h2 : 1 < S.card) (hc : ¬ IsCentral S)
    (hA : ∃ v, IsPrincipalDir S v ∧ HalfCaseA S v) : ∃ v k, HalfShortLine S v k := by
  obtain ⟨v0, ⟨hv0, -⟩, hcol, s, hs, hscard⟩ := hA
  obtain ⟨p1, hp1, p2, hp2, hp12⟩ := Finset.one_lt_card.1 h2
  have hne : S.Nonempty := ⟨p1, hp1⟩
  have hsed := isSED_center hne
  have hn0 : 0 < ‖v0‖ := norm_pos_iff.2 hv0
  obtain ⟨v, hvdef⟩ : ∃ v : P, v = (-s / ‖v0‖) • v0 := ⟨_, rfl⟩
  have hvu : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hn0]
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hs1, one_div, inv_mul_cancel₀ hn0.ne']
  have hl : ∀ z ∈ S, cross v (z - center S) = 0 := fun z hz => by
    rw [hvdef, hs_cross_smul_left, hcol z hz, mul_zero]
  have hzl : ∀ z ∈ S, z = center S + dot v (z - center S) • v := fun z hz =>
    hs_on_line _ _ _ hvu (hl z hz)
  have hda : ∀ z ∈ S, dist z (center S) = |dot v (z - center S)| := fun z hz => by
    have h := hs_dist_line (center S) v (dot v (z - center S)) hvu
    rwa [← hzl z hz] at h
  have hR : 0 < radius S := by
    by_contra hR0
    have hR : radius S ≤ 0 := not_lt.1 hR0
    have e1 : p1 = center S := dist_le_zero.1 ((hsed.1 p1 hp1).trans hR)
    have e2 : p2 = center S := dist_le_zero.1 ((hsed.1 p2 hp2).trans hR)
    exact hp12 (e1.trans e2.symm)
  have hright : center S + radius S • v ∈ S := by
    by_contra hno
    apply rif_move hsed (d := (-1 : ℝ) • v)
    intro e he hde
    rw [hda e he] at hde
    rcases (abs_eq hR.le).1 hde with ha | ha
    · exfalso
      apply hno
      have h : e = center S + radius S • v := by
        have := hzl e he
        rw [ha] at this
        exact this
      rw [← h]
      exact he
    · rw [hs_dot_smul_left, ha]
      linarith
  have hleft : center S - radius S • v ∈ S := by
    by_contra hno
    apply rif_move hsed (d := v)
    intro e he hde
    rw [hda e he] at hde
    rcases (abs_eq hR.le).1 hde with ha | ha
    · rw [ha]
      exact hR
    · exfalso
      apply hno
      have h : e = center S - radius S • v := by
        have := hzl e he
        rw [ha, neg_smul, ← sub_eq_add_neg] at this
        exact this
      rw [← h]
      exact he
  have hray : rayPts S v (-1) = rayPts S v0 s := by
    unfold rayPts
    apply Finset.filter_congr
    intro z hz
    have e1 : -1 * dot v (z - center S) = s * dot v0 (z - center S) / ‖v0‖ := by
      rw [hvdef, hs_dot_smul_left]
      ring
    rw [e1, div_pos_iff_of_pos_right hn0, hl z hz, hcol z hz]
  have hlmem : center S - radius S • v ∈ rayPts S v (-1) := by
    unfold rayPts
    rw [Finset.mem_filter]
    refine ⟨hleft, hl _ hleft, ?_⟩
    rw [sub_sub_cancel_left, ← neg_smul, hs_dot_smul_right, hs_dot_self, hvu]
    linarith
  have hk1 : 1 ≤ (rayPts S v (-1)).card := Finset.card_pos.2 ⟨_, hlmem⟩
  have hk3 : (rayPts S v (-1)).card < 3 := by rw [hray]; exact hscard
  exact ⟨v, _,
    { unit_axis := hvu
      radius_pos := hR
      left_mem := hleft
      right_mem := hright
      on_line := fun x hx => ⟨_, hzl x hx⟩
      not_central := hc
      short_card := rfl
      short_size := by omega }⟩

/-- On the oriented line, a radial leg as in Lemma 5.3.4 is trivial: its nominal end and the
robot both point at robots of `SEC`, so they are not in the same open main sector. -/
theorem hs_leg_trivial {S : Finset P} {v : P} {k : ℕ} (hL : HalfShortLine S v k) {x d : P}
    (hx : x ∈ S) (hE : EarlyRadial S x d)
    (hSR : SameRay ℝ (d - center S) (x - center S)) : d = x := by
  by_contra hdx
  obtain ⟨hxc, hint, q, hq3, hdseg, hsec⟩ := hE
  obtain ⟨a, hxa⟩ := hL.on_line x hx
  have hxv : x - center S = a • v := by rw [sub_eq_iff_eq_add']; exact hxa
  have hR := hL.radius_pos
  have ha : a ≠ 0 := by
    rintro rfl
    apply hxc
    rw [hxa, zero_smul, add_zero]
  obtain ⟨l, -, hl⟩ := hSR.symm.exists_nonneg_left (sub_ne_zero.2 hxc)
  obtain ⟨α, β, -, -, hab, hd⟩ := hdseg
  have hβ : β ≠ 0 := by
    rintro rfl
    apply hdx
    rw [← hd]
    have : α = 1 := by linarith
    rw [this, one_smul, zero_smul, add_zero]
  have g1 : β • (q - center S) = ((l - α) * a) • v := by
    rw [mul_smul, ← hxv]
    linear_combination (norm := module) hd - hl - hab • center S
  have hq : q - center S = (β⁻¹ * ((l - α) * a)) • v := by
    rw [mul_smul, ← g1, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have hμ : β⁻¹ * ((l - α) * a) ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_eq_zero] at hq
    unfold OnSEC3 at hq3
    rw [hq, dist_self] at hq3
    linarith
  have hxR : dist x (center S) < radius S := by
    have := hint
    unfold InInt3 at this
    linarith
  have hpE : center S + radius S • v ∈ S.erase x := by
    refine Finset.mem_erase.2 ⟨fun h => ?_, hL.right_mem⟩
    rw [← h, hs_dist_line _ _ _ hL.unit_axis, abs_of_pos hR] at hxR
    exact lt_irrefl _ hxR
  have hmE : center S - radius S • v ∈ S.erase x := by
    refine Finset.mem_erase.2 ⟨fun h => ?_, hL.left_mem⟩
    rw [← h, hs_dist_sub _ _ _ hL.unit_axis, abs_of_pos hR] at hxR
    exact lt_irrefl _ hxR
  have hdir : ∀ (y : P) (μ : ℝ), μ ≠ 0 → y - center S = μ • v →
      ∃ e ∈ S.erase x, argAt (center S) e = argAt (center S) y := by
    intro y μ hμ hy
    rcases hs_dir (center S) v (radius S) μ hR hμ y hy with h | h
    · exact ⟨_, hpE, h.symm⟩
    · exact ⟨_, hmE, h.symm⟩
  exact hs_not_sameSector hsec (hdir q _ hμ hq) (hdir x a ha hxv)

theorem halfShort_disk_of_diameter {S : Finset P} {c v : P} {ρ : ℝ}
    (hv : ‖v‖ = 1) (hρ : 0 < ρ)
    (hl : c - ρ • v ∈ S) (hr : c + ρ • v ∈ S)
    (hdisk : ∀ x ∈ S, dist x c ≤ ρ) :
    center S = c ∧ radius S = ρ := by
  have hsed : IsSED S c ρ := by
    refine ⟨hdisk, fun c' ρ' h => ?_⟩
    have h1 := h _ hr
    have h2 := h _ hl
    have e1 := rif_dist_sq c' c v ρ
    have e2 := rif_dist_sq c' c v (-ρ)
    have hvv : dot v v = 1 := by rw [hs_dot_self, hv]; norm_num
    rw [neg_smul, ← sub_eq_add_neg] at e2
    rw [dist_comm] at h1 h2
    have h0 : 0 ≤ ρ' := le_trans dist_nonneg h1
    have s1 : dist c' (c + ρ • v) ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    have s2 : dist c' (c - ρ • v) ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
    rw [e1, hvv] at s1
    rw [e2, hvv] at s2
    have hsq : ρ ^ 2 ≤ ρ' ^ 2 := by nlinarith [sq_nonneg (dist c' c)]
    by_contra hlt0
    have hlt : ρ' < ρ := not_le.1 hlt0
    nlinarith
  have hu := isSED_unique (isSED_center ⟨_, hl⟩) hsed
  exact hu

theorem halfShort_initial {n : ℕ} (hn : 5 ≤ n) {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) {t : ℕ}
    (hI : Function.Injective (r.posAt t))
    (hc : ¬ IsCentral (cfgAt r t))
    (hA : ∃ v, IsPrincipalDir (cfgAt r t) v ∧ HalfCaseA (cfgAt r t) v)
    (hlegs : ∀ i, pcPend r t i = r.posAt t i ∨
      (EarlyRadial (cfgAt r t) (r.posAt t i) (pcPend r t i) ∧
        SameRay ℝ (pcPend r t i - center (cfgAt r t)) (r.posAt t i - center (cfgAt r t)))) :
    FrozenAt r t ∧ ∃ v k, HalfShortLine (cfgAt r t) v k := by
  obtain ⟨v, k, hL⟩ := hs_line_exists (by rw [rif_card r hI]; omega) hc hA
  refine ⟨(pc_frozen_iff r t).2 fun i => ?_, v, k, hL⟩
  rcases hlegs i with h | ⟨hE, hSR⟩
  · exact h
  · exact hs_leg_trivial hL (rif_mem r t i) hE hSR

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
