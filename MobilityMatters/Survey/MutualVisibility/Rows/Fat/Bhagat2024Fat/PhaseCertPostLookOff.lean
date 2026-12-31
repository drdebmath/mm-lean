module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertOffShared
public import MobilityMatters.Survey.MutualVisibility.Shared.DgAngle
public import MobilityMatters.Survey.MutualVisibility.Shared.DAlignsidePm1
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.UpAngleFeas
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLookS1Lead
public import Mathlib.Tactic.FinCases
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyOffAlign
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrLook
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertNoEntryPostMark
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertArrStepWinOff

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertPostLookOff (piece of #3821)

**Post-ready Look of an `off`/`mid` robot (stay, `vDest`, second-pivot, dodge-selection and align-selection branches of `offRule`) is safe**, case-free: the hypotheses are only `Inv` on the
prefix, `Entrants` and the arranged clause `PostQ` at the *Look* (ArrInvW + Win on the window), so
that case S1 (#3798) and case S2 (#3821) share it.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5 (auxiliary; selected robots stay half a radius out) | `far_inv`, `act_far` | PROVED |
| [Bhagat2024Fat] §3.7 (auxiliary; dodgers during the window) | `outermost`, `dod_inv`, `dodge_lead` | PROVED |
| [Bhagat2024Fat] §3.3–3.8 (after the first ready time) | `post_look_off` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookOff

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertOffShared

/-- The `0` coordinate of the two-coordinate point `(!₂[a, b] : P)` is `a`. -/
theorem d_v0 (a b : ℝ) : (!₂[a, b] : P) 0 = a := by simp
/-- The `1` coordinate of the two-coordinate point `(!₂[a, b] : P)` is `b`. -/
theorem d_v1 (a b : ℝ) : (!₂[a, b] : P) 1 = b := by simp

/-- The upward-move angle `upAngle p O κ`, measured from North, lies between `0` and `Real.pi / 8` for every position `p`, seen set `O` and side parameter `κ`; no hypothesis on `p`, `O` or `κ` is needed. -/
theorem d_angle (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    0 ≤ upAngle p O κ ∧ upAngle p O κ ≤ Real.pi / 8 := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.DgAngle.upAngle_mem_Icc p O κ

/-- For the upward destination `upDest p O t 3` with side `t = 1 ∨ t = -1`, the `1` coordinate is `p 1 + 3`, the `0` displacement has sign `t` (that is, `0 ≤ t * (upDest p O t 3 0 - p 0)`), and its square is less than `4`. -/
theorem d_up (p : P) (O : Finset (P × Col)) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    upDest p O t 3 1 = p 1 + 3 ∧ 0 ≤ t * (upDest p O t 3 0 - p 0) ∧
      (upDest p O t 3 0 - p 0) ^ 2 < 4 := by
  have ht2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨hα0, hα1⟩ := d_angle p O (-t)
  have hc : 0 < Real.cos (upAngle p O (-t)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsn : 0 ≤ Real.sin (upAngle p O (-t)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hc2 : 3 / 4 ≤ Real.cos (upAngle p O (-t)) ^ 2 := by
    have h2 : Real.cos (Real.pi / 3) ≤ Real.cos (2 * upAngle p O (-t)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at h2
    rw [Real.cos_sq]
    linarith
  have hsc := Real.sin_sq_add_cos_sq (upAngle p O (-t))
  unfold upDest
  split_ifs with h
  · rw [d_v0, d_v1]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hc.ne']
    · have e : t * (p 0 + t * (3 / Real.cos (upAngle p O (-t))) * Real.sin (upAngle p O (-t)) - p 0)
          = (t * t) * (3 / Real.cos (upAngle p O (-t)) * Real.sin (upAngle p O (-t))) := by ring
      rw [e, ht2, one_mul]
      exact mul_nonneg (div_nonneg (by norm_num) hc.le) hsn
    · have e : (p 0 + t * (3 / Real.cos (upAngle p O (-t))) * Real.sin (upAngle p O (-t)) - p 0) ^ 2
          = (t * t) * ((3 * Real.sin (upAngle p O (-t))) ^ 2 / Real.cos (upAngle p O (-t)) ^ 2) := by
        ring
      rw [e, ht2, one_mul, div_lt_iff₀ (by positivity)]
      nlinarith
  · rw [d_v0, d_v1]
    refine ⟨rfl, by simp, by simp⟩

/-- Clause (g): `5 < pY O - secY O`. -/
theorem d_gap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (x y : Fin k) (t₀ s : ℕ) (hA : ArrInv r x y t₀ s) (hent : Entrants r {x, y} s)
    (i : Fin k) (σ : ℝ) (hc : colAt r s i = cOff ∨ colAt r s i = cMid)
    (hT : TwoPiv (((gviewF (r.state s).seen i).image (fun z => (flipX σ z.1, z.2)))))
    (hsec : (flipX σ (r.posAt s i)) 1 =
      secY ((gviewF (r.state s).seen i).image (fun z => (flipX σ z.1, z.2)))) :
    5 < pY ((gviewF (r.state s).seen i).image (fun z => (flipX σ z.1, z.2))) -
      secY ((gviewF (r.state s).seen i).image (fun z => (flipX σ z.1, z.2))) := by
  set O := (gviewF (r.state s).seen i).image (fun z => (flipX σ z.1, z.2)) with hO
  obtain ⟨_, hpiv, _, hdodge, _⟩ := hA
  obtain ⟨_, _, hxY, hyY, _⟩ := hpiv
  have hlow : r.posAt s i 1 + 5 < lpY r x t₀ := by
    rcases hdodge.1 i hc with h | ⟨h, _⟩ <;> linarith
  have hne : (pivs O).Nonempty := by
    rw [← Finset.card_pos, hT.1]; norm_num
  obtain ⟨z, hz⟩ := hne
  have hzO : z ∈ O := (Finset.mem_filter.1 hz).1
  have hzc : z.2 ∈ pivFam := (Finset.mem_filter.1 hz).2
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hzO
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hw
  have hl : l = x ∨ l = y := by
    by_contra hn
    push Not at hn
    have hnot : l ∉ ({x, y} : Finset (Fin k)) := by simp [hn.1, hn.2]
    exact hent s le_rfl l hnot (Finset.mem_union_right _ hzc)
  have hzY : (flipX σ ((r.state s).seen l).1) 1 = lpY r x t₀ := by
    refine (flip_apply1 σ _).trans ?_
    change r.posAt s l 1 = _
    rcases hl with rfl | rfl
    · exact hxY
    · exact hyY
  have hle : (flipX σ ((r.state s).seen l).1) 1 ≤ pY O := by
    unfold pY
    split_ifs with h
    · exact Finset.le_sup' (fun z : P × Col => z.1 1) hz
    · exact absurd ⟨_, hz⟩ h
  rw [← hsec]
  have h1 := flip_apply1 σ (r.posAt s i)
  linarith

/-- No robot lies strictly between `c l 1` and `Y_top` when `c l 1 + 5 < Y_top` and every seen
robot below `Y_top` is at or below `c l 1`. -/
theorem d_no_between {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (l : Fin k) (Y_top : ℝ) (hgap : c l 1 + 5 < Y_top)
    (hsee : ∀ f, f ≠ l → c f 1 < Y_top → SeesFatBoundary c l f → c f 1 ≤ c l 1) :
    ∀ z : Fin k, ¬ (c l 1 < c z 1 ∧ c z 1 < Y_top) := by
  classical
  intro z ⟨hz1, hz2⟩
  have hzl : z ≠ l := by rintro rfl; linarith
  set δ : ℝ := min (1 / 2) (min (c z 1 - c l 1) (Y_top - c z 1))
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (sub_pos.mpr hz1) (sub_pos.mpr hz2))
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδz : δ ≤ c z 1 - c l 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδY : δ ≤ Y_top - c z 1 := (min_le_right _ _).trans (min_le_right _ _)
  set p : P := !₂[c l 0, c l 1 + 1]
  have hp0 : p 0 = c l 0 := by simp [p]
  have hp1 : p 1 = c l 1 + 1 := by simp [p]
  set Y : ℝ := if c z 1 ≤ Y_top - 2 then c z 1 + 1 - δ / 2 else c z 1 - 1 + δ / 2 with hYdef
  have hYp : p 1 < Y := by
    rw [hp1, hYdef]
    split_ifs <;> linarith
  have hYtop : Y ≤ Y_top - 1 - δ / 2 := by
    rw [hYdef]
    split_ifs with h <;> linarith
  let bad : Fin k × Fin k → ℝ := fun ab =>
    ((c ab.1 0 + c ab.2 0) / 2 - p 0) * (Y - p 1) / ((c ab.1 1 + c ab.2 1) / 2 - p 1)
      - c z 0 + p 0
  obtain ⟨s, hs, hsbad⟩ :=
    (Set.Icc_infinite (show (0 : ℝ) < δ / 2 by linarith)).exists_notMem_finset
      (Finset.univ.image bad)
  set q : P := !₂[c z 0 + s, Y]
  have hq0 : q 0 = c z 0 + s := by simp [q]
  have hq1 : q 1 = Y := by simp [q]
  have hqz : dist q (c z) ≤ 1 := by
    apply (pc_unit_sq q (c z)).2
    rw [hq0, hq1, hYdef]
    have hm : 0 ≤ (δ / 2 - s) * (δ / 2 + s) :=
      mul_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hδ0, hs.1])
    have hδm : 0 ≤ δ * (1 - δ) := mul_nonneg hδ0.le (by linarith)
    split_ifs <;> nlinarith only [hm, hδm, hδ0]
  set L : ℝ → P := fun t => p + t • (q - p)
  have hLi : ∀ t idx, L t idx = p idx + t * (q idx - p idx) := by intro t idx; simp [L]
  have hLc : Continuous L := by fun_prop
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ m : Fin k, ⋃ (_ : m ≠ l), {t | dist (L t) (c m) ≤ 1}
  have hUcl : IsClosed (⋃ m : Fin k, ⋃ (_ : m ≠ l), {t | dist (L t) (c m) ≤ 1}) :=
    isClosed_iUnion_of_finite fun m => isClosed_iUnion_of_finite fun _ =>
      isClosed_le (hLc.dist continuous_const) continuous_const
  have hSc : IsCompact S := isCompact_Icc.inter_right hUcl
  have hmemS : ∀ t, t ∈ S ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ m, m ≠ l ∧ dist (L t) (c m) ≤ 1 := by
    intro t; simp [S]
  have hL0 : L 0 = p := by simp [L]
  have hL1 : L 1 = q := by simp [L]
  have hSn : S.Nonempty :=
    ⟨1, (hmemS 1).2 ⟨⟨zero_le_one, le_rfl⟩, z, hzl, by simpa only [hL1] using hqz⟩⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isMinOn hSn continuous_id.continuousOn
  obtain ⟨hτI, f, hfl, hzf⟩ := (hmemS τ).1 hτS
  set w := L τ with hwdef
  have hfirst : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ m, m ≠ l →
      dist (L t) (c m) ≤ 1 → t = τ := by
    intro t ht m hml hb
    exact le_antisymm ht.2 (hτmin ((hmemS t).2 ⟨⟨ht.1, ht.2.trans hτI.2⟩, m, hml, hb⟩))
  have huniq : ∀ m, m ≠ l → m ≠ f → ¬ dist w (c m) ≤ 1 := by
    intro m hml hmf hbm
    have h2 : 2 ≤ dist (c f) (c m) := hsep f m hmf.symm
    obtain ⟨hm0, hm1⟩ := pc_two_balls hzf hbm h2
    have hτpos : τ ≠ 0 := by
      intro h0
      have hpf : dist w (c f) ≤ 1 := hzf
      have hpm : dist w (c m) ≤ 1 := hbm
      have hwp : w = p := by rw [hwdef, h0, hL0]
      have hpl : dist p (c l) ^ 2 = 1 := by rw [pc_dist_sq]; simp [p]
      have h1 : 4 ≤ dist (c l) (c f) ^ 2 := by
        have := hsep l f hfl.symm; nlinarith only [this, dist_nonneg (x := c l) (y := c f)]
      have h2' : 4 ≤ dist (c l) (c m) ^ 2 := by
        have := hsep l m hml.symm; nlinarith only [this, dist_nonneg (x := c l) (y := c m)]
      have hf_sq := (pc_unit_sq w (c f)).1 hpf
      have hm_sq := (pc_unit_sq w (c m)).1 hpm
      rw [hwp] at hm0 hm1 hf_sq hm_sq
      rw [pc_dist_sq] at h1 h2' hpl
      have hid : ((c l 0 - c f 0) ^ 2 + (c l 1 - c f 1) ^ 2) +
          ((c l 0 - c m 0) ^ 2 + (c l 1 - c m 1) ^ 2) =
          2 * ((p 0 - c l 0) ^ 2 + (p 1 - c l 1) ^ 2) +
          ((p 0 - c f 0) ^ 2 + (p 1 - c f 1) ^ 2) +
          ((p 0 - c m 0) ^ 2 + (p 1 - c m 1) ^ 2) := by
        rw [hm0, hm1]; ring
      linarith only [h1, h2', hpl, hf_sq, hm_sq, hid]
    have hτp : 0 < τ := lt_of_le_of_ne hτI.1 hτpos.symm
    have hw1 : w 1 = p 1 + τ * (Y - p 1) := by rw [hwdef, hLi, hq1]
    have hw0 : w 0 = p 0 + τ * (c z 0 + s - p 0) := by rw [hwdef, hLi, hq0]
    have hnum : (c f 1 + c m 1) / 2 - p 1 ≠ 0 := by
      rw [← hm1, hw1, add_sub_cancel_left]
      exact (mul_pos hτp (sub_pos.mpr hYp)).ne'
    have hτeq : τ * (Y - p 1) = (c f 1 + c m 1) / 2 - p 1 := by linarith only [hm1, hw1]
    have hx : τ * (c z 0 + s - p 0) = (c f 0 + c m 0) / 2 - p 0 := by linarith only [hm0, hw0]
    have hne_Yp : Y - p 1 ≠ 0 := (sub_pos.mpr hYp).ne'
    have hbad_eq : bad (f, m) = s := by
      dsimp only [bad]
      have h1 : (((c f 0 + c m 0) / 2 - p 0) * (Y - p 1)) =
          ((c z 0 + s - p 0) * ((c f 1 + c m 1) / 2 - p 1)) := by
        have : τ * (((c f 0 + c m 0) / 2 - p 0) * (Y - p 1)) =
            τ * ((c z 0 + s - p 0) * ((c f 1 + c m 1) / 2 - p 1)) := by
          rw [← hx, ← hτeq]; ring
        exact mul_left_cancel₀ hτp.ne' this
      have hdiv : (((c f 0 + c m 0) / 2 - p 0) * (Y - p 1)) / ((c f 1 + c m 1) / 2 - p 1) =
          c z 0 + s - p 0 := (div_eq_iff hnum).2 h1
      linarith only [hdiv]
    exact hsbad (Finset.mem_image.2 ⟨(f, m), Finset.mem_univ _, hbad_eq⟩)
  -- Check `f` sees `l`? Wait: `w` is on `sphere (c l) 1`? No, we need `l` to see `f`!
  -- Actually `segment p w` misses all `m ≠ l, f`, and at `w` we shrink or extend to `sphere (c l) 1` and `sphere (c f) 1`!
  have hw1_ge : p 1 ≤ w 1 := by
    rw [hwdef, hLi, hq1]
    have : 0 ≤ τ * (Y - p 1) := mul_nonneg hτI.1 (sub_nonneg.mpr hYp.le)
    linarith
  have hw1_le : w 1 ≤ Y := by
    rw [hwdef, hLi, hq1]
    have : τ * (Y - p 1) ≤ 1 * (Y - p 1) := mul_le_mul_of_nonneg_right hτI.2 (sub_nonneg.mpr hYp.le)
    linarith
  have hcf_gt : c l 1 < c f 1 := by
    by_contra hle
    push Not at hle
    have hsq := (pc_unit_sq w (c f)).1 hzf
    by_cases hτ0 : τ = 0
    · have hwp : w = p := by rw [hwdef, hτ0, hL0]
      have hsep_lf := pc_sep_sq (hsep l f hfl.symm)
      rw [hwp, hp0, hp1] at hsq
      nlinarith
    · have hτp : 0 < τ := lt_of_le_of_ne hτI.1 (Ne.symm hτ0)
      have hw1_gt : p 1 < w 1 := by
        rw [hwdef, hLi, hq1]
        linarith [mul_pos hτp (sub_pos.mpr hYp)]
      have : 1 < w 1 - c f 1 := by rw [hp1] at hw1_gt; linarith
      nlinarith [sq_nonneg (w 0 - c f 0)]
  have hcf_lt : c f 1 < Y_top := by
    by_contra hge
    push Not at hge
    have hsq := (pc_unit_sq w (c f)).1 hzf
    have : 1 < c f 1 - w 1 := by linarith
    nlinarith [sq_nonneg (w 0 - c f 0)]
  -- Now prove `SeesFatBoundary c l f` using `p ∈ sphere (c l) 1` and `w ∈ closedBall (c f) 1`!
  have hp_sph : p ∈ Metric.sphere (c l) 1 := by
    rw [Metric.mem_sphere]
    have hsq : dist p (c l) ^ 2 = 1 := by rw [pc_dist_sq]; simp [p]
    nlinarith [dist_nonneg (x := p) (y := c l)]
  have hmiss : ∀ m, m ≠ l → m ≠ f → segment ℝ p w ∩ Metric.closedBall (c m) 1 = ∅ := by
    intro m hml hmf
    rw [Set.eq_empty_iff_forall_notMem]
    rintro u ⟨hu, hum⟩
    rw [Metric.mem_closedBall] at hum
    obtain ⟨t, ht, htu⟩ := pc_segment_parameter p w u hu
    obtain ⟨ht0, ht1⟩ := ht
    subst htu
    have hLt : p + t • (w - p) = L (t * τ) := by
      rw [hwdef]; ext idx; simp [L]; ring
    rw [hLt] at hum
    have htτ : t * τ ∈ Set.Icc (0 : ℝ) τ :=
      ⟨mul_nonneg ht0 hτI.1, mul_le_of_le_one_left hτI.1 ht1⟩
    have heq := hfirst (t * τ) htτ m hml hum
    rw [heq, ← hwdef] at hum
    exact huniq m hml hmf hum
  -- `w` is in `closedBall (c f) 1`; if `w = c f`, impossible since `p ≠ c f`; actually `SeesFatBoundary` needs a point on `sphere (c f) 1`, which we get by moving `w` along `segment p w`? Wait: `w` is the FIRST point of `segment p q` in `closedBall (c f) 1`!
  -- Wait: if `τ > 0`, `dist w (c f) = 1`! If `τ = 0`, `w = p`, and `dist p (c l) = 1`, `dist (c l) (c f) ≥ 2` forces `dist p (c f) = 1`!
  have hwf_sph : w ∈ Metric.sphere (c f) 1 := by
    rw [Metric.mem_sphere]
    refine le_antisymm hzf ?_
    by_contra hlt
    push Not at hlt
    by_cases hτ0 : τ = 0
    · have hwp : w = p := by rw [hwdef, hτ0, hL0]
      have hp_dist : dist p (c l) = 1 := Metric.mem_sphere.1 hp_sph
      have hlf : 2 ≤ dist (c l) (c f) := hsep l f hfl.symm
      linarith [dist_triangle (c l) p (c f), dist_comm p (c l), hwp ▸ hlt]
    · have hτp : 0 < τ := lt_of_le_of_ne hτI.1 (Ne.symm hτ0)
      have hcont : Continuous (fun t => dist (L t) (c f)) := hLc.dist continuous_const
      have hball : ∃ t < τ, 0 ≤ t ∧ dist (L t) (c f) ≤ 1 := by
        obtain ⟨δ', hδ'0, hδ'⟩ := Metric.continuous_iff.1 hcont τ (1 - dist w (c f)) (by linarith)
        set t := max 0 (τ - δ' / 2)
        refine ⟨t, max_lt hτp (by linarith), le_max_left _ _, ?_⟩
        have hdt : dist t τ < δ' := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (max_le hτI.1 (by linarith)))]
          have : τ - t ≤ δ' / 2 := by linarith [le_max_right 0 (τ - δ' / 2)]
          linarith
        have := hδ' t hdt
        rw [Real.dist_eq] at this
        linarith [(le_abs_self _).trans this.le]
      obtain ⟨t, htτ, ht0, htb⟩ := hball
      exact htτ.ne (hfirst t ⟨ht0, htτ.le⟩ f hfl htb)
  have hsee_f : SeesFatBoundary c l f := ⟨p, hp_sph, w, hwf_sph, hmiss⟩
  have := hsee f hfl hcf_lt hsee_f
  linarith

/-- If `c j 1 < c i 1` and `i` does not see `j`, some third robot `f` lies strictly above `c j 1`
(and at or below `c i 1` when `d_no_between` holds). -/
theorem d_hides_y {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i j : Fin k) (hij : c j 1 < c i 1) (hns : ¬ SeesFatBoundary c i j) :
    ∃ f, f ≠ i ∧ f ≠ j ∧ c j 1 < c f 1 := by
  set p : P := !₂[c i 0, c i 1 + 1]
  set q : P := !₂[c j 0, c j 1 + 1]
  have hp : p ∈ Metric.sphere (c i) 1 := by
    rw [Metric.mem_sphere]
    have hsq : dist p (c i) ^ 2 = 1 := by rw [pc_dist_sq]; simp [p]
    nlinarith [dist_nonneg (x := p) (y := c i)]
  have hq : q ∈ Metric.sphere (c j) 1 := by
    rw [Metric.mem_sphere]
    have hsq : dist q (c j) ^ 2 = 1 := by rw [pc_dist_sq]; simp [q]
    nlinarith [dist_nonneg (x := q) (y := c j)]
  have hne : ¬ (∀ m, m ≠ i → m ≠ j → segment ℝ p q ∩ Metric.closedBall (c m) 1 = ∅) := by
    intro h
    exact hns ⟨p, hp, q, hq, h⟩
  push Not at hne
  obtain ⟨f, hfi, hfj, hne_emp⟩ := hne
  obtain ⟨w, hw_seg, hw_ball⟩ := hne_emp
  rw [Metric.mem_closedBall] at hw_ball
  obtain ⟨u, hu, rfl⟩ := pc_segment_parameter p q w hw_seg
  obtain ⟨hu0, hu1⟩ := hu
  refine ⟨f, hfi, hfj, ?_⟩
  by_contra hle
  push Not at hle
  have hsq := (pc_unit_sq (p + u • (q - p)) (c f)).1 hw_ball
  by_cases hu_eq : u = 1
  · subst hu_eq
    have hpt : p + (1 : ℝ) • (q - p) = q := by simp
    have hq0 : q 0 = c j 0 := by simp [q]
    have hq1 : q 1 = c j 1 + 1 := by simp [q]
    rw [hpt, hq0, hq1] at hsq
    have hsep_jf := pc_sep_sq (hsep j f hfj.symm)
    nlinarith only [hsq, hsep_jf, hle]
  · have hu_lt : u < 1 := lt_of_le_of_ne hu1 hu_eq
    have hw1 : (p + u • (q - p)) 1 = c i 1 + 1 + u * (c j 1 - c i 1) := by
      simp [p, q]
    have hw1_gt : c j 1 + 1 < (p + u • (q - p)) 1 := by
      rw [hw1]
      nlinarith only [sub_pos.mpr hij, hu_lt]
    have h1 : 1 < (p + u • (q - p)) 1 - c f 1 := by linarith only [hw1_gt, hle]
    nlinarith only [hsq, h1]

/-- If `s = 1 ∨ s = -1`, `z` is at or below `p` in the `1` coordinate (`z 1 ≤ p 1`), strictly on the `s` side of `p` in the `0` coordinate (`0 < s * (z 0 - p 0)`), separated from `p` by `2 ≤ dist z p`, and some `f ∈ awayLowS p O (-s)` bounds the depression of `z` from below, then the displacement `upDest p O s 3 - p` has non-positive dot product with `z - p`. -/
theorem d_awayLowS_dot {p z : P} {O : Finset (P × Col)} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hz_y : z 1 ≤ p 1) (hz_x : 0 < s * (z 0 - p 0)) (hsep : 2 ≤ dist z p)
    (hf : ∃ f ∈ awayLowS p O (-s), (z 1 - p 1) / dist z p ≤ (f.1 1 - p 1) / dist f.1 p) :
    (upDest p O s 3 0 - p 0) * (z 0 - p 0) + (upDest p O s 3 1 - p 1) * (z 1 - p 1) ≤ 0 := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold upDest
  split_ifs with htouch
  · rw [d_v0, d_v1]
    set α := upAngle p O (-s)
    obtain ⟨hα0, hα1⟩ := d_angle p O (-s)
    have hcos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin : 0 ≤ Real.sin α :=
      Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
    obtain ⟨f, hf_mem, hf_le⟩ := hf
    have hA : (awayLowS p O (-s)).Nonempty := ⟨f, hf_mem⟩
    set M := (awayLowS p O (-s)).sup' hA (fun x => (x.1 1 - p 1) / dist x.1 p)
    have hM_ge : (z 1 - p 1) / dist z p ≤ M :=
      hf_le.trans (Finset.le_sup' (fun x : P × Col => (x.1 1 - p 1) / dist x.1 p) hf_mem)
    have hM_le : M ≤ 0 := by
      rw [Finset.sup'_le_iff]
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') dist_nonneg
    have hdz : 0 < dist z p := by linarith
    set Mz := (z 1 - p 1) / dist z p
    have hMz_le : Mz ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz_y) hdz.le
    have hMz_sq : Mz ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), pc_dist_sq]
      nlinarith [sq_nonneg (z 0 - p 0)]
    have hM_sq : M ^ 2 ≤ 1 := by nlinarith
    set θ := Real.arccos (Real.sqrt (1 - M ^ 2))
    have hα_eq : α = θ / 4 := by
      dsimp only [α, θ]
      unfold upAngle
      split_ifs
      rfl
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
    have hθ1 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg _)
    have hcosθ : Real.cos θ = Real.sqrt (1 - M ^ 2) :=
      Real.cos_arccos (by linarith [Real.sqrt_nonneg (1 - M ^ 2)])
        (Real.sqrt_le_one.2 (by linarith [sq_nonneg M]))
    have hsinθ : Real.sin θ = -M := by
      have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
      have hs2' : Real.sin θ ^ 2 = (-M) ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ
        rw [hcosθ, Real.sq_sqrt (by linarith)] at this
        linarith
      nlinarith
    have hzx : s * (z 0 - p 0) = dist z p * Real.sqrt (1 - Mz ^ 2) := by
      have hsq : (s * (z 0 - p 0)) ^ 2 = (dist z p * Real.sqrt (1 - Mz ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), mul_sub, mul_one]
        have : dist z p ^ 2 * Mz ^ 2 = (z 1 - p 1) ^ 2 := by
          dsimp only [Mz]; field_simp [hdz.ne']
        rw [this, pc_dist_sq]
        linear_combination (z 0 - p 0) ^ 2 * hs2
      nlinarith [mul_nonneg hdz.le (Real.sqrt_nonneg (1 - Mz ^ 2))]
    have hzy : z 1 - p 1 = dist z p * Mz := by
      dsimp only [Mz]; field_simp [hdz.ne']
    have hsqrt_le : Real.sqrt (1 - Mz ^ 2) ≤ Real.cos θ := by
      rw [hcosθ]
      apply Real.sqrt_le_sqrt
      nlinarith
    have htrig : Real.sin α * Real.sqrt (1 - Mz ^ 2) + Real.cos α * Mz ≤ 0 := by
      calc Real.sin α * Real.sqrt (1 - Mz ^ 2) + Real.cos α * Mz
          ≤ Real.sin α * Real.cos θ + Real.cos α * M := by
            nlinarith
        _ = Real.sin (α - θ) := by
            rw [Real.sin_sub, hsinθ]; ring
        _ = -Real.sin (3 * θ / 4) := by
            rw [hα_eq, show θ / 4 - θ = -(3 * θ / 4) by ring, Real.sin_neg]
        _ ≤ 0 := by
            linarith [Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ 3 * θ / 4 by linarith)
              (show 3 * θ / 4 ≤ Real.pi by linarith [Real.pi_pos])]
    have hdot_eq : (p 0 + s * (3 / Real.cos α) * Real.sin α - p 0) * (z 0 - p 0) +
        (p 1 + 3 / Real.cos α * Real.cos α - p 1) * (z 1 - p 1) =
        (3 * dist z p / Real.cos α) * (Real.sin α * Real.sqrt (1 - Mz ^ 2) + Real.cos α * Mz) := by
      have h1 : p 1 + 3 / Real.cos α * Real.cos α - p 1 = 3 := by
        rw [div_mul_cancel₀ _ hcos.ne']; ring
      rw [h1, add_sub_cancel_left]
      have h2 : s * (3 / Real.cos α) * Real.sin α * (z 0 - p 0) =
          (3 / Real.cos α) * Real.sin α * (s * (z 0 - p 0)) := by ring
      rw [h2, hzx, hzy]
      field_simp [hcos.ne']
    rw [hdot_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hcos.le) htrig
  · rw [d_v0, d_v1]
    simp only [sub_self, zero_mul, add_sub_cancel_left, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hz_y)

/-- If `z ≠ l` is at or below `c l 1` and strictly on side `s` of `c l`, then `l` sees some
robot `f ≠ l` at or below `c l 1` and strictly on side `s` with at least as small a depression. -/
theorem d_seen_below_of_outward {k : ℕ} (c : Fin k → P)
    (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (l z : Fin k) (Y_top s : ℝ) (hs : s = 1 ∨ s = -1)
    (hgap : c l 1 + 5 < Y_top)
    (hnobet : ∀ w, ¬ (c l 1 < c w 1 ∧ c w 1 < Y_top))
    (hzy : c z 1 ≤ c l 1) (hzx : 0 < s * (c z 0 - c l 0)) :
    ∃ f, f ≠ l ∧ c f 1 ≤ c l 1 ∧ 0 < s * (c f 0 - c l 0) ∧ SeesFatBoundary c l f ∧
      (c z 1 - c l 1) / dist (c z) (c l) ≤ (c f 1 - c l 1) / dist (c f) (c l) := by
  classical
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hzl : z ≠ l := by rintro rfl; linarith
  have hD2 : 2 ≤ dist (c z) (c l) := hsep z l hzl
  set D : ℝ := dist (c z) (c l)
  have hD0 : 0 < D := by linarith
  set dx : ℝ := s * (c z 0 - c l 0)
  set dy : ℝ := c z 1 - c l 1
  have hD_sq : dx ^ 2 + dy ^ 2 = D ^ 2 := by
    have : dx ^ 2 = (c z 0 - c l 0) ^ 2 := by
      dsimp only [dx]; linear_combination (c z 0 - c l 0) ^ 2 * hs2
    rw [this, show D ^ 2 = dist (c z) (c l) ^ 2 by rfl, pc_dist_sq]
  set n : P := !₂[-s * dy / D, dx / D]
  set u : P := !₂[(c z 0 - c l 0) / D, dy / D]
  have hn0 : n 0 = -s * dy / D := by simp [n]
  have hn1 : n 1 = dx / D := by simp [n]
  have hu0 : u 0 = (c z 0 - c l 0) / D := by simp [u]
  have hu1 : u 1 = dy / D := by simp [u]
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    rw [hn0, hn1]
    have : (-s * dy / D) ^ 2 + (dx / D) ^ 2 = (s * s * dy ^ 2 + dx ^ 2) / D ^ 2 := by ring
    rw [this, hs2, one_mul, add_comm, hD_sq, div_self (pow_ne_zero 2 hD0.ne')]
  have hdot : ∀ w : P, (w 0 - c l 0) * n 0 + (w 1 - c l 1) * n 1 =
      (s * (w 0 - c l 0) * (-dy) + (w 1 - c l 1) * dx) / D := by
    intro w; rw [hn0, hn1]; ring
  have hdot_u : u 0 * n 0 + u 1 * n 1 = 0 := by
    rw [hu0, hu1, hn0, hn1]; ring
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [hu0, hu1]
    have : ((c z 0 - c l 0) / D) ^ 2 + (dy / D) ^ 2 =
        ((c z 0 - c l 0) ^ 2 + dy ^ 2) / D ^ 2 := by ring
    rw [this, ← pc_dist_sq (c z) (c l), div_self (pow_ne_zero 2 hD0.ne')]
  let gap_m : Fin k → ℝ := fun m => (c l 0 - c m 0) * n 0 + (c l 1 - c m 1) * n 1
  set PosM := Finset.univ.filter (fun m : Fin k => 0 < gap_m m)
  obtain ⟨ε, hε0, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ m, 0 < gap_m m → ε ≤ gap_m m := by
    by_cases hP : PosM.Nonempty
    · refine ⟨PosM.inf' hP gap_m, ?_, fun m hm => Finset.inf'_le _ (by simp [PosM, hm])⟩
      rw [Finset.lt_inf'_iff]
      intro m hm
      exact (Finset.mem_filter.1 hm).2
    · refine ⟨1, one_pos, fun m hm => (hP ⟨m, by simp [PosM, hm]⟩).elim⟩
  set δ : ℝ := min (1 / 2) ε
  have hδ0 : 0 < δ := lt_min (by norm_num) hε0
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδe : δ ≤ ε := min_le_right _ _
  set p : P := c l + n
  have hp_sph : p ∈ Metric.sphere (c l) 1 := by
    rw [Metric.mem_sphere]
    have hsq : dist p (c l) ^ 2 = 1 := by
      rw [pc_dist_sq]; simp only [p, PiLp.add_apply, add_sub_cancel_left, hn_sq]
    nlinarith [dist_nonneg (x := p) (y := c l)]
  let bad : Fin k × Fin k → ℝ := fun ab =>
    let mid : P := !₂[(c ab.1 0 + c ab.2 0) / 2, (c ab.1 1 + c ab.2 1) / 2]
    let t0 : ℝ := -2 * ((mid 0 - p 0) * n 0 + (mid 1 - p 1) * n 1) / δ
    D - ((mid 0 - p 0) * u 0 + (mid 1 - p 1) * u 1) / t0
  obtain ⟨r, hr, hrbad⟩ :=
    (Set.Icc_infinite (show (0 : ℝ) < δ / 2 by linarith)).exists_notMem_finset
      (Finset.univ.image bad)
  set q : P := c z + (1 - δ / 2) • n - r • u
  have hqz : dist q (c z) ≤ 1 := by
    apply (pc_unit_sq q (c z)).2
    have hq0 : q 0 - c z 0 = (1 - δ / 2) * n 0 - r * u 0 := by simp [q]; ring
    have hq1 : q 1 - c z 1 = (1 - δ / 2) * n 1 - r * u 1 := by simp [q]; ring
    rw [hq0, hq1]
    have hid : ((1 - δ / 2) * n 0 - r * u 0) ^ 2 + ((1 - δ / 2) * n 1 - r * u 1) ^ 2 =
        (1 - δ / 2) ^ 2 * (n 0 ^ 2 + n 1 ^ 2) - 2 * (1 - δ / 2) * r * (u 0 * n 0 + u 1 * n 1) +
        r ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
    rw [hid, hn_sq, hdot_u, hu_sq]
    have hr2 : r ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith only [hr.1, hr.2]
    nlinarith only [hr2, hδ0, hδ1]
  set L : ℝ → P := fun t => p + t • (q - p)
  have hLc : Continuous L := by fun_prop
  set S : Set ℝ := Set.Icc 0 1 ∩ ⋃ m : Fin k, ⋃ (_ : m ≠ l), {t | dist (L t) (c m) ≤ 1}
  have hUcl : IsClosed (⋃ m : Fin k, ⋃ (_ : m ≠ l), {t | dist (L t) (c m) ≤ 1}) :=
    isClosed_iUnion_of_finite fun m => isClosed_iUnion_of_finite fun _ =>
      isClosed_le (hLc.dist continuous_const) continuous_const
  have hSc : IsCompact S := isCompact_Icc.inter_right hUcl
  have hmemS : ∀ t, t ∈ S ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ m, m ≠ l ∧ dist (L t) (c m) ≤ 1 := by
    intro t; simp [S]
  have hL0 : L 0 = p := by simp [L]
  have hL1 : L 1 = q := by simp [L]
  have hSn : S.Nonempty :=
    ⟨1, (hmemS 1).2 ⟨⟨zero_le_one, le_rfl⟩, z, hzl, by simpa only [hL1] using hqz⟩⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isMinOn hSn continuous_id.continuousOn
  obtain ⟨hτI, f, hfl, hzf⟩ := (hmemS τ).1 hτS
  set w := L τ with hwdef
  have hfirst : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ m, m ≠ l →
      dist (L t) (c m) ≤ 1 → t = τ := by
    intro t ht m hml hb
    exact le_antisymm ht.2 (hτmin ((hmemS t).2 ⟨⟨ht.1, ht.2.trans hτI.2⟩, m, hml, hb⟩))
  have hτpos : τ ≠ 0 := by
    intro h0
    have hwp : w = p := by rw [hwdef, h0, hL0]
    have hpf : dist p (c f) ≤ 1 := by rwa [← hwp]
    have hpl : dist p (c l) = 1 := Metric.mem_sphere.1 hp_sph
    -- Wait: could `dist p (c f) ≤ 1` when `τ = 0`? Only if `c f = c l + 2 n`, so `gap_m f = -2 < 0`, which means `0 < s * (c f 0 - c l 0)` and `c f 1 ≤ c l 1`... wait: if `c f = c l + 2 n`, then `c f 1 = c l 1 + 2 * dx / D > c l 1`!
    -- Wait: `c f 1 ≤ c l 1` or `c f 1 ≥ Y_top`! If `c f = c l + 2 n`, `c f 1 ∈ (c l 1, c l 1 + 2] ⊆ (c l 1, Y_top)`, contradicting `hnobet`!
    have hcf_y : c f 1 ≤ c l 1 ∨ Y_top ≤ c f 1 := by
      by_contra h
      push Not at h
      exact hnobet f ⟨h.1, h.2⟩
    rcases hcf_y with hcf_le | hcf_ge
    · have hp1 : p 1 = c l 1 + dx / D := by simp [p, hn1]
      have hdx_pos : 0 < dx / D := div_pos hzx hD0
      have hsq := (pc_unit_sq p (c f)).1 hpf
      have hsep_lf := pc_sep_sq (hsep l f hfl.symm)
      have hpl_sq : (p 0 - c l 0) ^ 2 + (p 1 - c l 1) ^ 2 = 1 := by
        simp only [p, PiLp.add_apply, add_sub_cancel_left, hn_sq]
      have hcf_eq : p 1 - c f 1 = -(p 1 - c l 1) := by
        have hzero : (p 0 - c l 0 + (p 0 - c f 0)) ^ 2 + (p 1 - c l 1 + (p 1 - c f 1)) ^ 2 ≤ 0 := by
          have hid : (c l 0 - c f 0) ^ 2 + (c l 1 - c f 1) ^ 2 =
              ((p 0 - c f 0) - (p 0 - c l 0)) ^ 2 + ((p 1 - c f 1) - (p 1 - c l 1)) ^ 2 := by ring
          nlinarith only [hsq, hsep_lf, hpl_sq, hid]
        have : p 1 - c l 1 + (p 1 - c f 1) = 0 := by
          nlinarith only [hzero, sq_nonneg (p 0 - c l 0 + (p 0 - c f 0)),
            sq_nonneg (p 1 - c l 1 + (p 1 - c f 1))]
        linarith only [this]
      have : c f 1 = c l 1 + 2 * (dx / D) := by
        have hp1' : p 1 - c l 1 = dx / D := by simp [p, hn1]
        linarith only [hcf_eq, hp1']
      linarith only [this, hcf_le, hdx_pos]
    · have hp1 : p 1 ≤ c l 1 + 1 := by
        have : n 1 ≤ 1 := by nlinarith only [hn_sq]
        simp only [p, PiLp.add_apply]; linarith
      have hsq := (pc_unit_sq p (c f)).1 hpf
      have : 1 < c f 1 - p 1 := by linarith
      nlinarith only [hsq, this]
  have hτp : 0 < τ := lt_of_le_of_ne hτI.1 hτpos.symm
  have hw_n : (w 0 - c l 0) * n 0 + (w 1 - c l 1) * n 1 = 1 - τ * (δ / 2) := by
    have hqn : (q 0 - p 0) * n 0 + (q 1 - p 1) * n 1 = -(δ / 2) := by
      have hqu : q - p = (c z - c l) - (δ / 2) • n - r • u := by
        ext idx; simp [q, p]; ring
      have hczn : (c z 0 - c l 0) * n 0 + (c z 1 - c l 1) * n 1 = 0 := by
        rw [hn0, hn1]; ring
      have hq0 : q 0 - p 0 = (c z 0 - c l 0) - (δ / 2) * n 0 - r * u 0 := by simp [q, p]; ring
      have hq1 : q 1 - p 1 = (c z 1 - c l 1) - (δ / 2) * n 1 - r * u 1 := by simp [q, p]; ring
      rw [hq0, hq1]
      linear_combination hczn - (δ / 2) * hn_sq - r * hdot_u
    have hpn : (p 0 - c l 0) * n 0 + (p 1 - c l 1) * n 1 = 1 := by
      simp only [p, PiLp.add_apply, add_sub_cancel_left]; simpa only [sq] using hn_sq
    have hw0 : w 0 - c l 0 = (p 0 - c l 0) + τ * (q 0 - p 0) := by
      rw [hwdef]; simp [L]; ring
    have hw1 : w 1 - c l 1 = (p 1 - c l 1) + τ * (q 1 - p 1) := by
      rw [hwdef]; simp [L]; ring
    rw [hw0, hw1]
    linear_combination hpn + τ * hqn
  have huniq : ∀ m, m ≠ l → m ≠ f → ¬ dist w (c m) ≤ 1 := by
    intro m hml hmf hbm
    have h2 : 2 ≤ dist (c f) (c m) := hsep f m hmf.symm
    obtain ⟨hm0, hm1⟩ := pc_two_balls hzf hbm h2
    set mid : P := !₂[(c f 0 + c m 0) / 2, (c f 1 + c m 1) / 2]
    have hmid : mid = w := by ext idx; fin_cases idx <;> simp [mid, hm0, hm1]
    have hmid_n : (mid 0 - p 0) * n 0 + (mid 1 - p 1) * n 1 = -τ * (δ / 2) := by
      rw [hmid]
      have hpn : (p 0 - c l 0) * n 0 + (p 1 - c l 1) * n 1 = 1 := by
        simp only [p, PiLp.add_apply, add_sub_cancel_left]; simpa only [sq] using hn_sq
      linear_combination hw_n - hpn
    have hmid_u : (mid 0 - p 0) * u 0 + (mid 1 - p 1) * u 1 = τ * (D - r) := by
      rw [hmid]
      have hqu : (q 0 - p 0) * u 0 + (q 1 - p 1) * u 1 = D - r := by
        have hczu : (c z 0 - c l 0) * u 0 + (c z 1 - c l 1) * u 1 = D := by
          rw [hu0, hu1]
          have : ((c z 0 - c l 0) ^ 2 + dy ^ 2) / D = D := by
            rw [← pc_dist_sq (c z) (c l), show dist (c z) (c l) = D by rfl, sq,
              mul_div_cancel_right₀ _ hD0.ne']
          linarith [show (c z 0 - c l 0) * ((c z 0 - c l 0) / D) + dy * (dy / D) =
              ((c z 0 - c l 0) ^ 2 + dy ^ 2) / D by ring]
        have hq0 : q 0 - p 0 = (c z 0 - c l 0) - (δ / 2) * n 0 - r * u 0 := by simp [q, p]; ring
        have hq1 : q 1 - p 1 = (c z 1 - c l 1) - (δ / 2) * n 1 - r * u 1 := by simp [q, p]; ring
        rw [hq0, hq1]
        linear_combination hczu - (δ / 2) * hdot_u - r * hu_sq
      have hw0 : w 0 - p 0 = τ * (q 0 - p 0) := by rw [hwdef]; simp [L]
      have hw1 : w 1 - p 1 = τ * (q 1 - p 1) := by rw [hwdef]; simp [L]
      rw [hw0, hw1]
      linear_combination τ * hqu
    apply hrbad
    refine Finset.mem_image.2 ⟨(f, m), Finset.mem_univ _, ?_⟩
    dsimp only [bad]
    have ht0 : -2 * ((mid 0 - p 0) * n 0 + (mid 1 - p 1) * n 1) / δ = τ := by
      rw [hmid_n]; field_simp [hδ0.ne']
    rw [ht0, hmid_u, mul_div_cancel_left₀ _ hτp.ne']
    ring
  have hw_gap : gap_m f ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hge := hε_le f hpos
    have hwf_n : (w 0 - c f 0) * n 0 + (w 1 - c f 1) * n 1 =
        gap_m f + 1 - τ * (δ / 2) := by
      dsimp only [gap_m]
      linear_combination hw_n
    have hge1 : 1 < (w 0 - c f 0) * n 0 + (w 1 - c f 1) * n 1 := by
      have : τ * (δ / 2) ≤ δ / 2 := mul_le_of_le_one_left (by linarith only [hδ0]) hτI.2
      linarith only [hwf_n, hge, hδe, hδ0, this]
    have hcs : ((w 0 - c f 0) * n 0 + (w 1 - c f 1) * n 1) ^ 2 ≤
        ((w 0 - c f 0) ^ 2 + (w 1 - c f 1) ^ 2) * (n 0 ^ 2 + n 1 ^ 2) := by
      nlinarith only [sq_nonneg ((w 0 - c f 0) * n 1 - (w 1 - c f 1) * n 0)]
    have hsq := (pc_unit_sq w (c f)).1 hzf
    rw [hn_sq, mul_one] at hcs
    nlinarith only [hcs, hsq, hge1]
  -- Also `c f 1 ≤ c l 1` (not `Y_top ≤ c f 1`, since `w 1 ≤ c l 1 + 1 + r * ...`)!
  have hcf_le : c f 1 ≤ c l 1 := by
    by_contra hgt
    push Not at hgt
    have hge_top : Y_top ≤ c f 1 := by
      by_contra hlt
      push Not at hlt
      exact hnobet f ⟨hgt, hlt⟩
    have hw1_le : w 1 ≤ c l 1 + 1 := by
      have hp1 : p 1 = c l 1 + dx / D := by simp [p, hn1]
      have hq1 : q 1 = c z 1 + (1 - δ / 2) * (dx / D) - r * (dy / D) := by
        simp [q, hn1, hu1]
      have hdy_le : dy ≤ 0 := sub_nonpos.mpr hzy
      have h1 : p 1 ≤ c l 1 + 1 := by
        have : dx / D ≤ 1 := by
          rw [div_le_one hD0]; nlinarith only [hD_sq, sq_nonneg dy, hD0, hzx]
        linarith only [hp1, this]
      have h2 : q 1 ≤ c l 1 + 1 := by
        have hdx1 : dx / D ≤ 1 := by
          rw [div_le_one hD0]; nlinarith only [hD_sq, sq_nonneg dy, hD0, hzx]
        have hdy1 : -dy / D ≤ 1 := by
          rw [div_le_one hD0]; nlinarith only [hD_sq, sq_nonneg dx, hD0, hdy_le]
        have h3 : r * (-dy / D) ≤ δ / 2 * 1 :=
          mul_le_mul hr.2 hdy1 (div_nonneg (by linarith only [hdy_le]) hD0.le) (by linarith only [hδ0])
        have h4 : (1 - δ / 2) * (dx / D) ≤ 1 - δ / 2 :=
          mul_le_of_le_one_right (by linarith only [hδ1]) hdx1
        have hcz_dy : c z 1 = c l 1 + dy := by dsimp only [dy]; ring
        have hr_nn : 0 ≤ r := hr.1
        have hdy_eq : r * (dy / D) = -(r * (-dy / D)) := by ring
        have h5 : r * (-dy / D) = -r * (dy / D) := by ring
        nlinarith only [hq1, h4, h3, hcz_dy, hdy_eq, hr_nn, hdy_le, hD0]
      have hw1_eq : w 1 = (1 - τ) * p 1 + τ * q 1 := by rw [hwdef]; simp [L]; ring
      nlinarith only [hw1_eq, h1, h2, hτI.1, hτI.2]
    have hsq := (pc_unit_sq w (c f)).1 hzf
    have h1 : 1 < c f 1 - w 1 := by linarith only [hge_top, hgap, hw1_le]
    nlinarith only [hsq, h1, sq_nonneg (w 0 - c f 0)]
  -- Now `gap_m f ≤ 0` and `c f 1 ≤ c l 1` gives `0 < s * (c f 0 - c l 0)` and depression bound!
  have hcf_x : 0 < s * (c f 0 - c l 0) := by
    by_contra hle
    push Not at hle
    have hdot_f : gap_m f = (s * (c l 0 - c f 0) * (-dy) + (c l 1 - c f 1) * dx) / D := by
      dsimp only [gap_m]; rw [hn0, hn1]; ring
    have hnum_ge : 0 ≤ s * (c l 0 - c f 0) * (-dy) + (c l 1 - c f 1) * dx := by
      have h1 : 0 ≤ s * (c l 0 - c f 0) := by linarith only [hle]
      have h2 : 0 ≤ -dy := by linarith only [hzy]
      have h3 : 0 ≤ c l 1 - c f 1 := by linarith only [hcf_le]
      exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg h3 hzx.le)
    have hgap0 : gap_m f = 0 := by
      have hge0 : 0 ≤ gap_m f := by rw [hdot_f]; exact div_nonneg hnum_ge hD0.le
      linarith only [hw_gap, hge0]
    have hcfl1 : c l 1 = c f 1 := by
      have h1 : (c l 1 - c f 1) * dx = 0 := by
        have h0' : s * (c l 0 - c f 0) * (-dy) + (c l 1 - c f 1) * dx = 0 := by
          rw [hdot_f, div_eq_zero_iff] at hgap0
          rcases hgap0 with h0 | h0
          · exact h0
          · exact absurd h0 hD0.ne'
        have h2 : 0 ≤ s * (c l 0 - c f 0) * (-dy) :=
          mul_nonneg (by linarith only [hle]) (by linarith only [hzy])
        have h3 : 0 ≤ (c l 1 - c f 1) * dx :=
          mul_nonneg (by linarith only [hcf_le]) hzx.le
        linarith only [h0', h2, h3]
      rcases mul_eq_zero.1 h1 with h0 | h0
      · linarith only [h0]
      · exact absurd h0 hzx.ne'
    have hdy0 : dy = 0 := by
      have h1 : s * (c l 0 - c f 0) * (-dy) = 0 := by
        rw [hdot_f, ← hcfl1, sub_self, zero_mul, add_zero, div_eq_zero_iff] at hgap0
        rcases hgap0 with h0 | h0
        · exact h0
        · exact absurd h0 hD0.ne'
      rcases mul_eq_zero.1 h1 with h0 | h0
      · have hsep_lf := pc_sep_sq (hsep l f hfl.symm)
        rw [← hcfl1, sub_self, zero_pow two_ne_zero, add_zero] at hsep_lf
        have h2 : (s * (c l 0 - c f 0)) ^ 2 = (c l 0 - c f 0) ^ 2 := by
          linear_combination (c l 0 - c f 0) ^ 2 * hs2
        nlinarith only [h0, hsep_lf, h2]
      · linarith only [h0]
    -- When `dy = 0` and `c f 1 = c l 1`, `s * (w 0 - c l 0) ≥ 0` while `s * (c f 0 - c l 0) ≤ -2`!
    have hw_side : 0 ≤ s * (w 0 - c l 0) := by
      have hp0' : s * (p 0 - c l 0) = 0 := by simp [p, hn0, hdy0]
      have hq0' : 0 ≤ s * (q 0 - c l 0) := by
        have hq_eq : s * (q 0 - c l 0) = dx - r * (dx / D) := by
          simp only [q, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            hn0, hu0, hdy0]
          have : s * (c z 0 - c l 0) = dx := rfl
          linear_combination this - r / D * this
        have hrD : r / D ≤ 1 / 4 := by
          have hr14 : r ≤ 1 / 4 := by linarith only [hr.2, hδ1]
          rw [div_le_iff₀ hD0]; nlinarith only [hr14, hD2]
        have hmul : dx - r * (dx / D) = dx * (1 - r / D) := by ring
        rw [hq_eq, hmul]
        exact mul_nonneg hzx.le (by linarith only [hrD])
      have hw0' : s * (w 0 - c l 0) = (1 - τ) * (s * (p 0 - c l 0)) + τ * (s * (q 0 - c l 0)) := by
        rw [hwdef]; simp [L]; ring
      rw [hw0', hp0']
      nlinarith only [hq0', hτI.1, hτI.2]
    have hsep_lf := pc_sep_sq (hsep l f hfl.symm)
    rw [← hcfl1, sub_self, zero_pow two_ne_zero, add_zero] at hsep_lf
    have hcf_x2 : s * (c l 0 - c f 0) ≥ 2 := by
      have h2 : (s * (c l 0 - c f 0)) ^ 2 = (c l 0 - c f 0) ^ 2 := by
        linear_combination (c l 0 - c f 0) ^ 2 * hs2
      nlinarith only [hle, hsep_lf, h2]
    have hwf_x : s * (w 0 - c f 0) ≥ 2 := by linarith only [hw_side, hcf_x2]
    have hsq := (pc_unit_sq w (c f)).1 hzf
    have h2 : (w 0 - c f 0) ^ 2 = (s * (w 0 - c f 0)) ^ 2 := by
      linear_combination -(w 0 - c f 0) ^ 2 * hs2
    nlinarith only [hsq, h2, hwf_x, sq_nonneg (w 1 - c f 1)]
  -- Finally, `SeesFatBoundary c l f` and depression inequality:
  have hmiss : ∀ m, m ≠ l → m ≠ f → segment ℝ p w ∩ Metric.closedBall (c m) 1 = ∅ := by
    intro m hml hmf
    rw [Set.eq_empty_iff_forall_notMem]
    rintro u' ⟨hu', hum⟩
    rw [Metric.mem_closedBall] at hum
    obtain ⟨t, ht, htu⟩ := pc_segment_parameter p w u' hu'
    obtain ⟨ht0, ht1⟩ := ht
    subst htu
    have hLt : p + t • (w - p) = L (t * τ) := by
      rw [hwdef]; ext idx; simp [L]; ring
    rw [hLt] at hum
    have htτ : t * τ ∈ Set.Icc (0 : ℝ) τ :=
      ⟨mul_nonneg ht0 hτI.1, mul_le_of_le_one_left hτI.1 ht1⟩
    have heq := hfirst (t * τ) htτ m hml hum
    rw [heq, ← hwdef] at hum
    exact huniq m hml hmf hum
  have hwf_sph : w ∈ Metric.sphere (c f) 1 := by
    rw [Metric.mem_sphere]
    refine le_antisymm hzf ?_
    by_contra hlt
    push Not at hlt
    have hcont : Continuous (fun t => dist (L t) (c f)) := hLc.dist continuous_const
    obtain ⟨δ', hδ'0, hδ'⟩ := Metric.continuous_iff.1 hcont τ (1 - dist w (c f)) (by linarith)
    set t := max 0 (τ - δ' / 2)
    have htτ : t < τ := max_lt hτp (by linarith)
    have htb : dist (L t) (c f) ≤ 1 := by
      have hdt : dist t τ < δ' := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (max_le hτI.1 (by linarith)))]
        have : τ - t ≤ δ' / 2 := by linarith [le_max_right 0 (τ - δ' / 2)]
        linarith
      have := hδ' t hdt
      rw [Real.dist_eq] at this
      linarith [(le_abs_self _).trans this.le]
    exact htτ.ne (hfirst t ⟨le_max_left _ _, htτ.le⟩ f hfl htb)
  have hdep : (c z 1 - c l 1) / dist (c z) (c l) ≤ (c f 1 - c l 1) / dist (c f) (c l) := by
    have hdot_f : s * (c f 0 - c l 0) * dy + (c l 1 - c f 1) * dx ≤ 0 := by
      have h1 : gap_m f = (s * (c l 0 - c f 0) * (-dy) + (c l 1 - c f 1) * dx) / D := by
        dsimp only [gap_m]; rw [hn0, hn1]; ring
      rw [h1] at hw_gap
      have hdiv := div_nonpos_iff.1 hw_gap
      rcases hdiv with ⟨_, h⟩ | ⟨h, _⟩
      · linarith only [h, hD0]
      · linarith only [h]
    have hdf : 0 < dist (c f) (c l) := by linarith only [hsep f l hfl]
    rw [div_le_div_iff₀ hD0 hdf]
    have h1 : (c z 1 - c l 1) * dist (c f) (c l) ≤ (c f 1 - c l 1) * D := by
      have hfx2 : (s * (c f 0 - c l 0)) ^ 2 = (c f 0 - c l 0) ^ 2 := by
        linear_combination (c f 0 - c l 0) ^ 2 * hs2
      have hsq_f : dist (c f) (c l) ^ 2 = (s * (c f 0 - c l 0)) ^ 2 + (c f 1 - c l 1) ^ 2 := by
        rw [pc_dist_sq, hfx2]
      have hsq_rel : (s * (c f 0 - c l 0)) * (-dy) ≥ (c l 1 - c f 1) * dx := by linarith only [hdot_f]
      have hsq1 : (dy ^ 2) * dist (c f) (c l) ^ 2 ≥ (c f 1 - c l 1) ^ 2 * D ^ 2 := by
        rw [hsq_f, ← hD_sq]
        have hcross : dy ^ 2 * (s * (c f 0 - c l 0)) ^ 2 ≥ (c f 1 - c l 1) ^ 2 * dx ^ 2 := by
          have hsq' : (-dy * (s * (c f 0 - c l 0))) ^ 2 ≥ ((c l 1 - c f 1) * dx) ^ 2 := by
            nlinarith only [hsq_rel, mul_nonneg hcf_x.le (show 0 ≤ -dy by linarith only [hzy]),
              mul_nonneg (show 0 ≤ c l 1 - c f 1 by linarith only [hcf_le]) hzx.le]
          linarith only [hsq']
        linarith only [hcross, show (dy ^ 2) * ((s * (c f 0 - c l 0)) ^ 2 + (c f 1 - c l 1) ^ 2) -
            (c f 1 - c l 1) ^ 2 * (dx ^ 2 + dy ^ 2) =
            dy ^ 2 * (s * (c f 0 - c l 0)) ^ 2 - (c f 1 - c l 1) ^ 2 * dx ^ 2 by ring]
      have hpos_l : 0 ≤ (-dy) * dist (c f) (c l) := mul_nonneg (by linarith only [hzy]) hdf.le
      have hpos_r : 0 ≤ (c l 1 - c f 1) * D := mul_nonneg (by linarith only [hcf_le]) hD0.le
      have hsq2 : ((-dy) * dist (c f) (c l)) ^ 2 ≥ ((c l 1 - c f 1) * D) ^ 2 := by linarith only [hsq1]
      nlinarith only [hsq2, hpos_l, hpos_r, show dy = c z 1 - c l 1 by rfl]
    exact h1
  exact ⟨f, hfl, hcf_le, hcf_x, ⟨p, hp_sph, w, hwf_sph, hmiss⟩, hdep⟩

/-- Reflecting twice by `flipX σ` is the identity for `σ = 1 ∨ σ = -1`: `flipX σ (flipX σ v) = v` for every point `v`. -/
theorem d_flip_idem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : P) : flipX σ (flipX σ v) = v := by
  have h2 := sq_sigma hσ
  ext idx; fin_cases idx
  · simp [flipX, ← mul_assoc, h2]
  · simp [flipX]

/-- For `σ = 1 ∨ σ = -1`, boundary sight is preserved by reflecting every position with `flipX σ`: `SeesFatBoundary (fun l => flipX σ (c l)) i j` holds exactly when `SeesFatBoundary c i j` does. -/
theorem d_sees_flip {k : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : Fin k → P) (i j : Fin k) :
    SeesFatBoundary (fun l => flipX σ (c l)) i j ↔ SeesFatBoundary c i j := by
  have hmap : ∀ (f : P → P), (∀ u v, dist (f u) (f v) = dist u v) → (∀ u, f (f u) = u) →
      (∀ t : ℝ, ∀ u v : P, f (u + t • (v - u)) = f u + t • (f v - f u)) →
      ∀ c1 c2 : Fin k → P, (∀ l, c2 l = f (c1 l)) →
      SeesFatBoundary c1 i j → SeesFatBoundary c2 i j := by
    intro f hdist hidem hseg c1 c2 hc ⟨p, hp, q, hq, hmiss⟩
    refine ⟨f p, ?_, f q, ?_, ?_⟩
    · rw [Metric.mem_sphere, hc, hdist]; exact Metric.mem_sphere.1 hp
    · rw [Metric.mem_sphere, hc, hdist]; exact Metric.mem_sphere.1 hq
    · intro m hmi hmj
      rw [Set.eq_empty_iff_forall_notMem]
      rintro w ⟨hw_seg, hw_ball⟩
      rw [Metric.mem_closedBall, hc] at hw_ball
      obtain ⟨t, ht, htw⟩ := pc_segment_parameter (f p) (f q) w hw_seg
      have hfw : f w = p + t • (q - p) := by
        rw [htw, hseg t (f p) (f q), hidem, hidem]
      have hin1 : f w ∈ segment ℝ p q := ⟨1 - t, t, by linarith [ht.2], ht.1, by simp, by
        rw [hfw]; ext idx; simp; ring⟩
      have hin2 : f w ∈ Metric.closedBall (c1 m) 1 := by
        rw [Metric.mem_closedBall, ← hdist (f w) (c1 m), hidem]
        exact hw_ball
      have := hmiss m hmi hmj
      rw [Set.eq_empty_iff_forall_notMem] at this
      exact this (f w) ⟨hin1, hin2⟩
  have haff : ∀ t : ℝ, ∀ u v : P, flipX σ (u + t • (v - u)) = flipX σ u + t • (flipX σ v - flipX σ u) := by
    intro t u v; ext idx; fin_cases idx
    · simp [flipX]; ring
    · simp [flipX]
  constructor
  · exact hmap (flipX σ) (flip_dist hσ) (d_flip_idem hσ) haff _ _ (fun l => (d_flip_idem hσ (c l)).symm)
  · exact hmap (flipX σ) (flip_dist hσ) (d_flip_idem hσ) haff _ _ (fun _ => rfl)

/-- If `f ≠ i` and `i` sees `f` in the position part of `cf`, then the reflected entry `(flipX σ (cf f).1, (cf f).2)` occurs in the reflected global view `(gviewF cf i).image (fun x => (flipX σ x.1, x.2))` for every `σ`. -/
theorem d_view_mem {k : ℕ} (cf : Fin k → P × Col) (i f : Fin k) (σ : ℝ)
    (hfi : f ≠ i) (hs : SeesFatBoundary (fun l => (cf l).1) i f) :
    (flipX σ (cf f).1, (cf f).2) ∈ (gviewF cf i).image (fun x => (flipX σ x.1, x.2)) := by
  classical
  refine Finset.mem_image.2 ⟨cf f, ?_, rfl⟩
  refine Finset.mem_image.2 ⟨f, ?_, rfl⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨hfi, hs⟩⟩

/-- Under `ArrInv r x y t₀ s`, no entrant outside `{x, y}` up to `s` (`Entrants r {x, y} s`), side `σ = 1 ∨ σ = -1`, and two pivots in the reflected view of `i` at `s`, the reflected view `O` has `pY O = lpY r x t₀`, centre `cx O = σ * cxAt r x y s`, radius `rad O = radAt r x y s` with `7 ≤ rad O`, pivots at `pivX O 1 = cx O + rad O` and `pivX O (-1) = cx O - rad O`, and both `x` and `y` lie at height `pY O` at time `s`. -/
theorem d_pivots {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {t₀ s : ℕ} (hA : ArrInv r x y t₀ s) (hent : Entrants r {x, y} s)
    {i : Fin k} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv ((gviewF (r.state s).seen i).image (fun z => (flipX σ z.1, z.2)))) :
    let O := (gviewF (r.state s).seen i).image (fun z => (flipX σ z.1, z.2))
    pY O = lpY r x t₀ ∧ cx O = σ * cxAt r x y s ∧ rad O = radAt r x y s ∧
      7 ≤ rad O ∧ pivX O 1 = cx O + rad O ∧ pivX O (-1) = cx O - rad O ∧
      r.posAt s x 1 = pY O ∧ r.posAt s y 1 = pY O := by
  intro O
  have hxy : x ≠ y := by
    obtain ⟨_, hpiv, _⟩ := hA
    intro h
    have hgap := hpiv.2.2.2.2.2.1
    rw [h, sub_self, abs_zero] at hgap
    linarith
  obtain ⟨_, hpiv, _⟩ := hA
  obtain ⟨hcx, hcy, hxY, hyY, _, hgap, _⟩ := hpiv
  have hsub : pivs O ⊆ {(flipX σ (r.posAt s x), colAt r s x),
      (flipX σ (r.posAt s y), colAt r s y)} := by
    intro z hz
    have hzO := (Finset.mem_filter.1 hz).1
    have hzc := (Finset.mem_filter.1 hz).2
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hzO
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hw
    have hl : l = x ∨ l = y := by
      by_contra hn
      push Not at hn
      exact hent s le_rfl l (by simp [hn.1, hn.2]) (Finset.mem_union_right _ hzc)
    rcases hl with rfl | rfl
    · exact Finset.mem_insert.2 (Or.inl (by ext <;> rfl))
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (by ext <;> rfl)))
  have hne_xy : (flipX σ (r.posAt s x), colAt r s x) ≠ (flipX σ (r.posAt s y), colAt r s y) := by
    intro h
    have h0 : flipX σ (r.posAt s x) 0 = flipX σ (r.posAt s y) 0 := congrArg (fun z => z.1 0) h
    simp only [flip_apply0] at h0
    have h1 : σ * (r.posAt s x 0 - r.posAt s y 0) = 0 := by linarith
    have hs2 := sq_sigma hσ
    have h2 : r.posAt s x 0 - r.posAt s y 0 = 0 := by
      have : σ * (σ * (r.posAt s x 0 - r.posAt s y 0)) = 0 := by rw [h1, mul_zero]
      nlinarith
    rw [h2, abs_zero] at hgap
    linarith
  have hcard2 : ({(flipX σ (r.posAt s x), colAt r s x),
      (flipX σ (r.posAt s y), colAt r s y)} : Finset (P × Col)).card = 2 :=
    Finset.card_pair hne_xy
  have hpiv_eq : pivs O = {(flipX σ (r.posAt s x), colAt r s x),
      (flipX σ (r.posAt s y), colAt r s y)} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hT.1, hcard2])
  have hpne : (pivs O).Nonempty := by rw [← Finset.card_pos, hT.1]; norm_num
  have hpY : pY O = lpY r x t₀ := by
    unfold pY
    split_ifs
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro z hz
      rw [hpiv_eq] at hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · rw [flip_apply1, hxY]
      · rw [Finset.mem_singleton.1 hz', flip_apply1, hyY]
    · have hxmem : (flipX σ (r.posAt s x), colAt r s x) ∈ pivs O := by rw [hpiv_eq]; simp
      have hle := Finset.le_sup' (fun z : P × Col => z.1 1) hxmem
      exact le_trans (by rw [flip_apply1, hxY]) hle
  have hpxMin : pxMin O = min (σ * r.posAt s x 0) (σ * r.posAt s y 0) := by
    unfold pxMin
    split_ifs
    apply le_antisymm
    · have hxmem : (flipX σ (r.posAt s x), colAt r s x) ∈ pivs O := by rw [hpiv_eq]; simp
      have hymem : (flipX σ (r.posAt s y), colAt r s y) ∈ pivs O := by rw [hpiv_eq]; simp
      exact le_min (le_trans (Finset.inf'_le (fun z : P × Col => z.1 0) hxmem) (by rw [flip_apply0]))
        (le_trans (Finset.inf'_le (fun z : P × Col => z.1 0) hymem) (by rw [flip_apply0]))
    · rw [Finset.le_inf'_iff]
      intro z hz
      rw [hpiv_eq] at hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · simp [flip_apply0]
      · rw [Finset.mem_singleton.1 hz']; simp [flip_apply0]
  have hpxMax : pxMax O = max (σ * r.posAt s x 0) (σ * r.posAt s y 0) := by
    unfold pxMax
    split_ifs
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro z hz
      rw [hpiv_eq] at hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · simp [flip_apply0]
      · rw [Finset.mem_singleton.1 hz']; simp [flip_apply0]
    · have hxmem : (flipX σ (r.posAt s x), colAt r s x) ∈ pivs O := by rw [hpiv_eq]; simp
      have hymem : (flipX σ (r.posAt s y), colAt r s y) ∈ pivs O := by rw [hpiv_eq]; simp
      exact max_le (le_trans (by rw [flip_apply0]) (Finset.le_sup' (fun z : P × Col => z.1 0) hxmem))
        (le_trans (by rw [flip_apply0]) (Finset.le_sup' (fun z : P × Col => z.1 0) hymem))
  have hcx_eq : cx O = σ * cxAt r x y s := by
    unfold cx cxAt
    rw [hpxMin, hpxMax]
    linarith [min_add_max (σ * r.posAt s x 0) (σ * r.posAt s y 0)]
  have hrad_eq : rad O = radAt r x y s := by
    unfold rad radAt
    rw [hpxMin, hpxMax, max_sub_min_eq_abs, ← mul_sub, abs_mul]
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hσ1, one_mul, abs_sub_comm]
  have hrad7 : 7 ≤ rad O := by
    rw [hrad_eq]; unfold radAt; linarith
  have hpiv1 : pivX O 1 = cx O + rad O := by
    unfold pivX cx rad
    split_ifs <;> linarith
  have hpivm1 : pivX O (-1) = cx O - rad O := by
    unfold pivX cx rad
    split_ifs <;> linarith
  exact ⟨hpY, hcx_eq, hrad_eq, hrad7, hpiv1, hpivm1, hxY.trans hpY.symm, hyY.trans hpY.symm⟩

/-- For a run with `Inv r t`, `z ≠ i`, snapshot `cf` equal to the positions and colours at `t`, side `σ = 1 ∨ σ = -1`, `p = flipX σ (r.posAt t i)`, reflected view `O` of `i`, gap `p 1 + 5 < pY O`, `p` on the secondary line `p 1 = secY O`, side `s = 1 ∨ s = -1`, and reflected `z` at or below `p`, either the `upDest p O s 3` displacement has non-positive dot product with the reflected `z` relative to `p`, or `z` lies far on the opposite `s` side (`s * (q' 0 - p 0) < -2`). -/
theorem d_dot_of_pos {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t : ℕ} (hinv : Inv r t)
    {i z : Fin k} (hzi : z ≠ i)
    {cf : Fin k → P × Col} (hcf : cf = fun l => (r.posAt t l, colAt r t l))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (p : P) (hp : p = flipX σ (r.posAt t i))
    (O : Finset (P × Col)) (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (hgap : p 1 + 5 < pY O) (hsec : p 1 = secY O)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hzy : (flipX σ (r.posAt t z)) 1 ≤ p 1) :
    let q' := flipX σ (r.posAt t z)
    ((upDest p O s 3 0 - p 0) * (q' 0 - p 0) + (upDest p O s 3 1 - p 1) * (q' 1 - p 1) ≤ 0 ∨
      s * (q' 0 - p 0) < -2) := by
  intro q'
  by_cases hside : 0 < s * (q' 0 - p 0)
  · left
    have hsep : ∀ a b, a ≠ b → 2 ≤ dist (flipX σ (r.posAt t a)) (flipX σ (r.posAt t b)) := by
      intro a b hab
      rw [flip_dist hσ]
      exact sep_of_inv r t hinv a b hab
    have hsee_le : ∀ f, f ≠ i → (flipX σ (r.posAt t f)) 1 < pY O →
        SeesFatBoundary (fun l => flipX σ (r.posAt t l)) i f →
        (flipX σ (r.posAt t f)) 1 ≤ p 1 := by
      intro f hfi hfY hsf
      have hsf' : SeesFatBoundary (fun l => (cf l).1) i f := by
        have := (d_sees_flip hσ (r.posAt t) i f).1 hsf
        simpa [hcf] using this
      have hmem : (flipX σ (r.posAt t f), colAt r t f) ∈ lowS O := by
        unfold lowS
        rw [Finset.mem_filter]
        refine ⟨?_, hfY⟩
        rw [hO]
        simpa [hcf] using d_view_mem cf i f σ hfi hsf'
      rw [hsec]
      unfold secY
      split_ifs with h
      · exact Finset.le_sup' (fun x : P × Col => x.1 1) hmem
      · exact absurd ⟨_, hmem⟩ h
    have hnobet : ∀ w, ¬ ((flipX σ (r.posAt t i)) 1 < (flipX σ (r.posAt t w)) 1 ∧
        (flipX σ (r.posAt t w)) 1 < pY O) :=
      d_no_between (fun l => flipX σ (r.posAt t l)) hsep i (pY O)
        (by rw [← hp]; exact hgap) (by intro f hfi hfY hsf; rw [← hp]; exact hsee_le f hfi hfY hsf)
    obtain ⟨f, hfi, hfy, hfx, hfs, hfdep⟩ :=
      d_seen_below_of_outward (fun l => flipX σ (r.posAt t l)) hsep i z (pY O) s hs
        (by rw [← hp]; exact hgap) hnobet (by rw [← hp]; exact hzy) (by rw [← hp]; exact hside)
    have hsf' : SeesFatBoundary (fun l => (cf l).1) i f := by
      have := (d_sees_flip hσ (r.posAt t) i f).1 hfs
      simpa [hcf] using this
    have hfO : (flipX σ (r.posAt t f), colAt r t f) ∈ O := by
      rw [hO]; simpa [hcf] using d_view_mem cf i f σ hfi hsf'
    have hf_ne : flipX σ (r.posAt t f) ≠ p := by
      rw [hp]; intro h; have : 2 ≤ dist (flipX σ (r.posAt t f)) (flipX σ (r.posAt t i)) := hsep f i hfi
      rw [h, dist_self] at this; linarith
    have hf_away : (flipX σ (r.posAt t f), colAt r t f) ∈ awayLowS p O (-s) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hfO, hf_ne⟩, ?_⟩, ?_⟩
      · have : 0 ≤ s * ((flipX σ (r.posAt t f)) 0 - p 0) := by rw [hp]; exact hfx.le
        linarith
      · rw [hp]; exact hfy
    exact d_awayLowS_dot hs hzy hside (by rw [hp]; exact hsep z i hzi)
      ⟨_, hf_away, by rw [hp]; exact hfdep⟩
  · push Not at hside
    by_cases hlt : s * (q' 0 - p 0) < -2
    · exact Or.inr hlt
    · left
      obtain ⟨hu1, hu2, _⟩ := d_up p O s hs
      have h1 : (upDest p O s 3 0 - p 0) * (q' 0 - p 0) =
          (s * (upDest p O s 3 0 - p 0)) * (s * (q' 0 - p 0)) := by
        have hs2 := sq_sigma hσ
        rcases hs with rfl | rfl <;> ring
      rw [h1, hu1, add_sub_cancel_left]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu2 hside)
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hzy))

/-- `upDest'` facts used by the dodge clause (the `upDest'` analogue of `d_up`). -/
theorem d_up' (p : P) (O : Finset (P × Col)) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    upDest' p O t 3 1 = p 1 + 3 ∧ 0 ≤ t * (upDest' p O t 3 0 - p 0) ∧
      (upDest' p O t 3 0 - p 0) ^ 2 < 4 := by
  have hy := UpAngleFeas.upDest'_y p O t (show (0 : ℝ) < 3 by norm_num)
  have hsh := UpAngleFeas.upDest'_shift p O ht
  refine ⟨hy, hsh.1, ?_⟩
  have hsq : (upDest' p O t 3 0 - p 0) ^ 2 = (t * (upDest' p O t 3 0 - p 0)) ^ 2 := by
    rcases ht with h | h <;> rw [h] <;> ring
  rw [hsq]
  nlinarith only [hsh.1, hsh.2]

/-- The `upDest'` analogue of `d_dot_of_pos`: a robot at or below the mover is behind the leg, far
on the other side, or clear of the whole leg (clause (h) with the fifth disjunct of W3721V). -/
theorem d_dot_of_pos' {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {t : ℕ} (hinv : Inv r t)
    {i z : Fin k} (hzi : z ≠ i)
    {cf : Fin k → P × Col} (hcf : cf = fun l => (r.posAt t l, colAt r t l))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (p : P) (hp : p = flipX σ (r.posAt t i))
    (O : Finset (P × Col)) (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hzy : (flipX σ (r.posAt t z)) 1 ≤ p 1) :
    let q' := flipX σ (r.posAt t z)
    ((upDest' p O s 3 0 - p 0) * (q' 0 - p 0) + (upDest' p O s 3 1 - p 1) * (q' 1 - p 1) ≤ 0 ∨
      s * (q' 0 - p 0) < -2 ∨ ∀ w ∈ segment ℝ p (upDest' p O s 3), 2 < dist w q') := by
  intro q'
  have hsep : ∀ a b, a ≠ b → 2 ≤ dist (flipX σ (r.posAt t a)) (flipX σ (r.posAt t b)) := by
    intro a b hab
    rw [flip_dist hσ]
    exact sep_of_inv r t hinv a b hab
  have hd : 2 ≤ dist q' p := by rw [hp]; exact hsep z i hzi
  by_cases hfar : 13 / 6 ≤ dist q' p
  · rcases UpAngleFeas.upDest'_clause_far O hs (show (0 : ℝ) < 3 by norm_num) hzy hfar with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · push Not at hfar
    have hsees : SeesFatBoundary (fun l => flipX σ (r.posAt t l)) i z := by
      refine PhaseCertLookS1Lead.ld_near_sees _ hsep i z (Ne.symm hzi) ?_
      have h1 : dist (flipX σ (r.posAt t i)) (flipX σ (r.posAt t z)) = dist q' p := by
        rw [dist_comm, ← hp]
      rw [h1]
      nlinarith only [hfar, hd]
    have hsf' : SeesFatBoundary (fun l => (cf l).1) i z := by
      have := (d_sees_flip hσ (r.posAt t) i z).1 hsees
      simpa [hcf] using this
    have hzO : (q', colAt r t z) ∈ O := by
      rw [hO]; simpa [hcf] using d_view_mem cf i z σ hzi hsf'
    rcases UpAngleFeas.upDest'_clause hs (show (0 : ℝ) < 3 by norm_num) hzO hzy hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- When the global rule `gRule σ p col O` returns colour `cOff ∨ cMid` (for `σ = 1 ∨ σ = -1`), its destination is the starting point `p` itself: an `off`/`mid` robot stays. -/
theorem d_off_mid_rule_pos {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col)
    (O : Finset (P × Col)) (hout : (gRule σ p col O).1 = cOff ∨ (gRule σ p col O).1 = cMid) :
    (gRule σ p col O).2 = p := by
  have h1 : ∀ (col' : Col) (p' : P) (O' : Finset (P × Col)),
      (bRule p' col' O').1 = cOff ∨ (bRule p' col' O').1 = cMid → (bRule p' col' O').2 = p' := by
    intro col' p' O' hb
    unfold bRule at hb ⊢
    by_cases hc : col' = cOff ∨ col' = cMid
    · rw [ite_eq_left hc] at hb ⊢
      unfold offRule at hb ⊢
      split_ifs at hb ⊢
      · unfold interRule at hb ⊢
        split_ifs at hb ⊢ <;> first | rfl | (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
      · unfold selectRule at hb ⊢
        split_ifs at hb ⊢ <;> first | rfl | (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
    · rw [ite_eq_right hc] at hb ⊢
      by_cases h1 : col' = cCand; · rw [ite_eq_left h1] at hb; unfold candRule at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
      rw [ite_eq_right h1] at hb ⊢
      by_cases h3 : col' = cVmove; · rw [ite_eq_left h3] at hb; exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide)
      rw [ite_eq_right h3] at hb ⊢
      by_cases h4 : col' = cHmove; · rw [ite_eq_left h4] at hb; unfold hmoveRule at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
      rw [ite_eq_right h4] at hb ⊢
      by_cases h5 : col' = cAmove; · rw [ite_eq_left h5] at hb; exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide)
      rw [ite_eq_right h5] at hb ⊢
      by_cases h6 : col' = cPivot; · rw [ite_eq_left h6] at hb; unfold pivotRule at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
      rw [ite_eq_right h6] at hb ⊢
      by_cases h7 : col' = cFree; · rw [ite_eq_left h7] at hb; unfold freeRule at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
      rw [ite_eq_right h7] at hb ⊢
      by_cases h7' : col' = cPrefree; · rw [ite_eq_left h7'] at hb; unfold prefreeRule at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
      rw [ite_eq_right h7'] at hb ⊢
      by_cases h8 : col' = cExpansion; · rw [ite_eq_left h8] at hb; unfold expRule at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
      rw [ite_eq_right h8] at hb ⊢
      by_cases h9 : col' = cPemove; · rw [ite_eq_left h9] at hb; exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide)
      rw [ite_eq_right h9] at hb ⊢
      by_cases h10 : col' = cExpanded; · rw [ite_eq_left h10] at hb; unfold expandedRule at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
      rw [ite_eq_right h10] at hb ⊢
      by_cases h11 : col' = cVertex; · rw [ite_eq_left h11] at hb; unfold vertexRule at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide))
      rw [ite_eq_right h11] at hb ⊢
      by_cases h12 : col' = cEmove; · rw [ite_eq_left h12] at hb; exfalso; dsimp only at hb; rcases hb with hb | hb <;> exact absurd hb (by decide)
      rw [ite_eq_right h12] at hb ⊢
      by_cases h13 : col' = cAlign1 ∨ col' = cAlign1o; · rw [ite_eq_left h13] at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; rcases h13 with rfl | rfl <;> rcases hb with hb | hb <;> exact absurd hb (by decide))
      rw [ite_eq_right h13] at hb ⊢
      by_cases h14 : col' = cAlign2; · rw [ite_eq_left h14]
      rw [ite_eq_right h14] at hb; unfold mvRule at hb; split_ifs at hb <;> (exfalso; dsimp only at hb; first | exact absurd hb (by decide) | (rcases hb with h | h <;> first | exact absurd (Or.inl h) hc | exact absurd (Or.inr h) hc))
  rw [gRule_eq] at hout ⊢
  rw [h1 _ _ _ hout, d_flip_idem hσ]

/-- On an admitted run, a robot `j` coloured `cOff ∨ cMid` at time `t` that is in phase `.moving y` has destination `y` equal to its current position `r.posAt t j`: an `off`/`mid` robot never has a pending move away. -/
theorem d_off_mid_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t j (y : P), (colAt r t j = cOff ∨ colAt r t j = cMid) → (r.state t).phase j = .moving y →
      y = r.posAt t j := by
  intro t
  induction t with
  | zero =>
    intro j y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro j y hc hph
    have hcol : colAt r (t + 1) j ≠ colAt r t j → r.ev t = .compute j := fun hne =>
      (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) j hne).1
    rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · have hpos : r.posAt (t + 1) j = r.posAt t j := by
        show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
        rw [hc1]
      have hcc : colAt r (t + 1) j = colAt r t j := by
        show ((r.state (t + 1)).conf j).1.2 = ((r.state t).conf j).1.2
        rw [hc1]
      rw [hpos]
      exact ih j y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t j a cf he hph0
      have hpos : r.posAt (t + 1) j = r.posAt t j := hc1
      have hc' : (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 = cOff ∨
          (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 = cMid := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [d_off_mid_rule_pos hσ _ _ _ hc', hcf, hpos]
    · have hcc : colAt r (t + 1) j = colAt r t j := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih j y (hcc ▸ hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t j) y := hon
      rw [← hy] at hq
      rw [segment_same] at hq
      have hpos : r.posAt (t + 1) j = q := hc1
      rw [hpos, Set.mem_singleton_iff.1 hq]
    · rw [hp1] at hph; cases hph

theorem d_cAlign2_rule_y {σ : ℝ} (p : P) (col : Col) (O : Finset (P × Col))
    (hout : (gRule σ p col O).1 = cAlign2) : (gRule σ p col O).2 1 = p 1 := by
  have h1 : ∀ (col' : Col) (p' : P) (O' : Finset (P × Col)),
      (bRule p' col' O').1 = cAlign2 → (bRule p' col' O').2 1 = p' 1 := by
    intro col' p' O' hb
    unfold bRule at hb ⊢
    by_cases hc : col' = cOff ∨ col' = cMid
    · rw [ite_eq_left hc] at hb; unfold offRule at hb; split_ifs at hb
      · unfold interRule at hb; split_ifs at hb <;> (dsimp only at hb; first | exact absurd hb (by decide) | (rcases hc with rfl | rfl <;> exact absurd hb (by decide)))
      · unfold selectRule markCol at hb; split_ifs at hb <;> (dsimp only at hb; first | exact absurd hb (by decide) | (rcases hc with rfl | rfl <;> exact absurd hb (by decide)))
    rw [ite_eq_right hc] at hb ⊢
    by_cases h1 : col' = cCand; · rw [ite_eq_left h1] at hb; unfold candRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h1] at hb ⊢
    by_cases h3 : col' = cVmove; · rw [ite_eq_left h3] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h3] at hb ⊢
    by_cases h4 : col' = cHmove; · rw [ite_eq_left h4] at hb; unfold hmoveRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h4] at hb ⊢
    by_cases h5 : col' = cAmove; · rw [ite_eq_left h5] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h5] at hb ⊢
    by_cases h6 : col' = cPivot; · rw [ite_eq_left h6] at hb; unfold pivotRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h6] at hb ⊢
    by_cases h7 : col' = cFree; · rw [ite_eq_left h7] at hb; unfold freeRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h7] at hb ⊢
    by_cases h7' : col' = cPrefree; · rw [ite_eq_left h7'] at hb; unfold prefreeRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h7'] at hb ⊢
    by_cases h8 : col' = cExpansion; · rw [ite_eq_left h8] at hb; unfold expRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h8] at hb ⊢
    by_cases h9 : col' = cPemove; · rw [ite_eq_left h9] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h9] at hb ⊢
    by_cases h10 : col' = cExpanded; · rw [ite_eq_left h10] at hb; unfold expandedRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h10] at hb ⊢
    by_cases h11 : col' = cVertex; · rw [ite_eq_left h11] at hb; unfold vertexRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h11] at hb ⊢
    by_cases h12 : col' = cEmove; · rw [ite_eq_left h12] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h12] at hb ⊢
    by_cases h13 : col' = cAlign1 ∨ col' = cAlign1o
    · rw [ite_eq_left h13] at hb ⊢
      split_ifs at hb ⊢
      · simp
      · dsimp only at hb; rcases h13 with rfl | rfl <;> exact absurd hb (by decide)
    rw [ite_eq_right h13] at hb ⊢
    by_cases h14 : col' = cAlign2; · rw [ite_eq_left h14] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h14] at hb; unfold mvRule at hb; split_ifs at hb <;> (dsimp only at hb; first | exact absurd hb (by decide) | (rw [hb] at h14; exact absurd rfl h14))
  rw [gRule_eq] at hout ⊢
  rw [flip_apply1, h1 _ _ _ hout, flip_apply1]

theorem d_cAlign2_y {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t j (y : P), colAt r t j = cAlign2 → (r.state t).phase j = .moving y → y 1 = r.posAt t j 1 := by
  intro t
  induction t with
  | zero =>
    intro j y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro j y hc hph
    have hcol : colAt r (t + 1) j ≠ colAt r t j → r.ev t = .compute j := fun hne =>
      (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) j hne).1
    rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · have hpos : r.posAt (t + 1) j = r.posAt t j := by
        show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
        rw [hc1]
      have hcc : colAt r (t + 1) j = colAt r t j := by
        show ((r.state (t + 1)).conf j).1.2 = ((r.state t).conf j).1.2
        rw [hc1]
      rw [hpos]
      exact ih j y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, _, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t j a cf he hph0
      have hpos : r.posAt (t + 1) j = r.posAt t j := hc1
      have hc' : (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 = cAlign2 := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [d_cAlign2_rule_y _ _ _ hc', hcf, hpos]
    · have hcc : colAt r (t + 1) j = colAt r t j := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih j y (hcc ▸ hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t j) y := hon
      obtain ⟨u, _, hqu⟩ := pc_segment_parameter (r.posAt t j) y q hq
      have hq1 : q.ofLp 1 = (r.posAt t j).ofLp 1 := by
        rw [hqu]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show y.ofLp 1 = (r.posAt t j).ofLp 1 from hy]; ring
      have hpos : r.posAt (t + 1) j = q := hc1
      rw [hpos]
      exact hy.trans hq1.symm
    · rw [hp1] at hph; cases hph

theorem d_vertex_rule_pos {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col)
    (O : Finset (P × Col)) (hout : (gRule σ p col O).1 = cVertex) : (gRule σ p col O).2 = p := by
  have h1 : ∀ (col' : Col) (p' : P) (O' : Finset (P × Col)),
      (bRule p' col' O').1 = cVertex → (bRule p' col' O').2 = p' := by
    intro col' p' O' hb
    unfold bRule at hb ⊢
    by_cases hc : col' = cOff ∨ col' = cMid
    · rw [ite_eq_left hc] at hb; unfold offRule at hb; split_ifs at hb
      · unfold interRule at hb; split_ifs at hb <;> (dsimp only at hb; first | exact absurd hb (by decide) | (rcases hc with rfl | rfl <;> exact absurd hb (by decide)))
      · unfold selectRule markCol at hb; split_ifs at hb <;> (dsimp only at hb; first | exact absurd hb (by decide) | (rcases hc with rfl | rfl <;> exact absurd hb (by decide)))
    rw [ite_eq_right hc] at hb ⊢
    by_cases h1 : col' = cCand; · rw [ite_eq_left h1] at hb; unfold candRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h1] at hb ⊢
    by_cases h3 : col' = cVmove; · rw [ite_eq_left h3] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h3] at hb ⊢
    by_cases h4 : col' = cHmove; · rw [ite_eq_left h4] at hb; unfold hmoveRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h4] at hb ⊢
    by_cases h5 : col' = cAmove; · rw [ite_eq_left h5] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h5] at hb ⊢
    by_cases h6 : col' = cPivot; · rw [ite_eq_left h6] at hb; unfold pivotRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h6] at hb ⊢
    by_cases h7 : col' = cFree; · rw [ite_eq_left h7] at hb; unfold freeRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h7] at hb ⊢
    by_cases h7' : col' = cPrefree; · rw [ite_eq_left h7'] at hb; unfold prefreeRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h7'] at hb ⊢
    by_cases h8 : col' = cExpansion; · rw [ite_eq_left h8] at hb; unfold expRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h8] at hb ⊢
    by_cases h9 : col' = cPemove; · rw [ite_eq_left h9] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h9] at hb ⊢
    by_cases h10 : col' = cExpanded; · rw [ite_eq_left h10] at hb; unfold expandedRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h10] at hb ⊢
    by_cases h11 : col' = cVertex
    · rw [ite_eq_left h11] at hb ⊢; unfold vertexRule at hb ⊢; split_ifs at hb ⊢ <;> first | rfl | (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h11] at hb ⊢
    by_cases h12 : col' = cEmove; · rw [ite_eq_left h12]
    rw [ite_eq_right h12] at hb ⊢
    by_cases h13 : col' = cAlign1 ∨ col' = cAlign1o; · rw [ite_eq_left h13] at hb; split_ifs at hb <;> (dsimp only at hb; rcases h13 with rfl | rfl <;> exact absurd hb (by decide))
    rw [ite_eq_right h13] at hb ⊢
    by_cases h14 : col' = cAlign2; · rw [ite_eq_left h14] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h14] at hb ⊢; unfold mvRule at hb ⊢; split_ifs at hb ⊢ <;> first | rfl | (dsimp only at hb; exact absurd hb (by decide))
  rw [gRule_eq] at hout ⊢
  rw [h1 _ _ _ hout, d_flip_idem hσ]

theorem d_vertex_pending {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) :
    ∀ t j (y : P), colAt r t j = cVertex → (r.state t).phase j = .moving y → y = r.posAt t j := by
  intro t
  induction t with
  | zero =>
    intro j y _ h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro j y hc hph
    have hcol : colAt r (t + 1) j ≠ colAt r t j → r.ev t = .compute j := fun hne =>
      (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) j hne).1
    rcases si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl with
      ⟨hc1, hp1⟩ | ⟨-, -, -, hp1⟩ | ⟨he, a, cf, hph0, hc1, hp1⟩ | ⟨y', q, he, hph0, hon, hc1, hp1⟩ |
        ⟨y', -, -, -, hp1⟩
    · have hpos : r.posAt (t + 1) j = r.posAt t j := by
        show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
        rw [hc1]
      have hcc : colAt r (t + 1) j = colAt r t j := by
        show ((r.state (t + 1)).conf j).1.2 = ((r.state t).conf j).1.2
        rw [hc1]
      rw [hpos]
      exact ih j y (hcc ▸ hc) (hp1 ▸ hph)
    · rw [hp1] at hph; cases hph
    · obtain ⟨hcf, σ, hσ, hcn, hpn⟩ := Bridge.compute_gRule inst r d hadm t j a cf he hph0
      have hpos : r.posAt (t + 1) j = r.posAt t j := hc1
      have hc' : (gRule σ (cf j).1 (cf j).2 (gviewF cf j)).1 = cVertex := by
        rw [← hcn]; exact hc
      rw [hpn] at hph
      cases hph
      rw [d_vertex_rule_pos hσ _ _ _ hc', hcf, hpos]
    · have hcc : colAt r (t + 1) j = colAt r t j := by
        by_contra hne
        rw [hcol hne] at he
        cases he
      rw [hp1] at hph
      cases hph
      have hy := ih j y (hcc ▸ hc) hph0
      have hq : q ∈ segment ℝ (r.posAt t j) y := hon
      rw [← hy] at hq
      rw [segment_same] at hq
      have hpos : r.posAt (t + 1) j = q := hc1
      rw [hpos, Set.mem_singleton_iff.1 hq]
    · rw [hp1] at hph; cases hph

theorem d_high_res {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {x y : Fin k} {t₀ t : ℕ} (ht0 : t₀ ≤ t) (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : Win r x y t₀ t) (hent : ∀ s ≤ t, Entrants r {x, y} s)
    {j : Fin k} (hjx : j ≠ x) (hjy : j ≠ y)
    (hc : colAt r t j = cVertex ∨ colAt r t j = cEmove ∨ colAt r t j = cMv3 ∨ colAt r t j = cMv4) :
    lpY r x t₀ ≤ r.posAt t j 1 ∧ lpY r x t₀ ≤ tgt r t j 1 := by
  have hAt := hA t ht0 (le_refl _)
  obtain ⟨hw, _, hpiv, hrest, hdodge, hexp, hsnap, _⟩ := hAt
  have hpos_ge : lpY r x t₀ ≤ r.posAt t j 1 := by
    rcases hc with h | h | h | h
    · exact hrest.2.2.1 j (Finset.mem_insert.2 (Or.inl h))
    · exact hrest.2.2.1 j (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
    · exact (hdodge.2.2.2.2.2.1 j h).1
    · exact (hdodge.2.2.2.2.2.2.1 j h).1
  refine ⟨hpos_ge, ?_⟩
  cases hph : (r.state t).phase j with
  | idle =>
    simpa [tgt, hph] using hpos_ge
  | moving z =>
    have hz : tgt r t j = z := by dsimp [tgt]; rw [hph]
    rw [hz]
    rcases hc with h | h | h | h
    · rw [d_vertex_pending inst r d hadm t j z h hph]; exact hpos_ge
    · have hex_piv : colAt r t x ∈ expFam ∨ colAt r t y ∈ expFam := hWin.1 j h
      obtain ⟨_, _, _, _, _, _, _, _, he_cl, _⟩ := hexp hex_piv
      obtain ⟨_, _, _, _, hz_eq, _⟩ := he_cl j h
      rw [(hz_eq z hph).1]
      exact hpos_ge
    · exact (hdodge.2.2.2.2.2.1 j h).2.2 z hph |>.1
    · exact ((hdodge.2.2.2.2.2.2.1 j h).2.2.1 z hph).1
  | looked a' cf' =>
    have htgt := tgt_looked inst r d hadm t j a' cf' hph
    obtain ⟨hcf, hcol_cf, σ', hσ', htgt_eq⟩ := htgt
    rw [htgt_eq, gRule_eq, flip_apply1, hcol_cf]
    rcases hc with h | h | h | h
    · rw [h]
      unfold bRule
      simp only [show cVertex ≠ cOff by decide, show cVertex ≠ cMid by decide,
        show cVertex ≠ cCand by decide, show cVertex ≠ cVmove by decide,
        show cVertex ≠ cHmove by decide, show cVertex ≠ cAmove by decide,
        show cVertex ≠ cPivot by decide, show cVertex ≠ cPrefree by decide, show cVertex ≠ cFree by decide,
        show cVertex ≠ cExpansion by decide, show cVertex ≠ cPemove by decide,
        show cVertex ≠ cExpanded by decide, ↓reduceIte, or_self]
      unfold vertexRule
      split_ifs <;> simp [flip_apply1, hcf, hpos_ge]
    · rw [h]
      unfold bRule
      simp only [show cEmove ≠ cOff by decide, show cEmove ≠ cMid by decide,
        show cEmove ≠ cCand by decide, show cEmove ≠ cVmove by decide,
        show cEmove ≠ cHmove by decide, show cEmove ≠ cAmove by decide,
        show cEmove ≠ cPivot by decide, show cEmove ≠ cPrefree by decide, show cEmove ≠ cFree by decide,
        show cEmove ≠ cExpansion by decide, show cEmove ≠ cPemove by decide,
        show cEmove ≠ cExpanded by decide, show cEmove ≠ cVertex by decide, ↓reduceIte, or_self]
      simp [flip_apply1, hcf, hpos_ge]
    · obtain ⟨m, hm0, hmt, _, _, hcf_m, _⟩ := hsnap j a' cf' hph |>.resolve_right (by
        rintro ⟨hph0, _⟩
        have hcol0 := readyW_cols hw j
        have hcol_eq : colAt r t j = colAt r t₀ j := by
          -- no compute of j in [t₀, t)
          have h1 : ∀ u, t₀ ≤ u → u ≤ t → (∀ s', t₀ ≤ s' → s' < u → r.ev s' ≠ .compute j) →
              colAt r u j = colAt r t₀ j := by
            intro u hu0 hut hno
            induction u with
            | zero => rw [show t₀ = 0 by omega]
            | succ u ihu =>
              by_cases hu : t₀ ≤ u
              · have hne : r.ev u ≠ .compute j := hno u hu (Nat.lt_succ_self u)
                have hk := col_keep r u j hne
                exact hk.trans (ihu hu (by omega) (fun s' hs1 hs2 => hno s' hs1 (hs2.trans (Nat.lt_succ_self u))))
              · have : u + 1 = t₀ := by omega
                rw [this]
          exact h1 t ht0 le_rfl (fun s' hs1 hs2 => ‹∀ s', t₀ ≤ s' → s' < t → r.ev s' ≠ .compute j› s' hs1 hs2)
        rw [← hcol_eq, h] at hcol0
        rcases hcol0 with h0 | h0 | h0 <;> revert h0 <;> decide)
      rw [h]
      unfold bRule mvRule
      simp only [show cMv3 ≠ cOff by decide, show cMv3 ≠ cMid by decide,
        show cMv3 ≠ cCand by decide, show cMv3 ≠ cVmove by decide,
        show cMv3 ≠ cHmove by decide, show cMv3 ≠ cAmove by decide,
        show cMv3 ≠ cPivot by decide, show cMv3 ≠ cPrefree by decide, show cMv3 ≠ cFree by decide,
        show cMv3 ≠ cExpansion by decide, show cMv3 ≠ cPemove by decide,
        show cMv3 ≠ cExpanded by decide, show cMv3 ≠ cVertex by decide,
        show cMv3 ≠ cEmove by decide, show cMv3 ≠ cAlign1 by decide, show cMv3 ≠ cAlign1o by decide,
        show cMv3 ≠ cAlign2 by decide, show cMv3 ≠ cMv4 by decide,
        show cMv3 ≠ cMv1 by decide, show cMv3 ≠ cMv2 by decide, ↓reduceIte, or_self]
      by_cases htp : ¬ TwoPiv (flipO σ' (gviewF cf' j))
      · rw [ite_eq_left htp, flip_apply1, hcf]; exact hpos_ge
      · rw [ite_eq_right htp, d_v1]
        have htp_pos : TwoPiv (flipO σ' (gviewF cf' j)) := not_not.1 htp
        set Om := (gviewF cf' j).image (fun z => (flipX σ' z.1, z.2))
        have hOm_eq : Om = (gviewF (r.state m).seen j).image (fun z => (flipX σ' z.1, z.2)) := by
          rw [← hcf_m]
        have hAm := (hA m hm0 hmt.le).2
        have htp' : TwoPiv ((gviewF (r.state m).seen j).image (fun z => (flipX σ' z.1, z.2))) := by
          rwa [← hOm_eq]
        obtain ⟨hpYm, _⟩ := d_pivots hAm (hent m hmt.le) hσ' htp'
        have htop_ge : pY Om ≤ topY Om (sgn (flipX σ' (cf' j).1 0 - cx Om)) := by
          unfold topY; split_ifs <;> first | exact le_max_left _ _ | exact le_rfl
        rw [hOm_eq, hpYm, ← hOm_eq] at htop_ge
        change lpY r x t₀ ≤ topY (flipO σ' (gviewF cf' j)) (sgn ((flipX σ' (cf' j).1).ofLp 0 - cx (flipO σ' (gviewF cf' j)))) + 3
        change lpY r x t₀ ≤ topY Om (sgn ((flipX σ' (cf' j).1).ofLp 0 - cx Om)) at htop_ge
        have : topY (flipO σ' (gviewF cf' j)) (sgn ((flipX σ' (cf' j).1).ofLp 0 - cx (flipO σ' (gviewF cf' j)))) =
            topY Om (sgn ((flipX σ' (cf' j).1).ofLp 0 - cx Om)) := rfl
        rw [this]
        linarith only [htop_ge]
    · rw [h]
      unfold bRule mvRule
      simp [show cMv4 ≠ cOff by decide, show cMv4 ≠ cMid by decide,
        show cMv4 ≠ cCand by decide, show cMv4 ≠ cVmove by decide,
        show cMv4 ≠ cHmove by decide, show cMv4 ≠ cAmove by decide,
        show cMv4 ≠ cPivot by decide, show cMv4 ≠ cPrefree by decide, show cMv4 ≠ cFree by decide,
        show cMv4 ≠ cExpansion by decide, show cMv4 ≠ cPemove by decide,
        show cMv4 ≠ cExpanded by decide, show cMv4 ≠ cVertex by decide,
        show cMv4 ≠ cEmove by decide, show cMv4 ≠ cAlign1 by decide, show cMv4 ≠ cAlign1o by decide,
        show cMv4 ≠ cAlign2 by decide, flip_apply1, hcf, hpos_ge]

theorem d_cmv2_src_rule {σ : ℝ} (p : P) (col : Col) (O : Finset (P × Col))
    (hout : (gRule σ p col O).1 = cMv2) : col = cMv1 ∨ col = cMv2 := by
  have h1 : ∀ (col' : Col) (p' : P) (O' : Finset (P × Col)),
      (bRule p' col' O').1 = cMv2 → col' = cMv1 ∨ col' = cMv2 := by
    intro col' p' O' hb
    by_contra hne
    push Not at hne
    unfold bRule at hb
    by_cases hc : col' = cOff ∨ col' = cMid
    · rw [ite_eq_left hc] at hb; unfold offRule at hb; split_ifs at hb
      · unfold interRule at hb; split_ifs at hb <;> (dsimp only at hb; first | exact absurd hb (by decide) | (rcases hc with rfl | rfl <;> exact absurd hb (by decide)))
      · unfold selectRule markCol at hb; split_ifs at hb <;> (dsimp only at hb; first | exact absurd hb (by decide) | (rcases hc with rfl | rfl <;> exact absurd hb (by decide)))
    rw [ite_eq_right hc] at hb
    by_cases h1 : col' = cCand; · rw [ite_eq_left h1] at hb; unfold candRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h1] at hb
    by_cases h3 : col' = cVmove; · rw [ite_eq_left h3] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h3] at hb
    by_cases h4 : col' = cHmove; · rw [ite_eq_left h4] at hb; unfold hmoveRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h4] at hb
    by_cases h5 : col' = cAmove; · rw [ite_eq_left h5] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h5] at hb
    by_cases h6 : col' = cPivot; · rw [ite_eq_left h6] at hb; unfold pivotRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h6] at hb
    by_cases h7 : col' = cFree; · rw [ite_eq_left h7] at hb; unfold freeRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h7] at hb
    by_cases h7' : col' = cPrefree; · rw [ite_eq_left h7'] at hb; unfold prefreeRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h7'] at hb
    by_cases h8 : col' = cExpansion; · rw [ite_eq_left h8] at hb; unfold expRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h8] at hb
    by_cases h9 : col' = cPemove; · rw [ite_eq_left h9] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h9] at hb
    by_cases h10 : col' = cExpanded; · rw [ite_eq_left h10] at hb; unfold expandedRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h10] at hb
    by_cases h11 : col' = cVertex; · rw [ite_eq_left h11] at hb; unfold vertexRule at hb; split_ifs at hb <;> (dsimp only at hb; exact absurd hb (by decide))
    rw [ite_eq_right h11] at hb
    by_cases h12 : col' = cEmove; · rw [ite_eq_left h12] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h12] at hb
    by_cases h13 : col' = cAlign1 ∨ col' = cAlign1o; · rw [ite_eq_left h13] at hb; split_ifs at hb <;> (dsimp only at hb; rcases h13 with rfl | rfl <;> exact absurd hb (by decide))
    rw [ite_eq_right h13] at hb
    by_cases h14 : col' = cAlign2; · rw [ite_eq_left h14] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right h14] at hb
    unfold mvRule at hb
    by_cases ha : col' = cMv4; · rw [ite_eq_left ha] at hb; dsimp only at hb; exact absurd hb (by decide)
    rw [ite_eq_right ha] at hb
    by_cases hb' : ¬ TwoPiv O'; · rw [ite_eq_left hb'] at hb; dsimp only at hb; exact hne.2 hb
    rw [ite_eq_right hb'] at hb
    by_cases hc' : col' = cMv1; · exact hne.1 hc'
    rw [ite_eq_right hc'] at hb
    by_cases hd' : col' = cMv2
    · rw [ite_eq_left hd'] at hb; dsimp only at hb; exact absurd hb (by decide)
    · rw [ite_eq_right hd'] at hb; dsimp only at hb; exact absurd hb (by decide)
  rw [gRule_eq] at hout
  exact h1 _ _ _ hout

theorem d_cmv2_has_cmv1 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {x y : Fin k} {t₀ : ℕ} (hw : ReadyW r x y t₀) {j : Fin k} (hjx : j ≠ x) (hjy : j ≠ y) :
    ∀ t, t₀ ≤ t → colAt r t j = cMv2 →
      ∃ s₁, t₀ ≤ s₁ ∧ s₁ < t ∧ colAt r s₁ j = cMv1 ∧ colAt r (s₁ + 1) j = cMv2 := by
  intro t ht hc
  induction t with
  | zero =>
    have : t₀ = 0 := by omega
    subst this
    have h0 := readyW_cols hw j
    rw [hc] at h0
    rcases h0 with h | h | h <;> exact absurd h (by decide)
  | succ t ih =>
    by_cases ht0 : t₀ ≤ t
    · by_cases hct : colAt r t j = cMv2
      · obtain ⟨s₁, hs1, hst, hc1, hc2⟩ := ih ht0 hct
        exact ⟨s₁, hs1, Nat.lt_succ_of_lt hst, hc1, hc2⟩
      · have hev : r.ev t = .compute j :=
          (EntryLook.el_col (r.state t) (r.adv t) (r.ev t) j (by
            show colAt r (t + 1) j ≠ colAt r t j; rw [hc]; exact Ne.symm hct)).1
        have hc_t := si_cases (r.state t) (r.adv t) (r.ev t) j (r.state (t + 1)) rfl
        rcases hc_t with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, a, cf, hph0, _, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩
        · exfalso; apply hct; rw [← hc]; exact Eq.symm (congrArg (fun x => x.1.2) h1)
        · rw [hev] at h1; cases h1
        · obtain ⟨_, σ, _, hcn, _⟩ := Bridge.compute_gRule inst r d hadm t j a cf hev hph0
          have hcol_cf : (cf j).2 = colAt r t j := (tgt_looked inst r d hadm t j a cf hph0).2.1
          have hcmv12 := d_cmv2_src_rule _ _ _ (hcn.symm.trans hc)
          rw [hcol_cf] at hcmv12
          exact ⟨t, ht0, Nat.lt_succ_self t, hcmv12.resolve_right hct, hc⟩
        · rw [hev] at h1; cases h1
        · rw [hev] at h1; cases h1
    · have : t + 1 = t₀ := by omega
      rw [this] at hc
      have h0 := readyW_cols hw j
      rw [hc] at h0
      rcases h0 with h | h | h <;> exact absurd h (by decide)

theorem d_cAlign1_cMv1_stay_rule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col)
    (O : Finset (P × Col)) (hc : col = cAlign1 ∨ col = cAlign1o ∨ col = cMv1)
    (hout : (gRule σ p col O).1 = cAlign1 ∨ (gRule σ p col O).1 = cAlign1o ∨
      (gRule σ p col O).1 = cMv1) :
    (gRule σ p col O).2 = p := by
  rw [gRule_eq] at hout ⊢
  rcases hc with rfl | rfl | rfl
  · unfold bRule at hout ⊢
    simp (config := {decide := true}) only [ite_true, ite_false, or_true, true_or] at hout ⊢
    split_ifs at hout ⊢
    · dsimp only at hout; exfalso; rcases hout with h | h | h <;> exact absurd h (by decide)
    · exact d_flip_idem hσ p
  · unfold bRule at hout ⊢
    simp (config := {decide := true}) only [ite_true, ite_false, or_true, true_or] at hout ⊢
    split_ifs at hout ⊢
    · dsimp only at hout; exfalso; rcases hout with h | h | h <;> exact absurd h (by decide)
    · exact d_flip_idem hσ p
  · unfold bRule mvRule at hout ⊢
    simp only [show cMv1 ≠ cOff by decide, show cMv1 ≠ cMid by decide,
      show cMv1 ≠ cCand by decide, show cMv1 ≠ cVmove by decide,
      show cMv1 ≠ cHmove by decide, show cMv1 ≠ cAmove by decide,
      show cMv1 ≠ cPivot by decide, show cMv1 ≠ cPrefree by decide, show cMv1 ≠ cFree by decide,
      show cMv1 ≠ cExpansion by decide, show cMv1 ≠ cPemove by decide,
      show cMv1 ≠ cExpanded by decide, show cMv1 ≠ cVertex by decide,
      show cMv1 ≠ cEmove by decide, show cMv1 ≠ cAlign1 by decide, show cMv1 ≠ cAlign1o by decide,
      show cMv1 ≠ cAlign2 by decide, show cMv1 ≠ cMv4 by decide, ↓reduceIte, or_self] at hout ⊢
    by_cases htp : ¬ TwoPiv (flipO σ O)
    · rw [ite_eq_left htp]; exact d_flip_idem hσ p
    · rw [ite_eq_right htp] at hout
      dsimp only at hout; exfalso; rcases hout with h | h | h <;> exact absurd h (by decide)

theorem d_sgn_ne_zero {x : ℝ} (hx : sgn x ≠ 0) : sgn x = 1 ∨ sgn x = -1 := by
  unfold sgn at hx ⊢
  split_ifs at hx ⊢
  · left; rfl
  · right; rfl
  · exact absurd rfl hx

/-- The side of an alignment move is `1` or `-1` (thin application of the shared lemma). -/
theorem d_alignSide_pm1 (p : P) (O : Finset (P × Col)) :
    alignSide p O = 1 ∨ alignSide p O = -1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DAlignsidePm1.alignSide_pm1 p O

theorem d_off_mid_to_align_rule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col)
    (O : Finset (P × Col)) (hc : col = cOff ∨ col = cMid)
    (hout : (gRule σ p col O).1 = cAlign1 ∨ (gRule σ p col O).1 = cAlign1o ∨
      (gRule σ p col O).1 = cMv1) :
    (gRule σ p col O).2 1 = p 1 + 3 ∧ ((gRule σ p col O).2 0 - p 0) ^ 2 < 4 := by
  rw [gRule_eq] at hout ⊢
  rw [flip_apply1, flip_apply0]
  have hσ2 := sq_sigma hσ
  have h0sq : ∀ a : ℝ, (σ * a - p 0) ^ 2 = (a - (flipX σ p) 0) ^ 2 := fun a => by
    rw [flip_apply0]
    have : σ * a - p 0 = σ * (a - σ * p 0) := by
      have : σ * (σ * p 0) = p 0 := by linear_combination p 0 * hσ2
      linarith only [this]
    rw [this, mul_pow]
    linear_combination (a - σ * p 0) ^ 2 * hσ2
  rw [h0sq]
  rcases hc with rfl | rfl <;> (
  unfold bRule offRule at hout ⊢
  simp only [or_true, true_or, ↓reduceIte] at hout ⊢
  by_cases ho : TwoPiv (flipO σ O) ∧ (flipX σ p) 1 < pY (flipO σ O)
  · rw [ite_eq_left ho] at hout ⊢
    unfold interRule at hout ⊢
    split_ifs at hout ⊢ with hi1 hi2 hi3 hi4
    · dsimp only at hout; exfalso; rcases hout with h | h | h <;> exact absurd h (by decide)
    · have hT := d_sgn_ne_zero hi3.1
      have hy := UpAngleFeas.upDest'_y (flipX σ p) (flipO σ O)
        (sgn (flipX σ p 0 - cx (flipO σ O))) (show (0 : ℝ) < 3 by norm_num)
      have hsh := UpAngleFeas.upDest'_shift (flipX σ p) (flipO σ O) hT
      rw [flip_apply1] at hy
      refine ⟨hy, ?_⟩
      have hsq : (upDest' (flipX σ p) (flipO σ O) (sgn (flipX σ p 0 - cx (flipO σ O))) 3 0 -
          flipX σ p 0) ^ 2 = (sgn (flipX σ p 0 - cx (flipO σ O)) *
          (upDest' (flipX σ p) (flipO σ O) (sgn (flipX σ p 0 - cx (flipO σ O))) 3 0 -
            flipX σ p 0)) ^ 2 := by
        rcases hT with h | h <;> rw [h] <;> ring
      show (upDest' (flipX σ p) (flipO σ O) (sgn (flipX σ p 0 - cx (flipO σ O))) 3 0 -
          flipX σ p 0) ^ 2 < 4
      rw [hsq]
      nlinarith only [hsh.1, hsh.2]
    · dsimp only at hout; exfalso; rcases hout with h | h | h <;> exact absurd h (by decide)
    · have hs := d_up (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2)))
        (alignSide (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))))
        (d_alignSide_pm1 _ _)
      rw [flip_apply1] at hs
      exact ⟨hs.1, hs.2.2⟩
    · have hs := d_up (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2)))
        (alignSide (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))))
        (d_alignSide_pm1 _ _)
      rw [flip_apply1] at hs
      exact ⟨hs.1, hs.2.2⟩
    · dsimp only at hout; exfalso; rcases hout with h | h | h <;> exact absurd h (by decide)
  · rw [ite_eq_right ho] at hout ⊢
    unfold selectRule markCol at hout
    split_ifs at hout <;> (dsimp only at hout; exfalso; rcases hout with h | h | h <;> exact absurd h (by decide)))

theorem d_no_rule_to_align {σ : ℝ} (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col ≠ cOff ∧ col ≠ cMid ∧ col ≠ cAlign1 ∧ col ≠ cAlign1o ∧ col ≠ cMv1) :
    (gRule σ p col O).1 ≠ cAlign1 ∧ (gRule σ p col O).1 ≠ cAlign1o ∧
      (gRule σ p col O).1 ≠ cMv1 := by
  have h1 : ∀ (col' : Col) (p' : P) (O' : Finset (P × Col)),
      col' ≠ cOff ∧ col' ≠ cMid ∧ col' ≠ cAlign1 ∧ col' ≠ cAlign1o ∧ col' ≠ cMv1 →
      (bRule p' col' O').1 ≠ cAlign1 ∧ (bRule p' col' O').1 ≠ cAlign1o ∧
        (bRule p' col' O').1 ≠ cMv1 := by
    intro col' p' O' hne
    unfold bRule
    rw [ite_eq_right (by rintro (h | h); exact hne.1 h; exact hne.2.1 h)]
    by_cases h1 : col' = cCand; · rw [ite_eq_left h1]; unfold candRule; split_ifs <;> (dsimp only; decide)
    rw [ite_eq_right h1]
    by_cases h3 : col' = cVmove; · rw [ite_eq_left h3]; dsimp only; decide
    rw [ite_eq_right h3]
    by_cases h4 : col' = cHmove; · rw [ite_eq_left h4]; unfold hmoveRule; split_ifs <;> (dsimp only; decide)
    rw [ite_eq_right h4]
    by_cases h5 : col' = cAmove; · rw [ite_eq_left h5]; dsimp only; decide
    rw [ite_eq_right h5]
    by_cases h6 : col' = cPivot; · rw [ite_eq_left h6]; unfold pivotRule; split_ifs <;> (dsimp only; decide)
    rw [ite_eq_right h6]
    by_cases h7 : col' = cFree; · rw [ite_eq_left h7]; unfold freeRule; split_ifs <;> (dsimp only; decide)
    rw [ite_eq_right h7]
    by_cases h7' : col' = cPrefree; · rw [ite_eq_left h7']; unfold prefreeRule; split_ifs <;> (dsimp only; decide)
    rw [ite_eq_right h7']
    by_cases h8 : col' = cExpansion; · rw [ite_eq_left h8]; unfold expRule; split_ifs <;> (dsimp only; decide)
    rw [ite_eq_right h8]
    by_cases h9 : col' = cPemove; · rw [ite_eq_left h9]; dsimp only; decide
    rw [ite_eq_right h9]
    by_cases h10 : col' = cExpanded; · rw [ite_eq_left h10]; unfold expandedRule; split_ifs <;> (dsimp only; decide)
    rw [ite_eq_right h10]
    by_cases h11 : col' = cVertex; · rw [ite_eq_left h11]; unfold vertexRule; split_ifs <;> (dsimp only; decide)
    rw [ite_eq_right h11]
    by_cases h12 : col' = cEmove; · rw [ite_eq_left h12]; dsimp only; decide
    rw [ite_eq_right h12]
    rw [ite_eq_right (by rintro (h | h); exact hne.2.2.1 h; exact hne.2.2.2.1 h)]
    by_cases h14 : col' = cAlign2; · rw [ite_eq_left h14]; dsimp only; decide
    rw [ite_eq_right h14]
    unfold mvRule
    split_ifs <;> (dsimp only; first | decide | exact ⟨hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2⟩ | exact absurd ‹_› hne.2.2.2.2)
  rw [gRule_eq]
  exact h1 col _ _ hc

theorem d_align_traj {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {j : Fin k} {s₀ t : ℕ} (hst : s₀ < t) (hev : r.ev s₀ = .look j) (hidle : (r.state s₀).phase j = .idle)
    (hc0 : colAt r s₀ j = cOff ∨ colAt r s₀ j = cMid)
    (hno_off : ∀ v, s₀ < v → v < t → r.ev v = .look j → (r.state v).phase j = .idle →
      ¬ (colAt r v j = cOff ∨ colAt r v j = cMid))
    (hcol_t : colAt r t j = cAlign1 ∨ colAt r t j = cAlign1o ∨ colAt r t j = cMv1) :
    r.posAt s₀ j 1 ≤ r.posAt t j 1 ∧ r.posAt t j 1 ≤ r.posAt s₀ j 1 + 3 ∧
      (r.posAt t j 0 - r.posAt s₀ j 0) ^ 2 < 4 ∧
      ∀ y : P, (r.state t).phase j = .moving y →
        r.posAt s₀ j 1 ≤ y 1 ∧ y 1 ≤ r.posAt s₀ j 1 + 3 ∧ (y 0 - r.posAt s₀ j 0) ^ 2 < 4 := by
  set cf0 := (r.state s₀).seen
  have hph_s1 : (r.state (s₀ + 1)).phase j = .looked (r.adv s₀) cf0 :=
    by
      have e : r.state (s₀ + 1) = (r.state s₀).run _ _ (r.adv s₀) (r.ev s₀) := rfl
      rw [e, hev]
      simp only [Assemble.PlaneEvents.EState.run, hidle, Function.update_self]
      rfl
  have htgt0 := tgt_looked inst r d hadm (s₀ + 1) j (r.adv s₀) cf0 hph_s1
  obtain ⟨hcf0, hcol_cf0, σ₀, hσ₀, htgt0_eq⟩ := htgt0
  set dest0 := tgt r (s₀ + 1) j
  have hpos_s1 : r.posAt (s₀ + 1) j = r.posAt s₀ j := by
    have hc := si_cases (r.state s₀) (r.adv s₀) (r.ev s₀) j (r.state (s₀ + 1)) rfl
    rcases hc with ⟨hc1, _⟩ | ⟨_, _, hc1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩
    · exact congrArg (fun x => x.1.1) hc1
    · exact congrArg (fun x => x.1.1) hc1
    · rw [hev] at h1; cases h1
    · rw [hev] at h1; cases h1
    · rw [hev] at h1; cases h1
  have hcol_s1 : colAt r (s₀ + 1) j = colAt r s₀ j := by
    have hc := si_cases (r.state s₀) (r.adv s₀) (r.ev s₀) j (r.state (s₀ + 1)) rfl
    rcases hc with ⟨hc1, _⟩ | ⟨_, _, hc1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩
    · exact congrArg (fun x => x.1.2) hc1
    · exact congrArg (fun x => x.1.2) hc1
    · rw [hev] at h1; cases h1
    · rw [hev] at h1; cases h1
    · rw [hev] at h1; cases h1
  have hdest_bds : (∃ u, s₀ + 1 ≤ u ∧ u < t ∧ (colAt r u j = cOff ∨ colAt r u j = cMid) ∧
      r.ev u = .compute j ∧ (r.state u).phase j = .looked (r.adv s₀) cf0 ∧
      (colAt r (u + 1) j = cAlign1 ∨ colAt r (u + 1) j = cAlign1o ∨ colAt r (u + 1) j = cMv1)) →
      dest0 1 = r.posAt s₀ j 1 + 3 ∧ (dest0 0 - r.posAt s₀ j 0) ^ 2 < 4 := by
    rintro ⟨u, -, -, hcu, hev_u, hph_u, hnext⟩
    obtain ⟨hcf_u, σ_u, hσ_u, hcn_u, hpn_u⟩ :=
      Bridge.compute_gRule inst r d hadm u j (r.adv s₀) cf0 hev_u hph_u
    have htgt_u : tgt r u j = dest0 := by
      simp only [dest0, tgt, hph_u, hph_s1]
      rfl
    have hy_eq : dest0 = (gRule σ_u (cf0 j).1 (cf0 j).2 (gviewF cf0 j)).2 := by
      have hc := si_cases (r.state u) (r.adv u) (r.ev u) j (r.state (u + 1)) rfl
      rcases hc with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, a', cf', hph', _, hp1⟩ | ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩
      · rw [h2, hph_u] at hpn_u; cases hpn_u
      · rw [hev_u] at h1; cases h1
      · rw [hph_u] at hph'; cases hph'
        rw [hp1] at hpn_u
        injection hpn_u with h_eq
        rw [← htgt_u, tgt, hph_u]
        exact h_eq
      · rw [hev_u] at h1; cases h1
      · rw [hev_u] at h1; cases h1
    have hcol_cf0' : (cf0 j).2 = cOff ∨ (cf0 j).2 = cMid := by
      rw [hcol_cf0, hcol_s1]; exact hc0
    have hout : (gRule σ_u (cf0 j).1 (cf0 j).2 (gviewF cf0 j)).1 = cAlign1 ∨
        (gRule σ_u (cf0 j).1 (cf0 j).2 (gviewF cf0 j)).1 = cAlign1o ∨
        (gRule σ_u (cf0 j).1 (cf0 j).2 (gviewF cf0 j)).1 = cMv1 := by
      rwa [← hcn_u]
    have h1 := d_off_mid_to_align_rule hσ_u (cf0 j).1 (cf0 j).2 (gviewF cf0 j) hcol_cf0' hout
    rwa [← hy_eq, hcf0, hpos_s1] at h1
  let Good (u : ℕ) : Prop :=
    r.posAt u j ∈ segment ℝ (r.posAt s₀ j) dest0 ∧
    (∀ (y : P), (r.state u).phase j = .moving y → y ∈ segment ℝ (r.posAt s₀ j) dest0) ∧
    (∀ a' cf', (r.state u).phase j = .looked a' cf' →
      (colAt r u j = cOff ∨ colAt r u j = cMid) → a' = r.adv s₀ ∧ cf' = cf0)
  let Dead (u : ℕ) : Prop :=
    colAt r u j ≠ cAlign1 ∧ colAt r u j ≠ cAlign1o ∧ colAt r u j ≠ cMv1 ∧
    ∀ a' cf', (r.state u).phase j = .looked a' cf' → colAt r u j ≠ cOff ∧ colAt r u j ≠ cMid
  have hP : ∀ u, s₀ + 1 ≤ u → u ≤ t →
      (Good u ∧ (colAt r u j = cAlign1 ∨ colAt r u j = cAlign1o ∨ colAt r u j = cMv1 →
        dest0 1 = r.posAt s₀ j 1 + 3 ∧ (dest0 0 - r.posAt s₀ j 0) ^ 2 < 4)) ∨ Dead u := by
    intro u hu1 hut
    induction u with
    | zero => omega
    | succ u ihu =>
      by_cases hu : s₀ + 1 ≤ u
      · have hstep_col : colAt r (u + 1) j ≠ colAt r u j → r.ev u = .compute j := fun hne =>
          (EntryLook.el_col (r.state u) (r.adv u) (r.ev u) j hne).1
        rcases ihu hu (Nat.le_of_succ_le hut) with ⟨⟨hseg, hmv, hlk⟩, hbds⟩ | ⟨hd1, hd2, hd2', hdl⟩
        · rcases si_cases (r.state u) (r.adv u) (r.ev u) j (r.state (u + 1)) rfl with
            ⟨hc1, hp1⟩ | ⟨hev_u, hid_u, hc1, hp1⟩ | ⟨hev_u, a, cf, hph_u, hc1, hp1⟩ |
            ⟨y', q, hev_u, hph_u, hon, hc1, hp1⟩ | ⟨y', hev_u, hph_u, hc1, hp1⟩
          · left
            have hpos : r.posAt (u + 1) j = r.posAt u j := congrArg (fun x => x.1.1) hc1
            have hcol : colAt r (u + 1) j = colAt r u j := congrArg (fun x => x.1.2) hc1
            refine ⟨⟨hpos ▸ hseg, fun y hy => hmv y (hp1 ▸ hy), fun a' cf' hph' hc' =>
              hlk a' cf' (hp1 ▸ hph') (hcol ▸ hc')⟩, fun h => hbds (hcol ▸ h)⟩
          · have hpos : r.posAt (u + 1) j = r.posAt u j := congrArg (fun x => x.1.1) hc1
            have hcol : colAt r (u + 1) j = colAt r u j := congrArg (fun x => x.1.2) hc1
            have hno := hno_off u (by omega) (by omega) hev_u hid_u
            left
            refine ⟨⟨hpos ▸ hseg, ?_, ?_⟩, fun h => hbds (hcol ▸ h)⟩
            · intro y hy; rw [hp1] at hy; cases hy
            · intro a' cf' hph' hc'
              exfalso; apply hno; rwa [← hcol]
          · obtain ⟨hcf_u, σ_u, hσ_u, hcn_u, hpn_u⟩ :=
              Bridge.compute_gRule inst r d hadm u j a cf hev_u hph_u
            have hpos : r.posAt (u + 1) j = r.posAt u j := hc1
            by_cases hc_off : colAt r u j = cOff ∨ colAt r u j = cMid
            · obtain ⟨rfl, rfl⟩ := hlk a cf hph_u hc_off
              by_cases hc_next : colAt r (u + 1) j = cAlign1 ∨ colAt r (u + 1) j = cAlign1o ∨
                  colAt r (u + 1) j = cMv1
              · left
                refine ⟨⟨hpos ▸ hseg, fun y hy => ?_, fun a' cf' hph' => by rw [hp1] at hph'; cases hph'⟩,
                  fun _ => hdest_bds ⟨u, hu, hut, hc_off, hev_u, hph_u, hc_next⟩⟩
                rw [hp1] at hy; cases hy
                have htgt_u : tgt r u j = dest0 := by simp only [dest0, tgt, hph_u, hph_s1]; rfl
                rw [← htgt_u, tgt, hph_u]
                exact right_mem_segment ℝ _ _
              · right
                push Not at hc_next
                refine ⟨hc_next.1, hc_next.2.1, hc_next.2.2, fun a' cf' hph' => by rw [hp1] at hph'; cases hph'⟩
            · by_cases hc_am : colAt r u j = cAlign1 ∨ colAt r u j = cAlign1o ∨ colAt r u j = cMv1
              · by_cases hc_next : colAt r (u + 1) j = cAlign1 ∨ colAt r (u + 1) j = cAlign1o ∨
                  colAt r (u + 1) j = cMv1
                · left
                  refine ⟨⟨hpos ▸ hseg, fun y hy => ?_, fun a' cf' hph' => by rw [hp1] at hph'; cases hph'⟩,
                    fun _ => hbds hc_am⟩
                  rw [hpn_u] at hy; cases hy
                  have hcol_cf : (cf j).2 = colAt r u j := (tgt_looked inst r d hadm u j a cf hph_u).2.1
                  have hout : (gRule σ_u (cf j).1 (cf j).2 (gviewF cf j)).1 = cAlign1 ∨
                      (gRule σ_u (cf j).1 (cf j).2 (gviewF cf j)).1 = cAlign1o ∨
                      (gRule σ_u (cf j).1 (cf j).2 (gviewF cf j)).1 = cMv1 := by
                    rwa [← hcn_u]
                  rw [d_cAlign1_cMv1_stay_rule hσ_u _ _ _ (hcol_cf ▸ hc_am) hout, hcf_u]
                  exact hseg
                · right
                  push Not at hc_next
                  refine ⟨hc_next.1, hc_next.2.1, hc_next.2.2, fun a' cf' hph' => by rw [hp1] at hph'; cases hph'⟩
              · right
                push Not at hc_am hc_off
                have hcol_cf : (cf j).2 = colAt r u j := (tgt_looked inst r d hadm u j a cf hph_u).2.1
                have hne_out := d_no_rule_to_align (cf j).1 (cf j).2 (gviewF cf j) (σ := σ_u)
                  (by rw [hcol_cf]; exact ⟨hc_off.1, hc_off.2, hc_am.1, hc_am.2.1, hc_am.2.2⟩)
                rw [← hcn_u] at hne_out
                refine ⟨hne_out.1, hne_out.2.1, hne_out.2.2, fun a' cf' hph' => by rw [hp1] at hph'; cases hph'⟩
          · left
            have hpos : r.posAt (u + 1) j = q := hc1
            have hcol : colAt r (u + 1) j = colAt r u j := by
              by_contra hne; rw [hstep_col hne] at hev_u; cases hev_u
            have hy_seg := hmv y' hph_u
            have hq_seg : q ∈ segment ℝ (r.posAt u j) y' := hon
            have hq_in : q ∈ segment ℝ (r.posAt s₀ j) dest0 :=
              (convex_segment (r.posAt s₀ j) dest0).segment_subset hseg hy_seg hq_seg
            refine ⟨⟨hpos ▸ hq_in, fun y hy => ?_, fun a' cf' hph' => by rw [hp1] at hph'; cases hph'⟩,
              fun h => hbds (hcol ▸ h)⟩
            rw [hp1] at hy; cases hy; exact hy_seg
          · left
            have hpos : r.posAt (u + 1) j = y' := hc1
            have hcol : colAt r (u + 1) j = colAt r u j := by
              by_contra hne; rw [hstep_col hne] at hev_u; cases hev_u
            have hy_seg := hmv y' hph_u
            refine ⟨⟨hpos ▸ hy_seg, (fun y hy => by rw [hp1] at hy; cases hy),
              (fun a' cf' hph' => by rw [hp1] at hph'; cases hph')⟩, fun h => hbds (hcol ▸ h)⟩
        · right
          rcases si_cases (r.state u) (r.adv u) (r.ev u) j (r.state (u + 1)) rfl with
            ⟨hc1, hp1⟩ | ⟨hev_u, hid_u, hc1, hp1⟩ | ⟨hev_u, a, cf, hph_u, _, hp1⟩ |
            ⟨_, _, hev_u, _, _, _, hp1⟩ | ⟨_, hev_u, _, _, hp1⟩
          · have hcol : colAt r (u + 1) j = colAt r u j := congrArg (fun x => x.1.2) hc1
            exact ⟨hcol ▸ hd1, hcol ▸ hd2, hcol ▸ hd2', fun a' cf' hph' => hcol ▸ hdl a' cf' (hp1 ▸ hph')⟩
          · have hcol : colAt r (u + 1) j = colAt r u j := congrArg (fun x => x.1.2) hc1
            have hno := hno_off u (by omega) (by omega) hev_u hid_u
            push Not at hno
            exact ⟨hcol ▸ hd1, hcol ▸ hd2, hcol ▸ hd2', fun a' cf' _ => hcol ▸ hno⟩
          · obtain ⟨_, σ_u, _, hcn_u, _⟩ := Bridge.compute_gRule inst r d hadm u j a cf hev_u hph_u
            have hcol_cf : (cf j).2 = colAt r u j := (tgt_looked inst r d hadm u j a cf hph_u).2.1
            have h34 := hdl a cf hph_u
            have hne_out := d_no_rule_to_align (cf j).1 (cf j).2 (gviewF cf j) (σ := σ_u)
              (by rw [hcol_cf]; exact ⟨h34.1, h34.2, hd1, hd2, hd2'⟩)
            rw [← hcn_u] at hne_out
            exact ⟨hne_out.1, hne_out.2.1, hne_out.2.2, fun a' cf' hph' => by rw [hp1] at hph'; cases hph'⟩
          · have hcol : colAt r (u + 1) j = colAt r u j := by
              by_contra hne; rw [hstep_col hne] at hev_u; cases hev_u
            exact ⟨hcol ▸ hd1, hcol ▸ hd2, hcol ▸ hd2', fun a' cf' hph' => by rw [hp1] at hph'; cases hph'⟩
          · have hcol : colAt r (u + 1) j = colAt r u j := by
              by_contra hne; rw [hstep_col hne] at hev_u; cases hev_u
            exact ⟨hcol ▸ hd1, hcol ▸ hd2, hcol ▸ hd2', fun a' cf' hph' => by rw [hp1] at hph'; cases hph'⟩
      · obtain ⟨rfl⟩ : u = s₀ := by omega
        left
        refine ⟨⟨?_, (fun y hy => by rw [hph_s1] at hy; cases hy),
          (fun a' cf' hph' _ => by rw [hph_s1] at hph'; cases hph'; exact ⟨rfl, rfl⟩)⟩,
          fun h => by
            exfalso; rw [hcol_s1] at h
            rcases hc0 with h0 | h0 <;> rcases h with h | h | h <;> rw [h0] at h <;> exact absurd h (by decide)⟩
        rw [hpos_s1]
        exact left_mem_segment ℝ _ _
  rcases hP t (by omega) le_rfl with ⟨⟨hseg, hmv, _⟩, hbds⟩ | ⟨hd1, hd2, hd2', _⟩
  · have hb := hbds hcol_t
    have hseg_bds : ∀ z : P, z ∈ segment ℝ (r.posAt s₀ j) dest0 →
        r.posAt s₀ j 1 ≤ z 1 ∧ z 1 ≤ r.posAt s₀ j 1 + 3 ∧ (z 0 - r.posAt s₀ j 0) ^ 2 < 4 := by
      intro z hz
      obtain ⟨w, hw, hwt⟩ := pc_segment_parameter (r.posAt s₀ j) dest0 z hz
      have h0 : z 0 = r.posAt s₀ j 0 + w * (dest0 0 - r.posAt s₀ j 0) := by
        rw [hwt]; simp
      have h1 : z 1 = r.posAt s₀ j 1 + w * (dest0 1 - r.posAt s₀ j 1) := by
        rw [hwt]; simp
      rw [h1, hb.1, add_sub_cancel_left]
      refine ⟨by nlinarith only [hw.1], by nlinarith only [hw.2], ?_⟩
      rw [h0, add_sub_cancel_left, mul_pow]
      have hw2 : w ^ 2 ≤ 1 := by nlinarith only [hw.1, hw.2]
      nlinarith only [hw2, hb.2, sq_nonneg (dest0 0 - r.posAt s₀ j 0)]
    have hpos_bds := hseg_bds (r.posAt t j) hseg
    exact ⟨hpos_bds.1, hpos_bds.2.1, hpos_bds.2.2, fun y hy => hseg_bds y (hmv y hy)⟩
  · exfalso; rcases hcol_t with h | h | h; exact hd1 h; exact hd2 h; exact hd2' h

theorem d_hides_same_y {k : ℕ} {c : Fin k → P}
    (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    {i j : Fin k} (hij : i ≠ j) (hy : c j 1 = c i 1)
    {Y_top : ℝ} (hgap : c i 1 + 5 < Y_top)
    (hnobet : ∀ w, ¬ (c i 1 < c w 1 ∧ c w 1 < Y_top))
    (hns : ¬ SeesFatBoundary c i j) :
    ∃ f, f ≠ i ∧ f ≠ j ∧ SeesFatBoundary c i f ∧ c f 1 = c i 1 ∧
      ((c i 0 < c f 0 ∧ c f 0 < c j 0) ∨ (c j 0 < c f 0 ∧ c f 0 < c i 0)) := by
  have hstep : ∀ z : Fin k, z ≠ i → c z 1 = c i 1 → ¬ SeesFatBoundary c i z →
      ∃ f, f ≠ i ∧ f ≠ z ∧ c f 1 = c i 1 ∧
        ((c i 0 < c f 0 ∧ c f 0 < c z 0) ∨ (c z 0 < c f 0 ∧ c f 0 < c i 0)) := by
    intro z hzi hzy hnsz
    let p : P := c i + !₂[0, 1]
    let q : P := c z + !₂[0, 1]
    have hp : p ∈ Metric.sphere (c i) 1 := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have : p - c i = !₂[0, 1] := by ext l; fin_cases l <;> simp [p]
      rw [this, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    have hq : q ∈ Metric.sphere (c z) 1 := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have : q - c z = !₂[0, 1] := by ext l; fin_cases l <;> simp [q]
      rw [this, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    have hex : ∃ f, f ≠ i ∧ f ≠ z ∧ (segment ℝ p q ∩ Metric.closedBall (c f) 1).Nonempty := by
      by_contra hnone
      apply hnsz
      refine ⟨p, hp, q, hq, fun f hfi hfz => ?_⟩
      rw [Set.eq_empty_iff_forall_notMem]
      intro u hu
      exact hnone ⟨f, hfi, hfz, u, hu⟩
    obtain ⟨f, hfi, hfz, m, hm_seg, hm_ball⟩ := hex
    obtain ⟨w, hw, hwm⟩ := pc_segment_parameter p q m hm_seg
    have hm0 : m 0 = c i 0 + w * (c z 0 - c i 0) := by
      rw [hwm]; simp [p, q]
    have hm1 : m 1 = c i 1 + 1 := by
      rw [hwm]; simp [p, q, hzy]
    have hsq := (pc_unit_sq m (c f)).1 hm_ball
    rw [hm1] at hsq
    have hcf_le : c f 1 ≤ c i 1 := by
      by_contra hgt
      push Not at hgt
      have hge : Y_top ≤ c f 1 := by
        by_contra hlt
        push Not at hlt
        exact hnobet f ⟨hgt, hlt⟩
      nlinarith only [hsq, hgap, hge, sq_nonneg (m 0 - c f 0)]
    have hcf_ge : c i 1 ≤ c f 1 := by
      nlinarith only [hsq, sq_nonneg (m 0 - c f 0)]
    have hcf1 : c f 1 = c i 1 := le_antisymm hcf_le hcf_ge
    have hmf0 : m 0 = c f 0 := by
      rw [hcf1] at hsq
      nlinarith only [hsq]
    have hsep_if : (c f 0 - c i 0) ^ 2 ≥ 4 := by
      have h := pc_sep_sq (hsep i f hfi.symm)
      rw [hcf1, sub_self, zero_pow two_ne_zero, add_zero] at h
      nlinarith only [h]
    have hsep_zf : (c f 0 - c z 0) ^ 2 ≥ 4 := by
      have h := pc_sep_sq (hsep z f hfz.symm)
      rw [hcf1, hzy, sub_self, zero_pow two_ne_zero, add_zero] at h
      nlinarith only [h]
    have hdiff_eq : c f 0 - c i 0 = w * (c z 0 - c i 0) := by linarith only [hm0, hmf0]
    have hdiff_zf : c f 0 - c z 0 = -(1 - w) * (c z 0 - c i 0) := by
      have : c f 0 - c z 0 = (w - 1) * (c z 0 - c i 0) := by linarith only [hm0, hmf0]
      linarith only [this]
    have hw0 : 0 < w := by
      rcases eq_or_lt_of_le hw.1 with rfl | hpos
      · rw [zero_mul] at hdiff_eq; nlinarith only [hsep_if, hdiff_eq]
      · exact hpos
    have hw1 : w < 1 := by
      rcases eq_or_lt_of_le hw.2 with rfl | hlt
      · rw [sub_self, neg_zero, zero_mul] at hdiff_zf; nlinarith only [hsep_zf, hdiff_zf]
      · exact hlt
    refine ⟨f, hfi, hfz, hcf1, ?_⟩
    rcases lt_trichotomy (c i 0) (c z 0) with hlt | heq | hgt
    · left; refine ⟨?_, ?_⟩ <;> nlinarith only [hdiff_eq, hdiff_zf, hw0, hw1, hlt]
    · rw [← heq, sub_self, mul_zero] at hdiff_eq
      rw [hdiff_eq] at hsep_if; norm_num at hsep_if
    · right; refine ⟨?_, ?_⟩ <;> nlinarith only [hdiff_eq, hdiff_zf, hw0, hw1, hgt]
  let S : Finset (Fin k) := Finset.univ.filter (fun f => f ≠ i ∧ c f 1 = c i 1 ∧
    ((c i 0 < c f 0 ∧ c f 0 < c j 0) ∨ (c j 0 < c f 0 ∧ c f 0 < c i 0)))
  have hS : S.Nonempty := by
    obtain ⟨f, hfi, _, hfy, hbet⟩ := hstep j hij.symm hy hns
    exact ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfi, hfy, hbet⟩⟩
  obtain ⟨f, hfS, hfmin⟩ := Finset.exists_min_image S (fun f => |c f 0 - c i 0|) hS
  obtain ⟨_, hfi, hfy, hbet⟩ := Finset.mem_filter.1 hfS
  have hfj : f ≠ j := by rintro rfl; rcases hbet with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith only [h]
  have hsee : SeesFatBoundary c i f := by
    by_contra hnsf
    obtain ⟨f', hf'i, _, hf'y, hf'bet⟩ := hstep f hfi hfy hnsf
    have hf'bet_j : (c i 0 < c f' 0 ∧ c f' 0 < c j 0) ∨ (c j 0 < c f' 0 ∧ c f' 0 < c i 0) := by
      rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf'bet with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; exact ⟨h3, h4.trans h2⟩
      · linarith only [h1, h3, h4]
      · linarith only [h2, h3, h4]
      · right; exact ⟨h1.trans h3, h4⟩
    have hf'S : f' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hf'i, hf'y, hf'bet_j⟩
    have hlt : |c f' 0 - c i 0| < |c f 0 - c i 0| := by
      rcases hf'bet with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [abs_of_pos (sub_pos.2 h3), abs_of_pos (sub_pos.2 (h3.trans h4))]
        linarith only [h4]
      · rw [abs_of_neg (sub_neg.2 h4), abs_of_neg (sub_neg.2 (h3.trans h4))]
        linarith only [h3]
    exact absurd (hfmin f' hf'S) (not_le_of_gt hlt)
  exact ⟨f, hfi, hfj, hsee, hfy, hbet⟩

theorem d_to_off_rule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hcol : col ≠ cOff ∧ col ≠ cMid)
    (hout : (gRule σ p col O).1 = cOff ∨ (gRule σ p col O).1 = cMid) :
    col = cAlign2 ∧ (gRule σ p col O).2 = p := by
  have hb : ∀ (col' : Col) (p' : P) (O' : Finset (P × Col)),
      col' ≠ cOff ∧ col' ≠ cMid →
      ((bRule p' col' O').1 = cOff ∨ (bRule p' col' O').1 = cMid) →
      col' = cAlign2 ∧ (bRule p' col' O').2 = p' := by
    intro col' p' O' hne ho
    unfold bRule at ho ⊢
    rw [ite_eq_right (by rintro (h | h); exact hne.1 h; exact hne.2 h)] at ho ⊢
    by_cases h1 : col' = cCand; · rw [ite_eq_left h1] at ho; unfold candRule at ho; split_ifs at ho <;> (dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide))
    rw [ite_eq_right h1] at ho ⊢
    by_cases h3 : col' = cVmove; · rw [ite_eq_left h3] at ho; dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide)
    rw [ite_eq_right h3] at ho ⊢
    by_cases h4 : col' = cHmove; · rw [ite_eq_left h4] at ho; unfold hmoveRule at ho; split_ifs at ho <;> (dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide))
    rw [ite_eq_right h4] at ho ⊢
    by_cases h5 : col' = cAmove; · rw [ite_eq_left h5] at ho; dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide)
    rw [ite_eq_right h5] at ho ⊢
    by_cases h6 : col' = cPivot; · rw [ite_eq_left h6] at ho; unfold pivotRule at ho; split_ifs at ho <;> (dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide))
    rw [ite_eq_right h6] at ho ⊢
    by_cases h7 : col' = cFree; · rw [ite_eq_left h7] at ho; unfold freeRule at ho; split_ifs at ho <;> (dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide))
    rw [ite_eq_right h7] at ho ⊢
    by_cases h7' : col' = cPrefree; · rw [ite_eq_left h7'] at ho; unfold prefreeRule at ho; split_ifs at ho <;> (dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide))
    rw [ite_eq_right h7'] at ho ⊢
    by_cases h8 : col' = cExpansion; · rw [ite_eq_left h8] at ho; unfold expRule at ho; split_ifs at ho <;> (dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide))
    rw [ite_eq_right h8] at ho ⊢
    by_cases h9 : col' = cPemove; · rw [ite_eq_left h9] at ho; dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide)
    rw [ite_eq_right h9] at ho ⊢
    by_cases h10 : col' = cExpanded; · rw [ite_eq_left h10] at ho; unfold expandedRule at ho; split_ifs at ho <;> (dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide))
    rw [ite_eq_right h10] at ho ⊢
    by_cases h11 : col' = cVertex; · rw [ite_eq_left h11] at ho; unfold vertexRule at ho; split_ifs at ho <;> (dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide))
    rw [ite_eq_right h11] at ho ⊢
    by_cases h12 : col' = cEmove; · rw [ite_eq_left h12] at ho; dsimp only at ho; rcases ho with h | h <;> exact absurd h (by decide)
    rw [ite_eq_right h12] at ho ⊢
    by_cases h13 : col' = cAlign1 ∨ col' = cAlign1o; · rw [ite_eq_left h13] at ho; split_ifs at ho <;> (dsimp only at ho; rcases h13 with rfl | rfl <;> rcases ho with h | h <;> exact absurd h (by decide))
    rw [ite_eq_right h13] at ho ⊢
    by_cases h14 : col' = cAlign2
    · rw [ite_eq_left h14]; exact ⟨h14, rfl⟩
    · rw [ite_eq_right h14] at ho
      unfold mvRule at ho
      split_ifs at ho <;> (dsimp only at ho; rcases ho with h | h <;> first | exact absurd h (by decide) | exact absurd h hne.1 | exact absurd h hne.2)
  rw [gRule_eq] at hout ⊢
  obtain ⟨hc, h2⟩ := hb _ _ _ hcol hout
  exact ⟨hc, by rw [h2, d_flip_idem hσ]⟩

theorem d_off_origin {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    {i : Fin k} {s₀ t : ℕ} (hst : s₀ ≤ t)
    (hcol_t : colAt r t i = cOff ∨ colAt r t i = cMid) :
    ((colAt r s₀ i = cOff ∨ colAt r s₀ i = cMid) ∧ r.posAt s₀ i = r.posAt t i) ∨
      (∃ u, s₀ ≤ u ∧ u < t ∧ colAt r u i = cAlign2 ∧ r.posAt u i = r.posAt t i) := by
  let StayOff (u : ℕ) : Prop :=
    (colAt r u i = cOff ∨ colAt r u i = cMid) ∧ r.posAt u i = r.posAt t i ∧
      ∀ y', (r.state u).phase i = .moving y' → y' = r.posAt t i
  have hback : ∀ m, m ≤ t - s₀ → StayOff (t - m) ∨
      (∃ u, t - m ≤ u ∧ u < t ∧ colAt r u i = cAlign2 ∧ r.posAt u i = r.posAt t i) := by
    intro m
    induction m with
    | zero =>
      intro _
      left
      have h0 : t - 0 = t := rfl
      rw [h0]
      refine ⟨hcol_t, rfl, fun y' hy' => ?_⟩
      exact d_off_mid_pending inst r d hadm t i y' hcol_t hy'
    | succ m ihm =>
      intro hm
      have hmt : m ≤ t - s₀ := by omega
      rcases ihm hmt with ⟨hco, hpos, hmv⟩ | ⟨u, hu1, hu2, hca, hup⟩
      · have hsucc : t - (m + 1) + 1 = t - m := by omega
        set u := t - (m + 1)
        rcases si_cases (r.state u) (r.adv u) (r.ev u) i (r.state (u + 1)) rfl with
          ⟨hc1, hp1⟩ | ⟨hev_u, _, hc1, hp1⟩ | ⟨hev_u, a, cf, hph_u, hc1, hp1⟩ |
          ⟨y', q, hev_u, hph_u, hon, hc1, hp1⟩ | ⟨y', hev_u, hph_u, hc1, hp1⟩
        · left
          have hpu : r.posAt u i = r.posAt (u + 1) i := (congrArg (fun x => x.1.1) hc1).symm
          have hcu : colAt r u i = colAt r (u + 1) i := (congrArg (fun x => x.1.2) hc1).symm
          rw [hsucc] at hpu hcu
          refine ⟨hcu ▸ hco, hpu.trans hpos, fun y' hy' => hmv y' (by rw [← hsucc, hp1, hy'])⟩
        · left
          have hpu : r.posAt u i = r.posAt (u + 1) i := (congrArg (fun x => x.1.1) hc1).symm
          have hcu : colAt r u i = colAt r (u + 1) i := (congrArg (fun x => x.1.2) hc1).symm
          rw [hsucc] at hpu hcu
          refine ⟨hcu ▸ hco, hpu.trans hpos, fun y' hy' => by
            have : (r.state (u + 1)).phase i = .looked (r.adv u) (r.state u).seen := hp1
            have : (r.state u).phase i = .idle := by assumption
            rw [this] at hy'; cases hy'⟩
        · obtain ⟨hcf_u, σ_u, hσ_u, hcn_u, _⟩ :=
            Bridge.compute_gRule inst r d hadm u i a cf hev_u hph_u
          have hpu : r.posAt u i = r.posAt t i := by
            have h1 : r.posAt (u + 1) i = r.posAt u i := hc1
            rw [hsucc] at h1; exact h1.symm.trans hpos
          by_cases hcu : colAt r u i = cOff ∨ colAt r u i = cMid
          · left
            refine ⟨hcu, hpu, fun y' hy' => by rw [hph_u] at hy'; cases hy'⟩
          · push Not at hcu
            have hcol_cf : (cf i).2 = colAt r u i := (tgt_looked inst r d hadm u i a cf hph_u).2.1
            have hout : (gRule σ_u (cf i).1 (cf i).2 (gviewF cf i)).1 = cOff ∨
                (gRule σ_u (cf i).1 (cf i).2 (gviewF cf i)).1 = cMid := by
              rw [← hcn_u, hsucc]; exact hco
            obtain ⟨hca, _⟩ := d_to_off_rule hσ_u (cf i).1 (cf i).2 (gviewF cf i)
              (by rw [hcol_cf]; exact hcu) hout
            right
            exact ⟨u, le_rfl, by omega, hcol_cf ▸ hca, hpu⟩
        · left
          have hcu : colAt r u i = colAt r (u + 1) i := by
            by_contra hne
            have := (EntryLook.el_col (r.state u) (r.adv u) (r.ev u) i (fun h => hne h.symm)).1
            rw [this] at hev_u; cases hev_u
          rw [hsucc] at hcu
          have hco_u : colAt r u i = cOff ∨ colAt r u i = cMid := hcu ▸ hco
          have hy'_eq := d_off_mid_pending inst r d hadm u i y' hco_u hph_u
          have hq_eq : q = r.posAt u i := by
            obtain ⟨w, _, hqw⟩ := pc_segment_parameter (r.posAt u i) y' q hon
            rw [hqw, hy'_eq, sub_self, smul_zero, add_zero]
          have hpu : r.posAt u i = r.posAt t i := by
            have h1 : r.posAt (u + 1) i = q := hc1
            rw [hsucc] at h1; exact hq_eq.symm.trans (h1.symm.trans hpos)
          refine ⟨hco_u, hpu, fun y'' hy'' => by rw [hph_u] at hy''; cases hy''; exact hy'_eq.trans hpu⟩
        · left
          have hcu : colAt r u i = colAt r (u + 1) i := by
            by_contra hne
            have := (EntryLook.el_col (r.state u) (r.adv u) (r.ev u) i (fun h => hne h.symm)).1
            rw [this] at hev_u; cases hev_u
          rw [hsucc] at hcu
          have hco_u : colAt r u i = cOff ∨ colAt r u i = cMid := hcu ▸ hco
          have hy'_eq := d_off_mid_pending inst r d hadm u i y' hco_u hph_u
          have hpu : r.posAt u i = r.posAt t i := by
            have h1 : r.posAt (u + 1) i = y' := hc1
            rw [hsucc] at h1; exact hy'_eq.symm.trans (h1.symm.trans hpos)
          refine ⟨hco_u, hpu, fun y'' hy'' => by rw [hph_u] at hy''; cases hy''; exact hy'_eq.trans hpu⟩
      · right; exact ⟨u, by omega, hu2, hca, hup⟩
  rcases hback (t - s₀) le_rfl with ⟨h1, h2, _⟩ | ⟨u, hu1, hu2, h3, h4⟩
  · have heq : t - (t - s₀) = s₀ := by omega
    rw [heq] at h1 h2
    exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨u, by omega, hu2, h3, h4⟩
theorem d_touch_sees {k : ℕ} {c : Fin k → P}
    (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    {i j : Fin k} (hij : i ≠ j) (hd : dist (c i) (c j) = 2) :
    SeesFatBoundary c i j := by
  let m : P := (1 / 2 : ℝ) • c i + (1 / 2 : ℝ) • c j
  have hmi : dist m (c i) = 1 := by
    have h1 : m - c i = (1 / 2 : ℝ) • (c j - c i) := by simp only [m]; module
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm, hd]
    norm_num
  have hmj : dist m (c j) = 1 := by
    have h1 : m - c j = (1 / 2 : ℝ) • (c i - c j) := by simp only [m]; module
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, hd]
    norm_num
  refine ⟨m, Metric.mem_sphere.2 hmi, m, Metric.mem_sphere.2 hmj, fun l hli hlj => ?_⟩
  rw [segment_same, Set.singleton_inter_eq_empty, Metric.mem_closedBall]
  intro hle
  have hsq1 : dist m (c l) ^ 2 ≤ 1 := by nlinarith only [hle, dist_nonneg (x := m) (y := c l)]
  have hsq_li : 4 ≤ dist (c l) (c i) ^ 2 := by
    have := hsep l i hli; nlinarith only [this, dist_nonneg (x := c l) (y := c i)]
  have hsq_lj : 4 ≤ dist (c l) (c j) ^ 2 := by
    have := hsep l j hlj; nlinarith only [this, dist_nonneg (x := c l) (y := c j)]
  have hpara : 4 * dist m (c l) ^ 2 + dist (c i) (c j) ^ 2 =
      2 * (dist (c l) (c i) ^ 2 + dist (c l) (c j) ^ 2) := by
    rw [pc_dist_sq, pc_dist_sq, pc_dist_sq, pc_dist_sq]
    have hm0 : m 0 = (c i 0 + c j 0) / 2 := by simp [m]; ring
    have hm1 : m 1 = (c i 1 + c j 1) / 2 := by simp [m]; ring
    rw [hm0, hm1]; ring
  rw [hd] at hpara
  linarith only [hsq1, hsq_li, hsq_lj, hpara]

/-! ### Aligners and dodgers during the window -/

open PrefreeSel in
/-- Robot `l` and its pending target are at least half a radius out on side `e`. -/
def FarL {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k) (s : ℕ)
    (l : Fin k) (e : ℝ) : Prop :=
  (e = 1 ∨ e = -1) ∧ radAt r x y s / 2 ≤ e * (r.posAt s l 0 - cxAt r x y s) ∧
    (AlC (colAt r s l) → colAt r s l = cAlign1) ∧
    (∀ z, Mov r s l z → radAt r x y s / 2 ≤ e * (z 0 - cxAt r x y s)) ∧
    ∀ c z, Held r s l c z → (AlC c ∨ c = cAlign2) →
      radAt r x y s / 2 ≤ e * (z 0 - cxAt r x y s) ∧ (AlC c → c = cAlign1)

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
theorem far_sn {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ s : ℕ} (H : Cx inst r d x y t₀ s) (hX : PF r x y s)
    {l : Fin k} {e : ℝ} (h : SN r s l) (F : FarL r x y s l e) : FarL r x y (s + 1) l e := by
  obtain ⟨he, hp, hc1, hm, hh⟩ := F
  obtain ⟨-, hcx, hrad⟩ := frame H hX
  obtain ⟨g1, g2, g3, g4⟩ := h
  unfold FarL
  rw [hcx, hrad, g1, g2]
  exact ⟨he, hp, hc1, fun z h => hm z ((g4 z).1 h), fun c z h => hh c z ((g3 c z).1 h)⟩

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
/-- One step of a far aligner. -/
theorem far_step {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ s : ℕ} (H : Cx inst r d x y t₀ s) (hX : PF r x y s)
    {l : Fin k} {e : ℝ} (hA : Act r t₀ s l) (hA' : Act r t₀ (s + 1) l)
    (K : ∃ Q, (∃ e', KA r x y t₀ (s + 1) l Q e') ∨ KB r x y t₀ (s + 1) l Q)
    (F : FarL r x y s l e) : FarL r x y (s + 1) l e := by
  have hAs := H.A s H.ht (by omega)
  have hR := r7 hAs
  rcases rob_step inst r d H.adm s l with h | ⟨-, -, g1, g2, g3, g4, g5, g6⟩ |
      ⟨-, c, z, hz, g2, g1, g4, -, g6⟩ | ⟨-, z, hz, g1, g2, g4, g5, -, g7⟩
  · exact far_sn H hX h F
  · obtain ⟨he, hp, hc1, hm, hh⟩ := F
    obtain ⟨-, hcx, hrad⟩ := frame H hX
    unfold FarL
    rw [hcx, hrad, g1, g2]
    refine ⟨he, hp, hc1, fun z h => absurd h (g4 z), fun c z h hc => ?_⟩
    have hf := (g3 c z).1 h
    rcases wait_cases _ (act_wait hA) with ho | hal | h2
    · exfalso
      rcases hc with hc | hc
      · have hN : ¬ Never r t₀ s l := by
          rcases hA with ⟨-, c', z', g, -⟩ | h' | ⟨-, h'⟩
          · exact absurd g (g6 c' z')
          · exact absurd h' (om_not_al ho)
          · exact h'
        have hN' : ¬ Never r t₀ (s + 1) l := fun h' => hN (never_of h')
        have ho' : Om r (s + 1) l := by
          show colAt r (s + 1) l = _ ∨ colAt r (s + 1) l = _
          rw [g2]; exact ho
        obtain ⟨Q, ⟨e', K⟩ | K⟩ := K
        · rcases K.st with ⟨-, h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, -, -, h'⟩
          · exact hN' h'
          · exact om_not_al ho' (Or.inl h')
          · exact om_not_al ho' (Or.inr h')
          · exact h' c z h hc
        · exact PrefreeWindow.kb_landed ho' hN' K
      · obtain ⟨σ, -, h', -⟩ := hf
        rw [hc] at h'
        exact out_om _ _ _ ho h'.symm
    · rcases held_al h (by rw [g2]; exact hal) with rfl | ⟨h1, h2⟩
      · refine ⟨?_, fun h' => absurd h' (al2_not_al rfl)⟩
        have hpos : 0 < e * (r.posAt s l 0 - cxAt r x y s) := by linarith
        obtain ⟨e', -, k1, -, k2, -⟩ := alF hAs (cx_E H s (by omega)) l hal
          (Q := !₂[r.posAt s l 0, r.posAt s l 1 - 3]) he
          ⟨by rw [al_v1]; ring, by rw [al_v0, sub_self, mul_zero],
            Or.inl ⟨hc1 hal, Or.inr hpos⟩⟩ z hf
        have : r.posAt s l 0 ≠ cxAt r x y s := by
          intro h'; rw [h', sub_self, mul_zero] at hpos; exact lt_irrefl _ hpos
        rw [k2 this] at k1
        linarith
      · rw [h2, g1]
        refine ⟨hp, fun _ => ?_⟩
        rw [h1, g2]; exact hc1 hal
    · have h3 := held_al2 h (by rw [g2]; exact h2)
      rw [h3] at hc
      exact absurd hc (by unfold AlC; decide)
  · obtain ⟨he, hp, hc1, hm, hh⟩ := F
    obtain ⟨-, hcx, hrad⟩ := frame H hX
    unfold FarL
    rw [hcx, hrad, g1]
    refine ⟨he, hp, fun h => ?_, fun y' hy => ?_, fun c z h => absurd h (g6 c z)⟩
    · rw [g2] at h ⊢; exact (hh c z hz (Or.inl h)).2 h
    · rcases wait_cases _ (act_wait hA') with ho | h
      · rw [d_off_mid_pending inst r d H.adm (s + 1) l y' ho hy, g1]; exact hp
      · rw [(g4 y').1 hy]; rw [g2] at h; exact (hh c z hz h).1
  · obtain ⟨he, hp, hc1, hm, hh⟩ := F
    obtain ⟨-, hcx, hrad⟩ := frame H hX
    have hz1 := hm z hz
    obtain ⟨τ, h0, h1, hw⟩ := sg_seg g1
    unfold FarL
    rw [hcx, hrad, g2]
    refine ⟨he, ?_, hc1, fun y' hy => by rw [g4 y' hy]; exact hz1, fun c z h => absurd h (g7 c z)⟩
    rw [hw 0]
    have k1 := mul_nonneg h0 (sub_nonneg.2 hz1)
    have k2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hp)
    nlinarith only [k1, k2]

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
/-- A landed aligner stands half a radius out. -/
theorem far_landed {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {x y : Fin k} {t₀ s : ℕ}
    (hA : ArrInvW r x y t₀ s) {l : Fin k} (ho : Om r s l) (hN : ¬ Never r t₀ s l) {Q : P} {e : ℝ}
    (K : KA r x y t₀ s l Q e) : FarL r x y s l e := by
  have h2 := PrefreeWindow.ka_landed hA ho hN K
  refine ⟨K.he, by linarith, fun h => absurd (Or.inl h) (om_not_al ho), fun z hz => ?_,
    fun c z h hc => ?_⟩
  · rw [d_off_mid_pending inst r d hadm s l z ho hz]; linarith
  · exfalso
    rcases hc with hc | hc
    · rcases K.st with ⟨-, h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, -, -, h'⟩
      · exact hN h'
      · exact om_not_al ho (Or.inl h')
      · exact om_not_al ho (Or.inr h')
      · exact h' c z h hc
    · obtain ⟨σ, -, O, h', -⟩ := held_iff_looked h
      rw [hc] at h'
      exact out_om _ _ _ ho h'.symm

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
/-- The other selected robot at a selecting *Look*. -/
theorem far_other {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : PhaseCertArrLook.AlW inst r d x y t₀ t)
    (m : ℕ) (h0 : t₀ ≤ m) (hm : m ≤ t) (i l : Fin k) (hl : l ≠ i) (hom : Om r m i) {e : ℝ} {c : Col}
    {z : P} (S : SelF r x y t₀ m i e c z) (hAl : Act r t₀ m l) :
    radAt r x y m ≤ e * (r.posAt m i 0 - cxAt r x y m) ∧ FarL r x y m l (-e) := by
  obtain ⟨-, a1, a2⟩ := PhaseCertArrLook.al_two W m h0 hm i l hl hom S hAl
  obtain ⟨⟨q, hq, -⟩, -⟩ := (W.al m h0 hm).1
  have hR := r7 (W.arr m h0 hm)
  have hN := sel_never h0 (W.arr m h0 hm) hom (fun h => (hq i h).2) S
  obtain ⟨B, K⟩ := hq l hAl
  have hv := W.inv m hm
  obtain ⟨h1, -⟩ := pair hl hAl B hN hv S
  refine ⟨a1, ?_⟩
  rcases K with K | K
  swap
  · exact (pair_kb hl hAl B K hN hv S).elim
  have hne : (q l).1 = -e := by
    rcases al_eq_or K.he S.he with h | h
    · exact absurd h (pair_ka hl hAl B K hN hv S)
    · exact h
  rw [hne] at K
  have land : ∀ c z, LandOK (q l).2 (cxAt r x y m) (-e) c z →
      radAt r x y m / 2 ≤ -e * (z 0 - cxAt r x y m) ∧ c = cAlign1 := by
    rintro c z ⟨-, g1, g2⟩
    rw [← h1] at g1
    have g3 : radAt r x y m ≤ -e * (z 0 - cxAt r x y m) := by linarith
    refine ⟨by linarith, ?_⟩
    rcases g2 with ⟨g, -⟩ | ⟨-, g⟩
    · exact g
    · exfalso; linarith
  refine ⟨K.he, by linarith, ?_⟩
  rcases K.st with ⟨ho, -, -, g⟩ | ⟨ha, g1, g2, -⟩ | ⟨-, g, -⟩ | ⟨-, -, g, -⟩
  · refine ⟨fun h => absurd (Or.inl h) (om_not_al ho), fun z hz => ?_, fun c z h hc => ?_⟩
    · rw [d_off_mid_pending inst r d W.adm m l z ho hz]; linarith
    · rcases hc with hc | hc
      · exact ⟨(land c z (g c z h hc).1).1, fun _ => (land c z (g c z h hc).1).2⟩
      · exfalso
        obtain ⟨σ, -, O, h', -⟩ := held_iff_looked h
        rw [hc] at h'
        exact out_om _ _ _ ho h'.symm
  · by_cases hmv : ∃ z, Mov r m l z
    · obtain ⟨z, hz⟩ := hmv
      exact ⟨fun _ => (land _ z (g1 z hz).1).2, fun z hz => (land _ z (g1 z hz).1).1,
        fun c z' h => absurd hz (held_not_mov h)⟩
    · exfalso
      have := (g2 (fun z hz => hmv ⟨z, hz⟩)).1.1
      rw [h1] at this; linarith
  · exfalso; rw [h1] at g; exact lt_irrefl _ g
  · exfalso; rw [h1] at g; exact lt_irrefl _ g

open PrefreeSel in
/-- **Aligners during the window.** A selected robot is half a radius out, or it is the only one and
the `free` pivot it was selected for is still `free`; two selected robots are on opposite sides. -/
def FarInv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ s : ℕ) : Prop :=
  (∀ l, Act r t₀ s l → (∃ e, FarL r x y s l e) ∨
    ((∀ p, (p = x ∨ p = y) → colAt r s p = cFree → ∀ c z, Held r s p c z → c = cFree) ∧
      (∃ e, FS r x y s e) ∧ ∀ u, u ≠ l → ¬ Act r t₀ s u)) ∧
  ∀ l u, l ≠ u → Act r t₀ s l → Act r t₀ s u → ∃ e, FarL r x y s l e ∧ FarL r x y s u (-e)

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
theorem w_cx {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : PhaseCertArrLook.AlW inst r d x y t₀ t)
    (s : ℕ) (h0 : t₀ ≤ s) (hs : s + 1 ≤ t) : Cx inst r d x y t₀ s := by
  have hent : Entrants r {x, y} t := fun u hu => W.ent u (by omega)
  have hI := (PrefreeWindow.al_window_inv inst r d W.adm x y t₀ t W.arr W.win W.inv hent s h0
    (by omega)).2.2.2.1
  exact ⟨h0, W.adm, fun u a b => W.arr u a (by omega), fun u a b => W.win u a (by omega),
    (W.win (s + 1) (by omega) hs).2.2.2.2.2.2.2.2.1, (W.win (s + 1) (by omega) hs).1,
    W.inv s (by omega), fun u hu => W.ent u (by omega), (W.al s h0 (by omega)).2.1,
    (W.al (s + 1) (by omega) hs).2.1, hI⟩

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
theorem far_inv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : PhaseCertArrLook.AlW inst r d x y t₀ t) :
    ∀ s, t₀ ≤ s → s ≤ t → FarInv r x y t₀ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro h
    have hA := W.arr t₀ le_rfl h
    have hna : ∀ l, ¬ Act r t₀ t₀ l := by
      intro l h'
      have hcol := readyW_cols hA.1 l
      rcases h' with ⟨hom, c, z, ⟨a, cf, σ, hph, hσ, h1, -⟩, hc⟩ | h' | ⟨hom, h'⟩
      · obtain ⟨-, -, -, -, -, hAH, -⟩ := W.win t₀ le_rfl h
        obtain ⟨s, h2, h3, -⟩ := hAH.2 l a cf hph hom ⟨σ, hσ, by
          rw [← h1]; rcases hc with rfl | rfl <;> decide⟩
        omega
      · revert h'; rcases hcol with g | g | g <;> rw [g] <;> unfold AlC <;> decide
      · apply h'; intro s h1 h2
        obtain rfl : s = t₀ := by omega
        exact hom
    exact ⟨fun l hl => absurd hl (hna l), fun l _ _ hl => absurd hl (hna l)⟩
  | succ s hs ih =>
    intro hst
    obtain ⟨I1, I2⟩ := ih (by omega)
    have H := w_cx W s hs hst
    have hAs := W.arr s hs (by omega)
    have hE := cx_E H s (by omega)
    obtain ⟨⟨q, hq, -⟩, hPF, hSt, -⟩ := (W.al s hs (by omega)).1
    obtain ⟨⟨q', hq', -⟩, -⟩ := (W.al (s + 1) (by omega) hst).1
    have hK' : ∀ l, Act r t₀ (s + 1) l →
        ∃ Q, (∃ e', KA r x y t₀ (s + 1) l Q e') ∨ KB r x y t₀ (s + 1) l Q := fun l hl =>
      ⟨(q' l).2, (hq' l hl).2.imp (fun h => ⟨_, h⟩) id⟩
    have old : ∀ l e, Act r t₀ s l → Act r t₀ (s + 1) l → FarL r x y s l e →
        FarL r x y (s + 1) l e := fun l e h h' F => far_step H (hPF ⟨l, h⟩) h h' (hK' l h') F
    -- a new selected robot next to a selected one
    have new : ∀ l u, l ≠ u → SL r s l → Om r s l → (∃ c z, Fresh r s l c z ∧ AlC c) →
        Act r t₀ s u → ∃ e, FarL r x y (s + 1) l e ∧ FarL r x y (s + 1) u (-e) := by
      rintro l u hlu hL ho ⟨c, z, hf, hc⟩ hu
      obtain ⟨e, S⟩ := PrefreeWindow.selF hAs (W.win s hs (by omega)) H.inv hE H.F
        (W.al s hs (by omega)).1 (W.al s hs (by omega)).2.2 l ho c z hf hc
      obtain ⟨a1, a2⟩ := far_other W s hs (by omega) l u (Ne.symm hlu) ho S hu
      have hR := r7 hAs
      refine ⟨e, ?_, far_sn H S.pf (sn_of_look H.adm hL.1 (Ne.symm hlu)) a2⟩
      obtain ⟨-, hcx, hrad⟩ := frame H S.pf
      obtain ⟨-, -, g1, g2, g3, g4, -⟩ := hL
      unfold FarL
      rw [hcx, hrad, g1, g2]
      refine ⟨S.he, by linarith, fun h => absurd (Or.inl h) (om_not_al ho),
        fun z h => absurd h (g4 z), fun c' z' h hc' => ?_⟩
      have hf' := (g3 c' z').1 h
      rcases hc' with hc' | hc'
      · obtain ⟨e', S'⟩ := PrefreeWindow.selF hAs (W.win s hs (by omega)) H.inv hE H.F
          (W.al s hs (by omega)).1 (W.al s hs (by omega)).2.2 l ho c' z' hf' hc'
        obtain ⟨b1, -⟩ := far_other W s hs (by omega) l u (Ne.symm hlu) ho S' hu
        obtain rfl := same_side S.he S'.he (by linarith : 0 < e * (r.posAt s l 0 - cxAt r x y s))
          (by linarith)
        obtain ⟨-, k1, k2⟩ := S'.land
        have k3 : radAt r x y s ≤ e * (z' 0 - cxAt r x y s) := by linarith
        refine ⟨by linarith, fun _ => ?_⟩
        rcases k2 with ⟨g, -⟩ | ⟨-, g⟩
        · exact g
        · exfalso; linarith
      · exfalso
        obtain ⟨σ, -, h', -⟩ := hf'
        rw [hc'] at h'
        exact out_om _ _ _ ho h'.symm
    have pr : ∀ l u, l ≠ u → Act r t₀ (s + 1) l → Act r t₀ (s + 1) u →
        ∃ e, FarL r x y (s + 1) l e ∧ FarL r x y (s + 1) u (-e) := by
      intro l u hlu hl hu
      rcases act_back H hl with h1 | ⟨h1, h1', h1''⟩ <;> rcases act_back H hu with h2 | ⟨h2, h2', h2''⟩
      · obtain ⟨e, F1, F2⟩ := I2 l u hlu h1 h2
        exact ⟨e, old l _ h1 hl F1, old u _ h2 hu F2⟩
      · obtain ⟨e, F1, F2⟩ := new u l (Ne.symm hlu) h2 h2' h2'' h1
        exact ⟨-e, F2, by rw [neg_neg]; exact F1⟩
      · exact new l u hlu h1 h1' h1'' h2
      · have := h1.1.symm.trans h2.1
        cases this; exact absurd rfl hlu
    refine ⟨fun l hl => ?_, pr⟩
    by_cases hal : ∃ u, u ≠ l ∧ Act r t₀ (s + 1) u
    · obtain ⟨u, hul, hu⟩ := hal
      obtain ⟨e, F, -⟩ := pr l u (Ne.symm hul) hl hu
      exact Or.inl ⟨e, F⟩
    have hal' : ∀ u, u ≠ l → ¬ Act r t₀ (s + 1) u := fun u h h' => hal ⟨u, h, h'⟩
    rcases act_back H hl with h1 | ⟨hL, ho, c, z, hf, hc⟩
    · rcases I1 l h1 with ⟨e, F⟩ | ⟨nx, ⟨e, hfs⟩, hone⟩
      · exact Or.inl ⟨e, old l e h1 hl F⟩
      obtain ⟨B, K⟩ := hq l h1
      by_cases hland : Om r s l ∧ ¬ Never r t₀ s l
      · rcases K with K | K
        · exact Or.inl ⟨_, old l _ h1 hl (far_landed H.adm hAs hland.1 hland.2 K)⟩
        · exact absurd K (PrefreeWindow.kb_landed hland.1 hland.2)
      refine Or.inr ⟨?_, ⟨e, fs_step H (hPF ⟨l, h1⟩) nx hfs⟩, hal'⟩
      intro p hp hcp c z hh
      by_contra hne
      rcases rob_step inst r d H.adm s p with ⟨-, g2, g3, -⟩ | ⟨-, -, -, g2, g3, -⟩ |
        ⟨-, c', z', -, -, -, -, -, g6⟩ | ⟨-, z', -, -, -, -, -, -, g7⟩
      · exact hne (nx p hp (g2 ▸ hcp) c z ((g3 c z).1 hh))
      · have hb := pivF hAs (W.win s hs (by omega)) H.inv hE H.F p hp (g2 ▸ hcp) c z
          ((g3 c z).1 hh) hne
        rcases K with K | K
        swap
        · exact kb_block hAs h1 B K hb
        rcases hb with h | ⟨u, e', hu, he, hLo, k1, k2, k3⟩
        · exact h l (act_wait h1)
        by_cases hul : u = l
        · subst hul
          rcases K.st with ⟨-, -, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
          · rw [h] at k1 k2; exact B.s0 e' he hLo ⟨k1, k2⟩
          · exact om_not_al hu (Or.inl h)
          · exact om_not_al hu (Or.inr h)
          · exact hland ⟨hu, h⟩
        · have hN : Never r t₀ s u := by
            by_contra hn; exact hone u hul (Or.inr (Or.inr ⟨hu, hn⟩))
          have m1 := B.top u hN hul
          have m2 := (k3 l (act_wait h1)).1
          have m3 : r.posAt s l = (q l).2 := B.po.resolve_right (fun h => by linarith)
          exact B.s1 u hN hul (le_antisymm m1 (by rw [← m3]; exact m2)) e' he hLo ⟨k1, k2⟩
      · exact g6 c z hh
      · exact g7 c z hh
    · by_cases hb : ∃ u, u ≠ l ∧ Act r t₀ s u
      · obtain ⟨u, hul, hu⟩ := hb
        obtain ⟨e, F, -⟩ := new l u (Ne.symm hul) hL ho ⟨c, z, hf, hc⟩ hu
        exact Or.inl ⟨e, F⟩
      obtain ⟨e, S⟩ := PrefreeWindow.selF hAs (W.win s hs (by omega)) H.inv hE H.F
        (W.al s hs (by omega)).1 (W.al s hs (by omega)).2.2 l ho c z hf hc
      have hNl := sel_never hs hAs ho (fun h => (hq l h).2) S
      have hpl : ∀ p, colAt r s p = cFree → p ≠ l := by
        rintro p hp rfl; rcases ho with h | h <;> rw [hp] at h <;> exact absurd h (by decide)
      refine Or.inr ⟨?_, ?_, hal'⟩
      · intro p hp hcp c' z' hh
        by_contra hne
        have hpl' : p ≠ l := by
          rintro rfl
          rcases ho with h | h <;> rw [hL.2.2.2.1, h] at hcp <;> exact absurd hcp (by decide)
        obtain ⟨-, g2, g3, -⟩ := sn_of_look H.adm hL.1 hpl'
        rcases hSt p hp (g2 ▸ hcp) c' z' ((g3 c' z').1 hh) hne with h | ⟨u, e', hu, he, hLo, k1, k2, k3⟩
        · exact h l (om_wait ho)
        by_cases hul : u = l
        · subst hul; exact S.s0 e' he hLo ⟨k1, k2⟩
        · exact S.s1 u hul (le_antisymm (S.top u (om_wait hu)) (k3 l hNl)) e' he hLo ⟨k1, k2⟩
      · obtain ⟨p, hp, hc', hs'⟩ := S.fs
        obtain ⟨hps, hcx, -⟩ := frame H S.pf
        obtain ⟨-, g2, -⟩ := sn_of_look H.adm hL.1 (hpl p hc')
        exact ⟨e, p, hp, g2.trans hc', by rw [hps p hp, hcx]; exact hs'⟩

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
/-- **Every selected robot at a dodge-selecting *Look*** is half a radius out on the other side. -/
theorem act_far {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : PhaseCertArrLook.AlW inst r d x y t₀ t)
    (ht : t₀ ≤ t) {i j : Fin k} (hj : j ≠ i) (hom : Om r t i) {z₀ : P} (hf : Fresh r t i cMv1 z₀)
    (hAj : Act r t₀ t j) {e : ℝ} (he : e = 1 ∨ e = -1)
    (h1 : 0 < e * (r.posAt t i 0 - cxAt r x y t)) : FarL r x y t j (-e) := by
  have hA := W.arr t ht le_rfl
  have hE := PhaseCertArrLook.al_E W t le_rfl
  have hR := r7 hA
  obtain ⟨⟨px, py⟩, htop, e', he', h1', h2, -⟩ := mv1F hA (W.inv t le_rfl) hE i hom z₀ hf
  obtain rfl := same_side he he' h1 h1'
  obtain ⟨I1, I2⟩ := far_inv W t ht le_rfl
  obtain ⟨⟨q, hq, -⟩, -⟩ := (W.al t ht le_rfl).1
  have nofs : ∀ a, ¬ FS r x y t a := by
    rintro a ⟨p, hp, hc, -⟩
    have : colAt r t p = cPivot := by rcases hp with rfl | rfl <;> assumption
    rw [this] at hc; exact absurd hc (by decide)
  by_cases hN : Never r t₀ t i
  swap
  · obtain ⟨a, F1, F2⟩ := I2 i j (Ne.symm hj) (Or.inr (Or.inr ⟨hom, hN⟩)) hAj
    have := same_side F1.1 he (by linarith [F1.2.1]) h1
    rwa [this] at F2
  rcases I1 j hAj with ⟨a, F⟩ | ⟨-, ⟨a, h⟩, -⟩
  swap
  · exact absurd h (nofs a)
  rcases al_eq_or F.1 he with rfl | rfl
  swap
  · exact F
  exfalso
  obtain ⟨B, K⟩ := hq j hAj
  rcases K with K | K
  swap
  · obtain ⟨b, -, h⟩ := K.fr; exact nofs b h
  have g1 := B.top i hN (Ne.symm hj)
  have g2 := htop j (act_wait hAj)
  have g3 : r.posAt t j = (q j).2 := B.po.resolve_right (fun h => by linarith)
  have hne : (q j).1 = -a := by
    rcases al_eq_or K.he he with h | h
    · exact (B.s1 i hN (Ne.symm hj) (le_antisymm g1 (by rw [← g3]; exact g2)) a he
        (h ▸ K.low) ⟨h1, h2⟩).elim
    · exact h
  rw [hne] at K
  have land : ∀ c z, LandOK (q j).2 (cxAt r x y t) (-a) c z → c = cAlign1 →
      ¬ radAt r x y t / 2 ≤ a * (z 0 - cxAt r x y t) := by
    rintro c z ⟨-, -, g⟩ hc h
    rcases g with ⟨-, g | g⟩ | ⟨g, -⟩
    · rw [g, sub_self, mul_zero] at h; linarith
    · linarith
    · rw [hc] at g; exact absurd g (by decide)
  obtain ⟨-, -, F3, F4, F5⟩ := F
  rcases K.st with ⟨ho, hNj, -, g⟩ | ⟨ha, k1, k2, -⟩ | ⟨-, g, -⟩ | ⟨-, -, g, -⟩
  · rcases hAj with ⟨-, c, z, hh, hc⟩ | h | ⟨-, h⟩
    · obtain ⟨m1, m2⟩ := F5 c z hh (Or.inl hc)
      exact land c z (g c z hh hc).1 (m2 hc) m1
    · exact om_not_al ho h
    · exact h hNj
  · by_cases hmv : ∃ z, Mov r t j z
    · obtain ⟨z, hz⟩ := hmv
      exact land _ z (k1 z hz).1 (F3 ha) (F4 z hz)
    · have := (k2 (fun z hz => hmv ⟨z, hz⟩)).1.1
      rw [g3] at this; linarith
  · rw [g3] at g; exact lt_irrefl _ g
  · rw [g3] at g; exact lt_irrefl _ g

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
/-- A dodge-selected robot is the outermost line mate in its half window, seen or not. -/
theorem outermost {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ s : ℕ} (hA : ArrInvW r x y t₀ s) (hinv : Inv r s)
    (hE : ∀ l, colAt r s l ∈ pivFam → l = x ∨ l = y) (i u : Fin k) (hom : Om r s i) {z : P}
    (hf : Fresh r s i cMv1 z) {e : ℝ} (he : e = 1 ∨ e = -1)
    (h0 : 0 < e * (r.posAt s i 0 - cxAt r x y s)) (hu : r.posAt s u 1 = r.posAt s i 1)
    (h1 : e * (r.posAt s u 0 - cxAt r x y s) < radAt r x y s) :
    e * (r.posAt s u 0 - cxAt r x y s) ≤ e * (r.posAt s i 0 - cxAt r x y s) := by
  by_contra! hlt
  have hui : u ≠ i := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨σ, hσ, hc, -⟩ := hf
  have hc' : (bRule (flipX σ (r.posAt s i)) (colAt r s i) (flipO σ (viewAt r s i))).1 = cMv1 := hc.symm
  obtain ⟨hT, hlow, hsec, hsel⟩ := al_off _ _ _ hom (by rw [hc']; decide)
  obtain ⟨hcx, -, -⟩ := vw hA hE i hσ hT
  have hDS : DodgeSel (flipX σ (r.posAt s i)) (flipO σ (viewAt r s i)) := by
    rcases hsel with ⟨h1, -⟩ | ⟨-, -, h | h⟩
    · exact h1
    · rw [h] at hc'; dsimp only at hc'; exact absurd hc' (by decide)
    · rw [h] at hc'; dsimp only at hc'; exact absurd hc' (by decide)
  have hsg : sgn (flipX σ (r.posAt s i) 0 - cx (flipO σ (viewAt r s i))) = σ * e := by
    rw [hcx, flip_apply0]; exact al_sgn hσ he h0
  have h5 := wait5 hA (om_wait hom)
  obtain ⟨f, hfi, hsee, hfy, k1, k2⟩ := al_line (r.posAt s) (fun a b h => sep_of_inv r s hinv a b h)
    i he (fun l => by
      by_cases h : r.posAt s l 1 + 2 < lpY r x t₀
      · exact Or.inl (top_of hA hinv hE i hσ hT hsec l h)
      · right; linarith) u hui hu (by linarith)
  have hmem : (flipX σ (r.posAt s f), colAt r s f) ∈ flipO σ (viewAt r s i) :=
    mem_vw i f σ (Or.inr hsee)
  have hw := (hwin_mem hA hE i hσ hT he f).2 ⟨UpAngleFeas.mem_onSec hlow hsec hmem
    (by rw [flip_apply1, flip_apply1]; exact hfy), by linarith, by linarith⟩
  have := hDS.2.2.1 _ (by rw [hsg]; exact hw)
  rw [hsg, flip_apply0, flip_apply0] at this
  have e1 : σ * e * (σ * r.posAt s f 0 - σ * r.posAt s i 0) =
      e * (r.posAt s f 0 - r.posAt s i 0) := by
    linear_combination (e * r.posAt s f 0 - e * r.posAt s i 0) * sq_sigma hσ
  rw [e1] at this
  linarith

open PrefreeInv in
/-- Robot `l` stands where it was dodge-selected, on side `e`. -/
def DStart {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ s : ℕ) (l : Fin k) (e : ℝ) : Prop :=
  (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt s l 0 - cxAt r x y s) ∧
    e * (r.posAt s l 0 - cxAt r x y s) < radAt r x y s ∧
    (∀ u, Never r t₀ s u → u ≠ l → r.posAt s u 1 ≤ r.posAt s l 1) ∧
    ∀ u, Never r t₀ s u → u ≠ l → r.posAt s u 1 = r.posAt s l 1 →
      e * (r.posAt s u 0 - cxAt r x y s) < radAt r x y s →
      e * (r.posAt s u 0 - cxAt r x y s) ≤ e * (r.posAt s l 0 - cxAt r x y s)

/-- The first dodging leg from `p` to `z`. -/
def DGo (p : P) (e : ℝ) (z : P) : Prop := z 1 = p 1 + 3 ∧ 0 ≤ e * (z 0 - p 0)

open PrefreeSel PrefreeInv in
/-- Robot `l` and its target are above every robot that never left `off`/`mid`. -/
def DAbove {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t₀ s : ℕ)
    (l : Fin k) : Prop :=
  ∀ u, Never r t₀ s u → r.posAt s u 1 < r.posAt s l 1 ∧ ∀ z, Mov r s l z → r.posAt s u 1 < z 1

open PrefreeSel in
/-- **Dodgers during the window**: at the selecting point, or above every never-aligned robot. -/
def DodInv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ s : ℕ) : Prop :=
  ∀ l, (∀ z, Om r s l → Held r s l cMv1 z → ∃ e, DStart r x y t₀ s l e ∧ DGo (r.posAt s l) e z) ∧
    (colAt r s l = cMv1 → DAbove r t₀ s l ∨
      ∃ e z, DStart r x y t₀ s l e ∧ Mov r s l z ∧ DGo (r.posAt s l) e z) ∧
    (colAt r s l = cMv2 → DAbove r t₀ s l)

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
theorem mv1_out (p : P) (c : Col) (O : Finset (P × Col)) (h : (bRule p c O).1 = cMv1) :
    (c = cOff ∨ c = cMid) ∨ c = cMv1 := by
  rcases al_src p c O (by rw [h]; decide) with g | g | g | g | g | g
  · exact Or.inl (Or.inl g)
  · exact Or.inl (Or.inr g)
  · exfalso
    rcases al_al1 p c g O with ⟨-, h'⟩ | h' <;> rw [h'] at h <;> dsimp only at h
    · exact absurd h (by decide)
    · rcases g with g | g <;> rw [g] at h <;> exact absurd h (by decide)
  · exact Or.inr g
  · exfalso; subst g
    rcases al_mv2 p O with ⟨-, h'⟩ | h' <;> rw [h'] at h <;> dsimp only at h <;>
      exact absurd h (by decide)
  · exfalso; subst g
    rcases al_mv3 p O with ⟨-, h'⟩ | h' <;> rw [h'] at h <;> dsimp only at h <;>
      exact absurd h (by decide)

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
theorem dod_inv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : PhaseCertArrLook.AlW inst r d x y t₀ t) :
    ∀ s, t₀ ≤ s → s ≤ t → DodInv r x y t₀ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro h l
    have hn := no_dodger_cut (W.arr t₀ le_rfl h) (W.win t₀ le_rfl h) l
    refine ⟨fun z ho hh => absurd (dodger_iff.2 (Or.inr ⟨ho, z, hh⟩)) hn,
      fun hc => absurd (Or.inl (by rw [hc]; decide)) hn,
      fun hc => absurd (Or.inl (by rw [hc]; decide)) hn⟩
  | succ s hs ih =>
    intro hst l
    obtain ⟨I0, I1, I2⟩ := ih (by omega) l
    have H := w_cx W s hs hst
    have hAs := W.arr s hs (by omega)
    have hWs := W.win s hs (by omega)
    have hE := cx_E H s (by omega)
    have hA1 := W.arr (s + 1) (by omega) hst
    have hlowN : ∀ u, Never r t₀ (s + 1) u → r.posAt (s + 1) u 1 + 8 < lpY r x t₀ := fun u hu =>
      PrefreeWindow.never_low hA1 (W.win (s + 1) (by omega) hst) (cx_E H (s + 1) le_rfl) hu (by omega)
    have st : ∀ e, PF r x y s → r.posAt (s + 1) l = r.posAt s l → DStart r x y t₀ s l e →
        DStart r x y t₀ (s + 1) l e := by
      rintro e hX hpos ⟨he, h1, h2, h3, h4⟩
      obtain ⟨-, hcx, hrad⟩ := frame H hX
      unfold DStart
      rw [hcx, hrad, hpos]
      refine ⟨he, h1, h2, fun u hu hul => ?_, fun u hu hul => ?_⟩
      · obtain ⟨n1, n2⟩ := never_fw H hu; rw [n2]; exact h3 u n1 hul
      · obtain ⟨n1, n2⟩ := never_fw H hu; rw [n2]; exact h4 u n1 hul
    have pfM : colAt r s l ∈ mvFam → PF r x y s := fun h => PrefreeWindow.dodger_pf hWs (l := l) (Or.inl h)
    rcases rob_step inst r d H.adm s l with ⟨g1, g2, g3, g4⟩ | ⟨-, -, g1, g2, g3, g4, g5, g6⟩ |
      ⟨-, c, z, hz, g2, g1, g4, g5, g6⟩ | ⟨-, z, hz, g1, g2, g4, g5, g6, g7⟩
    · have ab : DAbove r t₀ s l → DAbove r t₀ (s + 1) l := by
        intro h u hu
        obtain ⟨n1, n2⟩ := never_fw H hu
        rw [n2, g1]
        exact ⟨(h u n1).1, fun z hz => (h u n1).2 z ((g4 z).1 hz)⟩
      refine ⟨fun z ho hh => ?_, fun hc => ?_, fun hc => ab (I2 (g2 ▸ hc))⟩
      · have ho' := om_of g2 ho
        have hh' := (g3 _ z).1 hh
        obtain ⟨e, h1, h2⟩ := I0 z ho' hh'
        exact ⟨e, st e (PrefreeWindow.dodger_pf hWs (l := l) (dodger_iff.2 (Or.inr ⟨ho', z, hh'⟩))) g1 h1,
          by rw [g1]; exact h2⟩
      · have hc' : colAt r s l = cMv1 := g2 ▸ hc
        rcases I1 hc' with h | ⟨e, z, h1, h2, h3⟩
        · exact Or.inl (ab h)
        · exact Or.inr ⟨e, z, st e (pfM (by rw [hc']; decide)) g1 h1, (g4 z).2 h2,
            by rw [g1]; exact h3⟩
    · have ab : DAbove r t₀ s l → DAbove r t₀ (s + 1) l := by
        intro h u hu
        obtain ⟨n1, n2⟩ := never_fw H hu
        rw [n2, g1]
        exact ⟨(h u n1).1, fun z hz => absurd hz (g4 z)⟩
      refine ⟨fun z ho hh => ?_, fun hc => ?_, fun hc => ab (I2 (g2 ▸ hc))⟩
      · have ho' := om_of g2 ho
        have hf := (g3 _ z).1 hh
        obtain ⟨⟨px, py⟩, htop, e, he, h1, h2, h3, h4, -⟩ := mv1F hAs H.inv hE l ho' z hf
        have hX : PF r x y s := by
          refine ⟨?_, ?_⟩
          · rw [px]; decide
          · rw [py]; decide
        refine ⟨e, st e hX g1 ⟨he, h1, h2, fun u hu _ => htop u (om_wait (never_om hs hu)),
          fun u hu _ hy hlt => outermost hAs H.inv hE l u ho' hf he h1 hy hlt⟩, ?_⟩
        rw [g1]; exact ⟨h3, h4⟩
      · rcases I1 (g2 ▸ hc) with h | ⟨e, z, -, h2, -⟩
        · exact Or.inl (ab h)
        · exact absurd h2 (g5 z)
    · refine ⟨fun z ho hh => absurd hh (g6 _ z), fun hc => ?_, fun hc => ?_⟩
      · have hc1 : c = cMv1 := g2.symm.trans hc
        rw [hc1] at hz
        obtain ⟨σ, hσ, O, h1, h2⟩ := held_iff_looked hz
        rcases mv1_out _ _ _ h1.symm with ho | hm
        · obtain ⟨e, h3, h4⟩ := I0 z ho hz
          exact Or.inr ⟨e, z, st e (PrefreeWindow.dodger_pf hWs (l := l) (dodger_iff.2 (Or.inr ⟨ho, z, hz⟩))) g1 h3,
            (g4 z).2 rfl, by rw [g1]; exact h4⟩
        · left
          have hab : DAbove r t₀ s l := by
            rcases I1 hm with h | ⟨e, z', -, h2, -⟩
            · exact h
            · exact absurd h2 (g5 z')
          have hzp : z = r.posAt s l := by
            rw [hm] at h1 h2
            have h1' : (bRule (flipX σ (r.posAt s l)) cMv1 (flipO σ O)).1 = cMv1 := h1.symm
            have h2' : z = flipX σ (bRule (flipX σ (r.posAt s l)) cMv1 (flipO σ O)).2 := h2
            rw [h2', mv1_keep _ _ h1', d_flip_idem hσ]
          intro u hu
          obtain ⟨n1, n2⟩ := never_fw H hu
          rw [n2, g1]
          refine ⟨(hab u n1).1, fun z' hz' => ?_⟩
          rw [(g4 z').1 hz', hzp]; exact (hab u n1).1
      · have hc1 : c = cMv2 := g2.symm.trans hc
        rw [hc1] at hz
        obtain ⟨σ, hσ, O, h1, -⟩ := held_iff_looked hz
        have hab : DAbove r t₀ s l := by
          rcases d_cmv2_src_rule _ _ _ h1.symm with hm | hm
          · rcases I1 hm with h | ⟨e, z', -, h2, -⟩
            · exact h
            · exact absurd h2 (g5 z')
          · exact I2 hm
        intro u hu
        obtain ⟨n1, n2⟩ := never_fw H hu
        refine ⟨by rw [n2, g1]; exact (hab u n1).1, fun z' hz' => ?_⟩
        obtain ⟨-, -, -, -, hD, -⟩ := hA1
        obtain ⟨e, -, -, h3, -⟩ := hD.2.2.2.2.1 l hc
        have h4 := hlowN u hu
        have h5 : z' 1 = lpY r x t₀ + 1 := by rw [h3 z' hz', d_v1]
        linarith
    · obtain ⟨τ, t0, t1, hw⟩ := sg_seg g1
      have ab : DAbove r t₀ s l → DAbove r t₀ (s + 1) l := by
        intro h u hu
        obtain ⟨n1, n2⟩ := never_fw H hu
        obtain ⟨m1, m2⟩ := h u n1
        have m3 := m2 z hz
        rw [n2]
        refine ⟨?_, fun z' hz' => by rw [g4 z' hz']; exact m3⟩
        rw [hw 1]
        rcases t0.eq_or_lt with h | h
        · rw [← h, zero_mul, add_zero]; exact m1
        · nlinarith only [mul_pos h (sub_pos.2 m3), mul_nonneg (sub_nonneg.2 t1) (sub_pos.2 m1).le]
      refine ⟨fun z' ho hh => absurd hh (g7 _ z'), fun hc => ?_, fun hc => ab (I2 (g2 ▸ hc))⟩
      have hc' : colAt r s l = cMv1 := g2 ▸ hc
      rcases I1 hc' with h | ⟨e, z', h1, h2, h3⟩
      · exact Or.inl (ab h)
      have hzz : z' = z := by
        have := (show (r.state s).phase l = .moving z' from h2).symm.trans hz
        cases this; rfl
      subst hzz
      rcases t0.eq_or_lt with h | h
      · have hpos : r.posAt (s + 1) l = r.posAt s l :=
          al_ext (by rw [hw 0, ← h, zero_mul, add_zero]) (by rw [hw 1, ← h, zero_mul, add_zero])
        by_cases hmv : ∃ y', Mov r (s + 1) l y'
        · obtain ⟨y', hy'⟩ := hmv
          have := g4 y' hy'; subst this
          exact Or.inr ⟨e, y', st e (pfM (by rw [hc']; decide)) hpos h1, hy', by rw [hpos]; exact h3⟩
        · exfalso
          have := g5 (fun y' hy' => hmv ⟨y', hy'⟩)
          have h4 := h3.1
          rw [← this, hpos] at h4; linarith
      · left
        intro u hu
        obtain ⟨n1, n2⟩ := never_fw H hu
        have hle : r.posAt s u 1 ≤ r.posAt s l 1 := by
          by_cases hul : u = l
          · rw [hul]
          · exact h1.2.2.2.1 u n1 hul
        have h4 := h3.1
        rw [n2]
        refine ⟨?_, fun y' hy' => by rw [g4 y' hy']; linarith⟩
        rw [hw 1, h4]; linarith

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
/-- An output of an `off`/`mid` robot in the window selects it, or keeps its place. -/
theorem om_out {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {x y : Fin k} {t₀ t : ℕ} (hW : Win r x y t₀ t) {l : Fin k} (hom : Om r t l) {c : Col} {z : P}
    (h : Held r t l c z) : AlC c ∨ c = cMv1 ∨ z = r.posAt t l := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hHeld, -⟩ := hW
  obtain ⟨a, cf, σ, hph, hσ, h1, h2⟩ := h
  have h3 := (si_looked r t l a cf hph).2
  have h4 : (cf l).1 = r.posAt t l := congrArg Prod.fst h3
  have h5 : (cf l).2 = colAt r t l := congrArg Prod.snd h3
  have g1 := hHeld l a cf hph hom σ hσ
  rw [h4, h5] at h1 h2 g1
  have hout := al_off_out (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (gviewF cf l)) hom
  have hcls : ∀ c : Col, c ∈ ({cOff, cMid, cAlign1, cMv1, cAlign1o} : Finset Col) ∪ candFam ∪ pivFam →
      c ∉ candFam ∪ pivFam → (c = cAlign1 ∨ c = cAlign1o) ∨ c = cMv1 ∨ (c = cOff ∨ c = cMid) := by
    decide
  have e1 : c = (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ (gviewF cf l))).1 := h1
  rcases hcls _ hout g1 with g | g | g
  · exact Or.inl (by rw [e1]; exact g)
  · exact Or.inr (Or.inl (by rw [e1]; exact g))
  · right; right
    rw [h2]
    exact offmid_grule_tgt hσ (r.posAt t l) (colAt r t l) (gviewF cf l) g

open PrefreeSel PrefreeStep PrefreeGeo PrefreeInv in
/-- **The lead of a dodge-selected robot** `i` on side `e` over every pending leg below `L_p`. -/
theorem dodge_lead {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (W : PhaseCertArrLook.AlW inst r d x y t₀ t)
    (ht : t₀ ≤ t) {i j : Fin k} (hj : j ≠ i) (hom : Om r t i) {z₀ : P} (hf : Fresh r t i cMv1 z₀)
    (hnb : ∀ w, ¬ (r.posAt t i 1 < r.posAt t w 1 ∧ r.posAt t w 1 < lpY r x t₀))
    (hcj : Om r t j ∨ (AlC (colAt r t j) ∨ colAt r t j = cAlign2) ∨ colAt r t j = cMv1 ∨
      (colAt r t j = cMv2 ∧ ∃ z, Mov r t j z)) {q : P} (hq : q ∈ res r t j) (hqp : q ≠ r.posAt t j)
    (hqY : q 1 < lpY r x t₀) {e : ℝ} (he : e = 1 ∨ e = -1)
    (h1 : 0 < e * (r.posAt t i 0 - cxAt r x y t)) :
    e * (q 0 - r.posAt t i 0) < -2 ∨ (e * (q 0 - r.posAt t i 0) ≤ -2 ∧
      r.posAt t j 1 = r.posAt t i 1 ∧ e * (r.posAt t j 0 - cxAt r x y t) ≤ 0 ∧
      dist (r.posAt t j) (r.posAt t i) = 2) := by
  have hA := W.arr t ht le_rfl
  have hWt := W.win t ht le_rfl
  have hE := PhaseCertArrLook.al_E W t le_rfl
  have hinv := W.inv t le_rfl
  have hR := r7 hA
  have hq' : q ∈ segment ℝ (r.posAt t j) (tgt r t j) := hq
  obtain ⟨τ, t0, t1, hw⟩ := sg_seg hq'
  have hT : tgt r t j ≠ r.posAt t j := by
    intro h
    rw [h, segment_same] at hq'
    exact hqp (Set.mem_singleton_iff.1 hq')
  have hTc : Mov r t j (tgt r t j) ∨ ∃ c, Held r t j c (tgt r t j) := by
    rcases PhaseCertArrLook.al_tgt W.adm t j with h | ⟨z, hz, h⟩ | ⟨a, cf, σ, hph, hσ, hc1, hc2, h⟩
    · exact absurd h hT
    · left; rw [h]; exact hz
    · right
      refine ⟨_, a, cf, σ, hph, hσ, rfl, ?_⟩
      rw [h, gRule_eq, hc1, hc2]
  have hOmMov : Om r t j → ¬ Mov r t j (tgt r t j) := fun ho h =>
    hT (d_off_mid_pending inst r d W.adm t j _ ho h)
  -- both ends of the leg `δ` out on the other side
  have cvx : ∀ δ : ℝ, δ ≤ -e * (r.posAt t j 0 - cxAt r x y t) →
      δ ≤ -e * (tgt r t j 0 - cxAt r x y t) → δ ≤ -e * (q 0 - cxAt r x y t) := by
    intro δ h1 h2
    rw [hw 0]
    nlinarith only [mul_nonneg t0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 h1)]
  -- a selected robot
  have caseA : Act r t₀ t j → (∀ c, Held r t j c (tgt r t j) → AlC c ∨ c = cAlign2) →
      e * (q 0 - r.posAt t i 0) < -2 := by
    intro hAj hc
    obtain ⟨-, F1, -, F2, F3⟩ := act_far W ht hj hom hf hAj he h1
    have h2 : radAt r x y t / 2 ≤ -e * (tgt r t j 0 - cxAt r x y t) := by
      rcases hTc with h | ⟨c, h⟩
      · exact F2 _ h
      · exact (F3 c _ h (hc c h)).1
    have := cvx _ F1 h2
    linarith
  -- a dodging robot
  have caseD : Dodger r t j → (Mov r t j (tgt r t j) ∧ colAt r t j ∈ mvFam ∨
        ∃ c, Held r t j c (tgt r t j) ∧ c ∈ mvFam) →
      (Never r t₀ t i → (Om r t j ∧ Held r t j cMv1 (tgt r t j)) ∨ colAt r t j = cMv1 ∨
        (colAt r t j = cMv2 ∧ Mov r t j (tgt r t j))) →
      e * (q 0 - r.posAt t i 0) < -2 ∨ (e * (q 0 - r.posAt t i 0) ≤ -2 ∧
        r.posAt t j 1 = r.posAt t i 1 ∧ e * (r.posAt t j 0 - cxAt r x y t) ≤ 0 ∧
        dist (r.posAt t j) (r.posAt t i) = 2) := by
    intro hD hTm hN'
    by_cases hN : Never r t₀ t i
    swap
    · left
      obtain ⟨⟨qq, hqq, -⟩, -, -, hB⟩ := (W.al t ht le_rfl).1
      obtain ⟨-, K⟩ := hqq i (Or.inr (Or.inr ⟨hom, hN⟩))
      rcases K with K | K
      swap
      · exact absurd K (PrefreeWindow.kb_landed hom hN)
      have k1 := PrefreeWindow.ka_landed hA hom hN K
      have k2 := same_side K.he he (by linarith) h1
      have k3 := K.nd j hj hD
      rw [k2] at k1 k3
      obtain ⟨a, ha, c1, c2, c3⟩ := hB j hD
      have hae : a = -e := by
        rcases al_eq_or ha he with h | h
        · rw [h] at c1; exact absurd (cd_side c1) k3
        · exact h
      rw [hae] at c1 c2 c3
      have c4 : 0 < -e * (tgt r t j 0 - cxAt r x y t) := by
        rcases hTm with ⟨h, hm⟩ | ⟨c, h, hm⟩
        · exact cd_side (c2 hm _ h)
        · exact cd_side (c3 c _ h hm)
      have := cvx 0 (cd_side c1).le c4.le
      linarith
    · obtain ⟨I0, I1, I2⟩ := dod_inv W t ht le_rfl j
      have nab : r.posAt t j 1 < lpY r x t₀ → ¬ DAbove r t₀ t j := fun h h' => hnb j ⟨(h' i hN).1, h⟩
      have hstart : ∃ a, DStart r x y t₀ t j a ∧ DGo (r.posAt t j) a (tgt r t j) ∧
          r.posAt t j 1 < lpY r x t₀ := by
        rcases hN' hN with ⟨ho, hh⟩ | hc | ⟨hc, hm⟩
        · obtain ⟨a, g1, g2⟩ := I0 _ ho hh
          exact ⟨a, g1, g2, by linarith [wait5 hA (om_wait ho)]⟩
        · obtain ⟨-, -, -, -, hDP, -⟩ := id hA
          have hlt : r.posAt t j 1 < lpY r x t₀ := by
            rcases (hDP.2.2.2.1 j hc).1.2 with ⟨h', -⟩ | ⟨h', -⟩ <;> linarith
          rcases I1 hc with h | ⟨a, z, g1, g2, g3⟩
          · exact absurd h (nab hlt)
          · refine ⟨a, g1, ?_, hlt⟩
            have : tgt r t j = z := by
              have g2' : (r.state t).phase j = .moving z := g2
              unfold tgt; rw [g2']
            rw [this]; exact g3
        · exfalso
          obtain ⟨-, -, -, -, hDP, -⟩ := id hA
          obtain ⟨a, -, -, g, -⟩ := hDP.2.2.2.2.1 j hc
          have g1 : tgt r t j 1 = lpY r x t₀ + 1 := by rw [g _ hm, d_v1]
          have g2 : lpY r x t₀ ≤ r.posAt t j 1 := by
            by_contra! h; exact nab h (I2 hc)
          have g3 := hw 1
          rw [g1] at g3
          nlinarith only [g3, g2, t0, t1, hqY]
      obtain ⟨a, ⟨ha, s1, s2, s3, s4⟩, ⟨-, g2⟩, hlt⟩ := hstart
      have lev : r.posAt t i 1 = r.posAt t j 1 := by
        refine le_antisymm (s3 i hN (Ne.symm hj)) ?_
        by_contra! h; exact hnb j ⟨h, hlt⟩
      have hsep := sep_of_inv r t hinv j i hj
      obtain ⟨-, -, e', he', h1', hiR, -⟩ := mv1F hA hinv hE i hom z₀ hf
      obtain rfl := same_side he he' h1 h1'
      rcases al_eq_or ha he with rfl | rfl
      · exfalso
        have k1 := outermost hA hinv hE i j hom hf he h1 lev.symm s2
        have k2 := s4 i hN (Ne.symm hj) lev hiR
        have k3 : a * (r.posAt t j 0 - r.posAt t i 0) = 0 := by linarith
        rw [al_hdist he lev.symm (by rw [k3]), k3] at hsep
        linarith
      · have k1 : dist (r.posAt t i) (r.posAt t j) =
            e * (r.posAt t i 0 - r.posAt t j 0) := al_hdist he lev (by linarith)
        rw [dist_comm, k1] at hsep
        have k2 : e * (q 0 - r.posAt t j 0) ≤ 0 := by
          rw [hw 0]
          nlinarith only [mul_nonneg t0 g2]
        by_cases hs : e * (q 0 - r.posAt t i 0) < -2
        · exact Or.inl hs
        · push Not at hs
          refine Or.inr ⟨by linarith, lev.symm, by linarith, ?_⟩
          rw [dist_comm, k1]; linarith
  rcases hcj with ho | hal | hc | ⟨hc, z, hz⟩
  · rcases hTc with h | ⟨c, h⟩
    · exact absurd h (hOmMov ho)
    rcases om_out hWt ho h with h' | h' | h'
    · left
      have hAj : Act r t₀ t j := Or.inl ⟨ho, c, _, h, h'⟩
      obtain ⟨-, F1, -, F2, F3⟩ := act_far W ht hj hom hf hAj he h1
      have := cvx _ F1 (F3 c _ h (Or.inl h')).1
      linarith
    · rw [h'] at h
      exact caseD (dodger_iff.2 (Or.inr ⟨ho, _, h⟩)) (Or.inr ⟨_, h, by decide⟩)
        (fun _ => Or.inl ⟨ho, h⟩)
    · exact absurd h' hT
  · left
    refine caseA (Or.inr (Or.inl hal)) (fun c h => ?_)
    rcases hal with hal | h2
    · rcases held_al h hal with h' | ⟨-, h'⟩
      · exact Or.inr h'
      · exact absurd h' hT
    · exfalso
      obtain ⟨σ, hσ, O, -, h'⟩ := held_iff_looked h
      rw [h2] at h'
      have h'' : tgt r t j = flipX σ (bRule (flipX σ (r.posAt t j)) cAlign2 (flipO σ O)).2 := h'
      rw [out_al2, d_flip_idem hσ] at h''
      exact hT h''
  · refine caseD (Or.inl (by rw [hc]; decide)) ?_
      (fun _ => Or.inr (Or.inl hc))
    rcases hTc with h | ⟨c, h⟩
    · exact Or.inl ⟨h, by rw [hc]; decide⟩
    · refine Or.inr ⟨c, h, ?_⟩
      obtain ⟨σ, hσ, O, h', -⟩ := held_iff_looked h
      have h'' : c = (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ O)).1 := h'
      rw [h'', hc]
      rcases al_mv1 (flipX σ (r.posAt t j)) (flipO σ O) with ⟨-, g⟩ | g <;> rw [g]
      · exact (by decide : cMv2 ∈ mvFam)
      · exact (by decide : cMv1 ∈ mvFam)
  · have hm : Mov r t j (tgt r t j) := by
      have hz' : (r.state t).phase j = .moving z := hz
      have : tgt r t j = z := by unfold tgt; rw [hz']
      rw [this]; exact hz
    exact caseD (Or.inl (by rw [hc]; decide)) (Or.inl ⟨hm, by rw [hc]; decide⟩)
      (fun _ => Or.inr (Or.inr ⟨hc, hm⟩))

/-- The window record of `PhaseCertArrLook` at an idle *Look*. -/
theorem look_alw {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {x y : Fin k} {t₀ t : ℕ}
    (ht0t : t₀ ≤ t) (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hent : Entrants r {x, y} t)
    (hinvP : ∀ s ≤ t, Inv r s) {i : Fin k} (hev : r.ev t = .look i) :
    PhaseCertArrLook.AlW inst r d x y t₀ t := by
  have hcolk : ∀ l, colAt r (t + 1) l = colAt r t l := fun l =>
    col_keep r t l (by rw [hev]; intro h; cases h)
  have hentS : Entrants r {x, y} (t + 1) := by
    intro s hs l hl
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      rw [hcolk]; exact hent t le_rfl l hl
    · exact hent s h l hl
  refine PhaseCertArrLook.al_mk hadm hA hW hentS (fun s h0 hs hex => ?_) hinvP
  rcases Nat.lt_or_ge t s with h | h
  · obtain rfl : s = t + 1 := by omega
    obtain ⟨l, hl⟩ := hex
    rw [hcolk] at hl
    obtain ⟨-, -, -, -, hD, -⟩ := hA t ht0t le_rfl
    have h2 := hD.2.2.2.2.2.2.2 ⟨l, hl⟩
    unfold PhaseCertArrLook.AlPF at h2 ⊢
    rw [hcolk, hcolk]
    exact h2
  · obtain ⟨-, -, -, -, hD, -⟩ := hA s h0 h
    exact hD.2.2.2.2.2.2.2 hex

/-- **Dodge-*Look* clause after the first ready time**, case-free (adapted from the #3815 draft). -/
theorem dodge_clause (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (i : Fin k)
    (hinvP : ∀ s ≤ t, Inv r s) (hent : Entrants r {a, b} t)
    (hpost : PostQ r a b t)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked adv cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t i))
    (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t i = cOff ∨ colAt r t i = cMid)
    (htwo : TwoPiv O ∧ p 1 < pY O) (hsec : p 1 = secY O) (hboth : BothPivot O)
    (hsel : DodgeSel p O)
    (htgt : tgt r (t + 1) i = flipX σ (upDest' p O (sgn (p 0 - cx O)) 3)) :
    5 < pY O - secY O ∧
      ∀ j, j ≠ i → ∀ q ∈ res r (t + 1) j, (flipX σ q) 1 < pY O →
        (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
            (upDest' p O (sgn (p 0 - cx O)) 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
          6 < dist (flipX σ q) p ∨
          sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) < -2 ∨
          (sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) ≤ -2 ∧
            0 < sgn (p 0 - cx O) * (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0)) ∨
          ∀ z ∈ segment ℝ p (upDest' p O (sgn (p 0 - cx O)) 3), 2 < dist z (flipX σ q) := by
  obtain ⟨x, y, t₀, hxy, ht0t, ⟨_, hW⟩, hA⟩ := hpost
  have hcf_seen : cf = (r.state t).seen := by
    have hc := si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl
    rcases hc with ⟨_, hp1⟩ | ⟨_, _, _, hp1⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩
    · rw [hp1, hidle] at hph; cases hph
    · rw [hp1] at hph; cases hph; rfl
    · rw [hev] at h1; cases h1
    · rw [hev] at h1; cases h1
    · rw [hev] at h1; cases h1
  have hcf : cf = fun l => (r.posAt t l, colAt r t l) := hcf_seen
  have hinv : Inv r t := hinvP t le_rfl
  have hent_xy : Entrants r {x, y} t := by rwa [hxy]
  have harr := hA t ht0t le_rfl
  have hwin_t := hW t ht0t le_rfl
  have htwo' : TwoPiv ((gviewF (r.state t).seen i).image (fun z => (flipX σ z.1, z.2))) := by
    rw [← hcf_seen, ← hO]; exact htwo.1
  obtain ⟨hpY, hcx, hrad, hrad7, hpiv1, hpivm1, hxY, hyY⟩ :=
    d_pivots harr.2 hent_xy hσ htwo'
  rw [← hcf_seen, ← hO] at hpY hcx hrad hrad7 hpiv1 hpivm1
  have hgap5 : 5 < pY O - secY O := by
    have h1 := d_gap r x y t₀ t harr.2 hent_xy i σ hcol htwo' (by rw [← hcf_seen, ← hO, ← hp]; exact hsec)
    rwa [← hcf_seen, ← hO] at h1
  refine ⟨hgap5, ?_⟩
  intro j hji q hq hqY
  have hnl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    rintro ⟨he, _⟩; rw [hev] at he; cases he; exact hji rfl
  have hq_t : q ∈ res r t j :=
    (si_res_step r t j hnl).1 hq
  have hgap_p : p 1 + 5 < pY O := by rw [hsec]; linarith only [hgap5]
  have hjn_xy : j ≠ x ∧ j ≠ y := by
    have hpiv := harr.2.2.1
    refine ⟨?_, ?_⟩
    · rintro hxj
      subst hxj
      obtain ⟨w, hw, hqw⟩ := pc_segment_parameter (r.posAt t j) (tgt r t j) q hq_t
      have hq1 : (flipX σ q) 1 = lpY r j t₀ := by
        have h1 : (q : P) 1 = (1 - w) * (r.posAt t j) 1 + w * (tgt r t j) 1 := by
          have hq0 := congrArg (fun z : P => z 1) hqw
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hq0
          rw [show (q : P) 1 = q.ofLp 1 from rfl, hq0]; ring
        rw [flip_apply1, h1, hpiv.2.2.1, hpiv.2.2.2.2.2.2.1]; ring
      have h_eq : (flipX σ q) 1 = pY O := hq1.trans hpY.symm
      exact absurd (h_eq ▸ hqY) (lt_irrefl _)
    · rintro hyj
      subst hyj
      obtain ⟨w, hw, hqw⟩ := pc_segment_parameter (r.posAt t j) (tgt r t j) q hq_t
      have hq1 : (flipX σ q) 1 = lpY r x t₀ := by
        have h1 : (q : P) 1 = (1 - w) * (r.posAt t j) 1 + w * (tgt r t j) 1 := by
          have hq0 := congrArg (fun z : P => z 1) hqw
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hq0
          rw [show (q : P) 1 = q.ofLp 1 from rfl, hq0]; ring
        rw [flip_apply1, h1, hpiv.2.2.2.1, hpiv.2.2.2.2.2.2.2]; ring
      have h_eq : (flipX σ q) 1 = pY O := hq1.trans hpY.symm
      exact absurd (h_eq ▸ hqY) (lt_irrefl _)
  have hcj_rest : colAt r t j ∈ restFam := harr.2.2.2.1.1 j hjn_xy.1 hjn_xy.2
  have hsep_flip : ∀ u v, u ≠ v → 2 ≤ dist (flipX σ (r.posAt t u)) (flipX σ (r.posAt t v)) := by
    intro u v huv; rw [flip_dist hσ]; exact sep_of_inv r t hinv u v huv
  have hsee_le : ∀ f, f ≠ i → (flipX σ (r.posAt t f)) 1 < pY O →
      SeesFatBoundary (fun l => flipX σ (r.posAt t l)) i f →
      (flipX σ (r.posAt t f)) 1 ≤ p 1 := by
    intro f hfi hfY hsf
    have hsf' : SeesFatBoundary (fun l => (cf l).1) i f := by
      have := (d_sees_flip hσ (r.posAt t) i f).1 hsf
      simpa [hcf] using this
    have hmem : (flipX σ (r.posAt t f), colAt r t f) ∈ lowS O := by
      unfold lowS; rw [Finset.mem_filter]; refine ⟨?_, hfY⟩
      rw [hO]; simpa [hcf] using d_view_mem cf i f σ hfi hsf'
    rw [hsec]; unfold secY
    split_ifs with h
    · exact Finset.le_sup' (fun z : P × Col => z.1 1) hmem
    · exact absurd ⟨_, hmem⟩ h
  have hnobet : ∀ w, ¬ (p 1 < (flipX σ (r.posAt t w)) 1 ∧ (flipX σ (r.posAt t w)) 1 < pY O) := by
    have hnb := d_no_between (fun l => flipX σ (r.posAt t l)) hsep_flip i (pY O)
      (by rw [← hp]; exact hgap_p) (by intro f hfi hfY hsf; rw [← hp]; exact hsee_le f hfi hfY hsf)
    intro w ⟨hw1, hw2⟩
    exact hnb w ⟨by rwa [hp] at hw1, hw2⟩
  set s := sgn (p 0 - cx O)
  have hs : s = 1 ∨ s = -1 := by
    have hne : p 0 - cx O ≠ 0 := by
      intro h0
      apply hsel.1
      simp [sgn, h0]
    by_cases hpos : 0 < p 0 - cx O
    · left; simp [s, sgn, hpos]
    · right; have hneg : p 0 - cx O < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
      simp [s, sgn, not_lt.2 hneg.le, hneg]
  have hpos_close : q = r.posAt t j → (flipX σ q) 1 < pY O →
      (upDest' p O s 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
          (upDest' p O s 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
        6 < dist (flipX σ q) p ∨ s * ((flipX σ q) 0 - p 0) < -2 ∨
        (s * ((flipX σ q) 0 - p 0) ≤ -2 ∧ 0 < s * (upDest' p O s 3 0 - p 0)) ∨
        ∀ z ∈ segment ℝ p (upDest' p O s 3), 2 < dist z (flipX σ q) := by
    rintro rfl hqY'
    have hle_p : (flipX σ (r.posAt t j)) 1 ≤ p 1 := by
      by_contra hgt; push Not at hgt; exact hnobet j ⟨hgt, hqY'⟩
    rcases d_dot_of_pos' hinv hji hcf hσ p hp O hO hs hle_p with hdot | hleft | hclear
    · exact Or.inl hdot
    · exact Or.inr (Or.inr (Or.inl hleft))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hclear)))
  have hhigh_contra : ∀ (hc : colAt r t j ∈ ({cVertex, cEmove, cMv3, cMv4} : Finset Col)), False := by
    intro hc
    have hc' : colAt r t j = cVertex ∨ colAt r t j = cEmove ∨ colAt r t j = cMv3 ∨ colAt r t j = cMv4 := by
      simpa using hc
    have hge := d_high_res inst r d hadm ht0t (fun s hs1 hs2 => hA s hs1 hs2) hwin_t
      (fun s hs => by rw [hxy]; exact fun u hu => hent u (le_trans hu hs)) hjn_xy.1 hjn_xy.2 hc'
    obtain ⟨w, hw, hqw⟩ := pc_segment_parameter (r.posAt t j) (tgt r t j) q hq_t
    have hq1 : lpY r x t₀ ≤ q.ofLp 1 := by
      rw [hqw]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith only [hw.1, hw.2, hge.1, hge.2]
    have : pY O ≤ (flipX σ q) 1 := by
      rw [flip_apply1]
      exact hpY.le.trans (show lpY r x t₀ ≤ q.ofLp 1 from hq1)
    linarith only [this, hqY]
  -- every pending leg that has left its start keeps clear of the lead of `i` (`dodge_lead`)
  have hconv : q ≠ r.posAt t j → (PrefreeSel.Om r t j ∨
      (PrefreeSel.AlC (colAt r t j) ∨ colAt r t j = cAlign2) ∨ colAt r t j = cMv1 ∨
      (colAt r t j = cMv2 ∧ ∃ z, PrefreeSel.Mov r t j z)) →
      (upDest' p O s 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
          (upDest' p O s 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
        6 < dist (flipX σ q) p ∨ s * ((flipX σ q) 0 - p 0) < -2 ∨
        (s * ((flipX σ q) 0 - p 0) ≤ -2 ∧ 0 < s * (upDest' p O s 3 0 - p 0)) ∨
        ∀ z ∈ segment ℝ p (upDest' p O s 3), 2 < dist z (flipX σ q) := by
    intro hqp hcj
    have W := look_alw hadm ht0t hA hW hent_xy hinvP hev
    have hOv : O = flipO σ (viewAt r t i) := by rw [hO, hcf_seen]; rfl
    have hrule : (bRule p (colAt r t i) O).1 = cMv1 := by
      rw [PrefreeGeo.al_bOff _ _ _ hcol]
      unfold offRule interRule
      rw [ite_eq_left htwo, ite_eq_right (not_not.2 hsec), ite_eq_left hboth, ite_eq_left hsel]
    have hf : PrefreeSel.Fresh r t i cMv1
        (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).2 :=
      ⟨σ, hσ, by rw [gRule_eq]; show cMv1 = _; rw [← hrule, hp, hOv], rfl⟩
    have hp0 : p 0 - cx O = σ * r.posAt t i 0 - σ * cxAt r x y t := by rw [hp, flip_apply0, hcx]
    have hne : r.posAt t i 0 ≠ cxAt r x y t := by
      intro h; apply hsel.1; rw [hp0, h, sub_self]; simp [sgn]
    obtain ⟨e, he, h1⟩ := PrefreeGeo.al_side hne
    have hse : s = σ * e := by
      show sgn (p 0 - cx O) = _
      rw [hp0]; exact PrefreeGeo.al_sgn hσ he h1
    have hss := sq_sigma hσ
    have tr : ∀ v : P, s * ((flipX σ v) 0 - p 0) = e * (v 0 - r.posAt t i 0) := by
      intro v
      rw [hse, hp, flip_apply0, flip_apply0]
      linear_combination (e * v 0 - e * r.posAt t i 0) * hss
    have hnb : ∀ w, ¬ (r.posAt t i 1 < r.posAt t w 1 ∧ r.posAt t w 1 < lpY r x t₀) := by
      intro w hw
      apply hnobet w
      rw [hp, flip_apply1, flip_apply1, hpY]; exact hw
    have hqY' : q 1 < lpY r x t₀ := by rw [← hpY, ← flip_apply1 σ q]; exact hqY
    rcases dodge_lead W ht0t hji hcol hf hnb hcj hq_t hqp hqY' he h1 with h | ⟨h, h2, h3, h4⟩
    · right; right; left; rw [tr]; exact h
    · right; right; right; left
      refine ⟨by rw [tr]; exact h, ?_⟩
      have hd : dist (flipX σ (r.posAt t j)) p = 2 := by rw [hp, flip_dist hσ]; exact h4
      have hsepO : ∀ z ∈ O, z.1 ≠ p → 2 ≤ dist z.1 p := by
        intro z hz hzp
        rw [hOv] at hz
        obtain ⟨u, rfl⟩ := PhaseCertArrLook.al_view_cases hz
        rw [hp]
        refine hsep_flip u i ?_
        rintro rfl; exact hzp hp.symm
      have hc3 : s * (flipX σ (r.posAt t j) 0 - cx O) ≤ 0 := by
        have e1 : s * (flipX σ (r.posAt t j) 0 - cx O) = e * (r.posAt t j 0 - cxAt r x y t) := by
          rw [hse, flip_apply0, hcx]
          linear_combination (e * r.posAt t j 0 - e * cxAt r x y t) * hss
        rw [e1]; exact h3
      have hmem : (flipX σ (r.posAt t j), colAt r t j) ∈ O := by
        rw [hOv]
        refine PrefreeSel.mem_vw i j σ (Or.inr (d_touch_sees
          (fun a b hab => sep_of_inv r t hinv a b hab) (Ne.symm hji) ?_))
        rw [dist_comm]; exact h4
      have hle : s * (flipX σ (r.posAt t j) 0 - p 0) ≤ 0 := by
        have e2 : s * (p 0 - cx O) = e * (r.posAt t i 0 - cxAt r x y t) := by
          rw [hse, hp0]
          linear_combination (e * r.posAt t i 0 - e * cxAt r x y t) * hss
        linarith
      refine UpAngleFeas.upDest'_lean_pos hs (by norm_num)
        ⟨(flipX σ (r.posAt t j), colAt r t j), ?_, hle⟩
        (UpAngleFeas.dodge_lean_pos htwo.2 hsec hsepO hsel hd hc3)
      unfold touchS oth
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨hmem, by
        intro h; rw [show flipX σ (r.posAt t j) = p from h, dist_self] at hd; norm_num at hd⟩, hd⟩
  have hrest_cases : colAt r t j = cOff ∨ colAt r t j = cMid ∨
      (colAt r t j = cAlign1 ∨ colAt r t j = cAlign1o) ∨ colAt r t j = cAlign2 ∨ colAt r t j = cMv1 ∨ colAt r t j = cMv2 ∨
      colAt r t j ∈ ({cVertex, cEmove, cMv3, cMv4} : Finset Col) := by
    simp only [restFam, Finset.mem_insert, Finset.mem_singleton] at hcj_rest
    rcases hcj_rest with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  rcases hrest_cases with hc | hc | hc | hc | hc | hc | hc
  · cases hphj : (r.state t).phase j with
    | idle =>
      have hqt : q = r.posAt t j := by
        simpa [res, tgt, hphj] using hq_t
      exact hpos_close hqt hqY
    | moving y' =>
      have hy_eq := d_off_mid_pending inst r d hadm t j y' (Or.inl hc) hphj
      have hqt : q = r.posAt t j := by
        simpa [res, tgt, hphj, hy_eq] using hq_t
      exact hpos_close hqt hqY
    | looked a' cf' =>
      by_cases hqt : q = r.posAt t j
      · exact hpos_close hqt hqY
      · exact hconv hqt (Or.inl (Or.inl hc))
  · cases hphj : (r.state t).phase j with
    | idle =>
      have hqt : q = r.posAt t j := by simpa [res, tgt, hphj] using hq_t
      exact hpos_close hqt hqY
    | moving y' =>
      have hy_eq := d_off_mid_pending inst r d hadm t j y' (Or.inr hc) hphj
      have hqt : q = r.posAt t j := by simpa [res, tgt, hphj, hy_eq] using hq_t
      exact hpos_close hqt hqY
    | looked a' cf' =>
      by_cases hqt : q = r.posAt t j
      · exact hpos_close hqt hqY
      · exact hconv hqt (Or.inl (Or.inr hc))
  · by_cases hqt : q = r.posAt t j
    · exact hpos_close hqt hqY
    · exact hconv hqt (Or.inr (Or.inl (Or.inl hc)))
  · by_cases hqt : q = r.posAt t j
    · exact hpos_close hqt hqY
    · exact hconv hqt (Or.inr (Or.inl (Or.inr hc)))
  · by_cases hqt : q = r.posAt t j
    · exact hpos_close hqt hqY
    · exact hconv hqt (Or.inr (Or.inr (Or.inl hc)))
  · by_cases hqt : q = r.posAt t j
    · exact hpos_close hqt hqY
    · cases hphj : (r.state t).phase j with
      | idle =>
        exfalso; apply hqt; simpa [res, tgt, hphj] using hq_t
      | looked a' cf' =>
        exfalso
        have hmv2 := harr.2.2.2.2.1.2.2.2.2.1 j hc
        obtain ⟨e, _, _, _, hpos_eq⟩ := hmv2
        have hpos_mv2 : r.posAt t j = !₂[cxAt r x y t + 3 * e, lpY r x t₀ + 1] :=
          hpos_eq (fun y'' hy'' => by rw [hphj] at hy''; cases hy'')
        have hpj1 : lpY r x t₀ ≤ (r.posAt t j).ofLp 1 := by
          rw [hpos_mv2]; simp
        have htgt1 : lpY r x t₀ ≤ (tgt r t j).ofLp 1 := by
          obtain ⟨hcf', hcol_cf', σ', hσ', htgt_eq⟩ := tgt_looked inst r d hadm t j a' cf' hphj
          rw [htgt_eq, gRule_eq, flip_apply1, hcol_cf', hc]
          unfold bRule mvRule
          simp only [show cMv2 ≠ cOff by decide, show cMv2 ≠ cMid by decide,
            show cMv2 ≠ cCand by decide, show cMv2 ≠ cVmove by decide,
            show cMv2 ≠ cHmove by decide, show cMv2 ≠ cAmove by decide,
            show cMv2 ≠ cPivot by decide, show cMv2 ≠ cPrefree by decide, show cMv2 ≠ cFree by decide,
            show cMv2 ≠ cExpansion by decide, show cMv2 ≠ cPemove by decide,
            show cMv2 ≠ cExpanded by decide, show cMv2 ≠ cVertex by decide,
            show cMv2 ≠ cEmove by decide, show cMv2 ≠ cAlign1 by decide, show cMv2 ≠ cAlign1o by decide,
            show cMv2 ≠ cAlign2 by decide, show cMv2 ≠ cMv4 by decide,
            show cMv2 ≠ cMv1 by decide, ↓reduceIte, or_self]
          by_cases htp : ¬ TwoPiv (flipO σ' (gviewF cf' j))
          · rw [ite_eq_left htp, flip_apply1, hcf']; exact hpj1
          · rw [ite_eq_right htp, d_v1]
            have htp_pos : TwoPiv (flipO σ' (gviewF cf' j)) := not_not.1 htp
            obtain ⟨m, hm0, hmt, _, _, hcf_m, _⟩ := harr.2.2.2.2.2.2.1 j a' cf' hphj |>.resolve_right (by
              rintro ⟨hph0, hno⟩
              have hcol0 := readyW_cols harr.1 j
              have hcol_eq : colAt r t j = colAt r t₀ j := by
                have h1 : ∀ u, t₀ ≤ u → u ≤ t → (∀ s', t₀ ≤ s' → s' < u → r.ev s' ≠ .compute j) →
                    colAt r u j = colAt r t₀ j := by
                  intro u hu0 hut hno'
                  induction u with
                  | zero => rw [show t₀ = 0 by omega]
                  | succ u ihu =>
                    by_cases hu : t₀ ≤ u
                    · exact (col_keep r u j (hno' u hu (Nat.lt_succ_self u))).trans
                        (ihu hu (by omega) (fun s' hs1 hs2 => hno' s' hs1 (hs2.trans (Nat.lt_succ_self u))))
                    · rw [show u + 1 = t₀ by omega]
                exact h1 t ht0t le_rfl hno
              rw [← hcol_eq, hc] at hcol0
              rcases hcol0 with h0 | h0 | h0 <;> revert h0 <;> decide)
            set Om := (gviewF cf' j).image (fun z => (flipX σ' z.1, z.2))
            have hOm_eq : Om = (gviewF (r.state m).seen j).image (fun z => (flipX σ' z.1, z.2)) := by
              rw [← hcf_m]
            have hAm := (hA m hm0 hmt.le).2
            have htp' : TwoPiv ((gviewF (r.state m).seen j).image (fun z => (flipX σ' z.1, z.2))) := by
              rw [← hcf_m]; exact htp_pos
            have hent_m : Entrants r {x, y} m := by simp only [hxy]; exact fun u hu => hent u (le_trans hu hmt.le)
            obtain ⟨hpYm, _⟩ := d_pivots hAm hent_m hσ' htp'
            have htop_ge : pY Om ≤ topY Om (sgn (flipX σ' (cf' j).1 0 - cx Om)) := by
              unfold topY; split_ifs <;> first | exact le_max_left _ _ | exact le_rfl
            have hpYm' : pY Om = lpY r x t₀ := by rw [hOm_eq]; exact hpYm
            rw [hpYm'] at htop_ge
            exact htop_ge.trans (le_max_left _ _)
        obtain ⟨w, hw, hqw⟩ := pc_segment_parameter (r.posAt t j) (tgt r t j) q hq_t
        have hq1 : lpY r x t₀ ≤ q.ofLp 1 := by
          rw [hqw]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith only [hw.1, hw.2, hpj1, htgt1]
        have : pY O ≤ (flipX σ q) 1 := by
          rw [flip_apply1]; exact hpY.le.trans (show lpY r x t₀ ≤ q.ofLp 1 from hq1)
        linarith only [this, hqY]
      | moving y' => exact hconv hqt (Or.inr (Or.inr (Or.inr ⟨hc, y', hphj⟩)))
  · exact absurd (hhigh_contra hc) id

/-- **look_off_dodge** (see the module docstring). -/
theorem dodge_sep (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k) (hinv : ∀ s ≤ t, Inv r s)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (a : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked a cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t i))
    (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t i = cOff ∨ colAt r t i = cMid)
    (htwo : TwoPiv O ∧ p 1 < pY O) (hsec : p 1 = secY O) (hboth : BothPivot O)
    (hsel : DodgeSel p O)
    (htgt : tgt r (t + 1) i = flipX σ (upDest' p O (sgn (p 0 - cx O)) 3))
    (hgap : 5 < pY O - secY O)
    (hready : ∀ j, j ≠ i → ∀ q ∈ res r (t + 1) j, (flipX σ q) 1 < pY O →
        (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
            (upDest' p O (sgn (p 0 - cx O)) 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
          6 < dist (flipX σ q) p ∨
          sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) < -2 ∨
          (sgn (p 0 - cx O) * ((flipX σ q) 0 - p 0) ≤ -2 ∧
            0 < sgn (p 0 - cx O) * (upDest' p O (sgn (p 0 - cx O)) 3 0 - p 0)) ∨
          ∀ z ∈ segment ℝ p (upDest' p O (sgn (p 0 - cx O)) 3), 2 < dist z (flipX σ q)) :
    ∀ j, j ≠ i → SepAt r (t + 1) i j := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs : sgn (p 0 - cx O) = 1 ∨ sgn (p 0 - cx O) = -1 := od_sgn _ hsel.1
  have hs2 : sgn (p 0 - cx O) * sgn (p 0 - cx O) = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨hw1, hw0, hw4⟩ := od_up p O _ hs
  have htgt0 : tgt r t i = r.posAt t i := by unfold tgt; rw [hidle]
  have hpos1 : r.posAt (t + 1) i = r.posAt t i := by
    have h := si_pos_mem r t i
    unfold res at h
    rw [htgt0, segment_same] at h
    exact h
  intro j hji
  have hnlj : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    rintro ⟨h1, -⟩
    rw [hev] at h1
    cases h1
    exact hji rfl
  obtain ⟨hsub, hback⟩ := si_res_step r t j hnlj
  have hsep := hinv t le_rfl i j (Ne.symm hji)
  intro z hz q hq
  have hq' := hsub hq
  have hd := hsep (r.posAt t i) (by unfold res; rw [htgt0]; exact left_mem_segment ℝ _ _) q hq'
  unfold res at hz
  rw [hpos1, htgt] at hz
  obtain ⟨a', b, ha, hb, hab, rfl⟩ := hz
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · subst hb0
    obtain rfl : a' = 1 := by linarith
    simp only [one_smul, zero_smul, add_zero]
    obtain ⟨h2, hor⟩ := hd
    refine ⟨h2, ?_⟩
    rcases hor with ⟨-, hqj⟩ | hlt
    · left
      refine ⟨hpos1.symm, ?_⟩
      rw [hback (by rw [← hqj]; exact hq)]
      exact hqj
    · right
      exact hlt
  · obtain rfl : a' = 1 - b := by linarith
    suffices hf : 4 < dist (flipX σ ((1 - b) • r.posAt t i + b • flipX σ
        (upDest' p O (sgn (p 0 - cx O)) 3))) (flipX σ q) ^ 2 by
      rw [od_dflip2 hσ2] at hf
      have h2 : 2 < dist ((1 - b) • r.posAt t i + b • flipX σ
          (upDest' p O (sgn (p 0 - cx O)) 3)) q := by
        nlinarith [dist_nonneg (x := (1 - b) • r.posAt t i + b • flipX σ
          (upDest' p O (sgn (p 0 - cx O)) 3)) (y := q)]
      exact ⟨h2.le, Or.inr h2⟩
    rw [od_flip_comb, ← hp, Bridge.fb_flip_flip hσ]
    have hR := hready j hji q hq
    set w := upDest' p O (sgn (p 0 - cx O)) 3 with hw
    set s := sgn (p 0 - cx O) with hs_def
    set qf := flipX σ q with hqf
    clear_value w s qf
    have hZ0 : ((1 - b) • p + b • w) 0 = p 0 + b * (w 0 - p 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hZ1 : ((1 - b) • p + b • w) 1 = p 1 + b * (w 1 - p 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hD : dist ((1 - b) • p + b • w) qf ^ 2 =
        (p 0 + b * (w 0 - p 0) - qf 0) ^ 2 + (p 1 + b * (w 1 - p 1) - qf 1) ^ 2 := by
      rw [od_dsq, hZ0, hZ1]
    have hPq : 4 ≤ (p 0 - qf 0) ^ 2 + (p 1 - qf 1) ^ 2 := by
      have h1 : dist p qf ^ 2 = dist (r.posAt t i) q ^ 2 := by
        rw [hp, hqf, od_dflip2 hσ2]
      rw [od_dsq] at h1
      rw [h1]
      nlinarith [hd.1]
    have hb1 : b ≤ 1 := by linarith
    rw [hD]
    by_cases hhi : pY O ≤ qf 1
    · have e : 2 < qf 1 - (p 1 + b * (w 1 - p 1)) := by
        rw [hw1]
        have e3 : b * (p 1 + 3 - p 1) = 3 * b := by ring
        rw [e3]
        linarith
      have e4 : 4 < (p 1 + b * (w 1 - p 1) - qf 1) ^ 2 := by
        have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) e
        have h6 : (p 1 + b * (w 1 - p 1) - qf 1) ^ 2 =
            (qf 1 - (p 1 + b * (w 1 - p 1))) * (qf 1 - (p 1 + b * (w 1 - p 1))) := by ring
        rw [h6]; linarith
      linarith [sq_nonneg (p 0 + b * (w 0 - p 0) - qf 0)]
    · rcases hR (not_le.1 hhi) with h1 | h1 | h1 | ⟨h1, h1'⟩ | h1
      · have e : (p 0 + b * (w 0 - p 0) - qf 0) ^ 2 + (p 1 + b * (w 1 - p 1) - qf 1) ^ 2 =
            ((p 0 - qf 0) ^ 2 + (p 1 - qf 1) ^ 2) -
              2 * b * ((w 0 - p 0) * (qf 0 - p 0) + (w 1 - p 1) * (qf 1 - p 1)) +
              b ^ 2 * ((w 0 - p 0) ^ 2 + (w 1 - p 1) ^ 2) := by ring
        rw [e, hw1]
        have hb2 : 0 < b ^ 2 := by positivity
        have e9 : (p 1 + 3 - p 1) ^ 2 = 9 := by ring
        rw [e9]
        have h3 : 0 < b ^ 2 * ((w 0 - p 0) ^ 2 + 9) :=
          mul_pos hb2 (by linarith [sq_nonneg (w 0 - p 0)])
        have h4 := mul_nonneg hbpos.le (neg_nonneg.2 h1)
        rw [hw1] at h4
        linarith
      · have hfar : 36 < (qf 0 - p 0) ^ 2 + (qf 1 - p 1) ^ 2 := by
          rw [← od_dsq, sq]
          have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 6) h1
          linarith
        have hnear : dist ((1 - b) • p + b • w) p ^ 2 ≤ 13 := by
          rw [od_dsq, hZ0, hZ1, hw1]
          have e : (p 0 + b * (w 0 - p 0) - p 0) ^ 2 + (p 1 + b * (p 1 + 3 - p 1) - p 1) ^ 2
              = b ^ 2 * ((w 0 - p 0) ^ 2 + 9) := by ring
          rw [e]
          have hb2 : b ^ 2 ≤ 1 := pow_le_one₀ hb hb1
          calc b ^ 2 * ((w 0 - p 0) ^ 2 + 9) ≤ 1 * (4 + 9) :=
                mul_le_mul hb2 (by linarith) (by positivity) (by norm_num)
            _ = 13 := by norm_num
        have hn4 : dist ((1 - b) • p + b • w) p < 4 := by
          by_contra hc
          push Not at hc
          have h5 := mul_self_le_mul_self (by norm_num) hc
          rw [sq] at hnear
          linarith
        have hq6 : 6 < dist qf p := h1
        have htri := dist_triangle qf ((1 - b) • p + b • w) p
        have h2 : 2 < dist ((1 - b) • p + b • w) qf := by
          linarith [dist_comm qf ((1 - b) • p + b • w)]
        rw [← hD, sq]
        have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) h2
        linarith
      · have e : 2 < s * (p 0 + b * (w 0 - p 0) - qf 0) := by
          have : s * (p 0 + b * (w 0 - p 0) - qf 0) = b * (s * (w 0 - p 0)) - s * (qf 0 - p 0) := by
            ring
          rw [this]
          linarith [mul_nonneg hbpos.le hw0]
        have e2 : (s * (p 0 + b * (w 0 - p 0) - qf 0)) ^ 2 = (p 0 + b * (w 0 - p 0) - qf 0) ^ 2 := by
          linear_combination ((p 0 + b * (w 0 - p 0) - qf 0) ^ 2) * hs2
        have e4 : 4 < (s * (p 0 + b * (w 0 - p 0) - qf 0)) ^ 2 := by
          rw [sq]
          have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) e
          linarith
        linarith [sq_nonneg (p 1 + b * (w 1 - p 1) - qf 1)]
      · have e : 2 < s * (p 0 + b * (w 0 - p 0) - qf 0) := by
          have : s * (p 0 + b * (w 0 - p 0) - qf 0) = b * (s * (w 0 - p 0)) - s * (qf 0 - p 0) := by
            ring
          rw [this]
          linarith [mul_pos hbpos h1']
        have e2 : (s * (p 0 + b * (w 0 - p 0) - qf 0)) ^ 2 = (p 0 + b * (w 0 - p 0) - qf 0) ^ 2 := by
          linear_combination ((p 0 + b * (w 0 - p 0) - qf 0) ^ 2) * hs2
        have e4 : 4 < (s * (p 0 + b * (w 0 - p 0) - qf 0)) ^ 2 := by
          rw [sq]
          have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) e
          linarith
        linarith [sq_nonneg (p 1 + b * (w 1 - p 1) - qf 1)]
      · have h2 := h1 ((1 - b) • p + b • w) ⟨1 - b, b, by linarith, hbpos.le, by ring, rfl⟩
        rw [← hD]
        nlinarith


/-- **No `vDest` branch after the first ready time**: an `off`/`mid` robot below the pivot line
sees a robot above it (`above_avoiding`, the two pivots on `L_p` at least `14` apart). -/
theorem vdest_excl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t : ℕ) (i : Fin k) (hinv : Inv r t) (hpost : PostQ r a b t)
    (hcol : colAt r t i = cOff ∨ colAt r t i = cMid) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (h3 : aboveS (flipX σ (r.posAt t i))
      ((gviewF (r.state t).seen i).image (fun x => (flipX σ x.1, x.2))) = ∅) : False := by
  classical
  obtain ⟨x, y, t0, _, ht, _, hw⟩ := hpost
  obtain ⟨_, hp, _, hd, _⟩ := (hw t ht le_rfl).2
  have hx := hp.2.2.1
  have hy := hp.2.2.2.1
  have gap := hp.2.2.2.2.2.1
  have low : r.posAt t i 1 + 5 < lpY r x t0 := by
    rcases hd.1 i hcol with h | h
    · linarith
    · exact h.1
  have sep := sep_of_inv r t hinv
  obtain ⟨e, hei, _, hu, hs⟩ := PhaseCertNoEntryPostMark.above_avoiding _ sep i x y
    (hx.symm ▸ low) (hy.trans hx.symm) gap
  have hv : (r.posAt t e, colAt r t e) ∈ viewAt r t i :=
    (Bridge.fb_mem_gviewF _ i _).2 ⟨e, Or.inr ⟨hei, hs⟩, rfl⟩
  have ha : (r.posAt t e, colAt r t e) ∈ aboveS (r.posAt t i) (viewAt r t i) := by
    simp only [aboveS, oth, Finset.mem_filter]
    refine ⟨⟨hv, ?_⟩, hu⟩
    intro he
    rw [he] at hu
    exact lt_irrefl _ hu
  rw [EntryRule.er_above hσ] at h3
  have h3' : aboveS (r.posAt t i) (viewAt r t i) = ∅ := Finset.image_eq_empty.1 h3
  rw [h3'] at ha
  simp at ha

/-- **No second-pivot (branch-4) move after the first ready time** (the argument of
`PhaseCertNoEntryPostB4.post_b4`, which only uses `PostQ` and `Inv` at the *Look*). -/
theorem b4_excl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (m : ℕ) (l : Fin k) (hinv : Inv r m) (hpost : PostQ r a b m)
    (hoff : colAt r m l = cOff)
    (mark : EntryRule.Branch4 (r.posAt m l) (viewAt r m l)) : False := by
  classical
  obtain ⟨x,y,t,_,ht,_,hw⟩ := hpost
  obtain ⟨_,hp,hr,hd,_⟩ := (hw m ht le_rfl).2
  have hx := hp.2.2.1
  have hy := hp.2.2.2.1
  have gap := hp.2.2.2.2.2.1
  have low : r.posAt m l 1 + 5 < lpY r x t := by
    rcases hd.1 l (.inl hoff) with h | h
    · linarith
    · exact h.1
  have sep := sep_of_inv r m hinv
  have seen (j i : Fin k) (hj : r.posAt m j 1 = lpY r x t)
      (hi : r.posAt m i 1 = lpY r x t) (hij : 14 ≤ |r.posAt m j 0 - r.posAt m i 0|) :
      ∃ e, e ≠ i ∧ (e = x ∨ e = y) ∧ (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
    obtain ⟨e,hel,hei,hu,hs⟩ := PhaseCertNoEntryPostMark.above_avoiding _ sep l j i (hj.symm ▸ low) (hi.trans hj.symm) hij
    have hv : (r.posAt m e, colAt r m e) ∈ viewAt r m l :=
      (Bridge.fb_mem_gviewF _ l _).2 ⟨e, Or.inr ⟨hel, hs⟩, rfl⟩
    have ha : (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
      simp only [aboveS, oth, Finset.mem_filter]
      refine ⟨⟨hv, ?_⟩, hu⟩
      intro he
      rw [he] at hu
      exact lt_irrefl _ hu
    refine ⟨e, hei, ?_, ha⟩
    have hm : colAt r m e = cPivot := mark.2.1 _ ha
    by_contra! hn
    have hrest := hr.1 e hn.1 hn.2
    rw [hm] at hrest
    exact absurd hrest (by decide)
  have vx : (r.posAt m x, colAt r m x) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
    obtain ⟨e,ne,h,hv⟩ := seen x y hx hy gap
    exact (h.resolve_right ne) ▸ hv
  have vy : (r.posAt m y, colAt r m y) ∈ aboveS (r.posAt m l) (viewAt r m l) := by
    obtain ⟨e,ne,h,hv⟩ := seen y x hy hx (by rw [abs_sub_comm]; exact gap)
    exact (h.resolve_left ne) ▸ hv
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp mark.1
  rw [hz,Finset.mem_singleton] at vx vy
  have he := congrArg (fun w : P × Col => w.1 0) (vx.trans vy.symm)
  change r.posAt m x 0 = r.posAt m y 0 at he
  rw [he,sub_self,abs_zero] at gap
  linarith

/-- **Align-*Look* clause after the first ready time**, case-free: (g) is
`PhaseCertArrLook.look_gap`; (h) is `PhaseCertArrLook.al_main` on the window at the *Look*. -/
theorem align_clause (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (i : Fin k)
    (hinvP : ∀ s ≤ t, Inv r s) (hent : Entrants r {a, b} t)
    (hpost : PostQ r a b t)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked adv cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t i))
    (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t i = cOff ∨ colAt r t i = cMid)
    (htwo : TwoPiv O ∧ p 1 < pY O) (hsec : p 1 = secY O) (hnboth : ¬ BothPivot O)
    (hsel : AlignSel p O)
    (htgt : tgt r (t + 1) i = flipX σ (upDest p O (alignSide p O) 3)) :
    5 < pY O - secY O ∧
      ∀ j, j ≠ i → ∀ q ∈ res r (t + 1) j, (flipX σ q) 1 < pY O →
        (upDest p O (alignSide p O) 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
            (upDest p O (alignSide p O) 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
          6 < dist (flipX σ q) p := by
  have hpost' := hpost
  obtain ⟨x, y, t₀, hxy, ht0t, ⟨_, hW⟩, hA⟩ := hpost'
  have hcf_seen : cf = (r.state t).seen := look_snap r t i hev hidle adv cf hph
  have hent_xy : Entrants r {x, y} t := by rw [hxy]; exact hent
  have harr := (hA t ht0t le_rfl).2
  have hg := PhaseCertArrLook.look_gap r x y t₀ t harr hent_xy i σ hcol
    (by rw [← hcf_seen, ← hO]; exact htwo.1) (by rw [← hcf_seen, ← hO, ← hp]; exact hsec)
  rw [← hcf_seen, ← hO] at hg
  refine ⟨hg, ?_⟩
  -- (h) is `PhaseCertArrLook.al_main` on the window at `t`: a *Look* keeps every colour, so the
  -- entrant clause and `DodgePart` (8) pass from `t` to `t + 1`.
  intro j hj q hq hqY
  have hcfv := look_snap r t i hev hidle adv cf hph
  have hOv : O = flipO σ (viewAt r t i) := by rw [hO, hcfv]; rfl
  subst hOv hp
  have hcolk : ∀ l, colAt r (t + 1) l = colAt r t l := fun l =>
    col_keep r t l (by rw [hev]; intro h; cases h)
  have hentS : Entrants r {x, y} (t + 1) := by
    intro s hs l hl
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      rw [hcolk]; exact hent_xy t le_rfl l hl
    · exact hent_xy s h l hl
  have W : PhaseCertArrLook.AlW inst r d x y t₀ t := by
    refine PhaseCertArrLook.al_mk hadm hA hW hentS (fun s h0 hs hex => ?_) hinvP
    rcases Nat.lt_or_ge t s with h | h
    · obtain rfl : s = t + 1 := by omega
      obtain ⟨l, hl⟩ := hex
      rw [hcolk] at hl
      obtain ⟨-, -, -, -, hD, -⟩ := hA t ht0t le_rfl
      have h2 := hD.2.2.2.2.2.2.2 ⟨l, hl⟩
      unfold PhaseCertArrLook.AlPF at h2 ⊢
      rw [hcolk, hcolk]
      exact h2
    · obtain ⟨-, -, -, -, hD, -⟩ := hA s h0 h
      exact hD.2.2.2.2.2.2.2 hex
  exact PhaseCertArrLook.al_main W ht0t i hev hσ hcol htwo.1 htwo.2 hsec hnboth hsel j hj
    q hq hqY

/-- The proof of `post_look_off`, with the looking robot named `i`. -/
theorem post_look_off_aux
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (i : Fin k)
    (hinv : ∀ s ≤ t, Inv r s) (hent : Entrants r {a, b} t) (hpost : PostQ r a b t)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (hcol : (colAt r t i = cOff ∨ colAt r t i = cMid)) :
    ∀ j, j ≠ i → SepAt r (t + 1) i j := by
  intro j hj
  have hjl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    intro h
    have h1 := h.1
    rw [hev] at h1
    cases h1
    exact hj rfl
  rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
    ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · have hpos : r.posAt (t + 1) i = r.posAt t i := (si_tgt_congr r t i hc hp).1
    have htgt : tgt r (t + 1) i = r.posAt t i := by
      have h2 : tgt r (t + 1) i = r.posAt (t + 1) i := by
        unfold tgt
        rw [hp, hidle]
      rw [h2, hpos]
    exact sep_stay r t i j hjl hpos htgt (hinv t le_rfl i j (Ne.symm hj))
  · have hpos : r.posAt (t + 1) i = r.posAt t i := by
      show ((r.state (t + 1)).conf i).1.1 = ((r.state t).conf i).1.1
      rw [hc]
    have hcl : colAt r (t + 1) i = colAt r t i := by
      show ((r.state (t + 1)).conf i).1.2 = ((r.state t).conf i).1.2
      rw [hc]
    obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) i _ _ hp
    rw [hp1, hc1, hpos, hcl] at htg
    have htg' : tgt r (t + 1) i = flipX σ (bRule (flipX σ (r.posAt t i)) (colAt r t i)
        ((gviewF (r.state t).seen i).image (fun x => (flipX σ x.1, x.2)))).2 := htg
    rcases off_rule_cases (flipX σ (r.posAt t i)) (colAt r t i)
        ((gviewF (r.state t).seen i).image (fun x => (flipX σ x.1, x.2))) hcol with
      hs | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩ |
        ⟨h1, h2, h3, h4, h5⟩
    · have htgt : tgt r (t + 1) i = r.posAt t i := by
        rw [htg', hs, Bridge.fb_flip_flip hσ]
      exact sep_stay r t i j hjl hpos htgt (hinv t le_rfl i j (Ne.symm hj))
    · exact (vdest_excl r a b t i (hinv t le_rfl) hpost hcol σ hσ h3).elim
    · have hb := EntryRule.er_branch4 hσ _ _ h5
      exact (b4_excl r a b t i (hinv t le_rfl) hpost h2 hb).elim
    · obtain ⟨hgap, hready⟩ := dodge_clause k inst hk hinj hfat r d hadm a b t i hinv hent hpost
        hev hidle _ _ hp σ hσ _ _ rfl rfl hcol h1 h2 h3 h4 (by rw [htg', h5])
      exact dodge_sep k inst hk hinj hfat r d hadm t i hinv hev hidle _ _ hp σ hσ _ _ rfl rfl
        hcol h1 h2 h3 h4 (by rw [htg', h5]) hgap hready j hj
    · obtain ⟨hgap, hahead⟩ := align_clause k inst hk hinj hfat r d hadm a b t i hinv hent hpost
        hev hidle _ _ hp σ hσ _ _ rfl rfl hcol h1 h2 h3 h4 (by rw [htg', h5])
      exact SafetyOffAlign.look_off_align k inst hk hinj hfat r d hadm t i hinv hev hidle _ _
        hp σ hσ _ _ rfl rfl hcol h1 h2 h3 h4 (by rw [htg', h5]) hgap hahead j hj
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

/-- post-ready Look of an `off`/`mid` robot (stay, `vDest`, second-pivot, dodge-selection and align-selection branches of `offRule`), case-free. -/
theorem post_look_off
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t : ℕ) (j : Fin k)
    (hinv : ∀ s ≤ t, Inv r s) (hent : Entrants r {a, b} t) (hpost : PostQ r a b t)
    (hev : r.ev t = .look j) (hidle : (r.state t).phase j = .idle)
    (hcol : (colAt r t j = cOff ∨ colAt r t j = cMid)) :
    ∀ l, l ≠ j → SepAt r (t + 1) j l := by
  exact post_look_off_aux k inst hk hinj hfat r d hadm a b t j hinv hent hpost hev hidle hcol

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertPostLookOff
