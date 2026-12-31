module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyInv
public import MobilityMatters.Survey.MutualVisibility.Shared.DgAngle
public import MobilityMatters.Survey.MutualVisibility.Shared.DAlignsidePm1

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): look_off_align

Piece of hub task #3422 (`SafetyOff.look_off`, move class `off`/`mid`).  **To prove** `look_off_align`:
on an admitted run from a legal start, while the reservation invariant `SafetyInv.Inv` holds up
to `t`, an idle `off`/`mid` robot `i` looks at `t` and its new target is, read in the flipped frame
(`p = flipX σ` of its position, `O` the flipped global view `gviewF cf i` of its snapshot `cf`), the
interRule alignment (not both pivots `pivot`, robot on the secondary line `L_s` below `L_p`, `AlignSel`, no seen `moving` colour, a `free` pivot): move `upDest p O (alignSide p O) 3`.  Then its new reservation is separated under `.touchAtRest` from every other
robot's (`SepAt r (t + 1) i j`; contact at arrival is a collision in the model, fidelity item (a)
of hub task #924: check the source's ≥ 1 unit clearance, §3.7 pp. 92-93).  The snapshot `cf` is the
configuration at `t` (`SafetyInv.si_cases`: `a = r.adv t`, `cf = (r.state t).seen`).
`AlignSel` selects one robot (nearest to `g` on its side, `NoMoving`).
Restubbed by the coordinator 12 Dec 2026 08:5x (#3465 finding, ruling 06:4x; witness
`ownscratch/lane2/Gap3465.lean` `align_hits_pivot`: gap `L_p - L_s = 4`, target at distance 1 from
the pivot): two reachable-state facts are now hypotheses, delivered by
`SafetyOffAlignReady.off_align_ready` (owed by the `ArrInv` invariant of #3416):
(g) `hgap`: `5 < pY O - secY O` (the segment, whose top is `secY O + 3`, stays more than `2` below
`L_p`);
(h) `hahead`: every point `q` of every other robot's reservation at `t + 1` (flipped) below `L_p`
is not ahead of the move, `⟨upDest p O (alignSide p O) 3 - p, q - p⟩ ≤ 0`, or is more than `6`
from `p` (the move is at most `3 / cos (π/8) < 4` long).
With (g) and (h) the proof is the direction argument plus the vertical gap (finding note of
12 Dec 05:53).  The program is the one after deviation (x) (`upDest` leans `15°` when `awayLowS` is
empty).  A false statement is a finding (Lean counterexample, post, give_up blocked).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4, Lemma 3.8 | `look_off_align` | PROVED |

Status (hub task #3465, lane 5, 12 Dec 2026, program after deviations (ix), (x)): `look_off_align`
PROVED (CONDITIONAL: the stub's hypotheses `hgap`, `hahead`, delivered by the open piece #3619).
Geometry: `oa_up` (the move rises by exactly `3` and moves at most `2` sideways, `upAngle ∈ [0, π/8]`
by `oa_angle`); for `z = p + b (w - p)`, `b > 0`: a point above `L_p` is more than `2` above `z`
(`hgap`); a point behind the move gives `|z - q|² ≥ |p - q|² + 9 b² > 4`; a point more than `6` from
`p` is more than `2` from `z` (`|z - p| < 4`).  At `z = p` the disjunct of `Inv r t` carries over
(`si_res_step`).  Fidelity item (a): every point of the move other than `p` is strictly more than `2`
from every other reservation.  Helpers `oa_*` (copied from `SafetyOffDodge`, not imported): PROVED.
Imports: `SafetyInv` and helper lemmas of `MutualVisibility/Shared`.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyOffAlign

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv

/-- The squared distance in coordinates. -/
theorem oa_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem oa_v0 (x y : ℝ) : (!₂[x, y] : P) 0 = x := by simp

theorem oa_v1 (x y : ℝ) : (!₂[x, y] : P) 1 = y := by simp

theorem oa_f0 (σ : ℝ) (x : P) : (flipX σ x) 0 = σ * x 0 := by simp [flipX]

theorem oa_f1 (σ : ℝ) (x : P) : (flipX σ x) 1 = x 1 := by simp [flipX]

/-- `flipX σ` is linear. -/
theorem oa_flip_comb (σ a b : ℝ) (x y : P) :
    flipX σ (a • x + b • y) = a • flipX σ x + b • flipX σ y := by
  ext m
  fin_cases m
  · simp [flipX] <;> ring
  · simp [flipX]

/-- `flipX σ` (`σ = ±1`) keeps distances. -/
theorem oa_dflip2 {σ : ℝ} (hσ2 : σ * σ = 1) (x y : P) :
    dist (flipX σ x) (flipX σ y) ^ 2 = dist x y ^ 2 := by
  rw [oa_dsq, oa_dsq, oa_f0, oa_f0, oa_f1, oa_f1]
  linear_combination ((x 0 - y 0) ^ 2) * hσ2

theorem oa_sgn (a : ℝ) (h : sgn a ≠ 0) : sgn a = 1 ∨ sgn a = -1 := by
  unfold sgn at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- The angle of an upward move lies in `[0, π/8]`. -/
theorem oa_angle (p : P) (O : Finset (P × Col)) (κ : ℝ) :
    0 ≤ upAngle p O κ ∧ upAngle p O κ ≤ Real.pi / 8 := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.DgAngle.upAngle_mem_Icc p O κ

/-- **Shape of the upward move by `3`**: it rises by exactly `3`, does not go towards the side
`-t`, and moves at most `2` horizontally. -/
theorem oa_up (p : P) (O : Finset (P × Col)) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    upDest p O t 3 1 = p 1 + 3 ∧ 0 ≤ t * (upDest p O t 3 0 - p 0) ∧
      (upDest p O t 3 0 - p 0) ^ 2 ≤ 4 := by
  have ht2 : t * t = 1 := by rcases ht with h | h <;> rw [h] <;> norm_num
  obtain ⟨hα0, hα1⟩ := oa_angle p O (-t)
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
  · rw [oa_v0, oa_v1]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hc.ne']
    · have e : t * (p 0 + t * (3 / Real.cos (upAngle p O (-t))) * Real.sin (upAngle p O (-t)) - p 0)
          = (t * t) * (3 / Real.cos (upAngle p O (-t)) * Real.sin (upAngle p O (-t))) := by ring
      rw [e, ht2, one_mul]
      exact mul_nonneg (div_nonneg (by norm_num) hc.le) hsn
    · have e : (p 0 + t * (3 / Real.cos (upAngle p O (-t))) * Real.sin (upAngle p O (-t)) - p 0) ^ 2
          = (t * t) * ((3 * Real.sin (upAngle p O (-t))) ^ 2 / Real.cos (upAngle p O (-t)) ^ 2) := by
        ring
      rw [e, ht2, one_mul, div_le_iff₀ (by positivity)]
      nlinarith
  · rw [oa_v0, oa_v1]
    refine ⟨rfl, by simp, by simp⟩

/-- The side of an alignment move is `±1`. -/
theorem oa_side (p : P) (O : Finset (P × Col)) : alignSide p O = 1 ∨ alignSide p O = -1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.DAlignsidePm1.alignSide_pm1 p O

/-- **look_off_align** (see the module docstring). -/
theorem look_off_align (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k) (hinv : ∀ s ≤ t, Inv r s)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (a : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked a cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t i))
    (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t i = cOff ∨ colAt r t i = cMid)
    (htwo : TwoPiv O ∧ p 1 < pY O) (hsec : p 1 = secY O) (hnboth : ¬ BothPivot O)
    (hsel : AlignSel p O)
    (htgt : tgt r (t + 1) i = flipX σ (upDest p O (alignSide p O) 3))
    (hgap : 5 < pY O - secY O)
    (hahead : ∀ j, j ≠ i → ∀ q ∈ res r (t + 1) j, (flipX σ q) 1 < pY O →
      (upDest p O (alignSide p O) 3 0 - p 0) * ((flipX σ q) 0 - p 0) +
          (upDest p O (alignSide p O) 3 1 - p 1) * ((flipX σ q) 1 - p 1) ≤ 0 ∨
        6 < dist (flipX σ q) p) :
    ∀ j, j ≠ i → SepAt r (t + 1) i j := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs : alignSide p O = 1 ∨ alignSide p O = -1 := oa_side p O
  have hs2 : alignSide p O * alignSide p O = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨hw1, hw0, hw4⟩ := oa_up p O _ hs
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
        (upDest p O (alignSide p O) 3))) (flipX σ q) ^ 2 by
      rw [oa_dflip2 hσ2] at hf
      have h2 : 2 < dist ((1 - b) • r.posAt t i + b • flipX σ
          (upDest p O (alignSide p O) 3)) q := by
        nlinarith [dist_nonneg (x := (1 - b) • r.posAt t i + b • flipX σ
          (upDest p O (alignSide p O) 3)) (y := q)]
      exact ⟨h2.le, Or.inr h2⟩
    rw [oa_flip_comb, ← hp, Bridge.fb_flip_flip hσ]
    have hR := hahead j hji q hq
    set w := upDest p O (alignSide p O) 3 with hw
    set s := alignSide p O with hs_def
    set qf := flipX σ q with hqf
    clear_value w s qf
    have hZ0 : ((1 - b) • p + b • w) 0 = p 0 + b * (w 0 - p 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hZ1 : ((1 - b) • p + b • w) 1 = p 1 + b * (w 1 - p 1) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hD : dist ((1 - b) • p + b • w) qf ^ 2 =
        (p 0 + b * (w 0 - p 0) - qf 0) ^ 2 + (p 1 + b * (w 1 - p 1) - qf 1) ^ 2 := by
      rw [oa_dsq, hZ0, hZ1]
    have hPq : 4 ≤ (p 0 - qf 0) ^ 2 + (p 1 - qf 1) ^ 2 := by
      have h1 : dist p qf ^ 2 = dist (r.posAt t i) q ^ 2 := by
        rw [hp, hqf, oa_dflip2 hσ2]
      rw [oa_dsq] at h1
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
    · rcases hR (not_le.1 hhi) with h1 | h1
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
          rw [← oa_dsq, sq]
          have h5 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 6) h1
          linarith
        have hnear : dist ((1 - b) • p + b • w) p ^ 2 ≤ 13 := by
          rw [oa_dsq, hZ0, hZ1, hw1]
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

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyOffAlign
