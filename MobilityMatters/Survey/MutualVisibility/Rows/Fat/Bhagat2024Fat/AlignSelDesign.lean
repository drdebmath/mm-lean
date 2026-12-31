module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceHBlockDesign
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceMvSeesDesign
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.UpAngleFeas

/-!
# Selection for the alignment process: liveness of `Program.AlignSel` (#924; design #6304, migration #6387)

Source: [Bhagat2024Fat] §3.4 (robot selection, alignment process), §3.7 (Lemmas 3.6-3.9), program
`Program.bhagatProg`, deviations (viii), (xiii) and (xv). Until 23 Dec 2026 `AlignSel` asked
`¬ HBlock O 1 ∧ ¬ HBlock O (-1)`. The stub of #3599 was then false on a run with 1029 robots (numerical): the
robot to select sees a robot on a half window, does not see that the arc of that side is full, and stays
for ever. `AlignSel` now has instead (#6387)

* (R1) `¬ HBlock O (alignSide p O)`: only the half window of the target side blocks;
* (R2) `p` is not in the half window of its own side while its view has free space there.

All theorems here are about runs of the program with this rule.

| source / target | Lean name | status |
| --- | --- | --- |
| `UpAngleFeas.align_dodge_no_pair` (removed) as a statement about views | `no_pair_fails` | REFUTED |
| its replacement | `align_dodge_apart` | PROVED |
| sight: the robot in the window sees the top of its arc | `own_sees`, `own_top_seen` | PROVED |
| the chosen robot is selected, no premise on full sides | `selR_out` | PROVED |
| some robot is selected | `chosen_ex`, `selR_live`, `selR_live_run` | PROVED |
| `PrefreeSel.SelF`, field `s1`, target side, from the view | `selR_s1_target` | PROVED |
| no `HB` while a pivot is `free`; `s1` from it | `free_noHB`, `s1_of_noHB`, `s1_run` | PROVED |
| [Bhagat2024Fat] Lemmas 3.6-3.7: #3599, form `PlaceHBlockDesign.GoStep` | `goStep` | PROVED, no open premise |
| [Bhagat2024Fat] Lemmas 3.6-3.9: `Place.place_step` for `ReadyW`, `FreeV`, `placedN` | `place_step` | PROVED, no open premise |
| no dead state, cycle, collision, double target | (simulation, below) | NUMERICAL |

`goStep` and `place_step` replace `PlaceHBlockDesign.go_step` and `PlaceMvSeesDesign.place_step`, which assume
`PlaceHBlockDesign.SelSight`; that premise is not proved and is not needed. `ReadyW`, `FreeV`, `placedN` are the
copies of `Arranged.ArrangedReady`, `FreeAt`, `placed` explained in `PlaceHBlockDesign`. The stubs
`PlaceAlignGo.go_step` and `Place.place_step` are not edited here. No survey row is booked.

## The argument

Outside the window (R1) reads the target side only, so a full side that the robot does not see as full no
longer stops it. Inside its own half window the robot sees the top robot of its arc (`own_top_seen`), so
(R2) stops it only if that side has free space, and then `HB` holds. At a quiet time without `HB` a chosen
robot is therefore selected in every frame (`selR_out`), and `PlaceHBlockDesign.go_cert_of` gives seven epochs.

For views alone an aligner and a level dodger can be selected together: `no_pair_fails` has pivots
`(-8, 0)` (`pivot`), `(8, 0)` (`free`) and robots `(9, -9)`, `(-3, -9)`. What holds is `align_dodge_apart`. In a run
the case is excluded by `free_noHB` (`PrefreeWindow.NoHBFree`) before the first aligner and by the records
`PrefreeSel.Bas` after it (`PrefreeWindow.line_clear`).

## Tests of #6304 (NUMERICAL)

Rules in C. "Explorer": from random partly placed configurations, all interleavings of Look, Compute and
Move with stale snapshots, up to a cap that was never reached. "Hiding": the top robot of the full
opposite arc is removed from the view of an outside robot, always or by choice of the adversary.

* One full arc with exact hiding, 400 configurations: the old rule has a dead state in 270, R1+R2 in 0.
* R1+R2, nine explorer runs, about 12.5 million states: no dead state, no cycle, no collision, no two
  robots with the same target, no two aligners on one side.
* R1 alone: 1064 aligning *Looks* with a robot on a half window with free space, so R2 is needed.
* Random ASYNC schedules with moves stopped early: 1123 of 1123 runs finish. Round robin with hiding:
  840 of 840 finish with R1+R2, 88 of 865 are stuck with the old rule.
* The run with 1029 robots: stuck with the old rule; with R1+R2 all 1027 robots are placed (atomic
  activations; seven sight tests within rounding error, counted as hidden).

Not tested: small `n` from every start, and hiding by other configurations.

Import closure over 60 (waived for importers of `PhaseCertificate`, 22 Dec). Axioms: propext,
Classical.choice, Quot.sound.
-/

@[expose] public section

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.AlignSelDesign

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeStep
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeWindow
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceHBlockDesign

/-! ### An aligner and a level dodger -/

/-- **What replaces `align_dodge_no_pair`**: an aligner `p` and a level dodger `y` of its view are on
different sides. The dodger is on the side opposite to the target of `p`, and `p` is at `g` or on its
target side at distance at least the radius from the centre line. -/
theorem align_dodge_apart {p y : P} {O O' : Finset (P × Col)} {cy : Col}
    (hlow : p 1 < pY O) (hsec : p 1 = secY O) (hyO : (y, cy) ∈ O) (hl : y 1 = p 1)
    (hcx : cx O' = cx O) (hrd : rad O' = rad O)
    (hA : AlignSel p O) (hFa : FreeS O (alignSide p O)) (hD : DodgeSel y O')
    (hF : FreeS O (sgn (y 0 - cx O))) :
    sgn (y 0 - cx O) = - alignSide p O ∧ alignSide p O * (y 0 - cx O) < 0 ∧
      (p 0 = cx O ∨ rad O ≤ alignSide p O * (p 0 - cx O)) := by
  obtain ⟨-, -, hR1, hR2, hgeo⟩ := hA
  obtain ⟨h0, hpiv, -⟩ := hD
  obtain ⟨hs, hpos⟩ := UpAngleFeas.sgn_cases h0
  have yO : (y, cy) ∈ onSec O := UpAngleFeas.mem_onSec hlow hsec hyO hl
  rw [UpAngleFeas.pivX_eq O' hs, hrd] at hpiv
  rw [hcx] at hpiv hs hpos
  have ha := al_align_pm p O
  generalize sgn (y 0 - cx O) = s at *
  have hss := sq_sigma hs
  have hyw : s * (y 0 - cx O) < rad O := by nlinarith
  have hmem : (y, cy) ∈ hwin O s := by
    refine Finset.mem_filter.2 ⟨yO, hpos, ?_⟩
    show s * (y 0 - pivX O s) < 0
    rw [UpAngleFeas.pivX_eq O hs]; nlinarith
  have hsa : s = - alignSide p O := by
    rcases al_eq_or hs ha with g | g
    · exact absurd ⟨⟨_, g ▸ hmem⟩, hFa⟩ hR1
    · exact g
  refine ⟨hsa, by rw [hsa] at hpos; linarith, ?_⟩
  rcases hgeo with g | ⟨-, g2, -⟩
  · exact Or.inl g
  by_cases hp0 : p 0 = cx O
  · exact Or.inl hp0
  right
  obtain ⟨hq, hqpos⟩ := UpAngleFeas.sgn_cases (UpAngleFeas.sgn_ne (sub_ne_zero.2 hp0))
  have hout : ∀ e : ℝ, sgn (p 0 - cx O) = e → FreeS O e → rad O ≤ e * (p 0 - cx O) := by
    intro e he hFe
    by_contra! hlt
    apply hR2
    rw [he] at hq ⊢
    refine ⟨?_, hFe⟩
    rw [UpAngleFeas.pivX_eq O hq]
    have := sq_sigma hq
    nlinarith
  rcases al_eq_or hq ha with g | g
  · exact hout _ g hFa
  · exfalso
    have gs : sgn (p 0 - cx O) = s := by rw [g, hsa]
    have h1 := hout s gs hF
    have h2 := g2 _ yO (by rw [gs]; exact hpos)
    rw [gs] at h2
    dsimp only at h2
    linarith

/-! ### Sight of the own arc: geometry -/

/-- The polynomial behind the sight of the top of the own arc. -/
theorem top_poly {h V : ℝ} (h3 : 3 ≤ h) (V0 : 0 ≤ V) (V1 : V ≤ h - 3) :
    (h - V + 1 / 2) * (h ^ 2 + 2 * h + 8) < (h ^ 2 - V ^ 2) * (h + 7) := by
  have a1 : 0 ≤ V * (h - 3 - V) * (h + 7) :=
    mul_nonneg (mul_nonneg V0 (by linarith)) (by linarith)
  have a2 : 0 ≤ h * (h - 3 - V) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3)]

/-- A robot of the own arc below the top is far from the line, waiting robot left of the line. -/
theorem arc_left {D S w h X V : ℝ} (hD0 : 0 < D) (hwX : w < X) (V1 : V + 3 ≤ h) (hS0 : S ≤ 0) :
    D ^ 2 + S ^ 2 < (D * (X - (w - 1)) - (h - V) * S) ^ 2 := by
  have q1 := mul_pos hD0 (sub_pos.2 hwX)
  have q2 : 3 * (-S) ≤ (h - V) * (-S) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e0 : D * (X - (w - 1)) - (h - V) * S = D + D * (X - w) + (h - V) * (-S) := by ring
  have e1 : D + 3 * (-S) < D * (X - (w - 1)) - (h - V) * S := by rw [e0]; linarith
  have e2 : 0 ≤ D * (-S) := mul_nonneg hD0.le (by linarith)
  have e4 := mul_self_lt_mul_self (by linarith : 0 ≤ D + 3 * (-S)) e1
  have e5 : (D + 3 * (-S)) * (D + 3 * (-S)) = D ^ 2 + 6 * (D * (-S)) + 9 * S ^ 2 := by ring
  rw [e5] at e4
  rw [sq (D * (X - (w - 1)) - (h - V) * S)]
  linarith [sq_nonneg S]

/-- The same, waiting robot right of the line. -/
theorem arc_right {R D S w h X V : ℝ} (hR : 7 ≤ R) (hw : 0 < w)
    (hwc : w ^ 2 + h ^ 2 = R ^ 2) (hh : R < h + 4) (hXc : X ^ 2 + V ^ 2 = R ^ 2)
    (V0 : 0 ≤ V) (V1 : V + 3 ≤ h) (hwX : w < X) (hXR : X ≤ R) (_hwR : w < R)
    (hDH : h + 7 < D) (hS0 : 0 < S) (hSM : S < R - w + 1) :
    D ^ 2 + S ^ 2 < (D * (X - (w - 1)) - (h - V) * S) ^ 2 := by
  have h3 : 3 ≤ h := by linarith
  have p1 := top_poly h3 V0 (by linarith : V ≤ h - 3)
  have hP : 0 < R + w := by linarith
  have hW : 0 ≤ h - V + 1 / 2 := by linarith
  have hXw : 0 ≤ X - w := by linarith
  have p2 : (h - V) * (h + V) ≤ (X - w) * (R + w) := by
    have e : (h - V) * (h + V) = (X - w) * (X + w) := by linear_combination hwc - hXc
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hXw
  have p3 : (h - V + 1 / 2) * ((R - w + 1) * (R + w)) ≤ (h - V + 1 / 2) * (h ^ 2 + 2 * h + 8) := by
    refine mul_le_mul_of_nonneg_left ?_ hW
    have e : (R - w + 1) * (R + w) = h ^ 2 + R + w := by linear_combination -hwc
    rw [e]; linarith
  have p4 : (h - V + 1 / 2) * (R - w + 1) < (X - w) * (h + 7) := by
    by_contra! hc
    have c1 := mul_le_mul_of_nonneg_right hc hP.le
    have c2 := mul_le_mul_of_nonneg_right p2 (by linarith : (0 : ℝ) ≤ h + 7)
    have e1 : (h - V) * (h + V) * (h + 7) = (h ^ 2 - V ^ 2) * (h + 7) := by ring
    have e2 : (X - w) * (R + w) * (h + 7) = (X - w) * (h + 7) * (R + w) := by ring
    have e3 : (h - V + 1 / 2) * (R - w + 1) * (R + w) =
      (h - V + 1 / 2) * ((R - w + 1) * (R + w)) := by ring
    rw [e1, e2] at c2
    rw [e3] at c1
    linarith
  have c1 := mul_le_mul_of_nonneg_left hSM.le hW
  have c2 := mul_le_mul_of_nonneg_left hDH.le hXw
  have e0 : D * (X - (w - 1)) - (h - V) * S = D + (X - w) * D - (h - V + 1 / 2) * S + S / 2 := by
    ring
  have p6 : D + S / 2 < D * (X - (w - 1)) - (h - V) * S := by rw [e0]; linarith
  have p7 : 0 ≤ S * (D - S) := mul_nonneg hS0.le (by linarith)
  have e4 := mul_self_lt_mul_self (by linarith : 0 ≤ D + S / 2) p6
  have e5 : (D + S / 2) * (D + S / 2) = D ^ 2 + S ^ 2 + S * (D - S) + S ^ 2 / 4 := by ring
  rw [e5] at e4
  rw [sq (D * (X - (w - 1)) - (h - V) * S)]
  linarith [sq_nonneg S]

/-- A robot of the own arc below the top leaves the segment from the top point of the waiting robot
`(a, b)` to the inner point of the top robot `(w, h)` free. -/
theorem arc_clear {R a b w h X V z0 z1 : ℝ} (hR : 7 ≤ R) (ha1 : a < R)
    (hb : b < -8) (hw : 0 < w) (hwc : w ^ 2 + h ^ 2 = R ^ 2) (hh : R < h + 4)
    (hX : 0 < X) (hXc : X ^ 2 + V ^ 2 = R ^ 2) (V0 : 0 ≤ V) (V1 : V + 3 ≤ h)
    (hz : (z0 - (w - 1)) * (h - b - 1) = (h - z1) * (a - (w - 1))) :
    1 < (z0 - X) ^ 2 + (z1 - V) ^ 2 := by
  have hwX : w < X := by
    refine lt_of_pow_lt_pow_left₀ 2 hX.le ?_
    have := mul_self_lt_mul_self V0 (by linarith : V < h)
    linarith [sq V, sq h]
  have hXR : X ≤ R := by
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    linarith [sq_nonneg V]
  have hN : (h - b - 1) * (X - z0) + (a - (w - 1)) * (V - z1) =
      (h - b - 1) * (X - (w - 1)) - (h - V) * (a - (w - 1)) := by linear_combination -hz
  have hD : h + 7 < h - b - 1 := by linarith
  have ha' : a - (w - 1) < R - w + 1 := by linarith
  generalize h - b - 1 = D at *
  generalize a - (w - 1) = S at *
  have hcs : (D * (X - z0) + S * (V - z1)) ^ 2 ≤ (D ^ 2 + S ^ 2) * ((z0 - X) ^ 2 + (z1 - V) ^ 2) := by
    have e : (D ^ 2 + S ^ 2) * ((z0 - X) ^ 2 + (z1 - V) ^ 2) =
      (D * (X - z0) + S * (V - z1)) ^ 2 + (D * (V - z1) - S * (X - z0)) ^ 2 := by ring
    rw [e]; linarith [sq_nonneg (D * (V - z1) - S * (X - z0))]
  have key : D ^ 2 + S ^ 2 < (D * (X - (w - 1)) - (h - V) * S) ^ 2 := by
    rcases le_or_gt S 0 with hS0 | hS0
    · exact arc_left (by linarith) hwX V1 hS0
    · exact arc_right hR hw hwc hh hXc V0 V1 hwX hXR (by linarith) hD hS0 ha'
  rw [hN] at hcs
  by_contra! hle
  have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ D ^ 2 + S ^ 2)
  linarith

/-- **A robot below its own half circle sees the top robot of that arc**, when no robot is between its
height and `L_p` and no robot is inside the circle. No other hypothesis on the robots at or below its
height is needed: it need not be the nearest one to `g`. -/
theorem own_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b)) (i v : Fin k)
    {C Y R e : ℝ} (hR : 7 ≤ R) (he : e = 1 ∨ e = -1)
    (ha0 : 0 ≤ e * (c i 0 - C)) (ha1 : e * (c i 0 - C) < R) (hb : c i 1 + 8 < Y)
    (hv0 : 0 < e * (c v 0 - C)) (hvc : (c v 0 - C) ^ 2 + (c v 1 - Y) ^ 2 = R ^ 2)
    (hv1 : Y + R < c v 1 + 4) (hv2 : c v 1 + 1 ≤ Y + R)
    (hob : ∀ l, l ≠ i → l ≠ v → c l 1 ≤ c i 1 ∨
      ((c l 0 - C) ^ 2 + (c l 1 - Y) ^ 2 = R ^ 2 ∧ Y ≤ c l 1 ∧ c l 1 + 1 ≤ Y + R ∧
        (0 < e * (c l 0 - C) → c l 1 + 3 ≤ c v 1))) :
    SeesFatBoundary c i v := by
  have hee := sq_sigma he
  have fsq : ∀ u : ℝ, (e * u) ^ 2 = u ^ 2 := fun u => by linear_combination u ^ 2 * hee
  have hs : ∀ (u v : P), (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 1 → dist u v = 1 := by
    intro u v h
    have h1 := pc_dist_sq u v
    rw [h] at h1
    nlinarith [dist_nonneg (x := u) (y := v)]
  have hw1 : 1 < e * (c v 0 - C) := by
    have := fsq (c v 0 - C)
    nlinarith
  refine ⟨!₂[c i 0, c i 1 + 1], Metric.mem_sphere.2 (hs _ _ (by simp)),
    !₂[c v 0 - e, c v 1], Metric.mem_sphere.2 (hs _ _ ?_), ?_⟩
  · show (c v 0 - e - c v 0) ^ 2 + (c v 1 - c v 1) ^ 2 = 1
    linear_combination hee
  intro l hli hlv
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hzl⟩
  have hzl := (pc_unit_sq _ _).1 (Metric.mem_closedBall.1 hzl)
  obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hz
  have z0 : z 0 = c i 0 + τ * (c v 0 - e - c i 0) := hτ 0
  have z1 : z 1 = c i 1 + 1 + τ * (c v 1 - (c i 1 + 1)) := hτ 1
  have ez : e * (z 0 - C) = (1 - τ) * (e * (c i 0 - C)) + τ * (e * (c v 0 - C) - 1) := by
    rw [z0]; linear_combination (-τ) * hee
  rw [← fsq (z 0 - c l 0)] at hzl
  have ed : e * (z 0 - c l 0) = e * (z 0 - C) - e * (c l 0 - C) := by ring
  rcases hob l hli hlv with h | ⟨h1, h2, h3, h4⟩
  · -- at or below the height of `i`
    have hsq := pc_sep_sq (hsep i l (Ne.symm hli))
    have hup : 0 ≤ τ * (c v 1 - (c i 1 + 1)) := mul_nonneg τ0 (by linarith)
    rcases τ0.eq_or_lt with g | g
    · subst g
      rw [fsq, z0, z1] at hzl
      nlinarith
    · have : 0 < τ * (c v 1 - (c i 1 + 1)) := mul_pos g (by linarith)
      nlinarith [sq_nonneg (e * (z 0 - c l 0))]
  rw [← fsq (c l 0 - C)] at h1
  rcases le_or_gt (e * (c l 0 - C)) 0 with g | g
  · -- on the other arc
    have hz0 : 0 ≤ e * (z 0 - C) := by
      rw [ez]
      exact add_nonneg (mul_nonneg (by linarith) ha0) (mul_nonneg τ0 (by linarith))
    have hx : 1 < -(e * (c l 0 - C)) := by nlinarith
    rw [ed] at hzl
    nlinarith [sq_nonneg (z 1 - c l 1)]
  · have := arc_clear (R := R) (a := e * (c i 0 - C)) (b := c i 1 - Y) (w := e * (c v 0 - C))
      (h := c v 1 - Y) (X := e * (c l 0 - C)) (V := c l 1 - Y) (z0 := e * (z 0 - C))
      (z1 := z 1 - Y) hR ha1 (by linarith) hv0 (by rw [fsq]; exact hvc) (by linarith) g h1
      (by linarith) (by linarith [h4 g]) (by rw [ez, z1]; ring)
    rw [ed] at hzl
    have e2 : z 1 - Y - (c l 1 - Y) = z 1 - c l 1 := by ring
    rw [e2] at this
    linarith

/-! ### Sight in a run, and the chosen robot -/

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {T t : ℕ}

/-- **Own sight.** A highest waiting robot strictly inside the half window of side `s`, at least `8`
below `L_p`, sees every `vertex` robot of side `s` that takes the free space of that side. -/
theorem own_top_seen (h : Cert r x y T) (ht : T ≤ t) (hnd : ∀ l, ¬ Dodger r t l) (hX : PF r x y t)
    {i v : Fin k} (htop : ∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t i 1)
    (h8 : r.posAt t i 1 + 8 < lpY r x T) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h0 : 0 < s * (r.posAt t i 0 - cxAt r x y t))
    (h1 : s * (r.posAt t i 0 - cxAt r x y t) < radAt r x y t)
    (hv : colAt r t v = cVertex) (hvs : 0 < s * (r.posAt t v 0 - cxAt r x y t))
    (hvh : lpY r x T + radAt r x y t < r.posAt t v 1 + 4) :
    SeesFatBoundary (r.posAt t) i v := by
  have hA := h.A ht
  have hW := h.W ht
  have hR := r7 hA
  have hcl := cls hA hW hX hnd
  obtain ⟨-, ⟨hpx, hpy, -⟩, ⟨-, -, -, hS⟩, -⟩ := hA.2
  have hwc : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c = cPivot ∨ c = cPrefree ∨ c = cFree := by decide
  have hcirc : ∀ l, colAt r t l = cVertex →
      (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x T) ^ 2 = radAt r x y t ^ 2 := by
    intro l hl
    have g := pc_dist_sq (r.posAt t l) !₂[cxAt r x y t, lpY r x T]
    rw [hS (hwc _ hpx hX.1) (hwc _ hpy hX.2) l hl] at g
    simpa using g.symm
  obtain ⟨-, -, -, -, -, -, -, hVL, -, -, -, -, ⟨-, -, -, -, hVR⟩, hVH⟩ := hW
  have hmem : ∀ l, colAt r t l = cVertex → colAt r t l ∈ ({cVertex, cEmove} : Finset Col) := by
    intro l hl; rw [hl]; decide
  have hmem' : ∀ l, colAt r t l = cVertex → colAt r t l ∈ ({cVertex, cEmove, cMv4} : Finset Col) := by
    intro l hl; rw [hl]; decide
  refine own_sees (r.posAt t) (sep_of_inv r t (h.1 t)) i v hR hs h0.le h1 h8 hvs (hcirc v hv) hvh
    (hVL v (hmem' v hv)).1 fun l _ hlv => ?_
  rcases hcl l with ⟨g, gy⟩ | ⟨g, -⟩ | g
  · right
    refine ⟨?_, gy.ge, by rw [gy]; linarith, fun _ => by rw [gy]; linarith⟩
    rw [gy, sub_self]
    unfold radAt cxAt
    have e := sq_abs (r.posAt t x 0 - r.posAt t y 0)
    rcases g with rfl | rfl <;> nlinarith
  · right
    have hl3 := (hVH.1 l (hmem l g)).1
    have hlR := (hVL l (hmem' l g)).1
    refine ⟨hcirc l g, by linarith, hlR, fun hls => ?_⟩
    have hpp : 0 < (r.posAt t l 0 - cxAt r x y t) * (r.posAt t v 0 - cxAt r x y t) := by
      have := mul_pos hls hvs
      have hee := sq_sigma hs
      have e5 : s * (r.posAt t l 0 - cxAt r x y t) * (s * (r.posAt t v 0 - cxAt r x y t)) =
        (s * s) * ((r.posAt t l 0 - cxAt r x y t) * (r.posAt t v 0 - cxAt r x y t)) := by ring
      rw [e5, hee, one_mul] at this; exact this
    have h3 := hVR.1 l v hlv (hmem l g) (hmem v hv) hpp
    rcases le_abs'.1 h3 with g' | g' <;> linarith
  · exact Or.inl (htop l g)

/-- A robot that never left `off`/`mid` is more than `8` below `L_p`. -/
theorem never_low (h : Cert r x y T) (ht : T ≤ t) {i : Fin k} (hi : Never r T t i) :
    r.posAt t i 1 + 8 < lpY r x T := by
  obtain ⟨hRW, -, hP, -⟩ := h.A ht
  have hom := hi t ht le_rfl
  have hnp : colAt r t i ∉ pivFam := by rcases hom with g | g <;> rw [g] <;> decide
  obtain ⟨-, -, -, -, -, -, -, -, hOS, -⟩ := h.W ht
  rw [hOS i hi]
  exact (hRW.1.2.2.2.2 i (fun g => hnp (by rw [g]; exact hP.1))
    (fun g => hnp (by rw [g]; exact hP.2.1))).2

/-- **The chosen robot is selected**, whatever its frame, at a time without `HB`: no sight hypothesis on
the side opposite to its target. -/
theorem selR_out (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    {i : Fin k} (hC : Chosen r x y t i) (hn : Never r T t i) (hnd : ∀ l, ¬ Dodger r t l)
    (hX : PF r x y t)
    (hnm : ∀ j, (j = i ∨ SeesFatBoundary (r.posAt t) i j) → colAt r t j ∉ movingS)
    (hfs : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e)
    (hNB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T t s)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
      AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) ∧
      FreeS (flipO σ (viewAt r t i)) (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) ∧
      AlC (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).1 := by
  refine sel_out_of h hadm ht hC hnd hX hnm hfs (fun s hs hf j _ hjw hjy hg => ?_)
    (fun s hs g1 g2 => ?_) hσ
  · exact hNB s hs ⟨(fs_free (h.free hadm ht) hs hf).2.2, j, hjw,
      fun w hw => by rw [hjy]; exact hC.top w hw, hg.1, hg.2⟩
  · have hxY : r.posAt t x 1 = lpY r x T := by obtain ⟨-, ⟨-, -, hyx, -⟩, -⟩ := (h.A ht).2; exact hyx
    by_contra hno
    refine hNB s hs ⟨fun v hv hvs => ?_, i, om_wait hC.om, hC.top, g1, g2⟩
    by_contra hlt
    have hvh : lpY r x T + radAt r x y t < r.posAt t v 1 + 4 := not_le.1 hlt
    exact hno ⟨v, own_top_seen h ht hnd hX hC.top (never_low h ht hn) hs g1 g2 hv hvs hvh, hv, hvs,
      by rw [hxY]; exact hvh⟩

/-- **There is a chosen robot** at a quiet time with a `free` pivot and a waiting robot. -/
theorem chosen_ex (hq : Quiet r x y t) (hw : ∃ w, colAt r t w ∈ waitingCol)
    (hfs : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e) : ∃ i, Chosen r x y t i := by
  classical
  obtain ⟨w, hw⟩ := hw
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun m => colAt r t m ∈ waitingCol)) (fun m => r.posAt t m 1) ⟨w, by simp [hw]⟩
  have hmw : colAt r t m ∈ waitingCol := (Finset.mem_filter.1 hm).2
  have htop : ∀ w, colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ r.posAt t m 1 := fun w hw =>
    hmax w (by simp [hw])
  by_cases hg : ∃ i, colAt r t i ∈ waitingCol ∧ r.posAt t i 1 = r.posAt t m 1 ∧
      r.posAt t i 0 = cxAt r x y t
  · obtain ⟨i, h1, h2, h3⟩ := hg
    exact ⟨i, q_wait hq h1, fun w hw => by rw [h2]; exact htop w hw, Or.inl h3⟩
  push Not at hg
  obtain ⟨e, he, hfe⟩ := hfs
  -- the nearest robot of the highest line on a side that holds one
  have near : ∀ s : ℝ, (∃ o, colAt r t o ∈ waitingCol ∧ r.posAt t o 1 = r.posAt t m 1 ∧
      0 < s * (r.posAt t o 0 - cxAt r x y t)) →
      ∃ i, colAt r t i ∈ waitingCol ∧ r.posAt t i 1 = r.posAt t m 1 ∧
        0 < s * (r.posAt t i 0 - cxAt r x y t) ∧
        ∀ o, colAt r t o ∈ waitingCol → r.posAt t o 1 = r.posAt t m 1 →
          0 < s * (r.posAt t o 0 - cxAt r x y t) →
          s * (r.posAt t i 0 - cxAt r x y t) ≤ s * (r.posAt t o 0 - cxAt r x y t) := by
    rintro s ⟨o, o1, o2, o3⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun i => colAt r t i ∈ waitingCol ∧ r.posAt t i 1 = r.posAt t m 1 ∧
        0 < s * (r.posAt t i 0 - cxAt r x y t))) (fun i => s * (r.posAt t i 0 - cxAt r x y t))
      ⟨o, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨o1, o2, o3⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
    exact ⟨i, hi.1, hi.2.1, hi.2.2, fun o a1 a2 a3 => hmin o ⟨a1, a2, a3⟩⟩
  have same : ∀ {s s' u : ℝ}, (s = 1 ∨ s = -1) → (s' = 1 ∨ s' = -1) → 0 < s * u → 0 < s' * u →
      s' = s := by
    intro s s' u hs hs' h1 h2
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; linarith)
  by_cases hs : ∃ o, colAt r t o ∈ waitingCol ∧ r.posAt t o 1 = r.posAt t m 1 ∧
      0 < e * (r.posAt t o 0 - cxAt r x y t)
  · obtain ⟨i, h1, h2, h3, h4⟩ := near e hs
    refine ⟨i, q_wait hq h1, fun w hw => by rw [h2]; exact htop w hw,
      Or.inr ⟨fun o ho hoy => hg o ho (hoy.trans h2), fun s hs hp => ?_⟩⟩
    obtain rfl := same he hs h3 hp
    exact ⟨fun o ho hoy => h4 o ho (hoy.trans h2), Or.inl hfe⟩
  · push Not at hs
    have hne : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
    obtain ⟨i, h1, h2, h3, h4⟩ := near (-e) ⟨m, hmw, rfl, by
      have g1 := hs m hmw rfl
      have g2 : e * (r.posAt t m 0 - cxAt r x y t) ≠ 0 :=
        mul_ne_zero (by rcases he with rfl | rfl <;> norm_num) (sub_ne_zero.2 (hg m hmw rfl))
      have := lt_of_le_of_ne g1 g2
      linarith⟩
    refine ⟨i, q_wait hq h1, fun w hw => by rw [h2]; exact htop w hw,
      Or.inr ⟨fun o ho hoy => hg o ho (hoy.trans h2), fun s hs' hp => ?_⟩⟩
    obtain rfl := same hne hs' h3 hp
    refine ⟨fun o ho hoy => h4 o ho (hoy.trans h2), Or.inr fun o ho hoy => ?_⟩
    rw [neg_neg]
    exact not_lt.2 (hs o ho (hoy.trans h2))

/-- Without `HB` a chosen robot never left `off`/`mid`. -/
theorem chosen_never (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hq : Quiet r x y t) (hNB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T t s) {i : Fin k}
    (hC : Chosen r x y t i) : Never r T t i := by
  by_contra g
  obtain ⟨s, hs, g'⟩ := landed_hb h hadm ht hq (l := i) ⟨hC.om, g⟩
  exact hNB s hs g'

/-- **No dead state of the alignment process**: at a quiet time with a `free` pivot, a
waiting robot and no `HB`, some `off`/`mid` robot is selected in every frame. -/
theorem selR_live (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hq : Quiet r x y t) (hNB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T t s)
    (hw : ∃ w, colAt r t w ∈ waitingCol) (hfs : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e) :
    ∃ i, Om r t i ∧ ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) ∧
      FreeS (flipO σ (viewAt r t i)) (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) ∧
      AlC (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).1 := by
  obtain ⟨i, hC⟩ := chosen_ex hq hw hfs
  have hn := chosen_never h hadm ht hq hNB hC
  obtain ⟨e, he, hfe⟩ := id hfs
  exact ⟨i, hC.om, fun σ hσ => selR_out h hadm ht hC hn (fs_free (h.free hadm ht) he hfe).1 hq.2
    (fun j _ => hq.1 j) hfs hNB hσ⟩

/-! ### Field `s1` of `PrefreeSel.SelF` -/

/-- **Field `s1` of `SelF` for the target side** (seen line mates, from the view alone): no seen robot
of the line is in the half window of the target side. -/
theorem selR_s1_target (hA : ArrInvW r x y T t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hT : TwoPiv (flipO σ (viewAt r t i)))
    (hS : AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)))
    (hF : FreeS (flipO σ (viewAt r t i)) (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))))
    {f : Fin k} (hf : (flipX σ (r.posAt t f), colAt r t f) ∈ onSec (flipO σ (viewAt r t i)))
    {e : ℝ} (he : e = σ * alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) :
    ¬ (0 < e * (r.posAt t f 0 - cxAt r x y t) ∧
      e * (r.posAt t f 0 - cxAt r x y t) < radAt r x y t) := by
  intro hw
  have ha := al_align_pm (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))
  have hep : e = 1 ∨ e = -1 := he ▸ al_pm hσ ha
  have := (hwin_mem hA hE i hσ hT hep f).2 ⟨hf, hw⟩
  rw [he, ← mul_assoc, sq_sigma hσ, one_mul] at this
  exact hS.2.2.1 ⟨⟨_, this⟩, hF⟩

/-- **Field `s1` of `SelF` from "no `HB` on either side"** (`free_noHB`), for every robot `o` of the line, seen or not. -/
theorem s1_of_noHB {i o : Fin k} (hNB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T t s)
    (htop : ∀ u, colAt r t u ∈ waitingCol → r.posAt t u 1 ≤ r.posAt t i 1)
    (ho : colAt r t o ∈ waitingCol) (hy : r.posAt t o 1 = r.posAt t i 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hL : Low r x y T t s) :
    ¬ (0 < s * (r.posAt t o 0 - cxAt r x y t) ∧
      s * (r.posAt t o 0 - cxAt r x y t) < radAt r x y t) :=
  fun g => hNB s hs ⟨hL, o, ho, fun w hw => by rw [hy]; exact htop w hw, g.1, g.2⟩

/-- **No `HB` while a pivot is `free`, in every run** from the ready time on, while every waiting robot has
shown only `off`/`mid` (`PrefreeWindow.NoHBFree` at every time). -/
theorem free_noHB (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) :
    (∃ p, (p = x ∨ p = y) ∧ Trig r t p) → (∀ l, colAt r t l ∈ waitingCol → Never r T t l) →
      ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T t s :=
  (h.win hadm ht).2.2.2.2

/-- **Fields `s0` and `s1` of `SelF`, both sides**, for every waiting robot `o` of the line of the
selected robot `i` (`o = i` allowed), from `free_noHB`. -/
theorem s1_run (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {i o : Fin k}
    (hfs : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e)
    (hN : ∀ l, colAt r t l ∈ waitingCol → Never r T t l)
    (htop : ∀ u, colAt r t u ∈ waitingCol → r.posAt t u 1 ≤ r.posAt t i 1)
    (ho : colAt r t o ∈ waitingCol) (hy : r.posAt t o 1 = r.posAt t i 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hL : Low r x y T t s) :
    ¬ (0 < s * (r.posAt t o 0 - cxAt r x y t) ∧
      s * (r.posAt t o 0 - cxAt r x y t) < radAt r x y t) := by
  obtain ⟨e, -, p, hp, hpc, -⟩ := hfs
  exact s1_of_noHB (free_noHB h hadm ht ⟨p, hp, Or.inl hpc⟩ hN) htop ho hy hs hL

/-- **The sight statement in a run, without the `HB` premise**: at a quiet time with a `free` pivot,
if every waiting robot has shown only `off`/`mid`, some `off`/`mid` robot is selected in every frame. -/
theorem selR_live_run (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    (hq : Quiet r x y t) (hN : ∀ l, colAt r t l ∈ waitingCol → Never r T t l)
    (hw : ∃ w, colAt r t w ∈ waitingCol) (hfs : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ FS r x y t e) :
    ∃ i, Om r t i ∧ ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      AlignSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) ∧
      FreeS (flipO σ (viewAt r t i)) (alignSide (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i))) ∧
      AlC (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).1 := by
  obtain ⟨e, he, p, hp, hpc, hep⟩ := hfs
  exact selR_live h hadm ht hq (free_noHB h hadm ht ⟨p, hp, Or.inl hpc⟩ hN) hw
    ⟨e, he, p, hp, hpc, hep⟩

/-- **Selection stage from the configuration alone**, seven epochs: a quiet time with a `free` pivot, a
waiting robot and no `HB` leads to `HB` at a quiet time, if no robot dodges. -/
theorem go_live (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {a U : ℕ} (ht : T ≤ a)
    (hq : Quiet r x y a) (hB : ∀ s : ℝ, (s = 1 ∨ s = -1) → ¬ HB r x y T a s)
    {e : ℝ} (he : e = 1 ∨ e = -1) (hF : FS r x y a e) (hw : ∃ w, colAt r a w ∈ waitingCol)
    (hep : r.EpochsOn d.crashedᶜ 7 a U) (hnm : ∀ v, a ≤ v → v ≤ U → ∀ l, colAt r v l ∉ mvFam) :
    Quiet r x y U ∧ NoAl r U ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HB r x y T U s := by
  obtain ⟨i, hC⟩ := chosen_ex hq hw ⟨e, he, hF⟩
  exact go_cert_of h hadm ht hq hB he hF hC (fun m m1 hCm f1 hqm hfs hBm _ _ _ σ hσ =>
    (selR_out h hadm (by omega) hCm (chosen_never h hadm (by omega) hqm hBm hCm) f1 hqm.2
      (fun j _ => hqm.1 j) hfs hBm hσ).2.2) hep hnm

end

/-! ### The stages of #3599 and #3417 -/

/-- **#3599: PROVED** (`PlaceHBlockDesign.GoStep`, seven epochs), without `SelSight`. -/
theorem goStep : GoStep := by
  intro k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ hlt hfree hq hN hfp u U hu hep
  have hle := hu.trans (ep_le _ _ _ _ hep)
  by_cases hB : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ HBlock (fullV r t₁) s
  · exact ⟨t₁, le_rfl, hle, Or.inr ⟨hq, hN, hB⟩⟩
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
  have hT1 : T ≤ t₁ := by omega
  rcases mv_or r t₁ U with ⟨t', h1, h2, h3⟩ | hnm
  · exact ⟨t', h1, h2, Or.inl h3⟩
  have hq' := quiet_ab ho hq
  obtain ⟨p, hp, hpc⟩ : ∃ p, (p = x ∨ p = y) ∧ colAt r t₁ p = cFree := by
    rcases hfp with g | g
    exacts [⟨a, ho.pl, g⟩, ⟨b, ho.pr, g⟩]
  obtain ⟨e, he, hpe⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt t₁ p 0 - cxAt r x y t₁) := by
    refine al_side fun g => piv_ne (h.A hT1) ?_
    unfold cxAt at g
    rcases hp with rfl | rfl <;> linarith
  obtain ⟨q1, q2, s, hs, q3⟩ := go_live h hadm hT1 hq'
    (fun s hs g => hB ⟨s, hs, (hb_full h hT1 hq' hs).2 g⟩) he ⟨p, hp, hpc, hpe⟩ (wait_ex h hT1 hq' hlt)
    (ep_left hu hep) hnm
  exact ⟨U, hle, le_rfl, Or.inr ⟨ab_quiet h (by omega) ho q1, q2, s, hs,
    (hb_full h (by omega) q1 hs).2 q3⟩⟩

/-- **#3417: `Place.place_step`, statement of `PlaceMvSeesDesign.place_step` without `SelSight`** (`41` epochs):
with free space one more robot is placed. -/
theorem place_step
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placedN r t < k - 2) (hfree : FreeV r t) :
    ∀ U, r.EpochsOn d.crashedᶜ 41 t U → ∃ t', t ≤ t' ∧ t' ≤ U ∧ placedN r t < placedN r t' :=
  place_step_of (align_step_of settle free_step goStep) dodge_start PlaceMvSeesDesign.mvFinish k inst hk
    hinj hfat r d hadm a b hU t₀ hR t ht hlt hfree

/-! ### `align_dodge_no_pair` is false for views -/

section Cex

/-- A view: pivots `(-8, 0)` (`pivot`) and `(8, 0)` (`free`), `off` robots `(9, -9)` and `(-3, -9)`. -/
noncomputable def cexO : Finset (P × Col) :=
  {(!₂[-8, 0], cPivot), (!₂[8, 0], cFree), (!₂[9, -9], cOff), (!₂[-3, -9], cOff)}

/-- Membership in the counterexample view `cexO`: `z` is one of the two pivot entries `(-8, 0)` with `cPivot` and `(8, 0)` with `cFree`, or one of the two `cOff` entries `(9, -9)` and `(-3, -9)`. -/
theorem cex_mem {z : P × Col} : z ∈ cexO ↔ z = (!₂[-8, 0], cPivot) ∨ z = (!₂[8, 0], cFree) ∨
    z = (!₂[9, -9], cOff) ∨ z = (!₂[-3, -9], cOff) := by
  unfold cexO; simp only [Finset.mem_insert, Finset.mem_singleton]

/-- The pivots of the counterexample view `cexO` are exactly its two pivot-coloured entries, `(-8, 0)` with `cPivot` and `(8, 0)` with `cFree`; the two `cOff` entries are not pivots. -/
theorem cex_pivs : pivs cexO = {(!₂[-8, 0], cPivot), (!₂[8, 0], cFree)} := by
  have h1 : cPivot ∈ pivFam := by decide
  have h2 : cFree ∈ pivFam := by decide
  have h3 : cOff ∉ pivFam := by decide
  ext z
  unfold pivs
  rw [Finset.mem_filter, cex_mem, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h h3
    · exact absurd h h3
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, h1⟩
    · exact ⟨Or.inr (Or.inl rfl), h2⟩

/-- The centre, radius and pivot height of the counterexample view `cexO`: `cx cexO = 0` and `rad cexO = 8` from pivot `x`-coordinates `-8` and `8`, and `pY cexO = 0`. -/
theorem cex_vals : cx cexO = 0 ∧ rad cexO = 8 ∧ pY cexO = 0 := by
  have hne : (pivs cexO).Nonempty := by rw [cex_pivs]; simp
  have h1 : pxMin cexO = -8 := by
    unfold pxMin; rw [dite_eq_left hne]; simp only [cex_pivs]; simp
  have h2 : pxMax cexO = 8 := by
    unfold pxMax; rw [dite_eq_left hne]; simp only [cex_pivs]; simp
  have h3 : pY cexO = 0 := by
    unfold pY; rw [dite_eq_left hne]; simp only [cex_pivs]; simp
  unfold cx rad
  rw [h1, h2]; exact ⟨by norm_num, by norm_num, h3⟩

/-- For either sign `s`, the counterexample view `cexO` has free space on side `s`: it contains no `cVertex` robot, so `topY cexO s = 0`, and the `FreeS` conditions follow from `cx cexO = 0`, `rad cexO = 8` and `pY cexO = 0`. -/
theorem cex_free {s : ℝ} (hs : s = 1 ∨ s = -1) : FreeS cexO s := by
  obtain ⟨h1, h2, h3⟩ := cex_vals
  have ht : topY cexO s = 0 := by
    unfold topY
    rw [dite_eq_right]
    · exact h3
    rintro ⟨z, hz⟩
    obtain ⟨hz1, hz2, -⟩ := Finset.mem_filter.1 hz
    have a1 : cPivot ≠ cVertex := by decide
    have a2 : cFree ≠ cVertex := by decide
    have a3 : cOff ≠ cVertex := by decide
    rcases cex_mem.1 hz1 with rfl | rfl | rfl | rfl
    exacts [a1 hz2, a2 hz2, a3 hz2, a3 hz2]
  refine ⟨?_, by rw [h2, h3, ht]; norm_num⟩
  rw [arcX_side _ hs, h2, h3, ht]
  exact Real.le_sqrt_of_sq_le (by norm_num)

/-- The elements of `lowS cexO` are exactly the two `cOff` entries of the counterexample view, `(9, -9)` and `(-3, -9)`; the pivot entries at height `pY cexO = 0` are not low. -/
theorem cex_low {z : P × Col} (hz : z ∈ lowS cexO) :
    z = (!₂[9, -9], cOff) ∨ z = (!₂[-3, -9], cOff) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  rw [cex_vals.2.2] at h2
  rcases cex_mem.1 h1 with rfl | rfl | h | h
  · simp at h2
  · simp at h2
  · exact Or.inl h
  · exact Or.inr h

/-- The second line of the counterexample view `cexO` is at height `secY cexO = -9`, the common `y`-coordinate of its two low `cOff` entries. -/
theorem cex_sec : secY cexO = -9 := by
  have h1 : ((!₂[9, -9] : P), cOff) ∈ lowS cexO :=
    Finset.mem_filter.2 ⟨cex_mem.2 (by simp), by rw [cex_vals.2.2]; simp⟩
  unfold secY
  rw [dite_eq_left ⟨_, h1⟩]
  refine le_antisymm (Finset.sup'_le _ _ fun z hz => ?_) ?_
  · rcases cex_low hz with rfl | rfl <;> simp
  · have := Finset.le_sup' (fun z : P × Col => z.1 1) h1
    simpa using this

/-- The elements of `onSec cexO` are exactly the two `cOff` entries of the counterexample view, `(9, -9)` and `(-3, -9)`: the robots on the second line `secY cexO = -9`. -/
theorem cex_on {z : P × Col} (hz : z ∈ onSec cexO) :
    z = (!₂[9, -9], cOff) ∨ z = (!₂[-3, -9], cOff) := cex_low (Finset.mem_filter.1 hz).1

/-- **The removed `align_dodge_no_pair` is false** as a statement on views:
all its hypotheses hold together (here `O' = O`), so an aligner and a level dodger of its view can be
selected at once; `align_dodge_apart` says where they are. -/
theorem no_pair_fails : ∃ (p y : P) (O : Finset (P × Col)) (cy : Col),
    p 1 < pY O ∧ p 1 = secY O ∧ (y, cy) ∈ O ∧ y 1 = p 1 ∧ AlignSel p O ∧ DodgeSel y O ∧
      FreeS O (sgn (y 0 - cx O)) ∧ FreeS O (alignSide p O) := by
  obtain ⟨h1, h2, h3⟩ := cex_vals
  have s1 : sgn ((!₂[9, -9] : P) 0 - cx cexO) = 1 := by
    rw [h1]; simp [sgn]
  have s2 : sgn ((!₂[-3, -9] : P) 0 - cx cexO) = -1 := by
    rw [h1]; simp [sgn]
  have pf : PivCol cexO 1 cFree :=
    ⟨(!₂[8, 0], cFree), by rw [cex_pivs]; simp, by rw [h1]; simp, rfl⟩
  have sa : alignSide (!₂[9, -9] : P) cexO = 1 := by
    unfold alignSide; rw [s1, ite_eq_left ⟨one_ne_zero, pf⟩]
  have p1 := UpAngleFeas.pivX_eq cexO (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  have p2 := UpAngleFeas.pivX_eq cexO (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  rw [h1, h2] at p1 p2
  have nm : ∀ z ∈ cexO, z.2 ∉ movingS := by
    have a1 : cPivot ∉ movingS := by decide
    have a2 : cFree ∉ movingS := by decide
    have a3 : cOff ∉ movingS := by decide
    intro z hz
    rcases cex_mem.1 hz with rfl | rfl | rfl | rfl
    exacts [a1, a2, a3, a3]
  refine ⟨!₂[9, -9], !₂[-3, -9], cexO, cOff, by rw [h3]; simp, by rw [cex_sec]; simp,
    cex_mem.2 (by simp), by simp, ⟨nm, Or.inl pf, ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩,
    ⟨by rw [s2]; norm_num, ?_, ?_, by rw [s2]; exact cex_free (Or.inr rfl),
      fun z hz hm => absurd hm (nm z hz)⟩,
    by rw [s2]; exact cex_free (Or.inr rfl), by rw [sa]; exact cex_free (Or.inl rfl)⟩
  · rw [sa]
    rintro ⟨⟨z, hz⟩, -⟩
    obtain ⟨hz1, hz2, hz3⟩ := Finset.mem_filter.1 hz
    rw [h1] at hz2
    rw [p1] at hz3
    rcases cex_on hz1 with rfl | rfl
    · norm_num at hz3
    · norm_num at hz2
  · rw [s1, p1]
    rintro ⟨h, -⟩
    norm_num at h
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    rw [h1] at hz2
    rcases cex_on hz1 with rfl | rfl <;> norm_num at hz2
  · intro z hz hz2
    rw [s1, h1] at hz2 ⊢
    rcases cex_on hz with rfl | rfl
    · exact le_rfl
    · norm_num at hz2
  · exact Or.inl (sa.trans s1.symm)
  · rw [s2, p2]; norm_num
  · intro z hz
    obtain ⟨hz1, hz2, -⟩ := Finset.mem_filter.1 hz
    rw [s2, h1] at hz2
    rw [s2]
    rcases cex_on hz1 with rfl | rfl
    · norm_num at hz2
    · norm_num

end Cex

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.AlignSelDesign
