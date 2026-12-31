module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceHBlockDesign
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookMv

/-!
# Placing (#924): who can block a dodging robot, and `mv_finish` with `8` epochs (#6245)

Source: [Bhagat2024Fat] §3.7, Lemmas 3.8-3.9 (dodging movements), program `Program.bhagatProg`. A
dodging robot shows `cMv1` (going to, or at, `h1` below `L_p`), `cMv2` (`h2 = (3, 1)` from the centre
of `L_p`), `cMv3` (`h3`, halfway to the arc) and `cMv4`, and then turns `vertex`. The stub
`PlaceMvSees.mv_sees` says that its view always shows both pivots; this is false
(`mv_sees_is_false`, #3603): a second dodging robot, on the other side, can stand in the way.

| target of #6245 | Lean name | status |
| --- | --- | --- |
| 1. sight: both pivots on one line, or a described blocking robot | `Blocks`, `mv_sees_or_blocked` (at the *Look*), `mv_sees` (for the snapshot, as in the stub) | PROVED |
| 2. `PlaceMv.mv_finish` with the smallest bound found | `mv_finish` (`8` epochs), `mvFinish : PlaceHBlockDesign.MvFinish` (`10`) | PROVED |
| 3. a dodging robot blocked for ever on an admitted run | none: excluded by `mv_finish` | does not occur; no rule change needed |
| `Place.place_step`, statement unchanged (`41` epochs) | `place_step` | PROVED FROM the open Prop `SelSight` alone; without it: `AlignSelDesign.place_step` |

| source | Lean name | status |
| --- | --- | --- |
| [Bhagat2024Fat] §3.7 (auxiliary; segments from `h1`, `h2`, `h3` to the pivots) | `sh_sees`, `arc_own`, `arc_opp`, `sight_low`, `sight_high` | PROVED |
| §3.7 (auxiliary; heights of dodging and waiting robots) | `high34`, `Rise`, `rise_all`, `mv1_up`, `rest_keep` | PROVED |
| Lemmas 3.8-3.9 (auxiliary; sight and progress) | `sees_piv`, `epoch_go`, `epoch_stuck`, `epoch_pair`, `mv_cert` | PROVED |

**The blocking robot need not be moving.** `Blocks` gives colours and heights. A `cMv2` robot that
blocks a robot at `h1` or `h2` is moving (proved). In the other cases (equal stages 1 or 3, or a lower
`cMv2` or `cMv4` robot against a robot at `h3`) no motion is claimed; `Blocks` is a necessary condition
for obstruction, not a sufficient one. For equal stages 1 and 3 it says only that
one robot is higher, or lower, than the other, and that robot may be idle: with pivots `(-16, 0)`, `(16, 0)`
the points `(8, -12)` and `(-4, -6)` for two `cMv1` robots are collinear with `(-16, 0)`. This is a
static configuration checked by hand; whether an admitted run reaches it is not shown here.

**Why no robot waits for ever.** At most two robots dodge, one on each side. If neither changes its
stage in an epoch, each looks and is blocked by the other, so both have the same stage
(`blocks_both`). At `h1` the one that looks first rests, and the height of the other does not fall; at
`h2` a resting robot blocks nobody at `h2` (`clash`). At `h3` both rest after one epoch, and each
would have to be lower than the other (`epoch_pair`). The sum of the two stages gives
`5 + 2 + 1 = 8` epochs (`phi_grow`, `epoch_pair`, `epoch_last`); optimality of `8` is not claimed.

**Later constants.** `8 ≤ 10`, so no constant after `mv_finish` changes: `Place.place_step` keeps `41`.

`PhaseCertificate.ReadyW`, `placedN` stand for `Arranged.ArrangedReady`, `Arranged.placed`: `Arranged`
and `PlaceMv` are not imported, because their import chains contain open stubs. No stub is edited, no
survey row is booked.

Axioms: propext, Classical.choice, Quot.sound.
-/

@[expose] public section

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceMvSeesDesign

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepExpND
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrDodge
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeGeo
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeSel
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeStep
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeWindow
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertLiveEpoch
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceHBlockDesign

/-- Sight along the centre segment shifted vertically by `lam = ±1`. -/
theorem sh_sees {k : ℕ} (c : Fin k → P) (i j : Fin k) {lam : ℝ} (hlam : lam = 1 ∨ lam = -1)
    (h : ∀ l, l ≠ i → l ≠ j → ∀ z ∈ segment ℝ (c i + !₂[0, lam]) (c j + !₂[0, lam]),
      1 < dist z (c l)) : SeesFatBoundary c i j := by
  have hs : ∀ p : P, p + !₂[0, lam] ∈ Metric.sphere p 1 := by
    intro p
    rw [Metric.mem_sphere]
    have h1 := pc_dist_sq (p + !₂[0, lam]) p
    have h2 : dist (p + !₂[0, lam]) p ^ 2 = 1 := by
      rw [h1]; rcases hlam with rfl | rfl <;> simp
    nlinarith only [h2, dist_nonneg (x := p + !₂[0, lam]) (y := p)]
  refine ⟨_, hs (c i), _, hs (c j), fun l h1 h2 => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hb⟩
  exact absurd (Metric.mem_closedBall.1 hb) (not_le.2 (h l h1 h2 z hz))

/-- `X` is at least `3` when `T ≤ R - 4`. -/
theorem arc_x3 {R X T : ℝ} (hR : 7 ≤ R) (hX : 0 ≤ X) (h : 4 * X ^ 2 = R ^ 2 - T ^ 2) (h0 : 0 ≤ T)
    (hT : T ≤ R - 4) : 3 < X := by
  nlinarith only [hR, hX, h, h0, hT, mul_nonneg h0 (sub_nonneg.2 hT)]

/-- From `h3` to the pivot of the own side: a `vertex` of this side is above the line. -/
theorem arc_own {R X T h q : ℝ} (hR : 7 ≤ R) (hX : 0 ≤ X) (hXT : 4 * X ^ 2 = R ^ 2 - T ^ 2)
    (hT4 : T ≤ R - 4) (h3 : 3 ≤ h) (hT : h ≤ T) (hq : 0 ≤ q) (hqh : q ^ 2 + h ^ 2 = R ^ 2) :
    T * (1 + R - q) < h * (R - X) := by
  have hT0 : 3 ≤ T := h3.trans hT
  have hX3 := arc_x3 hR hX hXT (by linarith) hT4
  have hN : 0 < R + 2 * X := by linarith
  have hq2 : 2 * X ≤ q := by nlinarith only [hqh, hXT, hT, h3, hq, hX]
  have e1 : (R - q) * (R + 2 * X) ≤ h ^ 2 := by
    have : q ≤ R := by nlinarith only [hqh, hq, hR, sq_nonneg h]
    nlinarith only [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 hq2), hqh]
  have e2 : h ^ 2 ≤ (T + 3) * h - 3 * T := by nlinarith only [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hT)]
  have e3 : 0 < X * (R + 2 * X) - 3 * T := by
    nlinarith only [hX3, hT4, hN, mul_pos (sub_pos.2 hX3) hN]
  have e4 : 0 < h * (X * (R + 2 * X) - 3 * T) + T * (3 * T - (R + 2 * X)) := by
    by_cases g : R + 2 * X ≤ 3 * T
    · have := mul_pos (by linarith : 0 < h) e3
      have := mul_nonneg (by linarith : 0 ≤ T) (sub_nonneg.2 g)
      linarith
    · push Not at g
      have hXR : 2 * X ≤ R := by nlinarith only [hXT, hX, hR, sq_nonneg T]
      have g1 : T < 3 * X := by nlinarith only [g, hXR, hXT, hT0, hX, hR]
      have g2 := mul_le_mul_of_nonneg_right h3 e3.le
      nlinarith only [g2, mul_pos hN (sub_pos.2 g1), mul_nonneg (by linarith : 0 ≤ T) (sub_nonneg.2 hT0)]
  have e5 := mul_le_mul_of_nonneg_left (e1.trans e2) (by linarith : 0 ≤ T)
  have e6 : 0 < (h * (R - X) - T * (1 + R - q)) * (R + 2 * X) := by
    have : T ^ 2 = (R - 2 * X) * (R + 2 * X) := by linarith only [hXT]
    have h' : h * T ^ 2 = h * ((R - 2 * X) * (R + 2 * X)) := by rw [this]
    nlinarith only [e4, e5, h']
  linarith only [(mul_pos_iff_of_pos_right hN).1 e6]

/-- From `h3` to the opposite pivot: a `vertex` of the opposite side is above the line. -/
theorem arc_opp {R X T h q : ℝ} (hR : 7 ≤ R) (hX : 0 ≤ X) (hT0 : 0 ≤ T)
    (hT4 : T ≤ R - 4) (h3 : 3 ≤ h) (hh : h ≤ R) (hq : 0 ≤ q) (hqh : q ^ 2 + h ^ 2 = R ^ 2) :
    T * (1 + R - q) < h * (R + X) := by
  have hqR : q ≤ R := by nlinarith only [hqh, hq, hR, sq_nonneg h]
  have e1 : (R - q) * R ≤ h ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.2 hqR) hq, hqh]
  have e2 : h ^ 2 ≤ (R + 3) * h - 3 * R := by nlinarith only [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hh)]
  have e5 := mul_le_mul_of_nonneg_left (e1.trans e2) hT0
  have e3 : 0 < R * R - T * R - 3 * T := by nlinarith only [hT4, hR, hT0]
  have e4 := mul_pos (by linarith : 0 < h) e3
  have e7 : 0 ≤ h * X * R := by positivity
  have e8 : 0 ≤ R * T := by positivity
  have e6 : 0 < (h * (R + X) - T * (1 + R - q)) * R := by nlinarith only [e4, e5, e7, e8]
  linarith only [(mul_pos_iff_of_pos_right (by linarith : (0 : ℝ) < R)).1 e6]


/-- Closeness in the coordinates of side `e`. -/
theorem near_e {z q : P} {e C : ℝ} (he : e = 1 ∨ e = -1) (h : dist z q ≤ 1) :
    e * (q 0 - C) - 1 ≤ e * (z 0 - C) ∧ e * (z 0 - C) ≤ e * (q 0 - C) + 1 := by
  have h1 := abs_le.1 ((pc_abs_x z q).trans h)
  rcases he with rfl | rfl <;> constructor <;> linarith [h1.1, h1.2]

/-- From below `L_p` (`h1`) to a pivot: the segment shifted by `lam ∈ {0, 1}` is clear. -/
theorem sight_low {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i p : Fin k) {C Y R e f lam : ℝ} (hR : 7 ≤ R) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hp0 : e * (c p 0 - C) = f * R) (hp1 : c p 1 = Y) (hx : 0 < e * (c i 0 - C))
    (hreg : (c i 1 + 5 < Y ∧ e * (c i 0 - C) < R + 5 / 4) ∨
      (c i 1 + 2 < Y ∧ 8 * (e * (c i 0 - C)) ≤ 5 * R + 10))
    (hlam : lam = 1 ∨ lam = 0) (l : Fin k) (hli : l ≠ i) (hlp : l ≠ p)
    (hob : (e * (c l 0 - C) = -f * R ∧ c l 1 = Y) ∨ Y + 3 ≤ c l 1 ∨
      (lam = 1 ∧ c l 1 ≤ c i 1) ∨ (lam = 0 ∧ (c l 1 + 1 < c i 1 ∨ Y + 1 ≤ c l 1)))
    (z : P) (hz : z ∈ segment ℝ (c i + !₂[0, lam]) (c p + !₂[0, lam])) : 1 < dist z (c l) := by
  by_contra hd
  have hd := not_lt.1 hd
  obtain ⟨v1, v2⟩ := pc_vertical hd
  obtain ⟨w1, w2⟩ := near_e (C := C) he hd
  obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hz
  have z0 : z 0 = c i 0 + τ * (c p 0 - c i 0) := by
    have := hτ 0; simpa using this
  have z1 : z 1 = c i 1 + lam + τ * (Y - c i 1) := by
    have := hτ 1; rw [← hp1]; simpa using this
  have ze : e * (z 0 - C) = e * (c i 0 - C) + τ * (f * R - e * (c i 0 - C)) := by
    rw [z0, ← hp0]; ring
  have hy : c i 1 + 2 < Y := by rcases hreg with h | h <;> linarith [h.1]
  have hm : 0 ≤ (1 - τ) * (Y - c i 1) := mul_nonneg (by linarith) (by linarith)
  have hm' : 0 ≤ τ * (Y - c i 1) := mul_nonneg τ0 (by linarith)
  have hl0 : 0 ≤ lam ∧ lam ≤ 1 := by rcases hlam with rfl | rfl <;> norm_num
  rcases hob with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1] at w1 w2
    rcases hf with rfl | rfl
    · have : 0 ≤ (1 - τ) * (e * (c i 0 - C)) + τ * R :=
        add_nonneg (mul_nonneg (by linarith) hx.le) (mul_nonneg τ0 (by linarith))
      nlinarith only [this, w2, ze, hR]
    · rcases hreg with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · have h3 : (1 - τ) * (Y - c i 1) ≤ 2 := by linarith
        have h4 : 3 / 5 ≤ τ := by nlinarith only [h3, g1, τ1]
        have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ R + e * (c i 0 - C))
        nlinarith only [h5, w1, ze, hR, g2]
      · have h5 := mul_nonneg τ0 (by linarith : 0 ≤ R + e * (c i 0 - C))
        nlinarith only [h5, w1, ze, hR, g2]
  · nlinarith only [hm, z1, v1, v2, h, hl0.2]
  · subst h1
    have h5 : τ * (Y - c i 1) = 0 := by linarith
    have h6 : τ = 0 := by
      rcases mul_eq_zero.1 h5 with h | h
      · exact h
      · linarith
    have hzi : dist z (c i) ≤ 1 := by
      rw [pc_unit_sq, z0, z1, h6]; norm_num
    have := (pc_two_balls hzi hd (hsep i l hli.symm)).2
    rw [z1, h6] at this; linarith
  · subst h1; linarith
  · subst h1
    have h5 : (1 - τ) * (Y - c i 1) = 0 := by linarith
    have h6 : τ = 1 := by
      rcases mul_eq_zero.1 h5 with h | h <;> linarith
    have hzp : dist z (c p) ≤ 1 := by
      rw [pc_unit_sq, z0, z1, h6, hp1]; norm_num
    have := (pc_two_balls hzp hd (hsep p l hlp.symm)).2
    rw [z1, h6, hp1] at this; linarith

/-- From `h2` or `h3` to a pivot: the segment shifted by `-1` is clear. -/
theorem sight_high {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i p : Fin k) {C Y R e f T : ℝ} (hR : 7 ≤ R) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hp0 : e * (c p 0 - C) = f * R) (hp1 : c p 1 = Y) (hx : 3 ≤ e * (c i 0 - C))
    (hx2 : 2 * (e * (c i 0 - C)) ≤ R) (hy : c i 1 = Y + T)
    (hT : T = 1 ∨ (3 ≤ T ∧ T ≤ R - 4 ∧ 4 * (e * (c i 0 - C)) ^ 2 = R ^ 2 - T ^ 2))
    (l : Fin k) (hli : l ≠ i)
    (hob : (e * (c l 0 - C) = -f * R ∧ c l 1 = Y) ∨ c l 1 + 2 < Y ∨
      (e * (c l 0 - C) ≤ 0 ∧ c i 1 ≤ c l 1) ∨
      (Y + 3 ≤ c l 1 ∧ (e * (c l 0 - C)) ^ 2 + (c l 1 - Y) ^ 2 = R ^ 2 ∧
        (0 < e * (c l 0 - C) → 3 ≤ T → c l 1 ≤ Y + T)))
    (z : P) (hz : z ∈ segment ℝ (c i + !₂[0, (-1 : ℝ)]) (c p + !₂[0, (-1 : ℝ)])) :
    1 < dist z (c l) := by
  by_contra hd
  have hd := not_lt.1 hd
  obtain ⟨v1, v2⟩ := pc_vertical hd
  obtain ⟨w1, w2⟩ := near_e (C := C) he hd
  obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hz
  have z0 : z 0 = c i 0 + τ * (c p 0 - c i 0) := by
    have := hτ 0; simpa using this
  have z1 : z 1 = Y + T - 1 - τ * T := by
    have h1 := hτ 1
    have h2 : z 1 = c i 1 + -1 + τ * (c p 1 - c i 1) := by simpa using h1
    rw [h2, hp1, hy]; ring
  have ze : e * (z 0 - C) = e * (c i 0 - C) + τ * (f * R - e * (c i 0 - C)) := by
    rw [z0, ← hp0]; ring
  generalize hX : e * (c i 0 - C) = X at *
  generalize hq : e * (c l 0 - C) = q at *
  generalize hu : e * (z 0 - C) = u at *
  have hT0 : 1 ≤ T := by 
    rcases hT with h | h
    · linarith
    · linarith [h.1]
  have hTm : 0 ≤ (1 - τ) * T := mul_nonneg (by linarith) (by linarith)
  have hTm' : 0 ≤ τ * T := mul_nonneg τ0 (by linarith)
  -- the far pivot side is never reached, and the point is right of `X` on the way to the own pivot
  have hown : f = 1 → X ≤ u := by
    rintro rfl; nlinarith only [ze, mul_nonneg τ0 (by linarith : 0 ≤ R - X)]
  have hopp : f = -1 → u ≤ X := by
    rintro rfl; nlinarith only [ze, mul_nonneg τ0 (by linarith : 0 ≤ R + X)]
  rcases hob with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rcases hf with rfl | rfl
    · linarith [hown rfl]
    · linarith [hopp rfl]
  · nlinarith only [hTm, z1, v1, h]
  · rcases hf with rfl | rfl
    · linarith [hown rfl]
    · have h5 : τ * T = 0 := by linarith
      have h6 : τ = 0 := by
        rcases mul_eq_zero.1 h5 with h | h <;> linarith
      have hzi : dist z (c i) ≤ 1 := by
        rw [pc_unit_sq, z0, z1, h6, hy]; ring_nf; norm_num
      have := (pc_two_balls hzi hd (hsep i l hli.symm)).2
      rw [z1, h6] at this; linarith
  · rcases hT with rfl | ⟨t1, t2, t3⟩
    · linarith
    obtain ⟨h, hh⟩ : ∃ h, h = c l 1 - Y := ⟨_, rfl⟩
    rw [← hh] at h2
    have hh3 : 3 ≤ h := by linarith
    have hv : z 1 - Y ≥ h - 1 := by linarith
    have hhR : h ≤ R := by nlinarith only [h2, hR, sq_nonneg q]
    have e1 : z 1 - Y = T - 1 - τ * T := by linarith
    rcases hf with rfl | rfl
    · have g := hown rfl
      have hq0 : 0 < q := by linarith
      have a1 := arc_own hR (by linarith) t3 t2 hh3 (by linarith [h3 hq0 t1]) hq0.le h2
      have a2 : T * u + (R - X) * (z 1 - Y) = T * R - (R - X) := by rw [ze, e1]; ring
      nlinarith only [a1, a2, mul_nonneg (by linarith : 0 ≤ T) (by linarith : 0 ≤ u + 1 - q),
        mul_nonneg (by linarith : 0 ≤ R - X) (by linarith : 0 ≤ z 1 - Y - (h - 1))]
    · have g := hopp rfl
      by_cases hq0 : 0 < q
      · have a0 := h3 hq0 t1
        have : 2 * X ≤ q := by nlinarith only [h2, t3, a0, hh, hh3, hq0, hx]
        linarith
      · have a1 := arc_opp (q := -q) hR (by linarith : 0 ≤ X) (by linarith) t2 hh3 hhR (by linarith)
          (by linarith)
        have a2 : -(T * u) + (R + X) * (z 1 - Y) = T * R - (R + X) := by rw [ze, e1]; ring
        nlinarith only [a1, a2, mul_nonneg (by linarith : 0 ≤ T) (by linarith : 0 ≤ q + 1 - u),
          mul_nonneg (by linarith : 0 ≤ R + X) (by linarith : 0 ≤ z 1 - Y - (h - 1))]


/-! ### The rule of a dodging robot -/

/-- The stage of a dodging colour. -/
def stg (c : Col) : ℕ :=
  if c = cMv1 then 1 else if c = cMv2 then 2 else if c = cMv3 then 3 else if c = cMv4 then 4 else 0

/-- Membership in `mvFam` is exactly one of the four dodging colours: given `c ∈ mvFam`,
`c` is `cMv1`, `cMv2`, `cMv3` or `cMv4`. -/
theorem mv_col : ∀ c : Col, c ∈ mvFam → c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 := by decide

/-- Keeping the colour means keeping the position. For a `cMv1`, `cMv2` or `cMv3` robot
at `p` with view `O`, if `bRule p c O` outputs the same colour `c` (hypothesis `h`), then
its second component is `p` itself, so the robot does not move. -/
theorem rule_keep (p : P) (c : Col) (O : Finset (P × Col)) (hc : c = cMv1 ∨ c = cMv2 ∨ c = cMv3)
    (h : (bRule p c O).1 = c) : (bRule p c O).2 = p := by
  rcases hc with rfl | rfl | rfl
  · rcases dg_mv1 p O with ⟨-, g⟩ | g <;> rw [g] at h ⊢; exact absurd h (by dsimp only; decide)
  · rcases dg_mv2 p O with ⟨-, g⟩ | g <;> rw [g] at h ⊢; exact absurd h (by dsimp only; decide)
  · rcases dg_mv3 p O with ⟨-, g⟩ | g <;> rw [g] at h ⊢; exact absurd h (by dsimp only; decide)

/-- A dodging colour is never lost by the rule except by placement. If `c ∈ mvFam`, then
`bRule p c O` either outputs `cVertex` (the robot is placed) or outputs a colour in
`mvFam` whose stage `stg` is at least `stg c`: the stage does not fall. -/
theorem rule_mv (p : P) (c : Col) (O : Finset (P × Col)) (hc : c ∈ mvFam) :
    (bRule p c O).1 = cVertex ∨ ((bRule p c O).1 ∈ mvFam ∧ stg c ≤ stg (bRule p c O).1) := by
  rcases mv_col c hc with rfl | rfl | rfl | rfl
  · right; rcases dg_mv1 p O with ⟨-, g⟩ | g <;> rw [g] <;> dsimp only <;> decide
  · right; rcases dg_mv2 p O with ⟨-, g⟩ | g <;> rw [g] <;> dsimp only <;> decide
  · right; rcases dg_mv3 p O with ⟨-, g⟩ | g <;> rw [g] <;> dsimp only <;> decide
  · left; rw [PhaseCertPostLookMv.pm_mv4]

/-- Progress once the trigger holds. If `c ∈ mvFam` and either `c = cMv4` or the view
`O` shows two pivots (`TwoPiv O`), then `bRule p c O` either outputs `cVertex` (placed)
or outputs a dodging colour of strictly larger stage (`stg c < stg (bRule p c O).1`). -/
theorem rule_go (p : P) (c : Col) (O : Finset (P × Col)) (hc : c ∈ mvFam) (hT : c = cMv4 ∨ TwoPiv O) :
    (bRule p c O).1 = cVertex ∨ ((bRule p c O).1 ∈ mvFam ∧ stg c < stg (bRule p c O).1) := by
  rcases mv_col c hc with rfl | rfl | rfl | rfl
  · have hT := hT.resolve_left (by decide)
    right
    simp (config := {decide := true}) only [bRule, mvRule, hT, ite_true, ite_false, not_true_eq_false]
  · have hT := hT.resolve_left (by decide)
    right
    simp (config := {decide := true}) only [bRule, mvRule, hT, ite_true, ite_false, not_true_eq_false]
  · have hT := hT.resolve_left (by decide)
    right
    simp (config := {decide := true}) only [bRule, mvRule, hT, ite_true, ite_false, not_true_eq_false]
  · left; rw [PhaseCertPostLookMv.pm_mv4]

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {T t : ℕ}

/-- The certificate as the window of `PhaseCertArrDodge`. -/
theorem dgw (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) :
    DgW inst r d x y T t where
  adm := hadm
  arr := fun _ a _ => h.A a
  win := fun _ a _ => h.W a
  ent := h.2.1 (t + 1)
  h8 := fun s a _ hex => by
    obtain ⟨-, -, -, -, hD, -⟩ := h.A a
    exact hD.2.2.2.2.2.2.2 hex

/-- A held look that keeps the colour keeps the position. If robot `l` at time `t`
holds a snapshot `z` whose output colour is its current colour `colAt r t l`, and that
colour is `cMv1`, `cMv2` or `cMv3`, then `z = r.posAt t l`. -/
theorem held_keep {l : Fin k} {z : P} (hh : Held r t l (colAt r t l) z)
    (hc : colAt r t l = cMv1 ∨ colAt r t l = cMv2 ∨ colAt r t l = cMv3) : z = r.posAt t l := by
  obtain ⟨σ, hσ, O, h1, h2⟩ := held_iff_looked hh
  have h1' : (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ O)).1 = colAt r t l := h1.symm
  have h2' : z = flipX σ (bRule (flipX σ (r.posAt t l)) (colAt r t l) (flipO σ O)).2 := h2
  rw [h2', rule_keep _ _ _ hc h1', Bridge.fb_flip_flip hσ]

/-- One step of the colour of a dodging robot: it is placed, or its stage does not fall. -/
theorem col_step (hadm : RunAdmitted bhagatProg inst r d) {l : Fin k} (hl : colAt r t l ∈ mvFam) :
    colAt r (t + 1) l = cVertex ∨
      (colAt r (t + 1) l ∈ mvFam ∧ stg (colAt r t l) ≤ stg (colAt r (t + 1) l)) := by
  rcases rob_step inst r d hadm t l with ⟨-, h2, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, c, z, hh, h2, -⟩ |
      ⟨-, z, -, -, h2, -⟩
  · rw [h2]; exact Or.inr ⟨hl, le_rfl⟩
  · rw [h2]; exact Or.inr ⟨hl, le_rfl⟩
  · obtain ⟨σ, O, hc⟩ := held_src hh
    rw [h2, hc]; exact rule_mv _ _ _ hl
  · rw [h2]; exact Or.inr ⟨hl, le_rfl⟩

/-- A robot that looks at `h1`, `h2` or `h3` and keeps its colour stays where it is. -/
theorem rest_keep (hadm : RunAdmitted bhagatProg inst r d) {l : Fin k} {m b : ℕ} {c : Col}
    (hc : c = cMv1 ∨ c = cMv2 ∨ c = cMv3) (hid : (r.state m).phase l = .idle)
    (hk : ∀ v, m ≤ v → v ≤ b → colAt r v l = c) :
    ∀ v, m ≤ v → v ≤ b → r.posAt v l = r.posAt m l ∧ ∀ z, Mov r v l z → z = r.posAt m l := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base =>
    intro _
    exact ⟨rfl, fun z hz => by unfold Mov at hz; rw [hid] at hz; cases hz⟩
  | succ v hv ih =>
    intro hb
    obtain ⟨i1, i2⟩ := ih (by omega)
    have c0 := hk v hv (by omega)
    have c1 := hk (v + 1) (by omega) hb
    rcases rob_step inst r d hadm v l with ⟨h1, -, -, h4⟩ | ⟨-, -, h1, -, -, h4, -⟩ |
        ⟨-, c', z, hh, h2, h1, h4, -⟩ | ⟨-, z, hz, h1, -, h4, -⟩
    · exact ⟨h1.trans i1, fun z hz => i2 z ((h4 z).1 hz)⟩
    · exact ⟨h1.trans i1, fun z hz => absurd hz (h4 z)⟩
    · refine ⟨h1.trans i1, fun w hw => ?_⟩
      rw [(h4 w).1 hw]
      have : c' = colAt r v l := by rw [c0, ← c1, h2]
      subst this
      rw [held_keep hh (by rw [c0]; exact hc), i1]
    · have hz' := i2 z hz
      rw [hz', i1, segment_same] at h1
      exact ⟨h1, fun w hw => (h4 w hw).trans hz'⟩

/-! ### Heights -/

/-- A robot at stage 3 or 4 is at least `1` above `L_p`. -/
theorem high34 (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {l : Fin k} (ht : T ≤ t)
    (hc : colAt r t l = cMv3 ∨ colAt r t l = cMv4) : lpY r x T + 1 ≤ r.posAt t l 1 := by
  induction t, ht using Nat.le_induction with
  | base =>
    exfalso
    rcases readyW_cols (h.A le_rfl).1 l with g | g | g <;> rw [g] at hc <;> exact absurd hc (by decide)
  | succ t ht ih =>
    have W := dgw h hadm t
    rcases rob_step inst r d hadm t l with ⟨h1, h2, -⟩ | ⟨-, -, h1, h2, -⟩ |
        ⟨-, c, z, hh, h2, h1, -, h5, -⟩ | ⟨-, z, hz, h1, h2, -⟩
    · rw [h1]; exact ih (h2 ▸ hc)
    · rw [h1]; exact ih (h2 ▸ hc)
    · rw [h1]
      obtain ⟨σ, O, hs⟩ := held_src hh
      rw [h2, hs] at hc
      have hd : (bRule (flipX σ (r.posAt t l)) (colAt r t l) O).1 ∈ dodgeFam := by
        rcases hc with g | g <;> rw [g] <;> decide
      rcases dg_src _ _ _ hd with g | g | g | g | g | g
      · exact absurd hc (by
          have := al_off _ _ _ (Or.inl g) hd
          rcases this with ⟨-, -, -, ⟨-, e⟩ | ⟨-, -, e | e⟩⟩ <;> rw [e] <;> dsimp only <;> decide)
      · exact absurd hc (by
          have := al_off _ _ _ (Or.inr g) hd
          rcases this with ⟨-, -, -, ⟨-, e⟩ | ⟨-, -, e | e⟩⟩ <;> rw [e] <;> dsimp only <;> decide)
      · exact absurd hc (by
          rcases out_al (flipX σ (r.posAt t l)) (colAt r t l) g O with ⟨-, e⟩ | e <;> rw [e] <;>
            dsimp only
          · decide
          · rcases g with g | g <;> rw [g] <;> decide)
      · exact absurd hc (by
          rw [g]; rcases dg_mv1 (flipX σ (r.posAt t l)) O with ⟨-, e⟩ | e <;> rw [e] <;>
            dsimp only <;> decide)
      · obtain ⟨-, -, -, -, hD, -⟩ := h.A ht
        obtain ⟨e, -, -, -, g3⟩ := hD.2.2.2.2.1 l g
        rw [g3 (fun z hz => h5 z hz)]
        exact (dg_v1 _ _).ge
      · exact ih (Or.inl g)
    · have hc' : colAt r t l = cMv3 ∨ colAt r t l = cMv4 := h2 ▸ hc
      have i := ih hc'
      have hz1 : lpY r x T + 1 ≤ z 1 := by
        rcases hc' with g | g
        · obtain ⟨e, he, hs, -⟩ := (h.W ht).2.2.2.1 l (by rw [g]; decide)
          obtain ⟨T', -, g1, -⟩ := PhaseCertPostLookMv.pm_h3 W t ht le_rfl l e he g hs
          rw [(g1 z hz).2]; exact le_max_right _ _
        · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hV⟩ := h.W ht
          linarith [(hV.2 l g).1 z hz]
      have := PhaseCertLookS1Vertex.vx_seg_lin h1 0 1 (lpY r x T + 1) (by linarith) (by linarith)
      linarith

end


/-! ### The level of a selected dodging robot -/

/-- Robot `j` was selected for dodging at height `g`: its halting point `h1` is at `g + 3`, no robot
that never moved is above `g`, and no waiting robot is, or is heading, above `g + 3`. -/
structure Rise {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (T t : ℕ)
    (j : Fin k) (g : ℝ) : Prop where
  lo : g ≤ r.posAt t j 1
  hi : r.posAt t j 1 ≤ g + 3
  hd : ∀ z, Held r t j cMv1 z → z 1 = g + 3
  mv : ∀ z, Mov r t j z → z 1 = g + 3
  rs : colAt r t j = cMv1 → (∀ z, ¬ Mov r t j z) → r.posAt t j 1 = g + 3
  wt : ∀ w, w ≠ j → colAt r t w ∈ waitingCol → r.posAt t w 1 ≤ g + 3 ∧
    (Never r T t w → r.posAt t w 1 ≤ g) ∧ (∀ z, Mov r t w z → z 1 ≤ g + 3) ∧
    ∀ c z, Held r t w c z → AlC c → Om r t w → z 1 ≤ g + 3

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {T t : ℕ}

/-- The two `Om` colours are fixed points of the dodging rule: `cOff` and `cMid` both
lie in `dgFix`. -/
theorem om_fix {c : Col} (h : c = cOff ∨ c = cMid) : c ∈ dgFix := by rcases h with rfl | rfl <;> decide

/-- A new selection at `t`. -/
theorem rise_new (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {j : Fin k}
    (hL : SL r t j) (hom : Om r t j) (hf : ∃ z, Fresh r t j cMv1 z) :
    Rise r T (t + 1) j (r.posAt t j 1) := by
  obtain ⟨hev, -, hp, hc, hh, hm, -⟩ := hL
  have hE := h.only t
  have hA := h.A ht
  have hz : ∀ z, Fresh r t j cMv1 z → z 1 = r.posAt t j 1 + 3 := fun z hz => by
    obtain ⟨-, -, -, -, -, -, g, -⟩ := mv1F hA (h.1 t) hE j hom z hz
    exact g
  obtain ⟨z0, hf⟩ := hf
  have htop := (mv1F hA (h.1 t) hE j hom z0 hf).2.1
  refine ⟨by rw [hp], by rw [hp]; linarith, fun z hz' => hz z ((hh _ z).1 hz'), fun z hz' => absurd hz' (hm z),
    fun hc' => ?_, fun w hw hwt => ?_⟩
  · rw [hc] at hc'; rcases hom with g | g <;> rw [g] at hc' <;> exact absurd hc' (by decide)
  · obtain ⟨q1, q2, q3, q4⟩ := sn_of_look hadm hev hw
    rw [q2] at hwt
    have hw1 := htop w hwt
    rw [q1]
    refine ⟨by linarith, fun _ => hw1, fun z hz' => ?_, fun c z hz' hal hom' => ?_⟩
    · have hz' := (q4 z).1 hz'
      rcases wait_cases _ hwt with g | g
      · rw [dg_fix_pending inst r d hadm t w z (om_fix g) hz']; linarith
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨-, -, -, -, -, -, hSH⟩, -⟩, -⟩ := h.W ht
        obtain ⟨u, hu⟩ := hSH.2.1 w (by
          rcases g with (g | g) | g
          · exact Or.inl g
          · exact Or.inr (Or.inl g)
          · exact Or.inr (Or.inr g))
        obtain ⟨a1, -, a3, -⟩ := hSH.1 w u hwt hu
        rw [a3 z hz']; linarith
    · have hz' := (q3 c z).1 hz'
      have hom' : Om r t w := om_of q2 hom'
      obtain ⟨⟨q, hq, -⟩, -⟩ := (win4 h hadm ht).1
      have k0 : ¬ AlC (colAt r t w) ∧ colAt r t w ≠ cAlign2 := by
        rcases hom' with g | g <;> rw [g] <;> unfold AlC <;> decide
      have hh0 : ∀ e : ℝ, ∀ Q : P, r.posAt t w = Q → LandOK Q (cxAt r x y t) e c z →
          z 1 ≤ r.posAt t j 1 + 3 := by
        intro e Q hQ hl
        rw [hl.1, ← hQ]; linarith
      rcases (hq w (Or.inl ⟨hom', c, z, hz', hal⟩)).2 with K | K
      · rcases K.st with ⟨-, -, g1, g2⟩ | ⟨g, -⟩ | ⟨g, -⟩ | ⟨-, -, -, -, g⟩
        · exact hh0 _ _ g1 (g2 c z hz' hal).1
        · exact absurd g k0.1
        · exact absurd g k0.2
        · exact absurd hal (g c z hz')
      · rcases K.st with ⟨-, -, g1, g2⟩ | ⟨g, -⟩
        · obtain ⟨e, -, -, g3⟩ := g2 c z hz' hal
          exact hh0 e _ g1 g3
        · exact absurd g k0.1

/-- The waiting robots stay under the level. -/
theorem rise_wt (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {j : Fin k}
    {g : ℝ} (hD : Dodger r t j) (hR : Rise r T t j g) (w : Fin k) (hw : w ≠ j)
    (hwt : colAt r (t + 1) w ∈ waitingCol) : r.posAt (t + 1) w 1 ≤ g + 3 ∧
    (Never r T (t + 1) w → r.posAt (t + 1) w 1 ≤ g) ∧ (∀ z, Mov r (t + 1) w z → z 1 ≤ g + 3) ∧
    ∀ c z, Held r (t + 1) w c z → AlC c → Om r (t + 1) w → z 1 ≤ g + 3 := by
  have nv : Never r T (t + 1) w → Never r T t w := fun hn s a b => hn s a (by omega)
  rcases rob_step inst r d hadm t w with ⟨q1, q2, q3, q4⟩ | ⟨-, -, q1, q2, q3, q4, -⟩ |
      ⟨-, c, z, hh, q2, q1, q4, -, q3⟩ | ⟨-, z, hz, q1, q2, q4, -, -, q3⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hR.wt w hw (q2 ▸ hwt)
    rw [q1]
    exact ⟨a1, fun hn => a2 (nv hn), fun z hz => a3 z ((q4 z).1 hz),
      fun c z hz hc ho => a4 c z ((q3 c z).1 hz) hc (om_of q2 ho)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hR.wt w hw (q2 ▸ hwt)
    rw [q1]
    refine ⟨a1, fun hn => a2 (nv hn), fun z hz => absurd hz (q4 z), fun c z hz hc ho => ?_⟩
    obtain ⟨e, he⟩ := h.selF hadm ht w (om_of q2 ho) c z
      ((q3 c z).1 hz) hc
    exact absurd hD (he.nd j)
  · have hw0 : colAt r t w ∈ waitingCol := by
      obtain ⟨σ, O, hs⟩ := held_src hh
      rw [q2, hs] at hwt; exact src_wait _ _ _ hwt
    obtain ⟨a1, a2, a3, a4⟩ := hR.wt w hw hw0
    rw [q1]
    refine ⟨a1, fun hn => a2 (nv hn), fun v hv => ?_, fun c z hz => absurd hz (q3 c z)⟩
    by_cases ho : Om r (t + 1) w
    · rw [dg_fix_pending inst r d hadm (t + 1) w v (om_fix ho) hv, q1]; exact a1
    rw [(q4 v).1 hv]
    rcases wait_cases _ hw0 with g1 | g1 | g1
    · refine a4 c z hh ?_ g1
      rcases wait_cases _ hwt with g2 | g2 | g2
      · exact absurd g2 ho
      · rw [← q2]; exact g2
      · obtain ⟨σ, O, hs⟩ := held_src hh
        exact absurd (hs.symm.trans (q2.symm.trans g2)) (out_om _ _ O g1)
    · obtain ⟨σ, hσ, O, h1, h2⟩ := held_iff_looked hh
      have h2' : z = flipX σ (bRule (flipX σ (r.posAt t w)) (colAt r t w) (flipO σ O)).2 := h2
      have : z 1 = r.posAt t w 1 := by
        rw [h2', flip_apply1]
        rcases out_al (flipX σ (r.posAt t w)) (colAt r t w) g1 (flipO σ O) with ⟨-, e⟩ | e <;> rw [e]
        · exact (al_v1 _ _).trans (flip_apply1 _ _)
        · exact flip_apply1 _ _
      rw [this]; exact a1
    · exact absurd (Or.inl (q2.trans (held_al2 hh g1))) ho
  · obtain ⟨a1, a2, a3, a4⟩ := hR.wt w hw (q2 ▸ hwt)
    have hz1 := a3 z hz
    refine ⟨?_, fun hn => ?_, fun v hv => by rw [q4 v hv]; exact hz1, fun c z hz => absurd hz (q3 c z)⟩
    · have := PhaseCertLookS1Vertex.vx_seg_lin q1 0 (-1) (-(g + 3)) (by linarith) (by linarith)
      linarith
    · rw [dg_still inst r d hadm t w (om_fix (hn (t + 1) (by omega) le_rfl))]; exact a2 (nv hn)

/-- **The level of every dodging robot on its way to, or at, `h1`.** -/
theorem rise_all (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) :
    ∀ j, Dodger r t j → (Om r t j ∨ colAt r t j = cMv1) → ∃ g, Rise r T t j g := by
  induction t, ht using Nat.le_induction with
  | base => intro j hj; exact absurd hj (no_dodger_cut (h.A le_rfl) (h.W le_rfl) j)
  | succ t ht ih =>
    intro j hj hc
    rcases dodger_new (cxOf h hadm ht) hj with hj0 | ⟨hL, hom, hf⟩
    swap
    · exact ⟨_, rise_new h hadm ht hL hom hf⟩
    have n1 : ¬ Om r (t + 1) j → colAt r (t + 1) j = cMv1 := hc.resolve_left
    rcases rob_step inst r d hadm t j with ⟨q1, q2, q3, q4⟩ | ⟨-, -, q1, q2, q3, q4, q5, q6⟩ |
      ⟨-, c, z, hh, q2, q1, q4, q5, q3⟩ | ⟨-, z, hz, q1, q2, q4, q5, q6, q3⟩
    · obtain ⟨g, hR⟩ := ih j hj0 (hc.imp (om_of q2) (fun e => q2 ▸ e))
      refine ⟨g, by rw [q1]; exact hR.lo, by rw [q1]; exact hR.hi, fun z hz => hR.hd z ((q3 _ z).1 hz),
        fun z hz => hR.mv z ((q4 z).1 hz), fun a b => ?_, rise_wt h hadm ht hj0 hR⟩
      rw [q1]; exact hR.rs (q2 ▸ a) fun z hz => b z ((q4 z).2 hz)
    · have hc0 : colAt r t j = cMv1 := by
        rcases dodger_iff.1 hj0 with g | ⟨-, z, g⟩
        · rcases hc with e | e
          · have e := om_of q2 e
            rcases e with e | e <;> rw [e] at g <;> exact absurd g (by decide)
          · exact q2 ▸ e
        · exact absurd g (q6 _ z)
      obtain ⟨g, hR⟩ := ih j hj0 (Or.inr hc0)
      have hp := hR.rs hc0 q5
      refine ⟨g, by rw [q1]; exact hR.lo, by rw [q1]; exact hR.hi, fun z hz => ?_,
        fun z hz => absurd hz (q4 z), fun _ _ => by rw [q1]; exact hp, rise_wt h hadm ht hj0 hR⟩
      obtain ⟨σ, hσ, h1, h2⟩ := (q3 _ z).1 hz
      have h1' : (bRule (flipX σ (r.posAt t j)) (colAt r t j) (flipO σ (viewAt r t j))).1 =
        colAt r t j := h1.symm.trans hc0.symm
      have h2' : z = flipX σ (bRule (flipX σ (r.posAt t j)) (colAt r t j)
        (flipO σ (viewAt r t j))).2 := h2
      rw [h2', rule_keep _ _ _ (Or.inl hc0) h1', Bridge.fb_flip_flip hσ, hp]
    · have hc1 : colAt r (t + 1) j = cMv1 := by
        rcases dodger_iff.1 hj with g | ⟨-, z, g⟩
        · rcases hc with e | e
          · rcases e with e | e <;> rw [e] at g <;> exact absurd g (by decide)
          · exact e
        · exact absurd g (q3 _ z)
      have hc0 : Om r t j ∨ colAt r t j = cMv1 := by
        rcases dodger_iff.1 hj0 with g | ⟨g, -⟩
        · right
          rcases col_step hadm g with e | ⟨-, e⟩
          · rw [hc1] at e; exact absurd e (by decide)
          · rw [hc1] at e
            rcases mv_col _ g with g | g | g | g
            · exact g
            all_goals rw [g] at e; exact absurd e (by decide)
        · exact Or.inl g
      obtain ⟨g, hR⟩ := ih j hj0 hc0
      have hz := hR.hd z (by rw [← hc1, q2]; exact hh)
      exact ⟨g, by rw [q1]; exact hR.lo, by rw [q1]; exact hR.hi, fun z hz => absurd hz (q3 _ z),
        fun v hv => by rw [(q4 v).1 hv]; exact hz, fun _ b => absurd ((q4 z).2 rfl) (b z),
        rise_wt h hadm ht hj0 hR⟩
    · have hc0 : Om r t j ∨ colAt r t j = cMv1 := hc.imp (om_of q2) (fun e => q2 ▸ e)
      obtain ⟨g, hR⟩ := ih j hj0 hc0
      have hz1 := hR.mv z hz
      refine ⟨g, ?_, ?_, fun z hz => absurd hz (q3 _ z), fun v hv => by rw [q4 v hv]; exact hz1,
        fun _ b => by rw [q5 b]; exact hz1, rise_wt h hadm ht hj0 hR⟩
      · have := PhaseCertLookS1Vertex.vx_seg_lin q1 0 1 g (by linarith [hR.lo]) (by linarith)
        linarith
      · have := PhaseCertLookS1Vertex.vx_seg_lin q1 0 (-1) (-(g + 3)) (by linarith [hR.hi]) (by linarith)
        linarith

/-- The height of a robot does not fall while it shows `cMv1`. -/
theorem mv1_up (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {j : Fin k} {m b : ℕ}
    (hm : T ≤ m) (hk : ∀ v, m ≤ v → v ≤ b → colAt r v j = cMv1) :
    ∀ v, m ≤ v → v ≤ b → r.posAt m j 1 ≤ r.posAt v j 1 := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ v hv ih =>
    intro hb
    have i := ih (by omega)
    have hc := hk v hv (by omega)
    obtain ⟨g, hR⟩ := rise_all h hadm (hm.trans hv) j (Or.inl (by rw [hc]; decide)) (Or.inr hc)
    rcases rob_step inst r d hadm v j with ⟨h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, c', z, -, -, h1, -⟩ |
      ⟨-, z, hz, h1, -⟩
    · rw [h1]; exact i
    · rw [h1]; exact i
    · rw [h1]; exact i
    · have := PhaseCertLookS1Vertex.vx_seg_lin h1 0 1 (r.posAt v j 1) (by linarith)
        (by linarith [hR.mv z hz, hR.hi])
      linarith

end


/-! ### Who can block a dodging robot -/

/-- **Robot `o` blocks robot `j`** at time `s` (`p` is a pivot, so `r.posAt s p 1` is the height of
`L_p`): `o` also dodges, and
* `j` is at `h1`: `o` shows `move1` and is higher, or shows `move2` and has not reached `h2`;
* `j` is at `h2`: `o` shows `move2` and has not reached `h2`;
* `j` is at `h3`: `o` shows `move2`, `move3` or `move4` and is lower. -/
def Blocks {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (p : Fin k) (s : ℕ)
    (j o : Fin k) : Prop :=
  o ≠ j ∧
  ((colAt r s j = cMv1 ∧ ((colAt r s o = cMv1 ∧ r.posAt s j 1 < r.posAt s o 1) ∨
      (colAt r s o = cMv2 ∧ r.posAt s o 1 < r.posAt s p 1 + 1))) ∨
    (colAt r s j = cMv2 ∧ colAt r s o = cMv2 ∧ r.posAt s o 1 < r.posAt s p 1 + 1) ∨
    (colAt r s j = cMv3 ∧ (colAt r s o = cMv2 ∨ colAt r s o = cMv3 ∨ colAt r s o = cMv4) ∧
      r.posAt s o 1 < r.posAt s j 1))

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {T t : ℕ}

/-- A blocker is a different dodging robot. If `Blocks r p t j o` at time `t`, then
`o ≠ j` and the blocking robot `o` itself shows a dodging colour (`colAt r t o ∈ mvFam`). -/
theorem blocks_mv {p j o : Fin k} (h : Blocks r p t j o) : o ≠ j ∧ colAt r t o ∈ mvFam := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨-, ⟨g, -⟩ | ⟨g, -⟩⟩ | ⟨-, g, -⟩ | ⟨-, g | g | g, -⟩ <;> rw [g] <;> decide

/-- Two dodging robots are on opposite sides. -/
theorem opp_side (h : Cert r x y T) (ht : T ≤ t) {j o : Fin k} (hjo : o ≠ j)
    (hj : colAt r t j ∈ mvFam) (ho : colAt r t o ∈ mvFam) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hs : 0 < e * (r.posAt t j 0 - cxAt r x y t)) : e * (r.posAt t o 0 - cxAt r x y t) < 0 := by
  obtain ⟨e1, he1, g1, g2, -⟩ := (h.W ht).2.2.2.1 j hj
  obtain ⟨e2, he2, g3, -⟩ := (h.W ht).2.2.2.1 o ho
  have g4 := g2 o hjo ho
  rcases he with rfl | rfl <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
    linarith

/-- At most two robots dodge. -/
theorem no_three (h : Cert r x y T) (ht : T ≤ t) {j o q : Fin k} (h1 : o ≠ j) (h2 : q ≠ j)
    (h3 : q ≠ o) (hj : colAt r t j ∈ mvFam) (ho : colAt r t o ∈ mvFam) : colAt r t q ∉ mvFam := by
  intro hq
  obtain ⟨e, he, g, -⟩ := (h.W ht).2.2.2.1 j hj
  have a := opp_side h ht h1 hj ho he g
  have b := opp_side h ht h2 hj hq he g
  have := opp_side h ht h3 ho hq (e := -e) (by rcases he with rfl | rfl <;> norm_num) (by linarith)
  linarith

/-- While two robots dodge, every waiting robot has never moved. -/
theorem never_two (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t)
    {j o : Fin k} (hjo : o ≠ j) (hj : colAt r t j ∈ mvFam) (ho : colAt r t o ∈ mvFam) {w : Fin k}
    (hw : colAt r t w ∈ waitingCol) : Never r T t w := by
  by_contra hn
  have hact : Act r T t w := by
    rcases wait_cases _ hw with g | g
    · exact Or.inr (Or.inr ⟨g, hn⟩)
    · exact Or.inr (Or.inl g)
  have k0 : ∀ c : Col, c ∈ waitingCol → c ∉ mvFam := by decide
  have hwj : j ≠ w := by rintro rfl; exact k0 _ hw hj
  have hwo : o ≠ w := by rintro rfl; exact k0 _ hw ho
  obtain ⟨⟨q, hq, -⟩, -⟩ := (win4 h hadm ht).1
  rcases (hq w hact).2 with K | K
  · obtain ⟨e, he, g, -⟩ := (h.W ht).2.2.2.1 j hj
    have a := opp_side h ht hjo hj ho he g
    have n1 := K.nd j hwj (Or.inl hj)
    have n2 := K.nd o hwo (Or.inl ho)
    rcases he with rfl | rfl <;> rcases K.he with e' | e' <;> rw [e'] at n1 n2 <;>
      exact n1 (by linarith)
  · obtain ⟨e, -, p, hp, hcol, -⟩ := K.fr
    exact ((h.free hadm ht) p hp (Or.inl hcol)).1 j (Or.inl hj)

/-- The robots other than the pivots while a robot dodges. -/
theorem cls_mv (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {j : Fin k}
    (hj : colAt r t j ∈ mvFam) (l : Fin k) (hlx : l ≠ x) (hly : l ≠ y) :
    colAt r t l ∈ waitingCol ∨ colAt r t l ∈ mvFam ∨
      (colAt r t l = cVertex ∧ lpY r x T + 3 ≤ r.posAt t l 1 ∧
        (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x T) ^ 2 =
          radAt r x y t ^ 2) := by
  obtain ⟨-, -, ⟨hrf, -, -, hcir⟩, -⟩ := (h.A ht).2
  have hW := h.W ht
  have hX := dodger_pf hW (Or.inl hj)
  have hPF := (dgw h hadm t).h8 t ht (by omega) ⟨j, PhaseCertPostLookMv.pm_mv_dodge _ hj⟩
  obtain ⟨hEE, -, -, -, -, -, -, -, -, -, -, -, -, hVH⟩ := hW
  have hc : ∀ c : Col, c ∈ restFam → c ≠ cEmove → c ∈ waitingCol ∨ c ∈ mvFam ∨ c = cVertex := by
    decide
  rcases hc _ (hrf l hlx hly) (fun h => (hEE l h).elim hX.1 hX.2) with g | g | g
  · exact Or.inl g
  · exact Or.inr (Or.inl g)
  · refine Or.inr (Or.inr ⟨g, (hVH.1 l (by rw [g]; decide)).1, ?_⟩)
    have := hcir hPF.1 hPF.2 l g
    rw [← this, pc_dist_sq]; simp

/-- The pivots in the coordinates of a side. -/
theorem piv_crd (h : Cert r x y T) (ht : T ≤ t) {e : ℝ} (he : e = 1 ∨ e = -1) {p : Fin k}
    (hp : p = x ∨ p = y) : ∃ f : ℝ, (f = 1 ∨ f = -1) ∧
      e * (r.posAt t p 0 - cxAt r x y t) = f * radAt r x y t ∧ r.posAt t p 1 = lpY r x T ∧
      ∀ l, l ≠ p → (l = x ∨ l = y) →
        e * (r.posAt t l 0 - cxAt r x y t) = -f * radAt r x y t ∧ r.posAt t l 1 = lpY r x T := by
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, -⟩ := (h.A ht).2
  have key : ∃ f : ℝ, (f = 1 ∨ f = -1) ∧
      e * (r.posAt t x 0 - cxAt r x y t) = f * radAt r x y t := by
    unfold cxAt radAt
    rcases abs_choice (r.posAt t x 0 - r.posAt t y 0) with g | g <;> rw [g]
    · exact ⟨e, he, by ring⟩
    · exact ⟨-e, by rcases he with rfl | rfl <;> norm_num, by ring⟩
  obtain ⟨f, hf, g⟩ := key
  have g' : e * (r.posAt t y 0 - cxAt r x y t) = -f * radAt r x y t := by
    have : r.posAt t y 0 - cxAt r x y t = -(r.posAt t x 0 - cxAt r x y t) := by unfold cxAt; ring
    rw [this]; linarith
  rcases hp with rfl | rfl
  · exact ⟨f, hf, g, hyx, fun l h1 h2 => by rw [h2.resolve_left h1]; exact ⟨g', hyy⟩⟩
  · refine ⟨-f, by rcases hf with rfl | rfl <;> norm_num, g', hyy, fun l h1 h2 => ?_⟩
    rw [h2.resolve_right h1]; exact ⟨by rw [neg_neg]; exact g, hyx⟩

/-- **A dodging robot that is not blocked sees both pivots.** -/
theorem sees_piv (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (ht : T ≤ t) {j : Fin k}
    (hid : (r.state t).phase j = .idle)
    (hc : colAt r t j = cMv1 ∨ colAt r t j = cMv2 ∨ colAt r t j = cMv3)
    (hnb : ∀ o, ¬ Blocks r x t j o) {p : Fin k} (hp : p = x ∨ p = y) :
    SeesFatBoundary (r.posAt t) j p := by
  have hA := h.A ht
  have hR := r7 hA
  have hsep := sep_of_inv r t (h.1 t)
  have hj : colAt r t j ∈ mvFam := by rcases hc with g | g | g <;> rw [g] <;> decide
  have hnm : ∀ z, ¬ Mov r t j z := fun z hz => by unfold Mov at hz; rw [hid] at hz; cases hz
  have hxY : r.posAt t x 1 = lpY r x T := (piv_crd h ht (Or.inl rfl) (Or.inl rfl)).choose_spec.2.2.1
  obtain ⟨-, ⟨hpx, hpy, -⟩, -, hD, -⟩ := (h.A ht).2
  have k1 : ∀ c : Col, c ∈ pivFam → c ∉ mvFam := by decide
  have hjp : j ≠ p := by
    rintro rfl; rcases hp with rfl | rfl
    exacts [k1 _ hpx hj, k1 _ hpy hj]
  obtain ⟨e, he, hs, -, hlow⟩ := (h.W ht).2.2.2.1 j hj
  obtain ⟨f, hf, a1, a2, a3⟩ := piv_crd h ht he hp
  have hb : ∀ l, l ≠ j → l ≠ p → (l = x ∨ l = y) ∨ (l ≠ x ∧ l ≠ y) := fun l _ _ => by
    by_cases g : l = x ∨ l = y
    · exact Or.inl g
    · exact Or.inr (not_or.1 g)
  have h34 : ∀ l, (colAt r t l = cMv3 ∨ colAt r t l = cMv4) → lpY r x T + 1 ≤ r.posAt t l 1 :=
    fun l hl => high34 h hadm ht hl
  by_cases h1 : colAt r t j = cMv1
  · have hDL := (hD.2.2.2.1 j h1).1
    have hab : |r.posAt t j 0 - cxAt r x y t| = e * (r.posAt t j 0 - cxAt r x y t) := al_abs he hs
    have hreg := hDL.2
    rw [hab] at hreg
    obtain ⟨g, hRi⟩ := rise_all h hadm ht j (Or.inl hj) (Or.inr h1)
    have hjg := hRi.rs h1 hnm
    by_cases hO : ∃ o, o ≠ j ∧ colAt r t o ∈ mvFam ∧ lpY r x T + 1 ≤ r.posAt t o 1
    · obtain ⟨o, ho1, ho2, ho3⟩ := hO
      have h0 : ∀ q : P, q + !₂[0, (0 : ℝ)] = q := fun q => by ext i; fin_cases i <;> simp
      refine PhaseCertPostLookMv.pm_sees (r.posAt t) j p (hsep j p hjp) fun l l1 l2 z hz => ?_
      refine sight_low (r.posAt t) hsep j p hR he hf a1 a2 hs hreg (Or.inr rfl) l l1 l2 ?_ z
        (by rw [h0, h0]; exact hz)
      rcases hb l l1 l2 with g1 | ⟨g1, g2⟩
      · exact Or.inl (a3 l l2 g1)
      rcases cls_mv h hadm ht hj l g1 g2 with g3 | g3 | ⟨-, g3, -⟩
      · have := (hRi.wt l l1 g3).2.1 (never_two h hadm ht ho1 hj ho2 g3)
        exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by linarith)⟩))
      · have : l = o := by
          by_contra hlo
          exact no_three h ht ho1 l1 hlo hj ho2 g3
        exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by rw [this]; exact ho3)⟩))
      · exact Or.inr (Or.inl g3)
    · push Not at hO
      refine sh_sees (r.posAt t) j p (Or.inl rfl) fun l l1 l2 z hz => ?_
      refine sight_low (r.posAt t) hsep j p hR he hf a1 a2 hs hreg (Or.inl rfl) l l1 l2 ?_ z hz
      rcases hb l l1 l2 with g1 | ⟨g1, g2⟩
      · exact Or.inl (a3 l l2 g1)
      rcases cls_mv h hadm ht hj l g1 g2 with g3 | g3 | ⟨-, g3, -⟩
      · have := (hRi.wt l l1 g3).1
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
      · have g4 := hO l l1 g3
        rcases mv_col _ g3 with g5 | g5 | g5 | g5
        · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
          by_contra hlt
          exact hnb l ⟨l1, Or.inl ⟨h1, Or.inl ⟨g5, not_le.1 hlt⟩⟩⟩
        · exact absurd ⟨l1, Or.inl ⟨h1, Or.inr ⟨g5, by rw [hxY]; exact g4⟩⟩⟩ (hnb l)
        · linarith [h34 l (Or.inl g5)]
        · linarith [h34 l (Or.inr g5)]
      · exact Or.inr (Or.inl g3)
  · have W := dgw h hadm t
    have hc23 := hc.resolve_left h1
    have key : ∃ τ, 3 ≤ e * (r.posAt t j 0 - cxAt r x y t) ∧
        2 * (e * (r.posAt t j 0 - cxAt r x y t)) ≤ radAt r x y t ∧ r.posAt t j 1 = lpY r x T + τ ∧
        (τ = 1 ∨ (3 ≤ τ ∧ τ ≤ radAt r x y t - 4 ∧
          4 * (e * (r.posAt t j 0 - cxAt r x y t)) ^ 2 = radAt r x y t ^ 2 - τ ^ 2)) ∧
        ∀ v, colAt r t v = cVertex → 0 < e * (r.posAt t v 0 - cxAt r x y t) → 3 ≤ τ →
          r.posAt t v 1 ≤ lpY r x T + τ := by
      rcases hc23 with h2 | h3
      · obtain ⟨b1, b2⟩ := PhaseCertPostLookMv.pm_h2 W t ht le_rfl j h2 hid e he hs
        exact ⟨1, by rw [b1], by rw [b1]; linarith, b2, Or.inl rfl, fun _ _ _ g => by norm_num at g⟩
      · obtain ⟨T', hT', -, b⟩ := PhaseCertPostLookMv.pm_h3 W t ht le_rfl j e he h3 hs
        obtain ⟨b1, b2⟩ := b hnm
        have hTl := PhaseCertPostLookMv.pm_top_le W t ht le_rfl j e he hj hs T' hT'
        obtain ⟨c1, c2, c3⟩ := hT'
        obtain ⟨τ, hτ⟩ : ∃ τ, τ = max T' (lpY r x T + 1) - lpY r x T := ⟨_, rfl⟩
        rw [← hτ] at b1
        have hτ' : (τ = 1 ∨ (3 ≤ τ ∧ T' = lpY r x T + τ)) := by
          rcases c3 with g | ⟨v, g1, -, g2⟩
          · left; rw [hτ, g, max_eq_right (by linarith)]; ring
          · right
            have := ((h.W ht).2.2.2.2.2.2.2.2.2.2.2.2.2.1 v (by rw [g1]; decide)).1
            rw [max_eq_left (by linarith)] at hτ
            exact ⟨by linarith, by linarith⟩
        have t0 : 0 ≤ τ ∧ τ ≤ radAt r x y t - 4 := by
          rcases hτ' with g | ⟨g1, g2⟩
          · rw [g]; constructor <;> linarith
          · constructor <;> linarith
        have s1 := PhaseCertPostLookMv.pm_sqrt hR t0.1 t0.2
        have s2 : 0 ≤ radAt r x y t ^ 2 - τ ^ 2 := by nlinarith only [t0.1, t0.2, hR]
        have s3 := Real.sq_sqrt s2
        have s4 : Real.sqrt (radAt r x y t ^ 2 - τ ^ 2) ≤ radAt r x y t := by
          rw [Real.sqrt_le_iff]; exact ⟨by linarith, by linarith [sq_nonneg τ]⟩
        refine ⟨τ, by rw [b1]; linarith, by rw [b1]; linarith, by rw [b2, hτ]; ring, ?_, ?_⟩
        · refine hτ'.imp id fun g => ⟨g.1, t0.2, ?_⟩
          rw [b1]; linear_combination s3
        · intro v g1 g2 g3
          have := c2 v g1 g2
          rcases hτ' with g | ⟨-, g⟩
          · rw [g] at g3; norm_num at g3
          · linarith
    obtain ⟨τ, b1, b2, b3, b4, b5⟩ := key
    refine sh_sees (r.posAt t) j p (Or.inr rfl) fun l l1 l2 z hz => ?_
    refine sight_high (r.posAt t) hsep j p hR he hf a1 a2 b1 b2 b3 b4 l l1 ?_ z hz
    rcases hb l l1 l2 with g1 | ⟨g1, g2⟩
    · exact Or.inl (a3 l l2 g1)
    rcases cls_mv h hadm ht hj l g1 g2 with g3 | g3 | ⟨g3, g4, g5⟩
    · exact Or.inr (Or.inl (by linarith [wait5 hA g3]))
    · have o1 := (opp_side h ht l1 hj g3 he hs).le
      rcases mv_col _ g3 with g5 | g5
      · refine Or.inr (Or.inl ?_)
        rcases (hD.2.2.2.1 l g5).1.2 with g | g <;> linarith [g.1]
      refine Or.inr (Or.inr (Or.inl ⟨o1, ?_⟩))
      by_contra hlt
      have hlt := not_le.1 hlt
      rcases hc23 with h2 | h3
      · have b2' := (PhaseCertPostLookMv.pm_h2 W t ht le_rfl j h2 hid e he hs).2
        rcases g5 with g5 | g5
        · exact hnb l ⟨l1, Or.inr (Or.inl ⟨h2, g5, by rw [hxY]; linarith⟩)⟩
        · linarith [h34 l g5]
      · exact hnb l ⟨l1, Or.inr (Or.inr ⟨h3, g5, hlt⟩)⟩
    · refine Or.inr (Or.inr (Or.inr ⟨g4, ?_, b5 l g3⟩))
      rw [← g5]; linear_combination (r.posAt t l 0 - cxAt r x y t) ^ 2 * sq_sigma he

end

/-! ### Stages in one epoch -/

/-- Positive stage is membership in `mvFam`: `1 ≤ stg c` holds exactly when `c` is a
dodging colour. -/
theorem stg_iff : ∀ c : Col, 1 ≤ stg c ↔ c ∈ mvFam := by decide
/-- No colour has stage above `4`: the largest stage is that of `cMv4`. -/
theorem stg_le : ∀ c : Col, stg c ≤ 4 := by decide
/-- A colour outside `mvFam` has stage `0`, the stage assigned to non-dodging colours. -/
theorem stg_zero : ∀ c : Col, c ∉ mvFam → stg c = 0 := by decide
/-- Stage `3` identifies the colour: if `stg c = 3` then `c = cMv3`. -/
theorem stg_three : ∀ c : Col, stg c = 3 → c = cMv3 := by decide
/-- Stage `4` identifies the colour: if `stg c = 4` then `c = cMv4`. -/
theorem stg_four : ∀ c : Col, stg c = 4 → c = cMv4 := by decide
/-- The stage of a dodging colour determines the colour: if `c ∈ mvFam` and `stg c' = stg c`, then `c' = c`. The stages `1`, `2`, `3` and `4` are distinct, for `cMv1`, `cMv2`, `cMv3` and `cMv4` respectively. -/
theorem stg_inj : ∀ c c' : Col, c ∈ mvFam → stg c' = stg c → c' = c := by decide
/-- A colour in the first three dodging stages has stage at most `3`: if `c = cMv1`, `c = cMv2` or `c = cMv3`, then `stg c ≤ 3` (in fact `stg c` is `1`, `2` or `3` respectively). -/
theorem stg_low : ∀ c : Col, (c = cMv1 ∨ c = cMv2 ∨ c = cMv3) → stg c ≤ 3 := by decide

section

variable {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {d : PlaneEventCrash r}
  {x y : Fin k} {T t₁ U : ℕ}

/-- No robot is placed between `t₁` and `U`. -/
def NoPl {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t₁ U : ℕ) : Prop :=
  ∀ v, t₁ ≤ v → v ≤ U → placedN r v ≤ placedN r t₁

/-- A dodging robot that later becomes a vertex increases the placed count. With `hadm : RunAdmitted bhagatProg inst r d`, `hvw : v ≤ w`, `h1 : colAt r v l ∈ mvFam` and `h2 : colAt r w l = cVertex`, the number placed has strictly grown: `placedN r v < placedN r w`. -/
theorem pl_gain (hadm : RunAdmitted bhagatProg inst r d) {v w : ℕ} (hvw : v ≤ w) {l : Fin k}
    (h1 : colAt r v l ∈ mvFam) (h2 : colAt r w l = cVertex) : placedN r v < placedN r w := by
  refine Finset.card_lt_card ⟨fun q hq => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact PhaseCertNoDead.v_stay inst r d hadm v q hq w hvw
  · have := hs (Finset.mem_filter.2 ⟨Finset.mem_univ l, by rw [h2]; decide⟩)
    exact absurd (Finset.mem_filter.1 this).2
      ((by decide : ∀ c : Col, c ∈ mvFam → c ∉ ({cVertex, cEmove} : Finset Col)) _ h1)

/-- While no robot is placed, a dodging robot keeps dodging and its stage does not fall. -/
theorem keep (hadm : RunAdmitted bhagatProg inst r d) (hN : NoPl r t₁ U) {v w : ℕ} (h1 : t₁ ≤ v)
    (hvw : v ≤ w) (hw : w ≤ U) {l : Fin k} (hl : colAt r v l ∈ mvFam) :
    colAt r w l ∈ mvFam ∧ stg (colAt r v l) ≤ stg (colAt r w l) := by
  induction w, hvw using Nat.le_induction with
  | base => exact ⟨hl, le_rfl⟩
  | succ w hvw ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases col_step hadm i1 with g | ⟨g1, g2⟩
    · have a := pl_gain hadm (by omega : w ≤ w + 1) i1 g
      have b := placedN_mono (r := r) hadm (h1.trans hvw)
      have := hN (w + 1) (by omega) hw
      omega
    · exact ⟨g1, i2.trans g2⟩

/-- Stages do not fall while no robot is placed. With `hadm : RunAdmitted bhagatProg inst r d`, `hN : NoPl r t₁ U`, `h1 : t₁ ≤ v`, `hvw : v ≤ w` and `hw : w ≤ U`, robot `l`'s stage at `w` is at least its stage at `v`: `stg (colAt r v l) ≤ stg (colAt r w l)`. -/
theorem stg_mono (hadm : RunAdmitted bhagatProg inst r d) (hN : NoPl r t₁ U) {v w : ℕ} (h1 : t₁ ≤ v)
    (hvw : v ≤ w) (hw : w ≤ U) (l : Fin k) : stg (colAt r v l) ≤ stg (colAt r w l) := by
  by_cases hl : colAt r v l ∈ mvFam
  · exact (keep hadm hN h1 hvw hw hl).2
  · rw [stg_zero _ hl]; exact Nat.zero_le _

/-- An unblocked *Look* at `h1`, `h2` or `h3` shows two pivots on one line, in either frame. -/
theorem two_piv (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {m : ℕ} (hm : T ≤ m)
    {l : Fin k} (hid : (r.state m).phase l = .idle)
    (hc : colAt r m l = cMv1 ∨ colAt r m l = cMv2 ∨ colAt r m l = cMv3)
    (hnb : ∀ o, ¬ Blocks r x m l o) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    TwoPiv (flipO σ (viewAt r m l)) ∧ pivs (flipO σ (viewAt r m l)) =
      {(flipX σ (r.posAt m x), colAt r m x), (flipX σ (r.posAt m y), colAt r m y)} := by
  have g := ov_two (h.A hm) (h.only m) hσ
    (vw_psight (r := r) (x := x) (y := y) (t := m) (i := l) σ
      fun q hq => Or.inr (sees_piv h hadm hm hid hc hnb hq))
  exact ⟨g.1, g.2.2.2.2⟩

/-- **One epoch**: a dodging robot reaches the next stage, or it looks and is blocked. -/
theorem epoch_go (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (hT : T ≤ t₁)
    (hN : NoPl r t₁ U) {a b : ℕ} (ha : t₁ ≤ a) (hb : b ≤ U) (hep : r.EpochOn d.crashedᶜ a b) {l : Fin k}
    (hl : colAt r a l ∈ mvFam) : ∃ m, a ≤ m ∧ m < b ∧ r.ev m = .look l ∧ (r.state m).phase l = .idle ∧
      colAt r m l ∈ mvFam ∧ (stg (colAt r m l) < stg (colAt r b l) ∨
        ((colAt r m l = cMv1 ∨ colAt r m l = cMv2 ∨ colAt r m l = cMv3) ∧
          ∃ o, Blocks r x m l o)) := by
  obtain ⟨m, c, h1, h2, h3, h4, h5, h6, h7⟩ := fresh_cycle hadm hep l
  obtain ⟨g1, g2⟩ := keep hadm hN ha h1 (by omega) hl
  refine ⟨m, h1, by omega, h4, h5, g1, ?_⟩
  by_cases hB : (colAt r m l = cMv1 ∨ colAt r m l = cMv2 ∨ colAt r m l = cMv3) ∧ ∃ o, Blocks r x m l o
  · exact Or.inr hB
  left
  obtain ⟨σ, hσ, e1, -⟩ := compute_out hadm h6 h7
  have e1' : colAt r (c + 1) l =
    (bRule (flipX σ (r.posAt m l)) (colAt r m l) (flipO σ (viewAt r m l))).1 := e1
  have hT' : colAt r m l = cMv4 ∨ TwoPiv (flipO σ (viewAt r m l)) := by
    rcases mv_col _ g1 with g | g | g | g
    · exact Or.inr (two_piv h hadm (by omega) h5 (Or.inl g) (fun o ho => hB ⟨Or.inl g, o, ho⟩) hσ).1
    · exact Or.inr (two_piv h hadm (by omega) h5 (Or.inr (Or.inl g))
        (fun o ho => hB ⟨Or.inr (Or.inl g), o, ho⟩) hσ).1
    · exact Or.inr (two_piv h hadm (by omega) h5 (Or.inr (Or.inr g))
        (fun o ho => hB ⟨Or.inr (Or.inr g), o, ho⟩) hσ).1
    · exact Or.inl g
  rcases rule_go _ _ _ g1 hT' with g | ⟨g, g'⟩
  · exfalso
    have a1 := pl_gain hadm (by omega : m ≤ c + 1) g1 (e1'.trans g)
    have a2 := placedN_mono (r := r) hadm (ha.trans h1)
    have := hN (c + 1) (by omega) (by omega)
    omega
  · rw [← e1'] at g g'
    exact g'.trans_le (keep hadm hN (by omega) (by omega : c + 1 ≤ b) hb g).2

/-- Two robots at `h1`, or two robots at `h2`, do not block each other. -/
theorem clash (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) {l o : Fin k} {m m' : ℕ}
    (hm : T ≤ m) (hlt : m < m') {c : Col} (hc : c = cMv1 ∨ c = cMv2)
    (hl : ∀ v, m ≤ v → v ≤ m' → colAt r v l = c) (ho : ∀ v, m ≤ v → v ≤ m' → colAt r v o = c)
    (hid : (r.state m).phase l = .idle) (hB : Blocks r x m l o) (hB' : Blocks r x m' o l) : False := by
  have hrest := (rest_keep hadm (hc.imp id Or.inl) hid hl m' hlt.le le_rfl).1
  have l0 := hl m le_rfl hlt.le
  have l1 := hl m' hlt.le le_rfl
  have o0 := ho m le_rfl hlt.le
  have o1 := ho m' hlt.le le_rfl
  obtain ⟨-, hB⟩ := hB
  obtain ⟨-, hB'⟩ := hB'
  rw [l0, o0] at hB
  rw [l1, o1] at hB'
  rcases hc with rfl | rfl
  · have n1 : ∀ p q : Prop, ((cMv1 = cMv1 ∧ ((cMv1 = cMv1 ∧ p) ∨ (cMv1 = cMv2 ∧ q))) → p) := by
      rintro p q ⟨-, ⟨-, g⟩ | ⟨g, -⟩⟩
      · exact g
      · exact absurd g (by decide)
    have g1 : r.posAt m l 1 < r.posAt m o 1 := by
      rcases hB with g | ⟨g, -⟩ | ⟨g, -⟩
      · exact n1 _ _ g
      all_goals exact absurd g (by decide)
    have g2 : r.posAt m' o 1 < r.posAt m' l 1 := by
      rcases hB' with g | ⟨g, -⟩ | ⟨g, -⟩
      · exact n1 _ _ g
      all_goals exact absurd g (by decide)
    have := mv1_up h hadm hm ho m' hlt.le le_rfl
    rw [hrest] at g2; linarith
  · have g2 : r.posAt m' l 1 < r.posAt m' x 1 + 1 := by
      rcases hB' with ⟨g, -⟩ | ⟨-, -, g⟩ | ⟨g, -⟩
      · exact absurd g (by decide)
      · exact g
      · exact absurd g (by decide)
    obtain ⟨e, he, hs, -⟩ := (h.W hm).2.2.2.1 l (by rw [l0]; decide)
    have g3 := (PhaseCertPostLookMv.pm_h2 (dgw h hadm m) m hm le_rfl l l0 hid e he hs).2
    have g4 : r.posAt m' x 1 = lpY r x T :=
      (piv_crd h (by omega) (Or.inl rfl) (Or.inl rfl)).choose_spec.2.2.1
    rw [hrest, g3, g4] at g2; exact lt_irrefl _ g2

/-- Mutual blocks happen at equal stages only. -/
theorem blocks_both {c c' : Col} {p q p' q' s s' u u' : Prop}
    (h : (c = cMv1 ∧ ((c' = cMv1 ∧ p) ∨ (c' = cMv2 ∧ q))) ∨ (c = cMv2 ∧ c' = cMv2 ∧ s) ∨
      (c = cMv3 ∧ (c' = cMv2 ∨ c' = cMv3 ∨ c' = cMv4) ∧ u))
    (h' : (c' = cMv1 ∧ ((c = cMv1 ∧ p') ∨ (c = cMv2 ∧ q'))) ∨ (c' = cMv2 ∧ c = cMv2 ∧ s') ∨
      (c' = cMv3 ∧ (c = cMv2 ∨ c = cMv3 ∨ c = cMv4) ∧ u')) :
    c' = c ∧ (c = cMv1 ∨ c = cMv2 ∨ c = cMv3) := by
  have key : ∀ c c' : Col,
      ((c = cMv1 ∧ (c' = cMv1 ∨ c' = cMv2)) ∨ (c = cMv2 ∧ c' = cMv2) ∨
        (c = cMv3 ∧ (c' = cMv2 ∨ c' = cMv3 ∨ c' = cMv4))) →
      ((c' = cMv1 ∧ (c = cMv1 ∨ c = cMv2)) ∨ (c' = cMv2 ∧ c = cMv2) ∨
        (c' = cMv3 ∧ (c = cMv2 ∨ c = cMv3 ∨ c = cMv4))) →
      c' = c ∧ (c = cMv1 ∨ c = cMv2 ∨ c = cMv3) := by decide
  exact key c c' (h.imp (fun g => ⟨g.1, g.2.imp And.left And.left⟩)
      (Or.imp (fun g => ⟨g.1, g.2.1⟩) fun g => ⟨g.1, g.2.1⟩))
    (h'.imp (fun g => ⟨g.1, g.2.imp And.left And.left⟩)
      (Or.imp (fun g => ⟨g.1, g.2.1⟩) fun g => ⟨g.1, g.2.1⟩))

/-- **One epoch without progress**: two robots at stage 3. -/
theorem epoch_stuck (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (hT : T ≤ t₁)
    (hN : NoPl r t₁ U) {a b : ℕ} (ha : t₁ ≤ a) (hb : b ≤ U) (hep : r.EpochOn d.crashedᶜ a b) {l : Fin k}
    (hl : colAt r a l ∈ mvFam) (heq : ∀ q, stg (colAt r b q) = stg (colAt r a q)) :
    ∃ o, o ≠ l ∧ colAt r a l = cMv3 ∧ colAt r a o = cMv3 := by
  have hab : a ≤ b := hep.1
  have hst : ∀ q v, a ≤ v → v ≤ b → stg (colAt r v q) = stg (colAt r a q) := by
    intro q v g1 g2
    have e1 := stg_mono hadm hN ha g1 (by omega) q
    have e2 := stg_mono hadm hN (by omega) g2 hb q
    have := heq q; omega
  have hcol : ∀ q, colAt r a q ∈ mvFam → ∀ v, a ≤ v → v ≤ b → colAt r v q = colAt r a q :=
    fun q hq v g1 g2 => stg_inj _ _ hq (hst q v g1 g2)
  have hback : ∀ q v, a ≤ v → v ≤ b → colAt r v q ∈ mvFam → colAt r a q ∈ mvFam := by
    intro q v g1 g2 g
    rw [← stg_iff] at g ⊢; rw [← hst q v g1 g2]; exact g
  obtain ⟨m, m1, m2, m3, m4, -, m6⟩ := epoch_go h hadm hT hN ha hb hep hl
  obtain ⟨-, o, hB⟩ := m6.resolve_left (by
    rw [hst l m m1 m2.le, heq l]; exact lt_irrefl _)
  obtain ⟨hol, hom⟩ := blocks_mv hB
  have hoa := hback o m m1 m2.le hom
  obtain ⟨n, n1, n2, n3, n4, -, n6⟩ := epoch_go h hadm hT hN ha hb hep hoa
  obtain ⟨-, q, hB'⟩ := n6.resolve_left (by
    rw [hst o n n1 n2.le, heq o]; exact lt_irrefl _)
  obtain ⟨hqo, hqm⟩ := blocks_mv hB'
  obtain rfl : q = l := by
    by_contra hql
    exact no_three h (by omega : T ≤ n) hol hql hqo (by rw [hcol l hl n n1 n2.le]; exact hl)
      (by rw [hcol o hoa n n1 n2.le]; exact hoa) hqm
  have b1 := hB.2
  have b2 := hB'.2
  rw [hcol q hl m m1 m2.le, hcol o hoa m m1 m2.le] at b1
  rw [hcol q hl n n1 n2.le, hcol o hoa n n1 n2.le] at b2
  obtain ⟨c1, c2⟩ := blocks_both b1 b2
  have hmn : m ≠ n := by
    rintro rfl; rw [m3] at n3; injection n3 with e; exact hol e.symm
  have fin : (colAt r a q = cMv1 ∨ colAt r a q = cMv2) → False := by
    intro hc
    rcases lt_or_gt_of_ne hmn with g | g
    · exact clash h hadm (by omega) g hc (fun v g1 g2 => hcol q hl v (by omega) (by omega))
        (fun v g1 g2 => (hcol o hoa v (by omega) (by omega)).trans c1) m4 hB hB'
    · exact clash h hadm (by omega) g hc
        (fun v g1 g2 => (hcol o hoa v (by omega) (by omega)).trans c1)
        (fun v g1 g2 => hcol q hl v (by omega) (by omega)) n4 hB' hB
  have c3 : colAt r a q = cMv3 := by
    rcases c2 with g | g | g
    · exact (fin (Or.inl g)).elim
    · exact (fin (Or.inr g)).elim
    · exact g
  exact ⟨o, hol, c3, c1.trans c3⟩

/-- **Two epochs with two robots at stage 3**: one of them reaches stage 4. -/
theorem epoch_pair (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (hT : T ≤ t₁)
    (hN : NoPl r t₁ U) {a b c : ℕ} (ha : t₁ ≤ a) (hc : c ≤ U) (hep : r.EpochOn d.crashedᶜ a b)
    (hep' : r.EpochOn d.crashedᶜ b c) {l o : Fin k} (hol : o ≠ l) (hl : colAt r a l = cMv3)
    (ho : colAt r a o = cMv3) : ∃ q, stg (colAt r c q) = 4 := by
  by_contra! hno
  have hab : a ≤ b := hep.1
  have hbc : b ≤ c := hep'.1
  have k3 : cMv3 ∈ mvFam := by decide
  have s3 : stg cMv3 = 3 := by decide
  have hst : ∀ q, colAt r a q = cMv3 → ∀ v, a ≤ v → v ≤ c → colAt r v q = cMv3 := by
    intro q hq v g1 g2
    have e1 := stg_mono hadm hN ha g1 (by omega) q
    have e2 := stg_mono hadm hN (by omega) g2 hc q
    have e3 := hno q
    have e4 := stg_le (colAt r c q)
    rw [hq, s3] at e1
    exact stg_three _ (by omega)
  have hrest : ∀ q, colAt r a q = cMv3 → ∀ v, b ≤ v → v ≤ c → r.posAt v q = r.posAt b q := by
    intro q hq v g1 g2
    obtain ⟨m, m1, m2, -, m4, -⟩ := epoch_go h hadm hT hN ha (by omega) hep (by rw [hq]; exact k3)
    have key := rest_keep hadm (Or.inr (Or.inr rfl)) m4 (b := c)
      (fun v g1 g2 => hst q hq v (by omega) g2)
    rw [(key v (by omega) g2).1, (key b m2.le hbc).1]
  have hlow : ∀ q q', q' ≠ q → colAt r a q = cMv3 → colAt r a q' = cMv3 →
      r.posAt b q' 1 < r.posAt b q 1 := by
    intro q q' hqq hq hq'
    obtain ⟨m, m1, m2, -, -, -, m6⟩ := epoch_go h hadm hT hN (by omega) hc hep'
      (l := q) (by rw [hst q hq b hab hbc]; exact k3)
    obtain ⟨-, w, hB⟩ := m6.resolve_left (by
      rw [hst q hq m (by omega) m2.le, hst q hq c (by omega) le_rfl]; exact lt_irrefl _)
    obtain ⟨hwq, hwm⟩ := blocks_mv hB
    obtain rfl : w = q' := by
      by_contra hw
      exact no_three h (by omega : T ≤ m) hqq hwq hw (by rw [hst q hq m (by omega) m2.le]; exact k3)
        (by rw [hst q' hq' m (by omega) m2.le]; exact k3) hwm
    have b1 := hB.2
    rw [hst q hq m (by omega) m2.le] at b1
    rcases b1 with ⟨g, -⟩ | ⟨g, -⟩ | ⟨-, -, g⟩
    · exact absurd g (by decide)
    · exact absurd g (by decide)
    · rwa [hrest q hq m m1 m2.le, hrest w hq' m m1 m2.le] at g
  exact lt_asymm (hlow l o hol hl ho) (hlow o l hol.symm ho hl)

/-- A robot at stage 4 is placed within one epoch. -/
theorem epoch_last (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (hT : T ≤ t₁)
    (hN : NoPl r t₁ U) {a b : ℕ} (ha : t₁ ≤ a) (hb : b ≤ U) (hep : r.EpochOn d.crashedᶜ a b) {l : Fin k}
    (hl : stg (colAt r a l) = 4) : False := by
  have hl' : colAt r a l ∈ mvFam := (stg_iff _).1 (by omega)
  obtain ⟨m, m1, m2, -, -, -, m6⟩ := epoch_go h hadm hT hN ha hb hep hl'
  have e1 := stg_mono hadm hN ha m1 (by omega) l
  rcases m6 with g | ⟨g, -⟩
  · have := stg_le (colAt r b l); omega
  · have := stg_low _ g; omega

/-- The sum of the stages. -/
noncomputable def Phi {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : ℕ :=
  ∑ q, stg (colAt r t q)

/-- A robot at stage 4, or two robots at stage 3. -/
def Late {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  (∃ q, stg (colAt r t q) = 4) ∨ ∃ l o, o ≠ l ∧ colAt r t l = cMv3 ∧ colAt r t o = cMv3

/-- `Late` is preserved while no robot is placed. With `hadm : RunAdmitted bhagatProg inst r d`, `hN : NoPl r t₁ U`, `h1 : t₁ ≤ v`, `hvw : v ≤ w`, `hw : w ≤ U` and `h : Late r v` — some robot at stage `4`, or two distinct robots showing `cMv3` — the same holds at `w`: `Late r w`. -/
theorem late_mono (hadm : RunAdmitted bhagatProg inst r d) (hN : NoPl r t₁ U) {v w : ℕ} (h1 : t₁ ≤ v)
    (hvw : v ≤ w) (hw : w ≤ U) (h : Late r v) : Late r w := by
  have k3 : stg cMv3 = 3 := by decide
  rcases h with ⟨q, hq⟩ | ⟨l, o, hol, hl, ho⟩
  · have := stg_mono hadm hN h1 hvw hw q
    have := stg_le (colAt r w q)
    exact Or.inl ⟨q, by omega⟩
  · have e1 := stg_mono hadm hN h1 hvw hw l
    have e2 := stg_mono hadm hN h1 hvw hw o
    rw [hl, k3] at e1; rw [ho, k3] at e2
    by_cases f1 : stg (colAt r w l) = 4
    · exact Or.inl ⟨l, f1⟩
    by_cases f2 : stg (colAt r w o) = 4
    · exact Or.inl ⟨o, f2⟩
    have := stg_le (colAt r w l)
    have := stg_le (colAt r w o)
    exact Or.inr ⟨l, o, hol, stg_three _ (by omega), stg_three _ (by omega)⟩

/-- `n` epochs: `Late`, or the sum of the stages has grown by `n`. -/
theorem phi_grow (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (hT : T ≤ t₁)
    (hN : NoPl r t₁ U) {l : Fin k} : ∀ (n a b : ℕ), t₁ ≤ a → b ≤ U → r.EpochsOn d.crashedᶜ n a b →
      colAt r a l ∈ mvFam → Late r b ∨ n + Phi r a ≤ Phi r b := by
  have mono : ∀ v w, t₁ ≤ v → v ≤ w → w ≤ U → Phi r v ≤ Phi r w := fun v w g1 g2 g3 =>
    Finset.sum_le_sum fun q _ => stg_mono hadm hN g1 g2 g3 q
  intro n
  induction n with
  | zero =>
    intro a b ha hb hep _
    have hab : a ≤ b := hep
    have := mono a b ha hab hb
    exact Or.inr (by omega)
  | succ n ih =>
    intro a b ha hb hep hl
    obtain ⟨w, hw, hr⟩ := hep
    have haw : a ≤ w := hw.1
    have hwb := ep_le _ _ _ _ hr
    rcases ih w b (by omega) hb hr (keep hadm hN ha haw (by omega) hl).1 with g | g
    · exact Or.inl g
    by_cases heq : ∀ q, stg (colAt r w q) = stg (colAt r a q)
    · obtain ⟨o, h1, h2, h3⟩ := epoch_stuck h hadm hT hN ha (by omega) hw hl heq
      exact Or.inl (late_mono hadm hN ha (by omega) hb (Or.inr ⟨l, o, h1, h2, h3⟩))
    · push Not at heq
      obtain ⟨q, hq⟩ := heq
      have : Phi r a < Phi r w := Finset.sum_lt_sum
        (fun q _ => stg_mono hadm hN ha haw (by omega) q)
        ⟨q, Finset.mem_univ q, lt_of_le_of_ne (stg_mono hadm hN ha haw (by omega) q) (Ne.symm hq)⟩
      exact Or.inr (by omega)

/-- A large total stage forces `Late`. With `h : Cert r x y T`, `ht : T ≤ t`, `hl : colAt r t l ∈ mvFam` and `hP : 6 ≤ Phi r t` (the sum of all robots' stages at `t`), some robot is at stage `4` or two distinct robots show `cMv3`: `Late r t`. -/
theorem late_of_phi (h : Cert r x y T) {t : ℕ} (ht : T ≤ t) {l : Fin k} (hl : colAt r t l ∈ mvFam)
    (hP : 6 ≤ Phi r t) : Late r t := by
  by_cases ho : ∃ o, o ≠ l ∧ colAt r t o ∈ mvFam
  · obtain ⟨o, hol, ho⟩ := ho
    have hs : Phi r t = stg (colAt r t l) + stg (colAt r t o) := by
      unfold Phi
      rw [← Finset.sum_pair (f := fun q => stg (colAt r t q)) hol.symm]
      refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => stg_zero _ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      exact no_three h ht hol hq.1 hq.2 hl ho
    have := stg_le (colAt r t l)
    have := stg_le (colAt r t o)
    by_cases f1 : stg (colAt r t l) = 4
    · exact Or.inl ⟨l, f1⟩
    by_cases f2 : stg (colAt r t o) = 4
    · exact Or.inl ⟨o, f2⟩
    exact Or.inr ⟨l, o, hol, stg_three _ (by omega), stg_three _ (by omega)⟩
  · push Not at ho
    have hs : Phi r t = stg (colAt r t l) :=
      Finset.sum_eq_single l (fun q _ hq => stg_zero _ (ho q hq)) (fun g => absurd (Finset.mem_univ l) g)
    have := stg_le (colAt r t l)
    omega

/-- **`8` epochs place a robot** once one dodges. -/
theorem mv_cert (h : Cert r x y T) (hadm : RunAdmitted bhagatProg inst r d) (hT : T ≤ t₁) {l : Fin k}
    (hl : colAt r t₁ l ∈ mvFam) {u : ℕ} (hu : t₁ ≤ u) (hep : r.EpochsOn d.crashedᶜ 8 u U) :
    ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ placedN r t₁ < placedN r t' := by
  by_contra! hcon
  have hN : NoPl r t₁ U := hcon
  obtain ⟨u1, e1, e2⟩ := ep_split (r := r) d.crashedᶜ 5 3 u U hep
  obtain ⟨u2, e3, u3, e4, u4, e5, e6⟩ := e2
  have l1 := ep_le _ _ _ _ e1
  have l3 : u1 ≤ u2 := e3.1
  have l4 : u2 ≤ u3 := e4.1
  have l5 : u3 ≤ u4 := e5.1
  have l6 : u4 ≤ U := e6
  have hlu := (keep hadm hN le_rfl hu (by omega) hl).1
  have hl1 := (keep hadm hN le_rfl (hu.trans l1) (by omega) hl).1
  have hP0 : 1 ≤ Phi r u := ((stg_iff _).2 hlu).trans
    (Finset.single_le_sum (f := fun q => stg (colAt r u q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  have hL : Late r u1 := by
    rcases phi_grow h hadm hT hN 5 u u1 hu (by omega) e1 hlu with g | g
    · exact g
    · exact late_of_phi h (by omega) hl1 (by omega)
  have h4 : ∃ q, stg (colAt r u3 q) = 4 := by
    rcases hL with ⟨q, hq⟩ | ⟨a, o, h1, h2, h3⟩
    · have := stg_mono hadm hN (by omega : t₁ ≤ u1) (l3.trans l4) (by omega) q
      have := stg_le (colAt r u3 q)
      exact ⟨q, by omega⟩
    · exact epoch_pair h hadm hT hN (by omega) (by omega) e3 e4 h1 h2 h3
  obtain ⟨q, hq⟩ := h4
  exact epoch_last h hadm hT hN (by omega) l6 e5 hq

end

/-! ### The statements for the pivots `a`, `b` of `ReadyW` -/

/-- Flipping a view by `1` leaves it unchanged: for every `O : Finset (P × Col)`, `flipO 1 O = O`, since `flipX 1` fixes every position and the colour is unchanged. -/
theorem flipO_one (O : Finset (P × Col)) : flipO 1 O = O := by
  have : (fun z : P × Col => (flipX 1 z.1, z.2)) = id := by
    funext z
    refine Prod.ext ?_ rfl
    ext i; fin_cases i
    · exact (flip_apply0 _ _).trans (one_mul _)
    · exact flip_apply1 _ _
  show O.image (fun z : P × Col => (flipX 1 z.1, z.2)) = O
  rw [this, Finset.image_id]

/-- **Target 1, at the *Look***. After `ReadyW`, an idle robot `j` at `h1`, `h2` or `h3` (`cMv1`, `cMv2`,
`cMv3`) sees both pivots and its view shows exactly two pivots, on one line; or a robot `o` blocks it
(`Blocks`), which dodges on the opposite side, and which is moving if it shows `cMv2` and `j` is at `h1` or `h2`. -/
theorem mv_sees_or_blocked
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀) (s : ℕ) (hs : t₀ ≤ s) (j : Fin k)
    (hid : (r.state s).phase j = .idle)
    (hc : colAt r s j = cMv1 ∨ colAt r s j = cMv2 ∨ colAt r s j = cMv3) :
    (SeesFatBoundary (r.posAt s) j a ∧ SeesFatBoundary (r.posAt s) j b ∧
      (pivs (viewAt r s j)).card = 2 ∧
      ∀ p ∈ pivs (viewAt r s j), ∀ q ∈ pivs (viewAt r s j), p.1 1 = q.1 1) ∨
    ∃ o, Blocks r a s j o ∧
      (r.posAt s j 0 - cxAt r a b s) * (r.posAt s o 0 - cxAt r a b s) < 0 ∧
      (colAt r s o = cMv2 → colAt r s j ≠ cMv3 → ∃ z, (r.state s).phase o = .moving z) := by
  obtain ⟨x, y, T, hT, h, ho⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
  have hTs := hT.trans hs
  obtain ⟨-, ⟨-, -, hyx, hyy, -⟩, -, hD, -⟩ := (h.A hTs).2
  have hax : r.posAt s a 1 = r.posAt s x 1 := by
    rcases ho.pl with e | e <;> rw [e]
    rw [hyx, hyy]
  have hcx : cxAt r a b s = cxAt r x y s := by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · unfold cxAt; ring
  have hj : colAt r s j ∈ mvFam := by rcases hc with g | g | g <;> rw [g] <;> decide
  by_cases hB : ∃ o, Blocks r x s j o
  · right
    obtain ⟨o, hB⟩ := hB
    obtain ⟨hoj, hom⟩ := blocks_mv hB
    have hlow : colAt r s o = cMv2 → colAt r s j ≠ cMv3 → r.posAt s o 1 ≠ lpY r x T + 1 := by
      intro g g0 e
      obtain ⟨-, hB⟩ := hB
      rw [hyx, e, g] at hB
      rcases hB with ⟨-, ⟨g, -⟩ | ⟨-, g⟩⟩ | ⟨-, -, g⟩ | ⟨g3, -, g⟩
      · exact absurd g (by decide)
      · exact lt_irrefl _ g
      · exact lt_irrefl _ g
      · exact g0 g3
    refine ⟨o, ?_, ?_, fun g g0 => ?_⟩
    · unfold Blocks at hB ⊢; rw [hax]; exact hB
    · obtain ⟨e, he, hsd, -⟩ := (h.W hTs).2.2.2.1 j hj
      have := opp_side h hTs hoj hj hom he hsd
      rw [hcx]
      rcases he with rfl | rfl <;> nlinarith only [hsd, this]
    · by_contra! hno
      obtain ⟨e, -, -, -, g3⟩ := hD.2.2.2.2.1 o g
      refine hlow g g0 ?_
      rw [g3 hno]; exact dg_v1 _ _
  · left
    push Not at hB
    have g1 := fun {p} => sees_piv h hadm hTs hid hc hB (p := p)
    obtain ⟨g2, g3⟩ := two_piv h hadm hTs hid hc hB (Or.inl rfl)
    rw [flipO_one] at g2 g3
    refine ⟨g1 ho.pl, g1 ho.pr, g2.1, ?_⟩
    have key : ∀ p ∈ pivs (viewAt r s j), p.1 1 = lpY r x T := by
      intro p hp
      rw [g3, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact (flip_apply1 _ _).trans hyx
      · exact (flip_apply1 _ _).trans hyy
    exact fun p hp q hq => (key p hp).trans (key q hq).symm

/-- **Target 1, in the form of the stub `PlaceMvSees.mv_sees`** (which is false, #3603): the snapshot
held by a robot that looked at `h1`, `h2` or `h3` shows exactly two pivots, on one line; or a robot
`o` blocked it at the time `m` of that *Look*. -/
theorem mv_sees
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀) (s : ℕ) (hs : t₀ ≤ s) (l : Fin k)
    (a' : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state s).phase l = .looked a' cf)
    (hc : (cf l).2 = cMv1 ∨ (cf l).2 = cMv2 ∨ (cf l).2 = cMv3) :
    ((pivs (gviewF cf l)).card = 2 ∧
      ∀ p ∈ pivs (gviewF cf l), ∀ q ∈ pivs (gviewF cf l), p.1 1 = q.1 1) ∨
    ∃ m o, t₀ ≤ m ∧ m < s ∧ r.ev m = .look l ∧ cf = (r.state m).seen ∧ Blocks r a m l o ∧
      (r.posAt m l 0 - cxAt r a b m) * (r.posAt m o 0 - cxAt r a b m) < 0 ∧
      (colAt r m o = cMv2 → colAt r m l ≠ cMv3 → ∃ z, (r.state m).phase o = .moving z) := by
  rcases snap_since r t₀ s hs l a' cf hph with ⟨m, h1, h2, h3, h4, h5, -⟩ | ⟨h1, -⟩
  · subst h5
    rcases mv_sees_or_blocked k inst hk hinj hfat r d hadm a b t₀ hR m h1 l h4 hc with
      ⟨-, -, g1, g2⟩ | ⟨o, g1, g2, g3⟩
    · exact Or.inl ⟨g1, g2⟩
    · exact Or.inr ⟨m, o, h1, h2, h3, rfl, g1, g2, g3⟩
  · exfalso
    have e : (cf l).2 = colAt r t₀ l := congrArg Prod.snd (si_looked r t₀ l a' cf h1).2
    rw [e] at hc
    rcases readyW_cols hR l with g | g | g <;> rw [g] at hc <;> exact absurd hc (by decide)

/-- **Target 2: `PlaceMv.mv_finish` with `8` epochs in place of `10`.** -/
theorem mv_finish
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀) (t₁ : ℕ) (ht₁ : t₀ ≤ t₁) (l : Fin k)
    (hl : colAt r t₁ l = cMv1 ∨ colAt r t₁ l = cMv2 ∨ colAt r t₁ l = cMv3 ∨ colAt r t₁ l = cMv4) :
    ∀ u U, t₁ ≤ u → r.EpochsOn d.crashedᶜ 8 u U →
      ∃ t', t₁ ≤ t' ∧ t' ≤ U ∧ placedN r t₁ < placedN r t' := by
  intro u U hu hep
  obtain ⟨x, y, T, hT, h, -⟩ := live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
  exact mv_cert h hadm (hT.trans ht₁) (by rcases hl with g | g | g | g <;> rw [g] <;> decide) hu hep

/-- The open Prop of `PlaceHBlockDesign`, with its `10` epochs. -/
theorem mvFinish : MvFinish := by
  intro k inst hk hinj hfat r d hadm a b _ t₀ hR t₁ ht₁ l hl u U hu hep
  obtain ⟨w, e1, e2⟩ := ep_split (r := r) d.crashedᶜ 8 2 u U hep
  obtain ⟨t', g1, g2, g3⟩ := mv_finish k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ l hl u w hu e1
  exact ⟨t', g1, g2.trans (ep_le _ _ _ _ e2), g3⟩

/-- **`Place.place_step` from `SelSight`** (`41` epochs, statement unchanged); superseded by `AlignSelDesign.place_step`, which does not need `SelSight`. -/
theorem place_step (hS : SelSight)
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : PhaseCertificate.ReadyW r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placedN r t < k - 2) (hfree : FreeV r t) :
    ∀ U, r.EpochsOn d.crashedᶜ 41 t U → ∃ t', t ≤ t' ∧ t' ≤ U ∧ placedN r t < placedN r t' :=
  PlaceHBlockDesign.place_step hS mvFinish k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hlt hfree

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PlaceMvSeesDesign
