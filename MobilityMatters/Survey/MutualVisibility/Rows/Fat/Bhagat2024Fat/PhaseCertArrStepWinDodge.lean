module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PrefreeInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PrefreeWindow

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertArrStepWinDodge (piece of #3797)

[Bhagat2024Fat] §3.4 (dodging: one robot per side at a time, `move1`..`move4`, halting points h2, h3,
u_k).  **Proved here**, `win_dodge`: at `t + 1`
* `DodgeExcl`: one dodger per side, every `vertex` of its side at least `4` below the top of `S(t)`;
* `MvSide`: a `move2`-`move4` robot and its target are strictly on one side;
* `DodgeHeld`: a held snapshot outputting `move1` belongs to the only dodger of its side;
* `DodgePath`: the way of an idle `move1` robot to `(cx + 3e, lpY + 1)` is clear of every reservation;
* `FreeSide`: while a pivot is `free`, a robot aligns or dodges, or a held `off`/`mid` snapshot
  outputs `align1`/`align1o`/`move1`, some side has every `vertex` at least `4` below the top.

**Restub of 22 Dec** (coordinator ruling, #3721, after the `prefree` edit of `Program`).
`ExpNoFree` left the conclusion.  New hypotheses, all PROVED at the caller `PhaseCertArrStep.win_step`:
* `hENF : ExpNoFree r x y (t + 1)` and `hF : FreeInv r x y t₀ (t + 1)`, from
  `PrefreeWindow.window_all`; `FreeInv`: a pivot that is `free`, or `prefree` with a held output
  `free`, excludes every dodger and every expansion, and its side has room;
* `hAL : AlignLow r x y t₀ (t + 1)`, from `PrefreeWindow.alignLow_next`: while a robot aligns or holds
  an aligning output some side has room, and the side of a landed robot has room.  `al_window` gives
  it only up to `t`, and the hypotheses below did not contain it.

The proof below already derives `FreeSide` (`PrefreeInv.freeSide_of`) from `DodgeExcl`, `DodgeHeld`,
`hF` and `hAL`; the first four clauses are `wd_main`.

Step premises (rulings of 16 Dec, also PROVED at the caller): `hFL` (the new reservation of a robot
making an idle *Look* at `t` is clear of every held path), `hSC` (the path of a `move1` arrival at `t`
is clear) and `hBS` (a dodge-selecting looker sees every dodger of its side at height at least
`lpY - 2`; lower ones by `sees_up_of_above`).  Path clearance must not be derived from endpoint
clearance; the other reservations shrink (`si_res_step`) unless their robot makes an idle *Look*.
New dodgers come from a `DodgeSel` *Look* (`PhaseCertArrDodge.dg_off`): `FreeS` and `NoMovingSide`.

**Earlier witnesses, replayed against the present program** (`ownscratch/lane1/x3721r/Replay.lean`):
* W3998G (stale `free` *Compute*, `ownscratch/lane3/witness_3998_staleFree.lean`) NO LONGER APPLIES.
  Its step at `t` is a `pivot` turning `free`; now a `pivot` never outputs `free` (it turns
  `prefree` and looks again), and its state at `t + 1` (a `free` pivot and a `move4` robot)
  contradicts `hF`.  The clause it refuted, `FreeSideMv4`, is no longer stated.
* W3815b (two touching dodgers with parallel legs, `ownscratch/lane1/witness_3815b.lean`) NO LONGER
  APPLIES.  Both robots still select the dodge from its two views, but they now move along `upDest'`
  and lean apart: the legs are more than `2` apart except at the two starts
  (`UpAngleFeas.W3815b.legs_separate`).  It was a witness against `dodge_post` (#3815) and is no
  evidence against the clauses below.  The `prefree` step does not affect it (both pivots show
  `pivot`).

**Proof** (`wd_main`).
* `DodgePath` (`wd_path`): an arrival is `hSC`, the reservation of an idle *Look* is `hFL`, all others
  shrink (`si_res_step`).
* `MvSide`: from `PrefreeWindow.band_step`, each dodger and its target are in one half-disc.
* `DodgeExcl` and `DodgeHeld` are one clause `DU` (`du_step`).  Old dodgers keep their side.  A fresh
  dodge *Look* has no dodger on its side (`wd_new_excl`) and its side has room (`wd_room`, by the
  boundary sight `bs_sees`).
* `wd_new_excl` for a robot that never left `off`/`mid` needs a new window invariant `DJ` (`dj_window`):
  a dodger still on the line of such a robot is the outermost of that line in the half window, and
  a pending target of a dodger is its own point or is above every such robot.
* If a stale `vertex` *Compute* gives `emove` without an expanding pivot, nothing moves and no dodger
  is new (`wd_static`), so the clauses are copied; `win_vert` is not used.

`bs_*` is a copy of the geometry of `PhaseCertArrStep`, and `wd_room` adapts its `ln_room`: that file
imports this one, so they cannot be imported here.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5, clause `FreeSide` | `win_dodge` | PROVED |
| [Bhagat2024Fat] §3.4–3.5, clauses `DodgeExcl`, `MvSide`, `DodgeHeld`, `DodgePath` | `win_dodge` | PROVED |
| ours: joint dodge clause, one step | `du_step` | PROVED |
| ours: line invariant of the dodgers on the window | `dj_window` | PROVED |
| ours: side of a fresh dodge *Look* is free, and has room | `wd_new_excl`, `wd_room` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepWinDodge

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PrefreeInv

/-! ## Boundary sight of a low robot (plane geometry) -/

/-- A point `z = (z0, z1)` whose dot product with a point `o = (o0, o1)` on the circle of radius `R` is below `R ^ 2 - R` lies at squared distance greater than `1` from `o`. `hR` gives `0 < R` and `ho` places `o` on that circle. -/
theorem bs_lin {o0 o1 z0 z1 R : ℝ} (hR : 0 < R) (ho : o0 ^ 2 + o1 ^ 2 = R ^ 2)
    (h : o0 * z0 + o1 * z1 < R ^ 2 - R) : 1 < (z0 - o0) ^ 2 + (z1 - o1) ^ 2 := by
  have h1 : R < o0 * (o0 - z0) + o1 * (o1 - z1) := by nlinarith
  have h2 : (o0 * (o0 - z0) + o1 * (o1 - z1)) ^ 2 ≤
      R ^ 2 * ((z0 - o0) ^ 2 + (z1 - o1) ^ 2) := by
    rw [← ho]; nlinarith [sq_nonneg (o0 * (o1 - z1) - o1 * (o0 - z0))]
  have h3 : R ^ 2 < R ^ 2 * ((z0 - o0) ^ 2 + (z1 - o1) ^ 2) := by nlinarith
  by_contra hc
  nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) (sq_nonneg R)]

/-- The obstacles on the circle of the looker's side: the pivot `(R, 0)`, or a point at height at
least `3`; `q` is the point of the seen disc nearest the centre. -/
def BsR (R q0 q1 o0 o1 : ℝ) : Prop :=
  0 < o0 ∧ o0 ^ 2 + o1 ^ 2 = R ^ 2 ∧ o0 * q0 + o1 * q1 < R ^ 2 - R ∧ (o1 = 0 ∨ 3 ≤ o1)

/-- A sight line starting at abscissa at most `R - 1` clears the circle side. -/
theorem bs_Ra {R p0 p1 q0 q1 o0 o1 τ : ℝ} (hR : 7 ≤ R) (hp0 : p0 ≤ R - 1) (hp1 : p1 ≤ -3)
    (ho : BsR R q0 q1 o0 o1) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    1 < (p0 + τ * (q0 - p0) - o0) ^ 2 + (p1 + τ * (q1 - p1) - o1) ^ 2 := by
  obtain ⟨o0p, hc, hq, h3⟩ := ho
  have hoR : o0 ≤ R := by nlinarith [sq_nonneg o1]
  have hop : o0 * p0 + o1 * p1 ≤ R ^ 2 - R := by
    have : o1 * p1 ≤ 0 := by rcases h3 with h | h <;> nlinarith
    nlinarith
  rcases h0.eq_or_lt with h | h
  · subst h
    have : 0 ≤ o1 := by rcases h3 with h | h <;> linarith
    nlinarith [sq_nonneg (p0 - o0)]
  · refine bs_lin (by linarith) hc ?_
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hop), mul_pos h (sub_pos.2 hq)]

/-- A sight line on `x + s y = X`, `X ≤ R - 1`, `1 + s² < (R - X)²`, clears the circle side. -/
theorem bs_Rb {R p0 p1 q0 q1 o0 o1 τ s X : ℝ} (hR : 7 ≤ R) (hp : p0 + s * p1 = X)
    (hq' : q0 + s * q1 = X) (hX : X ≤ R - 1) (hs : 1 + s ^ 2 < (R - X) ^ 2) (hp1 : p1 ≤ 0)
    (ho : BsR R q0 q1 o0 o1) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    1 < (p0 + τ * (q0 - p0) - o0) ^ 2 + (p1 + τ * (q1 - p1) - o1) ^ 2 := by
  obtain ⟨o0p, hc, hq, h3⟩ := ho
  have hz : (p0 + τ * (q0 - p0)) + s * (p1 + τ * (q1 - p1)) = X := by
    linear_combination (1 - τ) * hp + τ * hq'
  have hzq : 0 < p1 + τ * (q1 - p1) → p1 + τ * (q1 - p1) ≤ q1 := by
    intro h
    have : 0 < q1 := by
      by_contra hn
      nlinarith [mul_nonneg h0 (neg_nonneg.2 (not_lt.1 hn)), mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hp1)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (hp1.trans this.le))]
  generalize p0 + τ * (q0 - p0) = z0 at *
  generalize p1 + τ * (q1 - p1) = z1 at *
  rcases h3 with h | h
  · subst h
    have hoR : o0 = R := by nlinarith
    subst hoR
    have e : o0 - X = (o0 - z0) - s * z1 := by linarith
    rw [e] at hs
    by_contra hn
    nlinarith [sq_nonneg (s * (o0 - z0) + z1),
      mul_le_mul_of_nonneg_left (not_lt.1 hn) (by positivity : 0 ≤ 1 + s ^ 2)]
  · rcases le_or_gt z1 0 with hz1 | hz1
    · nlinarith [sq_nonneg (z0 - o0)]
    · refine bs_lin (by linarith) hc ?_
      have hle := hzq hz1
      have hoR : o0 < R := by nlinarith
      have q1p : 0 < q1 := by linarith
      have hoX : o0 * X < R ^ 2 - R := by nlinarith
      -- `z` is between `(X, 0)` and `q`
      have key : q1 * (o0 * z0 + o1 * z1) =
          (q1 - z1) * (o0 * X) + z1 * (o0 * q0 + o1 * q1) := by
        have e1 : z0 = X - s * z1 := by linarith
        have e2 : q0 = X - s * q1 := by linarith
        rw [e1, e2]; ring
      have : q1 * (o0 * z0 + o1 * z1) < q1 * (R ^ 2 - R) := by
        rw [key]
        nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hoX.le), mul_pos hz1 (sub_pos.2 hq)]
      exact lt_of_mul_lt_mul_left this q1p.le

/-- Low robots and a sight line from the top point. -/
theorem bs_Ltop {a h q0 q1 o0 o1 τ : ℝ} (hq : 1 - h < q1) (ho : o1 ≤ -h)
    (hd : 4 ≤ (o0 - a) ^ 2 + (o1 + h) ^ 2) (h0 : 0 ≤ τ) :
    1 < (a + τ * (q0 - a) - o0) ^ 2 + (1 - h + τ * (q1 - (1 - h)) - o1) ^ 2 := by
  rcases h0.eq_or_lt with h' | h'
  · subst h'; nlinarith
  · nlinarith [mul_pos h' (sub_pos.2 hq), sq_nonneg (a + τ * (q0 - a) - o0)]

/-- Low robots and a sight line from the upper left arc, leaning left by at most `S / 2`. -/
theorem bs_Lgen {a h C S D H o0 o1 τ : ℝ} (hC : 0 ≤ C) (hS : 0 < S) (hCS : C ^ 2 + S ^ 2 = 1)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hDH : 2 * D ≤ S * H) (ho : o1 ≤ -h)
    (hd : 4 ≤ (o0 - a) ^ 2 + (o1 + h) ^ 2) (h0 : 0 ≤ τ) :
    1 < (a - C + τ * (-D) - o0) ^ 2 + (-h + S + τ * H - o1) ^ 2 := by
  have hx : 0 ≤ τ * D := mul_nonneg h0 hD
  have hy : 0 ≤ τ * H := mul_nonneg h0 hH
  have hxy : 2 * (τ * D) ≤ S * (τ * H) := by nlinarith [mul_le_mul_of_nonneg_left hDH h0]
  have e : (a - C + τ * (-D) - o0) ^ 2 + (-h + S + τ * H - o1) ^ 2 =
      ((o0 - a) + (C + τ * D)) ^ 2 + (S + τ * H - (o1 + h)) ^ 2 := by ring
  rw [e]
  have ho' : o1 + h ≤ 0 := by linarith
  generalize o0 - a = w at *
  generalize o1 + h = v at *
  generalize τ * D = x at *
  generalize τ * H = y at *
  have hC1 : C < 1 := by nlinarith
  have hS1 : S ≤ 1 := by nlinarith
  rcases le_or_gt 0 w with hw | hw
  · have h1 : C ^ 2 + w ^ 2 ≤ (w + (C + x)) ^ 2 := by
      have : (w + (C + x)) ^ 2 = C ^ 2 + w ^ 2 + (x ^ 2 + 2 * (w * C) + 2 * (w * x) + 2 * (C * x)) := by
        ring
      rw [this]; linarith [mul_nonneg hw hC, mul_nonneg hw hx, mul_nonneg hC hx, sq_nonneg x]
    have h2 : S ^ 2 + v ^ 2 ≤ (S + y - v) ^ 2 := by
      have hv : 0 ≤ -v := by linarith
      have : (S + y - v) ^ 2 = S ^ 2 + v ^ 2 +
          (y ^ 2 + 2 * (S * y) + 2 * (S * -v) + 2 * (y * -v)) := by ring
      rw [this]; linarith [mul_nonneg hS.le hy, mul_nonneg hS.le hv, mul_nonneg hy hv, sq_nonneg y]
    linarith
  · by_contra hn
    have hn := not_lt.1 hn
    have hy1 : S + y - v ≤ 1 := by
      by_contra h
      have := pow_lt_pow_left₀ (not_le.1 h) zero_le_one two_ne_zero
      linarith [sq_nonneg (w + (C + x))]
    have hx1 : x ≤ 1 / 2 := by
      have : S * y ≤ 1 * 1 := mul_le_mul hS1 (by linarith) hy zero_le_one
      linarith
    have hb : x * (2 - C) ≤ S * y := by
      have : 0 ≤ x * C := mul_nonneg hx hC
      linarith
    -- the case of a line-mate at distance `2`
    have hm : 1 < (2 - (C + x)) ^ 2 + (S + y) ^ 2 := by
      have e : (2 - (C + x)) ^ 2 + (S + y) ^ 2 =
          (C ^ 2 + S ^ 2) + 4 * (1 - C) + x ^ 2 + y ^ 2 + 2 * (S * y - x * (2 - C)) := by ring
      rw [e, hCS]; linarith [sq_nonneg x, sq_nonneg y]
    have hv2 : (S + y) ^ 2 + v ^ 2 ≤ (S + y - v) ^ 2 := by
      have := mul_nonneg (add_nonneg hS.le hy) (neg_nonneg.2 ho')
      linarith [show (S + y - v) ^ 2 = (S + y) ^ 2 + v ^ 2 + 2 * ((S + y) * -v) by ring]
    rcases le_or_gt (-w) 2 with h2 | h2
    · have h3 := mul_nonneg (by linarith : 0 ≤ C + x) (sub_nonneg.2 h2)
      have e : (w + (C + x)) ^ 2 + v ^ 2 =
          (2 - (C + x)) ^ 2 + (w ^ 2 + v ^ 2 - 4) + 2 * ((C + x) * (2 - -w)) := by ring
      linarith
    · have h3 := mul_pos (sub_pos.2 h2) (by linarith : 0 < -w + 2 - 2 * (C + x))
      have e : (w + (C + x)) ^ 2 = (2 - (C + x)) ^ 2 + (-w - 2) * (-w + 2 - 2 * (C + x)) := by ring
      linarith [sq_nonneg v]

/-- Obstacles on the other side of the centre line. -/
theorem bs_Left {p0 q0 z o0 τ : ℝ} (hp : 0 ≤ p0) (hq : 0 ≤ q0) (ho : o0 ≤ -(3 / 2)) (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : 1 < (p0 + τ * (q0 - p0) - o0) ^ 2 + z ^ 2 := by
  have : 0 ≤ p0 + τ * (q0 - p0) := by
    nlinarith [mul_nonneg h0 hq, mul_nonneg (sub_nonneg.2 h1) hp]
  nlinarith [sq_nonneg z]

/-- The three kinds of obstacles. -/
def BsO (R a h q0 q1 o0 o1 : ℝ) : Prop :=
  (o1 ≤ -h ∧ 4 ≤ (o0 - a) ^ 2 + (o1 + h) ^ 2) ∨ o0 ≤ -(3 / 2) ∨ BsR R q0 q1 o0 o1

/-- The numbers of the steep case, bounds of the lean. -/
theorem bs_num1 {R a h q0 q1 s : ℝ} (ha : R - 1 < a) (haR : a < R) (hh : 5 < h)
    (hq1 : -2 ≤ q1) (h1 : 1 ≤ a - q0) (hs1 : s * (q1 + h - 1) = a - q0)
    (hg : (R - a + s * (h - 1)) ^ 2 ≤ 1 + s ^ 2) :
    a - q0 - 1 < 13 / 50 * (q1 + h) - 63 / 50 ∧ 24 / 5 < q1 + h := by
  have hT : 0 < q1 + h - 1 := by linarith
  have s0 : 0 < s := by
    by_contra hn
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) hT.le]
  have hs2 : s < 13 / 50 := by
    have g1 : 4 * s < R - a + s * (h - 1) := by nlinarith
    have g2 : (4 * s) ^ 2 < 1 + s ^ 2 := by
      have := pow_lt_pow_left₀ g1 (by linarith) two_ne_zero
      linarith
    nlinarith
  have := mul_lt_mul_of_pos_right hs2 hT
  constructor <;> linarith

/-- The numbers of the steep case: the start `(a - C, -h + S)`, the lean `D` over the rise `M - S`. -/
theorem bs_num2 {M D₀ δ : ℝ} (D0 : 0 ≤ D₀) (hD1 : D₀ < 13 / 50 * M - 63 / 50)
    (hM4 : 24 / 5 < M) (d0 : 0 < δ) (d1 : δ < 1) :
    ∃ A S C, 0 ≤ A ∧ 0 < S ∧ S < 39 / 50 ∧ 0 ≤ C ∧ C ≤ 1 ∧ C ^ 2 + S ^ 2 = 1 ∧
      2 * (D₀ + (1 - C)) ≤ S * (M - S) ∧ 2 * A ^ 2 * M ≤ 19 / 5 * D₀ ∧
      1 - C ≤ 2 * A ^ 2 + δ / 8 := by
  obtain ⟨A, hA⟩ : ∃ A, A * (M - 3) = 2 * D₀ := ⟨2 * D₀ / (M - 3), by
    have : M - 3 ≠ 0 := by linarith
    field_simp⟩
  have M3 : 0 < M - 3 := by linarith
  have A0 : 0 ≤ A := by
    by_contra hn
    have := mul_pos (neg_pos.2 (not_le.1 hn)) M3
    linarith
  have A1 : A < 13 / 25 := by
    by_contra hn
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) M3.le
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = A + δ / 4 := ⟨_, rfl⟩
  have S0 : 0 < S := by linarith
  have S1 : S < 39 / 50 := by linarith
  obtain ⟨C, C0, hCS⟩ : ∃ C, 0 ≤ C ∧ C ^ 2 + S ^ 2 = 1 :=
    ⟨Real.sqrt (1 - S ^ 2), Real.sqrt_nonneg _, by rw [Real.sq_sqrt (by nlinarith)]; ring⟩
  have C1 : C ≤ 1 := by nlinarith
  have hu : 1 - C ≤ S ^ 2 := by nlinarith
  refine ⟨A, S, C, A0, S0, S1, C0, C1, hCS, ?_, ?_, ?_⟩
  · have h1 : 2 * D₀ ≤ S * (M - 3) := by
      rw [← hA]; exact mul_le_mul_of_nonneg_right (by linarith) M3.le
    have h2 : S * S ≤ S * 1 := mul_le_mul_of_nonneg_left (by linarith) S0.le
    nlinarith
  · have e : 2 * A ^ 2 * M * (M - 3) ^ 2 = D₀ * (8 * D₀ * M) := by
      linear_combination (2 * M * (A * (M - 3) + 2 * D₀)) * hA
    have f : 8 * D₀ * M ≤ 19 / 5 * (M - 3) ^ 2 := by
      have := mul_lt_mul_of_pos_right hD1 (by linarith : 0 < M)
      nlinarith [sq_nonneg (M - 37 / 10)]
    have : 2 * A ^ 2 * M * (M - 3) ^ 2 ≤ 19 / 5 * D₀ * (M - 3) ^ 2 := by
      rw [e]; linarith [mul_le_mul_of_nonneg_left f D0]
    exact le_of_mul_le_mul_right this (pow_pos M3 2)
  · have : S ^ 2 ≤ 2 * A ^ 2 + δ ^ 2 / 8 := by
      rw [hS]; nlinarith [sq_nonneg (A - δ / 4)]
    nlinarith

/-- The numbers of the steep case: clearance of the pivot. -/
theorem bs_num3 {M D₀ δ A S C h s : ℝ} (hh : 5 < h) (hM : 24 / 5 < M) (S0 : 0 < S)
    (S1 : S < 39 / 50) (C1 : C ≤ 1) (D0 : 0 ≤ D₀) (d0 : 0 < δ)
    (hDH : 2 * (D₀ + (1 - C)) ≤ S * (M - S)) (hA2 : 2 * A ^ 2 * M ≤ 19 / 5 * D₀)
    (hu : 1 - C ≤ 2 * A ^ 2 + δ / 8) (hs : s * (M - S) = D₀ + (1 - C)) :
    1 + s ^ 2 < δ + C + s * (h - S) := by
  have H0 : 0 < M - S := by linarith
  have s0 : 0 ≤ s := by
    by_contra hn
    have := mul_pos (neg_pos.2 (not_le.1 hn)) H0
    linarith
  have s1 : s ≤ S / 2 := by
    by_contra hn
    have := mul_pos (sub_pos.2 (not_le.1 hn)) H0
    linarith
  have hsM : D₀ ≤ s * M := by linarith [mul_nonneg s0 S0.le]
  have h2A : 2 * A ^ 2 ≤ 19 / 5 * s := by
    have : 2 * A ^ 2 * M ≤ 19 / 5 * s * M := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have h1 : s * s ≤ s * (2 / 5) := mul_le_mul_of_nonneg_left (by linarith) s0
  have h2 : s * (21 / 5) ≤ s * (h - S) := mul_le_mul_of_nonneg_left (by linarith) s0
  nlinarith

/-- Start points for a given aim `q`: the steep case. -/
theorem bs_steep {R a h q0 q1 : ℝ} (hR : 7 ≤ R) (ha : R - 1 < a) (haR : a < R) (hh : 5 < h)
    (hq1 : -2 ≤ q1) (hq0 : 0 ≤ q0) (h1 : 1 ≤ a - q0)
    (hs : ∀ s, s * (q1 + h - 1) = a - q0 → (R - a + s * (h - 1)) ^ 2 ≤ 1 + s ^ 2) :
    ∃ p0 p1, (p0 - a) ^ 2 + (p1 + h) ^ 2 = 1 ∧ ∀ o0 o1, BsO R a h q0 q1 o0 o1 →
      ∀ τ, 0 ≤ τ → τ ≤ 1 →
        1 < (p0 + τ * (q0 - p0) - o0) ^ 2 + (p1 + τ * (q1 - p1) - o1) ^ 2 := by
  have hT : 0 < q1 + h - 1 := by linarith
  obtain ⟨s, hs1⟩ : ∃ s, s * (q1 + h - 1) = a - q0 := ⟨(a - q0) / (q1 + h - 1), by field_simp⟩
  obtain ⟨hD1, hM4⟩ := bs_num1 ha haR hh hq1 h1 hs1 (hs s hs1)
  obtain ⟨A, S, C, A0, S0, S1, C0, C1, hCS, hDH, hA2, hu⟩ :=
    bs_num2 (δ := R - a) (by linarith) hD1 hM4 (by linarith) (by linarith)
  have H0 : 0 < q1 + h - S := by linarith
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ * (q1 + h - S) = a - q0 - 1 + (1 - C) :=
    ⟨(a - q0 - 1 + (1 - C)) / (q1 + h - S), by field_simp⟩
  have hfin := bs_num3 hh hM4 S0 S1 C1 (by linarith) (by linarith) hDH hA2 hu hs₂
  have Dn : 0 ≤ a - q0 - 1 + (1 - C) := by linarith
  refine ⟨a - C, -h + S, by linear_combination hCS, fun o0 o1 ho τ t0 t1 => ?_⟩
  rcases ho with ⟨o1l, od⟩ | ho | ho
  · have := bs_Lgen C0 S0 hCS Dn H0.le hDH o1l od t0
    have e1 : q0 - (a - C) = -(a - q0 - 1 + (1 - C)) := by ring
    have e2 : q1 - (-h + S) = q1 + h - S := by ring
    rw [e1, e2]; exact this
  · exact bs_Left (by linarith) hq0 ho t0 t1
  · have s2n := sq_nonneg s₂
    refine bs_Rb (s := s₂) (X := a - C - s₂ * (h - S)) hR (by ring) (by linarith) (by linarith) ?_
      (by linarith) ho t0 t1
    have g : 1 + s₂ ^ 2 < R - (a - C - s₂ * (h - S)) := by linarith
    nlinarith

/-- Start points for a given aim `q`, all cases. -/
theorem bs_start {R a h q0 q1 : ℝ} (hR : 7 ≤ R) (a0 : 0 < a) (haR : a < R) (hh : 5 < h)
    (hq1 : -2 ≤ q1) (hq0 : 0 ≤ q0) (hqR : q0 < R - 1) :
    ∃ p0 p1, (p0 - a) ^ 2 + (p1 + h) ^ 2 = 1 ∧ ∀ o0 o1, BsO R a h q0 q1 o0 o1 →
      ∀ τ, 0 ≤ τ → τ ≤ 1 →
        1 < (p0 + τ * (q0 - p0) - o0) ^ 2 + (p1 + τ * (q1 - p1) - o1) ^ 2 := by
  rcases le_or_gt a (R - 1) with ha | ha
  · refine ⟨a, 1 - h, by ring, fun o0 o1 ho τ t0 t1 => ?_⟩
    rcases ho with ⟨o1l, od⟩ | ho | ho
    · exact bs_Ltop (by linarith) o1l od t0
    · exact bs_Left a0.le hq0 ho t0 t1
    · exact bs_Ra hR ha (by linarith) ho t0 t1
  rcases lt_or_ge (a - q0) 1 with h1 | h1
  · -- the vertical line through `q`
    have hS2 : 0 < 1 - (a - q0) ^ 2 := by nlinarith
    have hS := Real.sqrt_pos.2 hS2
    have hSq := Real.sq_sqrt hS2.le
    set S := Real.sqrt (1 - (a - q0) ^ 2)
    have hS1 : S ≤ 1 := by nlinarith [sq_nonneg (a - q0)]
    refine ⟨q0, -h + S, by nlinarith, fun o0 o1 ho τ t0 t1 => ?_⟩
    rcases ho with ⟨o1l, od⟩ | ho | ho
    · have := bs_Lgen (C := a - q0) (D := 0) (H := q1 - (-h + S)) (by linarith) hS (by linarith)
        le_rfl (by linarith) (by nlinarith) o1l od t0
      have e : q0 + τ * (q0 - q0) = a - (a - q0) + τ * -0 := by ring
      rw [e]; exact this
    · exact bs_Left hq0 hq0 ho t0 t1
    · exact bs_Ra hR hqR.le (by linarith) ho t0 t1
  by_cases hs : ∀ s, s * (q1 + h - 1) = a - q0 → (R - a + s * (h - 1)) ^ 2 ≤ 1 + s ^ 2
  · exact bs_steep hR ha haR hh hq1 hq0 h1 hs
  · push Not at hs
    obtain ⟨s, e, hs⟩ := hs
    have s0 : 0 < s := by
      by_contra hn
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (by linarith : 0 ≤ q1 + h - 1)]
    refine ⟨a, 1 - h, by ring, fun o0 o1 ho τ t0 t1 => ?_⟩
    rcases ho with ⟨o1l, od⟩ | ho | ho
    · exact bs_Ltop (by linarith) o1l od t0
    · exact bs_Left a0.le hq0 ho t0 t1
    · have g0 : 0 < R - a + s * (h - 1) := by nlinarith
      refine bs_Rb (s := s) (X := a + s * (1 - h)) hR rfl (by linarith) ?_ ?_ (by linarith) ho t0 t1
      · by_contra hn
        nlinarith
      · have e : R - (a + s * (1 - h)) = R - a + s * (h - 1) := by ring
        rw [e]; exact hs

/-- **The aim**: the point of the disc of `m` nearest the centre. -/
theorem bs_aim {R m0 m1 : ℝ} (hR : 7 ≤ R) (h0 : 3 / 2 ≤ m0) (h1 : -2 ≤ m1)
    (hd : m0 ^ 2 + m1 ^ 2 ≤ R ^ 2) :
    ∃ q0 q1, (q0 - m0) ^ 2 + (q1 - m1) ^ 2 = 1 ∧ 0 ≤ q0 ∧ -2 ≤ q1 ∧
      ∀ o0 o1, o0 ^ 2 + o1 ^ 2 = R ^ 2 → 4 ≤ (o0 - m0) ^ 2 + (o1 - m1) ^ 2 →
        o0 * q0 + o1 * q1 < R ^ 2 - R := by
  have hn := Real.sq_sqrt (by positivity : 0 ≤ m0 ^ 2 + m1 ^ 2)
  have hn0 := Real.sqrt_nonneg (m0 ^ 2 + m1 ^ 2)
  set n := Real.sqrt (m0 ^ 2 + m1 ^ 2)
  have n1 : 3 / 2 ≤ n := by nlinarith [sq_nonneg m1]
  have nR : n ≤ R := by nlinarith
  obtain ⟨i, hi⟩ : ∃ i, i * n = 1 := ⟨n⁻¹, inv_mul_cancel₀ (by linarith)⟩
  have i0 : 0 < i := by
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hn0]
  have i1 : i < 1 := by nlinarith
  refine ⟨(1 - i) * m0, (1 - i) * m1, ?_, by nlinarith, by nlinarith, ?_⟩
  · have : ((1 - i) * m0 - m0) ^ 2 + ((1 - i) * m1 - m1) ^ 2 = (i * n) ^ 2 := by
      rw [mul_pow, hn]; ring
    rw [this, hi]; norm_num
  · intro o0 o1 ho hom
    have hcs : o0 * m0 + o1 * m1 ≤ R * n := by
      by_contra h
      have h := not_le.1 h
      have : (R * n) ^ 2 < (o0 * m0 + o1 * m1) ^ 2 := by
        have : 0 ≤ R * n := by positivity
        nlinarith
      rw [mul_pow, hn, ← ho] at this
      nlinarith [sq_nonneg (o0 * m1 - o1 * m0)]
    have e : o0 * ((1 - i) * m0) + o1 * ((1 - i) * m1) = (1 - i) * (o0 * m0 + o1 * m1) := by ring
    have e2 : (1 - i) * (R * n) = R * n - R := by linear_combination (-R) * hi
    rw [e]
    rcases nR.lt_or_eq with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hcs (sub_nonneg.2 i1.le)]
    · have : o0 * m0 + o1 * m1 < R * n := by rw [h]; rw [h] at hn; nlinarith
      have := mul_lt_mul_of_pos_left this (sub_pos.2 i1)
      rw [e2, h] at this; nlinarith

/-- **Boundary sight from the reduced coordinates**: `bs_aim` and `bs_start` in the frame of centre
`(c, Y)` and side `e`. -/
theorem bs_sees {k : ℕ} (pos : Fin k → P) (j m : Fin k) {c Y e R : ℝ} (he : e = 1 ∨ e = -1)
    (hR : 7 ≤ R) (a0 : 0 < e * (pos j 0 - c)) (aR : e * (pos j 0 - c) < R) (hh : pos j 1 + 5 < Y)
    (h0 : 3 / 2 ≤ e * (pos m 0 - c)) (h1 : Y - 2 ≤ pos m 1)
    (hd : (pos m 0 - c) ^ 2 + (pos m 1 - Y) ^ 2 ≤ R ^ 2)
    (hpv : 4 ≤ (R - e * (pos m 0 - c)) ^ 2 + (pos m 1 - Y) ^ 2)
    (hob : ∀ l, l ≠ j → l ≠ m →
      (pos l 1 ≤ pos j 1 ∧ 2 ≤ dist (pos l) (pos j)) ∨ e * (pos l 0 - c) ≤ -(3 / 2) ∨
      (0 < e * (pos l 0 - c) ∧ (pos l 0 - c) ^ 2 + (pos l 1 - Y) ^ 2 = R ^ 2 ∧
        2 ≤ dist (pos l) (pos m) ∧ (pos l 1 = Y ∨ Y + 3 ≤ pos l 1))) :
    SeesFatBoundary pos j m := by
  have hee : e * e = 1 := sq_sigma he
  have sq : ∀ u : ℝ, (e * u) ^ 2 = u ^ 2 := fun u => by linear_combination u ^ 2 * hee
  obtain ⟨q0, q1, hq, hq0, hq1, haim⟩ := bs_aim (R := R) (m0 := e * (pos m 0 - c))
    (m1 := pos m 1 - Y) hR h0 (by linarith) (by rw [sq]; exact hd)
  have hqR : q0 < R - 1 := by
    have := haim R 0 (by ring) (by rw [show (0 - (pos m 1 - Y)) ^ 2 = (pos m 1 - Y) ^ 2 by ring]; exact hpv)
    nlinarith
  obtain ⟨p0, p1, hp, H⟩ := bs_start (h := Y - pos j 1) hR a0 aR (by linarith) hq1 hq0 hqR
  have d2 : ∀ u v w z : ℝ, ∀ b : P, u = b 0 → v = b 1 →
      dist (!₂[w, z] : P) b ^ 2 = (w - u) ^ 2 + (z - v) ^ 2 := by
    rintro u v w z b rfl rfl; rw [pc_dist_sq]; rfl
  have one : ∀ {x : ℝ}, 0 ≤ x → x ^ 2 = 1 → x = 1 := fun hx h => by nlinarith
  refine ⟨!₂[c + e * p0, Y + p1], ?_, !₂[c + e * q0, Y + q1], ?_, ?_⟩
  · refine Metric.mem_sphere.2 (one dist_nonneg ?_)
    rw [d2 _ _ _ _ _ rfl rfl, ← hp, ← sq (c + e * p0 - pos j 0)]
    have : e * (c + e * p0 - pos j 0) = p0 - e * (pos j 0 - c) := by linear_combination p0 * hee
    rw [this]; ring
  · refine Metric.mem_sphere.2 (one dist_nonneg ?_)
    rw [d2 _ _ _ _ _ rfl rfl, ← hq, ← sq (c + e * q0 - pos m 0)]
    have : e * (c + e * q0 - pos m 0) = q0 - e * (pos m 0 - c) := by linear_combination q0 * hee
    rw [this]; ring
  · intro l hlj hlm
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hzl⟩
    obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hz
    have z0 : z 0 = c + e * p0 + τ * (c + e * q0 - (c + e * p0)) := hτ 0
    have z1 : z 1 = Y + p1 + τ * (Y + q1 - (Y + p1)) := hτ 1
    have hzd : dist z (pos l) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.1 hzl) 2
      simpa using this
    rw [pc_dist_sq, ← sq (z 0 - pos l 0)] at hzd
    have e0 : e * (z 0 - pos l 0) = p0 + τ * (q0 - p0) - e * (pos l 0 - c) := by
      rw [z0]; linear_combination (p0 + τ * (q0 - p0)) * hee
    have e1 : z 1 - pos l 1 = p1 + τ * (q1 - p1) - (pos l 1 - Y) := by rw [z1]; ring
    rw [e0, e1] at hzd
    refine absurd (H _ _ ?_ τ τ0 τ1) (not_lt.2 hzd)
    rcases hob l hlj hlm with ⟨h2, h3⟩ | h2 | ⟨h2, h3, h4, h5⟩
    · left
      refine ⟨by linarith, ?_⟩
      have h4 := pc_sep_sq h3
      rw [← sq (pos l 0 - pos j 0)] at h4
      have a1 : e * (pos l 0 - c) - e * (pos j 0 - c) = e * (pos l 0 - pos j 0) := by ring
      have a2 : pos l 1 - Y + (Y - pos j 1) = pos l 1 - pos j 1 := by ring
      rw [a1, a2]; exact h4
    · exact Or.inr (Or.inl h2)
    · right; right
      have hc : (e * (pos l 0 - c)) ^ 2 + (pos l 1 - Y) ^ 2 = R ^ 2 := by rw [sq]; exact h3
      refine ⟨h2, hc, haim _ _ hc ?_, ?_⟩
      · have h6 := pc_sep_sq h4
        rw [← sq (pos l 0 - pos m 0)] at h6
        have a1 : e * (pos l 0 - c) - e * (pos m 0 - c) = e * (pos l 0 - pos m 0) := by ring
        have a2 : pos l 1 - Y - (pos m 1 - Y) = pos l 1 - pos m 1 := by ring
        rw [a1, a2]; exact h6
      · rcases h5 with h | h
        · left; linarith
        · right; linarith

/-! ## Dodgers of one line, and the exclusivity of the sides -/

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- The pivots, the centre and the radius do not move while no pivot expands. -/
theorem wd_frame {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {x y : Fin k} {t₀ t : ℕ}
    (hA : ArrInvW r x y t₀ t) (hX : PF r x y t) :
    cxAt r x y (t + 1) = cxAt r x y t ∧ radAt r x y (t + 1) = radAt r x y t := by
  obtain ⟨-, ⟨hpx, hpy, -⟩, -⟩ := hA.2
  have hstat : ∀ c : Col, c ∈ pivFam → c ∉ expFam → c ∈ statFam := by decide
  have hmx := nd_still inst r d hadm t x (hstat _ hpx hX.1)
  have hmy := nd_still inst r d hadm t y (hstat _ hpy hX.2)
  exact ⟨by unfold cxAt; rw [hmx, hmy], by unfold radAt; rw [hmx, hmy]⟩

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **The joint form of `DodgeExcl` and `DodgeHeld`**: every dodger (moving, or holding a `move1`
output) is the only one of its side, and its side has room. -/
def DU {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) : Prop :=
  ∀ l, Dodger r t l → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (r.posAt t l 0 - cxAt r x y t) ∧
    (∀ m, m ≠ l → Dodger r t m → ¬ 0 < e * (r.posAt t m 0 - cxAt r x y t)) ∧ Low r x y t₀ t e

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- A colour in the dodging family `mvFam` is neither `cOff` nor `cMid`: the two families are disjoint. -/
theorem wd_mv_om {c : Col} (h : c ∈ mvFam) : ¬ (c = cOff ∨ c = cMid) := by
  rintro (rfl | rfl) <;> exact absurd h (by decide)

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- The joint form `DU` of `DodgeExcl` and `DodgeHeld` at the same run `r`, pivots `x y` and window `[t₀, t]`: every dodger `l` (a `mvFam` robot, or an `off`/`mid` robot holding a snapshot whose rule outputs `move1`) has a side `e ∈ {1, -1}` relative to `cxAt r x y t`, is the only dodger on that side, and satisfies `Low r x y t₀ t e`. `hDE` supplies the `mvFam` case and `hDH` the held-snapshot case. -/
theorem du_of {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hDE : DodgeExcl r x y t₀ t) (hDH : DodgeHeld r x y t₀ t) : DU r x y t₀ t := by
  intro l hl
  rcases hl with hl | ⟨a, cf, hph, hom, hout⟩
  · obtain ⟨e, he, h1, h2, h3⟩ := hDE l hl
    refine ⟨e, he, h1, fun m hm hmd hme => ?_, h3⟩
    rcases hmd with hmd | ⟨a', cf', hph', hom', hout'⟩
    · exact h2 m hm hmd hme
    · obtain ⟨e', he', g1, g2, -⟩ := hDH m a' cf' hph' hom' hout'
      obtain rfl := same_side he he' hme g1
      exact g2 l hl h1
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := hDH l a cf hph hom hout
    refine ⟨e, he, h1, fun m hm hmd => ?_, h4⟩
    rcases hmd with hmd | ⟨a', cf', hph', hom', hout'⟩
    · exact h2 m hmd
    · exact h3 m hm a' cf' hph' hom' hout'

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- The converse of `du_of`: from the joint form `h : DU r x y t₀ t`, recover both `DodgeExcl r x y t₀ t` (the `mvFam` dodgers) and `DodgeHeld r x y t₀ t` (the `off`/`mid` robots holding a `move1` snapshot), by applying `h` to each disjunct of `Dodger`. -/
theorem du_excl {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (h : DU r x y t₀ t) : DodgeExcl r x y t₀ t ∧ DodgeHeld r x y t₀ t := by
  refine ⟨fun l hl => ?_, fun j a cf hph hom hout => ?_⟩
  · obtain ⟨e, he, h1, h2, h3⟩ := h l (Or.inl hl)
    exact ⟨e, he, h1, fun m hm hmd => h2 m hm (Or.inl hmd), h3⟩
  · obtain ⟨e, he, h1, h2, h3⟩ := h j (Or.inr ⟨a, cf, hph, hom, hout⟩)
    refine ⟨e, he, h1, fun m hm => h2 m ?_ (Or.inl hm), fun m hm a' cf' h4 h5 h6 =>
      h2 m hm (Or.inr ⟨a', cf', h4, h5, h6⟩), h3⟩
    rintro rfl; exact wd_mv_om hm hom

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **The data of a selecting dodge *Look***. -/
theorem wd_sel {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hA : ArrInvW r x y t₀ t) (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (i : Fin k) (hom : Om r t i) {z : P} (hf : Fresh r t i cMv1 z) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hie : 0 < e * (r.posAt t i 0 - cxAt r x y t)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (gRule σ (r.posAt t i) (colAt r t i) (viewAt r t i)).1 = cMv1 ∧
      TwoPiv (flipO σ (viewAt r t i)) ∧
      flipX σ (r.posAt t i) 1 = secY (flipO σ (viewAt r t i)) ∧
      (∀ w ∈ hwin (flipO σ (viewAt r t i)) (σ * e),
        σ * e * (w.1 0 - flipX σ (r.posAt t i) 0) ≤ 0) ∧
      FreeS (flipO σ (viewAt r t i)) (σ * e) ∧ NoMovingSide (flipO σ (viewAt r t i)) (σ * e) := by
  obtain ⟨σ, hσ, hc, -⟩ := hf
  have hc' : (bRule (flipX σ (r.posAt t i)) (colAt r t i) (flipO σ (viewAt r t i))).1 = cMv1 :=
    hc.symm
  obtain ⟨hT, -, hsec, hsel⟩ := al_off _ _ _ hom (by rw [hc']; decide)
  have hD : DodgeSel (flipX σ (r.posAt t i)) (flipO σ (viewAt r t i)) := by
    rcases hsel with ⟨h1, -⟩ | ⟨-, -, h | h⟩
    · exact h1
    · rw [h] at hc'; dsimp only at hc'; exact absurd hc' (by decide)
    · rw [h] at hc'; dsimp only at hc'; exact absurd hc' (by decide)
  obtain ⟨hcx, -, -⟩ := vw hA hE i hσ hT
  have hsg : sgn (flipX σ (r.posAt t i) 0 - cx (flipO σ (viewAt r t i))) = σ * e := by
    rw [hcx, flip_apply0]; exact al_sgn hσ he hie
  obtain ⟨-, -, h3, h4, h5⟩ := hD
  rw [hsg] at h3 h4 h5
  exact ⟨σ, hσ, hc.symm, hT, hsec, h3, h4, h5⟩

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- At a selecting *Look* every robot is not above the looker or higher than `L_p - 2`. -/
theorem wd_low_or {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hA : ArrInvW r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (i : Fin k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hT : TwoPiv (flipO σ (viewAt r t i)))
    (hsec : flipX σ (r.posAt t i) 1 = secY (flipO σ (viewAt r t i))) (l : Fin k) :
    r.posAt t l 1 ≤ r.posAt t i 1 ∨ lpY r x t₀ - 2 ≤ r.posAt t l 1 := by
  by_cases h : r.posAt t l 1 + 2 < lpY r x t₀
  · exact Or.inl (top_of hA hinv hE i hσ hT hsec l h)
  · right; linarith [not_lt.1 h]

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **A selecting dodge *Look* is the outermost of its line in the half window**: a line mate further
out has a nearest seen line mate (`al_line`), against `DodgeSel`. -/
theorem wd_line {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hA : ArrInvW r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y)
    (i : Fin k) (hom : Om r t i) {z : P} (hf : Fresh r t i cMv1 z) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hie : 0 < e * (r.posAt t i 0 - cxAt r x y t)) (l : Fin k)
    (hy : r.posAt t l 1 = r.posAt t i 1)
    (hlt : e * (r.posAt t i 0 - cxAt r x y t) < e * (r.posAt t l 0 - cxAt r x y t)) :
    ¬ e * (r.posAt t l 0 - cxAt r x y t) < radAt r x y t := by
  intro hlR
  obtain ⟨σ, hσ, -, hT, hsec, hw, -, -⟩ := wd_sel hA hE i hom hf he hie
  have h5 := wait5 hA (om_wait hom)
  have hli : l ≠ i := by rintro rfl; exact lt_irrefl _ hlt
  have hdiff : ∀ f : Fin k, e * (r.posAt t f 0 - r.posAt t i 0) =
      e * (r.posAt t f 0 - cxAt r x y t) - e * (r.posAt t i 0 - cxAt r x y t) := fun f => by ring
  obtain ⟨f, -, hsee, hfy, h1, h2⟩ := al_line (r.posAt t) (sep_of_inv r t hinv) i he
    (fun u => by
      rcases wd_low_or hA hinv hE i hσ hT hsec u with h | h
      · exact Or.inl h
      · right; linarith) l hli hy (by rw [hdiff]; linarith)
  rw [hdiff] at h1
  rw [hdiff, hdiff] at h2
  obtain ⟨-, -, hpY⟩ := vw hA hE i hσ hT
  have hmem := (hwin_mem hA hE i hσ hT he f).2 ⟨by
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_vw i f σ (Or.inr hsee), ?_⟩, ?_⟩
    · show flipX σ (r.posAt t f) 1 < _
      rw [flip_apply1, hpY, hfy]; linarith
    · show flipX σ (r.posAt t f) 1 = _
      rw [← hsec, flip_apply1, flip_apply1, hfy], by linarith, by linarith⟩
  have h3 := hw _ hmem
  have h4 : σ * e * (flipX σ (r.posAt t f) 0 - flipX σ (r.posAt t i) 0) =
      e * (r.posAt t f 0 - r.posAt t i 0) := by
    rw [flip_apply0, flip_apply0]
    linear_combination (e * (r.posAt t f 0 - r.posAt t i 0)) * sq_sigma hσ
  dsimp only at h3
  rw [h4, hdiff] at h3
  linarith

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **The line invariant of a dodger**: (1) a dodger still on the line of a robot `u` that never left
`off`/`mid` is in the half window, and `u` is not further out in it; (2) a pending target of a dodger
is its own point or is above every such robot. -/
def DJ {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (x y : Fin k)
    (t₀ t : ℕ) : Prop :=
  (∀ m, Dodger r t m → ∀ u, Never r t₀ t u → r.posAt t u 1 = r.posAt t m 1 →
    ∀ e : ℝ, (e = 1 ∨ e = -1) → 0 < e * (r.posAt t m 0 - cxAt r x y t) →
      e * (r.posAt t m 0 - cxAt r x y t) < radAt r x y t ∧
      (e * (r.posAt t m 0 - cxAt r x y t) < e * (r.posAt t u 0 - cxAt r x y t) →
        ¬ e * (r.posAt t u 0 - cxAt r x y t) < radAt r x y t)) ∧
  ∀ m, Dodger r t m → ∀ z, Mov r t m z →
    z = r.posAt t m ∨ ∀ u, Never r t₀ t u → r.posAt t u 1 < z 1

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- The target of a *Compute* ending in `move1`: `3` higher from `off`/`mid`, else in place. -/
theorem wd_mv1_tgt {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {t : ℕ}
    {m : Fin k} {z : P} (hh : Held r t m cMv1 z) :
    (Om r t m ∧ z 1 = r.posAt t m 1 + 3) ∨ z = r.posAt t m := by
  obtain ⟨σ, hσ, O, hc, hz⟩ := held_iff_looked hh
  have hc' : (bRule (flipX σ (r.posAt t m)) (colAt r t m) (flipO σ O)).1 = cMv1 := hc.symm
  have hz' : z = flipX σ (bRule (flipX σ (r.posAt t m)) (colAt r t m) (flipO σ O)).2 := hz
  rcases al_src _ _ _ (by rw [hc']; decide : _ ∈ dodgeFam) with h | h | h | h | h | h
  iterate 2
    have hom : Om r t m := by first | exact Or.inl h | exact Or.inr h
    left; refine ⟨hom, ?_⟩
    obtain ⟨-, -, -, hsel⟩ := al_off _ _ _ hom (by rw [hc']; decide)
    rcases hsel with ⟨-, h1⟩ | ⟨-, -, h1 | h1⟩
    · rw [hz', h1, flip_apply1, UpAngleFeas.upDest'_y _ _ _ (by norm_num), flip_apply1]
    · rw [h1] at hc'; dsimp only at hc'; exact absurd hc' (by decide)
    · rw [h1] at hc'; dsimp only at hc'; exact absurd hc' (by decide)
  · exfalso
    rcases al_al1 (flipX σ (r.posAt t m)) _ h (flipO σ O) with ⟨-, h1⟩ | h1 <;> rw [h1] at hc' <;>
      dsimp only at hc'
    · exact absurd hc' (by decide)
    · rw [hc'] at h; exact absurd h (by decide)
  · right
    rw [h] at hc' hz'
    rw [hz', mv1_keep _ _ hc']; exact Bridge.fb_flip_flip hσ _
  · exfalso
    rw [h] at hc'
    rcases al_mv2 (flipX σ (r.posAt t m)) (flipO σ O) with ⟨-, h1⟩ | h1 <;> rw [h1] at hc' <;>
      dsimp only at hc' <;> exact absurd hc' (by decide)
  · exfalso
    rw [h] at hc'
    rcases al_mv3 (flipX σ (r.posAt t m)) (flipO σ O) with ⟨-, h1⟩ | h1 <;> rw [h1] at hc' <;>
      dsimp only at hc' <;> exact absurd hc' (by decide)

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **The step of the line invariant.** -/
theorem dj_step {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (H : Cx inst r d x y t₀ t)
    (hDT : DodgeTop' r t₀ t) (hJ : DJ r x y t₀ t) : DJ r x y t₀ (t + 1) := by
  have hA := H.A t H.ht (by omega)
  have hA1 := H.A (t + 1) (by have := H.ht; omega) le_rfl
  have hW := H.W t H.ht le_rfl
  have hE := cx_E H t (by omega)
  have hmv : ∀ c : Col, c ∈ mvFam → c = cMv1 ∨ c = cMv2 ∨ c = cMv3 ∨ c = cMv4 := by decide
  refine ⟨fun m hm u hu huy e he hme => ?_, fun m hm z hz => ?_⟩
  · obtain ⟨hu0, hup⟩ := never_fw H hu
    rcases dodger_new H hm with h | ⟨⟨-, -, hp, -⟩, hom, z0, hf⟩
    · obtain ⟨hcx, hrad⟩ := wd_frame H.adm hA (dodger_pf hW h)
      have hp : r.posAt (t + 1) m = r.posAt t m := by
        rcases rob_step inst r d H.adm t m with h' | h' | ⟨-, c, z, -, -, h', -⟩ | ⟨-, w, hw, hs, -⟩
        · exact h'.1
        · exact h'.2.2.1
        · exact h'
        · rcases hJ.2 m h w hw with h2 | h2
          · rw [h2, segment_same] at hs; exact Set.mem_singleton_iff.1 hs
          · obtain ⟨τ, τ0, τ1, hτ⟩ := sg_seg hs
            have g1 := h2 u hu0
            have g2 := (hDT m h u hu0).1
            rw [hup, hτ 1] at huy
            have hτ0 : τ = 0 := by
              rcases τ0.lt_or_eq with g | g
              · exfalso
                rcases le_or_gt (w 1) (r.posAt t m 1) with g3 | g3
                · nlinarith [mul_nonneg (sub_nonneg.2 τ1) (sub_nonneg.2 g3)]
                · nlinarith [mul_pos g (sub_pos.2 g3)]
              · exact g.symm
            exact al_ext (by rw [hτ 0, hτ0]; ring) (by rw [hτ 1, hτ0]; ring)
      rw [hp, hcx] at hme ⊢
      rw [hup, hrad]
      rw [hup, hp] at huy
      exact hJ.1 m h u hu0 huy e he hme
    · obtain ⟨hpv, -, e', he', g1, g2, -⟩ := mv1F hA H.inv hE m hom z0 hf
      have hX : PF r x y t := by constructor <;> [rw [hpv.1]; rw [hpv.2]] <;> decide
      obtain ⟨hcx, hrad⟩ := wd_frame H.adm hA hX
      rw [hp, hcx] at hme ⊢
      rw [hup, hrad]
      rw [hup, hp] at huy
      obtain rfl := same_side he he' hme g1
      exact ⟨g2, fun h => wd_line hA H.inv hE m hom hf he hme u huy h⟩
  · rcases dodger_new H hm with h | ⟨⟨-, -, -, -, -, hn, -⟩, -⟩
    · rcases rob_step inst r d H.adm t m with ⟨h1, -, -, h4⟩ | ⟨-, -, -, -, -, h4, -⟩ |
          ⟨-, c, w, hh, h2, h1, h4, -, h3⟩ | ⟨-, w, hw, hs, h2, h4, -⟩
      · rcases hJ.2 m h z ((h4 z).1 hz) with g | g
        · left; rw [h1]; exact g
        · right; intro u hu
          obtain ⟨hu0, hup⟩ := never_fw H hu
          rw [hup]; exact g u hu0
      · exact absurd hz (h4 z)
      · have hzw := (h4 z).1 hz
        have hc : colAt r (t + 1) m ∈ mvFam := by
          rcases dodger_iff.1 hm with g | ⟨-, z', g⟩
          · exact g
          · exact absurd g (h3 _ z')
        obtain ⟨-, -, -, ⟨-, -, -, -, m2, m3, m4, -⟩, -⟩ := hA1.2
        have hu5 : ∀ u, Never r t₀ (t + 1) u → r.posAt (t + 1) u 1 + 5 < lpY r x t₀ := fun u hu =>
          wait5 hA1 (om_wait (never_om (by have := H.ht; omega) hu))
        rcases hmv _ hc with g | g | g | g
        · have hh' : Held r t m cMv1 w := by rw [← g, h2]; exact hh
          rcases wd_mv1_tgt hh' with ⟨-, g1⟩ | g1
          · right; intro u hu
            obtain ⟨hu0, hup⟩ := never_fw H hu
            have := (hDT m h u hu0).1
            rw [hup, hzw, g1]; linarith
          · left; rw [hzw, h1]; exact g1
        · obtain ⟨e, -, -, g1, -⟩ := m2 m g
          right; intro u hu
          rw [g1 z hz, al_v1]; linarith [hu5 u hu]
        · right; intro u hu
          linarith [hu5 u hu, ((m3 m g).2.2 z hz).1]
        · right; intro u hu
          linarith [hu5 u hu, ((m4 m g).2.2.1 z hz).1]
      · have hzw := h4 z hz
        rcases hJ.2 m h w hw with g | g
        · left
          rw [g, segment_same] at hs
          rw [hzw, g]; exact (Set.mem_singleton_iff.1 hs).symm
        · right; intro u hu
          obtain ⟨hu0, hup⟩ := never_fw H hu
          rw [hup, hzw]; exact g u hu0
    · exact absurd hz (hn z)

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **The line invariant on the window**, with the other window invariants. -/
theorem dj_window {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (hA : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s) (hW : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s)
    (hinv : ∀ s ≤ t, Inv r s) (hEnt : Entrants r {x, y} t) :
    ∀ s, t₀ ≤ s → s ≤ t → DJ r x y t₀ s := by
  have hI := al_window_inv inst r d hadm x y t₀ t hA hW hinv hEnt
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro h
    have hn := no_dodger_cut (hA t₀ le_rfl h) (hW t₀ le_rfl h)
    exact ⟨fun m hm => absurd hm (hn m), fun m hm => absurd hm (hn m)⟩
  | succ s hs ih =>
    intro hst
    obtain ⟨-, i2, i3, i4, -⟩ := hI s hs (by omega)
    obtain ⟨-, j2, -, -⟩ := hI (s + 1) (by omega) hst
    exact dj_step ⟨hs, hadm, fun u a b => hA u a (by omega), fun u a b => hW u a (by omega),
      (hW (s + 1) (by omega) hst).2.2.2.2.2.2.2.2.1, (hW (s + 1) (by omega) hst).1,
      hinv s (by omega), fun u hu => hEnt u (by omega), i2, j2, i4⟩ i3 (ih (by omega))

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- A landed robot is a selector of a definite side. -/
theorem wd_landed {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hA : ArrInvW r x y t₀ t) (hI : AlInv r x y t₀ t) {i : Fin k} (hom : Om r t i)
    (hN : ¬ Never r t₀ t i) : ∃ Q e, KA r x y t₀ t i Q e ∧
      2 * (e * (r.posAt t i 0 - cxAt r x y t)) = radAt r x y t := by
  obtain ⟨⟨q, hq, -⟩, -⟩ := hI
  rcases (hq i (Or.inr (Or.inr ⟨hom, hN⟩))).2 with K | K
  · exact ⟨_, _, K, ka_landed hA hom hN K⟩
  · exact absurd K (kb_landed hom hN)

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **No dodger on the side of a fresh dodge *Look*.** A landed looker: `KA.nd`.  Otherwise a dodger
of the side in the band is seen (`BandSight`), a lower one is on the line of the looker
(`DodgeTop'`), and of two robots of one line in one half window only the outermost is selected. -/
theorem wd_new_excl {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hA : ArrInvW r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (hI : AlInv r x y t₀ t)
    (hDT : DodgeTop' r t₀ t) (hJ : DJ r x y t₀ t) (hBS : BandSight r x y t₀ t)
    (i : Fin k) (hev : r.ev t = .look i) (hid : (r.state t).phase i = .idle) (hom : Om r t i) {z : P}
    (hf : Fresh r t i cMv1 z) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hie : 0 < e * (r.posAt t i 0 - cxAt r x y t)) (m : Fin k) (hmi : m ≠ i) (hm : Dodger r t m) :
    ¬ 0 < e * (r.posAt t m 0 - cxAt r x y t) := by
  intro hme
  have hR := r7 hA
  by_cases hN : Never r t₀ t i
  · obtain ⟨-, htop, e', he', g1, g2, -⟩ := mv1F hA hinv hE i hom z hf
    obtain rfl := same_side he he' hie g1
    obtain ⟨σ, hσ, hout, hT, hsec, -, -, hNM⟩ := wd_sel hA hE i hom hf he hie
    have hle : r.posAt t m 1 ≤ r.posAt t i 1 := by
      rcases dodger_iff.1 hm with h | ⟨h, -⟩
      · rcases wd_low_or hA hinv hE i hσ hT hsec m with h1 | h1
        · exact h1
        · exfalso
          have hprod : 0 < (r.posAt t m 0 - cxAt r x y t) * (r.posAt t i 0 - cxAt r x y t) := by
            have h2 := mul_pos hme hie
            have h3 : e * (r.posAt t m 0 - cxAt r x y t) * (e * (r.posAt t i 0 - cxAt r x y t)) =
                (r.posAt t m 0 - cxAt r x y t) * (r.posAt t i 0 - cxAt r x y t) := by
              linear_combination ((r.posAt t m 0 - cxAt r x y t) *
                (r.posAt t i 0 - cxAt r x y t)) * sq_sigma he
            rw [← h3]; exact h2
          have hs := hBS i hev hid hom ⟨σ, hσ, hout⟩ m hmi h hprod h1
          refine hNM _ (mem_vw i m σ (Or.inr hs)) (mv_moving _ h) ?_
          show 0 < σ * e * (flipX σ (r.posAt t m) 0 - cx (flipO σ (viewAt r t i)))
          rw [(vw hA hE i hσ hT).1, fl_side hσ]; exact hme
      · exact htop m (om_wait h)
    have heq : r.posAt t i 1 = r.posAt t m 1 := le_antisymm (hDT m hm i hN).1 hle
    obtain ⟨h1, h2⟩ := hJ.1 m hm i hN heq e he hme
    have h3 := not_lt.1 (fun h => h2 h g2)
    have h4 : e * (r.posAt t i 0 - cxAt r x y t) ≠ e * (r.posAt t m 0 - cxAt r x y t) := by
      intro h
      have h5 : r.posAt t i 0 = r.posAt t m 0 := by rcases he with rfl | rfl <;> linarith
      have := sep_of_inv r t hinv i m hmi.symm
      rw [al_ext h5 heq, dist_self] at this; norm_num at this
    exact wd_line hA hinv hE i hom hf he hie m heq.symm (lt_of_le_of_ne h3 h4) h1
  · obtain ⟨Q, e', K, h1⟩ := wd_landed hA hI hom hN
    obtain rfl := same_side he K.he hie (by linarith)
    exact K.nd m hmi hm hme

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **A fresh dodge *Look* shows that its side has room**: a `vertex` robot of the side higher than
`4` below the top would be seen (`bs_sees`), against the free-space test of `DodgeSel`. -/
theorem wd_room {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {x y : Fin k}
    {t₀ t : ℕ} (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (hinv : Inv r t)
    (hE : ∀ l, colAt r t l ∈ pivFam → l = x ∨ l = y) (hB : Band r x y t₀ t)
    (j : Fin k) (hom : Om r t j) {z : P}
    (hf : Fresh r t j cMv1 z) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hje : 0 < e * (r.posAt t j 0 - cxAt r x y t))
    (hno : ∀ m, m ≠ j → Dodger r t m → ¬ 0 < e * (r.posAt t m 0 - cxAt r x y t)) :
    Low r x y t₀ t e := by
  obtain ⟨hpv, -, e', he', g1, hjR, -⟩ := mv1F hA hinv hE j hom z hf
  obtain rfl := same_side he he' hje g1
  obtain ⟨σ, hσ, -, hT, hsec, -, hFS, -⟩ := wd_sel hA hE j hom hf he hje
  have hsep := sep_of_inv r t hinv
  have hlow := wd_low_or hA hinv hE j hσ hT hsec
  have hR7 := r7 hA
  have hD := hA.2.2.2.2.1
  have hj5 := wait5 hA (om_wait hom)
  have hP := hA.2.2.1
  have hRt := hA.2.2.2.1
  have hBO := bandOut_of hA hB
  have hpc : ∀ p, (p = x ∨ p = y) → colAt r t p = cPivot := by
    rintro p (rfl | rfl); exacts [hpv.1, hpv.2]
  obtain ⟨hEm, -, -, -, -, -, -, hVL, -, -, -, -, -, hVH⟩ := hW
  have hee := sq_sigma he
  obtain ⟨hcx, hrad, hpY⟩ := vw hA hE j hσ hT
  have hsqp : ∀ p, (p = x ∨ p = y) →
      (r.posAt t p 0 - cxAt r x y t) ^ 2 = radAt r x y t ^ 2 := by
    intro p hp
    unfold cxAt radAt
    rw [div_pow, sq_abs]
    rcases hp with rfl | rfl <;> ring
  have hp1 : ∀ p, (p = x ∨ p = y) → r.posAt t p 1 = lpY r x t₀ := by
    rintro p (rfl | rfl); exacts [hP.2.2.1, hP.2.2.2.1]
  have hds : ∀ v, dist (r.posAt t v) !₂[cxAt r x y t, lpY r x t₀] = radAt r x y t →
      (r.posAt t v 0 - cxAt r x y t) ^ 2 + (r.posAt t v 1 - lpY r x t₀) ^ 2 =
        radAt r x y t ^ 2 := by
    intro v h
    have h2 := pc_dist_sq (r.posAt t v) !₂[cxAt r x y t, lpY r x t₀]
    rw [al_v0, al_v1, h] at h2
    exact h2.symm
  -- the pivot of side `e`
  have hpe : ∃ w, (w = x ∨ w = y) ∧ e * (r.posAt t w 0 - cxAt r x y t) = radAt r x y t := by
    have h2 : (e * (r.posAt t x 0 - cxAt r x y t) - radAt r x y t) *
        (e * (r.posAt t x 0 - cxAt r x y t) + radAt r x y t) = 0 := by
      linear_combination hsqp x (Or.inl rfl) + (r.posAt t x 0 - cxAt r x y t) ^ 2 * hee
    rcases mul_eq_zero.1 h2 with h | h
    · exact ⟨x, Or.inl rfl, by linarith⟩
    · refine ⟨y, Or.inr rfl, ?_⟩
      have : r.posAt t y 0 - cxAt r x y t = -(r.posAt t x 0 - cxAt r x y t) := by
        unfold cxAt; ring
      rw [this]; linarith
  obtain ⟨w, hw, hwe⟩ := hpe
  intro v hv hve
  by_contra hcon
  push Not at hcon
  have hvp : v ≠ x ∧ v ≠ y := by
    constructor <;> rintro rfl
    · rw [hpv.1] at hv; exact absurd hv (by decide)
    · rw [hpv.2] at hv; exact absurd hv (by decide)
  have h1 := (hVL v (by rw [hv]; decide)).1
  have hcirc := hds v (hRt.2.2.2 (Or.inl hpv.1) (Or.inl hpv.2) v hv)
  have hsq : ∀ l, (e * (r.posAt t l 0 - cxAt r x y t)) ^ 2 = (r.posAt t l 0 - cxAt r x y t) ^ 2 :=
    fun l => by linear_combination (r.posAt t l 0 - cxAt r x y t) ^ 2 * hee
  have hv32 : 3 / 2 ≤ e * (r.posAt t v 0 - cxAt r x y t) := by
    by_contra hn
    push Not at hn
    have := hsq v
    nlinarith
  have hs : SeesFatBoundary (r.posAt t) j v := by
    have hwv : w ≠ v := by rcases hw with rfl | rfl <;> [exact hvp.1.symm; exact hvp.2.symm]
    have hws := pc_sep_sq (hsep w v hwv)
    refine bs_sees (r.posAt t) j v he hR7 hje hjR hj5 hv32 (by linarith) hcirc.le ?_
      (fun l hlj hlv => ?_)
    · rw [← hwe]
      rw [hp1 w hw] at hws
      have e1 : (e * (r.posAt t w 0 - cxAt r x y t) - e * (r.posAt t v 0 - cxAt r x y t)) ^ 2 =
          (r.posAt t w 0 - r.posAt t v 0) ^ 2 := by
        linear_combination (r.posAt t w 0 - r.posAt t v 0) ^ 2 * hee
      rw [e1, show (r.posAt t v 1 - lpY r x t₀) ^ 2 = (lpY r x t₀ - r.posAt t v 1) ^ 2 by ring]
      exact hws
    rcases hlow l with h | hhi
    · exact Or.inl ⟨h, hsep l j hlj⟩
    right
    have circ : (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 =
        radAt r x y t ^ 2 → lpY r x t₀ ≤ r.posAt t l 1 →
        r.posAt t l 1 + 1 ≤ lpY r x t₀ + radAt r x y t →
        (r.posAt t l 1 = lpY r x t₀ ∨ lpY r x t₀ + 3 ≤ r.posAt t l 1) →
        e * (r.posAt t l 0 - cxAt r x y t) ≤ -(3 / 2) ∨
        (0 < e * (r.posAt t l 0 - cxAt r x y t) ∧
          (r.posAt t l 0 - cxAt r x y t) ^ 2 + (r.posAt t l 1 - lpY r x t₀) ^ 2 =
            radAt r x y t ^ 2 ∧
          2 ≤ dist (r.posAt t l) (r.posAt t v) ∧
          (r.posAt t l 1 = lpY r x t₀ ∨ lpY r x t₀ + 3 ≤ r.posAt t l 1)) := by
      intro h1 h2 h3 h4
      have := hsq l
      rcases le_or_gt (e * (r.posAt t l 0 - cxAt r x y t)) 0 with h | h
      · left
        by_contra hn
        push Not at hn
        nlinarith
      · exact Or.inr ⟨h, h1, hsep l v hlv, h4⟩
    by_cases hp : l = x ∨ l = y
    · have h1 := hp1 l hp
      refine circ ?_ h1.ge (by linarith) (Or.inl h1)
      rw [h1, hsqp l hp]; ring
    push Not at hp
    have hcl : ∀ c : Col, c ∈ restFam → c ∈ waitingCol ∨ c ∈ mvFam ∨ c = cVertex ∨ c = cEmove := by
      decide
    rcases hcl _ (hRt.1 l hp.1 hp.2) with h | h | h | h
    · exfalso; linarith [wait5 hA h]
    · left
      obtain ⟨-, e', he', h1⟩ := hBO l h hhi
      have g3 := hno l hlj (Or.inl h)
      rcases al_eq_or he' he with h' | h' <;> rw [h'] at h1 <;> linarith
    · have h1 := (hVL l (by rw [h]; decide)).1
      have h2 := (hVH.1 l (by rw [h]; decide)).1
      exact circ (hds l (hRt.2.2.2 (Or.inl hpv.1) (Or.inl hpv.2) l h)) (by linarith) h1 (Or.inr h2)
    · rcases hEm l h with g | g
      · rw [hpv.1] at g; exact absurd g (by decide)
      · rw [hpv.2] at g; exact absurd g (by decide)
  have harc : (flipX σ (r.posAt t v), colAt r t v) ∈ arcS (flipO σ (viewAt r t j)) (σ * e) := by
    refine Finset.mem_filter.2 ⟨mem_vw j v σ (Or.inr hs), hv, ?_, ?_⟩
    · rw [hcx, fl_side hσ]; exact hve
    · rw [hpY]; show lpY r x t₀ ≤ flipX σ (r.posAt t v) 1
      rw [flip_apply1]; linarith
  have htop : r.posAt t v 1 ≤ topY (flipO σ (viewAt r t j)) (σ * e) := by
    have hle := Finset.le_sup' (fun z : P × Col => z.1 1) harc
    dsimp only at hle
    rw [flip_apply1] at hle
    unfold topY; rw [dite_eq_left ⟨_, harc⟩]
    exact hle.trans (le_max_right _ _)
  have h4 := hFS.2
  rw [hpY, hrad] at h4
  linarith

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- Room on a side is kept when no `move4` robot of the side turns `vertex`. -/
theorem wd_low_fw {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (H : Cx inst r d x y t₀ t) (hX : PF r x y t)
    {e : ℝ} (hL : Low r x y t₀ t e)
    (hn : ∀ l, colAt r t l = cMv4 → colAt r (t + 1) l = cVertex →
      ¬ 0 < e * (r.posAt t l 0 - cxAt r x y t)) : Low r x y t₀ (t + 1) e := by
  obtain ⟨hcx, hrad⟩ := wd_frame H.adm (H.A t H.ht (by omega)) hX
  intro v hv hvs
  rw [hcx] at hvs; rw [hrad]
  have hEE := (H.W t H.ht le_rfl).1
  by_cases hc : colAt r t v = cVertex
  · have := nd_still inst r d H.adm t v (by rw [hc]; decide)
    rw [this] at hvs ⊢; exact hL v hc hvs
  rcases rob_step inst r d H.adm t v with ⟨-, h2, -⟩ | ⟨-, -, -, h2, -⟩ | ⟨-, c, z, hh, h2, h1, -⟩ |
      ⟨-, z, -, -, h2, -⟩
  · exact absurd (h2 ▸ hv) hc
  · exact absurd (h2 ▸ hv) hc
  · rw [h1] at hvs
    obtain ⟨σ, O, hc'⟩ := held_src hh
    rcases vt_src _ _ _ (hc'.symm.trans (h2.symm.trans hv)) with h | h | h
    · exact absurd h hc
    · exact absurd (hEE v h) (fun g => g.elim hX.1 hX.2)
    · exact absurd hvs (hn v h hv)
  · exact absurd (h2 ▸ hv) hc

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **The step of the joint dodge clause.** -/
theorem du_step {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} {x y : Fin k} {t₀ t : ℕ} (H : Cx inst r d x y t₀ t)
    (hI : AlInv r x y t₀ t) (hDT : DodgeTop' r t₀ t) (hJ : DJ r x y t₀ t)
    (hBS : BandSight r x y t₀ t) (hU : DU r x y t₀ t) : DU r x y t₀ (t + 1) := by
  have hA := H.A t H.ht (by omega)
  have hW := H.W t H.ht le_rfl
  have hE := cx_E H t (by omega)
  have hB := hI.2.2.2
  have excl : ∀ i, SL r t i → Om r t i → ∀ z, Fresh r t i cMv1 z → ∀ e : ℝ, (e = 1 ∨ e = -1) →
      0 < e * (r.posAt t i 0 - cxAt r x y t) → ∀ m, m ≠ i → Dodger r t m →
      ¬ 0 < e * (r.posAt t m 0 - cxAt r x y t) := fun i hL hom z hf e he hie m hmi hm =>
    wd_new_excl hA H.inv hE hI hDT hJ hBS i hL.1 hL.2.1 hom hf he hie m hmi hm
  have hmv4 : ∀ v, colAt r t v = cMv4 → Dodger r t v := fun v hv => Or.inl (by rw [hv]; decide)
  intro l hl
  rcases dodger_new H hl with h | ⟨hL, hom, z, hf⟩
  · have hX := dodger_pf hW h
    obtain ⟨hcx, -⟩ := wd_frame H.adm hA hX
    obtain ⟨e, he, h1, h2, h3⟩ := hU l h
    obtain ⟨e', he', g1, g2⟩ := dodger_side H hB h
    obtain rfl := same_side he he' h1 g1
    refine ⟨e, he, by rw [hcx]; exact g2, fun m hml hm hme => ?_, wd_low_fw H hX h3 fun v hv hv' => ?_⟩
    · rw [hcx] at hme
      rcases dodger_new H hm with h' | ⟨hL, hom, z, hf⟩
      · obtain ⟨e', he', k1, k2⟩ := dodger_side H hB h'
        obtain rfl := same_side he he' hme k2
        exact h2 m hml h' k1
      · rw [hL.2.2.1] at hme
        exact excl m hL hom z hf e he hme l hml.symm h h1
    · refine h2 v ?_ (hmv4 v hv)
      rintro rfl
      rcases dodger_iff.1 hl with g | ⟨g, -⟩
      · rw [hv'] at g; exact absurd g (by decide)
      · unfold Om at g; rw [hv'] at g; exact absurd g (by decide)
  · obtain ⟨hpv, -, e, he, g1, -⟩ := mv1F hA H.inv hE l hom z hf
    have hX : PF r x y t := by constructor <;> [rw [hpv.1]; rw [hpv.2]] <;> decide
    obtain ⟨hcx, -⟩ := wd_frame H.adm hA hX
    have hno := excl l hL hom z hf e he g1
    refine ⟨e, he, by rw [hcx, hL.2.2.1]; exact g1, fun m hml hm => ?_,
      wd_low_fw H hX (wd_room hA hW H.inv hE hB l hom hf he g1 hno) fun v hv _ => ?_⟩
    · have hsn := sn_of_look H.adm hL.1 hml
      rw [hcx, hsn.1]
      rcases dodger_new H hm with h' | ⟨hL', -⟩
      · exact hno m hml h'
      · have := hL.1.symm.trans hL'.1
        injection this with this; exact absurd this.symm hml
    · refine hno v ?_ (hmv4 v hv)
      rintro rfl
      rcases hom with g | g <;> rw [hv] at g <;> exact absurd g (by decide)

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **The exceptional step** (a stale `vertex` *Compute* to `emove` without an expanding pivot; it is
excluded in `win_vert`, which is not needed here): every other robot is unchanged and none moves. -/
theorem wd_static {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {x y : Fin k} {t₀ t : ℕ}
    (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (h : ¬ EmoveExp r x y (t + 1)) :
    ∃ l₀, colAt r (t + 1) l₀ = cEmove ∧ (∀ l, r.posAt (t + 1) l = r.posAt t l) ∧
      ∀ l, l ≠ l₀ → SN r t l := by
  have h' : ∃ l₀, colAt r (t + 1) l₀ = cEmove ∧
      ¬ (colAt r (t + 1) x ∈ expFam ∨ colAt r (t + 1) y ∈ expFam) := by
    by_contra hn
    exact h fun l hl => by by_contra hn'; exact hn ⟨l, hl, hn'⟩
  obtain ⟨l₀, hc, hn⟩ := h'
  have hkeep : colAt r (t + 1) l₀ ≠ colAt r t l₀ := fun g =>
    hn (emoveExp_step_kept inst r d hadm x y t₀ t hA.2.2.2.2.2.1 hW.1 l₀ (g.symm.trans hc))
  rcases rob_step inst r d hadm t l₀ with g | g | ⟨hev, c, z, -, -, hp, -⟩ | ⟨-, z, -, -, g, -⟩
  · exact absurd g.2.1 hkeep
  · exact absurd g.2.2.2.1 hkeep
  · have hoth : ∀ l, l ≠ l₀ → SN r t l := by
      intro l hl
      rcases rob_step inst r d hadm t l with g | ⟨g, -⟩ | ⟨g, -⟩ | ⟨g | ⟨q, g⟩, -⟩
      · exact g
      · rw [hev] at g; cases g
      · rw [hev] at g; injection g with g; exact absurd g.symm hl
      · rw [hev] at g; cases g
      · rw [hev] at g; cases g
    refine ⟨l₀, hc, fun l => ?_, hoth⟩
    by_cases hl : l = l₀
    · rw [hl]; exact hp
    · exact (hoth l hl).1
  · exact absurd g hkeep

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **`DodgePath` at the successor**: an arrival is `StaleClear`, a robot making an idle *Look* is
`FreshLookClear`, and every other reservation shrinks (`si_res_step`). -/
theorem wd_path {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {d : PlaneEventCrash r} (hadm : RunAdmitted bhagatProg inst r d) {x y : Fin k} {t₀ t : ℕ}
    (hA : ArrInvW r x y t₀ t) (hW : Win r x y t₀ t) (hFL : FreshLookClear r x y t₀ t)
    (hSC : StaleClear r x y t₀ t) : DodgePath r x y t₀ (t + 1) := by
  have hDP : DodgePath r x y t₀ t := hW.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  intro j hj hid e he hje l hlj z hz q hq
  rcases dg_rstep inst r d hadm t j with ⟨h1, h2, h3⟩ | ⟨-, -, -, -, h3⟩ | ⟨-, a, cf, -, -, -, -, σ, -, -, h3⟩ |
      ⟨w, q', -, -, -, -, h3⟩ | ⟨w, hev, -⟩
  · by_cases hlook : r.ev t = .look l ∧ (r.state t).phase l = .idle
    · exact (hFL l hlook.1 hlook.2).2.2 j hlj.symm hj hid e he hje z hz q hq
    · have hj0 : colAt r t j = cMv1 := h2.symm.trans hj
      obtain ⟨hcx, -⟩ := wd_frame hadm hA (dodger_pf hW (Or.inl (by rw [hj0]; decide) : Dodger r t j))
      obtain ⟨hs, hb⟩ := si_res_step r t l hlook
      rw [h1, hcx] at hje hz
      obtain ⟨k1, k2⟩ := hDP j hj0 (h3.symm.trans hid) e he hje l hlj z hz q (hs hq)
      refine ⟨k1, ?_⟩
      rcases k2 with ⟨k2, k3⟩ | k2
      · left
        rw [k3] at hq
        exact ⟨by rw [h1]; exact k2, by rw [hb hq]; exact k3⟩
      · exact Or.inr k2
  · rw [h3] at hid; cases hid
  · rw [h3] at hid; cases hid
  · rw [h3] at hid; cases hid
  · exact hSC.2 j hev hj e he hje l hlj z hz q hq

open PhaseCertArrStepExpND PrefreeGeo PrefreeSel PrefreeStep PrefreeWindow in
/-- **The four clauses at the successor.** -/
theorem wd_main {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (x y : Fin k) (t₀ t : ℕ)
    (ht : t₀ ≤ t) (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {x, y} (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (hFL : FreshLookClear r x y t₀ t) (hSC : StaleClear r x y t₀ t) (hBS : BandSight r x y t₀ t)
    (hF : FreeInv r x y t₀ (t + 1)) :
    DodgeExcl r x y t₀ (t + 1) ∧ MvSide r x y (t + 1) ∧ DodgeHeld r x y t₀ (t + 1) ∧
      DodgePath r x y t₀ (t + 1) := by
  have hAt := hH t ht le_rfl
  have hWt := hWin t ht le_rfl
  have hinv' : ∀ s ≤ t, Inv r s := fun s hs => hinv s (by omega)
  have hent' : Entrants r {x, y} t := fun s hs => hent s (by omega)
  have hDP := wd_path hadm hAt hWt hFL hSC
  have hDH : DodgeHeld r x y t₀ t := hWt.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hMS : MvSide r x y t := hWt.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  have hU : DU r x y t₀ t := du_of hWt.2.2.2.1 hDH
  have hm3 : ∀ c : Col, c ∈ ({cMv2, cMv3, cMv4} : Finset Col) → c ∈ mvFam := by decide
  suffices h : DU r x y t₀ (t + 1) ∧ MvSide r x y (t + 1) from
    ⟨(du_excl h.1).1, h.2, (du_excl h.1).2, hDP⟩
  by_cases hEE : EmoveExp r x y (t + 1)
  · obtain ⟨hI, hFt, hDT, hHI, -⟩ := al_window_inv inst r d hadm x y t₀ t hH hWin hinv' hent' t ht le_rfl
    have hJ := dj_window inst r d hadm x y t₀ t hH hWin hinv' hent' t ht le_rfl
    have H : Cx inst r d x y t₀ t := ⟨ht, hadm, fun s h0 hs => by
        rcases Nat.lt_or_ge t s with g | g
        · obtain rfl : s = t + 1 := by omega
          exact ⟨hAt.1, hA⟩
        · exact hH s h0 g, hWin,
      offStill_step inst r d hadm t₀ t ht hWt.2.2.2.2.2.2.2.2.1, hEE, hinv t (by omega), hent, hFt, hF, hHI⟩
    refine ⟨du_step H hI hDT hJ hBS hU, fun l hl => ?_⟩
    have hB1 := band_step H hI.2.2.2 fun l hom hN _ => by
      obtain ⟨Q, e, K, h1⟩ := wd_landed hAt hI hom hN
      have hR := r7 hAt
      rw [al_abs K.he (by linarith)]; exact h1
    obtain ⟨e, he, h1, h2, -⟩ := hB1 l (Or.inl (hm3 _ hl))
    exact ⟨e, he, cd_side h1, fun z hz => cd_side (h2 (hm3 _ hl) z hz)⟩
  · obtain ⟨l₀, hc, hp, hsn⟩ := wd_static hadm hAt hWt hEE
    have hcx : cxAt r x y (t + 1) = cxAt r x y t := by unfold cxAt; rw [hp, hp]
    have hrad : radAt r x y (t + 1) = radAt r x y t := by unfold radAt; rw [hp, hp]
    have hback : ∀ l, Dodger r (t + 1) l → Dodger r t l := by
      intro l hl
      have hne : l ≠ l₀ := by
        rintro rfl
        rcases dodger_iff.1 hl with g | ⟨g, -⟩
        · rw [hc] at g; exact absurd g (by decide)
        · unfold Om at g; rw [hc] at g; exact absurd g (by decide)
      obtain ⟨-, h2, h3, -⟩ := hsn l hne
      rcases dodger_iff.1 hl with g | ⟨g, z, g'⟩
      · exact Or.inl (h2 ▸ g)
      · exact dodger_iff.2 (Or.inr ⟨om_of h2 g, z, (h3 _ z).1 g'⟩)
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩
    · obtain ⟨e, he, h1, h2, h3⟩ := hU l (hback l hl)
      refine ⟨e, he, by rw [hp, hcx]; exact h1, fun m hm hmd => by
        rw [hp, hcx]; exact h2 m hm (hback m hmd), fun v hv hve => ?_⟩
      rw [hp, hcx] at hve
      rw [hp, hrad]
      refine h3 v ?_ hve
      have hne : v ≠ l₀ := by rintro rfl; rw [hc] at hv; exact absurd hv (by decide)
      rw [← (hsn v hne).2.1]; exact hv
    · have hne : l ≠ l₀ := by rintro rfl; rw [hc] at hl; exact absurd hl (by decide)
      obtain ⟨-, h2, -, h4⟩ := hsn l hne
      obtain ⟨e, he, h1, h5⟩ := hMS l (h2 ▸ hl)
      exact ⟨e, he, by rw [hp, hcx]; exact h1, fun z hz => by rw [hcx]; exact h5 z ((h4 z).1 hz)⟩

/-- **#3797 piece**: `Win` clauses DodgeExcl, MvSide, DodgeHeld, DodgePath, FreeSide at the successor (win_dodge). -/
theorem win_dodge (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (a b : Fin k)
    (x y : Fin k) (t₀ t : ℕ) (hxy : ({x, y} : Finset (Fin k)) = {a, b}) (ht : t₀ ≤ t)
    (hH : ∀ s, t₀ ≤ s → s ≤ t → ArrInvW r x y t₀ s)
    (hWin : ∀ s, t₀ ≤ s → s ≤ t → Win r x y t₀ s) (hinv : ∀ s ≤ t + 1, Inv r s)
    (hent : Entrants r {a, b} (t + 1)) (hno : NoEntryRule r {a, b} t)
    (hX : ExpNoDodge r x y (t + 1)) (hA : ArrInv r x y t₀ (t + 1))
    (hFL : FreshLookClear r x y t₀ t) (hSC : StaleClear r x y t₀ t)
    (hBS : BandSight r x y t₀ t) (hENF : ExpNoFree r x y (t + 1))
    (hF : FreeInv r x y t₀ (t + 1)) (hAL : AlignLow r x y t₀ (t + 1)) :
    DodgeExcl r x y t₀ (t + 1) ∧ MvSide r x y (t + 1) ∧ DodgeHeld r x y t₀ (t + 1) ∧
      DodgePath r x y t₀ (t + 1) ∧ FreeSide r x y t₀ (t + 1) := by
  have hmain : DodgeExcl r x y t₀ (t + 1) ∧ MvSide r x y (t + 1) ∧ DodgeHeld r x y t₀ (t + 1) ∧
      DodgePath r x y t₀ (t + 1) := by
    have hent' : Entrants r {x, y} (t + 1) := by rw [hxy]; exact hent
    exact wd_main inst r d hadm x y t₀ t ht hH hWin hinv hent' hA hFL hSC hBS hF
  obtain ⟨hDE, hMS, hDH, hDP⟩ := hmain
  refine ⟨hDE, hMS, hDH, hDP, freeSide_of hF hDE hDH hAL fun h => ?_⟩
  have hgap := hA.2.1.2.2.2.2.2.1
  rw [h, sub_self, abs_zero] at hgap
  norm_num at hgap

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertArrStepWinDodge
