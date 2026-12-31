module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS2Cut
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove
public import MobilityMatters.Survey.MutualVisibility.Shared.EUsSeg
public import MobilityMatters.Survey.MutualVisibility.Shared.EUsTop
public import MobilityMatters.Survey.MutualVisibility.Shared.DupEUsEnd
public import MobilityMatters.Survey.MutualVisibility.Shared.DupEBetween
public import MobilityMatters.Survey.MutualVisibility.Shared.EUpSightCommon

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): PhaseCertS2NoEntPreEnt (piece of #3818): case S2, after `b` shows a leader colour and before the first ready time, no other robot sees the branch-4 view

Piece of hub task #3818 (`PhaseCertS2NoEntPre.noent_pre`, case S2 before the first ready time).
Common hypotheses: an admitted run from a legal start of case S2 (`i` the unique robot of the
topmost start line), `b ≠ i` the robot with the first entering idle *Look* among the robots other
than `i` (`hfirst`), the certificate `Inv ∧ PhaseQ (S2Pre …)` and no ready time up to `m`.  At `m`
a robot `l ∉ {i, b}` takes an idle *Look* showing `off` and sees the branch-4 view of `selectRule`
(`EntryRule.Branch4`, in global coordinates); `b` took an idle *Look* at `m' ≤ m` showing `off` and
saw the branch-4 view too (its first entering *Look*).  The other cases of `noent_pre` (nothing
seen above, a seen `cand`/`mid` robot) are proved in `PhaseCertS2NoEntPre`, which also derives
these hypotheses.  The prefix invariant `PhaseCertS2Step.SQ` (`s2_q_all`, proved from `S2Pre`,
separation and `¬ ReadyS1`) is available: every robot shows `off`, `mid`, `cand`, `vertical move`,
`horizontal move`, `align move` or `pivot`; a robot of `qFam` is more than `8` above the start of
`i`; `i`, `b` showing `off`/`mid`/`cand` are at their starts; no robot other than `i` shows `cand`
or `mid`.  Old global-form pieces with the same geometry: #3519 (`b4_window`), #3637, #3638,
#3613, #3521, #3644, #3645, #3522.

**To prove** `b4_ent`: if `b` shows a colour of `candFam ∪ pivFam` at `m` (`hE`; before the first
ready time this is `vertical move`, `horizontal move`, `align move` or `pivot`), the branch-4 view
of `l` at `m` (exactly one robot seen above, a `pivot`; one pivot seen; no `candFam` colour seen;
every seen line-mate nearer to `aboveX`) is impossible.  Route (#3521/#3522 in prefix form): `b`
went up from its start (the far end of the second start line from `i`'s `x`) straight to the
height of `i`, then moved horizontally away from `i` and turned `pivot` there; `l` sees `b` (it is
then a seen `candFam` robot, or a second pivot / second robot above) or sees another robot above
it (#3645, #3641, #3642); `b` showing `pivot` level with `i` before any ready time contradicts
`hnr` (`ReadyS1` at `m`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 case S2, Lemma 3.1 (#3444 in prefix form) | `b4_ent` | PROVED |
| [Bhagat2024Fat] §3.2 case S2, Lemma 3.1 (#3444 in prefix form) | `b4_ent` | PROVED here (hub task #3851) |
| (helper, geometry) a robot more than `2` below another, with every other robot not above the first or not below the second, sees it | `e_top_sees` | PROVED |
| (helper, geometry, #3638 with two high robots) a robot below another sees a robot above it other than two high robots | `e_low_sees2` | PROVED |
| (helper, rule) a `horizontal move` robot seeing nothing above it stays (`horizontal move` or `pivot`) | `e_hm` | PROVED |
| (helper, run) one event on one robot, the *Look* of a *Compute* after an idle time (`snap_since`) | `e_ev` | PROVED |
| (helpers; `e_between`, `e_low_sees`, `e_hd` apply `Shared.DupEBetween`, `e_us_top`, `e_us_seg`, `e_us_end` apply other `Shared` modules, `e_stay` is applied by `PhaseCertS2NoEntPre.nep_stay`, the others are local copies of `PhaseCertS2NoEntPreWin.w_*`) | `e_up_sight`, `e_low_sees`, `e_sees_line`, `e_far`, `e_stay`, … | PROVED |

Proof (hub task #3851).  On the prefix `S2Pre`, separation and `SQ` hold as in `b4_win`; `b` is
`off` at its start up to `m'` (`e_stay`), so at `m'` the single robot seen above `b` is `i`,
showing `pivot` at a point `H`.  While `b` has not shown `pivot`, `i` keeps `pivot` at `H`
(`pivot_quiet`: no two-pivot view and at most one pivot seen).  **Trace of `b`** (`KB`, by strong
induction from `m'`, the *Look* of each *Compute* after `m'` by `snap_since`): a `vertical move` of
`b` lies on the vertical segment from its start to `T = (x_b, H 1)` and targets `T` (branch 4 of
`selectRule`: the only robots seen above are `pivot`, i.e. `i`, so `aboveY = H 1`); a
`horizontal move` or `pivot` of `b` is at height `H 1` with targets at that height (`hDest` keeps
the height; `hmoveRule` sees nothing above `H 1`, so `align move` never occurs).  If `b` shows
`pivot` up to `m`, at its first `pivot` time `b` and `i` are two `pivot` robots at height `H 1`,
every other robot `off`/`mid` more than `8` below: a ready time, contradicting `hnr`.  Otherwise
`b` shows `vertical move` or `horizontal move` (colours of `candFam`, which `l` must not see).  If
`b` is still at its start, `l` and `b` are both the far end of the second start line from `H 0`
(the `b4_win` argument, `key`), so `l = b`.  Otherwise `b` is above `l` and not above `H 1`; if
`b` is at most `2` above the start of `i`, `l` sees a robot above it other than `i` (`e_low_sees`),
`b` or an `off`/`mid` robot; if higher, `l` sees an `off`/`mid` robot above it when there is one
(`e_low_sees2`), and otherwise `l` sees `b` (`e_top_sees`).  Each contradicts the branch-4 view.
The hypotheses `hk`, `hfat`, `hfirst`, `hev`, `hidle`, `hoff`, `hev'` are not needed.  Axioms:
propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2NoEntPreEnt

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-! Copies of `PivotsS1UpSight.us_dsq`, `us_top`, `us_seg`, `us_end`, `up_sight` (hub task #3613),
kept local to stay within the import budget; the `us_top`, `us_seg` and `us_end` ones
apply `MutualVisibility/Shared`. -/

theorem e_us_dsq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- The top point of a unit disc lies on its boundary. -/
theorem e_us_top (x : P) (Y : ℝ) (hx : x 1 = Y) : dist (!₂[x 0, Y + 1] : P) x = 1 := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.eus_top x Y hx

/-- Coordinates of a point of the horizontal segment at height `Y + 1`. -/
theorem e_us_seg (a b Y θ : ℝ) :
    (!₂[a, Y + 1] + θ • (!₂[b, Y + 1] - !₂[a, Y + 1]) : P) 0 = a + θ * (b - a) ∧
    (!₂[a, Y + 1] + θ • (!₂[b, Y + 1] - !₂[a, Y + 1]) : P) 1 = Y + 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.eus_seg a b Y θ

/-- A point of the segment between `a` and `b` that is not strictly inside it is an end. -/
theorem e_us_end {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hb : ¬ (min a b < a + θ * (b - a) ∧ a + θ * (b - a) < max a b)) :
    a + θ * (b - a) = a ∨ a + θ * (b - a) = b :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_e_us_end h0 h1 hb

/-- **Two adjacent robots of a horizontal line see each other.** -/
theorem e_up_sight {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (l n : Fin k) (_hln : l ≠ n) (Y : ℝ) (hl : c l 1 = Y) (hn : c n 1 = Y)
    (hbetw : ∀ m, m ≠ l → m ≠ n → c m 1 = Y →
      ¬ (min (c l 0) (c n 0) < c m 0 ∧ c m 0 < max (c l 0) (c n 0)))
    (hoff : ∀ m, m ≠ l → m ≠ n → c m 1 ≤ Y ∨ Y + 2 < c m 1) :
    SeesFatBoundary c l n :=
  MobilityMatters.Survey.MutualVisibility.Shared.eup_sight c hsep l n _hln Y hl hn hbetw hoff

/-- Thin application of `Shared.dup_e_between` (hub task #6618). -/
theorem e_between (u w z : ℝ) (huw : 0 < u * w) (huz : 0 < u * z) (hlt : |u| < |w|)
    (h1 : min u w < z) (h2 : z < max u w) : |u| < |z| ∧ |z| < |w| := by
  apply MobilityMatters.Survey.MutualVisibility.Shared.dup_e_between
  all_goals assumption

/-- **A high robot sees every robot of the highest other line** (plane geometry): if robot `d`
is more than `2` above the line `Y` and every other robot is not above `Y`, then `d` sees every
robot `l` on `Y` (segment between the top points). -/
theorem e_sees_line {k : ℕ} (c : Fin k → P) (hsep : ∀ x y, x ≠ y → 2 ≤ dist (c x) (c y))
    (d l : Fin k) (Y : ℝ) (hl : c l 1 = Y) (hd : Y + 2 < c d 1)
    (hoth : ∀ m, m ≠ d → c m 1 ≤ Y) : SeesFatBoundary c d l :=
  MobilityMatters.Survey.MutualVisibility.Shared.eup_sees_line c hsep d l Y hl hd hoth

/-- Thin application of `Shared.dup_e_low_sees` (hub task #6618). -/
theorem e_low_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i d e0 : Fin k) (he0i : e0 ≠ i) (hde0 : c d 1 < c e0 1) (Z : ℝ)
    (hZ : ∀ j, j ≠ i → c j 1 ≤ Z) (hi : Z + 2 < c i 1) :
    ∃ e, e ≠ d ∧ e ≠ i ∧ c d 1 < c e 1 ∧ SeesFatBoundary c d e := by
  apply MobilityMatters.Survey.MutualVisibility.Shared.dup_e_low_sees
  all_goals assumption

/-- Thin application of `Shared.dup_e_hd` (hub task #6618). -/
theorem e_hd (p : P) (O : Finset (P × Col)) (x : P × Col) (hx : x ∈ oth p O)
    (hb : x.1 1 < p 1) :
    |x.1 0 - p 0| < 8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ) := by
  apply MobilityMatters.Survey.MutualVisibility.Shared.dup_e_hd
  all_goals assumption

/-- **The horizontal target of a `vertical move` robot is beyond every seen lower robot**
(rule level, global coordinates): two seen robots below it lie on the same side of the target. -/
theorem e_far {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (q₁ q₂ : P × Col) (h₁ : q₁ ∈ oth p O) (h₂ : q₂ ∈ oth p O)
    (hb₁ : q₁.1 1 < p 1) (hb₂ : q₂.1 1 < p 1) :
    0 < (q₁.1 0 - (gRule σ p cVmove O).2 0) * (q₂.1 0 - (gRule σ p cVmove O).2 0) :=
  MobilityMatters.Survey.MutualVisibility.Shared.eup_far hσ p O q₁ q₂ h₁ h₂ hb₁ hb₂

/-! New helpers of this piece (hub task #3851). -/

/-- The bottom point of a unit disc lies on its boundary. -/
theorem e_bot (x : P) : dist (!₂[x 0, x 1 - 1] : P) x = 1 := by
  have h := e_us_dsq (!₂[x 0, x 1 - 1] : P) x
  have h0 : (!₂[x 0, x 1 - 1] : P) 0 = x 0 := by simp
  have h1 : (!₂[x 0, x 1 - 1] : P) 1 = x 1 - 1 := by simp
  rw [h0, h1] at h
  have h' : dist (!₂[x 0, x 1 - 1] : P) x ^ 2 = 1 := by rw [h]; ring
  have hd := dist_nonneg (x := (!₂[x 0, x 1 - 1] : P)) (y := x)
  exact le_antisymm (by nlinarith) (by nlinarith)

/-- A point of a segment between two points of height `h` has height `h`. -/
theorem e_seg_h {x y z : P} {h : ℝ} (hx : x 1 = h) (hy : y 1 = h) (hz : z ∈ segment ℝ x y) :
    z 1 = h := by
  obtain ⟨θ, -, rfl⟩ := pc_segment_parameter x y z hz
  have e : (x + θ • (y - x) : P) 1 = x 1 + θ * (y 1 - x 1) := by simp
  rw [e, hx, hy]; ring

/-- A point of a vertical segment going up from `x` to `T`. -/
theorem e_seg_v {x T z : P} (h0 : T 0 = x 0) (h1 : x 1 < T 1) (hz : z ∈ segment ℝ x T) :
    z 0 = x 0 ∧ x 1 ≤ z 1 ∧ z 1 ≤ T 1 ∧ (z ≠ x → x 1 < z 1) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := pc_segment_parameter x T z hz
  have e0 : (x + θ • (T - x) : P) 0 = x 0 + θ * (T 0 - x 0) := by simp
  have e1 : (x + θ • (T - x) : P) 1 = x 1 + θ * (T 1 - x 1) := by simp
  rw [e0, e1, h0]
  refine ⟨by ring, by nlinarith, by nlinarith, fun hne => ?_⟩
  rcases eq_or_lt_of_le hθ0 with h | h
  · exfalso; apply hne; rw [← h]; simp
  · nlinarith

/-- Real inequality behind `e_top_sees`. -/
theorem e_real (X a G θ : ℝ) (ha : 0 ≤ a) (hG : 0 < G) (hθ0 : 0 ≤ θ)
    (hu : X ^ 2 + (1 + a + θ * G) ^ 2 ≤ 1) : X = 0 ∧ a = 0 ∧ θ = 0 := by
  have h1 : 0 ≤ θ * G := mul_nonneg hθ0 hG.le
  have hA : a + θ * G = 0 := by nlinarith [sq_nonneg X, sq_nonneg (a + θ * G)]
  have ha0 : a = 0 := by linarith
  have hθG : θ * G = 0 := by linarith
  have hθ : θ = 0 := by
    rcases mul_eq_zero.1 hθG with h | h
    · exact h
    · exact absurd h hG.ne'
  rw [ha0, hθ, zero_mul] at hu
  norm_num at hu
  exact ⟨hu, ha0, hθ⟩

/-- **A robot sees a robot more than `2` above it when every other robot is not above the
first or not below the second** (plane geometry): the segment from the top point of `d` to the
bottom point of `f`. -/
theorem e_top_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d f : Fin k) (hgap : c d 1 + 2 < c f 1)
    (hoth : ∀ j, j ≠ d → j ≠ f → c j 1 ≤ c d 1 ∨ c f 1 ≤ c j 1) :
    SeesFatBoundary c d f := by
  refine ⟨!₂[c d 0, c d 1 + 1], Metric.mem_sphere.2 (e_us_top (c d) (c d 1) rfl),
    !₂[c f 0, c f 1 - 1], Metric.mem_sphere.2 (e_bot (c f)), fun j hjd hjf => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := pc_segment_parameter _ _ w hw
  rw [Metric.mem_closedBall] at hwb
  have hu := (pc_unit_sq _ _).1 hwb
  have e0 : (!₂[c d 0, c d 1 + 1] + θ • (!₂[c f 0, c f 1 - 1] - !₂[c d 0, c d 1 + 1]) : P) 0 =
      c d 0 + θ * (c f 0 - c d 0) := by simp
  have e1 : (!₂[c d 0, c d 1 + 1] + θ • (!₂[c f 0, c f 1 - 1] - !₂[c d 0, c d 1 + 1]) : P) 1 =
      c d 1 + 1 + θ * (c f 1 - 1 - (c d 1 + 1)) := by simp
  rw [e0, e1] at hu
  have hs := pc_sep_sq (hsep d j (Ne.symm hjd))
  have hs' := pc_sep_sq (hsep f j (Ne.symm hjf))
  have hG0 : 0 < c f 1 - c d 1 - 2 := by linarith
  rcases hoth j hjd hjf with hj | hj
  · have e2 : c d 1 + 1 + θ * (c f 1 - 1 - (c d 1 + 1)) - c j 1 =
        1 + (c d 1 - c j 1) + θ * (c f 1 - c d 1 - 2) := by ring
    rw [e2] at hu
    obtain ⟨hX, ha, hθ⟩ := e_real _ _ _ _ (by linarith) hG0 hθ0 hu
    rw [hθ, zero_mul, add_zero] at hX
    rw [hX, show c d 1 - c j 1 = 0 from ha] at hs
    norm_num at hs
  · have e2 : (c d 1 + 1 + θ * (c f 1 - 1 - (c d 1 + 1)) - c j 1) ^ 2 =
        (1 + (c j 1 - c f 1) + (1 - θ) * (c f 1 - c d 1 - 2)) ^ 2 := by ring
    rw [e2] at hu
    obtain ⟨hX, ha, hθ⟩ := e_real _ _ _ _ (by linarith) hG0 (by linarith) hu
    have hθ' : θ = 1 := by linarith
    rw [hθ'] at hX
    have hX' : c f 0 - c j 0 = 0 := by linarith
    rw [hX', show c f 1 - c j 1 = 0 by linarith] at hs'
    norm_num at hs'

/-- **A robot below another sees a robot above it other than two high robots `i`, `b`**
(plane geometry, from `e_low_sees`): move `b` far below every robot, apply `e_low_sees`, and note
that the sight segment stays below the real disc of `b`. -/
theorem e_low_sees2 {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i b d e0 : Fin k) (hib : i ≠ b) (he0i : e0 ≠ i) (he0b : e0 ≠ b) (hdb : d ≠ b)
    (hde0 : c d 1 < c e0 1) (Z : ℝ)
    (hZ : ∀ j, j ≠ i → j ≠ b → c j 1 ≤ Z) (hi : Z + 2 < c i 1) (hb : Z + 2 < c b 1) :
    ∃ e, e ≠ d ∧ e ≠ i ∧ e ≠ b ∧ c d 1 < c e 1 ∧ SeesFatBoundary c d e := by
  classical
  have hdi : d ≠ i := by
    intro h
    rw [h] at hde0
    linarith [hZ e0 he0i he0b]
  obtain ⟨L, hLj⟩ : ∃ L : ℝ, ∀ j, L + 3 ≤ c j 1 := by
    refine ⟨c d 1 - 3 - ∑ j, |c j 1 - c d 1|, fun j => ?_⟩
    have h1 : |c j 1 - c d 1| ≤ ∑ j, |c j 1 - c d 1| :=
      Finset.single_le_sum (f := fun j => |c j 1 - c d 1|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 := neg_abs_le (c j 1 - c d 1)
    linarith
  set c' : Fin k → P := Function.update c b !₂[c b 0, L] with hc'
  have hc'b : c' b = !₂[c b 0, L] := by rw [hc']; simp
  have hc'o : ∀ j, j ≠ b → c' j = c j := by
    intro j hj
    rw [hc']
    simp [hj]
  have hL1 : (!₂[c b 0, L] : P) 1 = L := by simp
  have hfar : ∀ j, j ≠ b → 2 ≤ dist (c' b) (c j) := by
    intro j hj
    rw [hc'b]
    have hd := pc_dist_sq (!₂[c b 0, L] : P) (c j)
    rw [hL1] at hd
    have h3 := hLj j
    have h9 : 9 ≤ (L - c j 1) ^ 2 := by nlinarith
    have hdn := dist_nonneg (x := (!₂[c b 0, L] : P)) (y := c j)
    by_contra hn
    have hn' := not_le.1 hn
    nlinarith [sq_nonneg ((!₂[c b 0, L] : P) 0 - c j 0)]
  have hsep' : ∀ a a', a ≠ a' → 2 ≤ dist (c' a) (c' a') := by
    intro a a' hab
    by_cases ha : a = b
    · rw [ha] at hab ⊢
      rw [hc'o a' (Ne.symm hab)]
      exact hfar a' (Ne.symm hab)
    · by_cases hb' : a' = b
      · rw [hb'] at hab ⊢
        rw [hc'o a ha, dist_comm]
        exact hfar a ha
      · rw [hc'o a ha, hc'o a' hb']
        exact hsep a a' hab
  have hZ' : ∀ j, j ≠ i → c' j 1 ≤ Z := by
    intro j hj
    by_cases hjb : j = b
    · rw [hjb, hc'b, hL1]
      linarith [hLj d, hZ d hdi hdb]
    · rw [hc'o j hjb]
      exact hZ j hj hjb
  obtain ⟨e, hed, hei, he1, hse⟩ := e_low_sees c' hsep' i d e0 he0i
    (by rw [hc'o d hdb, hc'o e0 he0b]; exact hde0) Z hZ' (by rw [hc'o i hib]; exact hi)
  have heb : e ≠ b := by
    intro h
    rw [h, hc'b, hc'o d hdb, hL1] at he1
    linarith [hLj d]
  rw [hc'o d hdb, hc'o e heb] at he1
  refine ⟨e, hed, hei, heb, he1, ?_⟩
  obtain ⟨p, hp, q, hq, hall⟩ := hse
  rw [hc'o d hdb] at hp
  rw [hc'o e heb] at hq
  refine ⟨p, hp, q, hq, fun j hjd hje => ?_⟩
  by_cases hjb : j = b
  · rw [hjb, Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hw, hwb⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := pc_segment_parameter p q w hw
    rw [Metric.mem_closedBall] at hwb
    have hv := (pc_vertical (by rw [dist_comm]; exact hwb)).1
    have hw1 : (p + t • (q - p) : P) 1 = p 1 + t * (q 1 - p 1) := by simp
    rw [hw1] at hv
    have hpd : dist (c d) p ≤ 1 := by rw [dist_comm]; exact (Metric.mem_sphere.1 hp).le
    have hqd : dist (c e) q ≤ 1 := by rw [dist_comm]; exact (Metric.mem_sphere.1 hq).le
    have hp1 := (pc_vertical hpd).2
    have hq1 := (pc_vertical hqd).2
    have hd1 := hZ d hdi hdb
    have he1' := hZ e hei heb
    nlinarith
  · have h := hall j hjd hje
    rwa [hc'o j hjb] at h

/-- The rule of a `horizontal move` robot that sees no robot above it: stay, as `horizontal move`
or `pivot`. -/
theorem e_hm (p : P) (O : Finset (P × Col)) (hF : ∀ x ∈ oth p O, ¬ p 1 < x.1 1) :
    hmoveRule p O = (cHmove, p) ∨ hmoveRule p O = (cPivot, p) := by
  have hne : ¬ ((oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1)).Nonempty := by
    rintro ⟨x, hx⟩
    obtain ⟨hx1, -, hx2⟩ := Finset.mem_filter.1 hx
    exact hF x hx1 hx2
  unfold hmoveRule
  rw [dite_eq_right_iff.2 (fun h => absurd h hne)]
  split_ifs <;> simp

/-- The target of a `vertical move` robot keeps its height (`hDest`, global coordinates). -/
theorem e_vm_h (σ : ℝ) (p : P) (O : Finset (P × Col)) :
    (gRule σ p cVmove O).1 = cHmove ∧ (gRule σ p cVmove O).2 1 = p 1 := by
  refine ⟨by rw [PhaseCertS1Step.p1_g1, PhaseCertS1Step.p1_b_vmove], ?_⟩
  rw [PhaseCertS1Step.p1_g2, PhaseCertS1Step.p1_b_vmove]
  show hDest _ _ 1 = p 1
  simp [hDest, flipX]

/-- One event on one robot, with the *Look* of a *Compute* after a time `t₀` at which the robot
was idle (as `PhaseCertS2Step.s2_ev`, with `snap_since` for the *Look* time). -/
theorem e_ev {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t₀ t : ℕ) (ht : t₀ ≤ t)
    (l : Fin k) (hid0 : (r.state t₀).phase l = .idle) :
    (colAt r (t + 1) l = colAt r t l ∧ r.posAt (t + 1) l = r.posAt t l ∧
      ∀ y : P, (r.state (t + 1)).phase l = .moving y ↔ (r.state t).phase l = .moving y) ∨
    (∃ m σ, t₀ ≤ m ∧ m < t ∧ r.ev m = .look l ∧ (r.state m).phase l = .idle ∧
      (σ = 1 ∨ σ = -1) ∧
      colAt r t l = colAt r m l ∧ r.posAt (t + 1) l = r.posAt m l ∧
      colAt r (t + 1) l = (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∧
      (r.state (t + 1)).phase l =
        .moving (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).2) ∨
    (colAt r (t + 1) l = colAt r t l ∧ ∃ y : P, (r.state t).phase l = .moving y ∧
      (r.state (t + 1)).phase l = .moving y ∧ r.posAt (t + 1) l ∈ segment ℝ (r.posAt t l) y) ∨
    (colAt r (t + 1) l = colAt r t l ∧ ∃ y : P, (r.state t).phase l = .moving y ∧
      (r.state (t + 1)).phase l = .idle ∧ r.posAt (t + 1) l = y) := by
  have hc := PhaseCertS1Step.p1_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) l
  rw [← PhaseCertS1Step.p1_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a', cf, hph', hc⟩ | ⟨y, q, hy', hq, hc, hp⟩ |
      ⟨hev, y, hy', hc, hp⟩
  · left
    refine ⟨?_, ?_, fun y => by rw [hp]⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; rfl
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; rfl
  · left
    refine ⟨?_, ?_, fun y => ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; rfl
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; rfl
    · rw [hp, hidle]
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · right; left
    obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ := Bridge.compute_gRule inst r d hadm t l a' cf hev hph'
    have hcolt := (tgt_looked inst r d hadm t l a' cf hph').2.1
    rcases snap_since r t₀ t ht l a' cf hph' with ⟨s, hs0, hst, hevs, hidles, hcf, -⟩ |
        ⟨h0, -⟩
    · subst hcf
      refine ⟨s, σ, hs0, hst, hevs, hidles, hσ, hcolt.symm, ?_, hcol', hph''⟩
      show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]
      exact hposcf.symm
    · rw [hid0] at h0; cases h0
  · right; right; left
    refine ⟨?_, y, hy', by rw [hp]; exact hy', ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; try rfl
    · show ((r.state (t + 1)).conf l).1.1 ∈ _
      rw [hc]
      exact hq
  · right; right; right
    refine ⟨?_, y, hy', hp, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; try rfl
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; try rfl

/-- A robot showing `vertical move` or a colour of `qFam` keeps one of these colours (as
`PhaseCertS2NoEntPre.nep_stay`, which imports this file). -/
theorem e_stay {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (j : Fin k) (s : ℕ)
    (h : colAt r s j = cVmove ∨ colAt r s j ∈ qFam) :
    ∀ t, s ≤ t → colAt r t j = cVmove ∨ colAt r t j ∈ qFam := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    by_cases hne : colAt r (t + 1) j = colAt r t j
    · rw [hne]; exact ih
    obtain ⟨u, -, -, -, hcu, σ, -, hcol⟩ := EntryLook.entry_look inst r d hadm t j hne
    right
    rw [hcol, PhaseCertS1Step.p1_g1, hcu]
    rcases ih with hv | hq
    · rw [hv, vmove_out]
      show cHmove ∈ qFam
      decide
    · exact q_rule _ _ _ hq

/-- No branch-4 *Look* of `l ∉ {i, b}` once `b` shows a leader colour, before the first ready time. -/
theorem b4_ent
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, l ≠ i → inst.start l 1 < inst.start i 1)
    (b : Fin k) (hbi : b ≠ i)
    (hfirst : ∀ m l, l ≠ i → r.ev m = .look l → (r.state m).phase l = .idle →
      colAt r m l ∉ candFam ∪ pivFam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (gRule σ (r.posAt m l) (colAt r m l) (viewAt r m l)).1 ∈ candFam ∪ pivFam →
      ∃ m' ≤ m, r.ev m' = .look b ∧ (r.state m').phase b = .idle ∧
        colAt r m' b ∉ candFam ∪ pivFam ∧ ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
        (gRule σ' (r.posAt m' b) (colAt r m' b) (viewAt r m' b)).1 ∈ candFam ∪ pivFam)
    (m : ℕ) (hP : ∀ s ≤ m, Inv r s ∧ PhaseQ (S2Pre inst r i b) r i b s)
    (hnr : ∀ s ≤ m, ¬ ReadyS1 r s)
    (l : Fin k) (hli : l ≠ i) (hlb : l ≠ b) (hev : r.ev m = .look l)
    (hidle : (r.state m).phase l = .idle) (hoff : colAt r m l = cOff)
    (hB4 : EntryRule.Branch4 (r.posAt m l) (viewAt r m l))
    (m' : ℕ) (hm' : m' ≤ m) (hev' : r.ev m' = .look b) (hidle' : (r.state m').phase b = .idle)
    (hoff' : colAt r m' b = cOff) (hB4' : EntryRule.Branch4 (r.posAt m' b) (viewAt r m' b))

    (hE : colAt r m b ∈ candFam ∪ pivFam) :
    False := by
  classical
  have hS2 : ∀ s ≤ m, S2Pre inst r i b s := by
    intro s hs
    rcases (hP s hs).2.2 with h | ⟨x, y, t₀, -, ht₀, -, hall⟩
    · exact h.1
    · exact absurd (readyS1_of_readyW r x y t₀ (hall t₀ le_rfl ht₀).1) (hnr t₀ (ht₀.trans hs))
  have hsep : ∀ s ≤ m, ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt s x) (r.posAt s y) :=
    fun s hs => sep_of_inv r s (hP s hs).1
  have hQ := PhaseCertS2Step.s2_q_all inst r d hadm i b htop hbi m hS2 hsep hnr
  have hsQ : ∀ s < m, PhaseCertS2Step.SQ inst r i b s := fun s hs => hQ s hs.le
  have hS2' : ∀ s < m, S2Pre inst r i b s := fun s hs => hS2 s hs.le
  have hnr' : ∀ s < m, ¬ ReadyS1 r s := fun s hs => hnr s hs.le
  -- `b` shows `off` up to `m'`
  have hboff : ∀ s ≤ m', colAt r s b = cOff := by
    intro s hs
    by_contra hne
    have h5 := (hQ s (hs.trans hm') b).2.2.2.2.1 hbi
    have hv : colAt r s b = cVmove ∨ colAt r s b ∈ qFam := by
      rcases PhaseCertS2Step.s2_cases (hQ s (hs.trans hm') b).1 with h | h | h | h | h | h | h
      · exact absurd h hne
      · exact absurd h h5.2
      · exact absurd h h5.1
      · exact Or.inl h
      all_goals exact Or.inr (by rw [h]; decide)
    rcases e_stay inst r d hadm b s hv m' hs with h | h
    · rw [hoff'] at h; exact absurd h (by decide)
    · rw [hoff'] at h; exact absurd h (by decide)
  have hoth' : ∀ s ≤ m', ∀ j, j ≠ i → r.posAt s j = inst.start j ∧
      (colAt r s j = cOff ∨ colAt r s j = cMid) := by
    intro s hs j hj
    by_cases hjb : j = b
    · rw [hjb]
      exact ⟨((hQ s (hs.trans hm') b).2.2.2.1 (Or.inr rfl) (Or.inl (hboff s hs))).1,
        Or.inl (hboff s hs)⟩
    · exact ⟨(hS2 s (hs.trans hm') j hj hjb).2.1, (hS2 s (hs.trans hm') j hj hjb).1⟩
  -- the single robot seen above in a branch-4 view is `i`, showing `pivot`
  have hAb : ∀ s ≤ m, (∀ j, j ≠ i → colAt r s j ≠ cPivot) → ∀ v, v ≠ i →
      EntryRule.Branch4 (r.posAt s v) (viewAt r s v) →
      colAt r s i = cPivot ∧ aboveX (r.posAt s v) (viewAt r s v) = r.posAt s i 0 := by
    intro s _hs hnp v _hvi hB
    obtain ⟨hc1, hcp, -, -, -⟩ := hB
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc1
    have hxm : x ∈ aboveS (r.posAt s v) (viewAt r s v) := by
      rw [hx]; exact Finset.mem_singleton_self x
    have hxc : x.2 = cPivot := hcp x hxm
    have hxv : x ∈ viewAt r s v := (Finset.mem_filter.1 (Finset.mem_filter.1 hxm).1).1
    obtain ⟨j, -, hj⟩ := (Bridge.fb_mem_gviewF _ v x).1 hxv
    have hj' : x = (r.posAt s j, colAt r s j) := hj.symm
    have hji : j = i := by
      by_contra hne
      have hcj : colAt r s j = cPivot := by rw [hj'] at hxc; exact hxc
      exact hnp j hne hcj
    rw [hji] at hj'
    refine ⟨by rw [← hxc, hj'], ?_⟩
    rw [EntryRule.er_aboveX hx, hj']
  have hnp' : ∀ j, j ≠ i → colAt r m' j ≠ cPivot := fun j hj h => by
    rcases (hoth' m' le_rfl j hj).2 with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  have hci' : colAt r m' i = cPivot := (hAb m' hm' hnp' b hbi hB4').1
  have hHi8 : inst.start i 1 + 8 < r.posAt m' i 1 :=
    ((hQ m' hm' i).2.1 (by rw [hci']; decide)).1
  have hH1 : ∀ j, j ≠ i → inst.start j 1 + 8 < r.posAt m' i 1 := fun j hj => by
    linarith [htop j hj]
  have hb0 : inst.start b 1 < r.posAt m' i 1 := by linarith [hH1 b hbi]
  -- `i` keeps `pivot` while `b` has not shown `pivot`
  have hpiv : ∀ w, m' ≤ w → w ≤ m → (∀ s < w, colAt r s b ≠ cPivot) →
      colAt r w i = cPivot := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => intro _ _; exact hci'
    | succ n hn ih =>
      intro hn1 hnb
      have hc := ih (by omega) (fun s hs => hnb s (by omega))
      by_contra hne
      have hne' : colAt r (n + 1) i ≠ colAt r n i := by rw [hc]; exact hne
      obtain ⟨s, hs, -, -, hcs, σ, -, hout⟩ := EntryLook.entry_look inst r d hadm n i hne'
      have hout' : colAt r (n + 1) i =
          (gRule σ (r.posAt s i) (colAt r s i) (viewAt r s i)).1 := hout
      have hsm : s ≤ m := by omega
      have hT := PhaseCertS2Step.s2_notwo htop (hQ s hsm) (hS2 s hsm) (hnr s hsm) i σ
      have hcard : (pivs ((viewAt r s i).image fun x : P × Col => (flipX σ x.1, x.2))).card ≤ 1 := by
        apply Finset.card_le_one.2
        have key : ∀ x ∈ pivs ((viewAt r s i).image fun x : P × Col => (flipX σ x.1, x.2)),
            x = (flipX σ (r.posAt s i), colAt r s i) := by
          intro x hx
          obtain ⟨hxO, hxc⟩ := Finset.mem_filter.1 hx
          obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r s i σ hxO
          have hec : colAt r s e ∈ pivFam := hxc
          by_cases hei : e = i
          · rw [hei]
          · exfalso
            by_cases heb : e = b
            · rw [heb] at hec
              exact hnb s (by omega) (PhaseCertS2Step.s2_piv_col ((hQ s hsm) b).1 hec)
            · rcases ((hS2 s hsm) e hei heb).1 with h | h <;> rw [h] at hec <;>
                exact absurd hec (by decide)
        intro x hx y hy
        rw [key x hx, key y hy]
      apply hne
      rw [hout', hcs, hc, PhaseCertS1Step.p1_g1,
        pivot_quiet _ _ (fun h => by have := h.1; omega) hT]
  -- and its position
  have hpstay : ∀ s, m' ≤ s → s ≤ m → (∀ s' < s, colAt r s' b ≠ cPivot) →
      r.posAt s i = r.posAt m' i := by
    intro s h1
    induction s, h1 using Nat.le_induction with
    | base => intro _ _; rfl
    | succ n hn ih =>
      intro h2 hnb
      have hc := hpiv n hn (by omega) (fun s' hs' => hnb s' (by omega))
      have hmem : r.posAt (n + 1) i ∈ segment ℝ (r.posAt n i) (tgt r n i) := si_pos_mem r n i
      rw [pivot_target inst r d hadm n i hc, segment_same] at hmem
      rw [Set.mem_singleton_iff.1 hmem, ih (by omega) (fun s' hs' => hnb s' (by omega))]
  -- the second start line lies strictly on one side of `H`
  have hside : ∀ l1 l2, l1 ≠ i → l2 ≠ i → inst.start l2 1 = inst.start l1 1 →
      (∀ j, j ≠ i → inst.start j 1 ≤ inst.start l1 1) →
      0 < (inst.start l1 0 - r.posAt m' i 0) * (inst.start l2 0 - r.posAt m' i 0) := by
    intro l1 l2 hl1 hl2 hY htop2
    have hex : ∃ n, PhaseCertS2Cut.IsH (colAt r n i) ∧ n ≤ m' :=
      ⟨m', Or.inr (Or.inr hci'), le_rfl⟩
    obtain ⟨hn0H, hn0T⟩ := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, col_zero inst r d hadm i] at hn0H
      rcases hn0H with h | h | h <;> exact absurd h (by decide)
    obtain ⟨u0, hu0⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hunH : ¬ PhaseCertS2Cut.IsH (colAt r u0 i) := fun h =>
      Nat.find_min hex (by omega : u0 < Nat.find hex) ⟨h, by omega⟩
    rw [hu0] at hn0H hn0T
    rcases PhaseCertS2Step.s2_ev inst r d hadm u0 i with ⟨hcol, -, -⟩ |
        ⟨u, σ, hu, -, hidl, hσ, hcm, -, hcol, hph⟩ | ⟨hcol, -⟩ | ⟨hcol, -⟩
    · rw [hcol] at hn0H; exact absurd hn0H hunH
    · have hum : u ≤ m := by omega
      have hT := PhaseCertS2Step.s2_notwo htop (hQ u hum) (hS2 u hum) (hnr u hum) i σ
      have hiv : colAt r u i = cVmove := by
        have hH := hn0H
        rw [hcol] at hH
        have low : colAt r u i = cOff ∨ colAt r u i = cMid ∨ colAt r u i = cCand → False := by
          intro hc
          rcases (PhaseCertS2Step.s2_low htop hbi (hQ u hum) (hS2 u hum) (hsep u hum) i σ hσ hT
            hc).1 with ⟨h1, -⟩ | ⟨h1, -⟩
          · rcases h1 with e | e | e <;> rw [e] at hH <;> rcases hH with h | h | h <;>
              exact absurd h (by decide)
          · rw [h1] at hH; rcases hH with h | h | h <;> exact absurd h (by decide)
        rcases PhaseCertS2Step.s2_cases (hQ u hum i).1 with hc | hc | hc | hc | hc | hc | hc
        · exact absurd (Or.inl hc) low
        · exact absurd (Or.inr (Or.inl hc)) low
        · exact absurd (Or.inr (Or.inr hc)) low
        · exact hc
        all_goals exact absurd (by rw [hcm, hc]; first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)) hunH
      rw [hiv] at hph
      have hXi : PhaseCertS2Cut.XW r i ((gRule σ (r.posAt u i) cVmove (viewAt r u i)).2 0)
          (u0 + 1) :=
        ⟨fun y hy => (by rw [hph] at hy; injection hy with e; rw [← e]),
          fun hn => absurd hph (hn _)⟩
      have hXm := PhaseCertS2Cut.cut_xw_all inst r d hadm i _ (u0 + 1) m'
        (fun w' h1 h2 => PhaseCertS2Cut.cut_closeH inst r d hadm i b htop m hsQ hS2' hnr' i
          (u0 + 1) hn0H w' h1 (by omega)) hXi m' (by omega) le_rfl
      rw [PhaseCertS2Cut.cut_xw_final inst r d hadm i _ m' hci' hXm]
      have hih : inst.start i 1 + 8 < r.posAt u i 1 :=
        ((hQ u hum i).2.2.1 hiv).2 (fun y hy => by rw [hidl] at hy; cases hy)
      have hsee : ∀ l0, l0 ≠ i → inst.start l0 1 = inst.start l1 1 →
          (r.posAt u l0, colAt r u l0) ∈ oth (r.posAt u i) (viewAt r u i) ∧
            r.posAt u l0 = inst.start l0 := by
        intro l0 hl0 hY0
        have hp0 := (hoth' u (by omega) l0 hl0).1
        refine ⟨view_oth r u i l0 hl0 ?_ (hsep u hum l0 i hl0), hp0⟩
        refine e_sees_line (r.posAt u) (hsep u hum) i l0 (inst.start l1 1)
          (by rw [hp0, hY0]) (by linarith [htop l1 hl1]) ?_
        intro j hj
        rw [(hoth' u (by omega) j hj).1]
        exact htop2 j hj
      obtain ⟨g1, e1⟩ := hsee l1 hl1 rfl
      obtain ⟨g2, e2⟩ := hsee l2 hl2 hY
      have hfar := e_far hσ (r.posAt u i) (viewAt r u i) _ _ g1 g2
        (by show r.posAt u l1 1 < r.posAt u i 1; rw [e1]; linarith [htop l1 hl1])
        (by show r.posAt u l2 1 < r.posAt u i 1; rw [e2]; linarith [htop l2 hl2])
      rw [← e1, ← e2]
      exact hfar
    · rw [hcol] at hn0H; exact absurd hn0H hunH
    · rw [hcol] at hn0H; exact absurd hn0H hunH
  -- a branch-4 viewer in the window is the far end of the second start line from `H`
  have key : ∀ s, m' ≤ s → s ≤ m → r.posAt s i = r.posAt m' i →
      (∀ j, j ≠ i → r.posAt s j = inst.start j ∧ colAt r s j ≠ cPivot) → ∀ v, v ≠ i →
      EntryRule.Branch4 (r.posAt s v) (viewAt r s v) →
      (∀ j, j ≠ i → inst.start j 1 ≤ inst.start v 1) ∧
      ∀ a, a ≠ i → inst.start a 1 = inst.start v 1 →
        |inst.start a 0 - r.posAt m' i 0| ≤ |inst.start v 0 - r.posAt m' i 0| := by
    intro s _h1 h2 hHi hq v hvi hB
    have hpos : ∀ j, j ≠ i → r.posAt s j = inst.start j := fun j hj => (hq j hj).1
    have hAX := (hAb s h2 (fun j hj => (hq j hj).2) v hvi hB).2
    rw [hHi] at hAX
    have hsp := hsep s h2
    have ltop : ∀ j, j ≠ i → inst.start j 1 ≤ inst.start v 1 := by
      intro e0 he0i
      by_contra hlt
      have hlt' := not_le.1 hlt
      obtain ⟨e, hev, hei, hup, hse⟩ := e_low_sees (r.posAt s) hsp i v e0 he0i
        (by rw [hpos v hvi, hpos e0 he0i]; exact hlt') (inst.start i 1)
        (fun j hj => by rw [hpos j hj]; exact (htop j hj).le)
        (by rw [hHi]; linarith)
      have hmem : (r.posAt s e, colAt r s e) ∈ aboveS (r.posAt s v) (viewAt r s v) :=
        PhaseCertS1Step.p1_mem_above
          ((Bridge.fb_mem_gviewF _ v _).2 ⟨e, Or.inr ⟨hev, hse⟩, rfl⟩) hup
      have h1 : colAt r s e = cPivot := hB.2.1 _ hmem
      exact (hq e hei).2 h1
    refine ⟨ltop, ?_⟩
    intro a hai hYa
    by_contra hlt
    have hva : |inst.start v 0 - r.posAt m' i 0| < |inst.start a 0 - r.posAt m' i 0| :=
      not_le.1 hlt
    set A : Finset (Fin k) := Finset.univ.filter (fun x => x ≠ i ∧
      inst.start x 1 = inst.start v 1 ∧
      |inst.start v 0 - r.posAt m' i 0| < |inst.start x 0 - r.posAt m' i 0|) with hAdef
    have hAne : A.Nonempty := ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hai, hYa, hva⟩⟩
    obtain ⟨a', haA, hamin⟩ :=
      Finset.exists_min_image A (fun x => |inst.start x 0 - r.posAt m' i 0|) hAne
    obtain ⟨-, hai', hYa', hva'⟩ := Finset.mem_filter.1 haA
    have hav : a' ≠ v := by
      intro h
      rw [h] at hva'
      exact lt_irrefl _ hva'
    have hprodA := hside v a' hvi hai' hYa' ltop
    have hsee : SeesFatBoundary (r.posAt s) v a' := by
      refine e_up_sight (r.posAt s) hsp v a' (Ne.symm hav) (r.posAt s v 1) rfl
        (by rw [hpos a' hai', hpos v hvi]; exact hYa') ?_ ?_
      · intro m0 hmv hma hmY hbtw
        have hmi : m0 ≠ i := by
          intro h
          rw [h, hHi, hpos v hvi] at hmY
          linarith [hH1 v hvi]
        rw [hpos m0 hmi, hpos v hvi] at hmY
        rw [hpos m0 hmi, hpos v hvi, hpos a' hai'] at hbtw
        have hprodM := hside v m0 hvi hmi hmY ltop
        have e1 := min_sub_sub_right (inst.start v 0) (inst.start a' 0) (r.posAt m' i 0)
        have e2 := max_sub_sub_right (inst.start v 0) (inst.start a' 0) (r.posAt m' i 0)
        obtain ⟨g1, g2⟩ := e_between _ _ _ hprodA hprodM hva'
          (by rw [e1]; linarith [hbtw.1]) (by rw [e2]; linarith [hbtw.2])
        have hmA : m0 ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hmi, hmY, g1⟩
        have := hamin m0 hmA
        linarith
      · intro m0 _ _
        by_cases hmi : m0 = i
        · right
          rw [hmi, hHi, hpos v hvi]
          linarith [hH1 v hvi]
        · left
          rw [hpos m0 hmi, hpos v hvi]
          exact ltop m0 hmi
    have hmemL : (r.posAt s a', colAt r s a') ∈ lineS (r.posAt s v) (viewAt r s v) := by
      simp only [lineS, oth, Finset.mem_filter]
      refine ⟨⟨(Bridge.fb_mem_gviewF _ v _).2 ⟨a', Or.inr ⟨hav, hsee⟩, rfl⟩, ?_⟩, ?_⟩
      · intro h
        rw [hpos a' hai', hpos v hvi] at h
        exact hav (hinj h)
      · rw [hpos a' hai', hpos v hvi]
        exact hYa'
    have h3 := hB.2.2.2.2 _ hmemL
    rw [hAX] at h3
    dsimp only at h3
    rw [hpos a' hai', hpos v hvi] at h3
    linarith
  -- the trace of `b` after its branch-4 *Look* at `m'`
  have KB : ∀ s, m' ≤ s → s ≤ m → (∀ s' < s, colAt r s' b ≠ cPivot) →
      (colAt r s b = cVmove →
        r.posAt s b ∈ segment ℝ (inst.start b) (!₂[inst.start b 0, r.posAt m' i 1] : P) ∧
        (∀ y : P, (r.state s).phase b = .moving y → y = !₂[inst.start b 0, r.posAt m' i 1]) ∧
        ((∀ y : P, (r.state s).phase b ≠ .moving y) →
          r.posAt s b = !₂[inst.start b 0, r.posAt m' i 1])) ∧
      ((colAt r s b = cHmove ∨ colAt r s b = cPivot) → r.posAt s b 1 = r.posAt m' i 1 ∧
        ∀ y : P, (r.state s).phase b = .moving y → y 1 = r.posAt m' i 1) ∧
      colAt r s b ≠ cAmove := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro hs1 hs2 hnb
    rcases Nat.eq_or_lt_of_le hs1 with heq | hlt
    · rw [← heq, hoff']
      exact ⟨fun h => absurd h (by decide),
        fun h => by rcases h with h | h <;> exact absurd h (by decide), by decide⟩
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    have hn : m' ≤ n := by omega
    have hnm : n ≤ m := by omega
    obtain ⟨KV, KH, KC⟩ := ih n (by omega) hn hnm (fun s' hs' => hnb s' (by omega))
    have hcn : colAt r n b ≠ cPivot := hnb n (by omega)
    rcases e_ev inst r d hadm m' n hn b hidle' with ⟨hc, hp, hmv⟩ |
        ⟨u, σ, hu0, hun, -, hidu, hσ, hcu, hpos, hcol, hph⟩ |
        ⟨hc, y, hy, hy', hseg⟩ | ⟨hc, y, hy, hy', hp⟩
    · rw [hc, hp]
      refine ⟨fun h => ?_, fun h => ?_, KC⟩
      · obtain ⟨a1, a2, a3⟩ := KV h
        exact ⟨a1, fun y hy => a2 y ((hmv y).1 hy),
          fun hn' => a3 (fun y hy => hn' y ((hmv y).2 hy))⟩
      · obtain ⟨a1, a2⟩ := KH h
        exact ⟨a1, fun y hy => a2 y ((hmv y).1 hy)⟩
    · -- a *Compute* of the snapshot taken at `u ∈ [m', n)`
      have hum : u ≤ m := by omega
      have hnbu : ∀ s' < u, colAt r s' b ≠ cPivot := fun s' hs' => hnb s' (by omega)
      have hHu : r.posAt u i = r.posAt m' i := hpstay u hu0 hum hnbu
      obtain ⟨KVu, KHu, -⟩ := ih u (by omega) hu0 hum hnbu
      have hT := PhaseCertS2Step.s2_notwo htop (hQ u hum) (hS2 u hum) (hnr u hum) b σ
      have hphu : ∀ y : P, (r.state u).phase b ≠ .moving y := fun y h => by
        rw [hidu] at h; cases h
      rcases PhaseCertS2Step.s2_cases (hQ n hnm b).1 with h | h | h | h | h | h | h
      · -- `off`: stay, or the vertical move to the height of `i`
        have hcub : colAt r u b = cOff := by rw [← hcu]; exact h
        have hpub : r.posAt u b = inst.start b :=
          ((hQ u hum b).2.2.2.1 (Or.inr rfl) (Or.inl hcub)).1
        have hlow := PhaseCertS2Step.s2_low htop hbi (hQ u hum) (hS2 u hum) (hsep u hum) b σ hσ
          hT (Or.inl hcub)
        have hout : gRule σ (r.posAt u b) (colAt r u b) (viewAt r u b) = (cOff, r.posAt u b) ∨
            gRule σ (r.posAt u b) (colAt r u b) (viewAt r u b) =
              (cVmove, !₂[inst.start b 0, r.posAt m' i 1]) := by
          have hc2 := hlow.2 hbi
          rw [hcub] at hc2 ⊢
          set O' := (viewAt r u b).image fun x : P × Col => (flipX σ x.1, x.2) with hO'
          have hbO : bRule (flipX σ (r.posAt u b)) cOff O' =
              selectRule (flipX σ (r.posAt u b)) cOff O' :=
            PhaseCertS1Step.p1_b_off _ _ _ (Or.inl rfl) hT
          have hgr : gRule σ (r.posAt u b) cOff (viewAt r u b) =
              ((selectRule (flipX σ (r.posAt u b)) cOff O').1,
                flipX σ (selectRule (flipX σ (r.posAt u b)) cOff O').2) := by
            unfold gRule; rw [← hO', hbO]
          rw [hgr]
          rw [hgr] at hc2
          rcases PhaseCertS2Step.s2_sel (flipX σ (r.posAt u b)) O' with h1 | ⟨h1, -⟩ |
              ⟨hA, -⟩ | ⟨hA, hAp, h1⟩
          · left; rw [h1]; simp only; rw [Bridge.fb_flip_flip hσ]
          · exfalso
            rw [h1] at hc2
            unfold markCol at hc2
            split_ifs at hc2 <;> simp at hc2
          · exfalso
            have hne := PhaseCertS2Step.s2_above_ne r u (hsep u hum) b i σ
              (by rw [hHu, hpub]; exact hb0)
            rw [← hO', hA] at hne
            exact Finset.not_nonempty_empty hne
          · right
            have hcl : ∀ x ∈ aboveS (flipX σ (r.posAt u b)) O', x.1 1 = r.posAt m' i 1 := by
              intro x hx
              have hxc := hAp x hx
              have hxO : x ∈ O' := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
              obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r u b σ hxO
              have hec : colAt r u e = cPivot := hxc
              have hei : e = i := by
                by_contra hei
                by_cases heb : e = b
                · rw [heb, hcub] at hec; exact absurd hec (by decide)
                · rcases ((hS2 u hum) e hei heb).1 with h' | h' <;> rw [h'] at hec <;>
                    exact absurd hec (by decide)
              rw [hei]
              show flipX σ (r.posAt u i) 1 = _
              rw [EntryRule.er_fl1, hHu]
            have hY : aboveY (flipX σ (r.posAt u b)) O' = r.posAt m' i 1 := by
              unfold aboveY
              rw [dite_cond_eq_true (eq_true hA)]
              obtain ⟨x0, hx0⟩ := hA
              apply le_antisymm
              · exact Finset.sup'_le _ _ (fun x hx => le_of_eq (hcl x hx))
              · rw [← hcl x0 hx0]; exact Finset.le_sup' (fun x : P × Col => x.1 1) hx0
            rw [h1, hY]
            refine Prod.ext rfl (point_ext ?_ ?_)
            · show flipX σ _ 0 = _
              rw [EntryRule.er_fl0]
              simp only [Matrix.cons_val_zero]
              rw [EntryRule.er_fl0, ← mul_assoc, sq_sigma hσ, one_mul, hpub]
            · show flipX σ _ 1 = _
              rw [EntryRule.er_fl1]
              simp
        rcases hout with ho | ho
        · have hc1 : colAt r (n + 1) b = cOff := by rw [hcol, ho]
          rw [hc1]
          exact ⟨fun h => absurd h (by decide),
            fun h => by rcases h with h | h <;> exact absurd h (by decide), by decide⟩
        · have hc1 : colAt r (n + 1) b = cVmove := by rw [hcol, ho]
          have hph1 : (r.state (n + 1)).phase b = .moving !₂[inst.start b 0, r.posAt m' i 1] := by
            rw [hph, ho]
          rw [hc1]
          refine ⟨fun _ => ⟨?_, fun y hy => ?_, fun hn' => absurd hph1 (hn' _)⟩,
            fun h => by rcases h with h | h <;> exact absurd h (by decide), by decide⟩
          · rw [hpos, hpub]; exact left_mem_segment ℝ _ _
          · rw [hph1] at hy; injection hy with e; exact e.symm
      · exact absurd h ((hQ n hnm b).2.2.2.2.1 hbi).2
      · exact absurd h ((hQ n hnm b).2.2.2.2.1 hbi).1
      · -- `vertical move`: the horizontal move keeps the height of `i`
        have hcub : colAt r u b = cVmove := by rw [← hcu]; exact h
        have hpu : r.posAt u b = !₂[inst.start b 0, r.posAt m' i 1] := (KVu hcub).2.2 hphu
        obtain ⟨g1, g2⟩ := e_vm_h σ (r.posAt u b) (viewAt r u b)
        have hc1 : colAt r (n + 1) b = cHmove := by rw [hcol, hcub, g1]
        rw [hc1]
        refine ⟨fun h => absurd h (by decide), fun _ => ⟨?_, fun y hy => ?_⟩, by decide⟩
        · rw [hpos, hpu]; simp
        · rw [hph, hcub] at hy; injection hy with e; rw [← e, g2, hpu]; simp
      · -- `horizontal move`: nothing seen above, so stay (`horizontal move` or `pivot`)
        have hcub : colAt r u b = cHmove := by rw [← hcu]; exact h
        have hpu1 : r.posAt u b 1 = r.posAt m' i 1 := (KHu (Or.inl hcub)).1
        have hF : ∀ x ∈ oth (flipX σ (r.posAt u b))
            ((viewAt r u b).image fun x : P × Col => (flipX σ x.1, x.2)),
            ¬ (flipX σ (r.posAt u b)) 1 < x.1 1 := by
          intro x hx hlt
          have hxO := (Finset.mem_filter.1 hx).1
          obtain ⟨e, -, rfl⟩ := PhaseCertS1Step.p1_mem r u b σ hxO
          have hlt' : r.posAt u b 1 < r.posAt u e 1 := by
            have h' : flipX σ (r.posAt u b) 1 < flipX σ (r.posAt u e) 1 := hlt
            rwa [EntryRule.er_fl1, EntryRule.er_fl1] at h'
          by_cases heb : e = b
          · rw [heb] at hlt'; exact lt_irrefl _ hlt'
          · by_cases hei : e = i
            · rw [hei, hHu, ← hpu1] at hlt'; exact lt_irrefl _ hlt'
            · rw [(hS2 u hum e hei heb).2.1, hpu1] at hlt'; linarith [hH1 e hei]
        have hg : gRule σ (r.posAt u b) cHmove (viewAt r u b) = (cHmove, r.posAt u b) ∨
            gRule σ (r.posAt u b) cHmove (viewAt r u b) = (cPivot, r.posAt u b) := by
          rcases e_hm _ _ hF with h1 | h1
          · left
            exact PhaseCertS1Step.p1_gstay hσ (by rw [PhaseCertS1Step.p1_b_hmove]; exact h1)
          · right
            exact PhaseCertS1Step.p1_gstay hσ (by rw [PhaseCertS1Step.p1_b_hmove]; exact h1)
        rw [hcub] at hcol hph
        have hc1 : colAt r (n + 1) b = cHmove ∨ colAt r (n + 1) b = cPivot := by
          rcases hg with g | g <;> rw [hcol, g]
          · left; rfl
          · right; rfl
        have hph1 : (r.state (n + 1)).phase b = .moving (r.posAt u b) := by
          rcases hg with g | g <;> rw [hph, g]
        refine ⟨fun h' => by rcases hc1 with e | e <;> rw [e] at h' <;> exact absurd h' (by decide),
          fun _ => ⟨by rw [hpos, hpu1], fun y hy => ?_⟩,
          by rcases hc1 with e | e <;> rw [e] <;> decide⟩
        rw [hph1] at hy; injection hy with e; rw [← e, hpu1]
      · exact absurd h KC
      · exact absurd h hcn
    · rw [hc]
      refine ⟨fun h => ?_, fun h => ?_, KC⟩
      · obtain ⟨a1, a2, -⟩ := KV h
        have hyT := a2 y hy
        refine ⟨?_, fun y' hy'' => ?_, fun hn' => absurd hy' (hn' y)⟩
        · rw [hyT] at hseg
          exact (convex_segment _ _).segment_subset a1 (right_mem_segment ℝ _ _) hseg
        · rw [hy'] at hy''; injection hy'' with e; rw [← e]; exact hyT
      · obtain ⟨a1, a2⟩ := KH h
        refine ⟨e_seg_h a1 (a2 y hy) hseg, fun y' hy'' => ?_⟩
        rw [hy'] at hy''; injection hy'' with e; rw [← e]; exact a2 y hy
    · rw [hc]
      refine ⟨fun h => ?_, fun h => ?_, KC⟩
      · obtain ⟨-, a2, -⟩ := KV h
        have hyT := a2 y hy
        exact ⟨by rw [hp, hyT]; exact right_mem_segment ℝ _ _,
          fun y' hy'' => (by rw [hy'] at hy''; cases hy''), fun _ => (by rw [hp, hyT])⟩
      · obtain ⟨-, a2⟩ := KH h
        exact ⟨by rw [hp]; exact a2 y hy, fun y' hy'' => by rw [hy'] at hy''; cases hy''⟩
  by_cases hA : ∃ s, colAt r s b = cPivot ∧ s ≤ m
  · -- the first `pivot` of `b` is level with `i`: a ready time
    obtain ⟨hcb, htpm⟩ := Nat.find_spec hA
    have hmin : ∀ s < Nat.find hA, colAt r s b ≠ cPivot := fun s hs hc =>
      Nat.find_min hA hs ⟨hc, by omega⟩
    have htp' : m' ≤ Nat.find hA := by
      by_contra hlt
      have h0 := hboff (Nat.find hA) (by omega)
      rw [h0] at hcb; exact absurd hcb (by decide)
    have hKB := (KB (Nat.find hA) htp' htpm hmin).2.1 (Or.inr hcb)
    have hci := hpiv (Nat.find hA) htp' htpm hmin
    have hpi := hpstay (Nat.find hA) htp' htpm hmin
    apply hnr (Nat.find hA) htpm
    refine ⟨i, b, Ne.symm hbi, hci, hcb, by rw [hpi, hKB.1], fun e he1 he2 => ?_⟩
    obtain ⟨hc, hp, -⟩ := hS2 (Nat.find hA) htpm e he1 he2
    refine ⟨hc, ?_⟩
    rw [hp, hpi]
    exact hH1 e he1
  have hB : ∀ s ≤ m, colAt r s b ≠ cPivot := fun s hs hc => hA ⟨s, hc, hs⟩
  have hBm : ∀ s' < m, colAt r s' b ≠ cPivot := fun s hs => hB s hs.le
  obtain ⟨KV, KH, KC⟩ := KB m hm' le_rfl hBm
  have hHm : r.posAt m i = r.posAt m' i := hpstay m hm' le_rfl hBm
  have hbc : colAt r m b = cVmove ∨ colAt r m b = cHmove := by
    have h5 := (hQ m le_rfl b).2.2.2.2.1 hbi
    rcases PhaseCertS2Step.s2_cases (hQ m le_rfl b).1 with h | h | h | h | h | h | h
    · rw [h] at hE; exact absurd hE (by decide)
    · exact absurd h h5.2
    · exact absurd h h5.1
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h KC
    · exact absurd h (hB m le_rfl)
  have hbF : colAt r m b ∈ candFam := by rcases hbc with h | h <;> rw [h] <;> decide
  obtain ⟨hbtop, hbfar⟩ := key m' le_rfl hm' rfl
    (fun j hj => ⟨(hoth' m' le_rfl j hj).1, hnp' j hj⟩) b hbi hB4'
  have hlpos : r.posAt m l = inst.start l := (hS2 m le_rfl l hli hlb).2.1
  -- a seen `b` is a seen colour of `candFam`
  have hnob : ¬ SeesFatBoundary (r.posAt m) l b := fun hse => by
    have hmem : (r.posAt m b, colAt r m b) ∈ viewAt r m l :=
      (Bridge.fb_mem_gviewF _ l _).2 ⟨b, Or.inr ⟨Ne.symm hlb, hse⟩, rfl⟩
    exact hB4.2.2.2.1 _ hmem hbF
  -- a seen robot above `l` other than `i`, `b` shows `off`/`mid`, not `pivot`
  have hnoe : ∀ e, e ≠ l → e ≠ i → e ≠ b → r.posAt m l 1 < r.posAt m e 1 →
      ¬ SeesFatBoundary (r.posAt m) l e := fun e hel hei heb hup hse => by
    have hmem : (r.posAt m e, colAt r m e) ∈ aboveS (r.posAt m l) (viewAt r m l) :=
      PhaseCertS1Step.p1_mem_above
        ((Bridge.fb_mem_gviewF _ l _).2 ⟨e, Or.inr ⟨hel, hse⟩, rfl⟩) hup
    have h1 : colAt r m e = cPivot := hB4.2.1 _ hmem
    rcases (hS2 m le_rfl e hei heb).1 with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
  by_cases hbs : r.posAt m b = inst.start b
  · -- `b` still at its start: `l` and `b` are both the far end of the second start line
    have hqm : ∀ j, j ≠ i → r.posAt m j = inst.start j ∧ colAt r m j ≠ cPivot := by
      intro j hj
      by_cases hjb : j = b
      · rw [hjb]; exact ⟨hbs, hB m le_rfl⟩
      · refine ⟨(hS2 m le_rfl j hj hjb).2.1, fun h => ?_⟩
        rcases (hS2 m le_rfl j hj hjb).1 with h' | h' <;> rw [h'] at h <;>
          exact absurd h (by decide)
    obtain ⟨hltop, hlfar⟩ := key m hm' le_rfl hHm hqm l hli hB4
    have hYbl : inst.start b 1 = inst.start l 1 := le_antisymm (hltop b hbi) (hbtop l hli)
    have g1 := hbfar l hli hYbl.symm
    have g2 := hlfar b hbi hYbl
    have hprod := hside l b hli hbi hYbl hltop
    apply hlb
    apply hinj
    have hx0 : inst.start l 0 = inst.start b 0 := by
      rcases abs_eq_abs.1 (le_antisymm g1 g2) with h' | h'
      · linarith
      · rw [h'] at hprod
        nlinarith [sq_nonneg (inst.start b 0 - r.posAt m' i 0)]
    ext idx
    fin_cases idx
    · exact hx0
    · exact hYbl.symm
  
  -- `b` has left its start: it is above `l` and at most at the height of `i`
  have hbh : inst.start b 1 < r.posAt m b 1 ∧ r.posAt m b 1 ≤ r.posAt m' i 1 := by
    rcases hbc with h | h
    · obtain ⟨hseg, -, -⟩ := KV h
      have hv := e_seg_v (x := inst.start b) (T := !₂[inst.start b 0, r.posAt m' i 1])
        (by simp) (by simp; exact hb0) hseg
      refine ⟨hv.2.2.2 hbs, ?_⟩
      have h3 := hv.2.2.1
      simpa using h3
    · have h3 := (KH (Or.inl h)).1
      rw [h3]; exact ⟨hb0, le_rfl⟩
  have hlb1 : r.posAt m l 1 < r.posAt m b 1 := by rw [hlpos]; linarith [hbtop l hli, hbh.1]
  have hHm1 : r.posAt m i 1 = r.posAt m' i 1 := by rw [hHm]
  by_cases hlow : r.posAt m b 1 ≤ inst.start i 1 + 2
  · have hZ : ∀ j, j ≠ i → r.posAt m j 1 ≤ inst.start i 1 + 2 := by
      intro j hj
      by_cases hjb : j = b
      · rw [hjb]; exact hlow
      · rw [(hS2 m le_rfl j hj hjb).2.1]; linarith [htop j hj]
    obtain ⟨e, hel, hei, hup, hse⟩ := e_low_sees (r.posAt m) (hsep m le_rfl) i l b hbi hlb1
      (inst.start i 1 + 2) hZ (by rw [hHm1]; linarith)
    by_cases heb : e = b
    · rw [heb] at hse; exact hnob hse
    · exact hnoe e hel hei heb hup hse
  · push Not at hlow
    by_cases hex : ∃ e0, e0 ≠ i ∧ e0 ≠ b ∧ r.posAt m l 1 < r.posAt m e0 1
    · obtain ⟨e0, he0i, he0b, he0⟩ := hex
      have hZ : ∀ j, j ≠ i → j ≠ b → r.posAt m j 1 ≤ inst.start i 1 := by
        intro j hj hjb
        rw [(hS2 m le_rfl j hj hjb).2.1]; exact (htop j hj).le
      obtain ⟨e, hel, hei, heb, hup, hse⟩ := e_low_sees2 (r.posAt m) (hsep m le_rfl) i b l e0
        (Ne.symm hbi) he0i he0b hlb he0 (inst.start i 1) hZ (by rw [hHm1]; linarith)
        (by linarith)
      exact hnoe e hel hei heb hup hse
    · push Not at hex
      apply hnob
      refine e_top_sees (r.posAt m) (hsep m le_rfl) l b
        (by rw [hlpos]; linarith [htop l hli]) (fun j hjl hjb => ?_)
      by_cases hji : j = i
      · right; rw [hji, hHm1]; exact hbh.2
      · left; exact hex j hji hjb

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertS2NoEntPreEnt
