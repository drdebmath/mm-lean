module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.P1FlipInj
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2Look
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS1Rule
public import MobilityMatters.Survey.MutualVisibility.Shared.LdBHmove
public import MobilityMatters.Survey.MutualVisibility.Shared.LdBCand
public import MobilityMatters.Survey.MutualVisibility.Shared.P1BVmove
public import MobilityMatters.Survey.MutualVisibility.Shared.P1BOff
public import MobilityMatters.Survey.MutualVisibility.Shared.DupIvCases
public import MobilityMatters.Survey.MutualVisibility.Shared.DgExt
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertS1Step
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertUseS1

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): case S1, the invariant before the first ready time (inv_s1)

Piece of hub task #3405 (`ready_s1`, case S1 of #3400), [Bhagat2024Fat] §3.2 case S1 and §3.3,
Lemmas 3.1-3.2 (pp. 87-89).  Common hypotheses: the S1 start of `ready_s1` (`i ≠ j` on the topmost line `Y = start i 1`) and
its two ends `a ≠ b` (least and largest `x` on the topmost start line).
**Statement** of `inv_s1`: at every time `t` before which no time is *ready* (two robots show `pivot` on
one horizontal line, every other robot `off`/`mid` and more than 8 below), every robot other than
the ends is `off` or `mid` at its start point (`off` if below the topmost line), and each end is
`off`/`cand` at its start, or `vertical move` not below `Y`, or `horizontal move`/`horizontal
alignment move`/`pivot` more than 8 above `Y`.  (Route: an invariant over events, using the program
fixes of #3396 (hmoveRule waits while a `cand`/`vertical move` robot is seen, and while a `mid` robot
and an `off` robot of the next line are seen; the lower of two pivots turns `horizontal move`), the
Compute bridge `Bridge.compute_gRule`, line blocking (an inner robot of the line sees only its
neighbours) and `vDest` rising by `8 ⌈l⌉ ≥ 16` (inclined: cosine at least `cos (π/4)`).)

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.1-3.2, case S1 (piece) | `inv_s1` | PROVED (hub task #3500; from the phase certificate, #6199, #6239) |

Status (hub tasks #3500, #6239): `inv_s1` PROVED here from a strengthened invariant `G` (`NE` for the robots
other than the ends, `EN` for the ends, with the pending destination of a moving robot).  Since 22 Dec
2026 `G` at every time before a ready time (`iv_all`) is read from the phase certificate
(`PhaseCertUseS1.iv_all_cert`, from `PhaseCertificate.cert_s1`, #3721), which carries `G` in one joint
induction with the separation of the robots.  The former event step of this file and its rule for the
robots other than the ends rested on open stubs and are removed (the certificate has its own versions,
`PhaseCertS1Step.g_step_s1` and `PhaseCertNoEntry.no_entry_s1`).
The rule of an end (`iv_rule_en`, used by `PivotsS1UpLeft`) is proved here: an end is a corner of its
view; `vDest` rises by more than 8 since `nearD ≥ 2` (`PhaseCertUseS1.sep_all_cert`; the robot sees its
nearest robot, `iv_sees_some`) and the inclined angle is at most `π/4`; `hDest` and `hmoveRule` keep or
raise the height; `pivotRule` only demotes to `horizontal move` (no two pivots seen before a ready time,
`iv_notTwo`).  No `sorry` in the import chain.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1Inv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3500). -/

/-- Reading `Function.update s.conf i v` at `j`: it is the new value `v` when `j = i`,
and the unchanged entry `s.conf j` otherwise. -/
theorem iv_upd {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    (s : Assemble.PlaneEvents.EState sys S) (i j : Fin n) (v : (sys.Pos × sys.Light) × S) :
    Function.update s.conf i v j = if j = i then v else s.conf j :=
  Function.update_apply _ _ _ _

/-- How one event changes one robot (the shared `Shared.dup_iv_cases`). -/
theorem iv_cases {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos) (j : Fin n) :
    (((s.run alg paths adv e).conf j).1 = (s.conf j).1 ∧
        (s.run alg paths adv e).phase j = s.phase j) ∨
    (s.phase j = .idle ∧ ((s.run alg paths adv e).conf j).1 = (s.conf j).1 ∧
        (s.run alg paths adv e).phase j = .looked adv s.seen) ∨
    (e = .compute j ∧ ∃ a cf, s.phase j = .looked a cf ∧
        ((s.run alg paths adv e).conf j).1.1 = (s.conf j).1.1) ∨
    (∃ y q, s.phase j = .moving y ∧ paths.on (s.conf j).1.1 y q ∧
        ((s.run alg paths adv e).conf j).1 = (q, (s.conf j).1.2) ∧
        (s.run alg paths adv e).phase j = s.phase j) ∨
    (e = .arrive j ∧ ∃ y, s.phase j = .moving y ∧
        ((s.run alg paths adv e).conf j).1 = (y, (s.conf j).1.2) ∧
        (s.run alg paths adv e).phase j = .idle) :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_iv_cases s adv e j

/-- One step of a `bhagatProg` run: the state at `t + 1` is the state at `t` after running
the event `r.ev t` under the adversary `r.adv t`, with the algorithm and paths of
`bhagatProg` for team size `k` and pattern `inst.pattern`, in the fat axes `axes_fat`. -/
theorem iv_step_state {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) :
    r.state (t + 1) = (r.state t).run
      (PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
      (Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
      (r.adv t) (r.ev t) := rfl

/-! Plane geometry. -/

/-- A point of `P` is determined by its coordinates `0` and `1`: if `p` and `q` agree on
both, then `p = q`. -/
theorem iv_pt_eq {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q :=
  MobilityMatters.Survey.MutualVisibility.Shared.DgExt.dg_ext h0 h1

/-- `flipX σ` is injective for `σ = 1 ∨ σ = -1`: if flipping the `x`-coordinate of `x`
and of `y` by `σ` gives the same point, then `x = y`. -/
theorem iv_flip_inj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x y : P} (h : flipX σ x = flipX σ y) :
    x = y :=
  MobilityMatters.Survey.MutualVisibility.Shared.P1FlipInj.p1_flip_inj hσ h

/-- Flipping the `x`-coordinate by `σ = 1 ∨ σ = -1` preserves separation: if
`2 ≤ dist u v`, then `2 ≤ dist (flipX σ u) (flipX σ v)`. The `y`-coordinates are
unchanged and the `x`-difference is only scaled by `σ`, with `σ * σ = 1`. -/
theorem iv_flip_sep {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u v : P} (h : 2 ≤ dist u v) :
    2 ≤ dist (flipX σ u) (flipX σ v) :=
  PhaseCertS1Step.p1_flip_sep hσ h

/-- The segment from `x` to `x` is the singleton `{x}`: any `q ∈ segment ℝ x x`
equals `x`. -/
theorem iv_seg_same {x q : P} (h : q ∈ segment ℝ x x) : q = x := by
  rw [segment_same] at h
  exact h

/-- The `y`-coordinate of a point `q` on the segment from `x` to `y` is at least the
smaller of the endpoints' `y`-coordinates: `min (x 1) (y 1) ≤ q 1`, since `q 1` is a
convex combination of `x 1` and `y 1`. -/
theorem iv_seg1 {x y q : P} (h : q ∈ segment ℝ x y) : min (x 1) (y 1) ≤ q 1 :=
  PhaseCertS1Step.p1_seg1 h

/-- If `q` lies on the segment from `x` to `y`, with `Y ≤ x 1`, `Y < y 1` and
`q 1 ≤ Y`, then `q = x`: every point of the segment other than `x` has
`y`-coordinate strictly above `Y`. -/
theorem iv_seg_low {x y q : P} {Y : ℝ} (h : q ∈ segment ℝ x y) (hx : Y ≤ x 1) (hy : Y < y 1)
    (hq : q 1 ≤ Y) : q = x :=
  PhaseCertS1Step.p1_seg_low h hx hy hq

/-- A robot of a separated configuration sees some other robot (its nearest one). -/
theorem iv_sees_some {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d e : Fin k) (hed : e ≠ d) : ∃ j, j ≠ d ∧ SeesFatBoundary c d j :=
  PhaseCertS1Step.p1_sees_some c hsep d e hed

/-! The rule. -/

/-- The inclined point `inclPt p O κ len` rises more than `8` above `p`: its
`y`-coordinate exceeds `p 1 + 8` whenever `16 ≤ len`. The rise is
`len * Real.cos (inclAngle p O κ)`, and `inclAngle p O κ ≤ Real.pi / 4`. -/
theorem iv_incl_y (p : P) (O : Finset (P × Col)) (κ len : ℝ) (hlen : 16 ≤ len) :
    p 1 + 8 < inclPt p O κ len 1 :=
  PhaseCertS1Step.p1_incl_y p O κ len hlen

/-- The vertical-move destination `vDest p O` rises more than `8` above `p` when there
is another seen robot (`hne`) and every robot in `oth p O` is at distance at least `2`
from `p`. Then `nearD p O ≥ 2`, so the move length `8 * ⌈nearD p O⌉₊` is at least `16`,
whether the move is inclined or straight up. -/
theorem iv_vdest (p : P) (O : Finset (P × Col)) (hne : (oth p O).Nonempty)
    (hsep : ∀ x ∈ oth p O, 2 ≤ dist x.1 p) : p 1 + 8 < vDest p O 1 :=
  PhaseCertS1Step.p1_vdest p O hne hsep

/-- A robot currently showing `cMid` is left alone by the pivots-selection rule:
`selectRule p cMid O = (cMid, p)`, keeping its colour and its point `p`. -/
theorem iv_sel_mid (p : P) (O : Finset (P × Col)) : selectRule p cMid O = (cMid, p) := by
  unfold selectRule
  rw [if_pos (show cMid ≠ cOff by decide)]

/-- What `selectRule` does for an `off` robot at a corner (`IsCorner p O`): it either
stays `cOff` at `p`, is marked `cCand` at `p`, takes a vertical move to `vDest p O`,
or moves to `!₂[p 0, aboveY p O]` — the last only when every robot in `aboveS p O`
shows `cPivot` and `aboveS p O` is nonempty. -/
theorem iv_sel_end (p : P) (O : Finset (P × Col)) (hc : IsCorner p O) :
    selectRule p cOff O = (cOff, p) ∨ selectRule p cOff O = (cCand, p) ∨
      selectRule p cOff O = (cVmove, vDest p O) ∨
      ((∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (aboveS p O).Nonempty ∧
        selectRule p cOff O = (cVmove, !₂[p 0, aboveY p O])) :=
  PhaseCertS1Step.p1_sel_end p O hc

/-- A `cand` robot at `p` with view `O`: `candRule` moves it vertically to `vDest p O` exactly when every robot in `lineS p O` shows `cCand` or `cMid`; otherwise it stays `cCand` at `p`. No hypothesis is needed. -/
theorem iv_cand (p : P) (O : Finset (P × Col)) :
    candRule p O = (cVmove, vDest p O) ∨ candRule p O = (cCand, p) := by
  unfold candRule
  split_ifs
  · left; rfl
  · right; rfl

/-- Whatever `hmoveRule p O` returns, its colour is `cHmove`, `cAmove` or `cPivot`, and its target point has `y`-coordinate at least `p 1`: a horizontal move never goes below `p`. In the first branch the target is the highest `y` among the filtered `moverS1` robots above `p`, which is at least `p 1`. -/
theorem iv_hmove (p : P) (O : Finset (P × Col)) :
    ((hmoveRule p O).1 = cHmove ∨ (hmoveRule p O).1 = cAmove ∨ (hmoveRule p O).1 = cPivot) ∧
      p 1 ≤ (hmoveRule p O).2 1 :=
  PhaseCertS1Step.p1_hmove p O

/-- Under `hT : ¬ TwoPiv O` (no two seen pivots on one horizontal line), `pivotRule p O` either demotes `p` to `cHmove` at `p` — when exactly two pivots are seen and `p 1 < pY O`, i.e. `p` is the lower pivot — or keeps `cPivot` at `p`. The `¬ TwoPiv O` hypothesis discharges the second `if` guard in `pivotRule`. -/
theorem iv_pivot (p : P) (O : Finset (P × Col)) (hT : ¬ TwoPiv O) :
    pivotRule p O = (cHmove, p) ∨ pivotRule p O = (cPivot, p) := by
  unfold pivotRule
  by_cases h1 : (pivs O).card = 2 ∧ p 1 < pY O
  · left; rw [if_pos h1]
  · right; rw [if_neg h1, if_pos (Or.inl hT)]

/-- For `col = cOff` or `col = cMid` (`hc`), and under `hT : ¬ TwoPiv O`, the full rule `bRule p col O` coincides with `selectRule p col O`: `bRule` dispatches to `offRule`, whose `TwoPiv` branch (which would call `interRule`) is excluded by `hT`. -/
theorem iv_b_off (p : P) (col : Col) (O : Finset (P × Col)) (hc : col = cOff ∨ col = cMid)
    (hT : ¬ TwoPiv O) : bRule p col O = selectRule p col O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_off p col O hc hT

/-- A robot showing `cCand` is handled by `candRule`: `bRule p cCand O = candRule p O` for every `p` and view `O`. -/
theorem iv_b_cand (p : P) (O : Finset (P × Col)) : bRule p cCand O = candRule p O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_cand p O

/-- A robot showing `cVmove` turns `cHmove` and moves horizontally to `hDest p O` (the horizontal destination computed from `p` and the view `O`). -/
theorem iv_b_vmove (p : P) (O : Finset (P × Col)) : bRule p cVmove O = (cHmove, hDest p O) := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_vmove p O

/-- A robot showing `cHmove` is handled by `hmoveRule`: `bRule p cHmove O = hmoveRule p O` for every `p` and view `O`. -/
theorem iv_b_hmove (p : P) (O : Finset (P × Col)) : bRule p cHmove O = hmoveRule p O := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.b_hmove p O

/-- A robot showing `cAmove` (a horizontal alignment move) turns `cPivot` at its own point `p`: `bRule p cAmove O = (cPivot, p)`, the destination being unchanged. -/
theorem iv_b_amove (p : P) (O : Finset (P × Col)) : bRule p cAmove O = (cPivot, p) := by
  unfold bRule
  rw [if_neg (show ¬ (cAmove = cOff ∨ cAmove = cMid) by decide),
    if_neg (show ¬ (cAmove = cCand) by decide), if_neg (show ¬ (cAmove = cVmove) by decide),
    if_neg (show ¬ (cAmove = cHmove) by decide), if_pos rfl]

/-- A robot showing `cPivot` is handled by `pivotRule`: `bRule p cPivot O = pivotRule p O` for every `p` and view `O`. -/
theorem iv_b_pivot (p : P) (O : Finset (P × Col)) : bRule p cPivot O = pivotRule p O := by
  unfold bRule
  rw [if_neg (show ¬ (cPivot = cOff ∨ cPivot = cMid) by decide),
    if_neg (show ¬ (cPivot = cCand) by decide), if_neg (show ¬ (cPivot = cVmove) by decide),
    if_neg (show ¬ (cPivot = cHmove) by decide), if_neg (show ¬ (cPivot = cAmove) by decide),
    if_pos rfl]

/-- The horizontal destination `hDest p O` keeps the `y`-coordinate of `p`: `(hDest p O) 1 = p 1`. Only the `x`-coordinate changes, via `hSide p O`. -/
theorem iv_hd1 (p : P) (O : Finset (P × Col)) : hDest p O 1 = p 1 := rfl

/-- The global rule `gRule σ p col O` has the same colour as the local rule `bRule` evaluated at the reflected point `flipX σ p` on the reflected view (each entry `(x.1, x.2)` becomes `(flipX σ x.1, x.2)`). The sign `σ` is unrestricted here; the colour component does not see the final un-reflection. -/
theorem iv_g1 (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) :
    (gRule σ p col O).1 =
      (bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2))).1 := rfl

/-- The `y`-coordinate of the target of the global rule `gRule σ p col O` equals the `y`-coordinate of the target of `bRule` at the reflected point `flipX σ p` on the reflected view, for every `σ`. This holds because `flipX σ` fixes the `y`-coordinate. -/
theorem iv_g2 (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) :
    (gRule σ p col O).2 1 =
      (bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2))).2 1 :=
  EntryRule.er_fl1 σ _

theorem iv_gstay {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : P} {col c : Col} {O : Finset (P × Col)}
    (h : bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2)) = (c, flipX σ p)) :
    gRule σ p col O = (c, p) := by
  unfold gRule
  rw [h]
  show (c, flipX σ (flipX σ p)) = (c, p)
  rw [Bridge.fb_flip_flip hσ]

theorem iv_gmove {σ : ℝ} {p : P} {col c : Col} {O : Finset (P × Col)} {v : P}
    (h : bRule (flipX σ p) col (O.image fun x : P × Col => (flipX σ x.1, x.2)) = (c, v)) :
    (gRule σ p col O).1 = c ∧ (gRule σ p col O).2 1 = v 1 := by
  constructor
  · rw [iv_g1, h]
  · rw [iv_g2, h]

theorem iv_corner_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (h : IsCorner p O) :
    IsCorner (flipX σ p) (O.image fun x : P × Col => (flipX σ x.1, x.2)) :=
  PhaseCertS1Step.p1_corner_flip hσ p O h

theorem iv_mem_oth {p : P} {O : Finset (P × Col)} {x : P × Col} (h : x ∈ O) (hne : x.1 ≠ p) :
    x ∈ oth p O := Finset.mem_filter.2 ⟨h, hne⟩

/-! The invariant. -/

/-- The snapshot of the run at time `s`: positions and colours. -/
noncomputable def sn {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ) :
    Fin k → P × Col := fun j => (r.posAt s j, colAt r s j)

/-- The global rule applied by robot `l` to the snapshot of time `s`, frame sign `σ`. -/
noncomputable def gR {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ) (σ : ℝ)
    (l : Fin k) : Col × P :=
  gRule σ (r.posAt s l) (colAt r s l) (gviewF (sn r s) l)

/-- A ready time. -/
def Ready {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∃ x y : Fin k, x ≠ y ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot ∧
    r.posAt t x 1 = r.posAt t y 1 ∧
    ∀ l, l ≠ x → l ≠ y → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
      r.posAt t l 1 + 8 < r.posAt t x 1

/-- A robot other than the ends: `off`/`mid` at its start point, `off` below the topmost line,
moving (if at all) to its own point. -/
def NE {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (Y : ℝ) (t : ℕ)
    (l : Fin k) : Prop :=
  (colAt r t l = cOff ∨ colAt r t l = cMid) ∧ r.posAt t l = inst.start l ∧
    (inst.start l 1 < Y → colAt r t l = cOff) ∧
    ∀ y : P, (r.state t).phase l = .moving y → y = inst.start l

/-- An end of the topmost line. -/
def EN {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (Y : ℝ) (t : ℕ)
    (c : Fin k) : Prop :=
  ((colAt r t c = cOff ∨ colAt r t c = cCand) ∧ r.posAt t c = inst.start c ∧
      ∀ y : P, (r.state t).phase c = .moving y → y = inst.start c) ∨
  (colAt r t c = cVmove ∧ Y ≤ r.posAt t c 1 ∧ (r.posAt t c 1 ≤ Y → r.posAt t c = inst.start c) ∧
      ((∃ y : P, (r.state t).phase c = .moving y ∧ Y + 8 < y 1) ∨
        ((∀ y : P, (r.state t).phase c ≠ .moving y) ∧ Y + 8 < r.posAt t c 1))) ∨
  ((colAt r t c = cHmove ∨ colAt r t c = cAmove ∨ colAt r t c = cPivot) ∧
      Y + 8 < r.posAt t c 1 ∧ ∀ y : P, (r.state t).phase c = .moving y → Y + 8 < y 1)

/-- The strengthened invariant at time `t`. -/
def G {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (Y : ℝ) (a b : Fin k)
    (t : ℕ) : Prop :=
  ∀ l, (l ≠ a → l ≠ b → NE inst r Y t l) ∧ (l = a ∨ l = b → EN inst r Y t l)

theorem iv_piv {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hG : G inst r Y a b t) (l : Fin k) (h : colAt r t l ∈ pivFam) :
    (l = a ∨ l = b) ∧ colAt r t l = cPivot ∧ Y + 8 < r.posAt t l 1 := by
  exact PhaseCertS1Step.p1_piv hG l h

theorem iv_mid_at {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hG : G inst r Y a b t) (l : Fin k) (h : colAt r t l = cMid) :
    ¬ (l = a ∨ l = b) := by
  intro hl
  rcases (hG l).2 hl with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
  · rw [h] at hc; rcases hc with hc | hc <;> exact absurd hc (by decide)
  · rw [h] at hc; exact absurd hc (by decide)
  · rw [h] at hc; rcases hc with hc | hc | hc <;> exact absurd hc (by decide)

theorem iv_at_Y {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {t : ℕ} (hG : G inst r Y a b t) (l : Fin k) (hY : r.posAt t l 1 ≤ Y) :
    r.posAt t l = inst.start l := by
  by_cases hl : l = a ∨ l = b
  · rcases (hG l).2 hl with ⟨-, hp, -⟩ | ⟨-, -, hp, -⟩ | ⟨-, hp, -⟩
    · exact hp
    · exact hp hY
    · exfalso; linarith
  · push Not at hl
    exact ((hG l).1 hl.1 hl.2).2.1

theorem iv_mem {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ)
    (l : Fin k) (σ : ℝ) {x : P × Col}
    (hx : x ∈ (gviewF (sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2)) :
    ∃ e, (e = l ∨ (e ≠ l ∧ SeesFatBoundary (r.posAt s) l e)) ∧
      x = (flipX σ (r.posAt s e), colAt r s e) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨e, he, rfl⟩ := (Bridge.fb_mem_gviewF (sn r s) l y).1 hy
  exact ⟨e, he, rfl⟩

theorem iv_in_view {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (s : ℕ)
    (l e : Fin k) (σ : ℝ) (hel : e ≠ l) (hse : SeesFatBoundary (r.posAt s) l e) :
    (flipX σ (r.posAt s e), colAt r s e) ∈
      (gviewF (sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2) :=
  Finset.mem_image.2 ⟨sn r s e, (Bridge.fb_mem_gviewF (sn r s) l _).2 ⟨e, Or.inr ⟨hel, hse⟩, rfl⟩,
    rfl⟩

/-- Before a ready time no robot sees two pivots on one line. -/
theorem iv_notTwo {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {Y : ℝ}
    {a b : Fin k} {s : ℕ} (htop : ∀ l, inst.start l 1 ≤ Y) (hG : G inst r Y a b s)
    (hnr : ¬ Ready r s) (l : Fin k) (σ : ℝ) :
    ¬ TwoPiv ((gviewF (sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2)) := by
  set O' := (gviewF (sn r s) l).image fun x : P × Col => (flipX σ x.1, x.2) with hO'
  rintro ⟨h2, hpy⟩
  obtain ⟨x, hx, y, hy', hxy⟩ := Finset.one_lt_card.1 (by rw [h2]; norm_num : 1 < (pivs O').card)
  have hne : (pivs O').Nonempty := ⟨x, hx⟩
  have bnd : ∀ z ∈ pivs O', z.1 1 = pY O' := by
    intro z hz
    have h1 : pyMin O' ≤ z.1 1 := by
      unfold pyMin
      rw [dif_pos hne]
      exact Finset.inf'_le (fun x : P × Col => x.1 1) hz
    have h3 : z.1 1 ≤ pY O' := by
      unfold pY
      rw [dif_pos hne]
      exact Finset.le_sup' (fun x : P × Col => x.1 1) hz
    linarith
  have hxy1 := (bnd x hx).trans (bnd y hy').symm
  have hxm := Finset.mem_filter.1 hx
  have hym := Finset.mem_filter.1 hy'
  obtain ⟨jx, -, rfl⟩ := iv_mem r s l σ hxm.1
  obtain ⟨jy, -, rfl⟩ := iv_mem r s l σ hym.1
  obtain ⟨hjx, hcx, hpx⟩ := iv_piv hG jx hxm.2
  obtain ⟨hjy, hcy, hpy'⟩ := iv_piv hG jy hym.2
  have hjj : jx ≠ jy := by
    rintro rfl
    exact hxy rfl
  have hyeq : r.posAt s jx 1 = r.posAt s jy 1 := by
    have h' : flipX σ (r.posAt s jx) 1 = flipX σ (r.posAt s jy) 1 := hxy1
    rwa [EntryRule.er_fl1, EntryRule.er_fl1] at h'
  apply hnr
  refine ⟨jx, jy, hjj, hcx, hcy, hyeq, fun m hm1 hm2 => ?_⟩
  have hmab : m ≠ a ∧ m ≠ b := by
    rcases hjx with rfl | rfl <;> rcases hjy with rfl | rfl
    · exact absurd rfl hjj
    · exact ⟨hm1, hm2⟩
    · exact ⟨hm2, hm1⟩
    · exact absurd rfl hjj
  obtain ⟨hc, hp, -, -⟩ := (hG m).1 hmab.1 hmab.2
  refine ⟨hc, ?_⟩
  rw [hp]
  linarith [htop m]

/-- **The rule of an end** at a *Look* before a ready time. -/
theorem iv_rule_en (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0)
    (s : ℕ) (hG : G inst r (inst.start i 1) a b s) (hnr : ¬ Ready r s)
    (c : Fin k) (hcab : c = a ∨ c = b) (hidle : (r.state s).phase c = .idle)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (((gR r s σ c).1 = cOff ∨ (gR r s σ c).1 = cCand) ∧ (gR r s σ c).2 = r.posAt s c ∧
        r.posAt s c = inst.start c) ∨
      ((gR r s σ c).1 = cVmove ∧ r.posAt s c = inst.start c ∧
        inst.start i 1 + 8 < (gR r s σ c).2 1) ∨
      (((gR r s σ c).1 = cHmove ∨ (gR r s σ c).1 = cAmove ∨ (gR r s σ c).1 = cPivot) ∧
        inst.start i 1 + 8 < r.posAt s c 1 ∧ r.posAt s c 1 ≤ (gR r s σ c).2 1) := by
  have hT := iv_notTwo htop hG hnr c σ
  have hY : inst.start c 1 = inst.start i 1 := by
    rcases hcab with rfl | rfl
    · exact ha
    · exact hb
  have hsep := PhaseCertUseS1.sep_all_cert k inst hk hinj hfat r d hadm s
  unfold gR
  rcases (hG c).2 hcab with ⟨hcol, hpos, -⟩ | ⟨hcol, -, -, hmv⟩ | ⟨hcol, hpos, -⟩
  · -- `off` or `cand` at its start
    have key : ∀ x ∈ lineS (r.posAt s c) (gviewF (sn r s) c),
        inst.start a 0 ≤ x.1 0 ∧ x.1 0 ≤ inst.start b 0 := by
      intro x hx
      have hx1 := Finset.mem_filter.1 hx
      have hx0 := (Finset.mem_filter.1 hx1.1).1
      obtain ⟨e, -, rfl⟩ := (Bridge.fb_mem_gviewF (sn r s) c x).1 hx0
      have hy1 : r.posAt s e 1 = r.posAt s c 1 := hx1.2
      rw [hpos, hY] at hy1
      have he : r.posAt s e = inst.start e := iv_at_Y hG e hy1.le
      have hey : inst.start e 1 = inst.start i 1 := by rw [← he]; exact hy1
      show inst.start a 0 ≤ r.posAt s e 0 ∧ r.posAt s e 0 ≤ inst.start b 0
      rw [he]
      exact hend e hey
    have hcor0 : IsCorner (r.posAt s c) (gviewF (sn r s) c) := by
      rcases hcab with rfl | rfl
      · rintro ⟨⟨x, hx, hxl⟩, -⟩
        have := (key x hx).1
        rw [hpos] at hxl
        linarith
      · rintro ⟨-, ⟨x, hx, hxr⟩⟩
        have := (key x hx).2
        rw [hpos] at hxr
        linarith
    have hcor := iv_corner_flip hσ _ _ hcor0
    have hne : (oth (flipX σ (r.posAt s c))
        ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2))).Nonempty := by
      obtain ⟨e0, he0⟩ : ∃ e0, e0 ≠ c := by
        rcases hcab with rfl | rfl
        · exact ⟨b, hab.symm⟩
        · exact ⟨a, hab⟩
      obtain ⟨e, hec, hse⟩ := iv_sees_some (r.posAt s) hsep c e0 he0
      refine ⟨_, iv_mem_oth (iv_in_view r s c e σ hec hse) ?_⟩
      intro h
      have h' := hsep e c hec
      rw [iv_flip_inj hσ h, dist_self] at h'
      norm_num at h'
    have hsp : ∀ x ∈ oth (flipX σ (r.posAt s c))
        ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)),
        2 ≤ dist x.1 (flipX σ (r.posAt s c)) := by
      intro x hx
      have hx1 := Finset.mem_filter.1 hx
      obtain ⟨e, -, rfl⟩ := iv_mem r s c σ hx1.1
      have hec : e ≠ c := by
        rintro rfl
        exact hx1.2 rfl
      exact iv_flip_sep hσ (hsep e c hec)
    have hV : inst.start i 1 + 8 < vDest (flipX σ (r.posAt s c))
        ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) 1 := by
      have h := iv_vdest _ _ hne hsp
      rw [EntryRule.er_fl1] at h
      have h2 : r.posAt s c 1 = inst.start i 1 := by rw [hpos, hY]
      linarith
    rcases hcol with hc | hc
    · rw [hc]
      have hB := iv_b_off (flipX σ (r.posAt s c)) cOff
        ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) (Or.inl rfl) hT
      rcases iv_sel_end _ _ hcor with h | h | h | ⟨hpv, hab', h⟩
      · left
        rw [iv_gstay hσ (hB.trans h)]
        exact ⟨Or.inl rfl, rfl, hpos⟩
      · left
        rw [iv_gstay hσ (hB.trans h)]
        exact ⟨Or.inr rfl, rfl, hpos⟩
      · right; left
        obtain ⟨m1, m2⟩ := iv_gmove (hB.trans h)
        exact ⟨m1, hpos, by rw [m2]; exact hV⟩
      · right; left
        obtain ⟨m1, m2⟩ := iv_gmove (hB.trans h)
        refine ⟨m1, hpos, ?_⟩
        rw [m2]
        obtain ⟨x, hx⟩ := id hab'
        have hxO := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
        obtain ⟨e, -, rfl⟩ := iv_mem r s c σ hxO
        have hce : colAt r s e = cPivot := hpv (flipX σ (r.posAt s e), colAt r s e) hx
        obtain ⟨-, -, h8⟩ := iv_piv hG e (by rw [hce]; decide)
        have hle : flipX σ (r.posAt s e) 1 ≤ aboveY (flipX σ (r.posAt s c))
            ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) := by
          unfold aboveY
          rw [dif_pos hab']
          exact Finset.le_sup' (fun x : P × Col => x.1 1) hx
        rw [EntryRule.er_fl1] at hle
        show inst.start i 1 + 8 < aboveY _ _
        linarith
    · rw [hc]
      have hB := iv_b_cand (flipX σ (r.posAt s c))
        ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2))
      rcases iv_cand (flipX σ (r.posAt s c))
          ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) with h | h
      · right; left
        obtain ⟨m1, m2⟩ := iv_gmove (hB.trans h)
        exact ⟨m1, hpos, by rw [m2]; exact hV⟩
      · left
        rw [iv_gstay hσ (hB.trans h)]
        exact ⟨Or.inr rfl, rfl, hpos⟩
  · -- `vertical move`: it has arrived
    have hp8 : inst.start i 1 + 8 < r.posAt s c 1 := by
      rcases hmv with ⟨y, hph, -⟩ | ⟨-, h⟩
      · rw [hidle] at hph; cases hph
      · exact h
    right; right
    rw [hcol]
    obtain ⟨m1, m2⟩ := iv_gmove (iv_b_vmove (flipX σ (r.posAt s c))
      ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)))
    refine ⟨Or.inl m1, hp8, ?_⟩
    rw [m2, iv_hd1, EntryRule.er_fl1]
  · -- `horizontal move`, `horizontal alignment move`, `pivot`
    right; right
    rcases hcol with hc | hc | hc <;> rw [hc]
    · obtain ⟨h1, h2⟩ := iv_hmove (flipX σ (r.posAt s c))
        ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2))
      refine ⟨by rw [iv_g1, iv_b_hmove]; exact h1, hpos, ?_⟩
      rw [iv_g2, iv_b_hmove]
      rw [EntryRule.er_fl1] at h2
      exact h2
    · obtain ⟨m1, m2⟩ := iv_gmove (iv_b_amove (flipX σ (r.posAt s c))
        ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)))
      refine ⟨Or.inr (Or.inr m1), hpos, ?_⟩
      rw [m2, EntryRule.er_fl1]
    · rcases iv_pivot (flipX σ (r.posAt s c))
          ((gviewF (sn r s) c).image fun x : P × Col => (flipX σ x.1, x.2)) hT with h | h
      · obtain ⟨m1, m2⟩ := iv_gmove ((iv_b_pivot _ _).trans h)
        refine ⟨Or.inl m1, hpos, ?_⟩
        rw [m2, EntryRule.er_fl1]
      · obtain ⟨m1, m2⟩ := iv_gmove ((iv_b_pivot _ _).trans h)
        refine ⟨Or.inr (Or.inr m1), hpos, ?_⟩
        rw [m2, EntryRule.er_fl1]

/-- The invariant holds at every time before which no time is ready. -/
theorem iv_all (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ t, (∀ t' < t, ¬ Ready r t') → G inst r (inst.start i 1) a b t := by
  exact PhaseCertUseS1.iv_all_cert k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend

/-- **Invariant of case S1 before the first ready time.** -/
theorem inv_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ t, (∀ t' < t, ¬ (∃ x y : Fin k, x ≠ y ∧ colAt r t' x = cPivot ∧ colAt r t' y = cPivot ∧
        r.posAt t' x 1 = r.posAt t' y 1 ∧
        ∀ l, l ≠ x → l ≠ y → (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧
          r.posAt t' l 1 + 8 < r.posAt t' x 1)) →
      (∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
        r.posAt t l = inst.start l ∧ (inst.start l 1 < inst.start i 1 → colAt r t l = cOff)) ∧
      ∀ c, (c = a ∨ c = b) →
        ((colAt r t c = cOff ∨ colAt r t c = cCand) ∧ r.posAt t c = inst.start c) ∨
        (colAt r t c = cVmove ∧ inst.start i 1 ≤ r.posAt t c 1) ∨
        ((colAt r t c = cHmove ∨ colAt r t c = cAmove ∨ colAt r t c = cPivot) ∧
          inst.start i 1 + 8 < r.posAt t c 1) := by
  intro t ht
  have hG := iv_all k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend t
    (fun t' h => ht t' h)
  refine ⟨fun l hla hlb => ?_, fun c hc => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := (hG l).1 hla hlb
    exact ⟨h1, h2, h3⟩
  · rcases (hG c).2 hc with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1Inv
