module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertUseS2
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS2Horiz
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS2Vert
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): pivots ready, case S2, second pivot selection and vertical alignment

Piece of hub task #3404 (`ready_s2`, S2 of #3395, plan of #924).
[Bhagat2024Fat] §3.2 case S2 second pivot, §3.3 (pp. 87-89).  **Statement** of `second_select`: if at time
`t2` robot `i` shows `pivot`, lies more than 8 above every other start line and every other robot is
`off` at its start point, then within any 2 epochs from any `s ≥ t2` there is a time `t ∈ [t2, T]`
and a robot `j ≠ i` showing `cVmove`, idle, on the horizontal line of `i`, while `i` still shows
`pivot` and every robot other than `i`, `j` is `off` at its start point.  (Route: the farthest robot
`j` of the next line from `i` sees exactly one robot above, `i` in `pivot`, no `candFam` colour and
every seen line-mate nearer to `i`: branch 4 of `selectRule` moves it up to `aboveY`, the line of `i`;
no other robot qualifies (a nearer line-mate sees a farther one, a lower robot sees an `off` robot
above); `i` stays `pivot` (`pivotRule`, one pivot seen).)

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S2 | `second_select` | PROVED (hub task #3433; from the phase certificate, #6200, #6239) |

Status (hub task #3433): `second_select` PROVED here, from the plane geometry
`SeesAbove.sees_above` (#3441) and, by the phase certificate, `PhaseCertUseS2.off_sees_above_cert` and
`PhaseCertUseS2.branch4_once_cert` (#6200).
Route: (A) from time `0` the invariant of `PivotsS2Vert` up to the arrival of `i` (`sv_history`), then (B) the stages
`H1 → H2 → H3` of `PivotsS2Horiz` (helpers re-exported here, see below) up to the first time `u ≤ t2` at
which `i` turns `pivot` (`se_stepH3`, `IFirst`); (C) from `u` the invariant `BI` (`i` `pivot` at a
fixed point `Q`, holding at most a snapshot without another pivot colour; every robot `l ≠ i, b`
`off` at its start point with only waiting snapshots `SnapS`, which `se_stay` keeps; the robot `b`
of `branch4_once_cert` waiting, holding its selecting snapshot `SnapG`, moving up to the height of `Q`
(`se_go`, branch 4 of `selectRule`, `se_br4_flip`), or arrived).  Since `b` leaving `off` never
returns to it (`se_V_step`), `BI` holds at `t2` with `b` still `off`.  (D) In the first epoch from `s`
the farthest robot `j` of the highest start line below `i` (largest `|x - x_i|`) looks; if nothing has
happened yet, its view is the branch-4 view (`se_br4_view`; it sees `i` by `sees_above`, as `i` is the
only robot above it), so `j = b`, and its completion in that epoch is its arrival on the line of `i`;
otherwise `b` has already selected itself and arrives within the second epoch.
Fidelity: no robot crashes and none halts (`axes_fat.terminate = false`), as in `PivotsS2Horiz`.
No `sorry` in the import chain.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2Select

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Stage helpers are those of `PivotsS2Horiz` (hub task #3432), re-exported here under the
names this file and `PivotsS2Second` use. -/

export PivotsS2Horiz (sS sh_mem sh_b_hmove sh_b_vmove sh_bRule_S sh_snapcol sh_gRule_fst sh_S_step sh_flip1 sh_hDest1 sh_vmove_rule sh_b_hmove_piv sh_hmove_rule Tri sh_notTwo sh_bRule_stay
  sh_stay_rule sh_seg1 High SnapL3 GoodL3 H1 H2 H3 GoalH sh_H1_nc sh_H3_nc sh_stepL sh_stepH1 sh_stepH2 sh_cols)

/-! Helpers (hub task #3433). -/

/-- The difference of the `y` (`1`) coordinates of two points is at most their Euclidean
distance `dist x y`: the vertical component never exceeds the length of the segment. -/
theorem se_c1 (x y : P) : x 1 - y 1 ≤ dist x y := by
  refine (le_abs_self _).trans ?_
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  nlinarith [sq_nonneg (x 0 - y 0)]

/-- The first (`0`, `x`) coordinate of `flipX σ x` is `σ * x 0`: the reflection of the
`x` axis by the sign `σ` scales the `x` coordinate, leaving the second coordinate unchanged. -/
theorem se_flip0 (σ : ℝ) (x : P) : flipX σ x 0 = σ * x 0 := by simp [flipX]

/-- For `σ = 1` or `σ = -1`, the robots strictly above `flipX σ p` in the view `O` with
every point reflected by `flipX σ` are exactly the reflections of the robots strictly above
`p` in `O`: `aboveS` commutes with the `flipX σ` image, colours being unchanged. -/
theorem se_aboveS_img {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) :
    aboveS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) =
      (aboveS p O).image (fun x => (flipX σ x.1, x.2)) := by
  ext y
  simp only [aboveS, Finset.mem_filter, Finset.mem_image, PivotsS2Vert.sv_mem_oth]
  constructor
  · rintro ⟨⟨⟨x, hx, rfl⟩, hne⟩, hy⟩
    refine ⟨x, ⟨⟨hx, fun h => hne (by rw [h])⟩, ?_⟩, rfl⟩
    simpa [sh_flip1] using hy
  · rintro ⟨x, ⟨⟨hx, hne⟩, hy⟩, rfl⟩
    refine ⟨⟨⟨x, hx, rfl⟩, fun h => hne (PivotsS2Vert.sv_flip_inj hσ h)⟩, ?_⟩
    simpa [sh_flip1] using hy

/-- For `σ = 1` or `σ = -1`, the robots on the horizontal line of `flipX σ p` in the view
`O` with every point reflected by `flipX σ` are exactly the reflections of the robots on the
horizontal line of `p` in `O`: `lineS` commutes with the `flipX σ` image, colours being
unchanged. -/
theorem se_lineS_img {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) :
    lineS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) =
      (lineS p O).image (fun x => (flipX σ x.1, x.2)) := by
  ext y
  simp only [lineS, Finset.mem_filter, Finset.mem_image, PivotsS2Vert.sv_mem_oth]
  constructor
  · rintro ⟨⟨⟨x, hx, rfl⟩, hne⟩, hy⟩
    refine ⟨x, ⟨⟨hx, fun h => hne (by rw [h])⟩, ?_⟩, rfl⟩
    simpa [sh_flip1] using hy
  · rintro ⟨x, ⟨⟨hx, hne⟩, hy⟩, rfl⟩
    refine ⟨⟨⟨x, hx, rfl⟩, fun h => hne (PivotsS2Vert.sv_flip_inj hσ h)⟩, ?_⟩
    simpa [sh_flip1] using hy

/-- The pivot-coloured entries of the view `O` with every point reflected by `flipX σ`
are exactly the reflections of the pivot-coloured entries `pivs O` of `O`, for any `σ`:
`pivs` commutes with the `flipX σ` image, since the colours are unchanged. -/
theorem se_pivs_img (σ : ℝ) (O : Finset (P × Col)) :
    pivs (O.image (fun x => (flipX σ x.1, x.2))) =
      (pivs O).image (fun x => (flipX σ x.1, x.2)) := by
  ext y
  simp only [pivs, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hy⟩

/-- For `σ = 1` or `σ = -1`, reflecting the view `O` by `flipX σ` twice restores `O`:
`flipX σ` is an involution on points, so the double image of `O` under
`(flipX σ x.1, x.2)` is `O` itself. -/
theorem se_img_img {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (O : Finset (P × Col)) :
    (O.image (fun x => (flipX σ x.1, x.2))).image (fun x => (flipX σ x.1, x.2)) = O := by
  rw [Finset.image_image]
  have h : ((fun x : P × Col => (flipX σ x.1, x.2)) ∘ (fun x : P × Col => (flipX σ x.1, x.2))) =
      id := by
    funext x
    show (flipX σ (flipX σ x.1), x.2) = x
    rw [Bridge.fb_flip_flip hσ]
  rw [h, Finset.image_id]

/-- If the only robot strictly above `p` in the view `O` is the single entry `e`, then
`aboveX p O`, the largest `x` coordinate among the robots above `p`, is `e.1 0`. -/
theorem se_aboveX {p : P} {O : Finset (P × Col)} {e : P × Col} (h : aboveS p O = {e}) :
    aboveX p O = e.1 0 := by
  unfold aboveX
  have hn : (aboveS p O).Nonempty := by rw [h]; exact Finset.singleton_nonempty e
  rw [dif_pos hn]
  apply le_antisymm
  · exact Finset.sup'_le hn _ (fun x hx => by rw [h, Finset.mem_singleton] at hx; rw [hx])
  · exact Finset.le_sup' (fun x : P × Col => x.1 0) (by rw [h]; exact Finset.mem_singleton_self e)

/-- If the only robot strictly above `p` in the view `O` is the single entry `e`, then
`aboveY p O`, the largest `y` coordinate among the robots above `p`, is `e.1 1`. -/
theorem se_aboveY {p : P} {O : Finset (P × Col)} {e : P × Col} (h : aboveS p O = {e}) :
    aboveY p O = e.1 1 := by
  unfold aboveY
  have hn : (aboveS p O).Nonempty := by rw [h]; exact Finset.singleton_nonempty e
  rw [dif_pos hn]
  apply le_antisymm
  · exact Finset.sup'_le hn _ (fun x hx => by rw [h, Finset.mem_singleton] at hx; rw [hx])
  · exact Finset.le_sup' (fun x : P × Col => x.1 1) (by rw [h]; exact Finset.mem_singleton_self e)

/-- Branch 4 of `selectRule` does not depend on the orientation of the `x` axis. -/
theorem se_br4_flip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (h : EntryRule.Branch4 p O) :
    EntryRule.Branch4 (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hinj : Function.Injective (fun x : P × Col => (flipX σ x.1, x.2)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (PivotsS2Vert.sv_flip_inj hσ hxy.1) hxy.2
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
  have hA : aboveS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) =
      {(flipX σ e.1, e.2)} := by
    rw [se_aboveS_img hσ, he, Finset.image_singleton]
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨by rw [hA, Finset.card_singleton], ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hA, Finset.mem_singleton] at hx
    rw [hx]
    exact h2 e (by rw [he]; exact Finset.mem_singleton_self e)
  · rw [se_pivs_img, Finset.card_image_of_injective _ hinj]
    exact h3
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact h4 y hy
  · intro x hx
    rw [se_lineS_img hσ] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have h6 := h5 y hy
    rw [se_aboveX he] at h6
    rw [se_aboveX hA]
    show |flipX σ y.1 0 - flipX σ e.1 0| ≤ |flipX σ p 0 - flipX σ e.1 0|
    rw [se_flip0, se_flip0, se_flip0, ← mul_sub, ← mul_sub, abs_mul, abs_mul, hs, one_mul,
      one_mul]
    exact h6

/-- If at most one entry of the view `O` carries a colour of `pivFam` (`hpv`: any two
`pivFam`-coloured entries of `O` are equal), then the reflected view, obtained by applying
`flipX σ` to every point, also has at most one pivot-coloured entry:
`(pivs (O.image (fun x => (flipX σ x.1, x.2)))).card ≤ 1`, for any `σ`. -/
theorem se_pivs_le {σ : ℝ} (O : Finset (P × Col))
    (hpv : ∀ x ∈ O, ∀ y ∈ O, x.2 ∈ pivFam → y.2 ∈ pivFam → x = y) :
    (pivs (O.image (fun x => (flipX σ x.1, x.2)))).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [pivs, Finset.mem_filter] at ha hb
  obtain ⟨ha1, hxa⟩ := ha
  obtain ⟨hb1, hyb⟩ := hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha1
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb1
  rw [hpv x hx y hy hxa hyb]

/-- An `off` robot at `q` seeing at least one robot above it (`hab`), no `cand` or `mid`
colour in the view `O` (`hcm`), at most one pivot-coloured entry (`hpv`) and not the
branch-4 view (`hn`) stays: `bRule q cOff O = (cOff, q)`, colour and position unchanged. -/
theorem se_stay_b (q : P) (O : Finset (P × Col)) (hab : (aboveS q O).Nonempty)
    (hcm : ∀ x ∈ O, x.2 ≠ cCand ∧ x.2 ≠ cMid) (hpv : (pivs O).card ≤ 1)
    (hn : ¬ EntryRule.Branch4 q O) : bRule q cOff O = (cOff, q) := by
  unfold bRule offRule selectRule
  rw [if_pos (Or.inl rfl), if_neg (fun h => by have := h.1.1; omega), if_neg (fun h => h rfl),
    if_neg (fun h => (Finset.nonempty_iff_ne_empty.1 hab) h.1)]
  rw [if_neg, if_neg]
  all_goals first
    | exact hn
    | (rintro ⟨-, -, x, hx, h3⟩
       simp only [lineS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hx
       rcases h3 with h | h
       · exact (hcm x hx.1.1).1 h
       · exact (hcm x hx.1.1).2 h)

/-- An `off` robot that sees a robot above it, no `cand`/`mid`, at most one pivot colour and not
the branch-4 view stays. -/
theorem se_stay {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hab : (aboveS p O).Nonempty) (hcm : ∀ x ∈ O, x.2 ≠ cCand ∧ x.2 ≠ cMid)
    (hpv : ∀ x ∈ O, ∀ y ∈ O, x.2 ∈ pivFam → y.2 ∈ pivFam → x = y)
    (hn : ¬ EntryRule.Branch4 p O) : gRule σ p cOff O = (cOff, p) := by
  have hab' : (aboveS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2)))).Nonempty := by
    rw [se_aboveS_img hσ]; exact hab.image _
  have hcm' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.2 ≠ cCand ∧ x.2 ≠ cMid := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hcm y hy
  have hn' : ¬ EntryRule.Branch4 (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) := by
    intro h
    have h' := se_br4_flip hσ _ _ h
    rw [se_img_img hσ, Bridge.fb_flip_flip hσ] at h'
    exact hn h'
  simp only [gRule, se_stay_b _ _ hab' hcm' (se_pivs_le O hpv) hn', Bridge.fb_flip_flip hσ]

/-- Branch 4 of the `off` rule: an `off` robot at `q` whose view `O` is branch 4
(`h4 : EntryRule.Branch4 q O`) and which sees no `cand` or `mid` colour (`hcm`) turns to
`cVmove` and moves vertically to the height `aboveY q O` of the robot above it, keeping
its `x` coordinate: `bRule q cOff O = (cVmove, !₂[q 0, aboveY q O])`. -/
theorem se_go_b (q : P) (O : Finset (P × Col)) (h4 : EntryRule.Branch4 q O)
    (hcm : ∀ x ∈ O, x.2 ≠ cCand ∧ x.2 ≠ cMid) :
    bRule q cOff O = (cVmove, !₂[q 0, aboveY q O]) := by
  have hne : (aboveS q O).Nonempty := Finset.card_pos.1 (by rw [h4.1]; norm_num)
  have hp1 : (pivs O).card = 1 := h4.2.2.1
  unfold bRule offRule selectRule
  rw [if_pos (Or.inl rfl), if_neg (fun h => by have := h.1.1; omega), if_neg (fun h => h rfl),
    if_neg (fun h => (Finset.nonempty_iff_ne_empty.1 hne) h.1)]
  rw [if_neg, if_pos]
  all_goals first
    | exact h4
    | (rintro ⟨-, -, x, hx, h3⟩
       simp only [lineS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hx
       rcases h3 with h | h
       · exact (hcm x hx.1.1).1 h
       · exact (hcm x hx.1.1).2 h)

/-- **Branch 4**: the robot turns `vertical move` and moves to the height of the pivot above. -/
theorem se_go {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (h4 : EntryRule.Branch4 p O) (hcm : ∀ x ∈ O, x.2 ≠ cCand ∧ x.2 ≠ cMid) :
    (gRule σ p cOff O).1 = cVmove ∧ ∃ x ∈ O, x.2 = cPivot ∧ (gRule σ p cOff O).2 1 = x.1 1 := by
  have h4' := se_br4_flip hσ p O h4
  have hcm' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.2 ≠ cCand ∧ x.2 ≠ cMid := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hcm y hy
  have hb := se_go_b _ _ h4' hcm'
  refine ⟨?_, ?_⟩
  · show (bRule (flipX σ p) cOff (O.image (fun x => (flipX σ x.1, x.2)))).1 = cVmove
    rw [hb]
  · obtain ⟨e, he⟩ := Finset.card_eq_one.1 h4'.1
    have hY := se_aboveY he
    have hemem : e ∈ aboveS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2))) := by
      rw [he]; exact Finset.mem_singleton_self e
    have hepiv : e.2 = cPivot := h4'.2.1 e hemem
    have heO : e ∈ O.image (fun x => (flipX σ x.1, x.2)) := by
      simp only [aboveS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hemem
      exact hemem.1.1
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 heO
    refine ⟨x, hx, hepiv, ?_⟩
    show flipX σ (bRule (flipX σ p) cOff (O.image (fun x => (flipX σ x.1, x.2)))).2 1 = x.1 1
    rw [hb, sh_flip1, ← sh_flip1 σ x.1, ← hY]
    simp

/-- A robot at `q` showing `cPivot` whose view `O` has at most one pivot-coloured entry
(`hpv : (pivs O).card ≤ 1`) stays `cPivot` where it is: `bRule q cPivot O = (cPivot, q)`.
With at most one pivot seen, `TwoPiv O` fails, so `pivotRule` keeps the colour and position. -/
theorem se_piv_b (q : P) (O : Finset (P × Col)) (hpv : (pivs O).card ≤ 1) :
    bRule q cPivot O = (cPivot, q) := by
  unfold bRule
  rw [if_neg (show ¬ (cPivot = cOff ∨ cPivot = cMid) by decide),
    if_neg (show ¬ cPivot = cCand by decide), if_neg (show ¬ cPivot = cVmove by decide),
    if_neg (show ¬ cPivot = cHmove by decide), if_neg (show ¬ cPivot = cAmove by decide),
    if_pos rfl]
  unfold pivotRule
  rw [if_neg (fun h => by have := h.1; omega), if_pos (Or.inl (fun h => by have := h.1; omega))]

/-- A `pivot` that sees no other pivot colour stays `pivot` where it is. -/
theorem se_piv {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hpv : ∀ x ∈ O, ∀ y ∈ O, x.2 ∈ pivFam → y.2 ∈ pivFam → x = y) :
    gRule σ p cPivot O = (cPivot, p) := by
  simp only [gRule, se_piv_b _ _ (se_pivs_le O hpv), Bridge.fb_flip_flip hσ]

/-- From `vertical move` or a colour of `sS` the rule never leads back. -/
theorem se_bRule_V (p : P) (col : Col) (O : Finset (P × Col))
    (h : col = cVmove ∨ col ∈ sS) :
    (bRule p col O).1 = cVmove ∨ (bRule p col O).1 ∈ sS := by
  rcases h with rfl | h
  · right
    rw [sh_b_vmove]
    show cHmove ∈ sS
    decide
  · exact Or.inr (sh_bRule_S _ _ _ h)

/-- Persistence of `vertical move` / `sS` for one step: if robot `l` has colour
`cVmove` or a colour of `sS` at time `t` in the admitted run `r` (with crash
adversary `d` and admission `hadm`), then at time `t + 1` its colour is still
`cVmove` or a colour of `sS`. -/
theorem se_V_step {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k) (t : ℕ)
    (h : colAt r t l = cVmove ∨ colAt r t l ∈ sS) :
    colAt r (t + 1) l = cVmove ∨ colAt r (t + 1) l ∈ sS := by
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) l
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, -⟩ | ⟨-, hc, -⟩ | ⟨hev, a, cf, hph, -⟩ | ⟨_, _, _, _, hc, _⟩ |
      ⟨_, _, _, hc, _⟩
  · show ((r.state (t + 1)).conf l).1.2 = cVmove ∨ ((r.state (t + 1)).conf l).1.2 ∈ _
    rw [hc]; exact h
  · show ((r.state (t + 1)).conf l).1.2 = cVmove ∨ ((r.state (t + 1)).conf l).1.2 ∈ _
    rw [hc]; exact h
  · obtain ⟨-, σ, -, hcol', -⟩ := Bridge.compute_gRule inst r d hadm t l a cf hev hph
    have hcs : (cf l).2 = cVmove ∨ (cf l).2 ∈ sS := by
      rw [sh_snapcol r l t a cf hph]; exact h
    show ((r.state (t + 1)).conf l).1.2 = cVmove ∨ ((r.state (t + 1)).conf l).1.2 ∈ _
    rw [hcol', sh_gRule_fst]
    exact se_bRule_V _ _ _ hcs
  · show ((r.state (t + 1)).conf l).1.2 = cVmove ∨ ((r.state (t + 1)).conf l).1.2 ∈ _
    rw [hc]; exact h
  · show ((r.state (t + 1)).conf l).1.2 = cVmove ∨ ((r.state (t + 1)).conf l).1.2 ∈ _
    rw [hc]; exact h

/-- The snapshot of a waiting `off` robot `l ≠ i` once `i` is `pivot`. -/
def SnapS {k : ℕ} (i l : Fin k) (cf : Fin k → P × Col) : Prop :=
  (cf l).2 = cOff ∧ (aboveS (cf l).1 (gviewF cf l)).Nonempty ∧
    (∀ m, (cf m).2 ≠ cCand ∧ (cf m).2 ≠ cMid) ∧ (∀ m, (cf m).2 ∈ pivFam → m = i) ∧
    ¬ EntryRule.Branch4 (cf l).1 (gviewF cf l)

/-- The snapshot of the second pivot `b` at its selecting *Look*. -/
def SnapG {k : ℕ} (b : Fin k) (Y : ℝ) (cf : Fin k → P × Col) : Prop :=
  (cf b).2 = cOff ∧ EntryRule.Branch4 (cf b).1 (gviewF cf b) ∧
    (∀ m, (cf m).2 ≠ cCand ∧ (cf m).2 ≠ cMid) ∧ ∀ m, (cf m).2 = cPivot → (cf m).1 1 = Y

/-- A robot `l ≠ i` waits `off` at its start point. -/
def LOk {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i l : Fin k)
    (t : ℕ) : Prop :=
  colAt r t l = cOff ∧ r.posAt t l = inst.start l ∧
    ((r.state t).phase l = .idle ∨ (∃ a cf, (r.state t).phase l = .looked a cf ∧ SnapS i l cf) ∨
      (r.state t).phase l = .moving (inst.start l))

/-- `i` is `pivot` at the point `Q`. -/
def IOk {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (i : Fin k) (Q : P)
    (t : ℕ) : Prop :=
  colAt r t i = cPivot ∧ r.posAt t i = Q ∧
    ((r.state t).phase i = .idle ∨
      (∃ a cf, (r.state t).phase i = .looked a cf ∧ ∀ m, (cf m).2 ∈ pivFam → m = i) ∨
      (r.state t).phase i = .moving Q)

/-- `b` holds its selecting snapshot. -/
def BGo {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  colAt r t b = cOff ∧ r.posAt t b = inst.start b ∧
    ∃ a cf, (r.state t).phase b = .looked a cf ∧ SnapG b Y cf

/-- `b` moves up to the height `Y`. -/
def BMv {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  colAt r t b = cVmove ∧ ∃ y : P, (r.state t).phase b = .moving y ∧ y 1 = Y

/-- `b` has arrived at the height `Y` (the goal). -/
def BAr {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (b : Fin k) (Y : ℝ)
    (t : ℕ) : Prop :=
  colAt r t b = cVmove ∧ (r.state t).phase b = .idle ∧ r.posAt t b 1 = Y

/-- The invariant after `i` turns `pivot` at `Q`. -/
def BI {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i b : Fin k) (Q : P)
    (t : ℕ) : Prop :=
  IOk r i Q t ∧ (∀ l, l ≠ i → l ≠ b → LOk inst r i l t) ∧
    (LOk inst r i b t ∨ BGo inst r b (Q 1) t ∨ BMv r b (Q 1) t ∨ BAr r b (Q 1) t)

/-- Under the invariant `BI inst r i b Q t`, every robot `m ≠ i` is `cOff` or
`cVmove` at time `t`: `b` is in one of `LOk`, `BGo`, `BMv` or `BAr`, and every
other `m ≠ i, b` is in `LOk`. -/
theorem se_colsO {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i b : Fin k} {Q : P} {t : ℕ} (h : BI inst r i b Q t) :
    ∀ m, m ≠ i → colAt r t m = cOff ∨ colAt r t m = cVmove := by
  intro m hm
  by_cases hmb : m = b
  · subst hmb
    rcases h.2.2 with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.1
  · exact Or.inl (h.2.1 m hm hmb).1

/-- Under the invariant `BI inst r i b Q t`, no robot has colour `cCand` or
`cMid` at time `t`: `i` shows `cPivot`, and every `m ≠ i` is `cOff` or
`cVmove` by `se_colsO`. -/
theorem se_cm {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i b : Fin k} {Q : P} {t : ℕ} (h : BI inst r i b Q t) :
    ∀ m, colAt r t m ≠ cCand ∧ colAt r t m ≠ cMid := by
  intro m
  by_cases hm : m = i
  · subst hm; rw [h.1.1]; decide
  · rcases se_colsO h m hm with h' | h' <;> rw [h'] <;> decide

/-- Under the invariant `BI inst r i b Q t`, a robot `m` whose colour at time
`t` lies in `pivFam` is `i`: every `m ≠ i` is `cOff` or `cVmove`, neither of
which is in `pivFam`. -/
theorem se_pf {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i b : Fin k} {Q : P} {t : ℕ} (h : BI inst r i b Q t) :
    ∀ m, colAt r t m ∈ pivFam → m = i := by
  intro m hm
  by_contra hne
  rcases se_colsO h m hne with h' | h' <;> rw [h'] at hm <;> exact absurd hm (by decide)

/-- Under the invariant `BI inst r i b Q t`, a robot `m` showing `cPivot` at
time `t` is at the height of `Q`: by `se_pf` it is `i`, and `IOk` gives
`r.posAt t i = Q`. -/
theorem se_py {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i b : Fin k} {Q : P} {t : ℕ} (h : BI inst r i b Q t) :
    ∀ m, colAt r t m = cPivot → r.posAt t m 1 = Q 1 := by
  intro m hm
  by_cases hmi : m = i
  · subst hmi; rw [h.1.2.1]
  · rcases se_colsO h m hmi with h' | h' <;> rw [h'] at hm <;> exact absurd hm (by decide)

/-- The view `gviewF cf l` inherits the no-`cCand`/no-`cMid` condition on
`cf`: every entry `x` of the view comes from some robot `m` of `cf`, so
`x.2 ≠ cCand ∧ x.2 ≠ cMid`. -/
theorem se_view_cm {k : ℕ} {cf : Fin k → P × Col} {l : Fin k}
    (h : ∀ m, (cf m).2 ≠ cCand ∧ (cf m).2 ≠ cMid) :
    ∀ x ∈ gviewF cf l, x.2 ≠ cCand ∧ x.2 ≠ cMid := by
  intro x hx
  obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf l x).1 hx
  exact h m

/-- In the view `gviewF cf l`, any two entries `x` and `y` with colours in
`pivFam` are equal, provided that in `cf` every robot with a `pivFam` colour
is `i`: both entries come from robots of `cf` with `pivFam` colours, hence
from `i`. -/
theorem se_view_pv {k : ℕ} {cf : Fin k → P × Col} {i l : Fin k}
    (h : ∀ m, (cf m).2 ∈ pivFam → m = i) :
    ∀ x ∈ gviewF cf l, ∀ y ∈ gviewF cf l, x.2 ∈ pivFam → y.2 ∈ pivFam → x = y := by
  intro x hx y hy h1 h2
  obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf l x).1 hx
  obtain ⟨m', -, rfl⟩ := (Bridge.fb_mem_gviewF cf l y).1 hy
  rw [h m h1, h m' h2]

/-- Step of `i` while no other robot shows a pivot colour. -/
theorem se_stepI (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i : Fin k) (Q : P)
    (t : ℕ) (hI : IOk r i Q t) (hpf : ∀ m, colAt r t m ∈ pivFam → m = i) :
    IOk r i Q (t + 1) := by
  obtain ⟨hcol, hpos, hph⟩ := hI
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) i
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a, cf, hph', hc⟩ | ⟨y, q, hy, hq, hc, hp⟩ |
      ⟨hev, y, hy, hc, hp⟩
  · refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf i).1.1 = _
      rw [hc]; exact hpos
    · rw [hp]; exact hph
  · refine ⟨?_, ?_, Or.inr (Or.inl ⟨r.adv t, (r.state t).seen, hp, hpf⟩)⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf i).1.1 = _
      rw [hc]; exact hpos
  · obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ := Bridge.compute_gRule inst r d hadm t i a cf hev hph'
    have hsnap : ∀ m, (cf m).2 ∈ pivFam → m = i := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hph'
      · cases hph'
      · cases hph'; exact hs
      · cases hph'
    have hsc : (cf i).2 = cPivot := (sh_snapcol r i t a cf hph').trans hcol
    rw [hsc, se_piv hσ _ _ (se_view_pv hsnap)] at hcol' hph''
    refine ⟨hcol', ?_, Or.inr (Or.inr ?_)⟩
    · show ((r.state (t + 1)).conf i).1.1 = _
      rw [hc]; exact hpos
    · rw [hph'', hposcf, hpos]
  · have hy' : y = Q := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hy
      · cases hy
      · cases hy
      · cases hy; rfl
    have hq' : q = Q := by
      have hseg : ∀ z : P, z ∈ segment ℝ Q Q → z = Q := fun z hz => by
        rwa [segment_same] at hz
      have hp0 : ((r.state t).conf i).1.1 = Q := hpos
      rw [hp0, hy'] at hq
      exact hseg q hq
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf i).1.1 = _
      rw [hc]; exact hq'
    · rw [hp]; exact hph
  · have hy' : y = Q := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hy
      · cases hy
      · cases hy
      · cases hy; rfl
    refine ⟨?_, ?_, Or.inl hp⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf i).1.1 = _
      rw [hc]; exact hy'

/-- Step of a waiting robot `l ≠ i`: it keeps waiting, or it is `b` and takes its selecting
snapshot. -/
theorem se_stepL (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) (b : Fin k)
    (hb4 : ∀ s l, l ≠ i → r.ev s = .look l → (r.state s).phase l = .idle →
      colAt r s l = cOff →
      EntryRule.Branch4 (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l) → l = b)
    (Q : P) (t : ℕ) (hB : BI inst r i b Q t) (l : Fin k) (hl : l ≠ i) (hL : LOk inst r i l t) :
    LOk inst r i l (t + 1) ∨ (l = b ∧ BGo inst r b (Q 1) (t + 1)) := by
  obtain ⟨hcol, hpos, hph⟩ := hL
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) l
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a, cf, hph', hc⟩ | ⟨y, q, hy, hq, hc, hp⟩ |
      ⟨hev, y, hy, hc, hp⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    · rw [hp]; exact hph
  · have hev : r.ev t = .look l := by
      obtain ⟨a, h1, h2, h3⟩ := Stmts.ep_looks_of_idle r hidle (t + 1) (by omega)
        (by rw [hp]; exact fun h => by cases h)
      have ha : a = t := by omega
      subst ha
      exact h3.1
    have hcol1 : colAt r (t + 1) l = cOff := by
      show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    have hpos1 : r.posAt (t + 1) l = inst.start l := by
      show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    by_cases h4 : EntryRule.Branch4 (r.posAt t l)
        (gviewF (fun j => (r.posAt t j, colAt r t j)) l)
    · right
      have hlb := hb4 t l hl hev hidle hcol h4
      subst hlb
      exact ⟨rfl, hcol1, hpos1, r.adv t, (r.state t).seen, hp, hcol, h4, se_cm hB, se_py hB⟩
    · left
      exact ⟨hcol1, hpos1, Or.inr (Or.inl ⟨r.adv t, (r.state t).seen, hp, hcol,
        PhaseCertUseS2.off_sees_above_cert k inst hk hinj hfat r d hadm i hi t l hl hcol, se_cm hB,
        se_pf hB, h4⟩)⟩
  · left
    obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ := Bridge.compute_gRule inst r d hadm t l a cf hev hph'
    have hsnap : SnapS i l cf := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hph'
      · cases hph'
      · cases hph'; exact hs
      · cases hph'
    obtain ⟨hsl, hab, hcm, hpf, hn⟩ := hsnap
    rw [hsl, se_stay hσ _ _ hab (se_view_cm hcm) (se_view_pv hpf) hn] at hcol' hph''
    refine ⟨hcol', ?_, Or.inr (Or.inr ?_)⟩
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    · rw [hph'', hposcf, hpos]
  · left
    have hy' : y = inst.start l := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hy
      · cases hy
      · cases hy
      · cases hy; rfl
    subst hy'
    have hq' : q = inst.start l := by
      have hseg : ∀ z : P, z ∈ segment ℝ (inst.start l) (inst.start l) → z = inst.start l :=
        fun z hz => by rwa [segment_same] at hz
      have hp0 : ((r.state t).conf l).1.1 = inst.start l := hpos
      rw [hp0] at hq
      exact hseg q hq
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hq'
    · rw [hp]; exact hph
  · left
    have hy' : y = inst.start l := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hy
      · cases hy
      · cases hy
      · cases hy; rfl
    refine ⟨?_, ?_, Or.inl hp⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hy'

/-- Step of `b` holding its selecting snapshot: its *Compute* starts the move up. -/
theorem se_stepGo (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (b : Fin k) (Y : ℝ)
    (t : ℕ) (h : BGo inst r b Y t) : BGo inst r b Y (t + 1) ∨ BMv r b Y (t + 1) := by
  obtain ⟨hcol, hpos, a, cf, hph, hsn⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) b
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, -, -⟩ | ⟨hev, a', cf', hph', hc⟩ | ⟨y, q, hy, -, -, -⟩ |
      ⟨hev, y, hy, -, -⟩
  · left
    refine ⟨?_, ?_, a, cf, by rw [hp]; exact hph, hsn⟩
    · show ((r.state (t + 1)).conf b).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf b).1.1 = _
      rw [hc]; exact hpos
  · rw [hph] at hidle; cases hidle
  · right
    rw [hph] at hph'
    cases hph'
    obtain ⟨-, σ, hσ, hcol', hph''⟩ := Bridge.compute_gRule inst r d hadm t b a cf hev hph
    obtain ⟨hs1, h4, hcm, hpy⟩ := hsn
    rw [hs1] at hcol' hph''
    obtain ⟨hv1, x, hx, hxp, hx1⟩ := se_go hσ _ _ h4 (se_view_cm hcm)
    refine ⟨hcol'.trans hv1, _, hph'', ?_⟩
    rw [hx1]
    obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf b x).1 hx
    exact hpy m hxp
  · rw [hph] at hy; cases hy
  · rw [hph] at hy; cases hy

/-- Step of `b` moving up: it keeps moving, or it arrives (a completion). -/
theorem se_stepMv (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (b : Fin k) (Y : ℝ) (t : ℕ) (h : BMv r b Y t) :
    BMv r b Y (t + 1) ∨ (r.Completes t b ∧ BAr r b Y (t + 1)) := by
  obtain ⟨hcol, y, hph, hy1⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) b
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, -, -⟩ | ⟨-, a', cf', hph', -⟩ | ⟨y', q, hy', -, hc, hp⟩ |
      ⟨hev, y', hy', hc, hp⟩
  · left
    refine ⟨?_, y, by rw [hp]; exact hph, hy1⟩
    show ((r.state (t + 1)).conf b).1.2 = _
    rw [hc]; exact hcol
  · rw [hph] at hidle; cases hidle
  · rw [hph] at hph'; cases hph'
  · left
    refine ⟨?_, y, by rw [hp]; exact hph, hy1⟩
    show ((r.state (t + 1)).conf b).1.2 = _
    rw [hc]; exact hcol
  · right
    rw [hph] at hy'
    cases hy'
    refine ⟨⟨hev, y, hph⟩, ?_, hp, ?_⟩
    · show ((r.state (t + 1)).conf b).1.2 = _
      rw [hc]; exact hcol
    · have hp' : r.posAt (t + 1) b = y := by
        show ((r.state (t + 1)).conf b).1.1 = y
        rw [hc]
      rw [hp']; exact hy1

/-- A robot `b` in `LOk inst r i b t` has not arrived: `LOk` gives colour
`cOff`, whereas `BAr r b Y t` requires colour `cVmove`. -/
theorem se_nAr_L {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i b : Fin k} {Y : ℝ} {t : ℕ} (h : LOk inst r i b t) : ¬ BAr r b Y t :=
  fun h' => absurd (h.1.symm.trans h'.1) (by decide)

/-- A robot `b` holding its selecting snapshot, `BGo inst r b Y t`, has not
arrived: `BGo` gives colour `cOff`, whereas `BAr r b Y t` requires colour
`cVmove`. -/
theorem se_nAr_G {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {b : Fin k} {Y : ℝ} {t : ℕ} (h : BGo inst r b Y t) : ¬ BAr r b Y t :=
  fun h' => absurd (h.1.symm.trans h'.1) (by decide)

/-- A robot `b` moving, `BMv r b Y t`, has not arrived: `BMv` gives phase
`.moving y` for some `y`, whereas `BAr r b Y t` requires phase `.idle`. -/
theorem se_nAr_M {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {b : Fin k} {Y : ℝ} {t : ℕ} (h : BMv r b Y t) : ¬ BAr r b Y t := by
  intro h'
  obtain ⟨-, y, hy, -⟩ := h
  rw [h'.2.1] at hy
  cases hy

/-- One step of the invariant before `b` arrives. -/
theorem se_stepBI (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) (b : Fin k) (hib : b ≠ i)
    (hb4 : ∀ s l, l ≠ i → r.ev s = .look l → (r.state s).phase l = .idle →
      colAt r s l = cOff →
      EntryRule.Branch4 (r.posAt s l) (gviewF (fun j => (r.posAt s j, colAt r s j)) l) → l = b)
    (Q : P) (t : ℕ) (h : BI inst r i b Q t) (hn : ¬ BAr r b (Q 1) t) :
    BI inst r i b Q (t + 1) := by
  refine ⟨se_stepI k inst r d hadm i Q t h.1 (se_pf h), fun l hl hlb => ?_, ?_⟩
  · rcases se_stepL k inst hk hinj hfat r d hadm i hi b hb4 Q t h l hl (h.2.1 l hl hlb) with
      h' | ⟨h', -⟩
    · exact h'
    · exact absurd h' hlb
  · rcases h.2.2 with h0 | hg | hm | ha
    · rcases se_stepL k inst hk hinj hfat r d hadm i hi b hb4 Q t h b hib h0 with h' | ⟨-, h'⟩
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rcases se_stepGo k inst r d hadm b (Q 1) t hg with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases se_stepMv k inst r b (Q 1) t hm with h' | ⟨-, h'⟩
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
    · exact absurd ha hn

/-- `i` has just turned `pivot` (its *Compute* moves it to its own point). -/
def IFirst {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  colAt r t i = cPivot ∧ (r.state t).phase i = .moving (r.posAt t i) ∧
    High inst i (r.posAt t i)

/-- Stage 3 of `PivotsS2Horiz` with the phase of `i` after it turns `pivot`. -/
theorem se_stepH3 (k : ℕ) (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (i : Fin k) (t : ℕ)
    (hL : GoodL3 inst r i t) (h : H3 inst r i t) :
    H3 inst r i (t + 1) ∨ IFirst inst r i (t + 1) := by
  obtain ⟨hcol, hhigh, hph⟩ := h
  have hc := PivotsS2Vert.sv_cases
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) i
  rw [← PivotsS2Vert.sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a, cf, hph', hc⟩ | ⟨y, q, hy, hq, hc, hp⟩ |
      ⟨hev, y, hy, hc, hp⟩
  · left
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show High inst i ((r.state (t + 1)).conf i).1.1
      rw [hc]; exact hhigh
    · rw [hp]; exact hph
  · left
    refine ⟨?_, ?_, Or.inr ⟨r.adv t, (r.state t).seen, hp, fun j hj => (hL j hj).1⟩⟩
    · show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact hcol
    · show High inst i ((r.state (t + 1)).conf i).1.1
      rw [hc]; exact hhigh
  · right
    have hsnap : ∀ j, j ≠ i → (cf j).2 = cOff := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ <;> rw [h] at hph'
      · cases hph'
      · cases hph'; exact hs
    obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ := Bridge.compute_gRule inst r d hadm t i a cf hev hph'
    have hsc : (cf i).2 = cHmove := (sh_snapcol r i t a cf hph').trans hcol
    have hO : ∀ x ∈ gviewF cf i, x.1 ≠ (cf i).1 → x.2 = cOff := by
      intro x hx hne
      obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF cf i x).1 hx
      have hji : j ≠ i := fun h => hne (by rw [h])
      exact hsnap j hji
    rw [hsc, sh_hmove_rule hσ (cf i).1 (gviewF cf i) hO] at hcol' hph''
    have hp1 : r.posAt (t + 1) i = r.posAt t i := hc
    refine ⟨hcol', ?_, ?_⟩
    · rw [hph'', hposcf, hp1]
    · rw [hp1]; exact hhigh
  · rcases hph with h | ⟨a0, cf0, h, -⟩ <;> rw [h] at hy <;> cases hy
  · rcases hph with h | ⟨a0, cf0, h, -⟩ <;> rw [h] at hy <;> cases hy

/-- One step of the pre-`pivot` invariant for the highest-start robot `i`
(`hi`: every `j ≠ i` starts strictly below `i`). From `GoodL3` and one of the
stages `H1`, `H2`, `H3` at time `t` in an admitted run, `GoodL3` holds at
`t + 1` and either one of `H1`, `H2`, `H3` holds at `t + 1`, or `IFirst` —
`i` first showing `cPivot` — holds at `t + 1`. -/
theorem se_stepInv (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) (t : ℕ)
    (hL : GoodL3 inst r i t)
    (h : H1 inst r i t ∨ H2 inst r i t ∨
      H3 inst r i t) :
    (GoodL3 inst r i (t + 1) ∧
        (H1 inst r i (t + 1) ∨ H2 inst r i (t + 1) ∨
          H3 inst r i (t + 1))) ∨
      (GoodL3 inst r i (t + 1) ∧ IFirst inst r i (t + 1)) := by
  have hL' := sh_stepL k inst hk hinj hfat r d hadm i hi t hL
    (sh_cols hL h)
  rcases h with h | h | h
  · rcases sh_stepH1 k inst r d hadm i t h with h' | h'
    · exact Or.inl ⟨hL', Or.inl h'⟩
    · exact Or.inl ⟨hL', Or.inr (Or.inl h')⟩
  · by_cases hC : r.Completes t i
    · exact Or.inl ⟨hL', Or.inr (Or.inr ((sh_stepH2 k inst r i t h).1 hC))⟩
    · exact Or.inl ⟨hL', Or.inr (Or.inl ((sh_stepH2 k inst r i t h).2 hC))⟩
  · rcases se_stepH3 k inst r d hadm i t hL h with h' | h'
    · exact Or.inl ⟨hL', Or.inr (Or.inr h')⟩
    · exact Or.inr ⟨hL', h'⟩

/-- A stage snapshot `SnapL3 l cf` is a waiting snapshot `SnapS i l cf`:
`l` is `cOff`, sees a robot above, no robot of `cf` is `cCand` or `cMid`, no
robot other than `i` has a `pivFam` colour, and the view is not branch 4. -/
theorem se_snapS {k : ℕ} {i l : Fin k} {cf : Fin k → P × Col}
    (h : SnapL3 l cf) : SnapS i l cf := by
  obtain ⟨hs1, hs2, hs3⟩ := h
  refine ⟨hs1, hs2, ?_, ?_, ?_⟩
  · intro m
    rcases hs3 m with h | h | h <;> rw [h] <;> decide
  · intro m hm
    rcases hs3 m with h | h | h <;> rw [h] at hm <;> exact absurd hm (by decide)
  · intro h4
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 h4.1
    have hmem : e ∈ aboveS (cf l).1 (gviewF cf l) := by rw [he]; exact Finset.mem_singleton_self e
    have hp := h4.2.1 e hmem
    simp only [aboveS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hmem
    obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf l e).1 hmem.1.1
    rcases hs3 m with h | h | h <;> rw [h] at hp <;> exact absurd hp (by decide)

theorem se_LOk_of {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i : Fin k} {t : ℕ} (hL : GoodL3 inst r i t) (l : Fin k) (hl : l ≠ i) :
    LOk inst r i l t := by
  obtain ⟨h1, h2, h3⟩ := hL l hl
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h | ⟨a, cf, h, hs⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, cf, h, se_snapS hs⟩)
  · exact Or.inr (Or.inr h)

/-- The branch-4 view of the farthest robot `j` of the highest line below `i`. -/
theorem se_br4_view {k : ℕ} (cf : Fin k → P × Col) (i j : Fin k) (hji : j ≠ i)
    (hci : (cf i).2 = cPivot) (hco : ∀ m, m ≠ i → (cf m).2 = cOff)
    (hhigh : ∀ m, m ≠ i → (cf m).1 1 < (cf i).1 1)
    (hmax : ∀ m, m ≠ i → (cf m).1 1 ≤ (cf j).1 1)
    (hfar : ∀ m, m ≠ i → (cf m).1 1 = (cf j).1 1 →
      |(cf m).1 0 - (cf i).1 0| ≤ |(cf j).1 0 - (cf i).1 0|)
    (hsee : SeesFatBoundary (fun m => (cf m).1) j i) :
    EntryRule.Branch4 (cf j).1 (gviewF cf j) := by
  have hiv : cf i ∈ gviewF cf j := (Bridge.fb_mem_gviewF cf j _).2 ⟨i, Or.inr ⟨hji.symm, hsee⟩, rfl⟩
  have hA : aboveS (cf j).1 (gviewF cf j) = {cf i} := by
    apply Finset.eq_singleton_iff_unique_mem.2
    constructor
    · simp only [aboveS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth]
      refine ⟨⟨hiv, fun h => ?_⟩, hhigh j hji⟩
      have := hhigh j hji
      rw [h] at this
      exact lt_irrefl _ this
    · intro x hx
      simp only [aboveS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hx
      obtain ⟨⟨hxv, -⟩, hy⟩ := hx
      obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf j x).1 hxv
      by_cases hm : m = i
      · rw [hm]
      · exact absurd hy (not_lt.2 (hmax m hm))
  have hP : pivs (gviewF cf j) = {cf i} := by
    apply Finset.eq_singleton_iff_unique_mem.2
    constructor
    · simp only [pivs, Finset.mem_filter]
      refine ⟨hiv, ?_⟩
      rw [hci]; decide
    · intro x hx
      simp only [pivs, Finset.mem_filter] at hx
      obtain ⟨hxv, hxp⟩ := hx
      obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf j x).1 hxv
      by_cases hm : m = i
      · rw [hm]
      · rw [hco m hm] at hxp; exact absurd hxp (by decide)
  refine ⟨by rw [hA, Finset.card_singleton], ?_, by rw [hP, Finset.card_singleton], ?_, ?_⟩
  · intro x hx
    rw [hA, Finset.mem_singleton] at hx
    rw [hx]; exact hci
  · intro x hx
    obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf j x).1 hx
    by_cases hm : m = i
    · rw [hm, hci]; decide
    · rw [hco m hm]; decide
  · intro x hx
    rw [se_aboveX hA]
    simp only [lineS, Finset.mem_filter, PivotsS2Vert.sv_mem_oth] at hx
    obtain ⟨⟨hxv, -⟩, hy⟩ := hx
    obtain ⟨m, -, rfl⟩ := (Bridge.fb_mem_gviewF cf j x).1 hxv
    have hm : m ≠ i := by
      intro h
      rw [h] at hy
      have := hhigh j hji
      linarith
    exact hfar m hm hy

/-- **second pivot selection and vertical alignment** ([Bhagat2024Fat] §3.2-3.3, case S2). -/
theorem second_select (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1)
    (t2 : ℕ) (h2 : colAt r t2 i = cPivot ∧
      (∀ l, l ≠ i → colAt r t2 l = cOff ∧ r.posAt t2 l = inst.start l) ∧
      ∀ l, l ≠ i → inst.start l 1 + 8 < r.posAt t2 i 1) :
    ∀ s T, t2 ≤ s → r.EpochsOn d.crashedᶜ 2 s T →
      ∃ t, t2 ≤ t ∧ t ≤ T ∧ ∃ j, j ≠ i ∧ colAt r t j = cVmove ∧ (r.state t).phase j = .idle ∧
        r.posAt t j 1 = r.posAt t i 1 ∧ colAt r t i = cPivot ∧
        (∀ l, l ≠ i → l ≠ j → colAt r t l = cOff ∧ r.posAt t l = inst.start l) ∧
        ∀ l, l ≠ i → l ≠ j → inst.start l 1 + 8 < r.posAt t i 1 := by
  intro s T hs hT
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    have hc : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)
  have key := PivotsS2Vert.sv_history k inst hk hinj hfat r d hadm i hi
  obtain ⟨hpiv2, hoff2, hhigh2⟩ := h2
  -- (A) the first arrival of `i` (end of its vertical move) happened at some `t' ≤ t2`
  obtain ⟨t', ht', hG, hLv⟩ : ∃ t' ≤ t2, PivotsS2Vert.GoalI inst r i t' ∧
      PivotsS2Vert.GoodL inst r i t' := by
    rcases key t2 with ⟨-, hI⟩ | h
    · exfalso
      rcases hI with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hpiv2] at h; exact absurd h (by decide)
      · rw [hpiv2] at h; exact absurd h (by decide)
    · exact h
  have hL3' : GoodL3 inst r i t' := by
    intro l hl
    obtain ⟨a1, a2, a3⟩ := hLv l hl
    refine ⟨a1, a2, ?_⟩
    rcases a3 with h | ⟨a, cf, h, hs⟩ | h
    · exact Or.inl h
    · obtain ⟨hs1, hs2, hs3⟩ := hs
      exact Or.inr (Or.inl ⟨a, cf, h, hs1, hs2,
        fun j => (hs3 j).elim Or.inl (fun h => Or.inr (Or.inl h))⟩)
    · exact Or.inr (Or.inr h)
  have hH1' : H1 inst r i t' :=
    ⟨hG.1, hG.2.2, fun y h => by rw [hG.2.1] at h; cases h⟩
  -- (B) the stages of `PivotsS2Horiz` up to the first time `u` at which `i` shows `pivot`
  have hmon : ∀ t, t' ≤ t → (GoodL3 inst r i t ∧
      (H1 inst r i t ∨ H2 inst r i t ∨
        H3 inst r i t)) ∨
      ∃ u, t' ≤ u ∧ u ≤ t ∧ GoodL3 inst r i u ∧ IFirst inst r i u := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl ⟨hL3', Or.inl hH1'⟩
    | succ t _ ih =>
      rcases ih with ⟨hL, hH⟩ | ⟨u, hu1, hu2, hu⟩
      · rcases se_stepInv k inst hk hinj hfat r d hadm i hi t hL hH with h | h
        · exact Or.inl h
        · exact Or.inr ⟨t + 1, by omega, le_rfl, h⟩
      · exact Or.inr ⟨u, hu1, by omega, hu⟩
  obtain ⟨u, -, hut2, hLu, hFu⟩ : ∃ u, t' ≤ u ∧ u ≤ t2 ∧ GoodL3 inst r i u ∧
      IFirst inst r i u := by
    rcases hmon t2 ht' with ⟨-, hH⟩ | h
    · exfalso
      rcases hH with h | h | h <;> rw [h.1] at hpiv2 <;> exact absurd hpiv2 (by decide)
    · exact h
  -- (C) the invariant from `u`, with the unique robot `b` of branch 4
  obtain ⟨b, hib, hb4⟩ := PhaseCertUseS2.branch4_once_cert k inst hk hinj hfat r d hadm i hi
  obtain ⟨Q, hBu, hnBu⟩ : ∃ Q, BI inst r i b Q u ∧ ¬ BAr r b (Q 1) u :=
    ⟨r.posAt u i, ⟨⟨hFu.1, rfl, Or.inr (Or.inr hFu.2.1)⟩, fun l hl _ => se_LOk_of hLu l hl,
      Or.inl (se_LOk_of hLu b hib)⟩, se_nAr_L (se_LOk_of hLu b hib)⟩
  have stepB : ∀ t, BI inst r i b Q t → ¬ BAr r b (Q 1) t → BI inst r i b Q (t + 1) :=
    fun t h hn => se_stepBI k inst hk hinj hfat r d hadm i hi b hib hb4 Q t h hn
  have hfw : ∀ t, u ≤ t → (BI inst r i b Q t ∧ ¬ BAr r b (Q 1) t) ∨
      (colAt r t b = cVmove ∨ colAt r t b ∈ sS) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl ⟨hBu, hnBu⟩
    | succ t _ ih =>
      rcases ih with ⟨hB, hn⟩ | hV
      · have hB' := stepB t hB hn
        by_cases hA : BAr r b (Q 1) (t + 1)
        · exact Or.inr (Or.inl hA.1)
        · exact Or.inl ⟨hB', hA⟩
      · exact Or.inr (se_V_step r d hadm b t hV)
  obtain ⟨hB2, hn2⟩ : BI inst r i b Q t2 ∧ ¬ BAr r b (Q 1) t2 := by
    rcases hfw t2 hut2 with h | h
    · exact h
    · exfalso
      have hb := (hoff2 b hib).1
      rcases h with h | h <;> rw [hb] at h <;> exact absurd h (by decide)
  have hPt2 : r.posAt t2 i = Q := hB2.1.2.1
  -- (D) from `t2`: the invariant holds until `b` arrives
  have F1 : ∀ t, t2 ≤ t → (BI inst r i b Q t ∧ ¬ BAr r b (Q 1) t) ∨
      ∃ v, t2 ≤ v ∧ v ≤ t ∧ BI inst r i b Q v ∧ BAr r b (Q 1) v := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl ⟨hB2, hn2⟩
    | succ t _ ih =>
      rcases ih with ⟨hB, hn⟩ | ⟨v, hv1, hv2, hv⟩
      · have hB' := stepB t hB hn
        by_cases hA : BAr r b (Q 1) (t + 1)
        · exact Or.inr ⟨t + 1, by omega, le_rfl, hB', hA⟩
        · exact Or.inl ⟨hB', hA⟩
      · exact Or.inr ⟨v, hv1, by omega, hv⟩
  have hcomp : ∀ t0, t2 ≤ t0 → BI inst r i b Q t0 →
      (BGo inst r b (Q 1) t0 ∨ BMv r b (Q 1) t0) → ∀ c, t0 ≤ c → r.Completes c b →
      ∃ v, t2 ≤ v ∧ v ≤ c + 1 ∧ BI inst r i b Q v ∧ BAr r b (Q 1) v := by
    intro t0 ht0 hB0 hst c hc hC
    have F2 : ∀ t, t0 ≤ t →
        (BI inst r i b Q t ∧ (BGo inst r b (Q 1) t ∨ BMv r b (Q 1) t)) ∨
        ∃ v, t2 ≤ v ∧ v ≤ t ∧ BI inst r i b Q v ∧ BAr r b (Q 1) v := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact Or.inl ⟨hB0, hst⟩
      | succ t _ ih =>
        rcases ih with ⟨hB, hg | hm⟩ | ⟨v, hv1, hv2, hv⟩
        · have hB' := stepB t hB (se_nAr_G hg)
          rcases se_stepGo k inst r d hadm b (Q 1) t hg with h | h
          · exact Or.inl ⟨hB', Or.inl h⟩
          · exact Or.inl ⟨hB', Or.inr h⟩
        · have hB' := stepB t hB (se_nAr_M hm)
          rcases se_stepMv k inst r b (Q 1) t hm with h | ⟨-, h⟩
          · exact Or.inl ⟨hB', Or.inr h⟩
          · exact Or.inr ⟨t + 1, by omega, le_rfl, hB', h⟩
        · exact Or.inr ⟨v, hv1, by omega, hv⟩
    rcases F2 c hc with ⟨hB, hg | hm⟩ | ⟨v, hv1, hv2, hv⟩
    · exfalso
      obtain ⟨-, y, hy⟩ := hC
      obtain ⟨-, -, a, cf, hph, -⟩ := hg
      rw [hph] at hy; cases hy
    · rcases se_stepMv k inst r b (Q 1) c hm with h | ⟨-, h⟩
      · exfalso
        obtain ⟨-, y, hy, -⟩ := h
        rw [Stmts.ep_idle_of_completes r hC] at hy; cases hy
      · exact ⟨c + 1, by omega, le_rfl, stepB c hB (se_nAr_M hm), h⟩
    · exact ⟨v, hv1, by omega, hv⟩
  have hgoal : ∀ v, t2 ≤ v → v ≤ T → BI inst r i b Q v → BAr r b (Q 1) v →
      ∃ t, t2 ≤ t ∧ t ≤ T ∧ ∃ j, j ≠ i ∧ colAt r t j = cVmove ∧
        (r.state t).phase j = .idle ∧ r.posAt t j 1 = r.posAt t i 1 ∧ colAt r t i = cPivot ∧
        (∀ l, l ≠ i → l ≠ j → colAt r t l = cOff ∧ r.posAt t l = inst.start l) ∧
        ∀ l, l ≠ i → l ≠ j → inst.start l 1 + 8 < r.posAt t i 1 := by
    intro v hv1 hv2 hB hA
    refine ⟨v, hv1, hv2, b, hib, hA.1, hA.2.1, ?_, hB.1.1,
      fun l hl hlb => ⟨(hB.2.1 l hl hlb).1, (hB.2.1 l hl hlb).2.1⟩, fun l hl _ => ?_⟩
    · rw [hA.2.2, hB.1.2.1]
    · rw [hB.1.2.1, ← hPt2]; exact hhigh2 l hl
  -- (E) the epochs
  have hall : ∀ m : Fin k, m ∈ d.crashedᶜ := by intro m; simp [hcr]
  have hcyc : ∀ x y, r.EpochOn d.crashedᶜ x y → ∀ m, ∃ a c, x ≤ a ∧ a ≤ c ∧ c < y ∧
      r.Looks a m ∧ r.Completes c m := by
    intro x y hep m
    rcases hep.2 m (hall m) with ⟨t, -, hH⟩ | ⟨a, c, hxa, hac, hcy, hLk, hC⟩
    · exact absurd hH.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
    · exact ⟨a, c, hxa, hac, hcy, hLk, hC⟩
  obtain ⟨u1, hep1, u2, hep2, hu2T⟩ := hT
  have hsu1 : s ≤ u1 := hep1.1
  have hu12 : u1 ≤ u2 := hep2.1
  have hu2T' : u2 ≤ T := hu2T
  rcases F1 s hs with ⟨hBs, hns⟩ | ⟨v, hv1, hv2, hv⟩
  swap
  · exact hgoal v hv1 (by omega) hv.1 hv.2
  rcases hBs.2.2 with hLb | hg | hm | ha
  · -- `b` still waits at `s`: the farthest robot `j` of the highest line below `i` selects itself
    obtain ⟨m0, hm0⟩ : ∃ m : Fin k, m ≠ i := by
      by_contra h
      push_neg at h
      have h01 := (h ⟨0, by omega⟩).trans (h ⟨1, by omega⟩).symm
      simp [Fin.ext_iff] at h01
    obtain ⟨j0, hj0, hmax0⟩ := Finset.exists_max_image (Finset.univ.filter (fun m => m ≠ i))
      (fun m => inst.start m 1) ⟨m0, by simp [hm0]⟩
    obtain ⟨j, hj, hfar0⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun m => m ≠ i ∧ inst.start m 1 = inst.start j0 1))
      (fun m => |inst.start m 0 - Q 0|)
      ⟨j0, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0 ⊢
        exact ⟨hj0, by simp⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp] at hj0 hj hmax0 hfar0
    obtain ⟨hji, hjy⟩ := hj
    obtain ⟨a, c, hsa, hac, hcu, hLk, hCj⟩ := hcyc s u1 hep1 j
    rcases F1 a (by omega) with ⟨hBa, hna⟩ | ⟨v, hv1, hv2, hv⟩
    swap
    · exact hgoal v hv1 (by omega) hv.1 hv.2
    rcases hBa.2.2 with hLb' | hg | hm | ha
    · have hpos_a : ∀ m, m ≠ i → colAt r a m = cOff ∧ r.posAt a m = inst.start m := by
        intro m hm
        by_cases hmb : m = b
        · rw [hmb]; exact ⟨hLb'.1, hLb'.2.1⟩
        · exact ⟨(hBa.2.1 m hm hmb).1, (hBa.2.1 m hm hmb).2.1⟩
      have hia : r.posAt a i = Q := hBa.1.2.1
      have hup : ∀ m, m ≠ i → inst.start m 1 + 8 < Q 1 := by
        intro m hm
        have := hhigh2 m hm
        rwa [hPt2] at this
      have hsep : ∀ x y : Fin k, x ≠ y → 2 ≤ dist (r.posAt a x) (r.posAt a y) := by
        intro x y hxy
        by_cases hx : x = i
        · subst hx
          have hy : y ≠ x := Ne.symm hxy
          have h1 := se_c1 (r.posAt a x) (r.posAt a y)
          rw [hia, (hpos_a y hy).2] at h1 ⊢
          have := hup y hy
          linarith
        · by_cases hy : y = i
          · subst hy
            have h1 := se_c1 (r.posAt a y) (r.posAt a x)
            rw [dist_comm]
            rw [hia, (hpos_a x hx).2] at h1 ⊢
            have := hup x hx
            linarith
          · rw [(hpos_a x hx).2, (hpos_a y hy).2]
            exact hfat x y hxy
      obtain ⟨e, -, hey, hse⟩ := SeesAbove.sees_above (r.posAt a) hsep j
        ⟨i, by rw [hia, (hpos_a j hji).2]; have := hup j hji; linarith⟩
      have hei : e = i := by
        by_contra hei
        rw [(hpos_a j hji).2, (hpos_a e hei).2] at hey
        have := hmax0 e hei
        rw [← hjy] at this
        linarith
      rw [hei] at hse
      have hbr : EntryRule.Branch4 (r.posAt a j)
          (gviewF (fun m => (r.posAt a m, colAt r a m)) j) := by
        refine se_br4_view (fun m => (r.posAt a m, colAt r a m)) i j hji hBa.1.1
          (fun m hm => (hpos_a m hm).1) ?_ ?_ ?_ hse
        · intro m hm
          show r.posAt a m 1 < r.posAt a i 1
          rw [hia, (hpos_a m hm).2]
          have := hup m hm
          linarith
        · intro m hm
          show r.posAt a m 1 ≤ r.posAt a j 1
          rw [(hpos_a m hm).2, (hpos_a j hji).2, hjy]
          exact hmax0 m hm
        · intro m hm hmy
          have hmy' : inst.start m 1 = inst.start j0 1 := by
            have h' : r.posAt a m 1 = r.posAt a j 1 := hmy
            rw [(hpos_a m hm).2, (hpos_a j hji).2, hjy] at h'
            exact h'
          show |r.posAt a m 0 - r.posAt a i 0| ≤ |r.posAt a j 0 - r.posAt a i 0|
          rw [hia, (hpos_a m hm).2, (hpos_a j hji).2]
          exact hfar0 m hm hmy'
      have hjb : j = b := hb4 a j hji hLk.1 hLk.2 (hpos_a j hji).1 hbr
      subst hjb
      have hph1 : (r.state (a + 1)).phase j = .looked (r.adv a) (r.state a).seen := by
        rw [PivotsS2Vert.sv_step_state, hLk.1]
        simp only [Assemble.PlaneEvents.EState.run, hLk.2, Function.update_self]
      have hBa1 := stepB a hBa hna
      have hgo : BGo inst r j (Q 1) (a + 1) := by
        rcases hBa1.2.2 with hL1 | hg1 | hm1 | ha1
        · exfalso
          rcases hL1.2.2 with h | ⟨a', cf', h, hsn⟩ | h <;> rw [hph1] at h
          · cases h
          · cases h; exact hsn.2.2.2.2 hbr
          · cases h
        · exact hg1
        · exfalso
          obtain ⟨-, y, hy, -⟩ := hm1
          rw [hph1] at hy; cases hy
        · exfalso
          have h' := ha1.2.1
          rw [hph1] at h'; cases h'
      have hca : a + 1 ≤ c := by
        rcases Nat.eq_or_lt_of_le hac with h | h
        · exfalso
          subst h
          obtain ⟨-, y, hy⟩ := hCj
          rw [hLk.2] at hy; cases hy
        · omega
      obtain ⟨v, hv1, hv2, hv⟩ := hcomp (a + 1) (by omega) hBa1 (Or.inl hgo) c hca hCj
      exact hgoal v hv1 (by omega) hv.1 hv.2
    · obtain ⟨a2, c2, hua, hac2, hcu2, -, hC2⟩ := hcyc u1 u2 hep2 b
      obtain ⟨v, hv1, hv2, hv⟩ := hcomp a (by omega) hBa (Or.inl hg) c2 (by omega) hC2
      exact hgoal v hv1 (by omega) hv.1 hv.2
    · obtain ⟨a2, c2, hua, hac2, hcu2, -, hC2⟩ := hcyc u1 u2 hep2 b
      obtain ⟨v, hv1, hv2, hv⟩ := hcomp a (by omega) hBa (Or.inr hm) c2 (by omega) hC2
      exact hgoal v hv1 (by omega) hv.1 hv.2
    · exact absurd ha hna
  · obtain ⟨a, c, hsa, hac, hcu, -, hC⟩ := hcyc s u1 hep1 b
    obtain ⟨v, hv1, hv2, hv⟩ := hcomp s hs hBs (Or.inl hg) c (by omega) hC
    exact hgoal v hv1 (by omega) hv.1 hv.2
  · obtain ⟨a, c, hsa, hac, hcu, -, hC⟩ := hcyc s u1 hep1 b
    obtain ⟨v, hv1, hv2, hv⟩ := hcomp s hs hBs (Or.inr hm) c (by omega) hC
    exact hgoal v hv1 (by omega) hv.1 hv.2
  · exact absurd ha hns

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2Select
