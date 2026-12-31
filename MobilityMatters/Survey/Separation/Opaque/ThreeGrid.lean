module

public import MobilityMatters.Survey.Separation.Opaque.TwoGrid
public import MobilityMatters.Survey.Separation.Opaque.ThreeDistinct

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: stage 3 and the return, for the third revision of the program

Hub task #6999, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was not
read), over **the revised program, third revision** (R15 to R20, `Opaque/RevisedThree.lean`), not the algorithm as
printed.  The task asks for `∃ c, Lemma4R revStep3 c` and `∃ c, ReturnG9R revStep3 c`.  **Neither is proved here, and
neither is refuted.**  Both are derived from three hypotheses that are NOT PROVED: `Lemma1R revStep3 c`,
`Lemma3R revStep3 c` (tasks #6997, #6998) and `Fresh3 revStep3`.  The brief allows the first two; **the third is an
addition of this file.**  All of stage 3 with nobody on a heir place, and all of the signalling with ends of two
colours, is proved without them.

| source | Lean name | status |
|---|---|---|
| Lemma 4, p. 20, start with the flag (`Lemma4R` for `f = true`) | `lemma4_flag3` | PROVED, 2 epochs per robot |
| Lemma 4, p. 20, nobody on a heir place | `to_grid_noHeir3` | PROVED, 2 epochs per robot |
| the same, no code shown at the start | `to_grid_silent3` | PROVED, 2 epochs per robot |
| repair R9, somebody on a heir place: an end goes inside | `heir_leaves3` | PROVED, 1 epoch per robot |
| signalling, pp. 12-13, from the grid with ends of two colours: an end goes inside | `grid_run3` | PROVED, 4 epochs |
| repair G9, start with honest codes | `returnG9_honest3` | PROVED (CONDITIONAL: `Honest3` at the start), 4 epochs per robot |
| Lemmas 1 to 3, pp. 16-19, for this rule | `Lemma1R`, `Lemma3R` (`RevisedThree`) | STATED ONLY, hypotheses here |
| the first semicircle or end phase after an end left is a clean semicircle | `Fresh3` | STATED ONLY, hypothesis here |
| from an end that left back to a clean semicircle | `rebuild3` | PROVED (CONDITIONAL: `Lemma1R`, `Lemma3R`, `Fresh3`) |
| Lemma 4, `Lemma4R revStep3 (2 * c + 3)` | `lemma4R_of` | PROVED (CONDITIONAL: `Lemma1R revStep3 c`, `Lemma3R revStep3 c`, `Fresh3 revStep3`) |
| repair G9, `ReturnG9R revStep3 (2 * c + 10)` | `returnG9R_of` | PROVED (CONDITIONAL: the same three) |
| both statements of the task | `exists_lemma4R_returnG9R` | PROVED (CONDITIONAL: the same three) |
| the targets of the task, `∃ c, Lemma4R revStep3 c` and `∃ c, ReturnG9R revStep3 c`, without hypothesis | none | OPEN: neither proved nor refuted |
| two colours, ends of one colour: `Circle`, `Grid3`, `SameExt3` in a run | `witness_one` | PROVED, 4 robots |
| two colours, ends of two colours: `Circle`, `Grid3`, and the start of `Fresh3` in a run | `witness_two` | PROVED, 4 robots |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | NOT PROVED here |

Every row from `LeadsTo` also has the hypotheses in `Run`: two robots of every colour, fair SSYNC, and distinct
positions at all times (field `inj`, which `keepsDistinct_revStep3` gives); and two colours are used.  No survey row is
booked.

## How stage 3 carries over

The third revision reads the stages 3 to 5 in a chart that moves the places near the lowest point.  `hat m p a b` is
the configuration of the chart, put back over the same diameter.  The view of robot `i` in the chart is its view in
`hat m p a b` (`chart_view`), so the lemmas of `StageGrid` and `TwoGrid` on places apply to `hat m p a b`.  With ends of
two colours and the grid test passed, one round of the third revision is, in the chart, one round of the second
(`two_bridge`).  The shift of R19 differs: it passes no robot of its half and stays in its half (`Slid`).

## Why `Lemma1R` and `Lemma3R` do not suffice here

`Lemma4R` with `f = false` admits a robot on a heir place, and `ReturnG9R` admits a leader that shows a wrong code by
accident.  Then an end goes inside, and the stages 1 and 2 run again.  The goals of `Lemma1R false` and `Lemma3R false`
allow a heir or a wrong code again, and also the end phase, so the same accident could come back without a bound.
`Fresh3` excludes this.  It is a safety property: it says nothing about time.

Not known: whether `Fresh3 revStep3` holds.  By hand only, not in Lean and not simulated: short moves of the same round
can hide the true ends from a robot, and the exact place of a short move is an arbitrary choice (`aim`), so a proof has
to exclude the accident for every choice, or the rule has to avoid more places.

## Which rules of `rule3` the proofs use

For the next revision: the third one is refuted at `Lemma5R` (#7000), so `Fresh3 revStep3` is not pursued.  All proofs
start on the semicircle, so they use only these branches of `rule3` (labels as in `RevisedTwo`, `RevisedThree`):

* `rule3_hold`, `endDest3`, `Leaves3`: an end stays, or goes to the first free grid point of its side when a robot is on
  the heir place of this side (R9, R10);
* `rule3_circle`, `act3`: a robot between the ends, all robots being on the semicircle (R12);
* `chart`, `warp`, `unwarp`: the places are read in the chart (R15).  Used of the chart: it keeps the halves and the order
  of the heights, and `unwarp` undoes `warp`;
* the branch `HeirIn` of `act3`: all others wait while a robot is on a heir place (R9);
* the branch `¬ GridOK` of `act3`: `pack`, and `slide` (R19) for a blocked robot on the signalling arc that shows a
  code.  Used of `slide`: it is outwards, shorter than a third of the way to the next column, and ends at no rational
  multiple of `π`;
* the branches `lead3`, `follow3`, `unled3` only for ends of two colours and nobody inside, where they are those of the
  second revision (`act3_eq`): signals, marks, and the jump to the heir place (R9).

Not used by the stage lemmas: the end phase (R16), general position `Apart3` (R17: `act3_eq` holds for every value of
it), the dive (R18), the rules off the semicircle (R11, R13, R20), and all signalling with ends of one colour.  The
hypotheses `Lemma1R`, `Lemma3R` and `Fresh3` concern those rules, too.  So does `keepsDistinct_revStep3`, which is used
here only to build the runs of the two witnesses.

## Search (scratch, `ownscratch/lane6/t6999/fresh.py`, 1500 bits, not exact, no proof)

27100 starts on the semicircle with a robot on one or both heir places, and 13684 on the grid with a misleading code,
`n ≤ 7`, five kinds of schedule.  Both goals were always reached, after at most 2.17 and 2.75 epochs per robot.  All
30484 returns to a semicircle were as `Fresh3` says.
-/

namespace MobilityMatters.Survey.Separation.Opaque.ThreeGrid

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam refl unitOf allOthers eq_polar side_pm)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_polar side_refl)
open MobilityMatters.Survey.Separation.Opaque.Revised (View)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split)
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct (Target target_grid target_heir target_code
  target_bend bend_polar onC_polar polar_low bend_low unwarp_num warp_half cp cp_num cp_flip cp_ends cp_inj
  keepsDistinct_revStep3)
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH heirPt_num refl_heirPt heirIn_iff rv_one
  act2_two PTwo0 One PHeir two_round one_round val_round2 none_round round_two noH_of_gw arc_below
  grid_below_heir below_heir heir_snd exists_free_grid endI_one endI_neg EndDoes Sil stale third not_circle
  ends_unique diam_ends Opened)

noncomputable section

open Classical

/-! ## The chart along the semicircle -/

section Chart

variable {m : ℕ} {D : View m}

theorem warp_bounds (hm : 0 < m) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ Real.pi / 2) :
    0 < warp D t ∧ warp D t ≤ Real.pi / 2 := by
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := D) hm
  have hp := Real.pi_pos
  have b2 : 0 < brk m := by linarith
  unfold warp
  split_ifs with h
  · refine ⟨mul_pos h0 (div_pos b2 a0), ?_⟩
    have : t * (brk m / (D.alpha / 2)) ≤ brk m := by
      rw [← mul_div_assoc, div_le_iff₀ a0]; nlinarith
    linarith
  · have h3 : 0 < Real.pi / 2 - brk m := by linarith
    have h4 : 0 < Real.pi / 2 - D.alpha / 2 := by linarith
    have h5 : 0 < t - D.alpha / 2 := by linarith [not_le.1 h]
    have h6 : 0 < (t - D.alpha / 2) * ((Real.pi / 2 - brk m) / (Real.pi / 2 - D.alpha / 2)) :=
      mul_pos h5 (div_pos h3 h4)
    have h7 : (t - D.alpha / 2) * ((Real.pi / 2 - brk m) / (Real.pi / 2 - D.alpha / 2)) ≤ Real.pi / 2 - brk m := by
      rw [← mul_div_assoc, div_le_iff₀ h4]; nlinarith
    constructor <;> linarith

theorem unwarp_warp (hm : 0 < m) (t : ℝ) : unwarp D (warp D t) = t := by
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := D) hm
  have hp := Real.pi_pos
  have b2 : 0 < brk m := by linarith
  unfold warp
  split_ifs with h
  · have h1 : t * (brk m / (D.alpha / 2)) ≤ brk m := by
      rw [← mul_div_assoc, div_le_iff₀ a0]; nlinarith
    unfold unwarp
    rw [ite_eq_left h1, mul_assoc, div_mul_div_cancel₀ a0.ne', div_self b2.ne', mul_one]
  · have h2 : 0 < (t - D.alpha / 2) * ((Real.pi / 2 - brk m) / (Real.pi / 2 - D.alpha / 2)) :=
      mul_pos (by linarith [not_le.1 h]) (div_pos (by linarith) (by linarith))
    unfold unwarp
    rw [ite_eq_right (by linarith)]
    have h3 : Real.pi / 2 - brk m ≠ 0 := by linarith
    have h4 : Real.pi / 2 - D.alpha / 2 ≠ 0 := by linarith
    rw [add_sub_cancel_left, mul_assoc, div_mul_div_cancel₀ h4, div_self h3]; ring

/-- The chart keeps the order along a half. -/
theorem unwarp_lt (hm : 0 < m) {t t' : ℝ} (h : t < t') : unwarp D t < unwarp D t' := by
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := D) hm
  have hp := Real.pi_pos
  have b2 : 0 < brk m := by linarith
  have c1 : 0 < D.alpha / 2 / brk m := div_pos a0 b2
  have c2 : 0 < (Real.pi / 2 - D.alpha / 2) / (Real.pi / 2 - brk m) := div_pos (by linarith) (by linarith)
  unfold unwarp
  split_ifs with h1 h2 h2
  · exact mul_lt_mul_of_pos_right h c1
  · have h3 : t * (D.alpha / 2 / brk m) ≤ D.alpha / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ b2]; nlinarith
    have := mul_pos (sub_pos.2 (not_le.1 h2)) c2
    linarith
  · exact absurd (h.le.trans h2) h1
  · have := mul_lt_mul_of_pos_right (sub_lt_sub_right h (brk m)) c2
    linarith

theorem warp_heir (hm : 0 < m) : warp D (D.alpha / 2) = brk m := by
  obtain ⟨a0, -⟩ := RevisedThree.alpha_bounds (D := D) hm
  unfold warp
  rw [ite_eq_left le_rfl, mul_div_cancel₀ _ a0.ne']

/-- A place of the lower unit semicircle. -/
def Low (z : ℝ × ℝ) : Prop := OnC z ∧ z.2 < 0

theorem low_warp (hm : 0 < m) {u : ℝ × ℝ} (h : Low u) :
    Low (bend (warp D) u) ∧ bend (unwarp D) (bend (warp D) u) = u := by
  obtain ⟨e, θ, he, h0, h1, rfl⟩ := onC_polar h.1 h.2
  obtain ⟨k1, k2⟩ := warp_bounds (D := D) hm h0 h1
  rw [bend_polar (warp_half hm) he h0 h1]
  exact ⟨polar_low he k1 k2, by rw [bend_polar (unwarp_half hm) he k1 k2, unwarp_warp hm]⟩

theorem side_bend (hm : 0 < m) {z : ℝ × ℝ} (h : Low z) : side (bend (unwarp D) z) = side z := by
  obtain ⟨e, θ, he, h0, h1, rfl⟩ := onC_polar h.1 h.2
  obtain ⟨k1, k2, k3⟩ := unwarp_bounds (D := D) hm h0 h1
  have hp := Real.pi_pos
  rw [bend_polar (unwarp_half hm) he h0 h1]
  rcases h1.lt_or_eq with h2 | h2
  · rw [side_polar he (Real.cos_pos_of_mem_Ioo ⟨by linarith, k3 h2⟩),
      side_polar he (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)]
  · rw [h2, unwarp_half hm]

/-- The chart keeps the order of the heights. -/
theorem height_bend (hm : 0 < m) {z z' : ℝ × ℝ} (h : Low z) (h' : Low z') (hlt : z.2 < z'.2) :
    (bend (unwarp D) z).2 < (bend (unwarp D) z').2 := by
  obtain ⟨e, θ, he, h0, h1, rfl⟩ := onC_polar h.1 h.2
  obtain ⟨e', θ', he', h0', h1', rfl⟩ := onC_polar h'.1 h'.2
  have hp := Real.pi_pos
  rw [bend_polar (unwarp_half hm) he h0 h1, bend_polar (unwarp_half hm) he' h0' h1']
  simp only [polar, one_mul, neg_lt_neg_iff] at hlt ⊢
  have h2 : θ' < θ := by
    by_contra h3
    exact absurd (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1' (not_lt.1 h3)) (not_le.2 hlt)
  obtain ⟨k1, -, -⟩ := unwarp_bounds (D := D) hm h0' h1'
  obtain ⟨-, k2, -⟩ := unwarp_bounds (D := D) hm h0 h1
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) k2 (unwarp_lt hm h2)

end Chart

/-! ## The configuration of the chart -/

section Hat

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i : Fin n}

/-- The place of `x` in the chart for `n` robots, put back over the diameter `A B`. -/
def hatP (n m : ℕ) (A B x : P) : P :=
  !₂[midX A B + radius A B * (cp (numV n m) A B x).1, A 1 + radius A B * (cp (numV n m) A B x).2]

/-- **The configuration of the chart**: every robot is moved along the semicircle over `a b` to its place in
the chart for `n` robots. -/
def hat (m : ℕ) (p : Config n) (a b : Fin n) : Config n := fun i => hatP n m (p a) (p b) (p i)

theorem unit_put {A B : P} (hr : radius A B ≠ 0) (u : ℝ × ℝ) :
    Program.unit A B !₂[midX A B + radius A B * u.1, A 1 + radius A B * u.2] = u := by
  refine Prod.ext ?_ ?_
  · simp only [Program.unit, Matrix.cons_val_zero]; field_simp; ring
  · simp only [Program.unit, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp; ring

theorem hat_ends (H : Diam p a b) : hat m p a b a = p a ∧ hat m p a b b = p b := by
  obtain ⟨h1, h2⟩ := cp_ends (D := numV n m) H.level H.left
  have hr := H.radius_eq
  unfold hat hatP
  rw [h1, h2]
  constructor
  · refine P_ext ?_ ?_
    · simp only [endL, hr, midX, Matrix.cons_val_zero]; ring
    · simp [endL]
  · refine P_ext ?_ ?_
    · simp only [endR, hr, midX, Matrix.cons_val_zero]; ring
    · simp [endR, H.level]

theorem unit_hat (H : Diam p a b) (i : Fin n) :
    unitOf (hat m p a b) a b i = cp (numV n m) (p a) (p b) (p i) := by
  unfold unitOf
  rw [(hat_ends H).1, (hat_ends H).2]
  exact unit_put H.radius_pos.ne' _

theorem ring_low (h : Ring p a b) (ha : i ≠ a) (hb : i ≠ b) : Low (unitOf p a b i) :=
  ⟨h.onC i, div_neg_of_neg_of_pos (by linarith [(h.diam.below i ha hb).1]) h.diam.radius_pos⟩

/-- All robots of the chart are on the semicircle, too. -/
theorem hat_ring (hm : 0 < m) (h : Ring p a b) : Ring (hat m p a b) a b := by
  obtain ⟨h1, h2⟩ := hat_ends (m := m) h.diam
  refine ring_next h h1 h2 fun j ha hb => ?_
  have h3 := ring_low h ha hb
  have h4 := unit_hat (m := m) h.diam j
  unfold unitOf at h4
  rw [h1, h2] at h4
  rw [h4]
  exact bend_low hm h3.1 h3.2

theorem hat_inj (hm : 0 < m) (h : Ring p a b) (hp : Function.Injective p) :
    Function.Injective (hat m p a b) := fun i j hij => by
  have h1 : unitOf (hat m p a b) a b i = unitOf (hat m p a b) a b j := by unfold unitOf; rw [hij]
  rw [unit_hat h.diam, unit_hat h.diam] at h1
  exact hp (cp_inj hm h.diam.left h1)

/-- **The view in the chart** is the view of the configuration of the chart. -/
theorem chart_view (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (i : Fin n) :
    chart (Revised.viewIn p a b col i) = rv (unitOf (hat m p a b) a b) col 1 i := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have h1 : (Revised.viewIn p a b col i).n = (numV n m).n := by
    rw [rv_one]; exact rv_same (h.world hp htw) (Or.inl rfl) (numV_n hn hm) i
  have h2 : ∀ j, bend (unwarp (Revised.viewIn p a b col i)) (unitOf p a b j) =
      unitOf (hat m p a b) a b j := fun j => by rw [unit_hat h.diam, unwarp_num h1]; rfl
  rw [← rv_one]
  unfold chart
  generalize unwarp (Revised.viewIn p a b col i) = f at h2
  unfold Revised.viewIn
  simp only [Finset.image_image, Function.comp_def, h2]

theorem hat_flip (H : Diam p a b) :
    hat m (fun j => Program.flip (-1) (p j)) b a = fun j => Program.flip (-1) (hat m p a b j) := by
  funext j
  have e : |(-1) * p a 0 - (-1) * p b 0| = |p b 0 - p a 0| := by congr 1; ring
  unfold hat hatP
  rw [cp_flip _ H.level.symm]
  refine P_ext ?_ ?_
  · simp only [Program.flip, InnerPoint.refl, midX, radius, PiLp.toLp_apply, Matrix.cons_val_zero, e]; ring
  · simp only [Program.flip, InnerPoint.refl, radius, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e,
      H.level]

theorem hat_world (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) :
    SemiWorld (unitOf (hat m p a b) a b) col a b :=
  (hat_ring (col a).pos h).world (hat_inj (col a).pos h hp) htw

theorem chartOf_rv (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (ha : i ≠ a) (hb : i ≠ b) :
    chartOf col p i = rv (unitOf (hat m p a b) a b) col 1 i := by
  unfold chartOf
  rw [viewOf_rv h hp (Or.inl rfl) ha hb, ← rv_one, chart_view h hp htw]

/-- **`Grid3` without an observer**: the grid test in the chart. -/
theorem grid3_iff (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) :
    Grid3 col p ↔ GW (numV n m) (unitOf (hat m p a b) a b) a b := by
  have hR := numV_n a.pos (col a).pos
  have H := hat_world h hp htw
  constructor
  · rintro ⟨a', b', h1, -, h3⟩
    obtain ⟨rfl, rfl⟩ := diam_unique h.diam h1
    by_cases hi : ∃ i, i ≠ a' ∧ i ≠ b'
    · obtain ⟨i, hia, hib⟩ := hi
      have h4 := h3 i hia hib
      rw [chartOf_rv h hp htw hia hib] at h4
      exact (gridOK_iff H (Or.inl rfl) hR hia hib).1 h4
    · exact ⟨fun j _ h4 h5 => absurd ⟨j, h4, h5⟩ hi, fun j h4 h5 => absurd ⟨j, h4, h5⟩ hi⟩
  · intro h1
    refine ⟨a, b, h.diam, h.onC, fun i hia hib => ?_⟩
    rw [chartOf_rv h hp htw hia hib]
    exact (gridOK_iff H (Or.inl rfl) hR hia hib).2 h1

/-- **`Grid3` is `Grid` of the configuration of the chart.** -/
theorem grid3_hat (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) :
    Grid3 col p ↔ Grid col (hat m p a b) := by
  rw [grid3_iff h hp htw, grid_iff (hat_ring (col a).pos h) (hat_inj (col a).pos h hp) htw
    (numV_n a.pos (col a).pos)]

/-- A robot is on a heir place of the chart if it is at the angle `brk m` in the plane. -/
theorem heir_place (hm : 0 < m) (H : Diam p a b) {e : ℝ} (he : e = 1 ∨ e = -1) :
    unitOf (hat m p a b) a b i = heirPt (numV n m) e ↔ unitOf p a b i = polar e (brk m) 1 := by
  obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := numV n m) hm
  obtain ⟨b0, b1⟩ := brk_bounds hm
  have hp := Real.pi_pos
  rw [unit_hat H]
  show bend (unwarp (numV n m)) (unitOf p a b i) = _ ↔ _
  constructor
  · intro h1
    have h2 := congrArg (bend (warp (numV n m))) h1
    rw [bend_back hm] at h2
    rw [h2]
    unfold heirPt
    rw [bend_polar (warp_half hm) he a0 a1.le, warp_heir hm]
  · intro h1
    rw [h1, bend_polar (unwarp_half hm) he (by linarith) b1.le, ← warp_heir (D := numV n m) hm, unwarp_warp hm]
    rfl

/-- On the semicircle, `NoHeir3` is `NoH` in the chart. -/
theorem noHeir3_iff (hm : 0 < m) (h : Ring p a b) :
    NoHeir3 m p ↔ NoH (numV n m) (unitOf (hat m p a b) a b) a b := by
  constructor
  · intro h1 j ha hb e he h2
    exact h1 a b (diam_ends h.diam) h.diam.level a b (Or.inl ⟨rfl, h.diam.ne.symm⟩) h.diam.level j ha hb e he
      ((heir_place hm h.diam he).1 h2)
  · intro h1 a' b' hE _ e e' he hl i hi hi' s hs h3
    obtain ⟨rfl, rfl⟩ := ends_unique (diam_ends h.diam) hE
    have h2 : e = a' ∧ e' = b' := by
      rcases he with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · refine ⟨rfl, ?_⟩
        by_contra h3
        exact (h.diam.below e' h2 h3).1.ne hl.symm
      · refine ⟨?_, rfl⟩
        by_contra h3
        exact (h.diam.below e h3 h2).1.ne (hl.trans h.diam.level.symm)
    obtain ⟨rfl, rfl⟩ := h2
    exact h1 i hi hi' s hs ((heir_place hm h.diam hs).2 h3)

end Hat

/-! ## The destinations of the third revision on the semicircle -/

section Act

variable {m : ℕ}

/-- **Where the third revision acts as the second**: somebody is on a heir place, or the grid test fails, or the
ends have two colours and nobody is inside. -/
theorem act3_eq {E : View m} (g : Prop) (h : HeirIn E ∨ ¬ E.GridOK ∨ (¬ E.SameEnds ∧ E.inner = ∅)) :
    act3 E g = act2 E := by
  unfold act3 act2
  by_cases c1 : E.k ≤ 1
  · rw [ite_eq_left c1, ite_eq_left c1]
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c2 : HeirIn E
  · rw [ite_eq_left c2, ite_eq_left c2]
  rw [ite_eq_right c2, ite_eq_right c2]
  by_cases c3 : E.GridOK
  swap
  · rw [ite_eq_left c3, ite_eq_left c3]
  rw [ite_eq_right (not_not.2 c3), ite_eq_right (not_not.2 c3)]
  obtain ⟨hS, hin⟩ := (h.resolve_left c2).resolve_left (not_not.2 c3)
  have hin' : ¬ E.inner.Nonempty := by rw [hin]; exact Finset.not_nonempty_empty
  have hOK : ¬ E.OthersOK := fun h => hS h.2.1
  have hL3 : ¬ Legit3 E g := fun h => hOK h.1
  have hL : ¬ E.Legit := fun h => hOK h.1.1
  have e1 : lead3 E = lead2 E := by
    by_cases c : E.arcs.Nonempty <;> simp [lead3, lead2, View.lead, hS, hOK, hin, c]
  have e2 : follow3 E g = follow2 E := by
    unfold follow3 follow2 View.follow
    by_cases c : ∃ t, E.Told2 t
    · rw [dite_eq_left c, dite_eq_left c]
      split_ifs <;> rfl
    · rw [dite_eq_right c, dite_eq_right c, ite_eq_right (fun h => hL3 h.1), ite_eq_left hL]
  have e3 : unled3 E g = unled2 E := by
    have h3 : ∀ o, ¬ Skip3 E o := fun o h => hS h.2.2.1
    have h4 : ∀ o, ¬ Skip2 E o := fun o h => hS h.2.2.1
    unfold unled3 unled2 Tie3 Tie2
    rw [ite_eq_right hL3, ite_eq_right hL]
    simp only [h3, h4, hin', ite_false]
  rw [e1, e2, e3]

theorem warp_num {D D' : View m} (h : D.n = D'.n) : warp D = warp D' := by
  funext t; unfold warp; rw [alpha_num h]

end Act

section Dest3

variable {n m : ℕ} {p q : Config n} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {a b i : Fin n}
  {R : View m} {s e : ℝ}

/-- **A shift of robot `i` in the chart** (R19): it stays in its half, passes no robot of this half, shows no code
and is on no heir place. -/
structure Slid (R : View m) (w : Fin n → ℝ × ℝ) (a b i : Fin n) (u : ℝ × ℝ) : Prop where
  low : Low u
  code : R.code u = 0
  heir : ∀ e : ℝ, (e = 1 ∨ e = -1) → u ≠ heirPt R e
  half : side u = side (w i)
  pass : ∀ j, j ≠ a → j ≠ b → side (w j) = side (w i) → (w i).2 < (w j).2 → u.2 < (w j).2

theorem slid_mirror {u : ℝ × ℝ} (h : Slid R (fun j => refl (-1) (w j)) b a i u) :
    Slid R w a b i (refl (-1) u) where
  low := ⟨TwoGrid.onC_mirror h.low.1, h.low.2⟩
  code := by rw [code_refl (Or.inr rfl)]; exact h.code
  heir e he h1 := h.heir (-e) (by rcases he with rfl | rfl <;> norm_num) (by
    rw [← neg_one_mul e, ← refl_heirPt, ← h1, InnerPoint.refl_refl (Or.inr rfl)])
  half := by
    have := h.half
    rw [side_refl (Or.inr rfl)] at this ⊢
    rw [this]; ring
  pass j ha hb h1 h2 := h.pass j hb ha (by
    simp only [side_refl (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1), h1]) h2

/-- **The shift of R19 in the plane** (as `TwoGrid.shift_sh`, with the bounded step). -/
theorem slide_sh (h : Ring p a b) (hp : Function.Injective p) (ha : i ≠ a) (hb : i ≠ b)
    (h0 : (unitOf p a b i).1 ≠ 0) :
    TwoGrid.Sh (unitOf p a b) i (Program.unit (p a) (p b)
      (slide (p a) (p b) (p i) ((allOthers p col i).image Prod.fst))) := by
  have H := h.diam
  have hr := H.radius_pos
  obtain ⟨h1, h2⟩ := H.between ha hb
  set S := (allOthers p col i).image Prod.fst with hS
  have hA : p a ∈ S := InnerPoint.mem_pos.2 ⟨a, ha.symm, rfl⟩
  have hB : p b ∈ S := InnerPoint.mem_pos.2 ⟨b, hb.symm, rfl⟩
  have hz : p i ∉ S := fun h3 => by
    obtain ⟨j, hj, h4⟩ := InnerPoint.mem_pos.1 h3; exact hj (hp h4)
  have hlt := (H.below i ha hb).1
  have hgood := slide_good H.left hA hB hz (onCirc_of_onC H (h.onC i)) hlt
  have hst := slideStep_pos H.left hA hz h1 hlt
  have hst' : slideStep (p a) (p b) (p i) S ≤ horiz (p i) S / 3 := min_le_left _ _
  have hz' := horiz_pos ⟨p a, hA, h1.ne⟩
  obtain ⟨v, ⟨⟨v0, v1⟩, -⟩, e⟩ := aim_eq (S := S) (z := p i)
    fun v => lower (p a) (p b) (p i 0 + away (p a) (p b) (p i) * v.1 * slideStep (p a) (p b) (p i) S)
  have e' : slide (p a) (p b) (p i) S =
    lower (p a) (p b) (p i 0 + away (p a) (p b) (p i) * v.1 * slideStep (p a) (p b) (p i) S) := e
  have haw : away (p a) (p b) (p i) = side (unitOf p a b i) := by
    have h3 : (unitOf p a b i).1 = (p i 0 - midX (p a) (p b)) / radius (p a) (p b) := rfl
    unfold away side
    rw [h3] at h0 ⊢
    by_cases h4 : p i 0 < midX (p a) (p b)
    · have h5 : (p i 0 - midX (p a) (p b)) / radius (p a) (p b) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hr
      rw [ite_eq_left h4, ite_eq_right (not_lt.2 h5.le), ite_eq_left h5]
    · have h5 : 0 < (p i 0 - midX (p a) (p b)) / radius (p a) (p b) :=
        lt_of_le_of_ne (div_nonneg (by linarith) hr.le) (Ne.symm h0)
      rw [ite_eq_right h4, ite_eq_left h5]
  have hsd := side_pm h0
  set d := v.1 * slideStep (p a) (p b) (p i) S with hd
  have d0 : 0 < d := mul_pos v0 hst
  have d1 : d < horiz (p i) S / 3 := lt_of_lt_of_le (by nlinarith) hst'
  set x := p i 0 + away (p a) (p b) (p i) * v.1 * slideStep (p a) (p b) (p i) S with hx
  have hx' : x = p i 0 + side (unitOf p a b i) * d := by rw [hx, hd, haw]; ring
  have ha' := horiz_le hA h1.ne
  have hb' := horiz_le hB h2.ne'
  rw [abs_of_neg (by linarith)] at ha'
  rw [abs_of_pos (by linarith)] at hb'
  obtain ⟨h3, h4⟩ : p a 0 < x ∧ x < p b 0 := by
    rw [hx']; rcases hsd with h | h <;> rw [h] <;> constructor <;> linarith
  have hrad := H.radius_eq
  have hin : 0 < radius (p a) (p b) ^ 2 - (x - midX (p a) (p b)) ^ 2 := by
    rw [hrad]; unfold midX; nlinarith
  have hsq := Real.sqrt_pos.2 hin
  have hsq2 := Real.sq_sqrt hin.le
  set y := √(radius (p a) (p b) ^ 2 - (x - midX (p a) (p b)) ^ 2) with hy
  have hu : Program.unit (p a) (p b) (slide (p a) (p b) (p i) S) =
      ((x - midX (p a) (p b)) / radius (p a) (p b), -y / radius (p a) (p b)) := by
    rw [e']
    refine Prod.ext ?_ ?_
    · simp [Program.unit, lower]
    · simp only [Program.unit, lower, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      congr 1; rw [← hy]; ring
  refine ⟨?_, ?_, fun c d hc => ?_, d / radius (p a) (p b), by positivity, ?_, fun j hj hne => ?_⟩
  · rw [hu]; unfold OnC; simp only; field_simp; linarith
  · rw [hu]; exact div_neg_of_neg_of_pos (by linarith) hr
  · rw [hu] at hc
    have e1 := (div_eq_iff hr.ne').1 (congrArg Prod.fst hc)
    have e2 := (div_eq_iff hr.ne').1 (congrArg Prod.snd hc)
    have hout : ∀ t : P, out (p i) t 1 = t := fun t => P_ext (by simp [out]) (by simp [out])
    have h5 := hgood.1 (p a) (Finset.mem_insert_of_mem hA) (p b) (Finset.mem_insert_of_mem hB) 1 1
      le_rfl le_rfl (by rw [hout, hout]; exact H.level) (by rw [hout, hout]; exact H.left)
    rw [hout, hout, e'] at h5
    refine h5 ⟨⟨?_, ?_, ?_⟩, c, d, ?_, ?_⟩
    · simpa [lower] using h3.le
    · simpa [lower] using h4.le
    · simp only [lower, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hy]; linarith
    · simp only [lower, PiLp.toLp_apply, Matrix.cons_val_zero]; linarith
    · simp only [lower, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hy]; linarith
  · rw [hu]
    show (x - midX (p a) (p b)) / radius (p a) (p b) =
      (p i 0 - midX (p a) (p b)) / radius (p a) (p b) + _
    rw [hx']; field_simp; ring
  · have h5 : p j 0 ≠ p i 0 := fun h => hne (by
      show (p j 0 - _) / _ = (p i 0 - _) / _; rw [h])
    have h6 := horiz_le (InnerPoint.mem_pos.2 ⟨j, hj, rfl⟩ : p j ∈ S) h5
    have h7 : (unitOf p a b j).1 - (unitOf p a b i).1 = (p j 0 - p i 0) / radius (p a) (p b) := by
      show (p j 0 - _) / _ - (p i 0 - _) / _ = _; ring
    rw [h7, abs_div, abs_of_pos hr, show 3 * (d / radius (p a) (p b)) = 3 * d / radius (p a) (p b) by ring]
    exact div_lt_div_of_pos_right (by linarith) hr

/-- The same shift in the chart. -/
theorem slid_of_sh (hm : 0 < m) (h : Ring p a b) (ha : i ≠ a) (hb : i ≠ b)
    (h0 : (unitOf p a b i).1 ≠ 0) {v : ℝ × ℝ} (hv : TwoGrid.Sh (unitOf p a b) i v) :
    Slid (numV n m) (unitOf (hat m p a b) a b) a b i (bend (unwarp (numV n m)) v) := by
  have hL : Low v := ⟨hv.onC, hv.low⟩
  have hT : ¬ Target (bend (unwarp (numV n m)) v) := fun h1 => by
    obtain ⟨⟨e, he, q, -, -, h2⟩, -⟩ := target_bend (D := numV n m) hm h1
    rw [bend_back hm] at h2
    exact hv.ne_polar he q h2
  have hi := ring_low h ha hb
  have hw : ∀ j, unitOf (hat m p a b) a b j = bend (unwarp (numV n m)) (unitOf p a b j) := unit_hat h.diam
  obtain ⟨δ, d0, d1, d2⟩ := hv.far
  have hsv : side v = side (unitOf p a b i) := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · have e1 : side (unitOf p a b i) = -1 := by unfold side; rw [ite_eq_right (not_lt.2 h1.le), ite_eq_left h1]
      rw [e1] at d1 ⊢
      have h2 : v.1 < 0 := by linarith
      unfold side; rw [ite_eq_right (not_lt.2 h2.le), ite_eq_left h2]
    · have e1 : side (unitOf p a b i) = 1 := by unfold side; rw [ite_eq_left h1]
      rw [e1] at d1 ⊢
      have h2 : 0 < v.1 := by linarith
      unfold side; rw [ite_eq_left h2]
  refine ⟨bend_low hm hL.1 hL.2, ?_, fun e he h1 => hT (h1 ▸ target_heir hm he), ?_, fun j hja hjb h1 h2 => ?_⟩
  · by_contra h1
    have h2 := Nat.pos_of_ne_zero h1
    obtain ⟨-, h3⟩ := code_spec h2
    obtain ⟨e, he, h4⟩ := eq_polar (bend_low (D := numV n m) hm hL.1 hL.2).1 h3
    refine hT ?_
    have h5 := target_code (E := numV n m) hm he (code_lt h2)
    rw [h4]; exact h5
  · rw [hw, side_bend hm hL, side_bend hm hi, hsv]
  · have hj := ring_low h hja hjb
    rw [hw, hw] at h2
    rw [hw, hw, side_bend hm hj, side_bend hm hi] at h1
    rw [hw]
    have h3 : (unitOf p a b i).2 < (unitOf p a b j).2 := by
      by_contra h3
      rcases (not_lt.1 h3).lt_or_eq with h4 | h4
      · exact lt_asymm h2 (height_bend hm hj hi h4)
      · rw [place_eq hj.1 hi.1 h1 h4] at h2; exact lt_irrefl _ h2
    refine height_bend hm hL hj ?_
    have c1 : (unitOf p a b i).1 ^ 2 + (unitOf p a b i).2 ^ 2 = 1 := hi.1
    have c2 : (unitOf p a b j).1 ^ 2 + (unitOf p a b j).2 ^ 2 = 1 := hj.1
    have c3 : v.1 ^ 2 + v.2 ^ 2 = 1 := hv.onC
    have n1 := hi.2
    have n2 := hj.2
    have n3 := hv.low
    have h4 : (unitOf p a b i).1 ^ 2 < (unitOf p a b j).1 ^ 2 := by nlinarith
    have hij : j ≠ i := fun e => by rw [e] at h3; exact lt_irrefl _ h3
    have h5 := d2 j hij fun e => by rw [e] at h4; exact lt_irrefl _ h4
    have h6 : v.1 ^ 2 < (unitOf p a b j).1 ^ 2 := by
      have hj0 : (unitOf p a b j).1 ≠ 0 := fun e => by
        rw [e] at h4; nlinarith [sq_nonneg (unitOf p a b i).1]
      rcases lt_or_gt_of_ne h0 with k1 | k1
      · have e1 : side (unitOf p a b i) = -1 := by unfold side; rw [ite_eq_right (not_lt.2 k1.le), ite_eq_left k1]
        have k2 : (unitOf p a b j).1 < 0 := by
          rw [e1] at h1; unfold side at h1
          split_ifs at h1 with k3 k3
          · norm_num at h1
          · exact k3
          · norm_num at h1
        rw [e1] at d1
        have k3 : (unitOf p a b j).1 < (unitOf p a b i).1 := by nlinarith
        rw [abs_of_neg (by linarith)] at h5
        nlinarith
      · have e1 : side (unitOf p a b i) = 1 := by unfold side; rw [ite_eq_left k1]
        have k2 : 0 < (unitOf p a b j).1 := by
          rw [e1] at h1; unfold side at h1
          split_ifs at h1 with k3 k3
          · exact k3
          · norm_num at h1
          · norm_num at h1
        rw [e1] at d1
        have k3 : (unitOf p a b i).1 < (unitOf p a b j).1 := by nlinarith
        rw [abs_of_pos (by linarith)] at h5
        nlinarith
    nlinarith

/-- The destination of robot `i` in the global frame, all robots in sight. -/
def rule3At (q : Config n) (col : Fin n → Fin m) (i : Fin n) : P := rule3 (q i) (allOthers q col i)

theorem dest3_eq (h : Circle p) (hp : Function.Injective p) (s : ℝ) (i : Fin n) :
    Revised.destOf revisedThree col s p i = Program.flip s (rule3At (fun j => Program.flip s (p j)) col i) := by
  unfold Revised.destOf
  rw [InnerPoint.globalView_all fun _ _ hij => h.sees hp hij]
  rfl

/-- What a robot between the ends does, if the third revision acts as the second in the chart. -/
def MidDoes (m : ℕ) (p : Config n) (a b i : Fin n) (x : Act) (y : P) (s : ℝ) : Prop :=
  (x = .stay → y = p i) ∧
    (∀ u, x = .go u → Low u → cp (numV n m) (p a) (p b) y = refl s u) ∧
    (x = .project → (unitOf (hat m p a b) a b i).1 ≠ 0 →
      Slid (numV n m) (unitOf (hat m p a b) a b) a b i (cp (numV n m) (p a) (p b) y))

theorem mid3_one (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (ha : i ≠ a) (hb : i ≠ b)
    (hact : ∀ g, act3 (rv (unitOf (hat m p a b) a b) col 1 i) g = act2 (rv (unitOf (hat m p a b) a b) col 1 i)) :
    MidDoes m p a b i (act2 (rv (unitOf (hat m p a b) a b) col 1 i)) (rule3At p col i) 1 := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have h1 : (Revised.viewIn p a b col i).n = (numV n m).n := by
    rw [rv_one]; exact rv_same (h.world hp htw) (Or.inl rfl) (numV_n hn hm) i
  unfold MidDoes rule3At
  rw [rule3_circle h.diam h.onC ha hb, chart_view h hp htw, hact]
  refine ⟨fun e => by rw [e]; rfl, fun u e hu => ?_, fun e h0 => ?_⟩
  · rw [e, InnerPoint.refl_one]
    have h2 : perform3 (Revised.viewIn p a b col i) (p a) (p b) (p i) ((allOthers p col i).image Prod.fst) (.go u) =
        !₂[midX (p a) (p b) + radius (p a) (p b) * (bend (warp (numV n m)) u).1,
          p a 1 + radius (p a) (p b) * (bend (warp (numV n m)) u).2] := by
      rw [← warp_num h1]; rfl
    unfold cp
    rw [h2, unit_put h.diam.radius_pos.ne']
    exact (low_warp hm hu).2
  · rw [e]
    have h2 : (unitOf p a b i).1 ≠ 0 := fun h3 => h0 (by
      rw [← side_zero, unit_hat h.diam]
      show side (bend _ (unitOf p a b i)) = 0
      rw [side_bend hm (ring_low h ha hb), side_zero.2 h3])
    exact slid_of_sh hm h ha hb h2 (slide_sh h hp ha hb h2)

theorem flip_inj (hp : Function.Injective p) : Function.Injective fun j => Program.flip (-1) (p j) := fun x y hxy =>
  hp (by
    have := congrArg (Program.flip (-1)) hxy
    simpa only [flip_flip (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)] using this)

theorem hat_mirror (hm : 0 < m) (h : Ring p a b) (j : Fin n) :
    unitOf (hat m (fun j => Program.flip (-1) (p j)) b a) b a j = refl (-1) (unitOf (hat m p a b) a b j) := by
  rw [hat_flip h.diam]
  exact InnerPoint.unitOf_mirror (hat_ring hm h).diam j

/-- **The destination of a robot between the ends**, for both signs. -/
theorem mid3_dest (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (hs : s = 1 ∨ s = -1)
    (ha : i ≠ a) (hb : i ≠ b)
    (hact : ∀ g, act3 (rv (unitOf (hat m p a b) a b) col s i) g = act2 (rv (unitOf (hat m p a b) a b) col s i)) :
    MidDoes m p a b i (act2 (rv (unitOf (hat m p a b) a b) col s i)) (Revised.destOf revisedThree col s p i) s := by
  rw [dest3_eq h.circle hp]
  rcases hs with rfl | rfl
  · simp only [InnerPoint.flip_one]
    exact mid3_one h hp htw ha hb hact
  · have hm : 0 < m := (col a).pos
    have hv : rv (unitOf (hat m p a b) a b) col (-1) i =
        rv (unitOf (hat m (fun j => Program.flip (-1) (p j)) b a) b a) col 1 i := by
      rw [TwoGrid.rv_mirror (hat_ring hm h).diam, hat_flip h.diam]
    rw [hv] at hact ⊢
    obtain ⟨h1, h2, h3⟩ := mid3_one (TwoGrid.ring_mirror h) (flip_inj hp) htw hb ha hact
    have hc : ∀ x : P, cp (numV n m) (p a) (p b) (Program.flip (-1) x) =
        refl (-1) (cp (numV n m) (Program.flip (-1) (p b)) (Program.flip (-1) (p a)) x) := fun x => by
      have := cp_flip (numV n m) (a := Program.flip (-1) (p a)) (b := Program.flip (-1) (p b))
        (by simpa [Program.flip] using h.diam.level) x
      simpa only [flip_flip (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)] using this
    refine ⟨fun e => by rw [h1 e]; exact flip_flip (Or.inr rfl) _, fun u e hu => ?_, fun e h0 => ?_⟩
    · rw [hc, h2 u e hu, InnerPoint.refl_one]
    · rw [hc]
      have h4 := h3 e (by rw [hat_mirror hm h]; simpa [InnerPoint.refl] using h0)
      rw [show unitOf (hat m (fun j => Program.flip (-1) (p j)) b a) b a =
        fun j => refl (-1) (unitOf (hat m p a b) a b j) from funext (hat_mirror hm h)] at h4
      exact slid_mirror h4

/-- An end does what `endDest3` says. -/
theorem rule3_end (H : Diam p a b) :
    rule3At p col a = endDest3 (p a) (p b) (p a) (allOthers p col a) ((allOthers p col a).image Prod.fst) (-1) ∧
      rule3At p col b = endDest3 (p a) (p b) (p b) (allOthers p col b) ((allOthers p col b).image Prod.fst) 1 := by
  unfold rule3At
  constructor
  · have hlt : ∀ l, l ≠ a → p a 0 < p l 0 := fun l hl => by
      by_cases h : l = b
      · rw [h]; exact H.left
      · exact (H.between hl h).1
    have hB : p b ∈ (allOthers p col a).image Prod.fst := InnerPoint.mem_pos.2 ⟨b, H.ne.symm, rfl⟩
    have hL : LeftTerm (p a) ((allOthers p col a).image Prod.fst) := by
      intro x hx; obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx; exact Or.inl (hlt l hl)
    have hE : rightEnd ((allOthers p col a).image Prod.fst) = p b := by
      refine InnerPoint.rightEnd_eq hB fun x hx hne => ?_
      obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx
      exact (H.between hl fun e => hne (by rw [e])).2
    rw [rule3_hold (Or.inl hL) ⟨fun x hx => ?_, p b, hB, H.level.symm⟩, ite_eq_left hL, hE]
    obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx; exact (hlt l hl).ne'
  · have hlt : ∀ l, l ≠ b → p l 0 < p b 0 := fun l hl => by
      by_cases h : l = a
      · rw [h]; exact H.left
      · exact (H.between h hl).2
    have hA : p a ∈ (allOthers p col b).image Prod.fst := InnerPoint.mem_pos.2 ⟨a, H.ne, rfl⟩
    have hR : RightTerm (p b) ((allOthers p col b).image Prod.fst) := by
      intro x hx; obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx; exact Or.inl (hlt l hl)
    have hL : ¬ LeftTerm (p b) ((allOthers p col b).image Prod.fst) := fun h => by
      rcases h _ hA with h | h <;> linarith [H.left, h, (h : _)]
    have hE : leftEnd ((allOthers p col b).image Prod.fst) = p a := by
      refine InnerPoint.leftEnd_eq hA fun x hx hne => ?_
      obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx
      exact (H.between (fun e => hne (by rw [e])) hl).1
    rw [rule3_hold (Or.inr hR) ⟨fun x hx => ?_, p a, hA, H.level⟩, ite_eq_right hL, hE]
    obtain ⟨l, hl, rfl⟩ := InnerPoint.mem_pos.1 hx; exact (hlt l hl).ne

theorem end3_one (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (h2 : TwoColours col)
    (he : e = 1 ∨ e = -1) :
    EndDoes (numV n m) (unitOf (hat m p a b) a b) a b e (p (endI a b e)) (rule3At p col (endI a b e))
      (cp (numV n m) (p a) (p b) (rule3At p col (endI a b e))) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hR := numV_n hn hm
  have H := hat_world (m := m) h hp htw
  have hr := h.diam.radius_pos.ne'
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hv : ∀ E, chart (Revised.viewAt (p a) (p b) (p E) (allOthers p col E)) =
      rv (unitOf (hat m p a b) a b) col 1 E := fun E => by rw [Revised.viewAt_all, chart_view h hp htw]
  have hnum : ∀ E, (Revised.viewAt (p a) (p b) (p E) (allOthers p col E)).n = (numV n m).n := fun E => by
    rw [Revised.viewAt_all, rv_one]; exact rv_same (h.world hp htw) h1 hR E
  -- the test of the rule
  have hL : ∀ E : Fin n, (E = a ∨ E = b) → (Leaves3 (p a) (p b) (p E) (allOthers p col E)
      ((allOthers p col E).image Prod.fst) e ↔
        ∃ j, j ≠ a ∧ j ≠ b ∧ unitOf (hat m p a b) a b j = heirPt (numV n m) e) := by
    intro E hE
    unfold Leaves3
    rw [← chart_k, hv, heirPt_num (rv_same (col := col) H h1 hR E)]
    constructor
    · rintro ⟨-, -, -, o, ho, h3⟩
      obtain ⟨j, -, h4, h5, rfl⟩ := (rv_others H h1).1 ho
      exact ⟨j, h4, h5, by rw [← h3]; exact (InnerPoint.refl_one _).symm⟩
    · rintro ⟨j, h4, h5, h3⟩
      refine ⟨h.diam.level, fun x hx hxa hxb => ?_, rv_k H h2 1 E, _, (rv_others H h1).2
        ⟨j, by rcases hE with rfl | rfl <;> assumption, h4, h5, rfl⟩, by rw [← h3]; exact InnerPoint.refl_one _⟩
      obtain ⟨k, -, rfl⟩ := InnerPoint.mem_pos.1 hx
      exact ⟨(h.diam.below k (fun e => hxa (by rw [e])) fun e => hxb (by rw [e])).1,
        onCirc_of_onC h.diam (h.onC k)⟩
  -- the free grid point
  have hF : ∀ E : Fin n, 1 ≤ freeIdx (rv (unitOf (hat m p a b) a b) col 1 E) e ∧
      freeIdx (rv (unitOf (hat m p a b) a b) col 1 E) e ≤ n := by
    intro E
    obtain ⟨f, h3, h4, h5⟩ := exists_free_grid H hR e
    have h6 : 1 ≤ f ∧ ∀ o ∈ (rv (unitOf (hat m p a b) a b) col 1 E).others,
        o.1 ≠ (rv (unitOf (hat m p a b) a b) col 1 E).grid e f := by
      refine ⟨h3, fun o ho => ?_⟩
      obtain ⟨j, -, h7, h8, rfl⟩ := (rv_others H h1).1 ho
      rw [grid_num (rv_same H h1 hR E)]
      simp only [InnerPoint.refl_one]
      exact h5 j h7 h8
    have h7 : ∃ i : ℕ, 1 ≤ i ∧ ∀ o ∈ (rv (unitOf (hat m p a b) a b) col 1 E).others,
        o.1 ≠ (rv (unitOf (hat m p a b) a b) col 1 E).grid e i := ⟨f, h6⟩
    unfold freeIdx
    rw [dite_eq_left h7]
    exact ⟨(Nat.find_spec h7).1, (Nat.find_min' h7 h6).trans h4⟩
  have key : ∀ E : Fin n, (E = a ∨ E = b) → rule3At p col E =
      endDest3 (p a) (p b) (p E) (allOthers p col E) ((allOthers p col E).image Prod.fst) e →
      EndDoes (numV n m) (unitOf (hat m p a b) a b) a b e (p E) (rule3At p col E)
        (cp (numV n m) (p a) (p b) (rule3At p col E)) := by
    intro E hE hE'
    rw [hE']
    unfold endDest3
    constructor
    · intro h3
      rw [ite_eq_left ((hL E hE).2 h3), hv]
      refine ⟨_, (hF E).1, (hF E).2, ?_⟩
      rw [grid_num (rv_same H h1 hR E)]
      set f := freeIdx (rv (unitOf (hat m p a b) a b) col 1 E) e
      have hT := target_grid (E := numV n m) hm he (hF E).1 ((hF E).2.trans (I_gt hn hm).le)
      have h4 := (ThreeDistinct.go_spec (D := Revised.viewAt (p a) (p b) (p E) (allOthers p col E)) hm (z := p E)
        ((allOthers p col E).image Prod.fst) h.diam.left hT).2.2.2
      rwa [cp_num (hnum E)] at h4
    · intro h3; rw [ite_eq_right (mt (hL E hE).1 h3)]
  rcases he with rfl | rfl
  · rw [endI_one]; exact key b (Or.inr rfl) (rule3_end h.diam).2
  · rw [endI_neg]; exact key a (Or.inl rfl) (rule3_end h.diam).1

/-- **The destination of an end**, for both signs. -/
theorem end3_dest (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (h2 : TwoColours col)
    (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1) :
    EndDoes (numV n m) (unitOf (hat m p a b) a b) a b e (p (endI a b e))
      (Revised.destOf revisedThree col s p (endI a b e))
      (cp (numV n m) (p a) (p b) (Revised.destOf revisedThree col s p (endI a b e))) := by
  rw [dest3_eq h.circle hp]
  rcases hs with rfl | rfl
  · simp only [InnerPoint.flip_one]; exact end3_one h hp htw h2 he
  · have hE : endI b a (-e) = endI a b e := by
      rcases he with rfl | rfl
      · rw [endI_neg, endI_one]
      · rw [neg_neg, endI_neg, endI_one]
    have h3 := end3_one (TwoGrid.ring_mirror h) (flip_inj hp) htw h2 (e := -e) (by
      rcases he with rfl | rfl <;> norm_num)
    rw [hE] at h3
    have hiff : (∃ j, j ≠ b ∧ j ≠ a ∧ unitOf (hat m (fun j => Program.flip (-1) (p j)) b a) b a j =
        heirPt (numV n m) (-e)) ↔
        ∃ j, j ≠ a ∧ j ≠ b ∧ unitOf (hat m p a b) a b j = heirPt (numV n m) e := by
      refine exists_congr fun j => ?_
      rw [hat_mirror (col a).pos h, ← neg_one_mul e, ← refl_heirPt]
      exact ⟨fun h => ⟨h.2.1, h.1, InnerPoint.refl_inj (Or.inr rfl) h.2.2⟩,
        fun h => ⟨h.2.1, h.1, by rw [h.2.2]⟩⟩
    unfold EndDoes at h3 ⊢
    rw [hiff] at h3
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · obtain ⟨f, h5, h6, h7⟩ := h3.1 h4
      refine ⟨f, h5, h6, ?_⟩
      have := cp_flip (numV n m) (a := Program.flip (-1) (p a)) (b := Program.flip (-1) (p b))
        (by simpa [Program.flip] using h.diam.level) (rule3At (fun j => Program.flip (-1) (p j)) col (endI a b e))
      simp only [flip_flip (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)] at this
      rw [this, h7, refl_grid]; congr 1; ring
    · rw [h3.2 h4]; exact flip_flip (Or.inr rfl) _

end Dest3

/-! ## Back from the chart to the plane -/

section Back

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i : Fin n} {D : View m}
  {σ : Set (Fin n)} {s : Fin n → ℝ} {e : ℝ}

theorem low_refl {u : ℝ × ℝ} (hs : e = 1 ∨ e = -1) (h : Low u) : Low (refl e u) := by
  rcases hs with rfl | rfl
  · rwa [InnerPoint.refl_one]
  · exact ⟨TwoGrid.onC_mirror h.1, h.2⟩

/-- The heights in the plane from the heights in the chart. -/
theorem height_of_bend (hm : 0 < m) {z z' : ℝ × ℝ} (h : Low z) (h' : Low z')
    (hlt : (bend (unwarp D) z).2 < (bend (unwarp D) z').2) : z.2 < z'.2 := by
  obtain ⟨e, θ, he, h0, h1, rfl⟩ := onC_polar h.1 h.2
  obtain ⟨e', θ', he', h0', h1', rfl⟩ := onC_polar h'.1 h'.2
  have hp := Real.pi_pos
  rw [bend_polar (unwarp_half hm) he h0 h1, bend_polar (unwarp_half hm) he' h0' h1'] at hlt
  simp only [polar, one_mul, neg_lt_neg_iff] at hlt ⊢
  obtain ⟨-, k1, -⟩ := unwarp_bounds (D := D) hm h0' h1'
  obtain ⟨k2, -, -⟩ := unwarp_bounds (D := D) hm h0 h1
  have h2 : θ' < θ := by
    by_contra h3
    have h4 : unwarp D θ ≤ unwarp D θ' := by
      rcases (not_lt.1 h3).lt_or_eq with h | h
      · exact (unwarp_lt hm h).le
      · rw [h]
    exact absurd (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) k1 h4) (not_le.2 hlt)
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h1 h2

/-- **A place that is low in the chart is low in the plane.** -/
theorem low_of_cp (hm : 0 < m) {A B y : P} (hAB : A 0 < B 0) (hr : radius A B ≠ 0) (h : Low (cp D A B y)) :
    Low (Program.unit A B y) := by
  obtain ⟨h1, h2⟩ := low_warp (D := D) hm h
  have h3 : cp D A B !₂[midX A B + radius A B * (bend (warp D) (cp D A B y)).1,
      A 1 + radius A B * (bend (warp D) (cp D A B y)).2] = cp D A B y := by
    show bend (unwarp D) (Program.unit A B _) = _
    rw [unit_put hr, h2]
  have h4 := cp_inj hm hAB h3
  rw [← h4, unit_put hr]
  exact h1

/-- The next configuration in the chart, if the ends do not move. -/
theorem unit_hat_next (H' : Diam q a b) (ha : q a = p a) (hb : q b = p b) (i : Fin n) :
    unitOf (hat m q a b) a b i = cp (numV n m) (p a) (p b) (q i) := by rw [unit_hat H', ha, hb]

/-- Without a robot on a heir place the ends stay. -/
theorem ends_stay (htw : Twice col) (h2 : TwoColours col) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hN : NoH (numV n m) (unitOf (hat m p a b) a b) a b)
    (hq : q = revStep3 n m col σ s p) : q a = p a ∧ q b = p b := by
  have hend : ∀ e : ℝ, (e = 1 ∨ e = -1) → q (endI a b e) = p (endI a b e) := fun e he => by
    by_cases hi : endI a b e ∈ σ
    · have hin : q (endI a b e) = Revised.destOf revisedThree col (s (endI a b e)) p (endI a b e) := by
        rw [hq]; exact ite_eq_left hi
      rw [hin]
      exact (end3_dest h hp htw h2 (hs _) he).2 fun ⟨j, h3, h4, h5⟩ => hN j h3 h4 e he h5
    · rw [hq]; exact ite_eq_right hi
  exact ⟨by have := hend (-1) (Or.inr rfl); rwa [endI_neg] at this,
    by have := hend 1 (Or.inl rfl); rwa [endI_one] at this⟩

end Back

/-! ## Stage 3 -/

section Stage3

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b : Fin n}
  {σ : Set (Fin n)} {s : Fin n → ℝ}

/-- What a round of stage 3 does to robot `i`, for the configurations `p`, `q` of the chart (as
`TwoGrid.PackDoes`, with the bounded shift). -/
def PackDoes3 (σ : Set (Fin n)) (p q : Config n) (a b i : Fin n) (m : ℕ) : Prop :=
      (unitOf q a b i = unitOf p a b i ∧ (i ∈ σ → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        (halfOf p a b i = e ∨ halfOf p a b i = 0) ∧
          StageGrid.Blk (body a b) (halfOf p a b) (heightOf p a b) (gh n m) e i)) ∨
      (i ∈ σ ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (halfOf p a b i = e ∨ halfOf p a b i = 0) ∧
        ¬ StageGrid.Blk (body a b) (halfOf p a b) (heightOf p a b) (gh n m) e i ∧
        unitOf q a b i =
          (numV n m).grid e (Rk (body a b) (halfOf p a b) (heightOf p a b) e i)) ∨
      (i ∈ σ ∧ (∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (halfOf p a b i = e ∨ halfOf p a b i = 0) ∧
          StageGrid.Blk (body a b) (halfOf p a b) (heightOf p a b) (gh n m) e i) ∧
        (numV n m).Arc (unitOf p a b i) ∧ (numV n m).code (unitOf p a b i) ≠ 0 ∧
        Slid (numV n m) (unitOf p a b) a b i (unitOf q a b i))

/-- **One round of the third revision on the semicircle, when the grid test fails and nobody is on a heir
place.** -/
theorem pack_round3 (htw : Twice col) (h2 : TwoColours col) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hN : NoH (numV n m) (unitOf (hat m p a b) a b) a b)
    (hG : ¬ Grid3 col p) (hq : q = revStep3 n m col σ s p) :
    Ring q a b ∧ q a = p a ∧ q b = p b ∧
      ∀ i, i ≠ a → i ≠ b → PackDoes3 σ (hat m p a b) (hat m q a b) a b i m := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hR := numV_n hn hm
  have H := hat_world (m := m) h hp htw
  rw [grid3_iff h hp htw] at hG
  have hin : ∀ i, i ∈ σ → q i = Revised.destOf revisedThree col (s i) p i := fun i hi => by
    rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  obtain ⟨hqa, hqb⟩ := ends_stay htw h2 hs hp h hN hq
  set w := unitOf (hat m p a b) a b with hw
  have hstay : ∀ j, q j = p j → cp (numV n m) (p a) (p b) (q j) = w j := fun j e => by
    rw [hw, unit_hat h.diam, e]
  have hact : ∀ i, i ≠ a → i ≠ b → act2 (rv w col (s i) i) =
      if (rv w col (s i) i).pack = .stay ∧ (numV n m).Arc (w i) ∧
        (numV n m).code (w i) ≠ 0 then .project
      else (rv w col (s i) i).pack := fun i ha hb => by
    have h3 : (rv w col (s i) i).Arc (rv w col (s i) i).me ↔
        (numV n m).Arc (w i) := rv_arc H (hs i) hR i
    have h4 : (rv w col (s i) i).code (rv w col (s i) i).me =
        (numV n m).code (w i) := by
      rw [code_num (rv_same H (hs i) hR i)]; exact code_refl (hs i) _
    unfold act2
    rw [ite_eq_right (not_le.2 (rv_k H h2 (s i) i)),
      ite_eq_right (fun h' => (heirIn_iff H (hs i) hR ha hb).1 h' hN),
      ite_eq_left (mt (gridOK_iff H (hs i) hR ha hb).1 hG)]
    simp only [h3, h4]
  -- in terms of the places in the chart
  have key : ∀ i, i ≠ a → i ≠ b →
      (cp (numV n m) (p a) (p b) (q i) = w i ∧ (i ∈ σ → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        (side (w i) = e ∨ side (w i) = 0) ∧
          StageGrid.Blk (body a b) (halfOf (hat m p a b) a b) (heightOf (hat m p a b) a b) (gh n m) e i)) ∨
      (i ∈ σ ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (side (w i) = e ∨ side (w i) = 0) ∧
        ¬ StageGrid.Blk (body a b) (halfOf (hat m p a b) a b) (heightOf (hat m p a b) a b) (gh n m) e i ∧
        cp (numV n m) (p a) (p b) (q i) =
          (numV n m).grid e (Rk (body a b) (halfOf (hat m p a b) a b) (heightOf (hat m p a b) a b) e i)) ∨
      (i ∈ σ ∧ (∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (side (w i) = e ∨ side (w i) = 0) ∧
          StageGrid.Blk (body a b) (halfOf (hat m p a b) a b) (heightOf (hat m p a b) a b) (gh n m) e i) ∧
        (numV n m).Arc (w i) ∧ (numV n m).code (w i) ≠ 0 ∧
        Slid (numV n m) w a b i (cp (numV n m) (p a) (p b) (q i))) := fun i ha hb => by
    have hd := mid3_dest (m := m) h hp htw (hs i) ha hb fun g => act3_eq g
      (Or.inr (Or.inl (mt (gridOK_iff H (hs i) hR ha hb).1 hG)))
    by_cases hA : i ∈ σ
    · rw [← hin i hA] at hd
      unfold MidDoes at hd
      rw [← hw, hact i ha hb] at hd
      obtain ⟨e, he, h3, h4 | h4⟩ := pack_rv H (hs i) hR ha hb
      · by_cases h5 : (numV n m).Arc (w i) ∧ (numV n m).code (w i) ≠ 0
        · rw [ite_eq_left ⟨h4.2, h5⟩] at hd
          exact Or.inr (Or.inr ⟨hA, ⟨e, he, h3, h4.1⟩, h5.1, h5.2,
            hd.2.2 rfl (code_spec (Nat.pos_of_ne_zero h5.2)).1⟩)
        · rw [ite_eq_right (fun h' => h5 h'.2)] at hd
          exact Or.inl ⟨hstay i (hd.1 h4.2), fun _ => ⟨e, he, h3, h4.1⟩⟩
      · rw [ite_eq_right (fun h' => by rw [h4.2] at h'; cases h'.1)] at hd
        refine Or.inr (Or.inl ⟨hA, e, he, h3, h4.1, ?_⟩)
        have hlow : Low ((numV n m).grid e
            (Rk (body a b) (halfOf (hat m p a b) a b) (heightOf (hat m p a b) a b) e i)) := by
          refine ⟨grid_onC he _, ?_⟩
          have h6 := (rk_le (S := halfOf (hat m p a b) a b) (y := heightOf (hat m p a b) a b)
            (mem_body.2 ⟨ha, hb⟩) e).trans_lt (I_gt hn hm)
          have := grid_lt (D := numV n m) hm e e (Nat.succ_pos _) h6.le
          rwa [grid_top] at this
        rw [hd.2.1 _ h4.2 (low_refl (hs i) hlow), InnerPoint.refl_refl (hs i)]; rfl
    · exact Or.inl ⟨hstay i (hout i hA), fun h => absurd h hA⟩
  have hring : Ring q a b := by
    refine ring_next h hqa hqb fun j h3 h4 => low_of_cp (D := numV n m) hm h.diam.left h.diam.radius_pos.ne' ?_
    rcases key j h3 h4 with h5 | ⟨-, e, he, -, -, h5⟩ | h5
    · rw [h5.1]; exact ⟨H.onC j, H.below j h3 h4⟩
    · rw [h5]
      refine ⟨grid_onC he _, ?_⟩
      have h6 := (rk_le (S := halfOf (hat m p a b) a b) (y := heightOf (hat m p a b) a b)
        (mem_body.2 ⟨h3, h4⟩) e).trans_lt (I_gt hn hm)
      have := grid_lt (D := numV n m) hm e e (Nat.succ_pos _) h6.le
      rwa [grid_top] at this
    · exact h5.2.2.2.2.low
  refine ⟨hring, hqa, hqb, fun i ha hb => ?_⟩
  unfold PackDoes3
  rw [unit_hat_next hring.diam hqa hqb]
  exact key i ha hb

/-- **What a round of stage 3 keeps and what it improves**, in the chart. -/
theorem pack_next3 (htw : Twice col) (h2 : TwoColours col) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hN : NoH (numV n m) (unitOf (hat m p a b) a b) a b)
    (hG : ¬ Grid3 col p) (hq : q = revStep3 n m col σ s p) :
    Ring q a b ∧ NoH (numV n m) (unitOf (hat m q a b) a b) a b ∧
      (Sil (numV n m) (unitOf (hat m p a b) a b) a b → Sil (numV n m) (unitOf (hat m q a b) a b) a b) ∧
      late (body a b) (gh n m) (halfOf (hat m q a b) a b) (heightOf (hat m q a b) a b) ≤
        late (body a b) (gh n m) (halfOf (hat m p a b) a b) (heightOf (hat m p a b) a b) ∧
      stale (numV n m) (unitOf (hat m q a b) a b) a b ≤ stale (numV n m) (unitOf (hat m p a b) a b) a b ∧
      (PStep (body a b) (gh n m) σ (halfOf (hat m p a b) a b) (heightOf (hat m p a b) a b)
          (halfOf (hat m q a b) a b) (heightOf (hat m q a b) a b) ∨
        stale (numV n m) (unitOf (hat m q a b) a b) a b < stale (numV n m) (unitOf (hat m p a b) a b) a b) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hR := numV_n hn hm
  have H := hat_world (m := m) h hp htw
  obtain ⟨hr, -, -, key⟩ := pack_round3 htw h2 hs hp h hN hG hq
  generalize hat m p a b = p' at *
  generalize hat m q a b = q' at *
  set R := numV n m with hRd
  have hrk : ∀ i, i ≠ a → i ≠ b → ∀ e, 1 ≤ Rk (body a b) (halfOf p' a b) (heightOf p' a b) e i ∧
      Rk (body a b) (halfOf p' a b) (heightOf p' a b) e i < R.I := fun i h3 h4 e =>
    ⟨Nat.succ_pos _, (rk_le (mem_body.2 ⟨h3, h4⟩) e).trans_lt (I_gt hn hm)⟩
  -- after the round nobody shows a new code
  have hcode : ∀ i, i ≠ a → i ≠ b → R.Arc (unitOf q' a b i) → R.code (unitOf q' a b i) ≠ 0 →
      unitOf q' a b i = unitOf p' a b i := by
    intro i h3 h4 h5 h6
    rcases key i h3 h4 with h7 | ⟨-, e, he, -, -, h7⟩ | h7
    · exact h7.1
    · rw [h7] at h5
      obtain ⟨h8, h9⟩ := hrk i h3 h4 e
      exact absurd h5 (code_of_idx (by rw [idx_grid e h8 h9]; exact h8)).1
    · exact absurd h7.2.2.2.2.code h6
  have hsub : ((body a b).filter fun i => R.Arc (unitOf q' a b i) ∧ R.code (unitOf q' a b i) ≠ 0) ⊆
      (body a b).filter fun i => R.Arc (unitOf p' a b i) ∧ R.code (unitOf p' a b i) ≠ 0 := by
    intro i hi
    obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 hi
    have h6 := hcode i (mem_body.1 h3).1 (mem_body.1 h3).2 h4 h5
    rw [h6] at h4 h5
    exact Finset.mem_filter.2 ⟨h3, h4, h5⟩
  -- the round without its shifts
  let X : Fin n → Prop := fun i => R.Arc (unitOf p' a b i) ∧ Slid R (unitOf p' a b) a b i (unitOf q' a b i) ∧
    R.code (unitOf p' a b i) ≠ 0 ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      (halfOf p' a b i = e ∨ halfOf p' a b i = 0) ∧
      StageGrid.Blk (body a b) (halfOf p' a b) (heightOf p' a b) (gh n m) e i
  let S1 : Fin n → ℝ := fun i => if X i then halfOf p' a b i else halfOf q' a b i
  let y1 : Fin n → ℝ := fun i => if X i then heightOf p' a b i else heightOf q' a b i
  have hst : PStep (body a b) (gh n m) σ (halfOf p' a b) (heightOf p' a b) S1 y1 := by
    intro i hi
    obtain ⟨h3, h4⟩ := mem_body.1 hi
    by_cases hX : X i
    · refine Or.inl ⟨ite_eq_left hX, ite_eq_left hX, fun _ => hX.2.2.2⟩
    · have e1 : S1 i = halfOf q' a b i := ite_eq_right hX
      have e2 : y1 i = heightOf q' a b i := ite_eq_right hX
      rw [e1, e2]
      rcases key i h3 h4 with h5 | ⟨hA, e, he, h5, h6, h7⟩ | h5
      · exact Or.inl ⟨congrArg side h5.1, congrArg Prod.snd h5.1, h5.2⟩
      · exact Or.inr ⟨hA, e, he, h5, h6, (congrArg side h7).trans (side_grid he (hrk i h3 h4 e).2),
          by show (unitOf q' a b i).2 = _; rw [h7]; rfl⟩
      · exact absurd ⟨h5.2.2.1, h5.2.2.2.2, h5.2.2.2.1, h5.2.1⟩ hX
  have hgm : ∀ r r', r < r' → r' ≤ n → gh n m r' < gh n m r := fun r r' h3 h4 =>
    grid_lt hm 1 1 h3 (h4.trans (I_gt hn hm).le)
  have hlow : ∀ i ∈ body a b, X i → ∀ r ≤ n, heightOf p' a b i < gh n m r :=
    fun i hi hX r hr => arc_below hR hn hm hX.1 hr
  have hlate : ∀ i ∈ body a b, AtT (body a b) (halfOf p' a b) (heightOf p' a b) (gh n m) i →
      AtT (body a b) (halfOf q' a b) (heightOf q' a b) (gh n m) i := by
    intro i hi h3
    obtain ⟨hia, hib⟩ := mem_body.1 hi
    have h4 := atT_keep hgm (semi_of H) hst hi h3
    have hr0 := rk_le (S := halfOf p' a b) (y := heightOf p' a b) hi (halfOf p' a b i)
    have hX : ¬ X i := fun hX => by
      have h5 := hlow i hi hX _ hr0
      rw [← h3.2] at h5; exact lt_irrefl _ h5
    have e1 : S1 i = halfOf q' a b i := ite_eq_right hX
    have e2 : y1 i = heightOf q' a b i := ite_eq_right hX
    -- a robot at its grid point does not move
    have hsame : halfOf q' a b i = halfOf p' a b i ∧ heightOf q' a b i = heightOf p' a b i := by
      rcases key i hia hib with h5 | ⟨-, e, he, h5, -, h7⟩ | h5
      · exact ⟨congrArg side h5.1, congrArg Prod.snd h5.1⟩
      · have h8 : halfOf p' a b i = e := h5.resolve_right fun h0 => by
          have := h3.1; rw [h0] at this; norm_num at this
        refine ⟨((congrArg side h7).trans (side_grid he (hrk i hia hib e).2)).trans h8.symm, ?_⟩
        have h9 := h3.2
        rw [h8] at h9
        rw [h9]; show (unitOf q' a b i).2 = _; rw [h7]; rfl
      · exact absurd ⟨h5.2.2.1, h5.2.2.2.2, h5.2.2.2.1, h5.2.1⟩ hX
    unfold AtT at h4 ⊢
    rw [e1, e2] at h4
    refine ⟨h4.1, h4.2.trans ?_⟩
    congr 1
    unfold Rk
    congr 2
    refine Finset.filter_congr fun k hk => ?_
    by_cases hk' : X k
    · have h7 := hlow k hk hk' _ hr0
      rw [← h3.2] at h7
      have e3 : y1 k = heightOf p' a b k := ite_eq_left hk'
      have e4 : S1 k = halfOf p' a b k := ite_eq_left hk'
      have e5 : halfOf q' a b k = halfOf p' a b k := hk'.2.1.half
      rw [e2, e3, e4, e5, hsame.1, hsame.2]
      refine ⟨fun h => absurd h.2 (lt_asymm h7), fun h => absurd h.2 (lt_asymm ?_)⟩
      exact hk'.2.1.pass i hia hib h.1.symm h7
    · have e3 : y1 k = heightOf q' a b k := ite_eq_right hk'
      have e4 : S1 k = halfOf q' a b k := ite_eq_right hk'
      rw [e2, e3, e4]
  refine ⟨hr, fun j h3 h4 e he h5 => ?_, fun h3 j h4 h5 h6 => ?_, Finset.card_le_card fun i hi => ?_,
    Finset.card_le_card hsub, ?_⟩
  · rcases key j h3 h4 with h7 | ⟨-, e', he', -, -, h7⟩ | h7
    · exact hN j h3 h4 e he (h7.1.symm.trans h5)
    · have := grid_below_heir (D := R) hm e' e (hrk j h3 h4 e').1 (hrk j h3 h4 e').2.le
      rw [← h7, h5] at this; exact lt_irrefl _ this
    · exact h7.2.2.2.2.heir e he h5
  · by_contra h7
    have h8 := hcode j h4 h5 h6 h7
    rw [h8] at h6 h7
    exact h7 (h3 j h4 h5 h6)
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨h3, fun h5 => h4 (hlate i h3 h5)⟩
  · by_cases hX : ∃ i ∈ body a b, X i
    · obtain ⟨i, hi, hX⟩ := hX
      refine Or.inr (Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
        ⟨i, Finset.mem_filter.2 ⟨hi, hX.1, hX.2.2.1⟩, fun h => ?_⟩))
      exact (Finset.mem_filter.1 h).2.2 hX.2.1.code
    · left
      intro i hi
      have hX' : ¬ X i := fun h => hX ⟨i, hi, h⟩
      have := hst i hi
      rwa [show S1 i = halfOf q' a b i from ite_eq_right hX',
        show y1 i = heightOf q' a b i from ite_eq_right hX'] at this

variable {τ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t T : ℕ}

/-- **From the semicircle to the grid points, nobody on a heir place**: two epochs per robot. -/
theorem to_grid_run3 (hr : Run revStep3 col τ c) (h2 : TwoColours col) (h : Ring (c t) a b)
    (hN : NoH (numV n m) (unitOf (hat m (c t) a b) a b) a b) (hT : EpochsBetween τ (2 * n) t T) :
    ∃ u, t ≤ u ∧ u ≤ T ∧ Ring (c u) a b ∧ NoH (numV n m) (unitOf (hat m (c u) a b) a b) a b ∧
      (Sil (numV n m) (unitOf (hat m (c t) a b) a b) a b → Sil (numV n m) (unitOf (hat m (c u) a b) a b) a b) ∧
      Grid3 col (c u) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hI := I_gt hn hm
  let I : ℕ → Prop := fun r => Ring (c r) a b ∧ NoH (numV n m) (unitOf (hat m (c r) a b) a b) a b ∧
    (Sil (numV n m) (unitOf (hat m (c t) a b) a b) a b → Sil (numV n m) (unitOf (hat m (c r) a b) a b) a b)
  let L : ℕ → ℕ := fun r => late (body a b) (gh n m) (halfOf (hat m (c r) a b) a b) (heightOf (hat m (c r) a b) a b)
  let Z : ℕ → ℕ := fun r => stale (numV n m) (unitOf (hat m (c r) a b) a b) a b
  have hstep : ∀ r, I r → ¬ Grid3 col (c r) → I (r + 1) ∧ L (r + 1) ≤ L r ∧ Z (r + 1) ≤ Z r ∧
      (PStep (body a b) (gh n m) (τ r) (halfOf (hat m (c r) a b) a b) (heightOf (hat m (c r) a b) a b)
        (halfOf (hat m (c (r + 1)) a b) a b) (heightOf (hat m (c (r + 1)) a b) a b) ∨ Z (r + 1) < Z r) := by
    rintro r ⟨h3, h4, h5⟩ hG
    obtain ⟨s, hs, e⟩ := hr.step r
    obtain ⟨h6, h7, h8, h9, h10, h11⟩ := pack_next3 hr.twice h2 hs (hr.inj r) h3 h4 hG e
    exact ⟨⟨h6, h7, fun h => h8 (h5 h)⟩, h9, h10, h11⟩
  have hmain := reach (I := I) (B := fun r => Grid3 col (c r)) (Φ := fun r => L r + Z r) (σ := τ)
    (fun r h3 h4 => (hstep r h3 h4).1) (fun s u hu hall => ?_) (2 * n) t T ⟨h, hN, fun h => h⟩ ?_ hT
  · obtain ⟨u, h3, h4, h5⟩ := hmain
    obtain ⟨u, ⟨h3, h4, h5⟩, hmin⟩ : ∃ u, (t ≤ u ∧ u ≤ T ∧ Grid3 col (c u)) ∧
        ∀ r, t ≤ r → r < u → ¬ Grid3 col (c r) := by
      have hex : ∃ u, t ≤ u ∧ u ≤ T ∧ Grid3 col (c u) := ⟨u, h3, h4, h5⟩
      refine ⟨Nat.find hex, Nat.find_spec hex, fun r h6 h7 h8 => Nat.find_min hex h7
        ⟨h6, h7.le.trans (Nat.find_spec hex).2.1, h8⟩⟩
    have hall : ∀ d, t + d ≤ u → I (t + d) := by
      intro d
      induction d with
      | zero => intro _; exact ⟨h, hN, fun h => h⟩
      | succ d ih => intro h6; exact (hstep _ (ih (by omega)) (hmin _ (by omega) (by omega))).1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨h6, h7, h8⟩ := hall d le_rfl
    exact ⟨_, h3, h4, h6, h7, h8, h5⟩
  · -- one epoch
    have hmono : ∀ x y, s ≤ x → x ≤ y → y ≤ u → L y ≤ L x ∧ Z y ≤ Z x := by
      intro x y h3 h4
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h4
      clear h4
      induction d with
      | zero => intro _; exact ⟨le_rfl, le_rfl⟩
      | succ d ih =>
        intro h5
        have h6 := hall (x + d) (by omega) (by omega)
        have h7 := hstep _ h6.1 h6.2
        have h8 := ih (by omega)
        exact ⟨h7.2.1.trans h8.1, h7.2.2.1.trans h8.2⟩
    have hend := hmono s u le_rfl hu.1 le_rfl
    by_cases hall' : ∀ r, s ≤ r → r < u → PStep (body a b) (gh n m) (τ r) (halfOf (hat m (c r) a b) a b)
        (heightOf (hat m (c r) a b) a b) (halfOf (hat m (c (r + 1)) a b) a b)
        (heightOf (hat m (c (r + 1)) a b) a b)
    · have h3 : L u < L s := by
        refine late_epoch (S := fun r => halfOf (hat m (c r) a b) a b)
          (y := fun r => heightOf (hat m (c r) a b) a b)
          (fun r r' h h' => grid_lt hm 1 1 h (h'.trans hI.le)) (fun r h => ?_) hu
          (fun r h1 h3 => semi_of (hat_world (hall r h1 h3).1.1 (hr.inj r) hr.twice)) hall' ?_
        · have := grid_lt (D := numV n m) hm 1 1 (h.trans_lt hI) le_rfl
          rwa [grid_bottom hm] at this
        · by_contra h
          have h1 := hall s le_rfl hu.1
          refine h1.2 ((grid3_hat h1.1.1 (hr.inj s) hr.twice).2
            (grid_of_atT (hat_ring hm h1.1.1) (hat_inj hm h1.1.1 (hr.inj s)) hr.twice fun i hi => ?_))
          by_contra h3
          exact h ⟨i, hi, h3⟩
      show L u + Z u < L s + Z s
      omega
    · push Not at hall'
      obtain ⟨r, h3, h4, h5⟩ := hall'
      have h6 := hall r h3 h4.le
      have h7 := (hstep r h6.1 h6.2).2.2.2.resolve_left h5
      have h8 := (hmono s r le_rfl h3 h4.le).2
      have h9 := (hmono (r + 1) u (by omega) h4 le_rfl).2
      show L u + Z u < L s + Z s
      omega
  · have h1 : body a b ⊂ Finset.univ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
      ⟨a, Finset.mem_univ _, fun h => (mem_body.1 h).1 rfl⟩
    have h3 := Finset.card_lt_card h1
    rw [Finset.card_univ, Fintype.card_fin] at h3
    have h4 : L t ≤ (body a b).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h5 : Z t ≤ (body a b).card := Finset.card_le_card (Finset.filter_subset _ _)
    show L t + Z t < 2 * n
    omega

end Stage3

/-! ## An end goes inside -/

section Leave

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i j : Fin n}
  {σ : Set (Fin n)} {s : Fin n → ℝ} {e : ℝ}

/-- The state after an end went inside, with one colour at the ends if `j` was the only heir and has the
colour of the other end. -/
def Left3 (m : ℕ) (p q : Config n) (col : Fin n → Fin m) (a b j : Fin n) (e : ℝ) : Prop :=
  Opened q ∧ ((∀ k, k ≠ j → k ≠ a → k ≠ b →
      (unitOf (hat m p a b) a b k).2 < (heirPt (numV n m) e).2) →
    col j = col (endI a b (-e)) → SameExt3 col q ∧ OneCircle q)

/-- **With a robot on a heir place, only the ends move**, and the end of this side goes inside. -/
theorem leave_round3 (htw : Twice col) (h2 : TwoColours col) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (he : e = 1 ∨ e = -1) (hja : j ≠ a) (hjb : j ≠ b)
    (hj : unitOf (hat m p a b) a b j = heirPt (numV n m) e) (hq : q = revStep3 n m col σ s p) :
    Left3 m p q col a b j e ∨ (endI a b e ∉ σ ∧ q = p) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hR := numV_n hn hm
  have HH := hat_world (m := m) h hp htw
  have H := h.world hp htw
  have hr := h.diam.radius_pos
  have hun : ∀ k, unitOf (hat m p a b) a b k = bend (unwarp (numV n m)) (unitOf p a b k) := unit_hat h.diam
  obtain ⟨br0, br1⟩ := brk_bounds hm
  have hpi := Real.pi_pos
  have hin : ∀ i, i ∈ σ → q i = Revised.destOf revisedThree col (s i) p i := fun i hi => by
    rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  have hmid : ∀ i, i ≠ a → i ≠ b → q i = p i := fun i ha hb => by
    by_cases hi : i ∈ σ
    · rw [hin i hi]
      have hI : HeirIn (rv (unitOf (hat m p a b) a b) col (s i) i) :=
        (heirIn_iff HH (hs i) hR ha hb).2 fun hN => hN j hja hjb e he hj
      refine (mid3_dest h hp htw (hs i) ha hb fun g => act3_eq g (Or.inl hI)).1 ?_
      unfold act2
      rw [ite_eq_right (not_le.2 (rv_k HH h2 (s i) i)), ite_eq_left hI]
    · exact hout i hi
  set W : Fin n → ℝ × ℝ := fun k => Program.unit (p a) (p b) (q k) with hW
  have hWs : ∀ k, q k = p k → W k = unitOf p a b k := fun k hk => by
    show Program.unit (p a) (p b) (q k) = _; rw [hk]; rfl
  -- the heir in the plane
  have hjP : unitOf p a b j = polar e (brk m) 1 := (heir_place hm h.diam he).1 hj
  set HP := polar e (brk m) 1 with hHP
  have hHlow : Low HP := polar_low he (by linarith) br1.le
  have hcos : 0 < e * HP.1 := by
    have h1 : 0 < Real.cos (brk m) := Real.cos_pos_of_mem_Ioo ⟨by linarith, br1⟩
    show 0 < e * (e * 1 * Real.cos (brk m))
    rcases he with rfl | rfl <;> linarith
  have hgrid : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → ∀ f : ℕ, 1 ≤ f → f ≤ n →
      Low ((numV n m).grid e' f) := fun e' he' f h3 h4 => by
    refine ⟨grid_onC he' f, ?_⟩
    have := grid_lt (D := numV n m) hm e' e' (Nat.lt_of_lt_of_le Nat.zero_lt_one h3)
      (h4.trans (I_gt hn hm).le)
    rwa [grid_top] at this
  have hends : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → q (endI a b e') = p (endI a b e') ∨
      ((∃ k, k ≠ a ∧ k ≠ b ∧ unitOf (hat m p a b) a b k = heirPt (numV n m) e') ∧
        Low (W (endI a b e')) ∧ (W (endI a b e')).2 < HP.2) := fun e' he' => by
    by_cases hi : endI a b e' ∈ σ
    · have h3 := end3_dest h hp htw h2 (hs (endI a b e')) he'
      rw [← hin _ hi] at h3
      by_cases h4 : ∃ k, k ≠ a ∧ k ≠ b ∧ unitOf (hat m p a b) a b k = heirPt (numV n m) e'
      · refine Or.inr ⟨h4, ?_⟩
        obtain ⟨f, h5, h6, h7⟩ := h3.1 h4
        have h8 : Low (W (endI a b e')) := low_of_cp (D := numV n m) hm h.diam.left hr.ne' (by
          rw [h7]; exact hgrid e' he' f h5 h6)
        refine ⟨h8, height_of_bend (D := numV n m) hm h8 hHlow ?_⟩
        rw [← hjP, ← hun, hj]
        show (cp (numV n m) (p a) (p b) (q (endI a b e'))).2 < _
        rw [h7]
        exact grid_below_heir hm e' e h5 (h6.trans (I_gt hn hm).le)
      · exact Or.inl (h3.2 h4)
    · exact Or.inl (hout _ hi)
  have hneg : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
  have hcase : ∀ k, k ≠ endI a b e → k ≠ endI a b (-e) → k ≠ a ∧ k ≠ b := fun k h3 h4 => by
    rcases he with rfl | rfl
    · rw [endI_one] at h3; rw [endI_neg] at h4; exact ⟨h4, h3⟩
    · rw [endI_neg] at h3; rw [neg_neg, endI_one] at h4; exact ⟨h3, h4⟩
  have hend0 : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → (unitOf p a b (endI a b e')).2 = 0 := fun e' he' => by
    rcases he' with rfl | rfl
    · rw [endI_one, H.right]; rfl
    · rw [endI_neg, H.left]; rfl
  -- every place is on the old semicircle
  have hall : ∀ k, OnC (W k) ∧ (W k).2 ≤ 0 := fun k => by
    have hst : q k = p k → OnC (W k) ∧ (W k).2 ≤ 0 := fun h3 => by
      rw [hWs k h3]
      refine ⟨h.onC k, ?_⟩
      by_cases h4 : k = a
      · rw [h4, H.left]; simp [endL]
      by_cases h5 : k = b
      · rw [h5, H.right]; simp [endR]
      · exact (H.below k h4 h5).le
    by_cases h3 : k = endI a b e
    · rw [h3] at hst ⊢
      rcases hends e he with h4 | ⟨-, h4, -⟩
      · exact hst h4
      · exact ⟨h4.1, h4.2.le⟩
    by_cases h3' : k = endI a b (-e)
    · rw [h3'] at hst ⊢
      rcases hends (-e) hneg with h4 | ⟨-, h4, -⟩
      · exact hst h4
      · exact ⟨h4.1, h4.2.le⟩
    · exact hst (hmid k (hcase k h3 h3').1 (hcase k h3 h3').2)
  have hcirc : ∀ i, (q i 0 - (!₂[midX (p a) (p b), p a 1] : P) 0) ^ 2 +
      (q i 1 - (!₂[midX (p a) (p b), p a 1] : P) 1) ^ 2 = radius (p a) (p b) ^ 2 := fun i => by
    have h3 := (hall i).1
    unfold OnC at h3
    simp only [hW, Program.unit] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)] at h3
    exact h3
  have hlow : ∀ i, (W i).2 < 0 → q i 1 < (!₂[midX (p a) (p b), p a 1] : P) 1 := fun i h3 => by
    simp only [hW, Program.unit] at h3
    have := (div_neg_iff.1 h3).resolve_left fun h => lt_asymm h.2 hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [this.1]
  have hlow' : ∀ i, q i 1 ≤ (!₂[midX (p a) (p b), p a 1] : P) 1 := fun i => by
    rcases (hall i).2.lt_or_eq with h3 | h3
    · exact (hlow i h3).le
    · simp only [hW, Program.unit] at h3
      have := (div_eq_zero_iff.1 h3).resolve_right hr.ne'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hop : ∀ e' : ℝ, (∀ k, k ≠ endI a b e' → k ≠ endI a b (-e') →
      k ≠ a ∧ k ≠ b) → Low (W (endI a b e')) → Opened q := by
    rintro e' hc' h5
    refine ⟨⟨_, _, fun i => ⟨hcirc i, hlow' i⟩⟩, not_circle (E := endI a b (-e')) (third htw h2) hcirc
      fun i hi => hlow i ?_⟩
    by_cases h6 : i = endI a b e'
    · rw [h6]; exact h5.2
    · obtain ⟨h7, h8⟩ := hc' i h6 hi
      rw [hWs i (hmid i h7 h8)]; exact H.below i h7 h8
  have hother : (∀ k, k ≠ j → k ≠ a → k ≠ b →
      (unitOf (hat m p a b) a b k).2 < (heirPt (numV n m) e).2) →
      q (endI a b (-e)) = p (endI a b (-e)) := fun h3 => by
    refine (hends (-e) hneg).resolve_right ?_
    rintro ⟨⟨k, h4, h5, h6⟩, -⟩
    by_cases h7 : k = j
    · have h8 := (heir_place hm h.diam hneg).1 h6
      rw [h7, hjP] at h8
      have h9 := congrArg Prod.fst h8
      have h10 : 0 < Real.cos (brk m) := Real.cos_pos_of_mem_Ioo ⟨by linarith, br1⟩
      simp only [hHP, polar] at h9
      rcases he with rfl | rfl <;> linarith
    · have := h3 k h7 h4 h5
      rw [h6, heir_snd, heir_snd] at this; exact lt_irrefl _ this
  rcases hends e he with h3 | ⟨-, h3, h3'⟩
  · -- the end of this side stays, so it is not active
    have h4 : endI a b e ∉ σ := fun hi => by
      obtain ⟨f, h5, h6, h7⟩ := (end3_dest h hp htw h2 (hs (endI a b e)) he).1 ⟨j, hja, hjb, hj⟩
      rw [← hin _ hi] at h7
      have h8 : Low (W (endI a b e)) := low_of_cp (D := numV n m) hm h.diam.left hr.ne' (by
        rw [h7]; exact hgrid e he f h5 h6)
      rw [hWs _ h3] at h8
      exact absurd (hend0 e he) h8.2.ne
    rcases hends (-e) hneg with h5 | ⟨⟨k, h6, h7, h8⟩, h5, -⟩
    · refine Or.inr ⟨h4, funext fun k => ?_⟩
      by_cases h6 : k = endI a b e
      · rw [h6]; exact h3
      by_cases h7 : k = endI a b (-e)
      · rw [h7]; exact h5
      · exact hmid k (hcase k h6 h7).1 (hcase k h6 h7).2
    · refine Or.inl ⟨hop (-e) (fun k h9 h10 => hcase k (by rwa [neg_neg] at h10) h9) h5,
        fun h9 _ => ?_⟩
      exfalso
      rw [hWs _ (hother h9)] at h5
      exact absurd (hend0 _ hneg) h5.2.ne
  · -- it goes inside
    refine Or.inl ⟨hop e hcase h3, fun h4 hcol => ?_⟩
    have h8 := hother h4
    have hjW : W j = HP := by rw [hWs j (hmid j hja hjb), hjP]
    -- all others are strictly between the columns of the old end and of the heir
    have hx : ∀ k, k ≠ j → k ≠ endI a b (-e) → -1 < e * (W k).1 ∧ e * (W k).1 < e * (W j).1 := by
      intro k h9 h10
      have h11 : (W k).2 < HP.2 := by
        by_cases h12 : k = endI a b e
        · rw [h12]; exact h3'
        · obtain ⟨h13, h14⟩ := hcase k h12 h10
          rw [hWs k (hmid k h13 h14)]
          refine height_of_bend (D := numV n m) hm (ring_low h h13 h14) hHlow ?_
          rw [← hjP, ← hun, ← hun, hj]
          exact h4 k h9 h13 h14
      have h12 := (hall k).1
      have h13 := hHlow.1
      have h14 := hHlow.2
      have hee : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
      unfold OnC at h12 h13
      rw [hjW]
      have h15 : (e * (W k).1) ^ 2 < (e * HP.1) ^ 2 := by
        rw [mul_pow, mul_pow, hee]; nlinarith
      have h16 : (e * (W k).1) ^ 2 < 1 ^ 2 := by rw [mul_pow, hee]; nlinarith
      exact ⟨(abs_lt.1 (abs_lt_of_sq_lt_sq h16 one_pos.le)).1,
        (abs_lt.1 (abs_lt_of_sq_lt_sq h15 hcos.le)).2⟩
    have hx' : -1 < e * (W j).1 := by rw [hjW]; linarith
    have hlt : ∀ k l, (W k).1 < (W l).1 → q k 0 < q l 0 := fun k l h9 => by
      simp only [hW, Program.unit] at h9
      have := (div_lt_div_iff_of_pos_right hr).1 h9
      linarith
    have hlv : q j 1 ≠ q (endI a b (-e)) 1 := fun h9 => by
      have h10 : (W j).2 = (W (endI a b (-e))).2 := by simp only [hW, Program.unit, h9]
      rw [hjW, hWs _ h8, hend0 _ hneg] at h10
      exact hHlow.2.ne h10
    have hE : ∃ x y, Ends q x y ∧ col x = col y ∧ q x 1 ≠ q y 1 := by
      have h9 := hWs _ h8
      rcases he with rfl | rfl
      · rw [endI_neg] at hx h9 hlv hcol
        rw [H.left] at h9
        have h10 : (W a).1 = -1 := by rw [h9]; rfl
        refine ⟨a, j, ⟨hlt _ _ (by rw [h10]; linarith), fun k h11 h12 => ?_⟩, hcol.symm, hlv.symm⟩
        obtain ⟨h13, h14⟩ := hx k h12 h11
        exact ⟨hlt _ _ (by rw [h10]; linarith), hlt _ _ (by linarith)⟩
      · rw [neg_neg, endI_one] at hx h9 hlv hcol
        rw [H.right] at h9
        have h10 : (W b).1 = 1 := by rw [h9]; rfl
        refine ⟨j, b, ⟨hlt _ _ (by rw [h10]; linarith), fun k h11 h12 => ?_⟩, hcol, hlv⟩
        obtain ⟨h13, h14⟩ := hx k h11 h12
        exact ⟨hlt _ _ (by linarith), hlt _ _ (by rw [h10]; linarith)⟩
    obtain ⟨x, y, hE, hc, hl⟩ := hE
    refine ⟨⟨⟨x, y, hE.1, hc, hE.2⟩, fun a' b' hE' hl' => ?_⟩, ⟨_, _, hcirc⟩⟩
    obtain ⟨rfl, rfl⟩ := ends_unique hE hE'
    exact absurd hl' hl

variable {τ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t u : ℕ}

/-- **One epoch after a robot is on a heir place, an end is inside**; the round before, nothing had changed. -/
theorem leave_run3 (hr : Run revStep3 col τ c) (h2 : TwoColours col) (h : Ring (c t) a b)
    (he : e = 1 ∨ e = -1) (hja : j ≠ a) (hjb : j ≠ b)
    (hj : unitOf (hat m (c t) a b) a b j = heirPt (numV n m) e) (hu : RoundEpoch τ t u) :
    ∃ r, t ≤ r ∧ r + 1 ≤ u ∧ c r = c t ∧ Left3 m (c t) (c (r + 1)) col a b j e := by
  have h1 := crit (X := fun r => t ≤ r ∧ c r = c t)
    (Y := fun r => ∃ r', r = r' + 1 ∧ t ≤ r' ∧ c r' = c t ∧ Left3 m (c t) (c r) col a b j e)
    (endI a b e) (fun r h3 => ?_) ⟨le_rfl, rfl⟩ hu
  · obtain ⟨r, -, h3, r', rfl, h4, h5, h6⟩ := h1
    exact ⟨r', h4, h3, h5, h6⟩
  · obtain ⟨s, hs, h4⟩ := hr.step r
    rw [h3.2] at h4
    rcases leave_round3 hr.twice h2 hs (hr.inj t) h he hja hjb hj h4 with h5 | h5
    · exact Or.inl ⟨r, rfl, h3.1, h3.2, h5⟩
    · exact Or.inr ⟨h5.1, h3.1.trans (Nat.le_succ r), h5.2⟩

end Leave

/-! ## Ends of two colours -/

section Two

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b l l' i : Fin n}
  {σ : Set (Fin n)} {s : Fin n → ℝ}

/-- **With ends of two colours and the grid test passed, a round of the third revision is, in the chart, a round
of the second**, as long as the robots stay on the semicircle there. -/
theorem two_bridge (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hG : GW (numV n m) (unitOf (hat m p a b) a b) a b)
    (hq : q = revStep3 n m col σ s p) (hQ : Ring (revStep2 n m col σ s (hat m p a b)) a b) :
    Ring q a b ∧ hat m q a b = revStep2 n m col σ s (hat m p a b) := by
  have hm : 0 < m := (col a).pos
  have hR := numV_n a.pos hm
  have h2 : TwoColours col := ⟨a, b, hab⟩
  have H := hat_world (m := m) h hp htw
  have hr := hat_ring hm h
  have hpi := hat_inj hm h hp
  obtain ⟨hqa, hqb⟩ := ends_stay htw h2 hs hp h (noH_of_gw hm hG) hq
  obtain ⟨hA, hB⟩ := hat_ends (m := m) h.diam
  set Q := revStep2 n m col σ s (hat m p a b) with hQe
  obtain ⟨hQa, hQb, hQo, -⟩ := round_two htw hab hs hpi hr hR hG hQe
  have hPQ : ∀ i, i ≠ a → i ≠ b → cp (numV n m) (p a) (p b) (q i) = unitOf Q a b i := fun i ha hb => by
    have hUQ : ∀ j, unitOf Q a b j = Program.unit (hat m p a b a) (hat m p a b b) (Q j) := fun j => by
      unfold unitOf; rw [hQa, hQb]
    by_cases hi : i ∈ σ
    · have h3 : q i = Revised.destOf revisedThree col (s i) p i := by rw [hq]; exact ite_eq_left hi
      have h4 : Q i = Revised.destOf revisedTwo col (s i) (hat m p a b) i := by rw [hQe]; exact ite_eq_left hi
      have h5 := mid3_dest (m := m) h hp htw (hs i) ha hb fun g => act3_eq g
        (Or.inr (Or.inr ⟨rv_sameEnds (s := s i) (i := i) H (hs i) hab ha hb, rv_inner H (hs i)⟩))
      have h6 := TwoGrid.mid_dest (col := col) hr hpi (hs i) ha hb
      rw [← h3] at h5
      rw [← h4, ← hUQ] at h6
      obtain ⟨k1, k2, k3, k4, -⟩ := act2_two H (hs i) hR hab ha hb hG
      have hgo : ∀ u, act2 (rv (unitOf (hat m p a b) a b) col (s i) i) = .go u →
          cp (numV n m) (p a) (p b) (q i) = unitOf Q a b i := fun u hu => by
        have h7 := h6.2.1 u hu
        have h8 : Low (unitOf Q a b i) := ring_low hQ ha hb
        have h9 : u = refl (s i) (unitOf Q a b i) := by rw [h7, InnerPoint.refl_refl (hs i)]
        rw [h5.2.1 u hu (by rw [h9]; exact low_refl (hs i) h8), h7]
      cases h7 : (rv (unitOf (hat m p a b) a b) col (s i) i).act with
      | stay => rw [h5.1 (k1 h7), hUQ, h6.1 (k1 h7), ← unit_hat h.diam]; rfl
      | go u => exact hgo u (k2 u h7)
      | jump d => exact hgo _ (k3 d h7)
      | project => exact absurd h7 k4
    · have h3 : q i = p i := by rw [hq]; exact ite_eq_right hi
      rw [h3, hUQ, hQo i hi, ← unit_hat h.diam]; rfl
  have hring : Ring q a b := ring_next h hqa hqb fun j ha hb =>
    low_of_cp (D := numV n m) hm h.diam.left h.diam.radius_pos.ne' (by
      rw [hPQ j ha hb]; exact ring_low hQ ha hb)
  refine ⟨hring, funext fun j => ?_⟩
  obtain ⟨hA', hB'⟩ := hat_ends (m := m) hring.diam
  by_cases ha : j = a
  · rw [ha, hA', hqa, hQa, hA]
  by_cases hb : j = b
  · rw [hb, hB', hqb, hQb, hB]
  refine InnerPoint.unit_inj hQ.diam ?_
  have h3 := unit_hat_next (m := m) hring.diam hqa hqb j
  rw [hPQ j ha hb] at h3
  unfold unitOf at h3
  rw [hA', hB', hqa, hqb] at h3
  rw [hQa, hQb, hA, hB] at h3 ⊢
  exact h3

variable {τ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t T : ℕ}

/-- **From the grid points with ends of two colours**: within four epochs a robot is on a heir place and in the
next round an end is inside.  If no leader misleads at the start (`X`), the extreme robots then have one colour. -/
theorem grid_run3 {X : Prop} (hr : Run revStep3 col τ c) (h : Ring (c t) a b) (hab : col a ≠ col b)
    (hgw : GW (numV n m) (unitOf (hat m (c t) a b) a b) a b) (hX : X → Honest col (hat m (c t) a b))
    (hT : EpochsBetween τ 4 t T) : ∃ r, t ≤ r ∧ r + 1 ≤ T ∧ Ring (c r) a b ∧
      ¬ NoH (numV n m) (unitOf (hat m (c r) a b) a b) a b ∧ Opened (c (r + 1)) ∧
      (X → SameExt3 col (c (r + 1)) ∧ OneCircle (c (r + 1))) := by
  have hm : 0 < m := (col a).pos
  have H := hat_world (m := m) h (hr.inj t) hr.twice
  have hD := (hat_ring hm h).diam
  obtain ⟨u1, hu1, u2, hu2, u3, hu3, u4, hu4, hT'⟩ := hT
  have hT' : u4 ≤ T := hT'
  set w := fun r => unitOf (hat m (c r) a b) a b with hw
  let V : ℕ → Prop := fun r => Ring (c r) a b ∧ ∃ l i, PVal (numV n m) (w r) col a b l i
  let O : ℕ → Prop := fun r => Ring (c r) a b ∧ ∃ l, One X (numV n m) (w r) col a b l
  let Y : ℕ → Prop := fun r => Ring (c r) a b ∧ ∃ i e, PHeir X (numV n m) (w r) col a b i e
  have s3 : ∀ s u, RoundEpoch τ s u → V s → ∃ r, s ≤ r ∧ r ≤ u ∧ Y r := by
    rintro s u hu ⟨h1, l, i, h2⟩
    refine crit (X := fun r => Ring (c r) a b ∧ PVal (numV n m) (w r) col a b l i) i
      (fun r h3 => ?_) ⟨h1, h2⟩ hu
    obtain ⟨s', hs', e⟩ := hr.step r
    have hh := hat_ring hm h3.1
    have h4 := val_round2 (X := X) (σ := τ r) hr.twice hab hs' (hat_inj hm h3.1 (hr.inj r)) hh h3.2 rfl
    by_cases hA : i ∈ τ r
    · obtain ⟨h5, h6⟩ := h4.1 hA
      obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h3.1 h3.2.gw e h5
      rw [← h8] at h6
      exact Or.inl ⟨h7, i, h6⟩
    · refine Or.inr ⟨hA, ?_⟩
      have h5 := h4.2 hA
      obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h3.1 h3.2.gw e (by rw [h5]; exact hh)
      refine ⟨h7, ?_⟩
      simp only [hw, h8, h5]; exact h3.2
  have s2 : ∀ s u, RoundEpoch τ s u → O s → ∃ r, s ≤ r ∧ r ≤ u ∧ (Y r ∨ V r) := by
    rintro s u hu ⟨h1, l, h2⟩
    refine crit (Y := fun r => Y r ∨ V r)
      (X := fun r => Ring (c r) a b ∧ One X (numV n m) (w r) col a b l) l (fun r h3 => ?_) ⟨h1, h2⟩ hu
    obtain ⟨s', hs', e⟩ := hr.step r
    obtain ⟨h4, h5⟩ := one_round (σ := τ r) hr.twice hab hs' (hat_inj hm h3.1 (hr.inj r)) (hat_ring hm h3.1) h3.2 rfl
    obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h3.1 h3.2.gw e h4
    rcases h5 with h5 | ⟨h5, h6⟩
    · rw [← h8] at h5
      exact Or.inl (Or.inl ⟨h7, h5⟩)
    · by_cases hA : l ∈ τ r
      · have h9 := h5 hA
        rw [← h8] at h9
        exact Or.inl (Or.inr ⟨h7, l, h9⟩)
      · refine Or.inr ⟨hA, h7, ?_⟩
        have h9 := h6 hA
        simp only [hw, h8, h9]; exact h3.2
  have s1 : ∃ r, t ≤ r ∧ r ≤ u1 ∧ (O r ∨ V r) := by
    by_cases h1 : ∃ l, l ≠ a ∧ l ≠ b ∧ (numV n m).Arc (w t l)
    · obtain ⟨l, hla, hlb, hlA⟩ := h1
      by_cases h2 : ∃ l', l' ≠ a ∧ l' ≠ b ∧ (numV n m).Arc (w t l') ∧ l ≠ l'
      · obtain ⟨l', hla', hlb', hlA', hne⟩ := h2
        have two : ∀ x y, PTwo0 (numV n m) (w t) col a b x y →
            (X → Hon (numV n m) (w t) col a b y) → ∃ r, t ≤ r ∧ r ≤ u1 ∧ (O r ∨ V r) := by
          intro x y h3 h3'
          refine crit (Y := fun r => O r ∨ V r)
            (X := fun r => Ring (c r) a b ∧ PTwo0 (numV n m) (w r) col a b x y ∧
              (X → Hon (numV n m) (w r) col a b y)) x (fun r h4 => ?_) ⟨h, h3, h3'⟩ hu1
          obtain ⟨s', hs', e⟩ := hr.step r
          have h5 := two_round (σ := τ r) hr.twice hab hs' (hat_inj hm h4.1 (hr.inj r)) (hat_ring hm h4.1)
            h4.2.1 h4.2.2 rfl
          obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h4.1 h4.2.1.gw e h5.1
          rw [← h8] at h5
          by_cases hA : x ∈ τ r
          · exact Or.inl (Or.inl ⟨h7, y, h5.2.1 hA⟩)
          · exact Or.inr ⟨hA, h7, h5.2.2 hA⟩
        have hpr := hgw.1 l l' hla hlb hla' hlb' hne hlA hlA'
        have hs1 : side (w t l) = 1 ∨ side (w t l) = -1 := by
          refine side_pm fun h0 => ?_
          rw [side_zero.2 h0] at hpr; norm_num at hpr
        have hs2 : side (w t l') = -side (w t l) := by
          have hpr : side (w t l) * side (w t l') = -1 := hpr
          rcases hs1 with h | h <;> rw [h] at hpr ⊢ <;> linarith
        have hne' : col (endI a b (side (w t l))) ≠ col (endI a b (-side (w t l))) := by
          unfold endI
          rcases hs1 with h | h <;> rw [h] <;> norm_num
          · exact Ne.symm hab
          · exact hab
        by_cases h3 : SmallS col a b (side (w t l))
        · refine two l' l ⟨hgw, hla', hlb', hla, hlb, hne.symm, hlA', hlA, ?_, h3⟩
            fun x => hX x a b hD hab l hla hlb hlA
          rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]; exact lt_asymm h3
        · refine two l l' ⟨hgw, hla, hlb, hla', hlb', hne, hlA, hlA', h3, ?_⟩
            fun x => hX x a b hD hab l' hla' hlb' hlA'
          rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]
          exact lt_of_le_of_ne (not_lt.1 h3) hne'.symm
      · refine ⟨t, le_rfl, hu1.1, Or.inl ⟨h, l, hgw, ⟨hla, hlb, hlA, fun j h3 h4 h5 => ?_⟩,
          fun x => hX x a b hD hab l hla hlb hlA⟩⟩
        by_contra h6
        exact h2 ⟨j, h3, h4, h5, Ne.symm h6⟩
    · have hno : ∀ j, j ≠ a → j ≠ b → ¬ (numV n m).Arc (w t j) := fun j h2 h3 h4 => h1 ⟨j, h2, h3, h4⟩
      have hside : ∀ j, j ≠ a → j ≠ b → side (w t j) = 1 ∨ side (w t j) = -1 := fun j h2 h3 =>
        side_of_idx (H.onC j) (idx_pos_of hgw h2 h3 (hno j h2 h3))
      obtain ⟨x, -, hxa, hxb, -⟩ := exists_endCol H hab a
      obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image (body a b) (fun j => (w t j).2)
        ⟨x, mem_body.2 ⟨hxa, hxb⟩⟩
      obtain ⟨hla, hlb⟩ := mem_body.1 hl0
      have hel : ∃ l, Elect (w t) col a b l := by
        by_cases h2 : SmallS col a b (side (w t l0))
        · exact ⟨l0, hla, hlb, fun j h3 h4 => hmin j (mem_body.2 ⟨h3, h4⟩), fun _ _ _ _ _ => h2⟩
        by_cases h3 : ∃ l1, l1 ≠ a ∧ l1 ≠ b ∧ l1 ≠ l0 ∧ (w t l1).2 = (w t l0).2
        · obtain ⟨l1, h4, h5, h6, h7⟩ := h3
          refine ⟨l1, h4, h5, fun j h8 h9 => by rw [h7]; exact hmin j (mem_body.2 ⟨h8, h9⟩),
            fun _ _ _ _ _ => ?_⟩
          have h8 : side (w t l1) ≠ side (w t l0) := fun h' =>
            h6 (H.inj (place_eq (H.onC l1) (H.onC l0) h' h7))
          unfold SmallS endI at h2 ⊢
          rcases hside l0 hla hlb with h | h <;> rcases hside l1 h4 h5 with h' | h' <;>
            rw [h, h'] at h8 <;> rw [h] at h2 <;> rw [h'] <;>
            first | exact absurd rfl h8 | norm_num at h2 ⊢
          · exact lt_of_le_of_ne h2 hab
          · exact lt_of_le_of_ne h2 (Ne.symm hab)
        · exact ⟨l0, hla, hlb, fun j h4 h5 => hmin j (mem_body.2 ⟨h4, h5⟩),
            fun j h4 h5 h6 h7 => absurd ⟨j, h4, h5, h6, h7⟩ h3⟩
      obtain ⟨l, hel⟩ := hel
      refine crit (Y := fun r => O r ∨ V r)
        (X := fun r => Ring (c r) a b ∧ PNone (numV n m) (w r) col a b l) l (fun r h4 => ?_)
        ⟨h, hgw, hno, hel⟩ hu1
      obtain ⟨s', hs', e⟩ := hr.step r
      have h5 := none_round (σ := τ r) hr.twice hab hs' (hat_inj hm h4.1 (hr.inj r)) (hat_ring hm h4.1) h4.2 rfl
      obtain ⟨h7, h8⟩ := two_bridge hr.twice hab hs' (hr.inj r) h4.1 h4.2.gw e h5.1
      rw [← h8] at h5
      by_cases hA : l ∈ τ r
      · exact Or.inl (Or.inr ⟨h7, l, h5.2.1 hA⟩)
      · exact Or.inr ⟨hA, h7, h5.2.2 hA⟩
  have ext : ∀ {s s' u : ℕ}, s ≤ s' → RoundEpoch τ s' u → RoundEpoch τ s u := fun h1 h2 =>
    ⟨h1.trans h2.1, fun i => by
      obtain ⟨r, h3, h4, h5⟩ := h2.2 i
      exact ⟨r, h1.trans h3, h4, h5⟩⟩
  have hu12 := hu2.1
  have hu23 := hu3.1
  have hu34 := hu4.1
  -- a robot is on a heir place after three epochs
  have hY : ∃ r, t ≤ r ∧ r ≤ u3 ∧ Y r := by
    obtain ⟨r1, h1, h2, h3⟩ := s1
    have he2 := ext h2 hu2
    rcases h3 with h3 | h3
    · obtain ⟨r2, h4, h5, h6 | h6⟩ := s2 r1 u2 he2 h3
      · exact ⟨r2, h1.trans h4, by omega, h6⟩
      · obtain ⟨r3, h7, h8, h9⟩ := s3 r2 u3 (ext h5 hu3) h6
        exact ⟨r3, by omega, by omega, h9⟩
    · obtain ⟨r2, h4, h5, h6⟩ := s3 r1 u2 he2 h3
      exact ⟨r2, h1.trans h4, by omega, h6⟩
  obtain ⟨r, h1, h2, h3, i, e, h4⟩ := hY
  obtain ⟨r', h5, h6, h7, h8, h9⟩ := leave_run3 hr ⟨a, b, hab⟩ h3 h4.pm h4.ia h4.ib h4.place (ext h2 hu4)
  refine ⟨r', by omega, by omega, by rw [h7]; exact h3, ?_, h8, fun x => h9
    (fun k h9 h10 h11 => below_heir hm e (h4.oth k h9 h10 h11)) (h4.cl x)⟩
  rw [h7]
  exact fun hN => hN i h4.ia h4.ib e h4.pm h4.place

end Two

/-! ## The two stages -/

section Stages3

/-- No robot of a semicircle that is on the signalling arc shows a code, read in the chart. -/
def Silent3 {n : ℕ} (m : ℕ) (p : Config n) : Prop :=
  ∀ a b, Diam p a b → Sil (numV n m) (unitOf (hat m p a b) a b) a b

/-- No leader misleads (`StageGrid.Honest`), read in the chart. -/
def Honest3 {n m : ℕ} (col : Fin n → Fin m) (p : Config n) : Prop :=
  ∀ a b, Diam p a b → Honest col (hat m p a b)

/-- **The missing safety property.**  In a run, let the robots leave the semicircle because a robot is on a heir
place (round `t`).  Then the first later configuration that is on a semicircle again or in the end phase is on a
semicircle, with nobody on a heir place and without codes.  Nothing is said about whether there is such a
configuration: this is what `Lemma1R` and `Lemma3R` give. -/
def Fresh3 (St : StepRule) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n), Run St col σ p →
    TwoColours col → ∀ t u, t < u → Circle (p t) → ¬ NoHeir3 m (p t) → ¬ Circle (p (t + 1)) →
      (∀ v, t < v → v < u → ¬ Circle (p v) ∧ ¬ Last3 col (p v)) → (Circle (p u) ∨ Last3 col (p u)) →
        Circle (p u) ∧ NoHeir3 m (p u) ∧ Silent3 m (p u)

theorem gw_sameExt3 {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b : Fin n} (h : Ring p a b)
    (hG : GW (numV n m) (unitOf (hat m p a b) a b) a b) (hc : col a = col b) :
    SameExt3 col p ∧ OneCircle p := by
  refine ⟨⟨(sameExt_iff h.diam).2 hc, (noHeir3_iff (col a).pos h).2 (noH_of_gw (col a).pos hG)⟩,
    !₂[midX (p a) (p b), p a 1], radius (p a) (p b), fun i => ?_⟩
  have := onCirc_of_onC h.diam (h.onC i)
  simpa [OnCirc] using this

/-- **Lemma 4 for the third revision, nobody on a heir place**: two epochs per robot. -/
theorem to_grid_noHeir3 : LeadsTo revStep3 2
    (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p)
    (fun _ m col p => Grid3 col p ∧ NoHeir3 m p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  obtain ⟨u, h3, h4, h5, h6, -, h7⟩ := to_grid_run3 hr h2 h ((noHeir3_iff hm h).1 hN) hT
  exact ⟨u, h3, h4, h7, (noHeir3_iff hm h5).2 h6⟩

/-- The same without codes at the start: no code appears. -/
theorem to_grid_silent3 : LeadsTo revStep3 2
    (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p ∧ Silent3 m p)
    (fun _ m col p => TwoColours col ∧ Grid3 col p ∧ Silent3 m p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN, hS⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  obtain ⟨u, h3, h4, h5, -, h6, h7⟩ := to_grid_run3 hr h2 h ((noHeir3_iff hm h).1 hN) hT
  refine ⟨u, h3, h4, h2, h7, fun a' b' h8 => ?_⟩
  obtain ⟨rfl, rfl⟩ := diam_unique h5.diam h8
  exact h6 (hS _ _ hD)

/-- **Lemma 4 with the flag** (`f = true`), as `Lemma4R` states it. -/
theorem lemma4_flag3 : LeadsTo revStep3 2
    (fun _ _ col p => TwoColours col ∧ Circle p ∧ Flag3 true col p)
    (fun _ _ col p => Grid3 col p ∧ Flag3 true col p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hF⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  obtain ⟨h8, hN⟩ := hF rfl
  obtain ⟨u, h3, h4, h5, h6, -, h7⟩ := to_grid_run3 hr h2 h ((noHeir3_iff hm h).1 hN) hT
  exact ⟨u, h3, h4, h7, fun _ => ⟨(sameExt_iff h5.diam).2 ((sameExt_iff hD).1 h8),
    (noHeir3_iff hm h5).2 h6⟩⟩

/-- **A robot on a heir place**: within one epoch an end goes inside. -/
theorem heir_leaves3 : LeadsTo revStep3 1
    (fun _ m col p => TwoColours col ∧ Circle p ∧ ¬ NoHeir3 m p)
    (fun _ _ col p => TwoColours col ∧ Opened p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  rw [noHeir3_iff hm h] at hN
  unfold NoH at hN
  push Not at hN
  obtain ⟨j, hja, hjb, e, he, hj⟩ := hN
  obtain ⟨u, hu, hu'⟩ := hT.mono (show 1 ≤ 1 * n by have := a.pos; omega)
  have hu' : u ≤ T := hu'
  obtain ⟨r, h3, h4, -, h5, -⟩ := leave_run3 hr h2 h he hja hjb hj hu
  exact ⟨r + 1, by omega, h4.trans hu', h2, h5⟩

/-- **The return of G9 for the third revision, from the grid points without a misleading leader**. -/
theorem returnG9_honest3 : LeadsTo revStep3 4
    (fun _ _ col p => TwoColours col ∧ Grid3 col p ∧ Honest3 col p)
    (fun _ _ col p => SameExt3 col p ∧ OneCircle p) := by
  rintro n m col σ p hr t T ⟨-, hG, hH⟩ hT
  obtain ⟨a, b, hD, hC, -⟩ := id hG
  have h : Ring (p t) a b := ⟨hD, hC⟩
  have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
  by_cases hab : col a = col b
  · exact ⟨t, le_rfl, hT.le, gw_sameExt3 h hgw hab⟩
  obtain ⟨r, h3, h4, -, -, -, h5⟩ := grid_run3 (X := True) hr h hab hgw (fun _ => hH a b hD)
    (hT.mono (show 4 ≤ 4 * n by have := a.pos; omega))
  exact ⟨r + 1, by omega, h4, h5 trivial⟩

/-- Without codes no leader misleads. -/
theorem Silent3.honest {n m : ℕ} {p : Config n} {col : Fin n → Fin m} (h : Silent3 m p) (hC : Circle p) :
    Honest3 col p := by
  obtain ⟨x, y, hD, hon⟩ := hC
  intro a b hab a' b' hD' _ l hla hlb hlA i _ _ _ _ t _ _ h1
  obtain ⟨rfl, rfl⟩ := diam_unique hD hab
  obtain ⟨rfl, rfl⟩ := diam_unique (hat_ring (m := m) (col a).pos ⟨hD, hon⟩).diam hD'
  rw [h _ _ hD l hla hlb hlA] at h1
  unfold View.mv at h1; omega

/-- **Back to a semicircle after an end left**, from `Lemma1R`, `Lemma3R` and `Fresh3`. -/
theorem rebuild3 {c n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n}
    (h1 : Lemma1R revStep3 c) (h3 : Lemma3R revStep3 c) (hF : Fresh3 revStep3) (hr : Run revStep3 col σ p)
    (h2 : TwoColours col) {t v T : ℕ} (hC : Circle (p t)) (hN : ¬ NoHeir3 m (p t)) (hO : ¬ Circle (p (t + 1)))
    (hv : t + 1 ≤ v) (hT : EpochsBetween σ ((c + c) * n) v T) :
    ∃ u, t + 1 ≤ u ∧ u ≤ T ∧ Circle (p u) ∧ NoHeir3 m (p u) ∧ Silent3 m (p u) := by
  have h4 : LeadsTo revStep3 (c + c) (fun _ _ col p => Start3 false col p)
      (fun _ _ col p => False ∨ ((Circle p ∧ Flag3 false col p) ∨ (TwoColours col ∧ Last3 col p))) :=
    ((h1 false).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h).trans_or
      ((h3 false).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h)
  obtain ⟨u, h5, h6, h7⟩ := h4 n m col σ p hr (t + 1) T (fun h => by cases h) (epochsBetween_start hv hT)
  have hex : ∃ u, t < u ∧ u ≤ T ∧ (Circle (p u) ∨ Last3 col (p u)) := by
    refine ⟨u, h5, h6, ?_⟩
    rcases h7 with h | h | h
    · exact h.elim
    · exact Or.inl h.1
    · exact Or.inr h.2
  obtain ⟨h8, h9, h10⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h8, h9, hF n m col σ p hr h2 t _ h8 hC hN hO (fun w h11 h12 => ?_) h10⟩
  have h13 := Nat.find_min hex h12
  exact not_or.1 fun h => h13 ⟨h11, h12.le.trans h9, h⟩

/-- **`Lemma4R` for the third revision, CONDITIONAL**: from `Lemma1R`, `Lemma3R` and `Fresh3`. -/
theorem lemma4R_of {c : ℕ} (h1 : Lemma1R revStep3 c) (h3 : Lemma3R revStep3 c) (hF : Fresh3 revStep3) :
    Lemma4R revStep3 (2 * c + 3) := by
  intro f
  cases f with
  | true => exact lemma4_flag3.mono (by omega)
  | false =>
    have e0 : LeadsTo revStep3 2 (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p)
        (fun _ _ col p => Grid3 col p ∧ Flag3 false col p) :=
      to_grid_noHeir3.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => ⟨h.1, fun h => (by cases h)⟩
    have e1 : LeadsTo revStep3 (1 + (c + c)) (fun _ m col p => TwoColours col ∧ Circle p ∧ ¬ NoHeir3 m p)
        (fun _ m col p => (Grid3 col p ∧ Flag3 false col p) ∨
          (TwoColours col ∧ Circle p ∧ NoHeir3 m p)) := by
      rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN⟩ hT
      have hm : 0 < m := (col a).pos
      have h : Ring (p t) a b := ⟨hD, hC⟩
      have hN' := hN
      rw [noHeir3_iff hm h] at hN'
      unfold NoH at hN'
      push Not at hN'
      obtain ⟨j, hja, hjb, e, he, hj⟩ := hN'
      rw [Nat.add_mul] at hT
      obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
      obtain ⟨u, hu, hu'⟩ := hT1.mono (show 1 ≤ 1 * n by have := a.pos; omega)
      have hu' : u ≤ v := hu'
      obtain ⟨r, h5, h6, h7, h8, -⟩ := leave_run3 hr h2 h he hja hjb hj hu
      obtain ⟨w, h9, h10, h11, h12, -⟩ := rebuild3 h1 h3 hF hr h2 (by rw [h7]; exact h.circle)
        (by rw [h7]; exact hN) h8.2 (h6.trans hu') hT2
      exact ⟨w, by omega, h10, Or.inr ⟨h2, h11, h12⟩⟩
    have e2 := (e1.trans_or (e0.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h)).imp
      (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim id id
    refine ((e2.mono (show 1 + (c + c) + 2 ≤ 2 * c + 3 by omega)).or (e0.mono (by omega))).imp
      (fun n m col p h => ?_) fun _ _ _ _ h => h
    by_cases h1 : NoHeir3 m p
    · exact Or.inr ⟨h.1, h.2.1, h1⟩
    · exact Or.inl ⟨h.1, h.2.1, h1⟩

/-- **`ReturnG9R` for the third revision, CONDITIONAL**: from `Lemma1R`, `Lemma3R` and `Fresh3`. -/
theorem returnG9R_of {c : ℕ} (h1 : Lemma1R revStep3 c) (h3 : Lemma3R revStep3 c) (hF : Fresh3 revStep3) :
    ReturnG9R revStep3 (2 * c + 10) := by
  have e1 : LeadsTo revStep3 (4 + (c + c)) (fun _ _ col p => TwoColours col ∧ Grid3 col p)
      (fun _ m col p => (SameExt3 col p ∧ OneCircle p) ∨
        (TwoColours col ∧ Circle p ∧ NoHeir3 m p ∧ Silent3 m p)) := by
    rintro n m col σ p hr t T ⟨h2, hG⟩ hT
    obtain ⟨a, b, hD, hC, -⟩ := id hG
    have hm : 0 < m := (col a).pos
    have h : Ring (p t) a b := ⟨hD, hC⟩
    have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
    by_cases hab : col a = col b
    · exact ⟨t, le_rfl, hT.le, Or.inl (gw_sameExt3 h hgw hab)⟩
    rw [Nat.add_mul] at hT
    obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
    obtain ⟨r, h4, h5, h6, h7, h8, -⟩ := grid_run3 (X := False) hr h hab hgw (fun h => h.elim)
      (hT1.mono (show 4 ≤ 4 * n by have := a.pos; omega))
    obtain ⟨w, h9, h10, h11⟩ := rebuild3 h1 h3 hF hr h2 h6.circle
      (fun h' => h7 ((noHeir3_iff hm h6).1 h')) h8.2 h5 hT2
    exact ⟨w, by omega, h10, Or.inr ⟨h2, h11⟩⟩
  have e2 : LeadsTo revStep3 4 (fun _ m col p => TwoColours col ∧ Grid3 col p ∧ Silent3 m p)
      (fun _ _ col p => (SameExt3 col p ∧ OneCircle p) ∨ (SameExt3 col p ∧ OneCircle p)) :=
    returnG9_honest3.imp (fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.honest (by
      obtain ⟨a, b, hD, hC, -⟩ := h.2.1; exact ⟨a, b, hD, hC⟩)⟩) fun _ _ _ _ h => Or.inl h
  exact (((e1.trans_or (to_grid_silent3.imp (fun _ _ _ _ h => h)
    fun _ _ _ _ h => Or.inr h)).trans_or e2).mono (by omega)).imp (fun _ _ _ _ h => h)
      fun _ _ _ _ h => h.elim id id

/-- The two statements of the task, CONDITIONAL. -/
theorem exists_lemma4R_returnG9R {c : ℕ} (h1 : Lemma1R revStep3 c) (h3 : Lemma3R revStep3 c)
    (hF : Fresh3 revStep3) : (∃ c, Lemma4R revStep3 c) ∧ ∃ c, ReturnG9R revStep3 c :=
  ⟨⟨_, lemma4R_of h1 h3 hF⟩, ⟨_, returnG9R_of h1 h3 hF⟩⟩

end Stages3

/-! ## Witnesses with two colours -/

section Witness

/-- The place in the plane of the first grid point of the side `e` of the chart, four robots and two colours. -/
def spot (e : ℝ) : ℝ × ℝ := bend (warp (numV 4 2)) ((numV 4 2).grid e 1)

/-- Four robots: the ends `(-1, 0)`, `(1, 0)`, and one robot on the first grid point of each half. -/
def four : Config 4 := ![!₂[-1, 0], !₂[1, 0], !₂[(spot 1).1, (spot 1).2], !₂[(spot (-1)).1, (spot (-1)).2]]

theorem spot_low {e : ℝ} (he : e = 1 ∨ e = -1) :
    Low (spot e) ∧ bend (unwarp (numV 4 2)) (spot e) = (numV 4 2).grid e 1 := by
  refine low_warp (by norm_num) ⟨grid_onC he 1, ?_⟩
  have := grid_lt (D := numV 4 2) (by norm_num) e e Nat.zero_lt_one
    (le_trans (by norm_num) (I_gt (n := 4) (m := 2) (by norm_num) (by norm_num)).le)
  rwa [grid_top] at this

theorem four_unit : (unitOf four 0 1 2 = spot 1) ∧ unitOf four 0 1 3 = spot (-1) := by
  have hr : radius (four 0) (four 1) = 1 := by simp [four, radius]; norm_num
  constructor <;> refine Prod.ext ?_ ?_ <;> simp only [unitOf, Program.unit, hr] <;> simp [four, midX]

theorem four_ring : Ring four 0 1 := by
  have hr : radius (four 0) (four 1) = 1 := by simp [four, radius]; norm_num
  have k1 := (spot_low (e := 1) (Or.inl rfl)).1
  have k2 := (spot_low (e := -1) (Or.inr rfl)).1
  have hD : Diam four 0 1 := by
    refine ⟨by simp [four], by simp [four], fun i h0 h1 => ?_⟩
    have c1 : (spot 1).1 ^ 2 + (spot 1).2 ^ 2 = 1 := k1.1
    have c2 : (spot (-1)).1 ^ 2 + (spot (-1)).2 ^ 2 = 1 := k2.1
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · refine ⟨by simpa [four] using k1.2, ?_⟩
      unfold InDisc; rw [hr]; simp [four, midX]; linarith
    · refine ⟨by simpa [four] using k2.2, ?_⟩
      unfold InDisc; rw [hr]; simp [four, midX]; linarith
  refine ⟨hD, fun i => ?_⟩
  fin_cases i
  · show OnC (unitOf four 0 1 0)
    unfold OnC unitOf Program.unit; rw [hr]; simp [four, midX]
  · show OnC (unitOf four 0 1 1)
    unfold OnC unitOf Program.unit; rw [hr]; simp [four, midX]
  · show OnC (unitOf four 0 1 2); rw [four_unit.1]; exact k1.1
  · show OnC (unitOf four 0 1 3); rw [four_unit.2]; exact k2.1

theorem four_gw : GW (numV 4 2) (unitOf (hat 2 four 0 1) 0 1) 0 1 := by
  have h2 : unitOf (hat 2 four 0 1) 0 1 2 = (numV 4 2).grid 1 1 := by
    rw [unit_hat four_ring.diam]
    show bend _ (unitOf four 0 1 2) = _
    rw [four_unit.1]; exact (spot_low (Or.inl rfl)).2
  have h3 : unitOf (hat 2 four 0 1) 0 1 3 = (numV 4 2).grid (-1) 1 := by
    rw [unit_hat four_ring.diam]
    show bend _ (unitOf four 0 1 3) = _
    rw [four_unit.2]; exact (spot_low (Or.inr rfl)).2
  have hI : 1 < (numV 4 2).I := lt_trans (by norm_num) (I_gt (n := 4) (m := 2) (by norm_num) (by norm_num))
  have hidx : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → 0 < (numV 4 2).idx (unitOf (hat 2 four 0 1) 0 1 j) := by
    intro j h0 h1
    fin_cases j
    · exact absurd rfl h0
    · exact absurd rfl h1
    · show 0 < (numV 4 2).idx (unitOf (hat 2 four 0 1) 0 1 2)
      rw [h2, idx_grid 1 one_pos hI]; exact one_pos
    · show 0 < (numV 4 2).idx (unitOf (hat 2 four 0 1) 0 1 3)
      rw [h3, idx_grid (-1) one_pos hI]; exact one_pos
  exact ⟨fun j _ h0 h1 _ _ _ hA _ => absurd hA (code_of_idx (hidx j h0 h1)).1, fun j h0 h1 => Or.inr (hidx j h0 h1)⟩

theorem four_inj : Function.Injective four := by
  have k1 := (spot_low (e := 1) (Or.inl rfl))
  have k2 := (spot_low (e := -1) (Or.inr rfl))
  have h : spot 1 ≠ spot (-1) := fun h => by
    have h1 : (numV 4 2).grid 1 1 = (numV 4 2).grid (-1) 1 := by rw [← k1.2, ← k2.2, h]
    have hI : 1 < (numV 4 2).I := lt_trans (by norm_num) (I_gt (n := 4) (m := 2) (by norm_num) (by norm_num))
    have h2 := congrArg side h1
    rw [side_grid (Or.inl rfl) hI, side_grid (Or.inr rfl) hI] at h2
    norm_num at h2
  have hy : ∀ e, (e = 1 ∨ e = -1) → (spot e).2 ≠ 0 := fun e he => (spot_low he).1.2.ne
  have e0 : four 0 1 = 0 := by simp [four]
  have e1 : four 1 1 = 0 := by simp [four]
  have e2 : four 2 1 = (spot 1).2 := by simp [four]
  have e3 : four 3 1 = (spot (-1)).2 := by simp [four]
  have n1 := hy 1 (Or.inl rfl)
  have n2 := hy (-1) (Or.inr rfl)
  have a01 : four 0 ≠ four 1 := fun h => by
    have := congrArg (fun z : P => z 0) h
    simp [four] at this; norm_num at this
  have a02 : four 0 ≠ four 2 := fun h => n1 (by rw [← e2, ← h, e0])
  have a03 : four 0 ≠ four 3 := fun h => n2 (by rw [← e3, ← h, e0])
  have a12 : four 1 ≠ four 2 := fun h => n1 (by rw [← e2, ← h, e1])
  have a13 : four 1 ≠ four 3 := fun h => n2 (by rw [← e3, ← h, e1])
  have a23 : four 2 ≠ four 3 := fun h' => h (by rw [← four_unit.1, ← four_unit.2]; unfold unitOf; rw [h'])
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hij a01 | exact absurd hij a02 | exact absurd hij a03
    | exact absurd hij a12 | exact absurd hij a13 | exact absurd hij a23
    | exact absurd hij.symm a01 | exact absurd hij.symm a02 | exact absurd hij.symm a03
    | exact absurd hij.symm a12 | exact absurd hij.symm a13 | exact absurd hij.symm a23

/-- From every start with distinct robots there is a run in which all robots are active in every round. -/
theorem exists_run {n m : ℕ} (hn : 0 < n) {col : Fin n → Fin m} (htw : Twice col) {p : Config n}
    (hp : Function.Injective p) : ∃ q : ℕ → Config n, q 0 = p ∧ Run revStep3 col (fun _ => Set.univ) q := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let q : ℕ → Config n := fun t => Nat.rec p (fun _ c => revStep3 n m col Set.univ (fun _ => 1) c) t
  refine ⟨q, rfl, htw, IsFSync.isSSync fun _ => rfl, fun t => ?_,
    fun t => ⟨fun _ => 1, fun _ => Or.inl rfl, rfl⟩⟩
  induction t with
  | zero => exact hp
  | succ t ih => exact keepsDistinct_revStep3 n m col htw _ _ _ (fun _ => Or.inl rfl) ih

/-- **Witness, ends of one colour**: the start of `Lemma4R` for both flags, and its goal, occur in a run with two
colours. -/
theorem witness_one : ∃ (col : Fin 4 → Fin 2) (q : ℕ → Config 4), Run revStep3 col (fun _ => Set.univ) q ∧
    TwoColours col ∧ Circle (q 0) ∧ Grid3 col (q 0) ∧ SameExt3 col (q 0) ∧ OneCircle (q 0) := by
  have htw : Twice (![0, 0, 1, 1] : Fin 4 → Fin 2) := by unfold Twice; decide
  obtain ⟨q, h0, hr⟩ := exists_run (by norm_num) htw four_inj
  refine ⟨_, q, hr, ⟨0, 2, by decide⟩, ?_⟩
  rw [h0]
  exact ⟨four_ring.circle, (grid3_iff four_ring four_inj htw).2 four_gw, gw_sameExt3 four_ring four_gw rfl⟩

/-- **Witness, ends of two colours**: the start of `ReturnG9R` occurs with its goal not reached yet, and in this run
a robot comes to a heir place and an end leaves, so the start of `Fresh3` occurs, too. -/
theorem witness_two : ∃ (col : Fin 4 → Fin 2) (q : ℕ → Config 4), Run revStep3 col (fun _ => Set.univ) q ∧
    TwoColours col ∧ Circle (q 0) ∧ Grid3 col (q 0) ∧ ¬ SameExt3 col (q 0) ∧
      ∃ r, r + 1 ≤ 4 ∧ Circle (q r) ∧ ¬ NoHeir3 2 (q r) ∧ ¬ Circle (q (r + 1)) := by
  have htw : Twice (![0, 1, 0, 1] : Fin 4 → Fin 2) := by unfold Twice; decide
  have hab : (![0, 1, 0, 1] : Fin 4 → Fin 2) 0 ≠ (![0, 1, 0, 1] : Fin 4 → Fin 2) 1 := by decide
  obtain ⟨q, h0, hr⟩ := exists_run (by norm_num) htw four_inj
  have he : ∀ t, RoundEpoch (fun _ => Set.univ : RoundSchedule (Fin 4)) t (t + 1) := fun t =>
    ⟨Nat.le_succ t, fun i => ⟨t, le_rfl, Nat.lt_succ_self t, Set.mem_univ i⟩⟩
  have hT : EpochsBetween (fun _ => Set.univ : RoundSchedule (Fin 4)) 4 0 4 :=
    ⟨1, he 0, 2, he 1, 3, he 2, 4, he 3, le_rfl⟩
  obtain ⟨r, -, h1, h2, h3, h4, -⟩ := grid_run3 (X := False) hr (by rw [h0]; exact four_ring) hab
    (by rw [h0]; exact four_gw) (fun h => h.elim) hT
  refine ⟨_, q, hr, ⟨0, 1, hab⟩, ?_, ?_, ?_, r, h1, h2.circle,
    fun h => h3 ((noHeir3_iff (by norm_num) h2).1 h), h4.2⟩
  · rw [h0]; exact four_ring.circle
  · rw [h0]; exact (grid3_iff four_ring four_inj htw).2 four_gw
  · rw [h0]; exact fun h => hab ((sameExt_iff four_ring.diam).1 h.1)

end Witness

end

end MobilityMatters.Survey.Separation.Opaque.ThreeGrid
