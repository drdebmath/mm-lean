module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThreeLevels

@[expose] public section

/-!
# Mutual visibility with mobility faults: the hops of the third table, and `RunGeo` for its runs

Hub task 7216, after `HiddenRuleThreeLevels.lean` (#7199).  Source of the survey row: [Pramanick2026Mutual], publisher PDF, pp. 470-486;
Theorem 1 is on p. 486, mobility faults (a robot may stop moving at any time, and still looks and shows colours) are on pp. 472 and 474.
**This file is about our own table with our own hops, not the program of the paper.  The theorem of the paper is not treated here, and no
survey row is booked.**

#7199 bounds the restarts by `2 N` under the hypothesis `RunGeo` on the hops.  Here the hops are fixed, and `RunGeo` is proved for them.

## The hops, as functions of the snapshot

* The width `wid x` of a view: the least `|cr x a b| / dist x a` over the robots `a`, `b` in sight that are not on a line with the own
  point `x`.  That is a distance times the sine of an angle, so it is below every distance in sight that belongs to such a pair.
* C2, C3, C4 (`perpVec`): perpendicular to the line to the centre seen, length `wid / 16`.  The side is a sign that a robot without common
  coordinates cannot choose; all results hold for both.
* CZ (`hidLen`): along a line of the hop rule `ρ` of #7134 for the view, length the smaller of `wid / 16` and `margin ^ 2 * near / 128`.  If the
  rule allows several lines, all results hold for each of them.
* Both are the same hop in other coordinates (`perpVec_act`, `hidLen_act`), and they are not zero if two robots are seen in different
  directions (`perpVec_norm` with `wid_pos`; `hidLen_pos`).

**The factor is needed.**  Two hops can each be safe alone, at every stop, and make a block together: `two_safe_hops_block`.

## Why it works

* C2 to C4: the hop is bounded by the width of a view in which others may have moved already.  By `small_of_width` (#6909) it is still small against
  the positions at the start of the level, for robots seen or not, and `noNewBlock_of_small` treats all hops of the level together.
* CZ: a robot that takes HM saw nobody with HM, HW or HX, so nobody who had moved; so its view is that of the start of CZ (`hview_same`).
* `c` must see a robot that moved.  #7199 had this for a *balanced* `c`; but `c` can check only that it is *facing* (`facing_iff_seen`).  That
  is enough: `cert_of_facing`.
* The invariants of #7199 assume the geometry of the level, so colours and geometry are proved in one induction here (`LevC`, `CzC`).

## Status

| source | Lean name | status |
|---|---|---|
| own, item (1): the hops, other coordinates | `perpVec`, `hidLen`, `perpVec_act`, `hidLen_act` | DEFINED, PROVED |
| own, item (1): one Look, small against the start of the level | `perpVec_inner`, `small_of_wid` | PROVED (hypotheses: team not on a line; the others displaced by small amounts, or not at all) |
| own, item (2): two safe hops that make a block | `two_safe_hops_block` | PROVED |
| own, runs with these hops, stale Looks, mobility faults | `HopRun` (`Follows`) | DEFINED |
| own, items (2), (3): C2, C3, C4 | `levelGeo_of_hops` | PROVED (hypotheses: `HopRun`; `LevelStart`; only `c` shows a centre colour; not on a line at the start of the level) |
| own, items (2), (3): CZ | `czGeo_of_hops` | PROVED (hypotheses: `HopRun`, `OldKeeps`, `CZStart`; `c` facing and the team not on a line at the start of CZ) |
| own, item (4): not on a line | in `cov_run`, `Cov.nl` | PROVED up to the first stop (`StopAt`); after it OPEN |
| own, item (5): the run | `runGeo_of_hops` | PROVED (hypotheses: `HopRun`, `OldClean`, `OldKeeps`, `Begin3`): `RunGeo` for the run, or for the run stopped at the first `StopAt` |
| own, at most `2 N` restarts | `restartsBounded_of_hops` | PROVED (same hypotheses; none on the geometry after time 0) |
| own, a run with a restart | `ex_run`, `ex_restart`, `ex_runGeo` | PROVED: all hypotheses hold and there is a restart; **nobody moves in it** (all robots are dead from the start) |
| p. 486 Theorem 1, the row | none here | STATED ONLY elsewhere |

`StopAt F`: `c` shows E0 or CE at `F`, or C1 at every time from `F` on.  No restart follows.  `RunGeo` for the whole run is not shown in that case,
since it asks that the team is never on a line, and nothing is known here about the moves after E0 and CE.

## What is assumed about a run, and what is open

* `HopRun` is our own description of a run.  **It is not shown that the runs of the plane engine for a program with this table are
  `HopRun`s**; there is no program yet.  It says: colours as in `Run3`; a robot that takes VM or HM goes to the target for the Look that gave it this
  colour, on the segment, without going back, and may stop anywhere or never move; `c` judges 'facing' from its Look.
* `OldClean`, `OldKeeps`: properties of the rule for the start and the free levels.  No rule of a solver is shown to have them.
* `Begin3`: the state at time 0 (`c` at C1, those who see `c` at NF, the others at NF, NX, HU, HD, not on a line).
* An example in which robots really move is not given.
* Open: the free levels after E0, `ThreeHops`, the program, the assembly.

Test, not a proof: 598 random levels C2 to C4 in exact fractions (own script; 4 to 8 robots, stale Looks, stops anywhere) had no new block and no loss of
sight with the factor 1/16; with 99/100 a triple of robots changed its side in 185 of them.
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThree

open MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleTwo
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop (Sim dirOf lin_sub)
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign
  (HObs hact hview MirrorNormal front_ray mem_hview wedge_zero_of_perp eq_smul_of_wedge)

attribute [local simp] ColZ ColVZ ColS ColA ColK ColB ColW ColL IsV3 ColU ColO

/-! ## The width of a view -/

/-- The least element of a finite set, 0 for the empty set. -/
noncomputable def least (S : Finset ℝ) : ℝ := if h : S.Nonempty then S.min' h else 0

theorem least_le {S : Finset ℝ} {a : ℝ} (h : a ∈ S) : least S ≤ a := by
  unfold least; rw [dite_eq_left ⟨a, h⟩]; exact S.min'_le a h

theorem least_mem {S : Finset ℝ} (h : S.Nonempty) : least S ∈ S := by
  unfold least; rw [dite_eq_left h]; exact S.min'_mem h

theorem least_nonneg {S : Finset ℝ} (h : ∀ a ∈ S, 0 ≤ a) : 0 ≤ least S := by
  by_cases hS : S.Nonempty
  · exact h _ (least_mem hS)
  · unfold least; rw [dite_eq_right hS]

theorem least_image {S : Finset ℝ} {r : ℝ} (hr : 0 < r) : least (S.image fun a => r * a) = r * least S := by
  by_cases hS : S.Nonempty
  · refine le_antisymm (least_le (Finset.mem_image_of_mem _ (least_mem hS))) ?_
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 (least_mem (hS.image fun a => r * a))
    rw [← e]; exact mul_le_mul_of_nonneg_left (least_le ha) hr.le
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS, least]

open scoped Classical in
/-- For two robots `a`, `b` in sight that are not on a line with the own point: the distance of the own point's line to `a` from
`b`, that is, the distance to `b` times the sine of the angle between `a` and `b`. -/
noncomputable def sides (x : HObs) : Finset ℝ :=
  ((x.2 ×ˢ x.2).filter fun q => cr x.1 q.1 q.2 ≠ 0).image fun q => |cr x.1 q.1 q.2| / dist x.1 q.1

/-- **The width of a view**: the least of these numbers, 0 if the view is on a line. -/
noncomputable def wid (x : HObs) : ℝ := least (sides x)

/-- The least distance to a robot in sight. -/
noncomputable def near (x : HObs) : ℝ := least (x.2.image fun a => dist x.1 a)

theorem mem_sides {x : HObs} {t : ℝ} : t ∈ sides x ↔ ∃ a ∈ x.2, ∃ b ∈ x.2, cr x.1 a b ≠ 0 ∧ |cr x.1 a b| / dist x.1 a = t := by
  classical
  simp only [sides, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, e⟩; exact ⟨a, ha, b, hb, h, e⟩
  · rintro ⟨a, ha, b, hb, h, e⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, h⟩, e⟩

theorem dist_pos_of_cr {a b p : P} (h : cr p a b ≠ 0) : 0 < dist p a :=
  dist_pos.2 fun e => h (by simp [cr, e, wedge])

theorem wid_nonneg (x : HObs) : 0 ≤ wid x := least_nonneg fun t ht => by
  obtain ⟨a, -, b, -, -, rfl⟩ := mem_sides.1 ht
  positivity

/-- The width is positive as soon as two robots are seen in different directions. -/
theorem wid_pos {x : HObs} (h : ∃ a ∈ x.2, ∃ b ∈ x.2, cr x.1 a b ≠ 0) : 0 < wid x := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨a', -, b', -, h', e⟩ := mem_sides.1 (least_mem ⟨_, mem_sides.2 ⟨a, ha, b, hb, h, rfl⟩⟩)
  unfold wid; rw [← e]; exact div_pos (abs_pos.2 h') (dist_pos_of_cr h')

theorem wid_le {x : HObs} {a b : P} (ha : a ∈ x.2) (hb : b ∈ x.2) (h : cr x.1 a b ≠ 0) : wid x * dist x.1 a ≤ |cr x.1 a b| :=
  (le_div_iff₀ (dist_pos_of_cr h)).1 (least_le (mem_sides.2 ⟨a, ha, b, hb, h, rfl⟩))

theorem near_nonneg (x : HObs) : 0 ≤ near x := least_nonneg fun t ht => by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ht
  exact dist_nonneg

theorem near_le {x : HObs} {a : P} (ha : a ∈ x.2) : near x ≤ dist x.1 a := least_le (Finset.mem_image_of_mem _ ha)

/-- Another unit of length changes the width by the same factor, a reflection does not change it. -/
theorem wid_act {g : P ≃ᵃ[ℝ] P} {r : ℝ} (h : Sim g r) (x : HObs) : wid (hact g x) = r * wid x := by
  have hr := h.pos
  unfold wid
  rw [← least_image hr]
  congr 1
  have key : ∀ a b, |cr (g x.1) (g a) (g b)| / dist (g x.1) (g a) = r * (|cr x.1 a b| / dist x.1 a) := fun a b => by
    rw [h.abs_cr, h.dist, sq, mul_assoc, mul_div_mul_left _ _ hr.ne', mul_div_assoc]
  ext t
  rw [mem_sides, Finset.mem_image]
  constructor
  · rintro ⟨a', ha, b', hb, hc, e⟩
    obtain ⟨a, ha1, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb1, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨_, mem_sides.2 ⟨a, ha1, b, hb1, h.cr_ne hc, rfl⟩, by rw [← e]; exact (key a b).symm⟩
  · rintro ⟨_, ht, rfl⟩
    obtain ⟨a, ha, b, hb, hc, rfl⟩ := mem_sides.1 ht
    refine ⟨g a, Finset.mem_image_of_mem _ ha, g b, Finset.mem_image_of_mem _ hb, fun h0 => ?_, key a b⟩
    have := h.abs_cr x.1 a b
    change cr (g x.1) (g a) (g b) = 0 at h0
    rw [h0, abs_zero, zero_eq_mul] at this
    exact this.elim (pow_ne_zero 2 hr.ne') (abs_pos.2 hc).ne'

theorem near_act {g : P ≃ᵃ[ℝ] P} {r : ℝ} (h : Sim g r) (x : HObs) : near (hact g x) = r * near x := by
  unfold near
  rw [← least_image h.pos]
  congr 1
  simp only [hact, Finset.image_image]
  exact Finset.image_congr fun a _ => h.dist _ _

/-! ## The two hops -/

/-- The vector turned by a right angle. -/
noncomputable def turn (u : P) : P := !₂[-u 1, u 0]

theorem inner_turn (u : P) : inner ℝ (turn u) u = 0 := by
  simp [turn, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem norm_turn (u : P) : ‖turn u‖ = ‖u‖ := by
  have h : ‖turn u‖ ^ 2 = ‖u‖ ^ 2 := by rw [norm_sq_coord, norm_sq_coord]; simp [turn]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- **The hop at C2, C3, C4** from the view `x` with the centre at `q`: perpendicular to the line to `q`, of length one sixteenth of the
width.  The sign `σ` is the side; a robot without a common orientation cannot choose it. -/
noncomputable def perpVec (σ : ℝ) (x : HObs) (q : P) : P := (σ * (wid x / 16) * ‖q - x.1‖⁻¹) • turn (q - x.1)

/-- **The length of the hop of a hidden robot at CZ**: at most one sixteenth of the width and `margin ^ 2 / 128` of the least distance in
sight.  Its direction is a line of the hop rule `ρ` for the view. -/
noncomputable def hidLen (ρ : HopRule) (x : HObs) : ℝ := min (wid x / 16) (ρ.margin x ^ 2 * near x / 128)

theorem perpVec_inner (σ : ℝ) (x : HObs) (q : P) : inner ℝ (perpVec σ x q) (x.1 - q) = 0 := by
  rw [← neg_sub q, inner_neg_right, perpVec, inner_smul_left, inner_turn, mul_zero, neg_zero]

theorem abs_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp

theorem perpVec_norm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : HObs} {q : P} (hq : q ≠ x.1) : ‖perpVec σ x q‖ = wid x / 16 := by
  have h : 0 < ‖q - x.1‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
  have w := wid_nonneg x
  rw [perpVec, norm_smul, norm_turn, Real.norm_eq_abs, abs_mul, abs_mul, abs_sign hσ, abs_of_nonneg (by positivity : 0 ≤ wid x / 16),
    abs_of_nonneg (by positivity : 0 ≤ ‖q - x.1‖⁻¹)]
  field_simp

theorem hidLen_nonneg (ρ : HopRule) (x : HObs) : 0 ≤ hidLen ρ x :=
  le_min (by have := wid_nonneg x; positivity) (by have := near_nonneg x; positivity)

/-- The hidden hop is a real one if two robots are seen in different directions. -/
theorem hidLen_pos (ρ : HopRule) {x : HObs} (h : ∃ a ∈ x.2, ∃ b ∈ x.2, cr x.1 a b ≠ 0) (h0 : x.1 ∉ x.2) : 0 < hidLen ρ x := by
  have hm := (ρ.pos x h).1
  have hw := wid_pos h
  obtain ⟨a, ha, -⟩ := h
  have hn : 0 < near x := by
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 (least_mem ⟨_, Finset.mem_image_of_mem (fun a => dist x.1 a) ha⟩)
    unfold near; rw [← e]; exact dist_pos.2 fun q => h0 (q ▸ hb)
  exact lt_min (by positivity) (by positivity)

/-- In the plane two vectors of equal length that are perpendicular to one vector are equal up to sign. -/
theorem eq_turn {u w : P} (hu : u ≠ 0) (h : inner ℝ w u = 0) (hn : ‖w‖ = ‖u‖) : w = turn u ∨ w = -turn u := by
  have h1 : w 0 * u 0 + w 1 * u 1 = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h; linarith
  have h2 : w 0 ^ 2 + w 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by rw [← norm_sq_coord, ← norm_sq_coord, hn]
  have h3 : 0 < u 0 ^ 2 + u 1 ^ 2 := by rw [← norm_sq_coord]; exact pow_pos (norm_pos_iff.2 hu) 2
  have h4 : (w 1 * u 0 - w 0 * u 1 - (u 0 ^ 2 + u 1 ^ 2)) * (w 1 * u 0 - w 0 * u 1 + (u 0 ^ 2 + u 1 ^ 2)) = 0 := by
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * h2 - (w 0 * u 0 + w 1 * u 1) * h1
  have key : ∀ e : ℝ, w 1 * u 0 - w 0 * u 1 = e * (u 0 ^ 2 + u 1 ^ 2) → w 0 = -(e * u 1) ∧ w 1 = e * u 0 := fun e he => by
    constructor <;> refine mul_right_cancel₀ h3.ne' ?_
    · linear_combination u 0 * h1 - u 1 * he
    · linear_combination u 1 * h1 + u 0 * he
  rcases mul_eq_zero.1 h4 with q | q
  · obtain ⟨a, b⟩ := key 1 (by linarith)
    left; ext i; fin_cases i <;> simp [turn, a, b]
  · obtain ⟨a, b⟩ := key (-1) (by linarith)
    right; ext i; fin_cases i <;> simp [turn, a, b]

/-- **The perpendicular hop is a rule for robots without common coordinates**: in other coordinates it is the same hop, up to the side. -/
theorem perpVec_act {g : P ≃ᵃ[ℝ] P} {r : ℝ} (h : Sim g r) (σ : ℝ) (x : HObs) {q : P} (hq : q ≠ x.1) :
    g.linear (perpVec σ x q) = perpVec σ (hact g x) (g q) ∨ g.linear (perpVec σ x q) = perpVec (-σ) (hact g x) (g q) := by
  have hr := h.pos
  have hu : q - x.1 ≠ 0 := sub_ne_zero.2 hq
  have e : g q - (hact g x).1 = g.linear (q - x.1) := (lin_sub g q x.1).symm
  have hu' : g.linear (q - x.1) ≠ 0 := fun h0 => by
    have := h.norm_lin (q - x.1)
    rw [h0, norm_zero, zero_eq_mul] at this
    exact this.elim hr.ne' (norm_ne_zero_iff.2 hu)
  have co : r * wid x / 16 * (r * ‖q - x.1‖)⁻¹ = wid x / 16 * ‖q - x.1‖⁻¹ := by
    have := (norm_pos_iff.2 hu).ne'
    field_simp
  unfold perpVec
  rw [e, wid_act h, h.norm_lin, map_smul, mul_assoc σ, mul_assoc σ, mul_assoc (-σ), co]
  rcases eq_turn hu' (by rw [h.inner_lin, inner_turn, mul_zero]) (by rw [h.norm_lin, h.norm_lin, norm_turn]) with t | t <;> rw [t]
  · exact Or.inl rfl
  · right; rw [neg_mul, neg_smul, smul_neg]

/-- **The hidden hop is a rule for robots without common coordinates.** -/
theorem hidLen_act (ρ : HopRule) {g : P ≃ᵃ[ℝ] P} {r : ℝ} (h : Sim g r) (x : HObs) {v : P} (hv : v ∈ ρ.line x) :
    dirOf g r v ∈ ρ.line (hact g x) ∧ g.linear (hidLen ρ x • v) = hidLen ρ (hact g x) • dirOf g r v := by
  have hr := h.pos
  obtain ⟨a, b⟩ := ρ.equiv g r x h
  refine ⟨b v hv, ?_⟩
  have e : hidLen ρ (hact g x) = r * hidLen ρ x := by
    unfold hidLen
    rw [wid_act h, near_act h, a, mul_min_of_nonneg _ _ hr.le]
    congr 1 <;> ring
  rw [e, map_smul, dirOf, smul_smul]
  congr 1
  field_simp

/-! ## A hop within the width is small against the start of the level -/

section Geometry

variable {k : ℕ} {s q : Config k} {c i : Fin k}

/-- **One hop on a stale or a current Look**: robot `i` stands at its place at the start `s` of the level, the others have been
displaced by small amounts, and `i` hops at most one sixteenth of the width of what it sees in `q`.  Then this is a small displacement
against `s`, for all robots, seen or not. -/
theorem small_of_wid (hs : NonLinear s) (hq : ∀ j, Small s j (q j)) (hi : q i = s i) {d : P} (hd : ‖d‖ ≤ wid (hview q i) / 16) :
    Small s i (s i + d) := by
  refine small_of_width hs hq hi (norm_nonneg d) (width_hidden fun j l sj sl h => ?_) (by simp)
  have m : ∀ j, SeesOpaque q i j → q j ≠ q i → q j ∈ (hview q i).2 := fun j hj hn =>
    mem_hview.2 ⟨j, fun e => hn (by rw [e]), hj, rfl⟩
  have h1 : q j ≠ q i := fun e => h (by simp [cr, e, wedge])
  have h2 : q l ≠ q i := fun e => h (by simp [cr, e, wedge])
  have := wid_le (m j sj h1) (m l sl h2) h
  change wid (hview q i) * dist (q i) (q j) ≤ |cr (q i) (q j) (q l)| at this
  nlinarith [mul_le_mul_of_nonneg_right hd (dist_nonneg (x := q i) (y := q j))]

/-- A robot that is stopped on its way has made a small displacement, too. -/
theorem small_frac {d : P} (h : Small s i (s i + d)) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) : Small s i (s i + r • d) := fun j l hc => by
  refine le_trans ?_ (h j l hc)
  rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg r0]
  have := mul_le_of_le_one_left (norm_nonneg d) r1
  gcongr

/-! ## A robot that is facing is not on the line of a hidden hop -/

/-- `not_mirrorNormal` for a robot that is only **facing**, which the robot itself can check (`facing_iff_seen`): no view has a mirror
whose normal is the line to it.  The proof is that of `not_mirrorNormal`. -/
theorem not_mirrorNormal_of_facing {z : Fin k} (hs : Function.Injective s) (hN : NonLinear s)
    (hb : Facing s c) (hz : c ≠ z) : ¬ MirrorNormal (hview s z) (s c - s z) := by
  rintro ⟨g, r, hg, hx, hv, w, hw, hgw⟩
  have he : s c - s z ≠ 0 := sub_ne_zero.2 (hs.ne hz)
  have hr : r = 1 := by
    have h1 := hg.norm_lin w
    rw [hgw] at h1
    have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
    nlinarith
  subst hr
  have gz : g (s z) = s z := congrArg Prod.fst hx
  have gV : ∀ p ∈ (hview s z).2, g p ∈ (hview s z).2 := fun p hp => by
    have h1 : (hview s z).2.image g = (hview s z).2 := congrArg Prod.snd hx
    rw [← h1]; exact Finset.mem_image_of_mem _ hp
  have ew : inner ℝ w (s c - s z) = 0 := by
    have h1 := hg.inner_lin w (s c - s z)
    rw [hgw, hv, inner_neg_right] at h1
    linarith
  obtain ⟨A, hA⟩ : ∃ A : P → ℝ, ∀ p, A p = inner ℝ (s c - s z) (p - s z) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : P → ℝ, ∀ p, B p = inner ℝ w (p - s z) := ⟨_, fun _ => rfl⟩
  have lin : ∀ p, g p - s z = g.linear (p - s z) := fun p => by rw [lin_sub, gz]
  have gA : ∀ p, A (g p) = -A p := fun p => by
    have h1 := hg.inner_lin (s c - s z) (p - s z)
    rw [hv, inner_neg_left, ← lin] at h1
    rw [hA, hA]; linarith
  have gB : ∀ p, B (g p) = B p := fun p => by
    have h1 := hg.inner_lin w (p - s z)
    rw [hgw, ← lin] at h1
    rw [hB, hB]; linarith
  have off : ((hview s z).2.filter fun p => B p ≠ 0).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
    have h1 : ∀ j, inner ℝ w (s j - s z) = 0 := fun j => by
      by_cases hj : j = z
      · rw [hj, sub_self, inner_zero_right]
      · obtain ⟨m, hm, hvm, q, hq, -, e⟩ := front_ray hs hj
        have h2 := not_not.1 (h0 (mem_hview.2 ⟨m, hm, hvm, rfl⟩))
        rw [hB, e, inner_smul_right] at h2
        exact (mul_eq_zero.1 h2).resolve_left hq.ne'
    obtain ⟨a, b, d, hne⟩ := hN
    have h2 : ∀ i j, inner ℝ w (s i - s j) = 0 := fun i j => by
      rw [show s i - s j = (s i - s z) - (s j - s z) by abel, inner_sub_right, h1, h1, sub_zero]
    exact hne (wedge_zero_of_perp hw (h2 _ _) (h2 _ _))
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun p => |A p| / |B p|) off
  obtain ⟨p, hp, hBp, hAp, hmax⟩ : ∃ p ∈ (hview s z).2, B p ≠ 0 ∧ A p ≤ 0 ∧
      ∀ q ∈ (hview s z).2, B q ≠ 0 → |A q| / |B q| ≤ |A p| / |B p| := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    rcases le_total (A p) 0 with h | h
    · exact ⟨p, h1, h2, h, fun q hq hq' => hmax q (Finset.mem_filter.2 ⟨hq, hq'⟩)⟩
    · refine ⟨g p, gV p h1, by rwa [gB], by rw [gA]; linarith, fun q hq hq' => ?_⟩
      rw [gA, gB, abs_neg]
      exact hmax q (Finset.mem_filter.2 ⟨hq, hq'⟩)
  obtain ⟨i, hi, -, rfl⟩ := mem_hview.1 hp
  have hic : i ≠ c := fun e => hBp (by rw [e, hB, ew])
  obtain ⟨o, ho⟩ := hb i hic
  obtain ⟨-, t, ht, e⟩ := sbtw_iff_opp.1 ho
  have e1 : s o - s z = (1 + t) • (s c - s z) - t • (s i - s z) := by
    rw [← sub_add_sub_cancel (s o) (s c) (s z), e]; module
  have hE : 0 < inner ℝ (s c - s z) (s c - s z) := real_inner_self_pos.2 he
  have Al : A (s o) = (1 + t) * inner ℝ (s c - s z) (s c - s z) - t * A (s i) := by
    rw [hA, hA, e1, inner_sub_right, inner_smul_right, inner_smul_right]
  have Bl : B (s o) = -(t * B (s i)) := by
    rw [hB, hB, e1, inner_sub_right, inner_smul_right, inner_smul_right, ew]; ring
  have hlz : o ≠ z := fun h => by
    have h1 : B (s o) = 0 := by rw [h, hB, sub_self, inner_zero_right]
    rw [Bl, neg_eq_zero] at h1
    exact (mul_ne_zero ht.ne' hBp) h1
  obtain ⟨m, hm, hvm, q, hq, -, e2⟩ := front_ray hs hlz
  have Am : A (s m) = q * A (s o) := by rw [hA, hA, e2, inner_smul_right]
  have Bm : B (s m) = q * B (s o) := by rw [hB, hB, e2, inner_smul_right]
  have pB : 0 < |B (s i)| := abs_pos.2 hBp
  have aB : |B (s m)| = q * (t * |B (s i)|) := by
    rw [Bm, Bl, abs_mul, abs_neg, abs_mul, abs_of_pos hq, abs_of_pos ht]
  have pBm : 0 < |B (s m)| := by rw [aB]; positivity
  have h1 := hmax _ (mem_hview.2 ⟨m, hm, hvm, rfl⟩) (abs_pos.1 pBm)
  have pA : 0 < A (s o) := by rw [Al]; nlinarith
  rw [div_le_div_iff₀ pBm pB, aB, Am, abs_mul, abs_of_pos hq, abs_of_pos pA, abs_of_nonpos hAp] at h1
  have h2 : A (s o) ≤ t * -A (s i) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hq pB)
    calc _ = q * A (s o) * |B (s i)| := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  rw [Al] at h2
  nlinarith

/-- A line of the hop rule is not the line to a facing robot. -/
theorem facing_wedge (ρ : HopRule) {z : Fin k} (hs : Function.Injective s) (hN : NonLinear s) (hb : Facing s c) (hz : c ≠ z)
    {v : P} (hv : v ∈ ρ.line (hview s z)) (hm : 0 < ρ.margin (hview s z)) : wedge v (s c - s z) ≠ 0 := by
  intro h0
  obtain ⟨m, m1, m2, r, hr, -, e⟩ := front_ray hs hz
  rcases ρ.clear _ v hv (s m) (mem_hview.2 ⟨m, m1, m2, rfl⟩) with h | ⟨-, g, a, h3, h4, h5, h6⟩
  · change _ * dist (s m) (s z) ≤ |wedge v (s m - s z)| at h
    rw [e, wedge_smul_right, h0, mul_zero, abs_zero] at h
    exact absurd h (not_le.2 (mul_pos hm (dist_pos.2 (hs.ne m1))))
  · refine not_mirrorNormal_of_facing hs hN hb hz ⟨g, a, h3, h4, ?_, h6⟩
    rw [eq_smul_of_wedge (ρ.unit _ v hv) h0, map_smul, h5, smul_neg]

/-- **If a hidden round moves a robot, `c` sees a robot that moved**, for a facing `c` (`cert_of_ruleHop` asks for a balanced one). -/
theorem cert_of_facing (ρ : HopRule) {s' : Config k} (hs : Function.Injective s) (hs' : Function.Injective s') (hN : NonLinear s)
    (hb : Facing s c) (hc : s' c = s c) (hB : NoNewBlock s s') (hop : ∀ i, s' i = s i ∨ ∃ v ∈ ρ.line (hview s i),
      0 < ρ.margin (hview s i) ∧ ∃ δ : ℝ, s' i = s i + δ • v) {m : Fin k}
    (hm : s' m ≠ s m) : ∃ l, l ≠ c ∧ s' l ≠ s l ∧ SeesOpaque s' l c := by
  have hmc : m ≠ c := fun e => hm (by rw [e]; exact hc)
  obtain ⟨l, hl, hsee, r, r0, r1, e⟩ := exists_seen s' (hs'.ne hmc.symm)
  have hlc : l ≠ c := fun q => hl (by rw [q])
  by_cases h : s' l = s l
  · exfalso
    have hlm : l ≠ m := fun q => hm (q ▸ h)
    have r2 : r < 1 := lt_of_le_of_ne r1 fun q => hlm (hs' (by rw [q, one_smul] at e; exact sub_left_injective e))
    have h1 : Sbtw ℝ (s' c) (s' l) (s' m) := by
      refine sbtw_iff_mem_image_Ioo_and_ne.2 ⟨?_, hs'.ne hmc.symm⟩
      rw [← openSegment_eq_image_lineMap, openSegment_eq_image']
      exact ⟨r, ⟨r0, r2⟩, by simp only [← e]; abel⟩
    have m2 := (sbtw_iff_mem_image_Ioo_and_ne.1 (hB c l m h1)).1
    rw [← openSegment_eq_image_lineMap, openSegment_eq_image'] at m2
    obtain ⟨q, -, e2⟩ := m2
    have e2' : s l - s c = q • (s m - s c) := by
      have : s l = s c + q • (s m - s c) := e2.symm
      rw [this]; abel
    rcases hop m with a | ⟨v, hv, hmar, δ, e3⟩
    · exact hm a
    have δ0 : δ ≠ 0 := fun q => hm (by rw [e3, q, zero_smul, add_zero])
    have E : r • (s' m - s c) = q • (s m - s c) := by rw [← e2', ← h, ← hc]; exact e.symm
    have f : (r * δ) • v = (q - r) • (s m - s c) := by
      rw [sub_smul, ← E, e3]; module
    refine facing_wedge ρ hs hN hb hmc.symm hv hmar (mul_left_cancel₀ (mul_ne_zero r0.ne' δ0) ?_)
    have g0 := congrArg (fun x : P => x 0) f
    have g1 := congrArg (fun x : P => x 1) f
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at g0 g1
    simp only [wedge, PiLp.sub_apply]
    linear_combination (s c 1 - s m 1) * g0 - (s c 0 - s m 0) * g1
  · exact ⟨l, hlc, h, sees_swap hsee⟩

/-- **A robot that sees nobody who moved has the view of the beginning**, if what it saw then is still in sight. -/
theorem hview_same {p : Fin k} (hs : Function.Injective s) (hp : q p = s p)
    (h1 : ∀ l, l ≠ p → SeesOpaque s p l → SeesOpaque q p l) (h2 : ∀ l, l ≠ p → SeesOpaque q p l → q l = s l) :
    hview q p = hview s p := by
  refine Prod.ext hp (Finset.ext fun y => ?_)
  rw [mem_hview, mem_hview]
  constructor
  · rintro ⟨l, l1, l2, rfl⟩
    refine ⟨l, l1, ?_, (h2 l l1 l2).symm⟩
    obtain ⟨m, m1, m2, r, r0, r1, e⟩ := exists_seen s (hs.ne l1.symm)
    have mp : m ≠ p := fun e => m1 (by rw [e])
    by_cases ml : m = l
    · exact ml ▸ m2
    exfalso
    have r2 : r < 1 := lt_of_le_of_ne r1 fun a => ml (hs (by rw [a, one_smul] at e; exact sub_left_injective e))
    refine l2 m mp ml ?_
    rw [h2 m mp (h1 m mp m2), hp, h2 l l1 l2, openSegment_eq_image']
    exact ⟨r, ⟨r0, r2⟩, by simp only [← e]; abel⟩
  · rintro ⟨l, l1, l2, rfl⟩
    exact ⟨l, l1, h1 l l1 l2, h2 l l1 (h1 l l1 l2)⟩

end Geometry

/-! ## Two hops, each safe alone, that make a block together -/

section TwoHops

theorem noNewBlock_of_cr {s s' : Config 3} (h : cr (s' 0) (s' 1) (s' 2) ≠ 0) : NoNewBlock s s' := by
  intro i j l hb
  exfalso
  obtain ⟨hij, t, -, e⟩ := sbtw_iff_opp.1 hb
  have h1 : i ≠ j := fun e => hij (by rw [e])
  have h2 : j ≠ l := fun e => hb.2.2 (by rw [e])
  have h3 : i ≠ l := fun e => hb.left_ne_right (by rw [e])
  have e0 := congrArg (fun x : P => x 0) e
  have e1 := congrArg (fun x : P => x 1) e
  simp only [PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
  refine h ?_
  simp only [cr, wedge, PiLp.sub_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at h1 h2 h3 e0 e1 ⊢ <;> grind

/-- The three robots `c`, `p`, `q`, with `p` moved up by `8 a / 9` and `q` moved by `b` times `(1/8, -1/4)`. -/
noncomputable def pairPos (a b : ℝ) : Config 3 := ![!₂[0, 0], !₂[4, 8 / 9 * a], !₂[1 + b / 8, 1 / 2 - b / 4]]

/-- **Two hops, each safe alone, that make a block together.**  Both are perpendicular to the line to `c`.  If only one of the robots
moves, there is no block wherever it is stopped; if both make their hop, `q` is strictly between `c` and `p`.  So it is not enough that
a hop is shorter than what would make a block with the others at rest. -/
theorem two_safe_hops_block : PerpHop (pairPos 0 0) (pairPos 1 1) 0 1 ∧ PerpHop (pairPos 0 0) (pairPos 1 1) 0 2 ∧
    (∀ a, 0 ≤ a → a ≤ 1 → NoNewBlock (pairPos 0 0) (pairPos a 0)) ∧ (∀ b, 0 ≤ b → b ≤ 1 → NoNewBlock (pairPos 0 0) (pairPos 0 b)) ∧
    ¬ NoNewBlock (pairPos 0 0) (pairPos 1 1) := by
  refine ⟨?_, ?_, fun a a0 a1 => noNewBlock_of_cr ?_, fun b b0 b1 => noNewBlock_of_cr ?_, fun h => ?_⟩
  · simp [PerpHop, pairPos, PiLp.inner_apply, Fin.sum_univ_two]
  · simp [PerpHop, pairPos, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  · simp [pairPos, cr, wedge]; intro h; linarith
  · simp [pairPos, cr, wedge]; intro h; linarith
  · have h1 : Sbtw ℝ (pairPos 1 1 0) (pairPos 1 1 2) (pairPos 1 1 1) := by
      refine sbtw_iff_opp.2 ⟨fun e => ?_, 23 / 9, by norm_num, ?_⟩
      · have := congrArg (fun x : P => x 1) e
        simp [pairPos] at this; norm_num at this
      · ext i; fin_cases i <;> simp [pairPos] <;> norm_num
    obtain ⟨-, t, -, e⟩ := sbtw_iff_opp.1 (h 0 2 1 h1)
    have e0 := congrArg (fun x : P => x 0) e
    have e1 := congrArg (fun x : P => x 1) e
    simp [pairPos] at e0 e1
    linarith

end TwoHops

/-! ## Runs whose hops are the hops of the rule -/

section Hops

variable {k : ℕ} {old : Col3 → Finset Col3 → Col3 × Hop3} {pos : ℕ → Config k} {col : ℕ → Fin k → Col3} {c : Fin k}

/-- **A hop with mobility faults**: after time `t`, as long as it shows the hop colour `x` (and at the first time after that), robot `i`
is on the segment from its place at time `t` to the target `d` further, and it does not go back.  It may be stopped at any point (`lam`
constant from some time on), or never move (`lam = 0`). -/
def Follows (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (x : Col3) (t : ℕ) (i : Fin k) (d : P) : Prop :=
  ∃ lam : ℕ → ℝ, Monotone lam ∧ (∀ u, 0 ≤ lam u ∧ lam u ≤ 1) ∧
    ∀ e, t < e → (∀ u, t < u → u < e → col u i = x) → pos e i = pos t i + lam e • d

/-- **A run of the third table with its hops**, stale Looks and mobility faults.  `perp`: a robot that takes VM has the target `perpVec`
for the Look from which it took VM, about a robot in sight that showed a centre colour.  `hidden`: a robot that takes HM has the target
given by `hidLen` and a line of the hop rule `ρ`, for the Look from which it took HM.  `face`: `c` finds itself 'not facing' exactly if
it was not facing at its Look. -/
structure HopRun (ρ : HopRule) (old : Col3 → Finset Col3 → Col3 × Hop3) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3)
    (c : Fin k) : Prop where
  run : Run3 old pos col c
  perp : ∀ t i, i ≠ c → col t i ≠ .vm → col (t + 1) i = .vm → ∃ ℓ, LookAt old pos col ℓ t i .vm ∧
    ∃ g, g ≠ i ∧ SeesOpaque (pos ℓ) i g ∧ isCen (col ℓ g) = true ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Follows pos col .vm t i (perpVec σ (hview (pos ℓ) i) (pos ℓ g))
  hidden : ∀ t i, i ≠ c → col t i ≠ .hm → col (t + 1) i = .hm → ∃ ℓ, LookAt old pos col ℓ t i .hm ∧
    ∃ v ∈ ρ.line (hview (pos ℓ) i), Follows pos col .hm t i (hidLen ρ (hview (pos ℓ) i) • v)
  face : ∀ t, col (t + 1) c = col t c ∨ ∃ nf, ∃ ℓ ≤ t, (∀ u, ℓ ≤ u → u ≤ t → col u c = col t c) ∧
    (nf = true ↔ ¬ Facing (pos ℓ) c) ∧ col (t + 1) c = (centreRule nf (col t c) (view (pos ℓ) (col ℓ) c)).1

/-- From `T` to `t` robot `i` has made at most one hop, by a part of a vector with the property `Q`, and it did not go back.  The last
clause carries the hop on while the colour is the hop colour `x`. -/
def Path (x : Col3) (Q : P → Prop) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (T t : ℕ) (i : Fin k) : Prop :=
  ∃ d : P, ∃ lam : ℕ → ℝ, (d = 0 ∨ Q d) ∧ Monotone lam ∧ (∀ u, 0 ≤ lam u ∧ lam u ≤ 1) ∧
    (∀ u, T ≤ u → u ≤ t → pos u i = pos T i + lam u • d) ∧
    (col t i = x → ∀ e, t ≤ e → (∀ u, t ≤ u → u < e → col u i = x) → pos e i = pos T i + lam e • d)

variable {x : Col3} {Q : P → Prop} {T t : ℕ} {i : Fin k}

theorem path_start (hx : col T i ≠ x) : Path x Q pos col T T i :=
  ⟨0, fun _ => 0, Or.inl rfl, monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩,
    fun u h1 h2 => by rw [le_antisymm h2 h1]; simp, fun h => absurd h hx⟩

theorem Path.step (h : Path x Q pos col T t i) (h1 : col (t + 1) i = x → col t i = x)
    (h2 : col t i ≠ x → pos (t + 1) i = pos t i) (Tt : T ≤ t) : Path x Q pos col T (t + 1) i := by
  obtain ⟨d, lam, hd, mono, bd, a, b⟩ := h
  by_cases hx : col t i = x
  · refine ⟨d, lam, hd, mono, bd, fun u u1 u2 => ?_, fun _ e e1 e2 => b hx e (by omega) fun u u1 u2 => ?_⟩
    · rcases Nat.le_succ_iff.1 u2 with u3 | rfl
      · exact a u u1 u3
      · exact b hx _ (by omega) fun u u1 u2 => by rw [show u = t by omega]; exact hx
    · rcases u1.eq_or_lt with rfl | u3
      · exact hx
      · exact e2 u u3 u2
  · refine ⟨d, fun u => lam (min u t), hd, fun u v uv => mono (min_le_min_right t uv), fun u => bd _, fun u u1 u2 => ?_,
      fun q => absurd (h1 q) hx⟩
    dsimp only
    rcases Nat.le_succ_iff.1 u2 with u3 | rfl
    · rw [min_eq_left u3]; exact a u u1 u3
    · rw [min_eq_right t.le_succ, Nat.succ_eq_add_one, h2 hx]; exact a t Tt le_rfl

theorem path_hop {d : P} (h : ∀ u, T ≤ u → u ≤ t → pos u i = pos T i) (Tt : T ≤ t) (F : Follows pos col x t i d) (hd : Q d) :
    Path x Q pos col T (t + 1) i := by
  obtain ⟨lam, mono, bd, a⟩ := F
  have ht := h t Tt le_rfl
  refine ⟨d, fun u => if u ≤ t then 0 else lam u, Or.inr hd, fun u v uv => ?_, fun u => ?_, fun u u1 u2 => ?_, fun hx e e1 e2 => ?_⟩
  · dsimp only
    split_ifs with q1 q2
    · exact le_rfl
    · exact (bd v).1
    · omega
    · exact mono uv
  · dsimp only
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact bd u
  · dsimp only
    split_ifs with q
    · rw [zero_smul, add_zero]; exact h u u1 q
    · obtain rfl : u = t + 1 := by omega
      rw [← ht]; exact a _ (by omega) fun u u1 u2 => by omega
  · dsimp only
    rw [ite_eq_right (by omega), ← ht]
    exact a e (by omega) fun u u1 u2 => e2 u u1 u2

/-- No return. -/
theorem Path.once (h : Path x Q pos col T t i) {u : ℕ} (h1 : T ≤ u) (h2 : u ≤ t) (e : pos t i = pos T i) : pos u i = pos T i := by
  obtain ⟨d, lam, -, mono, bd, a, -⟩ := h
  have := a t (h1.trans h2) le_rfl
  rw [e, left_eq_add, smul_eq_zero] at this
  rw [a u h1 h2]
  rcases this with q | q
  · rw [le_antisymm (q ▸ mono h2) (bd u).1, zero_smul, add_zero]
  · rw [q, smul_zero, add_zero]

theorem Path.disp (h : Path x Q pos col T t i) (h1 : T ≤ t) :
    ∃ d : P, ∃ r : ℝ, (d = 0 ∨ Q d) ∧ 0 ≤ r ∧ r ≤ 1 ∧ pos t i = pos T i + r • d := by
  obtain ⟨d, lam, hd, -, bd, a, -⟩ := h
  exact ⟨d, lam t, hd, (bd t).1, (bd t).2, a t h1 le_rfl⟩

/-! ## A level C2, C3 or C4: colours and geometry in one induction -/

/-- What a hop at C2, C3, C4 has to satisfy, against the positions `s` at the start of the level. -/
def PerpOk (s : Config k) (c i : Fin k) (d : P) : Prop := inner ℝ d (s i - s c) = 0 ∧ Small s i (s i + d)

/-- The invariant of a level C2, C3, C4 with its hops, at time `t`. -/
structure LevC (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (j : Fin 4) (T t : ℕ) : Prop where
  cen : pos t c = pos T c
  v : ∀ i, i ≠ c → SeesOpaque (pos T) i c →
    (col t i = done3 (j - 1) ∧ pos t i = pos T i) ∨ col t i = .vm ∨ col t i = done3 j
  o : ∀ i, i ≠ c → ¬ SeesOpaque (pos T) i c → ColO (col t i) ∧ pos t i = pos T i
  path : ∀ i, i ≠ c → SeesOpaque (pos T) i c → Path .vm (PerpOk (pos T) c i) pos col T t i

variable {j : Fin 4} {M : ℕ}

theorem LevC.calm (I : LevC pos col c j T t) (i : Fin k) (hi : i ≠ c) : calm (col t i) = true := by
  by_cases h : SeesOpaque (pos T) i c
  · rcases I.v i hi h with ⟨e, -⟩ | e | e <;> rw [e]
    · exact (done3_calm _).1
    · rfl
    · exact (done3_calm _).1
  · exact (I.o i hi h).1.calm

theorem LevC.disp (I : LevC pos col c j T t) (Tt : T ≤ t) (i : Fin k) :
    ∃ d : P, ∃ r : ℝ, (d = 0 ∨ PerpOk (pos T) c i d) ∧ 0 ≤ r ∧ r ≤ 1 ∧ pos t i = pos T i + r • d := by
  have z : pos t i = pos T i → ∃ d : P, ∃ r : ℝ, (d = 0 ∨ PerpOk (pos T) c i d) ∧ 0 ≤ r ∧ r ≤ 1 ∧ pos t i = pos T i + r • d :=
    fun e => ⟨0, 0, Or.inl rfl, le_rfl, zero_le_one, by rw [e]; simp⟩
  by_cases hc : i = c
  · exact z (hc ▸ I.cen)
  by_cases h : SeesOpaque (pos T) i c
  · exact (I.path i hc h).disp Tt
  · exact z (I.o i hc h).2

/-- All displacements of the level are small, also those of robots stopped on their way. -/
theorem LevC.small (I : LevC pos col c j T t) (Tt : T ≤ t) (i : Fin k) : Small (pos T) i (pos t i) := by
  obtain ⟨d, r, hd, r0, r1, e⟩ := I.disp Tt i
  rw [e]
  rcases hd with rfl | hd
  · rw [smul_zero, add_zero]; exact small_self _ _
  · exact small_frac hd.2 r0 r1

theorem LevC.keep (R : Run3 old pos col c) (hN : NonLinear (pos T)) (I : LevC pos col c j T t) (Tt : T ≤ t) {i l : Fin k}
    (h : SeesOpaque (pos T) i l) : SeesOpaque (pos t) i l :=
  sees_of_noNewBlock (R.inj t) (noNewBlock_of_small (R.inj T) hN (I.small Tt)) h

/-- A Look within the level (`levelLookV`, without the geometry as a hypothesis). -/
theorem LevC.lookV (R : Run3 old pos col c) (hN : NonLinear (pos T)) (hj : 0 < (j : ℕ)) {ℓ : ℕ} (I : LevC pos col c j T ℓ) (h1 : T ≤ ℓ)
    (hc : col ℓ c = .c j) (hi : i ≠ c) (hs : SeesOpaque (pos T) i c) {r : Col3} (hr : LookAt old pos col ℓ t i r) :
    r = col t i ∨ (col t i = done3 (j - 1) ∧ r = .vm) ∨ (col t i = .vm ∧ r = done3 j) := by
  have e := hr.eq
  have hx := hr.col_eq le_rfl hr.1
  have hv : col ℓ i = done3 (j - 1) ∨ col ℓ i = .vm ∨ col ℓ i = done3 j := (I.v i hi hs).imp_left And.left
  have old0 : isOld (col ℓ i) = false := by
    rcases hv with e | e | e <;> rw [e]
    · exact (done3_calm _).2.1
    · rfl
    · exact (done3_calm _).2.1
  rw [calm_c old0 (view_calm i I.calm hc) (mem_view.2 ⟨c, hi.symm, I.keep R hN h1 hs, hc⟩)] at e
  rw [hx] at e hv
  rcases hv with q | q | q <;> rw [q] at e ⊢
  · rcases atC_prev (S := view (pos ℓ) (col ℓ) i) hj with a | ⟨a, -⟩
    · exact Or.inl (e.trans a)
    · exact Or.inr (Or.inl ⟨rfl, e.trans a⟩)
  · exact Or.inr (Or.inr ⟨rfl, e.trans atC_vm⟩)
  · exact Or.inl (e.trans atC_done)

/-- A Look within the level by a robot that did not see `c` at its start (`levelLookO`, without the geometry as a hypothesis). -/
theorem LevC.lookO (R : Run3 old pos col c) (hN : NonLinear (pos T)) (hj : 0 < (j : ℕ)) {ℓ : ℕ} (I : LevC pos col c j T ℓ) (h1 : T ≤ ℓ)
    (hc : col ℓ c = .c j) (hi : i ≠ c) (hs : ¬ SeesOpaque (pos T) i c) {r : Col3} (hr : LookAt old pos col ℓ t i r) : ColO r := by
  have e := hr.eq
  have ho := (I.o i hi hs).1
  by_cases hsee : SeesOpaque (pos ℓ) i c
  · rw [calm_c ho.not_old (view_calm i I.calm hc) (mem_view.2 ⟨c, hi.symm, hsee, hc⟩), atC_o hj ho] at e
    rw [e]; simp
  · have hcalm := view_calm' (p := pos ℓ) I.calm hsee
    rw [calm_none ho.not_old hcalm] at e
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj T) hN hi
    have hg : col ℓ g ∈ view (pos ℓ) (col ℓ) i := mem_view.2 ⟨g, g2, I.keep R hN h1 g4, rfl⟩
    have hb : back (view (pos ℓ) (col ℓ) i) := by
      rcases I.v g g1 g3 with ⟨q, -⟩ | q | q
      · rcases done3_cases (j - 1) with q' | q' <;> rw [q, q'] at hg <;> tauto
      · rw [q] at hg; tauto
      · rcases done3_cases j with q' | q' <;> rw [q, q'] at hg <;> tauto
    rw [e]; exact (noCentre_o (old := old) ho hb (not_zz hcalm)).1.toO

theorem levC_step {ρ : HopRule} (H : HopRun ρ old pos col c) (hcen : ∀ t i, i ≠ c → isCen (col t i) = false)
    (S : LevelStart old pos col c j T) (hN : NonLinear (pos T)) (hj : 0 < (j : ℕ)) (Tt : T ≤ t)
    (lev : ∀ u, T ≤ u → u ≤ t → col u c = .c j) (IH : ∀ u, T ≤ u → u ≤ t → LevC pos col c j T u) : LevC pos col c j T (t + 1) := by
  have R := H.run
  have I := IH t Tt le_rfl
  have ne := done3_prev_ne j hj
  have nvm : ∀ i, done3 i ≠ .vm := fun i => by rcases done3_cases i with e | e <;> rw [e] <;> decide
  have V : ∀ i, i ≠ c → SeesOpaque (pos T) i c → col (t + 1) i = col t i ∨ (col t i = done3 (j - 1) ∧ col (t + 1) i = .vm) ∨
      (col t i = .vm ∧ col (t + 1) i = done3 j) := by
    intro i hi hs
    rcases R.look t hi with e | ⟨ℓ, hr⟩
    · exact Or.inl e
    rcases lt_or_ge ℓ T with hl | hl
    · refine Or.inl ((S.pendV ℓ hl i _ hi hs (hr.mono hl.le Tt)).trans ?_)
      rw [← hr.col_eq hl.le Tt]; exact (S.seers i hi hs).symm
    · exact (IH ℓ hl hr.1).lookV R hN hj hl (lev ℓ hl hr.1) hi hs hr
  refine ⟨?_, fun i hi hs => ?_, fun i hi hs => ⟨?_, ?_⟩, fun i hi hs => ?_⟩
  · rw [R.move t c (by rw [lev t Tt le_rfl]; rfl)]; exact I.cen
  · rcases V i hi hs with e | ⟨-, e⟩ | ⟨-, e⟩
    · rw [e]
      rcases I.v i hi hs with ⟨a, b⟩ | a
      · exact Or.inl ⟨a, by rw [R.move t i (by rw [a]; exact (done3_calm _).2.2)]; exact b⟩
      · exact Or.inr a
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · rcases R.look t hi with e | ⟨ℓ, hr⟩
    · rw [e]; exact (I.o i hi hs).1
    rcases lt_or_ge ℓ T with hl | hl
    · exact (S.pendO ℓ hl i _ hi hs (hr.mono hl.le Tt)).1
    · exact (IH ℓ hl hr.1).lookO R hN hj hl (lev ℓ hl hr.1) hi hs hr
  · rw [R.move t i (I.o i hi hs).1.not_hop]; exact (I.o i hi hs).2
  · have P := I.path i hi hs
    by_cases hop : col t i ≠ .vm ∧ col (t + 1) i = .vm
    · have hd : col t i = done3 (j - 1) := by
        rcases V i hi hs with e | ⟨e, -⟩ | ⟨e, -⟩
        · exact absurd (e.symm.trans hop.2) hop.1
        · exact e
        · exact absurd e hop.1
      have ht : ∀ u, T ≤ u → u ≤ t → col u i = done3 (j - 1) → pos u i = pos T i := fun u u1 u2 q => by
        rcases (IH u u1 u2).v i hi hs with ⟨-, a⟩ | a | a
        · exact a
        · exact absurd (q.symm.trans a) (nvm _)
        · exact absurd (q.symm.trans a) ne.symm
      obtain ⟨ℓ, hr, g, -, -, g3, σ, hσ, F⟩ := H.perp t i hi hop.1 hop.2
      obtain rfl : g = c := by
        by_contra q
        rw [hcen ℓ g q] at g3; exact absurd g3 (by decide)
      have hl : T ≤ ℓ := by
        by_contra q
        have q := not_le.1 q
        exact nvm _ (S.pendV ℓ q i _ hi hs (hr.mono q.le Tt)).symm
      have I' := IH ℓ hl hr.1
      have pi := ht ℓ hl hr.1 ((hr.col_eq le_rfl hr.1).trans hd)
      refine path_hop (fun u u1 u2 => P.once u1 u2 (ht t Tt le_rfl hd)) Tt F ⟨?_, ?_⟩
      · rw [← pi, ← I'.cen]; exact perpVec_inner σ (hview (pos ℓ) i) (pos ℓ g)
      · exact small_of_wid hN (I'.small hl) pi (perpVec_norm hσ ((R.inj ℓ).ne hi.symm)).le
    · refine P.step (fun q => by by_contra a; exact hop ⟨a, q⟩) (fun q => R.move t i ?_) Tt
      rcases I.v i hi hs with ⟨a, -⟩ | a | a
      · rw [a]; exact (done3_calm _).2.2
      · exact absurd a q
      · rw [a]; exact (done3_calm _).2.2

/-- **The invariant holds while `c` shows Cj, and one step longer**, with stale Looks and mobility faults. -/
theorem levC_of_hops {ρ : HopRule} (H : HopRun ρ old pos col c) (hcen : ∀ t i, i ≠ c → isCen (col t i) = false)
    (S : LevelStart old pos col c j T) (hN : NonLinear (pos T)) (hj : 0 < (j : ℕ)) (lev : ∀ u, T ≤ u → u ≤ M → col u c = .c j) :
    ∀ t, T ≤ t → t ≤ M + 1 → LevC pos col c j T t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1 h2
    rcases h1.eq_or_lt with rfl | h
    · exact ⟨rfl, fun i hi hs => Or.inl ⟨S.seers i hi hs, rfl⟩, fun i hi hs => ⟨S.hidden i hi hs, rfl⟩, fun i hi hs =>
        path_start (by rw [S.seers i hi hs]; rcases done3_cases (j - 1) with e | e <;> rw [e] <;> decide)⟩
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact levC_step H hcen S hN hj (by omega) (fun u u1 u2 => lev u u1 (by omega)) fun u u1 u2 => ih u (by omega) u1 (by omega)

theorem LevC.geo {ρ : HopRule} (H : HopRun ρ old pos col c) (hN : NonLinear (pos T))
    (I : ∀ t, T ≤ t → t ≤ M + 1 → LevC pos col c j T t) : LevelGeo pos c T (M + 1) := by
  refine ⟨fun t h1 h2 => noNewBlock_of_small (H.run.inj T) hN ((I t h1 h2).small h1), fun t h1 h2 i => ?_, fun u t i h1 h2 h3 e => ?_, hN⟩
  · obtain ⟨d, r, hd, -, -, e⟩ := (I t h1 h2).disp h1 i
    unfold PerpHop
    rw [e, add_sub_cancel_left, inner_smul_left]
    rcases hd with rfl | hd
    · simp
    · rw [hd.1, mul_zero]
  · by_cases hc : i = c
    · rw [hc]; exact (I u h1 (h2.trans h3)).cen
    by_cases hs : SeesOpaque (pos T) i c
    · exact ((I t (h1.trans h2) h3).path i hc hs).once h1 h2 e
    · exact ((I u h1 (h2.trans h3)).o i hc hs).2

/-- **(1), (2), (3): the geometry of a level C2, C3, C4 is proved for the hops of the rule**, with stale Looks and mobility faults: no new
block, hops perpendicular to the line to `c`, no return. -/
theorem levelGeo_of_hops {ρ : HopRule} (H : HopRun ρ old pos col c) (hcen : ∀ t i, i ≠ c → isCen (col t i) = false)
    (S : LevelStart old pos col c j T) (hN : NonLinear (pos T)) (hj : 0 < (j : ℕ)) (lev : ∀ u, T ≤ u → u ≤ M → col u c = .c j) :
    LevelGeo pos c T (M + 1) := LevC.geo H hN (levC_of_hops H hcen S hN hj lev)

/-! ## A CZ phase: colours and geometry in one induction -/

/-- The colours of a hidden robot that hops, or has hopped, in this CZ phase. -/
abbrev ColM (x : Col3) : Prop := x = .hm ∨ x = .hw ∨ x = .hx

attribute [local simp] ColM

/-- **A robot that starts its hidden hop saw no robot that hops or has hopped.** -/
theorem noCentre_hm {y : Col3} {S : Finset Col3} (hold : ∀ x, x = .nf ∨ x = .nx → zz S → (old x S).1 = .nf ∨ (old x S).1 = .nx)
    (hy : ColS y) (hb : back S ∨ zz S) (h : (noCentre old y S).1 = .hm) : ∀ z ∈ S, ¬ ColM z := by
  have f : ∀ x, x = .nf ∨ x = .nx → (if back S then (Col3.hu, Hop3.stay) else old x S).1 ≠ .hm := fun x hx => by
    split_ifs with b
    · simp
    · rcases hold x hx (hb.resolve_left b) with e | e <;> rw [e] <;> decide
  rcases hy with rfl | rfl | rfl | rfl
  · exact absurd h (f _ (Or.inl rfl))
  · exact absurd h (f _ (Or.inr rfl))
  · simp only [noCentre] at h
    split_ifs at h with b d
    rintro z hz (rfl | rfl | rfl) <;> tauto
  · simp [noCentre, isOld] at h

theorem noCentre_m {y : Col3} {S : Finset Col3} (hy : ColM y) (hz : zz S) : ColM (noCentre old y S).1 := by
  have n : ¬ (back S ∧ ¬ zz S) := fun q => q.2 hz
  rcases hy with rfl | rfl | rfl <;> simp only [noCentre]
  · simp
  all_goals rw [ite_eq_right n]; simp

theorem atCZ_m {y : Col3} {S : Finset Col3} (hy : ColM y) : ColM (atCZ y S).1 := by
  rcases hy with rfl | rfl | rfl <;> simp [atCZ]

/-- **The state at the start of a CZ phase**: the fields `seers`, `hidden`, `pend` of `CZPhase`. -/
structure CZStart (old : Col3 → Finset Col3 → Col3 × Hop3) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (A : ℕ) : Prop where
  seers : ∀ i, i ≠ c → SeesOpaque (pos A) i c → col A i = .vb
  hidden : ∀ i, i ≠ c → ¬ SeesOpaque (pos A) i c → ColS (col A i)
  pend : ∀ ℓ < A, ∀ i r, i ≠ c → LookAt old pos col ℓ A i r → (SeesOpaque (pos A) i c → r = .vb) ∧ (¬ SeesOpaque (pos A) i c → ColS r)

/-- What a hidden hop has to satisfy, against the positions `s` at the start of the CZ phase. -/
def HidOk (ρ : HopRule) (s : Config k) (p : Fin k) (d : P) : Prop := ∃ v ∈ ρ.line (hview s p), d = hidLen ρ (hview s p) • v

/-- The invariant of a CZ phase with its hops, at time `t`. -/
structure CzC (ρ : HopRule) (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (A t : ℕ) : Prop where
  static : ∀ i, i = c ∨ SeesOpaque (pos A) i c → pos t i = pos A i
  v : ∀ i, i ≠ c → SeesOpaque (pos A) i c → ColVZ (col t i)
  z : ∀ i, i ≠ c → SeesOpaque (pos A) i c → ∀ u, A ≤ u → u ≤ t → ColZ (col u i) → ColZ (col t i)
  h : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → ColS (col t p) ∨ ColA (col t p)
  e : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → ColA (col t p) → ∀ g, g ≠ c → g ≠ p → SeesOpaque (pos A) g c →
    SeesOpaque (pos A) p g → ColZ (col t g)
  m : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → ¬ ColM (col t p) → pos t p = pos A p
  path : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c → Path .hm (HidOk ρ (pos A) p) pos col A t p

variable {A L ℓ : ℕ} {ρ : HopRule} {p : Fin k}

theorem ColS.not_M {x : Col3} (h : ColS x) : ¬ ColM x := by rcases h with rfl | rfl | rfl | rfl <;> simp

theorem CzC.pl (I : CzC ρ pos col c A t) (j : Fin k) (hj : j ≠ c) : plain (col t j) = true := by
  by_cases h : SeesOpaque (pos A) j c
  · rcases I.v j hj h with e | e | e <;> rw [e] <;> rfl
  · rcases I.h j hj h with (e | e | e | e) | (e | e | e | e) <;> rw [e] <;> rfl

/-- A robot that has moved shows HM, HW or HX. -/
theorem CzC.moved (I : CzC ρ pos col c A t) (h : pos t p ≠ pos A p) : p ≠ c ∧ ¬ SeesOpaque (pos A) p c ∧ ColM (col t p) := by
  have h1 : p ≠ c := fun e => h (I.static p (Or.inl e))
  have h2 : ¬ SeesOpaque (pos A) p c := fun e => h (I.static p (Or.inr e))
  exact ⟨h1, h2, by by_contra q; exact h (I.m p h1 h2 q)⟩

theorem CzC.disp (I : CzC ρ pos col c A t) (At : A ≤ t) (p : Fin k) :
    ∃ d : P, ∃ r : ℝ, (d = 0 ∨ HidOk ρ (pos A) p d) ∧ 0 ≤ r ∧ r ≤ 1 ∧ pos t p = pos A p + r • d := by
  by_cases h : pos t p = pos A p
  · exact ⟨0, 0, Or.inl rfl, le_rfl, zero_le_one, by rw [h]; simp⟩
  · obtain ⟨h1, h2, -⟩ := I.moved h
    exact (I.path p h1 h2).disp At

theorem CzC.small (hN : NonLinear (pos A)) (I : CzC ρ pos col c A t) (At : A ≤ t) (p : Fin k) : Small (pos A) p (pos t p) := by
  obtain ⟨d, r, hd, r0, r1, e⟩ := I.disp At p
  rw [e]
  rcases hd with rfl | ⟨v, hv, rfl⟩
  · rw [smul_zero, add_zero]; exact small_self _ _
  · refine small_frac (small_of_wid hN (fun _ => small_self _ _) rfl ?_) r0 r1
    rw [norm_smul, ρ.unit _ v hv, mul_one, Real.norm_of_nonneg (hidLen_nonneg _ _)]
    exact min_le_left _ _

theorem CzC.block (R : Run3 old pos col c) (hN : NonLinear (pos A)) (I : CzC ρ pos col c A t) (At : A ≤ t) :
    NoNewBlock (pos A) (pos t) := noNewBlock_of_small (R.inj A) hN (I.small hN At)

theorem CzC.keep (R : Run3 old pos col c) (hN : NonLinear (pos A)) (I : CzC ρ pos col c A t) (At : A ≤ t) {i l : Fin k}
    (h : SeesOpaque (pos A) i l) : SeesOpaque (pos t) i l := sees_of_noNewBlock (R.inj t) (I.block R hN At) h

/-- A Look at CZ by a robot that did not see `c` when CZ began (`lookH`, without the geometry as a hypothesis, and with what it says on
the robots that moved). -/
theorem CzC.lookH (R : Run3 old pos col c) (hold : OldKeeps old) (hN : NonLinear (pos A)) (I : CzC ρ pos col c A ℓ) (h1 : A ≤ ℓ)
    (hc : col ℓ c = .cz) (hp : p ≠ c) (hs : ¬ SeesOpaque (pos A) p c) {r : Col3} (hr : LookAt old pos col ℓ t p r) :
    (ColS (col t p) → (ColS r ∨ ((r = .hr ∨ r = .hm) ∧ ∀ g, g ≠ c → g ≠ p → SeesOpaque (pos A) g c →
      SeesOpaque (pos A) p g → ColZ (col ℓ g))) ∧ (r = .hm → ∀ y ∈ view (pos ℓ) (col ℓ) p, ¬ ColM y)) ∧
    (ColA (col t p) → ColA r ∧ r ≠ .hm ∧ (ColM (col t p) → ColM r)) := by
  have e := hr.eq
  rw [← hr.col_eq le_rfl hr.1]
  have old0 : isOld (col ℓ p) = false := by
    rcases I.h p hp hs with (e | e | e | e) | (e | e | e | e) <;> rw [e] <;> rfl
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_witness (R.inj A) hN hp
  have hin : ∀ g, g ≠ p → SeesOpaque (pos A) p g → col ℓ g ∈ view (pos ℓ) (col ℓ) p := fun g h h' =>
    mem_view.2 ⟨g, h, I.keep R hN h1 h', rfl⟩
  have hg := hin g g2 g4
  constructor
  · intro hx
    have hns := hidden_static (R.inj A) hp hs (I.m p hp hs hx.not_M) I.static
    rw [rule_none old0 (view_plain' I.pl hns)] at e
    have hb : back (view (pos ℓ) (col ℓ) p) ∨ zz (view (pos ℓ) (col ℓ) p) := by
      rcases I.v g g1 g3 with e | e | e <;> rw [e] at hg <;> tauto
    have a := (noCentre_s (hold _) hx hb).1
    rw [← e] at a
    refine ⟨a.imp_right fun q => ⟨q.1, fun g g1 g2 g3 g4 => ?_⟩, fun q => noCentre_hm (hold _) hx hb (e ▸ q)⟩
    have := hin g g2 g4
    rcases I.v g g1 g3 with e | e
    · rw [e] at this; exact absurd (Or.inr (Or.inr this)) q.2
    · exact e
  · intro hx
    by_cases hsee : SeesOpaque (pos ℓ) p c
    · rw [rule_cz old0 (view_plain p I.pl hc) (mem_view.2 ⟨c, hp.symm, hsee, hc⟩)] at e
      rw [e]; exact ⟨(atCZ_a hx).1, (atCZ_a hx).2, atCZ_m⟩
    · rw [rule_none old0 (view_plain' I.pl hsee)] at e
      have hz : zz (view (pos ℓ) (col ℓ) p) := by
        rcases I.e p hp hs hx g g1 g2 g3 g4 with e | e <;> rw [e] at hg <;> tauto
      rw [e]; exact ⟨(noCentre_a hx hz).1, (noCentre_a hx hz).2, fun q => noCentre_m q hz⟩

theorem czC_step (H : HopRun ρ old pos col c) (hold : OldKeeps old) (S : CZStart old pos col c A) (hN : NonLinear (pos A)) (At : A ≤ t)
    (cz : ∀ u, A ≤ u → u ≤ t → col u c = .cz) (IH : ∀ u, A ≤ u → u ≤ t → CzC ρ pos col c A u) : CzC ρ pos col c A (t + 1) := by
  have R := H.run
  have I := IH t At le_rfl
  have V : ∀ i, i ≠ c → SeesOpaque (pos A) i c → ColVZ (col (t + 1) i) ∧ (ColZ (col t i) → ColZ (col (t + 1) i)) := by
    intro i hi hs
    rcases R.look t hi with e | ⟨ℓ, hr⟩
    · rw [e]; exact ⟨I.v i hi hs, id⟩
    rcases lt_or_ge ℓ A with hl | hl
    · rw [(S.pend ℓ hl i _ hi (hr.mono hl.le At)).1 hs, ← hr.col_eq hl.le At, S.seers i hi hs]; simp
    · have I' := IH ℓ hl hr.1
      have hc := cz ℓ hl hr.1
      have e := hr.eq
      rw [rule_cz (by rcases I'.v i hi hs with e | e | e <;> rw [e] <;> rfl) (view_plain i I'.pl hc)
        (mem_view.2 ⟨c, hi.symm, I'.keep R hN hl hs, hc⟩)] at e
      obtain ⟨a, b, -, -⟩ := atCZ_vz (S := view (pos ℓ) (col ℓ) i) (I'.v i hi hs)
      rw [← e] at a b
      rw [← hr.col_eq le_rfl hr.1]
      exact ⟨a, b⟩
  have O : ∀ p, p ≠ c → ¬ SeesOpaque (pos A) p c →
      (ColS (col t p) → ColS (col (t + 1) p) ∨ ((col (t + 1) p = .hr ∨ col (t + 1) p = .hm) ∧ ∀ g, g ≠ c → g ≠ p →
        SeesOpaque (pos A) g c → SeesOpaque (pos A) p g → ColZ (col t g))) ∧
      (ColA (col t p) → ColA (col (t + 1) p) ∧ (col t p = .hm ∨ col (t + 1) p ≠ .hm) ∧ (ColM (col t p) → ColM (col (t + 1) p))) := by
    intro p hp hs
    rcases R.look t hp with e | ⟨ℓ, hr⟩
    · rw [e]; exact ⟨Or.inl, fun h => ⟨h, em _, id⟩⟩
    rcases lt_or_ge ℓ A with hl | hl
    · have a := (S.pend ℓ hl p _ hp (hr.mono hl.le At)).2 hs
      have b := S.hidden p hp hs
      rw [hr.col_eq hl.le At] at b
      exact ⟨fun _ => Or.inl a, fun h => (ColS.not_A b h).elim⟩
    · obtain ⟨a, b⟩ := (IH ℓ hl hr.1).lookH R hold hN hl (cz ℓ hl hr.1) hp hs hr
      exact ⟨fun h => (a h).1.imp_right fun q => ⟨q.1, fun g g1 g2 g3 g4 => I.z g g1 g3 ℓ hl hr.1 (q.2 g g1 g2 g3 g4)⟩,
        fun h => ⟨(b h).1, Or.inr (b h).2.1, (b h).2.2⟩⟩
  refine ⟨fun i hi => ?_, fun i hi hs => (V i hi hs).1, fun i hi hs u u1 u2 q => ?_, fun p hp hs => ?_, fun p hp hs h g g1 g2 g3 g4 => ?_,
    fun p hp hs h => ?_, fun p hp hs => ?_⟩
  · rw [R.move t i ?_, I.static i hi]
    by_cases hc : i = c
    · rw [hc, cz t At le_rfl]; rfl
    · rcases I.v i hc (hi.resolve_left hc) with e | e | e <;> rw [e] <;> rfl
  · rcases Nat.le_succ_iff.1 u2 with u3 | rfl
    · exact (V i hi hs).2 (I.z i hi hs u u1 u3 q)
    · exact q
  · rcases I.h p hp hs with q | q
    · rcases (O p hp hs).1 q with a | ⟨a | a, -⟩
      · exact Or.inl a
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inl a)
    · exact Or.inr ((O p hp hs).2 q).1
  · refine (V g g1 g3).2 ?_
    rcases I.h p hp hs with q | q
    · rcases (O p hp hs).1 q with a | ⟨-, a⟩
      · exact (ColS.not_A a h).elim
      · exact a g g1 g2 g3 g4
    · exact I.e p hp hs q g g1 g2 g3 g4
  · have hm : ¬ ColM (col t p) := fun q => h (((O p hp hs).2 (by rcases q with q | q | q <;> rw [q] <;> simp)).2.2 q)
    rw [R.move t p ?_, I.m p hp hs hm]
    rcases I.h p hp hs with (e | e | e | e) | (e | e | e | e) <;> rw [e] at hm ⊢ <;> first | rfl | (simp at hm)
  · have P := I.path p hp hs
    by_cases hop : col t p ≠ .hm ∧ col (t + 1) p = .hm
    · have hS : ColS (col t p) := (I.h p hp hs).resolve_right fun q => ((O p hp hs).2 q).2.1.elim hop.1 fun a => a hop.2
      obtain ⟨ℓ, hr, v, hv, F⟩ := H.hidden t p hp hop.1 hop.2
      have hl : A ≤ ℓ := by
        by_contra q
        have q := not_le.1 q
        have := (S.pend ℓ q p _ hp (hr.mono q.le At)).2 hs
        simp at this
      have I' := IH ℓ hl hr.1
      have nomove := ((I'.lookH R hold hN hl (cz ℓ hl hr.1) hp hs hr).1 hS).2 rfl
      have same : hview (pos ℓ) p = hview (pos A) p := by
        refine hview_same (R.inj A) (I'.m p hp hs ?_) (fun l _ q => I'.keep R hN hl q) fun l l1 l2 => ?_
        · rw [hr.col_eq le_rfl hr.1]; exact hS.not_M
        · by_contra q
          exact nomove _ (mem_view.2 ⟨l, l1, l2, rfl⟩) (I'.moved q).2.2
      rw [same] at hv F
      exact path_hop (fun u u1 u2 => P.once u1 u2 (I.m p hp hs hS.not_M)) At F ⟨v, hv, rfl⟩
    · refine P.step (fun q => by by_contra a; exact hop ⟨a, q⟩) (fun q => R.move t p ?_) At
      rcases I.h p hp hs with (e | e | e | e) | (e | e | e | e) <;> rw [e] at q ⊢ <;> first | rfl | exact absurd rfl q

/-- **The invariant holds while `c` shows CZ, and one step longer**, with stale Looks and mobility faults. -/
theorem czC_of_hops (H : HopRun ρ old pos col c) (hold : OldKeeps old) (S : CZStart old pos col c A) (hN : NonLinear (pos A))
    (cz : ∀ u, A ≤ u → u ≤ L → col u c = .cz) : ∀ t, A ≤ t → t ≤ L + 1 → CzC ρ pos col c A t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1 h2
    rcases h1.eq_or_lt with rfl | h
    · refine ⟨fun _ _ => rfl, fun i hi hs => Or.inl (S.seers i hi hs), fun i _ _ u u1 u2 q => ?_, fun p hp hs => Or.inl (S.hidden p hp hs),
        fun p hp hs h => (ColS.not_A (S.hidden p hp hs) h).elim, fun _ _ _ _ => rfl, fun p hp hs => path_start fun q => ?_⟩
      · obtain rfl := le_antisymm u1 u2; exact q
      · have := S.hidden p hp hs; rw [q] at this; simp at this
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact czC_step H hold S hN (by omega) (fun u u1 u2 => cz u u1 (by omega)) fun u u1 u2 => ih u (by omega) u1 (by omega)

/-- **The geometry of a CZ phase is proved for the hops of the rule**, with stale Looks and mobility faults, if `c` is facing when CZ
begins: no new block, `c` sees a robot that moved if one has moved, no return. -/
theorem czGeo_of_hops (H : HopRun ρ old pos col c) (hold : OldKeeps old) (S : CZStart old pos col c A) (hN : NonLinear (pos A))
    (hf : Facing (pos A) c) (cz : ∀ u, A ≤ u → u ≤ L → col u c = .cz) :
    (∀ t, A ≤ t → t ≤ L + 1 → NoNewBlock (pos A) (pos t)) ∧ CZGeo pos c A L := by
  have I := czC_of_hops H hold S hN cz
  have R := H.run
  refine ⟨fun t h1 h2 => (I t h1 h2).block R hN h1, fun t h1 h2 i hi => ?_, fun u t i h1 h2 h3 e => ?_⟩
  · have I' := I t h1 (by omega)
    refine cert_of_facing ρ (R.inj A) (R.inj t) hN hf (I'.static c (Or.inl rfl)) (I'.block R hN h1) (fun p => ?_) hi
    obtain ⟨d, r, hd, -, -, e⟩ := I'.disp h1 p
    rcases hd with rfl | ⟨v, hv, rfl⟩
    · left; rw [e, smul_zero, add_zero]
    · rcases (ρ.margin_mem (hview (pos A) p)).1.eq_or_lt with q | q
      · left
        have : hidLen ρ (hview (pos A) p) = 0 := by
          unfold hidLen
          rw [← q]
          have := wid_nonneg (hview (pos A) p)
          simp; positivity
        rw [e, this, zero_smul, smul_zero, add_zero]
      · exact Or.inr ⟨v, hv, q, _, by rw [e, smul_smul]⟩
  · by_contra q
    obtain ⟨a, b, -⟩ := (I u h1 (by omega)).moved q
    exact q (((I t (h1.trans h2) (by omega)).path i a b).once h1 h2 e)

end Hops

/-! ## The whole run -/

section Whole

variable {k : ℕ} {old : Col3 → Finset Col3 → Col3 × Hop3} {pos : ℕ → Config k} {col : ℕ → Fin k → Col3} {c : Fin k}
  {ρ : HopRule} {T M A L N B : ℕ} {j : Fin 4}

/-- **C4 to CZ**: the state at the start of CZ (as in `czPhase_of_level`, without the geometry of the CZ phase). -/
theorem czStart_of_level (R : Run3 old pos col c) (Q : LevelPhase old pos col c 3 T M) (h : col (M + 1) c = .cz) :
    CZStart old pos col c (M + 1) := by
  obtain ⟨A, B, C⟩ := level_after R Q
  have S := fun {i : Fin k} (hi : i ≠ c) => level_same R Q (by rw [h]; simp) (by rw [h]; simp) (i := i) hi
  have s : ∀ x, ColU x → ColS x := fun x hx => by rcases hx with rfl | rfl <;> simp
  exact ⟨fun i hi hs => (A i hi (S hi hs)).2, fun i hi hs => s _ (B i hi fun q => hs (A i hi q).1), fun ℓ hl i r hi hr =>
    ⟨fun hs => (C ℓ hl i r hi hr).1 (S hi hs), fun hs => s _ ((C ℓ hl i r hi hr).2 fun q => hs (A i hi q).1).1⟩⟩

/-- **When CZ begins, `c` is facing**: it was so at the Look with which `c` left C4, and nobody has moved since. -/
theorem facing_of_level (H : HopRun ρ old pos col c) (Q : LevelPhase old pos col c 3 T M) (h : col (M + 1) c = .cz) :
    Facing (pos (M + 1)) c := by
  have hM := Q.lev M Q.TM le_rfl
  rcases H.face M with e | ⟨nf, ℓ, l1, l2, hf, e⟩
  · rw [h, hM] at e; simp at e
  have hT : T ≤ ℓ := by
    by_contra q
    exact Q.fresh (T - 1) (by omega) ((l2 (T - 1) (by omega) (by have := Q.TM; omega)).trans hM)
  rw [hM, h] at e
  simp only [centreRule] at e
  split_ifs at e with a b d d'
  rw [(level_end H.run Q hT l1 a).2.2 (M + 1) (by omega) le_rfl]
  by_contra q
  exact b (hf.2 q)

/-- **A time from which on there is no restart**: `c` shows E0 or CE, or it shows C1 for ever. -/
def StopAt (col : ℕ → Fin k → Col3) (c : Fin k) (F : ℕ) : Prop := col F c = .e 0 ∨ col F c = .ce ∨ ∀ u, F ≤ u → col u c = .c 0

/-- What `RunGeo` asks for from time `B` to time `N`. -/
structure Cov (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) (N B : ℕ) : Prop where
  nl : ∀ t, B ≤ t → t ≤ N → NonLinear (pos t)
  lv : ∀ (j : Fin 4) (T M : ℕ), 0 < (j : ℕ) → B ≤ T → T ≤ M → M ≤ N → (∀ u, T ≤ u → u ≤ M → col u c = .c j) →
    (∀ u, u + 1 = T → col u c ≠ .c j) → LevelGeo pos c T (M + 1)
  cz : ∀ A L : ℕ, B ≤ A → A ≤ L → L ≤ N → (∀ u, A ≤ u → u ≤ L → col u c = .cz) → (∀ u, u + 1 = A → col u c ≠ .cz) →
    (∀ t, A ≤ t → t ≤ L + 1 → NoNewBlock (pos A) (pos t)) ∧ CZGeo pos c A L

theorem cov_empty (h : N < B) : Cov pos col c N B :=
  ⟨fun t h1 h2 => by omega, fun j T M _ h1 h2 h3 => by omega, fun A L h1 h2 h3 => by omega⟩

theorem cov_stop (h : StopAt col c B) (hN : N ≤ B) (nl : NonLinear (pos B)) : Cov pos col c N B := by
  refine ⟨fun t h1 h2 => by rw [show t = B by omega]; exact nl, fun j T M hj h1 h2 h3 lev _ => ?_, fun A L h1 h2 h3 lev _ => ?_⟩
  · exfalso
    have e := lev B (by omega) (by omega)
    rcases h with h | h | h
    · rw [h] at e; simp at e
    · rw [h] at e; simp at e
    · rw [h B le_rfl] at e
      simp only [Col3.c.injEq] at e
      rw [← e] at hj; simp at hj
  · exfalso
    have e := lev B (by omega) (by omega)
    rcases h with h | h | h
    · rw [h] at e; simp at e
    · rw [h] at e; simp at e
    · rw [h B le_rfl] at e; simp at e

/-- One phase, in which `c` shows `x`, and what follows it. -/
theorem cov_glue {x : Col3} (hx : ∀ u, B ≤ u → u ≤ M → col u c = x) (out : N ≤ M ∨ col (M + 1) c ≠ x)
    (nl : ∀ t, B ≤ t → t ≤ M → NonLinear (pos t))
    (lv : ∀ j : Fin 4, 0 < (j : ℕ) → x = .c j → ∀ M', B ≤ M' → M' ≤ M → LevelGeo pos c B (M' + 1))
    (cz : x = .cz → ∀ L, B ≤ L → L ≤ M → (∀ t, B ≤ t → t ≤ L + 1 → NoNewBlock (pos B) (pos t)) ∧ CZGeo pos c B L)
    (next : Cov pos col c N (M + 1)) : Cov pos col c N B := by
  have key : ∀ (y : Col3) (T M' : ℕ), B ≤ T → T ≤ M' → M' ≤ N → (∀ u, T ≤ u → u ≤ M' → col u c = y) →
      (∀ u, u + 1 = T → col u c ≠ y) → M + 1 ≤ T ∨ (T = B ∧ x = y ∧ M' ≤ M) := by
    intro y T M' h1 h2 h3 lev fresh
    rcases le_or_gt (M + 1) T with q | q
    · exact Or.inl q
    have e : x = y := (hx T h1 (by omega)).symm.trans (lev T le_rfl h2)
    have hT : T = B := by
      by_contra a
      exact fresh (T - 1) (by omega) ((hx (T - 1) (by omega) (by omega)).trans e)
    refine Or.inr ⟨hT, e, ?_⟩
    by_contra a
    rcases out with o | o
    · omega
    · exact o ((lev (M + 1) (by omega) (by omega)).trans e.symm)
  refine ⟨fun t h1 h2 => ?_, fun j T M' hj h1 h2 h3 lev fresh => ?_, fun A L h1 h2 h3 lev fresh => ?_⟩
  · rcases le_or_gt t M with q | q
    · exact nl t h1 q
    · exact next.nl t q h2
  · rcases key _ T M' h1 h2 h3 lev fresh with q | ⟨rfl, q, q'⟩
    · exact next.lv j T M' hj q h2 h3 lev fresh
    · exact lv j hj q M' h2 q'
  · rcases key _ A L h1 h2 h3 lev fresh with q | ⟨rfl, q, q'⟩
    · exact next.cz A L q h2 h3 lev fresh
    · exact cz q L h2 q'

theorem not_c0 {j : Fin 4} (hj : 0 < (j : ℕ)) : Col3.c 0 ≠ .c j := fun e => by
  simp only [Col3.c.injEq] at e; rw [← e] at hj; simp at hj

/-- A phase in which nobody moves and `c` shows C1 or CN. -/
theorem cov_still {x : Col3} (h0 : x = .c 0 ∨ x = .cn) (hx : ∀ u, B ≤ u → u ≤ M → col u c = x) (out : N ≤ M ∨ col (M + 1) c ≠ x)
    (nl : ∀ t, B ≤ t → t ≤ M → NonLinear (pos t)) (next : Cov pos col c N (M + 1)) : Cov pos col c N B :=
  cov_glue hx out nl (fun j hj e => by rcases h0 with rfl | rfl <;> [exact absurd e (not_c0 hj); simp at e])
    (fun e => by rcases h0 with rfl | rfl <;> simp at e) next

/-- **The geometry of the run from the start of a level on**, up to a time `N` before which there is no stop. -/
theorem cov_run (H : HopRun ρ old pos col c) (hold : OldClean old) (hold' : OldKeeps old)
    (hcen : ∀ t i, i ≠ c → isCen (col t i) = false) (hN : ∀ F, F < N → ¬ StopAt col c F) (n : ℕ) :
    ∀ (B : ℕ) (j : Fin 4), N + 1 ≤ B + n → 0 < (j : ℕ) → Beg old pos col c j B → NonLinear (pos B) → Cov pos col c N B := by
  have R := H.run
  induction n with
  | zero => exact fun B j h _ _ _ => cov_empty (by omega)
  | succ n ih =>
    intro B j hn hj ⟨S, hc, fr⟩ nl
    have stop : ∀ F, StopAt col c F → NonLinear (pos F) → Cov pos col c N F := fun F hF h =>
      cov_stop hF (by by_contra q; exact hN F (by omega) hF) h
    have nlL : ∀ {M}, (∀ u, B ≤ u → u ≤ M → col u c = .c j) → ∀ t, B ≤ t → t ≤ M + 1 → NonLinear (pos t) := fun lev t h1 h2 =>
      small_nonLinear nl ((levC_of_hops H hcen S nl hj lev t h1 h2).small h1)
    have noCz : ∀ {P : Prop}, Col3.c j = .cz → P := fun e => by simp at e
    rcases hold_or_leave hc with h | ⟨M, e1, e2, e3⟩
    · rcases lt_or_ge N B with q | q
      · exact cov_empty q
      exact cov_glue (M := N) (fun u u1 _ => h u u1) (Or.inl le_rfl) (fun t h1 h2 => nlL (fun u u1 _ => h u u1) t h1 (h2.trans N.le_succ))
        (fun j' _ _ M' _ _ => levelGeo_of_hops H hcen S nl hj fun u u1 _ => h u u1) noCz (cov_empty N.lt_succ_self)
    have Q : LevelPhase old pos col c j B M := ⟨hj, e1, e2, fr, e3, S, levelGeo_of_hops H hcen S nl hj e2⟩
    have nlM := nlL e2 (M + 1) (by omega) le_rfl
    refine cov_glue e2 (Or.inr e3) (fun t h1 h2 => nlL e2 t h1 (by omega))
      (fun j' _ _ M' _ h2 => levelGeo_of_hops H hcen S nl hj fun u u1 u2 => e2 u u1 (u2.trans h2)) noCz ?_
    obtain ⟨_, _, _, _, h | h | h⟩ := leave_look R e1 e2 fr e3
    · exact stop _ (Or.inl h) nlM
    · -- C1 after the level
      rcases hold_or_leave h.1 with a | ⟨E, a, b, d⟩
      · exact stop _ (Or.inr (Or.inr a)) nlM
      have C := c1Phase_of_level R Q a b d nlM
      have st : ∀ t, M + 1 ≤ t → t ≤ E + 1 → NonLinear (pos t) := fun t h1 h2 => by rw [(c1_static R hold C h1 h2).1]; exact nlM
      refine cov_still (Or.inl rfl) b (Or.inr d) (fun t h1 h2 => st t h1 (by omega)) ?_
      rcases c1_exit R a b C.fresh d with q | q
      · exact stop _ (Or.inl q) (st _ (by omega) le_rfl)
      · refine ih (E + 1) 1 (by omega) (by decide) ⟨levelStart_of_c1 R hold C, q, fun u hu => ?_⟩ (st _ (by omega) le_rfl)
        obtain rfl : u = E := by omega
        rw [b u a le_rfl]; simp
    · by_cases h3 : (j : ℕ) = 3
      · -- CZ after C4
        obtain rfl : j = 3 := Fin.ext h3
        have hz : col (M + 1) c = .cz := h.2
        have S' := czStart_of_level R Q hz
        have hF := facing_of_level H Q hz
        have geoZ := fun {L : ℕ} (lev : ∀ u, M + 1 ≤ u → u ≤ L → col u c = .cz) => czGeo_of_hops H hold' S' nlM hF lev
        have nlZ : ∀ {L}, (∀ u, M + 1 ≤ u → u ≤ L → col u c = .cz) → ∀ t, M + 1 ≤ t → t ≤ L + 1 → NonLinear (pos t) :=
          fun lev t h1 h2 => small_nonLinear nlM ((czC_of_hops H hold' S' nlM lev t h1 h2).small nlM h1)
        have noC : ∀ j' : Fin 4, 0 < (j' : ℕ) → Col3.cz = .c j' → ∀ M', M + 1 ≤ M' → M' ≤ N → LevelGeo pos c (M + 1) (M' + 1) :=
          fun j' _ e => by simp at e
        rcases hold_or_leave hz with a | ⟨L, l1, l2, l3⟩
        · exact cov_glue (M := N) (fun u u1 _ => a u u1) (Or.inl le_rfl)
            (fun t h1 h2 => nlZ (fun u u1 _ => a u u1) t h1 (h2.trans N.le_succ)) noC (fun _ L _ _ => geoZ fun u u1 _ => a u u1)
            (cov_empty N.lt_succ_self)
        refine cov_glue l2 (Or.inr l3) (fun t h1 h2 => nlZ l2 t h1 (by omega)) (fun j' _ e => by simp at e)
          (fun _ L' _ h2 => geoZ fun u u1 u2 => l2 u u1 (u2.trans h2)) ?_
        have nlE := nlZ l2 (L + 1) (by omega) le_rfl
        have build : ∀ E, L + 1 ≤ E → (∀ u, L < u → u ≤ E → col u c = .cn ∨ col u c = .c 0) → CZPhase old pos col c (M + 1) L E :=
          fun E e1 e2 => cz_extend R hold' (czPhase_of_level R Q l1 (Nat.lt_succ_self L) l2 (fun u u1 u2 => e2 u u1 (by omega))
            (geoZ l2).1 nlM) e1 e2
        have st : ∀ E, L + 1 ≤ E → (∀ u, L < u → u ≤ E → col u c = .cn ∨ col u c = .c 0) → ∀ t, L + 1 ≤ t → t ≤ E + 1 →
            NonLinear (pos t) := fun E e1 e2 t t1 t2 => by
          have Z := build E e1 e2
          rcases Nat.le_succ_iff.1 t2 with t3 | rfl
          · rw [(static_after R Z hold' t1 t3).1]; exact nlE
          · rw [Nat.succ_eq_add_one, cz_pos_end R Z hold']; exact nlE
        -- the C1 that begins at `r + 1`
        have fin : ∀ r, L ≤ r → (∀ u, L < u → u ≤ r → col u c = .cn) → col (r + 1) c = .c 0 → Cov pos col c N (r + 1) := by
          intro r r1 hcn h0
          have aft : ∀ E, (∀ u, r + 1 ≤ u → u ≤ E → col u c = .c 0) → ∀ u, L < u → u ≤ E → col u c = .cn ∨ col u c = .c 0 :=
            fun E b u u1 u2 => by
              rcases le_or_gt u r with q | q
              · exact Or.inl (hcn u u1 q)
              · exact Or.inr (b u q u2)
          rcases hold_or_leave h0 with a | ⟨E, a, b, d⟩
          · exact stop _ (Or.inr (Or.inr a)) (st (r + 1) (by omega) (aft _ fun u u1 _ => a u u1) _ (by omega) (by omega))
          have Z := build E (by omega) (aft E b)
          have st' := st E (by omega) (aft E b)
          have fr' : ∀ u, u + 1 = r + 1 → col u c ≠ .c 0 := fun u hu => by
            obtain rfl : u = r := by omega
            rcases r1.eq_or_lt with q | q
            · rw [← q, l2 L l1 le_rfl]; simp
            · rw [hcn u q le_rfl]; simp
          refine cov_still (Or.inl rfl) b (Or.inr d) (fun t h1 h2 => st' t (by omega) (by omega)) ?_
          rcases c1_exit R a b fr' d with q | q
          · exact stop _ (Or.inl q) (st' _ (by omega) le_rfl)
          · refine ih (E + 1) 1 (by omega) (by decide) ⟨levelStart_of_cz R Z hold' (b E a le_rfl) d, q, fun u hu => ?_⟩
              (st' _ (by omega) le_rfl)
            obtain rfl : u = E := by omega
            rw [b u a le_rfl]; simp
        have ex : col (L + 1) c = .e 0 ∨ col (L + 1) c = .c 0 ∨ col (L + 1) c = .cn := by
          rcases R.centre L with e | ⟨nf, ℓ, -, -, e⟩
          · exact absurd (e.trans (l2 L l1 le_rfl)) l3
          · rw [l2 L l1 le_rfl] at e
            simp only [centreRule] at e
            split_ifs at e
            · exact Or.inl e
            · exact Or.inr (Or.inl e)
            · exact Or.inr (Or.inr e)
            · exact absurd e l3
        rcases ex with q | q | q
        · exact stop _ (Or.inl q) nlE
        · exact fin L le_rfl (fun u u1 u2 => by omega) q
        rcases hold_or_leave q with a | ⟨N1, n1, n2, n3⟩
        · exact cov_still (M := N) (Or.inr rfl) (fun u u1 _ => a u u1) (Or.inl le_rfl)
            (fun t h1 h2 => st t h1 (fun u u1 _ => Or.inl (a u u1)) t h1 (by omega)) (cov_empty N.lt_succ_self)
        have stN := st N1 n1 fun u u1 u2 => Or.inl (n2 u u1 u2)
        refine cov_still (Or.inr rfl) n2 (Or.inr n3) (fun t h1 h2 => stN t h1 (by omega)) ?_
        rcases R.centre N1 with e | ⟨nf, ℓ, -, -, e⟩
        · exact absurd (e.trans (n2 N1 n1 le_rfl)) n3
        · rw [n2 N1 n1 le_rfl] at e
          simp only [centreRule] at e
          split_ifs at e
          · exact fin N1 (by omega) (fun u u1 u2 => n2 u u1 u2) e
          · exact stop _ (Or.inr (Or.inl e)) (stN _ (by omega) le_rfl)
          · exact absurd e n3
      · have hn' : col (M + 1) c = .c (j + 1) := by rw [h.2, ite_eq_right h3]
        have pos1 : ∀ j : Fin 4, (j : ℕ) ≠ 3 → 0 < ((j + 1 : Fin 4) : ℕ) ∧ Col3.c j ≠ .c (j + 1) := by decide
        refine ih (M + 1) (j + 1) (by omega) (pos1 j h3).1 ⟨levelStart_succ R Q hn' h3, hn', fun u hu => ?_⟩ nlM
        obtain rfl : u = M := by omega
        rw [e2 u e1 le_rfl]; exact (pos1 j h3).2

/-- **The start of the run**: `c` at C1, the robots that see `c` at NF, the others at NF, NX, HU or HD, the team not on a line. -/
structure Begin3 (pos : ℕ → Config k) (col : ℕ → Fin k → Col3) (c : Fin k) : Prop where
  centre : col 0 c = .c 0
  others : ∀ i, i ≠ c → ColS (col 0 i)
  seers : ∀ i, i ≠ c → SeesOpaque (pos 0) i c → col 0 i = .nf
  nonLinear : NonLinear (pos 0)

theorem cov_zero (H : HopRun ρ old pos col c) (hold : OldClean old) (hold' : OldKeeps old) (h0 : Begin3 pos col c)
    (hN : ∀ F, F < N → ¬ StopAt col c F) : Cov pos col c N 0 := by
  have R := H.run
  have hcen := hcen_of_run R hold.noC fun i hi => by rcases h0.others i hi with e | e | e | e <;> rw [e] <;> rfl
  have stop : ∀ F, StopAt col c F → NonLinear (pos F) → Cov pos col c N F := fun F hF h =>
    cov_stop hF (by by_contra q; exact hN F (by omega) hF) h
  rcases hold_or_leave h0.centre with h | ⟨M, e1, e2, e3⟩
  · exact stop 0 (Or.inr (Or.inr h)) h0.nonLinear
  have C : C1Phase old pos col c 0 M := c1Phase_first (fun u hu => e2 u (Nat.zero_le _) hu) e3 h0.others h0.seers h0.nonLinear
  have st : ∀ t, t ≤ M + 1 → NonLinear (pos t) := fun t h2 => by rw [(c1_static R hold C (Nat.zero_le t) h2).1]; exact h0.nonLinear
  refine cov_still (Or.inl rfl) e2 (Or.inr e3) (fun t _ h2 => st t (by omega)) ?_
  rcases c1_exit R e1 e2 (fun u hu => by omega) e3 with q | q
  · exact stop _ (Or.inl q) (st _ le_rfl)
  · refine cov_run H hold hold' hcen hN (N + 1) (M + 1) 1 (by omega) (by decide) ⟨levelStart_of_c1 R hold C, q, fun u hu => ?_⟩
      (st _ le_rfl)
    obtain rfl : u = M := by omega
    rw [e2 u e1 le_rfl]; simp

/-- The run stopped at time `F`. -/
def stopped {α : Type} (F : ℕ) (f : ℕ → α) : ℕ → α := fun t => f (min t F)

theorem stopped_eq {α : Type} {F t : ℕ} (f : ℕ → α) (h : t ≤ F) : stopped F f t = f t := by unfold stopped; rw [min_eq_left h]

theorem run3_stopped (R : Run3 old pos col c) (F : ℕ) : Run3 old (stopped F pos) (stopped F col) c := by
  have late : ∀ {t}, F ≤ t → min (t + 1) F = F ∧ min t F = F := fun h => ⟨by omega, by omega⟩
  refine ⟨fun t => R.inj _, fun t i h => ?_, fun t i hi => ?_, fun t => ?_⟩
  · rcases lt_or_ge t F with q | q
    · rw [stopped_eq pos (t := t + 1) q, stopped_eq pos q.le]; rw [stopped_eq col q.le] at h; exact R.move t i h
    · unfold stopped; rw [(late q).1, (late q).2]
  · rcases lt_or_ge t F with q | q
    · rw [stopped_eq col (t := t + 1) q, stopped_eq col q.le]
      refine (R.robot t i hi).imp_right fun ⟨ℓ, l1, l2, e⟩ => ⟨ℓ, l1, fun u u1 u2 => ?_, ?_⟩
      · rw [stopped_eq col (u2.trans q.le)]; exact l2 u u1 u2
      · rw [stopped_eq col (l1.trans q.le), stopped_eq pos (l1.trans q.le)]; exact e
    · left; unfold stopped; rw [(late q).1, (late q).2]
  · rcases lt_or_ge t F with q | q
    · rw [stopped_eq col (t := t + 1) q, stopped_eq col q.le]
      refine (R.centre t).imp_right fun ⟨nf, ℓ, l1, l2, e⟩ => ⟨nf, ℓ, l1, fun u u1 u2 => ?_, ?_⟩
      · rw [stopped_eq col (u2.trans q.le)]; exact l2 u u1 u2
      · rw [stopped_eq col (l1.trans q.le), stopped_eq pos (l1.trans q.le)]; exact e
    · left; unfold stopped; rw [(late q).1, (late q).2]

/-- After a stop there is no restart. -/
theorem StopAt.none (R : Run3 old pos col c) {F t : ℕ} (h : StopAt col c F) (Ft : F ≤ t) : t ∉ restarts col c := by
  have fin : ∀ x : Col3, x = .e 0 ∨ x = .ce → col F c = x → t ∉ restarts col c := fun x hx e ht => by
    have := few_final R hx e 0
    unfold Few at this
    rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at this
    exact Set.notMem_empty t (this ▸ ⟨ht, Ft⟩)
  rcases h with h | h | h
  · exact fin _ (Or.inl rfl) h
  · exact fin _ (Or.inr rfl) h
  · exact not_restart_from (Or.inl (h t Ft))

/-- **(5) RunGeo for the runs of the rule with its hops.**  Either the run has the whole geometry `RunGeo`, or there is a first time `F` from
which on no restart can occur (`c` shows E0 or CE, or C1 for ever), and the run stopped at `F` has it. -/
theorem runGeo_of_hops (H : HopRun ρ old pos col c) (hold : OldClean old) (hold' : OldKeeps old) (h0 : Begin3 pos col c) :
    ((∀ F, ¬ StopAt col c F) ∧ RunGeo pos col c) ∨
      ∃ F, StopAt col c F ∧ (∀ t < F, ¬ StopAt col c t) ∧ RunGeo (stopped F pos) (stopped F col) c := by
  classical
  by_cases h : ∃ F, StopAt col c F
  · right
    have hF := Nat.find_spec h
    have hmin : ∀ t < Nat.find h, ¬ StopAt col c t := fun t ht => Nat.find_min h ht
    generalize Nat.find h = F at hF hmin
    have C := cov_zero H hold hold' h0 hmin
    refine ⟨F, hF, hmin, fun t => C.nl _ (Nat.zero_le _) (min_le_right _ _), fun j T M hj TM lev fresh => ?_, fun A L AL lev fresh => ?_⟩
    · have MF : M < F := by
        by_contra q
        have e := lev M TM le_rfl
        unfold stopped at e
        rw [min_eq_right (not_lt.1 q)] at e
        rcases hF with a | a | a
        · rw [a] at e; simp at e
        · rw [a] at e; simp at e
        · exact not_c0 hj ((a F le_rfl).symm.trans e)
      have G := C.lv j T M hj (Nat.zero_le _) TM MF.le (fun u u1 u2 => by rw [← stopped_eq col (by omega : u ≤ F)]; exact lev u u1 u2)
        (fun u hu => by rw [← stopped_eq col (by omega : u ≤ F)]; exact fresh u hu)
      have e : ∀ {t}, t ≤ M + 1 → stopped F pos t = pos t := fun ht => stopped_eq pos (by omega)
      refine ⟨fun t h1 h2 => ?_, fun t h1 h2 i => ?_, fun u t i h1 h2 h3 => ?_, ?_⟩
      · rw [e (by omega), e h2]; exact G.block t h1 h2
      · rw [e (by omega), e h2]; exact G.perp t h1 h2 i
      · rw [e (t := t) h3, e (t := T) (by omega), e (t := u) (by omega)]; exact G.once u t i h1 h2 h3
      · rw [e (by omega)]; exact G.nonLinear
    · have LF : L < F := by
        by_contra q
        have e := lev L AL le_rfl
        unfold stopped at e
        rw [min_eq_right (not_lt.1 q)] at e
        rcases hF with a | a | a
        · rw [a] at e; simp at e
        · rw [a] at e; simp at e
        · rw [a F le_rfl] at e; simp at e
      obtain ⟨G1, G2⟩ := C.cz A L (Nat.zero_le _) AL LF.le (fun u u1 u2 => by rw [← stopped_eq col (by omega : u ≤ F)]; exact lev u u1 u2)
        (fun u hu => by rw [← stopped_eq col (by omega : u ≤ F)]; exact fresh u hu)
      have e : ∀ {t}, t ≤ L + 1 → stopped F pos t = pos t := fun ht => stopped_eq pos (by omega)
      refine ⟨fun t h1 h2 => ?_, fun t h1 h2 i => ?_, fun u t i h1 h2 h3 => ?_⟩
      · rw [e (by omega), e h2]; exact G1 t h1 h2
      · rw [e (t := t) (by omega), e (t := A) (by omega)]; exact G2.cert t h1 h2 i
      · rw [e (t := t) (by omega), e (t := A) (by omega), e (t := u) (by omega)]; exact G2.once u t i h1 h2 h3
  · push Not at h
    have C := fun N => cov_zero (N := N) H hold hold' h0 fun F _ => h F
    exact Or.inl ⟨h, fun t => (C t).nl t (Nat.zero_le _) le_rfl, fun j T M hj TM => (C M).lv j T M hj (Nat.zero_le _) TM le_rfl,
      fun A L AL => (C L).cz A L (Nat.zero_le _) AL le_rfl⟩

/-- **At most `2 N` restarts, without a hypothesis on the geometry of the run**: for every run of the third table with its hops, stale
Looks and mobility faults, from a start that is not on a line. -/
theorem restartsBounded_of_hops (H : HopRun ρ old pos col c) (hold : OldClean old) (hold' : OldKeeps old) (h0 : Begin3 pos col c) :
    RestartsBounded col c k := by
  rcases runGeo_of_hops H hold hold' h0 with ⟨-, G⟩ | ⟨F, hF, -, G⟩
  · exact restartsBounded_of_geo H.run hold hold' G h0.centre h0.others h0.seers
  · have e : stopped F col 0 = col 0 := stopped_eq col (Nat.zero_le _)
    have e' : stopped F pos 0 = pos 0 := stopped_eq pos (Nat.zero_le _)
    refine le_trans (Set.encard_le_encard fun t ht => ?_) (restartsBounded_of_geo (run3_stopped H.run F) hold hold' G
      (by rw [e]; exact h0.centre) (by rw [e]; exact h0.others) (by rw [e, e']; exact h0.seers))
    have tF : t < F := by
      by_contra q
      exact hF.none H.run (not_lt.1 q) ht
    unfold restarts at ht ⊢
    rw [Set.mem_ofPred_eq] at ht ⊢
    rw [stopped_eq col (t := t + 1) tF, stopped_eq col tF.le]; exact ht

end Whole

/-! ## A run with a restart -/

section Example

/-- The six places: `c`, its four neighbours, and `p` behind the first one. -/
def exInt : Fin 6 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (2, 0)]

/-- The colours, all robots active at every time. -/
def exCol : Fin 35 → Fin 6 → Col3 := ![
  ![.c 0, .nf, .nf, .nf, .nf, .nf],
  ![.c 0, .va, .va, .va, .va, .nf],
  ![.c 1, .va, .va, .va, .va, .hu],
  ![.c 1, .vm, .vm, .vm, .vm, .hu],
  ![.c 1, .vb, .vb, .vb, .vb, .hu],
  ![.c 2, .vb, .vb, .vb, .vb, .hu],
  ![.c 2, .vm, .vm, .vm, .vm, .hu],
  ![.c 2, .va, .va, .va, .va, .hu],
  ![.c 3, .va, .va, .va, .va, .hu],
  ![.c 3, .vm, .vm, .vm, .vm, .hu],
  ![.c 3, .vb, .vb, .vb, .vb, .hu],
  ![.cz, .vb, .vb, .vb, .vb, .hu],
  ![.cz, .zg, .zg, .zg, .zg, .hu],
  ![.cz, .zg, .zf, .zg, .zg, .hm],
  ![.cz, .zg, .zf, .zg, .zg, .hw],
  ![.cz, .zf, .zf, .zf, .zf, .hw],
  ![.cn, .zf, .zf, .zf, .zf, .hw],
  ![.cn, .vb, .zg, .vb, .vb, .hw],
  ![.c 0, .vb, .zg, .vb, .vb, .hd],
  ![.c 0, .va, .va, .va, .va, .hd],
  ![.c 1, .va, .va, .va, .va, .hd],
  ![.c 1, .vm, .vm, .vm, .vm, .hd],
  ![.c 1, .vb, .vb, .vb, .vb, .hd],
  ![.c 2, .vb, .vb, .vb, .vb, .hd],
  ![.c 2, .vm, .vm, .vm, .vm, .hd],
  ![.c 2, .va, .va, .va, .va, .hd],
  ![.c 3, .va, .va, .va, .va, .hd],
  ![.c 3, .vm, .vm, .vm, .vm, .hd],
  ![.c 3, .vb, .vb, .vb, .vb, .hd],
  ![.cz, .vb, .vb, .vb, .vb, .hd],
  ![.cz, .zg, .zg, .zg, .zg, .hd],
  ![.cz, .zf, .zf, .zf, .zf, .hd],
  ![.cn, .zf, .zf, .zf, .zf, .hd],
  ![.cn, .zg, .zg, .zg, .zg, .hd],
  ![.ce, .zg, .zg, .zg, .zg, .hd]]

noncomputable def exPos (_ : ℕ) : Config 6 := fun i => ip (exInt i)

/-- The line of the table for time `t`; the last one stays. -/
def exIdx (t : ℕ) : Fin 35 := ⟨min t 34, by omega⟩

def exNext (τ : Fin 35) : Fin 35 := ⟨min (τ + 1) 34, by omega⟩

theorem exIdx_succ (t : ℕ) : exIdx (t + 1) = exNext (exIdx t) := Fin.ext (by simp only [exIdx, exNext]; omega)

/-- Sight between the six places. -/
def exSees (i j : Fin 6) : Bool :=
  decide (∀ l, l ≠ i → l ≠ j → ¬ (((exInt i).1 - (exInt l).1) * ((exInt j).2 - (exInt l).2) =
      ((exInt i).2 - (exInt l).2) * ((exInt j).1 - (exInt l).1) ∧
    ((exInt i).1 - (exInt l).1) * ((exInt j).1 - (exInt l).1) + ((exInt i).2 - (exInt l).2) * ((exInt j).2 - (exInt l).2) < 0))

theorem exInt_injective : Function.Injective exInt := by
  have : ∀ i j, exInt i = exInt j → i = j := by decide +kernel
  exact fun i j => this i j

theorem exSees_iff (t : ℕ) (i j : Fin 6) : SeesOpaque (exPos t) i j ↔ exSees i j = true := by
  unfold exSees
  rw [decide_eq_true_iff]
  constructor
  · rintro h l h1 h2 ⟨h3, h4⟩
    exact not_sees_of_sbtw (s := exPos t) (sbtw_ip h3 h4) h
  · exact fun h l h1 h2 hm => h l h1 h2 (int_of_mem (exInt_injective.ne h2.symm) hm)

def exView (x : Fin 6 → Col3) (i : Fin 6) : Finset Col3 := (Finset.univ.filter fun j => j ≠ i ∧ exSees i j = true).image x

theorem ex_view (t : ℕ) (x : Fin 6 → Col3) (i : Fin 6) : view (exPos t) x i = exView x i := by
  ext y
  rw [mem_view]
  simp only [exView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc, exSees_iff]

theorem ex_robot : ∀ τ : Fin 35, ∀ i, i ≠ 0 → exCol (exNext τ) i = (robotRule keepOld (exCol τ i) (exView (exCol τ) i)).1 := by
  decide +kernel

theorem ex_centre : ∀ τ : Fin 35, exCol (exNext τ) 0 = (centreRule false (exCol τ 0) (exView (exCol τ) 0)).1 := by decide +kernel

theorem ex_hm : ∀ τ : Fin 35, ∀ i, i ≠ 0 → exCol (exNext τ) i = .hm → i = 5 := by decide +kernel

theorem ex_vm : ∀ τ : Fin 35, ∀ i, i ≠ 0 → exCol (exNext τ) i = .vm → exSees i 0 = true ∧ isCen (exCol τ 0) = true := by decide +kernel

theorem ex_facing (t : ℕ) : Facing (exPos t) 0 := by
  have h : ∀ i : Fin 6, i ≠ 0 → ∃ j, ((exInt i).1 - (exInt 0).1) * ((exInt j).2 - (exInt 0).2) =
      ((exInt i).2 - (exInt 0).2) * ((exInt j).1 - (exInt 0).1) ∧
    ((exInt i).1 - (exInt 0).1) * ((exInt j).1 - (exInt 0).1) + ((exInt i).2 - (exInt 0).2) * ((exInt j).2 - (exInt 0).2) < 0 := by
    decide +kernel
  intro i hi
  obtain ⟨j, h1, h2⟩ := h i hi
  exact ⟨j, sbtw_ip h1 h2⟩

/-- **A run of the rule with its hops, with stops at the start**: six robots whose movement is dead from the beginning (mobility faults
in every hop).  All hypotheses of `restartsBounded_of_hops` hold, for every hop rule `ρ`. -/
theorem ex_run (ρ : HopRule) : HopRun ρ keepOld exPos (fun t => exCol (exIdx t)) 0 ∧ Begin3 exPos (fun t => exCol (exIdx t)) 0 := by
  have rob : ∀ t i, i ≠ 0 → LookAt keepOld exPos (fun t => exCol (exIdx t)) t t i (exCol (exIdx (t + 1)) i) := fun t i hi =>
    ⟨le_rfl, fun u h1 h2 => by rw [le_antisymm h2 h1], by rw [ex_view, exIdx_succ]; exact ex_robot _ i hi⟩
  have cent : ∀ t, exCol (exIdx (t + 1)) 0 = (centreRule false (exCol (exIdx t) 0) (view (exPos t) (exCol (exIdx t)) 0)).1 := fun t => by
    rw [ex_view, exIdx_succ]; exact ex_centre _
  have fol : ∀ x t i d, Follows exPos (fun t => exCol (exIdx t)) x t i d := fun x t i d =>
    ⟨fun _ => 0, monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩, fun e _ _ => by simp [exPos]⟩
  refine ⟨⟨⟨fun t => ip_injective.comp exInt_injective, fun _ _ _ => rfl, fun t i hi => Or.inr ⟨t, rob t i hi⟩, fun t => Or.inr
    ⟨false, t, le_rfl, fun u h1 h2 => by rw [le_antisymm h2 h1], cent t⟩⟩, fun t i hi _ h => ?_, fun t i hi _ h => ?_, fun t => Or.inr
    ⟨false, t, le_rfl, fun u h1 h2 => by rw [le_antisymm h2 h1], by simp [ex_facing t], cent t⟩⟩, ⟨by decide +kernel, ?_, ?_, ?_⟩⟩
  · have := ex_vm (exIdx t) i hi (by rw [← exIdx_succ]; exact h)
    exact ⟨t, h ▸ rob t i hi, 0, hi.symm, (exSees_iff t i 0).2 this.1, this.2, 1, Or.inl rfl, fol _ _ _ _⟩
  · obtain rfl := ex_hm (exIdx t) i hi (by rw [← exIdx_succ]; exact h)
    have s1 : exPos t 1 ∈ (hview (exPos t) 5).2 := mem_hview.2 ⟨1, by decide, (exSees_iff t 5 1).2 (by decide +kernel), rfl⟩
    have s3 : exPos t 3 ∈ (hview (exPos t) 5).2 := mem_hview.2 ⟨3, by decide, (exSees_iff t 5 3).2 (by decide +kernel), rfl⟩
    obtain ⟨v, hv⟩ := (ρ.pos (hview (exPos t) 5) ⟨_, s1, _, s3, by
      change cr (exPos t 5) (exPos t 1) (exPos t 3) ≠ 0
      simp [exPos, exInt, cr, wedge, ip]; norm_num⟩).2
    exact ⟨t, h ▸ rob t 5 hi, v, hv, fol _ _ _ _⟩
  · have : ∀ i : Fin 6, i ≠ 0 → exCol (exIdx 0) i = .nf := by decide +kernel
    exact fun i hi => Or.inl (this i hi)
  · have : ∀ i : Fin 6, i ≠ 0 → exCol (exIdx 0) i = .nf := by decide +kernel
    exact fun i hi _ => this i hi
  · exact ⟨0, 1, 3, by simp [exPos, exInt, cr, wedge, ip]⟩

/-- **The run has a restart** (from CN, at time 17), so the bound `2 N` is not an empty statement. -/
theorem ex_restart : 17 ∈ restarts (fun t => exCol (exIdx t)) 0 := ⟨by decide +kernel, Or.inr (Or.inl (by decide +kernel))⟩

/-- **The hypotheses of `restartsBounded_of_geo` hold for a run with a restart.** -/
theorem ex_runGeo : RunGeo exPos (fun t => exCol (exIdx t)) 0 := by
  have nl : NonLinear (exPos 0) := ⟨0, 1, 3, by simp [exPos, exInt, cr, wedge, ip]⟩
  exact ⟨fun _ => nl, fun _ _ _ _ _ _ _ => ⟨fun _ _ _ _ _ _ h => h, fun _ _ _ _ => by simp [PerpHop, exPos], fun _ _ _ _ _ _ _ => rfl, nl⟩,
    fun _ _ _ _ _ => ⟨fun _ _ _ _ _ _ h => h, fun _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ => rfl⟩⟩

end Example

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleThree
