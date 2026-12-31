module

public import MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
public import MobilityMatters.Survey.PatternSequences.Lights.Turns

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S4, pieces P1 to P4: signal, place, finish, identify

Hub task #6884, part of [Das2020Luminous] Theorem 17 (p. 90595) for `q(start) > 1`.  The rule is that
of `SymmetricDesign.lean` (#6867), **a different algorithm from the one of the paper; Algorithms 1 to 9
are NOT FORMALISED**.  This file proves its four phase statements `Signal`, `Place`, `Finish` and
`Identify`, in the ASYNC event system of `EventSteps.lean`: *Looks* are stale (p. 90580) and moves are
non-rigid (p. 90579).  **No survey row is proved here.**

**Coordinates.**  Without `off` robots a configuration is `conf T f z`: robot `i` has the colour `f i`
and the coordinate `z i` in its sector.  The frame class stands at 1, so all robots compute the same
centre and sectors (`Fam.framePts_data`, `Fam.loc_iff`), and the rule `Ans` becomes the rule `Act` on
colours and complex numbers (`Fam.ans_iff`).

**Stages.**  A phase is one or two stages.  In a stage every robot has one goal, a colour and a
coordinate; a robot with nothing to do has its own ones.  `Way` is the invariant: every robot is as at the
start of the stage, or it has its new colour and is on the segment to its goal.  A sector is convex
(`cone_segment`), and lanes and levels are constant on the segments that matter.  So on the way the
guards still name the same pattern, and every fresh answer leads to the same goal (`Does`).  Then
`later_arrive` (`Turns.lean`, #6881) gives the arrival of all robots, without pending decisions
(`stage`).

| phase | stages |
|---|---|
| P1 | leaders to the level of the first pattern; frame `init → form` |
| P2 | leaders `up → down` across to the lane of the place, groups to their places; frame `form → done` |
| P3 | leaders down their lane to the place |
| P4 | leaders `down → up`, then up their lane, each at its own time; frame `done → form` |

**The level test of `doneForm`.**  In P4 the frame may turn to `form` only when all leaders are `up` at
the level of the *next* pattern.  `doneForm_exact`: on the way this happens exactly when all leaders
have arrived.  `weak_level_test`: with "any level" in place of "the next level" it is wrong.  If some
level `j` is below the next one, a non-rigid move may stop a leader there, and with the colour `form`
that state signals pattern `j`.  This needs a stop at one exact point, so random simulated stops do not
find it (limit named in `SymmetricDesign.lean`).  *Limit:* `weak_level_test` gives the stop and the
wrong signal, not a full fair run of the changed rule.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| P1, first signal; in place of Lemma 4 (start), p. 90585 | `signal` | PROVED (`Signal`, for the rule of design B) |
| P2, groups in place; in place of Lemmas 8, 12, 15, pp. 90586, 90589, 90591 | `place` | PROVED (`Place`, for the rule of design B) |
| P3, the leaders complete the pattern; in place of the last case of Lemma 15, p. 90591 | `finish` | PROVED (`Finish`, for the rule of design B) |
| P4, the next pattern; in place of Lemma 4, p. 90585 | `identify` | PROVED (`Identify`, for the rule of design B) |
| Lemmas 4, 8, 12, 15 as printed | none | NOT FORMALISED |
| all phase statements, for the assembly | `phases_of_shows` | PROVED (CONDITIONAL: `Shows`, P5; proved in `SymmetricPlans.lean` as `shows_formed`) |
| the rule in sector coordinates | `Act`, `Fam.ans_iff` | DEFINED, PROVED |
| the sector of a robot is unique | `sector_unique` | PROVED (`a, b < q`; proof in `SymmetricPlan.lean`) |
| one stage with stale *Looks* and non-rigid moves | `Way`, `Does`, `stage` | DEFINED, DEFINED, PROVED |
| the level test of `doneForm` is exact; a weaker one is wrong | `doneForm_exact`, `weak_level_test` | PROVED |

Import closure: 60 of 60 (`SymmetricDesign.lean` 58, `Turns.lean`, this file).  Axioms: `propext`,
`Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.SymmetricPhases

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps
open MobilityMatters.Survey.PatternSequences.Lights.SymmetricDesign
open MobilityMatters.Survey.PatternSequences.Lights.Turns (Heads Harmless Evt Later At Between arrived
  arrived_of_mem later_arrive)

noncomputable section

open Classical

variable {g μ m n q u : ℕ}

/-! ### Sectors: uniqueness and convexity

`exp_sector`, `sector_unique` and `one_mem_cone` are applications of the lemmas of
`SymmetricPlan.lean` (#6892). -/

private theorem exp_sector (q a : ℕ) : Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) =
    Complex.exp (((a * (2 * Real.pi / q) : ℝ) : ℂ) * Complex.I) := Cone.exp_sector q a

/-- The sector is unique. -/
private theorem sector_unique {q a b : ℕ} (ha : a < q) (hb : b < q) {z z' : ℂ} (hz : z ∈ Cone q)
    (hz' : z' ∈ Cone q)
    (h : z * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) =
      z' * Complex.exp (2 * Real.pi * (b : ℕ) / q * Complex.I)) : a = b :=
  Cone.sector_unique ha hb hz hz' h

private theorem one_mem_cone {q : ℕ} (hq : 0 < q) : (1 : ℂ) ∈ Cone q := Cone.one_mem hq


/-- The sector `Cone q` as the intersection of two half-planes, each with one of the two rays of its
boundary line. -/
theorem cone_iff (hq : 2 ≤ q) (z : ℂ) : z ∈ Cone q ↔ (0 < z.im ∨ z.im = 0 ∧ 0 < z.re) ∧
    (z.im * Real.cos (2 * Real.pi / q) - z.re * Real.sin (2 * Real.pi / q) < 0 ∨
      z.im * Real.cos (2 * Real.pi / q) - z.re * Real.sin (2 * Real.pi / q) = 0 ∧
        z.re * Real.cos (2 * Real.pi / q) + z.im * Real.sin (2 * Real.pi / q) < 0) := by
  have hπ := Real.pi_pos
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd0 : 0 < 2 * Real.pi / q := by positivity
  have hdπ : 2 * Real.pi / q ≤ Real.pi := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold Cone
  simp only [Set.mem_ofPred_eq]
  generalize 2 * Real.pi / (q : ℝ) = d at *
  by_cases hz : z = 0
  · subst hz; simp
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e1 : z.re = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have e2 : z.im = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have e3 : z.im * Real.cos d - z.re * Real.sin d = ‖z‖ * Real.sin (z.arg - d) := by
    rw [Real.sin_sub, e1, e2]; ring
  have e4 : z.re * Real.cos d + z.im * Real.sin d = ‖z‖ * Real.cos (z.arg - d) := by
    rw [Real.cos_sub, e1, e2]; ring
  have l1 := Complex.arg_le_pi z
  rw [e3, e4]
  constructor
  · rintro ⟨-, h0, h1⟩
    constructor
    · rcases (Complex.arg_nonneg_iff.1 h0).lt_or_eq with h | h
      · exact .inl h
      · refine .inr ⟨h.symm, ?_⟩
        have hs : Real.sin z.arg = 0 := by
          rw [e2] at h
          exact (mul_eq_zero.1 h.symm).resolve_left hr.ne'
        have : z.arg = 0 := by
          by_contra hne
          exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 (Ne.symm hne)) (by linarith)).ne' hs
        rw [e1, this, Real.cos_zero, mul_one]; exact hr
    · by_cases h : -Real.pi < z.arg - d
      · exact .inl (mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) h))
      · have : z.arg - d = -Real.pi := by linarith
        rw [this]
        exact .inr ⟨by simp, by simpa using hr⟩
  · rintro ⟨h1, h2⟩
    have h0 : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 (h1.elim le_of_lt fun h => h.1.ge)
    refine ⟨hz, h0, ?_⟩
    by_contra hcon
    push Not at hcon
    have hs : 0 ≤ Real.sin (z.arg - d) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact absurd h2 (not_lt.2 (mul_nonneg hr.le hs))
    · have hs0 := (mul_eq_zero.1 h2).resolve_left hr.ne'
      have : z.arg - d = 0 := by
        by_contra hne
        exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (by linarith) (Ne.symm hne))
          (by linarith)).ne' hs0
      rw [this, Real.cos_zero, mul_one] at h3
      linarith

theorem cone_add (hq : 2 ≤ q) {z w : ℂ} (hz : z ∈ Cone q) (hw : w ∈ Cone q) : z + w ∈ Cone q := by
  rw [cone_iff hq] at *
  simp only [Complex.add_re, Complex.add_im]
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h3, h4⟩ := hw
  constructor
  · rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h3 with h3 | ⟨h3, h3'⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · right; constructor <;> linarith
  · rcases h2 with h1 | ⟨h1, h1'⟩ <;> rcases h4 with h3 | ⟨h3, h3'⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · right; constructor <;> linarith

theorem cone_smul {z : ℂ} (hz : z ∈ Cone q) {r : ℝ} (hr : 0 < r) : (r : ℂ) * z ∈ Cone q := by
  obtain ⟨h0, h1, h2⟩ := hz
  refine ⟨mul_ne_zero (by exact_mod_cast hr.ne') h0, ?_, ?_⟩ <;> rwa [Complex.arg_real_mul _ hr]

/-- **A sector is convex**: a robot that is stopped on its way stays in its sector. -/
theorem cone_segment (hq : 2 ≤ q) {z w x : ℂ} (hz : z ∈ Cone q) (hw : w ∈ Cone q)
    (hx : x ∈ segment ℝ z w) : x ∈ Cone q := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hw
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : a = 1 := by linarith
    simpa using hz
  rw [Complex.real_smul, Complex.real_smul]
  exact cone_add hq (cone_smul hz ha) (cone_smul hw hb)

/-! ### Lanes and levels -/

section PlanFacts
variable {p : Plan m g μ} {S : Fin m → Finset P}

theorem conj_dir (hd : ‖p.dir‖ = 1) : p.dir * (starRingEnd ℂ) p.dir = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]; simp

theorem lane_above (hp : p.Good q S) (i j : Fin m) : p.lane (p.above i j) = p.lane (p.lead i) := by
  rw [Plan.above, Plan.at', Plan.lane, mul_assoc, conj_dir hp.dir_mem.2.2, mul_one]

theorem height_above (hp : p.Good q S) (i j : Fin m) : p.height (p.above i j) = p.lvl j := by
  rw [Plan.above, Plan.at', Plan.height, mul_assoc, conj_dir hp.dir_mem.2.2, mul_one]

theorem above_eq (hp : p.Good q S) (i j : Fin m) :
    p.above i j = p.lead i + ((p.lvl j - p.height (p.lead i) : ℝ) : ℂ) * p.dir := by
  have h1 : p.lead i = (⟨p.height (p.lead i), p.lane (p.lead i)⟩ : ℂ) * p.dir := by
    have : (⟨p.height (p.lead i), p.lane (p.lead i)⟩ : ℂ) = p.lead i * (starRingEnd ℂ) p.dir := rfl
    rw [this, mul_assoc, mul_comm _ p.dir, conj_dir hp.dir_mem.2.2, mul_one]
  have h2 : (⟨p.lvl j, p.lane (p.lead i)⟩ : ℂ) = ⟨p.height (p.lead i), p.lane (p.lead i)⟩ +
      ((p.lvl j - p.height (p.lead i) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [Plan.above, Plan.at', h2, add_mul, ← h1]

theorem above_mem (hq : 2 ≤ q) (hp : p.Good q S) (i j : Fin m) : p.above i j ∈ Cone q := by
  rw [above_eq hp]
  exact cone_add hq (hp.lead_mem i) (cone_smul hp.dir_mem.1 (sub_pos.2 (hp.below i j)))

theorem lead_ne_above (hp : p.Good q S) (i j : Fin m) : p.lead i ≠ p.above i j := fun h => by
  have := hp.below i j
  rw [h, height_above hp] at this
  exact lt_irrefl _ this

theorem lane_segment {z w x : ℂ} {v : ℝ} (hx : x ∈ segment ℝ z w) (hz : p.lane z = v)
    (hw : p.lane w = v) : p.lane x = v := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx
  have : p.lane (a • z + b • w) = a * p.lane z + b * p.lane w := by
    simp only [Plan.lane, Complex.real_smul, add_mul, mul_assoc, Complex.add_im, Complex.im_ofReal_mul]
  rw [this, hz, hw, ← add_mul, hab, one_mul]

theorem height_segment {z w x : ℂ} {v : ℝ} (hx : x ∈ segment ℝ z w) (hz : p.height z = v)
    (hw : p.height w = v) : p.height x = v := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx
  have : p.height (a • z + b • w) = a * p.height z + b * p.height w := by
    simp only [Plan.height, Complex.real_smul, add_mul, mul_assoc, Complex.add_re,
      Complex.re_ofReal_mul]
  rw [this, hz, hw, ← add_mul, hab, one_mul]

end PlanFacts

/-! ### Configurations in coordinates -/

/-- The point with the offset `w` from `c`. -/
def offPt (c : P) (w : ℂ) : P := !₂[(pgC c + w).re, (pgC c + w).im]

theorem pgC_offPt (c : P) (w : ℂ) : pgC (offPt c w) = pgC c + w := by
  apply Complex.ext <;> simp [pgC, offPt]

theorem rel_offPt (c : P) (w : ℂ) : rel c (offPt c w) = w := by
  rw [rel, pgC_offPt]; ring

theorem eq_offPt {c x : P} {w : ℂ} : rel c x = w ↔ x = offPt c w := by
  refine ⟨fun h => pgC_injective ?_, fun h => h ▸ rel_offPt c w⟩
  rw [pgC_offPt, ← h, rel]; ring

variable (T : Team n q g μ u)

/-- The point with the coordinate `w` in the sector of robot `i`. -/
def pnt (i : Fin n) (w : ℂ) : P := offPt T.c (w * T.sec i)

/-- The configuration in which robot `i` has the colour `f i` and the coordinate `z i`. -/
def conf (f : Fin n → Col g μ) (z : Fin n → ℂ) : Snap n (Fintype.card (Col g μ)) :=
  fun i => (pnt T i (z i), code g μ (f i))

/-- What the robots see in `conf T f z`. -/
def Vis (f : Fin n → Col g μ) (z : Fin n → ℂ) : Seen g μ := seen (Finset.univ.image (conf T f z))

/-- The colours fit to the jobs, the frame stands at 1, and every robot is in its sector. -/
structure Fam (f : Fin n → Col g μ) (z : Fin n → ℂ) : Prop where
  cone : ∀ i, z i ∈ Cone q
  frame : ∀ i, T.job i = .init → (f i).frame ∧ z i = 1
  lead : ∀ i, T.job i = .up → (f i).leader
  grp : ∀ i j, T.job i = .grp j → f i = .grp j

variable {T}

theorem sec_ne (i : Fin n) : T.sec i ≠ 0 := by
  obtain ⟨a, -, h⟩ := T.sec_mem i
  rw [h]
  exact mul_ne_zero T.base_ne (Complex.exp_ne_zero _)

theorem pnt_inj {i : Fin n} {v w : ℂ} (h : pnt T i v = pnt T i w) : v = w := by
  have := congrArg (rel T.c) h
  rw [pnt, pnt, rel_offPt, rel_offPt] at this
  exact mul_right_cancel₀ (sec_ne i) this

theorem pnt_segment {i : Fin n} {v w : ℂ} {y : P} (h : y ∈ segment ℝ (pnt T i v) (pnt T i w)) :
    ∃ x ∈ segment ℝ v w, y = pnt T i x := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨a • v + b • w, ⟨a, b, ha, hb, hab, rfl⟩, pgC_injective ?_⟩
  have : pgC (a • pnt T i v + b • pnt T i w) = a • pgC (pnt T i v) + b • pgC (pnt T i w) := by
    show pgCL _ = a • pgCL _ + b • pgCL _
    rw [map_add, map_smul, map_smul]
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  rw [this, pnt, pnt, pnt, pgC_offPt, pgC_offPt, pgC_offPt]
  simp only [Complex.real_smul]
  linear_combination pgC T.c * hab'

/-- Every job that `Team.cover` promises is present. -/
theorem exists_job (hq : 0 < q) {l : Col g μ}
    (hl : l = .init ∨ l = .up ∨ ∃ j : Fin g, j.1 < u ∧ l = .grp j) : ∃ i, T.job i = l := by
  have h : T.base * Complex.exp (2 * Real.pi * (0 : ℕ) / q * Complex.I) ∈
      (Finset.univ.filter fun i => T.job i = l).image T.sec := by
    rw [T.cover l hl]
    exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 hq, rfl⟩
  obtain ⟨i, hi, -⟩ := Finset.mem_image.1 h
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

namespace Fam
variable {f : Fin n → Col g μ} {z : Fin n → ℂ} (hF : Fam T f z)
include hF

theorem frame_iff (i : Fin n) : (f i).frame ↔ T.job i = .init := by
  refine ⟨fun h => ?_, fun h => (hF.frame i h).1⟩
  rcases T.job_ok i with h' | h' | ⟨j, h'⟩
  · exact h'
  · have := hF.lead i h'
    cases e : f i <;> rw [e] at h this <;> first | exact h.elim | exact this.elim
  · rw [hF.grp i j h'] at h; exact h.elim

theorem leader_iff (i : Fin n) : (f i).leader ↔ T.job i = .up := by
  refine ⟨fun h => ?_, fun h => hF.lead i h⟩
  rcases T.job_ok i with h' | h' | ⟨j, h'⟩
  · have := (hF.frame i h').1
    cases e : f i <;> rw [e] at h this <;> first | exact h.elim | exact this.elim
  · exact h'
  · rw [hF.grp i j h'] at h; exact h.elim

theorem grp_iff (i : Fin n) (j : Fin g) : f i = .grp j ↔ T.job i = .grp j := by
  refine ⟨fun h => ?_, fun h => hF.grp i j h⟩
  rcases T.job_ok i with h' | h' | ⟨j', h'⟩
  · have := (hF.frame i h').1
    rw [h] at this; exact this.elim
  · have := hF.lead i h'
    rw [h] at this; exact this.elim
  · rw [h', ← hF.grp i j' h', h]

theorem ne_off (i : Fin n) : f i ≠ .off := fun h => by
  rcases T.job_ok i with h' | h' | ⟨j', h'⟩
  · have := (hF.frame i h').1
    rw [h] at this; exact this.elim
  · have := hF.lead i h'
    rw [h] at this; exact this.elim
  · have := hF.grp i j' h'
    rw [h] at this; cases this

omit hF in
theorem forall_vis {Q : P × Col g μ → Prop} :
    (∀ a ∈ Vis T f z, Q a) ↔ ∀ i, Q (pnt T i (z i), f i) := by
  simp [Vis, seen, conf]

omit hF in
theorem mem_vis (i : Fin n) : (pnt T i (z i), f i) ∈ Vis T f z :=
  forall_vis (Q := fun a => a ∈ Vis T f z).1 (fun _ h => h) i

theorem mem_framePts {y : P} : y ∈ framePts (Vis T f z) ↔
    ∃ a < q, y = offPt T.c (T.base * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I)) := by
  simp only [framePts, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hf⟩, rfl⟩
    revert hf
    refine forall_vis (T := T) (f := f) (z := z) (Q := fun a => a.2.frame → ∃ b < q,
      a.1 = offPt T.c (T.base * Complex.exp (2 * Real.pi * (b : ℕ) / q * Complex.I))).2 (fun i hi => ?_) a ha
    have hj := (hF.frame_iff i).1 hi
    obtain ⟨b, hb, e⟩ := T.sec_mem i
    refine ⟨b, hb, ?_⟩
    show pnt T i (z i) = _
    rw [← e, pnt, (hF.frame i hj).2, one_mul]
  · rintro ⟨a, ha, rfl⟩
    have h : T.base * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) ∈
        (Finset.univ.filter fun i => T.job i = .init).image T.sec := by
      rw [T.cover _ (.inl rfl)]
      exact Finset.mem_image.2 ⟨a, Finset.mem_range.2 ha, rfl⟩
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
    have hj := (Finset.mem_filter.1 hi).2
    exact ⟨_, ⟨mem_vis i, (hF.frame i hj).1⟩, by
      show pnt T i (z i) = _
      rw [pnt, (hF.frame i hj).2, one_mul, e]⟩

/-- The frame class has `q` points, and its centroid is the centre. -/
theorem framePts_data (hq : 2 ≤ q) :
    (framePts (Vis T f z)).card = q ∧ centroid (framePts (Vis T f z)) = T.c := by
  have hζ := Complex.isPrimitiveRoot_exp q (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / q) with hz
  have hpow : ∀ a : ℕ, Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I) = ζ ^ a := fun a => by
    rw [hz, ← Complex.exp_nat_mul]; congr 1; ring
  have himg : framePts (Vis T f z) =
      (Finset.range q).image fun a : ℕ => offPt T.c (T.base * ζ ^ a) := by
    ext y
    rw [hF.mem_framePts]
    simp only [hpow, Finset.mem_image, Finset.mem_range, eq_comm]
  have hinj : Set.InjOn (fun a : ℕ => offPt T.c (T.base * ζ ^ a)) (Finset.range q) := by
    intro a ha b hb h
    have := congrArg (rel T.c) h
    simp only [rel_offPt] at this
    exact hζ.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
      (mul_left_cancel₀ T.base_ne this)
  have hcard : (framePts (Vis T f z)).card = q := by
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨hcard, pgC_injective ?_⟩
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [pgC_centroid, hcard, himg, Finset.sum_image hinj]
  simp only [pgC_offPt, Finset.sum_add_distrib, ← Finset.mul_sum, hζ.geom_sum_eq_zero (by omega),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_zero, add_zero]
  field_simp

theorem loc_iff (hq : 2 ≤ q) (i : Fin n) {v : ℂ} (hv : v ∈ Cone q) {w : ℂ} {y : P} :
    Loc (Vis T f z) (pnt T i v) w y ↔ w = v ∧ y = pnt T i 1 := by
  obtain ⟨h1, h2⟩ := hF.framePts_data hq
  obtain ⟨a, ha, e⟩ := T.sec_mem i
  unfold Loc
  rw [h1, h2, hF.mem_framePts, pnt, rel_offPt]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, hw, h⟩
    rw [rel_offPt, e] at h
    have h' := mul_left_cancel₀ T.base_ne (by linear_combination h :
      T.base * (v * Complex.exp (2 * Real.pi * (a : ℕ) / q * Complex.I)) =
        T.base * (w * Complex.exp (2 * Real.pi * (b : ℕ) / q * Complex.I)))
    obtain rfl := sector_unique ha hb hv hw h'
    exact ⟨(mul_right_cancel₀ (Complex.exp_ne_zero _) h').symm, by rw [pnt, one_mul, e]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨a, ha, by rw [pnt, one_mul, e]⟩, hv, by rw [pnt, rel_offPt, one_mul]⟩

theorem is_iff (hq : 2 ≤ q) (i : Fin n) {w : ℂ} : Is (Vis T f z) (pnt T i (z i)) w ↔ w = z i := by
  simp [Is, hF.loc_iff hq i (hF.cone i)]

theorem dest_iff (hq : 2 ≤ q) (i : Fin n) {w : ℂ} {D : P} :
    Dest (Vis T f z) (pnt T i (z i)) w D ↔ D = pnt T i w := by
  simp only [Dest, hF.loc_iff hq i (hF.cone i), (hF.framePts_data hq).2]
  constructor
  · rintro ⟨_, _, ⟨-, rfl⟩, h⟩
    rw [pnt, rel_offPt, one_mul] at h
    exact eq_offPt.1 h
  · rintro rfl
    exact ⟨_, _, ⟨rfl, rfl⟩, by rw [pnt, pnt, rel_offPt, rel_offPt, one_mul]⟩

end Fam

/-! ### The rule in coordinates -/

section Rule
variable (T) (p : Plan m g μ) (f : Fin n → Col g μ) (z : Fin n → ℂ)

/-- The whole frame class shows `l`. -/
def FS (l : Col g μ) : Prop := ∀ k, T.job k = .init → f k = l
/-- All leaders show `l` at coordinate `w`. -/
def LA (l : Col g μ) (w : ℂ) : Prop := ∀ k, T.job k = .up → f k = l ∧ z k = w
/-- Every group `j` that is present is at `t j`. -/
def GA (t : Fin g → ℂ) : Prop := ∀ k j, T.job k = .grp j → z k = t j

/-- **The rule `Ans` in coordinates**, for a configuration without `off` robots: robot `i` may take
the colour `l'` and go to the coordinate `v` (`Fam.ans_iff`). -/
inductive Act (i : Fin n) : Col g μ → ℂ → Prop
  | upInit (hi : f i = .up) (h : FS T f .init) : Act i .up (p.above p.first p.first)
  | initForm (hi : f i = .init) (hL : LA T f z .up (p.above p.first p.first)) : Act i .form (z i)
  | cross (hi : (f i).leader) (h : FS T f .form) (e : Fin m) (he : p.height (z i) = p.lvl e) :
      Act i .down (p.above e e)
  | group (j : Fin g) (hi : f i = .grp j) (h : FS T f .form) (e : Fin m)
      (hL : ∀ k, T.job k = .up → p.height (z k) = p.lvl e) : Act i (.grp j) (p.tar e j)
  | formDone (hi : f i = .form) (e : Fin m) (hL : LA T f z .down (p.above e e))
      (hG : GA T z (p.tar e)) : Act i (.done (p.occ e)) (z i)
  | descend (hi : f i = .down) (k : Fin μ) (h : FS T f (.done k)) (e : Fin m)
      (hl : p.lane (z i) = p.lane (p.lead e)) (hne : z i ≠ p.lead e) : Act i .down (p.lead e)
  | turn (hi : f i = .down) (k : Fin μ) (h : FS T f (.done k)) (e : Fin m) (hx : z i = p.lead e)
      (hL : LA T f z .down (p.lead e) ∨ ∃ r, f r = .up) : Act i .up (z i)
  | upNext (hi : f i = .up) (e : Fin m) (h : FS T f (.done (p.occ e))) (hG : GA T z (p.tar e))
      (hl : p.lane (z i) = p.lane (p.lead e)) : Act i .up (p.above e (p.nxt e))
  | doneForm (e : Fin m) (hi : f i = .done (p.occ e)) (hG : GA T z (p.tar e))
      (hL : LA T f z .up (p.above e (p.nxt e))) : Act i .form (z i)

end Rule

namespace Fam
variable {p : Plan m g μ} {f : Fin n → Col g μ} {z : Fin n → ℂ} (hF : Fam T f z)
include hF

theorem noOff : ∀ a ∈ Vis T f z, a.2 ≠ .off :=
  forall_vis (Q := fun a => a.2 ≠ .off).2 fun i => hF.ne_off i

theorem frameShows_iff {l : Col g μ} : FrameShows (Vis T f z) l ↔ FS T f l := by
  refine ⟨fun h k hk => ?_, fun h => ⟨hF.noOff, ?_⟩⟩
  · exact forall_vis (Q := fun a => a.2.frame → a.2 = l).1 h.2 k ((hF.frame_iff k).2 hk)
  · exact forall_vis (Q := fun a => a.2.frame → a.2 = l).2 fun k hk => h k ((hF.frame_iff k).1 hk)

theorem leadersAt_iff (hq : 2 ≤ q) {l : Col g μ} {w : ℂ} :
    LeadersAt (Vis T f z) l w ↔ LA T f z l w := by
  unfold LeadersAt
  rw [forall_vis (Q := fun a => a.2.leader → a.2 = l ∧ Is (Vis T f z) a.1 w)]
  simp only [hF.is_iff hq, hF.leader_iff, LA, eq_comm (a := w)]

theorem groupsAt_iff (hq : 2 ≤ q) {t : Fin g → ℂ} : GroupsAt (Vis T f z) t ↔ GA T z t := by
  unfold GroupsAt
  rw [forall_vis (Q := fun a => ∀ j, a.2 = .grp j → Is (Vis T f z) a.1 (t j))]
  simp only [hF.is_iff hq, hF.grp_iff, GA, eq_comm (a := t _)]

theorem level_iff (hq : 2 ≤ q) {r : ℝ} :
    (∀ a ∈ Vis T f z, a.2.leader → ∃ w, Is (Vis T f z) a.1 w ∧ p.height w = r) ↔
      ∀ k, T.job k = .up → p.height (z k) = r := by
  rw [forall_vis (Q := fun a => a.2.leader → ∃ w, Is (Vis T f z) a.1 w ∧ p.height w = r)]
  simp only [hF.is_iff hq, hF.leader_iff, exists_eq_left]

omit hF in
theorem someUp_iff : (∃ a ∈ Vis T f z, a.2 = .up) ↔ ∃ r, f r = .up := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact forall_vis (Q := fun a => a.2 = .up → ∃ r, f r = .up).2 (fun i hi => ⟨i, hi⟩) a ha h
  · rintro ⟨r, h⟩
    exact ⟨_, mem_vis r, h⟩

/-- In a configuration without `off` robots the rule `Ans` is `Act`. -/
theorem ans_iff (hq : 2 ≤ q) (i : Fin n) {l' : Col g μ} {D : P} :
    Ans p (Vis T f z) (pnt T i (z i)) (f i) l' D ↔ ∃ v, D = pnt T i v ∧ Act T p f z i l' v := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ : ∃ l, f i = l := ⟨_, rfl⟩
    rw [hl] at h
    cases h with
    | paint _ => exact absurd hl (hF.ne_off i)
    | upInit h hD => exact ⟨_, (hF.dest_iff hq i).1 hD, .upInit hl (hF.frameShows_iff.1 h)⟩
    | initForm h hL => exact ⟨_, rfl, .initForm hl ((hF.leadersAt_iff hq).1 hL)⟩
    | cross hl' h e w hw he hD =>
      obtain rfl := (hF.is_iff hq i).1 hw
      exact ⟨_, (hF.dest_iff hq i).1 hD, .cross (hl ▸ hl') (hF.frameShows_iff.1 h) e he⟩
    | group j h e hL hD =>
      exact ⟨_, (hF.dest_iff hq i).1 hD, .group j hl (hF.frameShows_iff.1 h) e
        ((hF.level_iff hq).1 hL)⟩
    | formDone e h hL hG =>
      exact ⟨_, rfl, .formDone hl e ((hF.leadersAt_iff hq).1 hL) ((hF.groupsAt_iff hq).1 hG)⟩
    | descend k h e w hw he hne hD =>
      obtain rfl := (hF.is_iff hq i).1 hw
      exact ⟨_, (hF.dest_iff hq i).1 hD, .descend hl k (hF.frameShows_iff.1 h) e he hne⟩
    | turn k h e hx hL =>
      exact ⟨_, rfl, .turn hl k (hF.frameShows_iff.1 h) e ((hF.is_iff hq i).1 hx).symm
        (hL.imp (hF.leadersAt_iff hq).1 someUp_iff.1)⟩
    | upNext e h hG w hw he hD =>
      obtain rfl := (hF.is_iff hq i).1 hw
      exact ⟨_, (hF.dest_iff hq i).1 hD, .upNext hl e (hF.frameShows_iff.1 h)
        ((hF.groupsAt_iff hq).1 hG) he⟩
    | doneForm e h hG hL =>
      exact ⟨_, rfl, .doneForm e hl ((hF.groupsAt_iff hq).1 hG) ((hF.leadersAt_iff hq).1 hL)⟩
  · rintro ⟨v, rfl, h⟩
    have hx := (hF.is_iff hq i).2 rfl
    cases h with
    | upInit hi h => rw [hi]; exact .upInit (hF.frameShows_iff.2 h) ((hF.dest_iff hq i).2 rfl)
    | initForm hi hL => rw [hi]; exact .initForm hF.noOff ((hF.leadersAt_iff hq).2 hL)
    | cross hi h e he =>
      exact .cross hi (hF.frameShows_iff.2 h) e _ hx he ((hF.dest_iff hq i).2 rfl)
    | group j hi h e hL =>
      rw [hi]
      exact .group j (hF.frameShows_iff.2 h) e ((hF.level_iff hq).2 hL) ((hF.dest_iff hq i).2 rfl)
    | formDone hi e hL hG =>
      rw [hi]
      exact .formDone e hF.noOff ((hF.leadersAt_iff hq).2 hL) ((hF.groupsAt_iff hq).2 hG)
    | descend hi k h e hl hne =>
      rw [hi]
      exact .descend k (hF.frameShows_iff.2 h) e _ hx hl hne ((hF.dest_iff hq i).2 rfl)
    | turn hi k h e he hL =>
      rw [hi]
      exact .turn k (hF.frameShows_iff.2 h) e ((hF.is_iff hq i).2 he.symm)
        (hL.imp (hF.leadersAt_iff hq).2 someUp_iff.2)
    | upNext hi e h hG hl =>
      rw [hi]
      exact .upNext e (hF.frameShows_iff.2 h) ((hF.groupsAt_iff hq).2 hG) _ hx hl
        ((hF.dest_iff hq i).2 rfl)
    | doneForm e hi hG hL =>
      rw [hi]
      exact .doneForm e hF.noOff ((hF.groupsAt_iff hq).2 hG) ((hF.leadersAt_iff hq).2 hL)

end Fam

/-- Robot `i` takes the colour `l` and goes to the coordinate `v`, perhaps after a change of colour
where it stands; or it is there with its colour. -/
def Does (T : Team n q g μ u) (p : Plan m g μ) (f : Fin n → Col g μ) (z : Fin n → ℂ) (i : Fin n)
    (l : Col g μ) (v : ℂ) : Prop :=
  (∀ l' v', Act T p f z i l' v' → l' = l ∧ (v' = v ∨ f i ≠ l ∧ v' = z i)) ∧
    ((∃ l' v', Act T p f z i l' v') ∨ (f i = l ∧ z i = v))

/-- The hypothesis of `later_arrive` for one robot, from the rule in coordinates. -/
theorem Fam.heads {f : Fin n → Col g μ} {z : Fin n → ℂ} (hF : Fam T f z) (hq : 2 ≤ q)
    (P : ℕ → Plan m g μ) {i : Fin n} {l : Col g μ} {v : ℂ} (h : Does T (P q) f z i l v) :
    Heads (prog P).R (conf T f z) i (code g μ l) (pnt T i v) := by
  have hc := (hF.framePts_data hq).1
  have key : ∀ l' D, (l', D) ∈ rulePairs P (Finset.univ.image (conf T f z)) (pnt T i (z i))
      (code g μ (f i)) ↔ ∃ v, D = pnt T i v ∧ Act T (P q) f z i ((code g μ).symm l') v := by
    intro l' D
    show Ans (P (framePts (Vis T f z)).card) (Vis T f z) _ ((code g μ).symm (code g μ (f i))) _ _ ↔ _
    rw [hc, Equiv.symm_apply_apply]
    exact hF.ans_iff hq i
  rintro ⟨l', D⟩ ho
  have ho' : (l', D) ∈ orStay (fun C => rulePairs P (pairs C)) (obs (conf T f z)) (pnt T i (z i))
    (code g μ (f i)) := ho
  by_cases hne : (rulePairs P (pairs (obs (conf T f z))) (pnt T i (z i)) (code g μ (f i))).Nonempty
  · rw [orStay_of_nonempty (R := fun C => rulePairs P (pairs C)) hne] at ho'
    have h2 : (l', D) ∈ rulePairs P (pairs (obs (conf T f z))) (pnt T i (z i)) (code g μ (f i)) := ho'
    obtain ⟨v', rfl, hA⟩ := (key l' D).1 (by rw [← pairs_obs]; exact h2)
    obtain ⟨e1, e2⟩ := h.1 _ _ hA
    refine ⟨(Equiv.symm_apply_eq _).1 e1, e2.imp (fun e => by rw [e]) ?_⟩
    rintro ⟨e3, rfl⟩
    exact ⟨fun e => e3 ((code g μ).injective e), rfl⟩
  · rw [orStay_of_empty (R := fun C => rulePairs P (pairs C)) hne] at ho'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 ho')
    rw [pairs_obs] at hne
    rcases h.2 with ⟨l1, v1, hA⟩ | ⟨e1, e2⟩
    · exact absurd ⟨(code g μ l1, pnt T i v1), (key _ _).2 ⟨v1, rfl, by
        rwa [Equiv.symm_apply_apply]⟩⟩ hne
    · exact ⟨congrArg (code g μ) e1, .inl (congrArg (pnt T i) e2)⟩

/-! ### One stage of a phase -/

variable (T) in
/-- The colours: the frame shows `a`, the leaders `b`, the groups their own colours. -/
def look (a b : Col g μ) (i : Fin n) : Col g μ :=
  match T.job i with
  | .init => a
  | .grp j => .grp j
  | _ => b

variable (T) in
/-- The coordinates: the frame at 1, leader `i` at `W i`, robot `i` of a group at `t i`. -/
def spot (W t : Fin n → ℂ) (i : Fin n) : ℂ :=
  match T.job i with
  | .init => 1
  | .grp _ => t i
  | _ => W i

section Look
variable {a b : Col g μ} {W t : Fin n → ℂ} {i : Fin n} {j : Fin g}
theorem look_init (h : T.job i = .init) : look T a b i = a := by simp [look, h]
theorem look_up (h : T.job i = .up) : look T a b i = b := by simp [look, h]
theorem look_grp (h : T.job i = .grp j) : look T a b i = .grp j := by simp [look, h]
theorem spot_init (h : T.job i = .init) : spot T W t i = 1 := by simp [spot, h]
theorem spot_up (h : T.job i = .up) : spot T W t i = W i := by simp [spot, h]
theorem spot_grp (h : T.job i = .grp j) : spot T W t i = t i := by simp [spot, h]

theorem fam_look (hq : 2 ≤ q) (ha : a.frame) (hb : b.leader) (hW : ∀ i, W i ∈ Cone q)
    (ht : ∀ i, t i ∈ Cone q) : Fam T (look T a b) (spot T W t) where
  cone i := by
    rcases T.job_ok i with h | h | ⟨j, h⟩
    · rw [spot_init h]; exact one_mem_cone (by omega)
    · rw [spot_up h]; exact hW i
    · rw [spot_grp h]; exact ht i
  frame i h := by rw [look_init h, spot_init h]; exact ⟨ha, rfl⟩
  lead i h := by rw [look_up h]; exact hb
  grp i j h := look_grp h
end Look

/-- The colours `f` and coordinates `z` are on the way from the first state (frame `a`, leaders `b` at
`W`, groups at `t`) to the last one (`a'`, `b'` at `W'`, `t'`), and not yet there. -/
structure Way (T : Team n q g μ u) (a a' b b' : Col g μ) (W W' t t' : Fin n → ℂ)
    (f : Fin n → Col g μ) (z : Fin n → ℂ) : Prop where
  init : ∀ i, T.job i = .init → z i = 1 ∧ (f i = a ∨ f i = a')
  up : ∀ i, T.job i = .up →
    (f i = b ∧ z i = W i) ∨ (f i = b' ∧ z i ∈ segment ℝ (W i) (W' i))
  grp : ∀ i j, T.job i = .grp j → z i ∈ segment ℝ (t i) (t' i)
  ne : ¬ ((∀ i, T.job i = .init → f i = a') ∧ (∀ i, T.job i = .up → f i = b' ∧ z i = W' i) ∧
    ∀ i j, T.job i = .grp j → z i = t' i)

/-- **One stage**: if on the way every robot does its part (`Does`), all robots arrive.  This is
`later_arrive` (#6881) with the set of all robots; a robot with nothing to do in the stage has its own
colour and its own point as the goal. -/
theorem stage (hq : 2 ≤ q) (P : ℕ → Plan m g μ) {h : ℕ → St n g μ} (hR : Run (prog P).R h)
    (hf : Fair h) {a a' b b' : Col g μ} {W W' t t' : Fin n → ℂ} (ha : a.frame) (ha' : a'.frame)
    (hb : b.leader) (hb' : b'.leader) (hW : ∀ i, W i ∈ Cone q) (hW' : ∀ i, W' i ∈ Cone q)
    (ht : ∀ i, t i ∈ Cone q) (ht' : ∀ i, t' i ∈ Cone q)
    (hne : conf T (look T a b) (spot T W t) ≠ conf T (look T a' b') (spot T W' t'))
    (key : ∀ f z, Fam T f z → Way T a a' b b' W W' t t' f z →
      (∀ i, T.job i = .init → Does T (P q) f z i a' 1) ∧
      (∀ i, T.job i = .up → Does T (P q) f z i b' (W' i)) ∧
      ∀ i j, T.job i = .grp j → Does T (P q) f z i (.grp j) (t' i)) :
    Later h (conf T (look T a b) (spot T W t))
      fun C => C = conf T (look T a' b') (spot T W' t') := by
  have F0 := fam_look (T := T) hq ha hb hW ht
  have F1 := fam_look (T := T) hq ha' hb' hW' ht'
  have harr : arrived (conf T (look T a b) (spot T W t)) Set.univ
      (fun i => code g μ (look T a' b' i)) (fun i => pnt T i (spot T W' t' i)) =
        conf T (look T a' b') (spot T W' t') := funext fun i => arrived_of_mem (Set.mem_univ i)
  have := later_arrive hR hf (C := conf T (look T a b) (spot T W t)) Set.univ
      (fun i => code g μ (look T a' b' i)) (fun i => pnt T i (spot T W' t' i)) ?_ ?_ ?_
  · intro s hs
    obtain ⟨s', h1, C, h2, e⟩ := this s hs
    exact ⟨s', h1, C, h2, e.trans harr⟩
  · by_contra hc
    push Not at hc
    exact hne (funext fun i => hc i (Set.mem_univ i))
  · exact fun _ _ _ j hj => absurd (Set.mem_univ j) hj
  intro C' hB hC' i _
  replace hC' : C' ≠ conf T (look T a' b') (spot T W' t') := fun e => hC' (e.trans harr.symm)
  have hex : ∀ i, ∃ (l : Col g μ) (v : ℂ), C' i = (pnt T i v, code g μ l) ∧
      ((l = look T a b i ∧ v = spot T W t i) ∨
        (l = look T a' b' i ∧ v ∈ segment ℝ (spot T W t i) (spot T W' t' i))) := by
    intro i
    rcases hB.2 i (Set.mem_univ i) with e | ⟨e1, e2⟩
    · exact ⟨_, _, e, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨x, hx, e⟩ := pnt_segment e2
      exact ⟨_, x, Prod.ext e e1, .inr ⟨rfl, hx⟩⟩
  choose f z hfz hw using hex
  obtain rfl : C' = conf T f z := funext hfz
  have hcone : ∀ i, z i ∈ Cone q := fun i => by
    rcases hw i with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e]; exact F0.cone i
    · exact cone_segment hq (F0.cone i) (F1.cone i) e
  have hinit : ∀ i, T.job i = .init → z i = 1 ∧ (f i = a ∨ f i = a') := fun i hi => by
    have := hw i
    rw [look_init hi, look_init hi, spot_init hi, spot_init hi, segment_same] at this
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e2, .inl e1⟩
    · exact ⟨e2, .inr e1⟩
  have hup : ∀ i, T.job i = .up →
      (f i = b ∧ z i = W i) ∨ (f i = b' ∧ z i ∈ segment ℝ (W i) (W' i)) := fun i hi => by
    have := hw i
    rwa [look_up hi, look_up hi, spot_up hi, spot_up hi] at this
  have hgrp : ∀ i j, T.job i = .grp j → f i = .grp j ∧ z i ∈ segment ℝ (t i) (t' i) :=
    fun i j hi => by
      have := hw i
      rw [look_grp hi, look_grp hi, spot_grp hi, spot_grp hi] at this
      rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨e1, e2 ▸ left_mem_segment ℝ _ _⟩
      · exact ⟨e1, e2⟩
  have hF : Fam T f z := by
    refine ⟨hcone, fun i hi => ⟨?_, (hinit i hi).1⟩, fun i hi => ?_, fun i j hi => (hgrp i j hi).1⟩
    · rcases (hinit i hi).2 with e | e <;> rw [e] <;> assumption
    · rcases hup i hi with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
  obtain ⟨k1, k2, k3⟩ := key f z hF ⟨hinit, hup, fun i j hi => (hgrp i j hi).2, fun ⟨h1, h2, h3⟩ => by
    refine hC' (funext fun i => ?_)
    show (pnt T i (z i), code g μ (f i)) = (pnt T i _, code g μ _)
    rcases T.job_ok i with hi | hi | ⟨j, hi⟩
    · rw [look_init hi, spot_init hi, h1 i hi, (hinit i hi).1]
    · rw [look_up hi, spot_up hi, (h2 i hi).1, (h2 i hi).2]
    · rw [look_grp hi, spot_grp hi, (hgrp i j hi).1, h3 i j hi]⟩
  refine hF.heads hq P ?_
  rcases T.job_ok i with hi | hi | ⟨j, hi⟩
  · rw [look_init hi, spot_init hi]; exact k1 i hi
  · rw [look_up hi, spot_up hi]; exact k2 i hi
  · rw [look_grp hi, spot_grp hi]; exact k3 i j hi

/-! ### The actions of a robot, by its job -/

section Inv
variable {p : Plan m g μ} {f : Fin n → Col g μ} {z : Fin n → ℂ} {i : Fin n} {l' : Col g μ} {v : ℂ}

theorem Act.of_init (hF : Fam T f z) (hi : T.job i = .init) (h : Act T p f z i l' v) : v = z i ∧
    ((f i = .init ∧ l' = .form ∧ LA T f z .up (p.above p.first p.first)) ∨
      (∃ e, f i = .form ∧ l' = .done (p.occ e) ∧ LA T f z .down (p.above e e) ∧ GA T z (p.tar e)) ∨
      ∃ e, f i = .done (p.occ e) ∧ l' = .form ∧ GA T z (p.tar e) ∧
        LA T f z .up (p.above e (p.nxt e))) := by
  have hfr := (hF.frame i hi).1
  cases h with
  | initForm h1 h2 => exact ⟨rfl, .inl ⟨h1, rfl, h2⟩⟩
  | formDone h1 e h2 h3 => exact ⟨rfl, .inr (.inl ⟨e, h1, rfl, h2, h3⟩)⟩
  | doneForm e h1 h2 h3 => exact ⟨rfl, .inr (.inr ⟨e, h1, rfl, h2, h3⟩)⟩
  | cross h1 => rw [hF.leader_iff, hi] at h1; cases h1
  | upInit h1 | group _ h1 | descend h1 | turn h1 | upNext h1 => rw [h1] at hfr; exact hfr.elim

theorem Act.of_up (hF : Fam T f z) (hi : T.job i = .up) (h : Act T p f z i l' v) :
    (FS T f .init ∧ l' = .up ∧ v = p.above p.first p.first) ∨
    (∃ e, FS T f .form ∧ p.height (z i) = p.lvl e ∧ l' = .down ∧ v = p.above e e) ∨
    (∃ k e, f i = .down ∧ FS T f (.done k) ∧ p.lane (z i) = p.lane (p.lead e) ∧ z i ≠ p.lead e ∧
      l' = .down ∧ v = p.lead e) ∨
    (∃ k e, f i = .down ∧ FS T f (.done k) ∧ z i = p.lead e ∧
      (LA T f z .down (p.lead e) ∨ ∃ r, f r = .up) ∧ l' = .up ∧ v = z i) ∨
    ∃ e, f i = .up ∧ FS T f (.done (p.occ e)) ∧ GA T z (p.tar e) ∧
      p.lane (z i) = p.lane (p.lead e) ∧ l' = .up ∧ v = p.above e (p.nxt e) := by
  have hle := hF.lead i hi
  cases h with
  | upInit _ h2 => exact .inl ⟨h2, rfl, rfl⟩
  | cross _ h2 e h3 => exact .inr (.inl ⟨e, h2, h3, rfl, rfl⟩)
  | descend h1 k h2 e h3 h4 => exact .inr (.inr (.inl ⟨k, e, h1, h2, h3, h4, rfl, rfl⟩))
  | turn h1 k h2 e h3 h4 => exact .inr (.inr (.inr (.inl ⟨k, e, h1, h2, h3, h4, rfl, rfl⟩)))
  | upNext h1 e h2 h3 h4 => exact .inr (.inr (.inr (.inr ⟨e, h1, h2, h3, h4, rfl, rfl⟩)))
  | initForm h1 | formDone h1 | group _ h1 | doneForm _ h1 => rw [h1] at hle; exact hle.elim

theorem Act.of_grp {j : Fin g} (hF : Fam T f z) (hi : T.job i = .grp j) (h : Act T p f z i l' v) :
    ∃ e, FS T f .form ∧ (∀ k, T.job k = .up → p.height (z k) = p.lvl e) ∧ l' = .grp j ∧
      v = p.tar e j := by
  have hg := hF.grp i j hi
  cases h with
  | group j' h1 h2 e h3 =>
    rw [hg] at h1
    cases h1
    exact ⟨e, h2, h3, rfl, rfl⟩
  | cross h1 => rw [hg] at h1; exact h1.elim
  | upInit h1 | initForm h1 | formDone h1 | descend h1 | turn h1 | upNext h1 | doneForm _ h1 =>
    rw [hg] at h1; cases h1

end Inv

/-! ### What the frame and the leaders tell on the way -/

section Tell
variable {p : Plan m g μ} {S : Fin m → Finset P} {f : Fin n → Col g μ} {z : Fin n → ℂ}
  {a a' b b' : Col g μ} {W W' t t' : Fin n → ℂ}

/-- If the leaders and the groups have arrived, the frame can only show its old colour as a whole. -/
theorem Way.shows_old (hq : 0 < q) (hw : Way T a a' b b' W W' t t' f z)
    (h1 : ∀ i, T.job i = .up → f i = b' ∧ z i = W' i) (h2 : ∀ i j, T.job i = .grp j → z i = t' i)
    {l : Col g μ} (h : FS T f l) : l = a := by
  obtain ⟨k, hk⟩ := exists_job (T := T) hq (.inl rfl)
  rcases (hw.init k hk).2 with e | e
  · exact (h k hk).symm.trans e
  · refine absurd ⟨fun i hi => ?_, h1, h2⟩ hw.ne
    rw [h i hi, ← h k hk, e]

/-- If the frame does not change its colour, it shows it as a whole, and no other colour. -/
theorem Way.shows (hw : Way T a a b b' W W' t t' f z) : FS T f a :=
  fun k hk => (hw.init k hk).2.elim id id

theorem FS.unique (hq : 0 < q) {l l' : Col g μ} (h : FS T f l) (h' : FS T f l') : l = l' := by
  obtain ⟨k, hk⟩ := exists_job (T := T) hq (.inl rfl)
  exact (h k hk).symm.trans (h' k hk)

/-- **The frame colour `done k`, the groups in place and the lane of a leader tell the pattern.** -/
theorem pin (hq : 0 < q) (hp : p.Good q S) (hu : p.used ≤ u) {i e : Fin m} (hG : GA T z (p.tar i))
    (hG' : GA T z (p.tar e)) (ho : p.occ e = p.occ i) (hl : p.lane (p.lead i) = p.lane (p.lead e)) :
    e = i := by
  refine hp.occ_inj e i (fun j hj => ?_) (hp.lane_inj _ _ hl.symm) ho
  obtain ⟨k, hk⟩ := exists_job (T := T) (l := .grp j) hq (.inr (.inr ⟨j, by omega, rfl⟩))
  rw [← hG k j hk, ← hG' k j hk]

/-- **The level test of `doneForm` is exact.**  Let the groups be in place for pattern `i` and the
leaders be in the lane of pattern `i`.  Then the frame leaves the colour `done (occ i)` only when every
leader is `up` at the level of the next pattern. -/
theorem doneForm_exact (hq : 0 < q) (hp : p.Good q S) (hu : p.used ≤ u) (hF : Fam T f z) {i : Fin m}
    (hG : GA T z (p.tar i)) (hl : ∀ k, T.job k = .up → p.lane (z k) = p.lane (p.lead i))
    {r : Fin n} (hr : T.job r = .init) (hd : f r = .done (p.occ i)) :
    (∃ l' v, Act T p f z r l' v) ↔ LA T f z .up (p.above i (p.nxt i)) := by
  refine ⟨?_, fun h => ⟨_, _, .doneForm i hd hG h⟩⟩
  rintro ⟨l', v, h⟩
  obtain ⟨-, ⟨h1, -⟩ | ⟨e, h1, -⟩ | ⟨e, h1, -, h2, h3⟩⟩ := h.of_init hF hr
  · rw [hd] at h1; cases h1
  · rw [hd] at h1; cases h1
  · rw [hd] at h1
    obtain ⟨k, hk⟩ := exists_job (T := T) hq (.inr (.inl rfl))
    have hlk := hl k hk
    rw [(h3 k hk).2, lane_above hp] at hlk
    obtain rfl := pin hq hp hu hG h2 (Col.done.inj h1).symm hlk.symm
    exact h3

end Tell

/-! ### From the phase states to configurations and back -/

theorem quiet_iff {c : ℕ} {s : GS n c} {i : Fin n} : SymmetricDesign.Quiet s i ↔ Harmless s i := by
  constructor
  · rintro (h | ⟨cf, h⟩ | h) <;> refine ⟨fun cf' l y e => ?_, fun y e => ?_⟩ <;> rw [h] at e <;>
      cases e
    · exact ⟨rfl, rfl⟩
    · rfl
  · intro h
    cases e : s.ph i with
    | idle => exact .inl e
    | looked cf l y =>
      obtain ⟨rfl, rfl⟩ := h.1 _ _ _ e
      exact .inr (.inl ⟨cf, e⟩)
    | moving y =>
      obtain rfl := h.2 _ e
      exact .inr (.inr e)

theorem conf_of_rest (hq : 2 ≤ q) {a b : Col g μ} {A : Set ℂ} {G : Fin g → Set ℂ}
    (hG : ∀ j, G j ⊆ Cone q) {h : ℕ → St n g μ} {s : ℕ} (hs : Rest T a b A G (h s)) :
    ∃ W t : Fin n → ℂ, (∀ i, W i ∈ A) ∧ (∀ i, t i ∈ Cone q) ∧ (∀ i j, T.job i = .grp j → t i ∈ G j) ∧
      At h s (conf T (look T a b) (spot T W t)) := by
  obtain ⟨k, hk⟩ := exists_job (T := T) (by omega) (.inr (.inl rfl))
  obtain ⟨-, w, hw, -⟩ := (hs k).2.2.1 hk
  have h1 : ∀ i, ∃ v ∈ A, T.job i = .up → rel T.c ((h s).pos i) = v * T.sec i := fun i => by
    by_cases hi : T.job i = .up
    · obtain ⟨-, v, hv, e⟩ := (hs i).2.2.1 hi
      exact ⟨v, hv, fun _ => e⟩
    · exact ⟨w, hw, fun e => absurd e hi⟩
  have h2 : ∀ i, ∃ v ∈ Cone q, ∀ j, T.job i = .grp j →
      v ∈ G j ∧ rel T.c ((h s).pos i) = v * T.sec i := fun i => by
    by_cases hi : ∃ j, T.job i = .grp j
    · obtain ⟨j, hi⟩ := hi
      obtain ⟨-, v, hv, e⟩ := (hs i).2.2.2 j hi
      refine ⟨v, hG j hv, fun j' hj' => ?_⟩
      rw [hi] at hj'
      cases hj'
      exact ⟨hv, e⟩
    · exact ⟨1, one_mem_cone (by omega), fun j hj => absurd ⟨j, hj⟩ hi⟩
  choose W hW1 hW2 using h1
  choose t ht1 ht2 using h2
  refine ⟨W, t, hW1, ht1, fun i j hi => (ht2 i j hi).1, fun i => quiet_iff.1 (hs i).1,
    funext fun i => ?_⟩
  show ((h s).pos i, (h s).lt i) = (pnt T i _, code g μ _)
  rcases T.job_ok i with hi | hi | ⟨j, hi⟩
  · rw [look_init hi, spot_init hi, ((hs i).2.1 hi).1]
    exact Prod.ext (eq_offPt.1 (by rw [((hs i).2.1 hi).2, one_mul])) rfl
  · rw [look_up hi, spot_up hi, ((hs i).2.2.1 hi).1]
    exact Prod.ext (eq_offPt.1 (hW2 i hi)) rfl
  · rw [look_grp hi, spot_grp hi, ((hs i).2.2.2 j hi).1]
    exact Prod.ext (eq_offPt.1 (ht2 i j hi).2) rfl

theorem rest_of_conf {a b : Col g μ} {A : Set ℂ} {G : Fin g → Set ℂ} {W t : Fin n → ℂ}
    (hW : ∀ i, W i ∈ A) (ht : ∀ i j, T.job i = .grp j → t i ∈ G j) {h : ℕ → St n g μ} {s : ℕ}
    (hs : At h s (conf T (look T a b) (spot T W t))) : Rest T a b A G (h s) := by
  intro i
  have e := congrFun hs.2 i
  have e1 : (h s).pos i = pnt T i (spot T W t i) := congrArg Prod.fst e
  have e2 : (h s).lt i = code g μ (look T a b i) := congrArg Prod.snd e
  refine ⟨quiet_iff.2 (hs.1 i), fun hi => ?_, fun hi => ?_, fun j hi => ?_⟩
  · rw [e1, e2, look_init hi, spot_init hi, pnt, rel_offPt, one_mul]; exact ⟨rfl, rfl⟩
  · rw [e1, e2, look_up hi, spot_up hi, pnt, rel_offPt]; exact ⟨rfl, _, hW i, rfl⟩
  · rw [e1, e2, look_grp hi, spot_grp hi, pnt, rel_offPt]; exact ⟨rfl, _, ht i j hi, rfl⟩

theorem conf_ne_frame (hq : 0 < q) {a a' b b' : Col g μ} {W W' t t' : Fin n → ℂ} (h : a ≠ a') :
    conf T (look T a b) (spot T W t) ≠ conf T (look T a' b') (spot T W' t') := fun e => by
  obtain ⟨k, hk⟩ := exists_job (T := T) hq (.inl rfl)
  have := (code g μ).injective (congrArg Prod.snd (congrFun e k))
  rw [look_init hk, look_init hk] at this
  exact h this

theorem conf_ne_leader (hq : 0 < q) {a a' b b' : Col g μ} {W W' t t' : Fin n → ℂ}
    (h : b ≠ b' ∨ ∀ i, W i ≠ W' i) :
    conf T (look T a b) (spot T W t) ≠ conf T (look T a' b') (spot T W' t') := fun e => by
  obtain ⟨k, hk⟩ := exists_job (T := T) hq (.inr (.inl rfl))
  have e1 := (code g μ).injective (congrArg Prod.snd (congrFun e k))
  have e2 := pnt_inj (congrArg Prod.fst (congrFun e k))
  rw [look_up hk, look_up hk] at e1
  rw [spot_up hk, spot_up hk] at e2
  exact h.elim (· e1) (· k e2)

/-! ### The phases -/

variable (P : ℕ → Plan m g μ) (S : Fin m → Finset MobilityMatters.Plane.P)

/-- **P1, the first signal** (in place of the start of Lemma 4). -/
theorem signal : Signal P q S := by
  intro hq hp n T h hR hf s hs
  have hq0 : 0 < q := by omega
  obtain ⟨W, t, hW, ht, -, hat⟩ := conf_of_rest hq (fun _ => subset_rfl) hs
  have hab := above_mem hq hp (P q).first (P q).first
  -- the leaders go to the level of the first pattern
  have s1 : Evt h (conf T (look T .init .up) (spot T W t)) fun C =>
      C = conf T (look T .init .up) (spot T (fun _ => (P q).above (P q).first (P q).first) t) := by
    by_cases hne : conf T (look T .init .up) (spot T W t) =
        conf T (look T .init .up) (spot T (fun _ => (P q).above (P q).first (P q).first) t)
    · exact .refl hne
    refine (stage hq P hR hf (a := .init) (a' := .init) (b := .up) (b' := .up)
      trivial trivial trivial trivial hW (fun _ => hab) ht ht hne
      fun f z hF hw => ?_).evt
    have hfs := hw.shows
    have hup : ∀ i, T.job i = .up → f i = .up := fun i hi => (hw.up i hi).elim And.left And.left
    have hgr : ∀ i j, T.job i = .grp j → z i = t i := fun i j hi => by
      simpa [segment_same] using hw.grp i j hi
    refine ⟨fun i hi => ⟨fun l' v h => ?_, .inr ⟨hfs i hi, (hw.init i hi).1⟩⟩,
      fun i hi => ⟨fun l' v h => ?_, .inl ⟨_, _, .upInit (hup i hi) hfs⟩⟩,
      fun i j hi => ⟨fun l' v h => ?_, .inr ⟨hF.grp i j hi, hgr i j hi⟩⟩⟩
    · obtain ⟨-, ⟨-, -, h1⟩ | ⟨e, h1, -⟩ | ⟨e, h1, -⟩⟩ := h.of_init hF hi
      · exact absurd ⟨hfs, h1, hgr⟩ hw.ne
      · rw [hfs i hi] at h1; cases h1
      · rw [hfs i hi] at h1; cases h1
    · obtain ⟨-, rfl, rfl⟩ | ⟨e, h1, -⟩ | ⟨k, e, h1, -⟩ | ⟨k, e, h1, -⟩ | ⟨e, -, h1, -⟩ :=
        h.of_up hF hi
      · exact ⟨rfl, .inl rfl⟩
      · cases hfs.unique hq0 h1
      · rw [hup i hi] at h1; cases h1
      · rw [hup i hi] at h1; cases h1
      · cases hfs.unique hq0 h1
    · obtain ⟨e, h1, -⟩ := h.of_grp hF hi
      cases hfs.unique hq0 h1
  -- the frame confirms
  have s2 := stage hq P hR hf (T := T) (a := .init) (a' := .form) (b := .up) (b' := .up)
    trivial trivial trivial trivial (fun _ => hab) (fun _ => hab) ht ht
    (conf_ne_frame hq0 (by simp)) fun f z hF hw => by
      have hup : ∀ i, T.job i = .up → f i = .up ∧ z i = _ := fun i hi => by
        simpa [segment_same] using hw.up i hi
      have hgr : ∀ i j, T.job i = .grp j → z i = t i := fun i j hi => by
        simpa [segment_same] using hw.grp i j hi
      obtain ⟨k0, hk0⟩ := exists_job (T := T) hq0 (.inr (.inl rfl))
      have old : ∀ {l}, FS T f l → l = .init := hw.shows_old hq0 hup hgr
      refine ⟨fun i hi => ⟨fun l' v h => ?_, ?_⟩,
        fun i hi => ⟨fun l' v h => ?_, .inr (hup i hi)⟩,
        fun i j hi => ⟨fun l' v h => ?_, .inr ⟨hF.grp i j hi, hgr i j hi⟩⟩⟩
      · obtain ⟨rfl, ⟨-, rfl, -⟩ | ⟨e, -, -, h1, -⟩ | ⟨e, -, rfl, -⟩⟩ := h.of_init hF hi
        · exact ⟨rfl, .inl (hw.init i hi).1⟩
        · have := (h1 k0 hk0).1
          rw [(hup k0 hk0).1] at this; cases this
        · exact ⟨rfl, .inl (hw.init i hi).1⟩
      · rcases (hw.init i hi).2 with e | e
        · exact .inl ⟨_, _, .initForm e hup⟩
        · exact .inr ⟨e, (hw.init i hi).1⟩
      · obtain ⟨-, rfl, rfl⟩ | ⟨e, h1, -⟩ | ⟨k, e, -, h1, -⟩ | ⟨k, e, -, h1, -⟩ | ⟨e, -, h1, -⟩ :=
          h.of_up hF hi
        · exact ⟨rfl, .inl rfl⟩
        all_goals cases old h1
      · obtain ⟨e, h1, -⟩ := h.of_grp hF hi
        cases old h1
  obtain ⟨s', h1, C, h2, rfl⟩ := s1 s hat
  obtain ⟨s'', h3, C, h4, rfl⟩ := s2 s' h2
  exact ⟨s'', by omega, rest_of_conf
    (A := {z | z ∈ Cone q ∧ (P q).height z = (P q).lvl (P q).first}) (G := fun _ => Cone q)
    (fun _ => ⟨hab, height_above hp _ _⟩) (fun i _ _ => ht i) h4⟩

/-- **P2, all groups but the leaders take their places** (in place of Lemmas 8, 12 and 15). -/
theorem place : Place P q S := by
  intro hq hp n T i0 h hR hf s hs
  have hq0 : 0 < q := by omega
  obtain ⟨W, t, hW, ht, -, hat⟩ := conf_of_rest hq (fun _ => subset_rfl) hs
  have hab := above_mem hq hp i0 i0
  obtain ⟨t', ht', hG'⟩ : ∃ t' : Fin n → ℂ, (∀ i, t' i ∈ Cone q) ∧
      ∀ i j, T.job i = .grp j → t' i = (P q).tar i0 j := by
    have : ∀ i, ∃ v ∈ Cone q, ∀ j, T.job i = .grp j → v = (P q).tar i0 j := fun i => by
      by_cases hi : ∃ j, T.job i = .grp j
      · obtain ⟨j, hi⟩ := hi
        exact ⟨_, hp.tar_mem i0 j, fun j' h' => by rw [hi] at h'; cases h'; rfl⟩
      · exact ⟨1, one_mem_cone hq0, fun j hj => absurd ⟨j, hj⟩ hi⟩
    choose t' h1 h2 using this
    exact ⟨t', h1, h2⟩
  -- the leaders cross, the groups go to their places
  have s1 := stage hq P hR hf (T := T) (a := .form) (a' := .form) (b := .up) (b' := .down)
    (W := W) (W' := fun _ => (P q).above i0 i0) (t := t) (t' := t')
    trivial trivial trivial trivial (fun i => (hW i).1) (fun _ => hab) ht ht'
    (conf_ne_leader hq0 (.inl (by simp))) fun f z hF hw => by
      have hfs := hw.shows
      have hlv : ∀ k, T.job k = .up → (P q).height (z k) = (P q).lvl i0 := fun k hk => by
        rcases hw.up k hk with ⟨-, e⟩ | ⟨-, e⟩
        · rw [e]; exact (hW k).2
        · exact height_segment e (hW k).2 (height_above hp _ _)
      obtain ⟨k0, hk0⟩ := exists_job (T := T) hq0 (.inr (.inl rfl))
      refine ⟨fun i hi => ⟨fun l' v h => ?_, .inr ⟨hfs i hi, (hw.init i hi).1⟩⟩,
        fun i hi => ⟨fun l' v h => ?_, .inl ⟨_, _, .cross (hF.lead i hi) hfs i0 (hlv i hi)⟩⟩,
        fun i j hi => ⟨fun l' v h => ?_, .inl ⟨_, _, .group j (hF.grp i j hi) hfs i0 hlv⟩⟩⟩
      · obtain ⟨-, ⟨h1, -⟩ | ⟨e, -, -, h1, h2⟩ | ⟨e, h1, -⟩⟩ := h.of_init hF hi
        · rw [hfs i hi] at h1; cases h1
        · have := hlv k0 hk0
          rw [(h1 k0 hk0).2, height_above hp] at this
          obtain rfl := hp.lvl_inj this
          exact absurd ⟨hfs, h1, fun k j hk => (h2 k j hk).trans (hG' k j hk).symm⟩ hw.ne
        · rw [hfs i hi] at h1; cases h1
      · obtain ⟨h1, -⟩ | ⟨e, -, h1, rfl, rfl⟩ | ⟨k, e, -, h1, -⟩ | ⟨k, e, -, h1, -⟩ |
          ⟨e, -, h1, -⟩ := h.of_up hF hi
        · cases hfs.unique hq0 h1
        · obtain rfl := hp.lvl_inj ((hlv i hi).symm.trans h1)
          exact ⟨rfl, .inl rfl⟩
        all_goals cases hfs.unique hq0 h1
      · obtain ⟨e, -, h1, rfl, rfl⟩ := h.of_grp hF hi
        obtain rfl := hp.lvl_inj ((hlv k0 hk0).symm.trans (h1 k0 hk0))
        exact ⟨rfl, .inl (hG' i j hi).symm⟩
  -- the frame confirms
  have s2 := stage hq P hR hf (T := T) (a := .form) (a' := .done ((P q).occ i0)) (b := .down)
    (b' := .down) (W := fun _ => (P q).above i0 i0) (W' := fun _ => (P q).above i0 i0) (t := t')
    (t' := t') trivial trivial trivial trivial (fun _ => hab) (fun _ => hab) ht' ht'
    (conf_ne_frame hq0 (by simp)) fun f z hF hw => by
      have hup : LA T f z .down ((P q).above i0 i0) := fun i hi => by
        simpa [segment_same] using hw.up i hi
      have hgr : ∀ i j, T.job i = .grp j → z i = t' i := fun i j hi => by
        simpa [segment_same] using hw.grp i j hi
      have hlv : ∀ k, T.job k = .up → (P q).height (z k) = (P q).lvl i0 := fun k hk => by
        rw [(hup k hk).2, height_above hp]
      obtain ⟨k0, hk0⟩ := exists_job (T := T) hq0 (.inr (.inl rfl))
      have old : ∀ {l}, FS T f l → l = .form := hw.shows_old hq0 hup hgr
      refine ⟨fun i hi => ⟨fun l' v h => ?_, ?_⟩,
        fun i hi => ⟨fun l' v h => ?_, .inr (hup i hi)⟩,
        fun i j hi => ⟨fun l' v h => ?_, .inr ⟨hF.grp i j hi, hgr i j hi⟩⟩⟩
      · obtain ⟨rfl, ⟨-, -, h1⟩ | ⟨e, -, rfl, h1, -⟩ | ⟨e, -, -, -, h1⟩⟩ := h.of_init hF hi
        · have := (h1 k0 hk0).1
          rw [(hup k0 hk0).1] at this; cases this
        · have := hlv k0 hk0
          rw [(h1 k0 hk0).2, height_above hp] at this
          obtain rfl := hp.lvl_inj this
          exact ⟨rfl, .inl (hw.init i hi).1⟩
        · have := (h1 k0 hk0).1
          rw [(hup k0 hk0).1] at this; cases this
      · rcases (hw.init i hi).2 with e | e
        · exact .inl ⟨_, _, .formDone e i0 hup fun k j hk => (hgr k j hk).trans (hG' k j hk)⟩
        · exact .inr ⟨e, (hw.init i hi).1⟩
      · obtain ⟨h1, -⟩ | ⟨e, -, h1, rfl, rfl⟩ | ⟨k, e, -, h1, -⟩ | ⟨k, e, -, h1, -⟩ |
          ⟨e, -, h1, -⟩ := h.of_up hF hi
        · cases old h1
        · obtain rfl := hp.lvl_inj ((hlv i hi).symm.trans h1)
          exact ⟨rfl, .inl rfl⟩
        all_goals cases old h1
      · obtain ⟨e, -, h1, rfl, rfl⟩ := h.of_grp hF hi
        obtain rfl := hp.lvl_inj ((hlv k0 hk0).symm.trans (h1 k0 hk0))
        exact ⟨rfl, .inl (hG' i j hi).symm⟩
  obtain ⟨s', h1, C, h2, rfl⟩ := s1 s hat
  obtain ⟨s'', h3, C, h4, rfl⟩ := s2 s' h2
  exact ⟨s'', by omega, rest_of_conf (A := {(P q).above i0 i0})
    (G := fun j => {(P q).tar i0 j}) (fun _ => rfl) hG' h4⟩

/-- **P3, the leaders complete the pattern** (in place of the last case of Lemma 15). -/
theorem finish : Finish P q S := by
  intro hq hp n T i0 h hR hf s hs
  have hq0 : 0 < q := by omega
  obtain ⟨W, t, hW, ht, hG, hat⟩ :=
    conf_of_rest hq (fun j => Set.singleton_subset_iff.2 (hp.tar_mem i0 j)) hs
  obtain rfl : W = fun _ => (P q).above i0 i0 := funext hW
  have s1 := stage hq P hR hf (T := T) (a := .done ((P q).occ i0)) (a' := .done ((P q).occ i0))
    (b := .down) (b' := .down) (W := fun _ => (P q).above i0 i0) (W' := fun _ => (P q).lead i0)
    (t := t) (t' := t) trivial trivial trivial trivial (fun _ => above_mem hq hp i0 i0)
    (fun _ => hp.lead_mem i0) ht ht
    (conf_ne_leader hq0 (.inr fun _ => (lead_ne_above hp i0 i0).symm)) fun f z hF hw => by
      have hfs := hw.shows
      have hup : ∀ i, T.job i = .up → f i = .down := fun i hi => (hw.up i hi).elim And.left And.left
      have hla : ∀ k, T.job k = .up → (P q).lane (z k) = (P q).lane ((P q).lead i0) := fun k hk => by
        rcases hw.up k hk with ⟨-, e⟩ | ⟨-, e⟩
        · rw [e]; exact lane_above hp _ _
        · exact lane_segment e (lane_above hp _ _) rfl
      have hgr : ∀ i j, T.job i = .grp j → z i = t i := fun i j hi => by
        simpa [segment_same] using hw.grp i j hi
      obtain ⟨k0, hk0⟩ := exists_job (T := T) hq0 (.inr (.inl rfl))
      refine ⟨fun i hi => ⟨fun l' v h => ?_, .inr ⟨hfs i hi, (hw.init i hi).1⟩⟩,
        fun i hi => ⟨fun l' v h => ?_, ?_⟩,
        fun i j hi => ⟨fun l' v h => ?_, .inr ⟨hF.grp i j hi, hgr i j hi⟩⟩⟩
      · obtain ⟨-, ⟨h1, -⟩ | ⟨e, h1, -⟩ | ⟨e, -, -, -, h1⟩⟩ := h.of_init hF hi
        · rw [hfs i hi] at h1; cases h1
        · rw [hfs i hi] at h1; cases h1
        · have := (h1 k0 hk0).1
          rw [hup k0 hk0] at this; cases this
      · obtain ⟨h1, -⟩ | ⟨e, h1, -⟩ | ⟨k, e, -, -, h1, -, rfl, rfl⟩ | ⟨k, e, -, -, h1, h2, -⟩ |
          ⟨e, h1, -⟩ := h.of_up hF hi
        · cases hfs.unique hq0 h1
        · cases hfs.unique hq0 h1
        · exact ⟨rfl, .inl (hp.lane_inj _ _ (h1.symm.trans (hla i hi)))⟩
        · have e1 : (P q).lead e = (P q).lead i0 :=
            hp.lane_inj _ _ (by rw [← h1]; exact hla i hi)
          rcases h2 with h2 | ⟨r, h2⟩
          · rw [e1] at h2
            exact absurd ⟨hfs, h2, hgr⟩ hw.ne
          · have hr : T.job r = .up := (hF.leader_iff r).1 (by rw [h2]; trivial)
            rw [hup r hr] at h2; cases h2
        · rw [hup i hi] at h1; cases h1
      · by_cases e : z i = (P q).lead i0
        · exact .inr ⟨hup i hi, e⟩
        · exact .inl ⟨_, _, .descend (hup i hi) _ hfs i0 (hla i hi) e⟩
      · obtain ⟨e, h1, -⟩ := h.of_grp hF hi
        cases hfs.unique hq0 h1
  obtain ⟨s', h1, C, h2, rfl⟩ := s1 s hat
  exact ⟨s', h1, rest_of_conf (A := {(P q).lead i0}) (fun _ => rfl) hG h2⟩

/-- **P4, the identification of the next pattern** (in place of Lemma 4). -/
theorem identify : Identify P q S := by
  intro hq hp n T i0 h hR hf s hs
  have hq0 : 0 < q := by omega
  obtain ⟨W, t, hW, ht, hG, hat⟩ :=
    conf_of_rest hq (fun j => Set.singleton_subset_iff.2 (hp.tar_mem i0 j)) hs
  obtain rfl : W = fun _ => (P q).lead i0 := funext hW
  have hab := above_mem hq hp i0 ((P q).nxt i0)
  -- the leaders turn and go up, each at its own time
  have s1 := stage hq P hR hf (T := T) (a := .done ((P q).occ i0)) (a' := .done ((P q).occ i0))
    (b := .down) (b' := .up) (W := fun _ => (P q).lead i0)
    (W' := fun _ => (P q).above i0 ((P q).nxt i0)) (t := t) (t' := t) trivial trivial trivial trivial
    (fun _ => hp.lead_mem i0) (fun _ => hab) ht ht (conf_ne_leader hq0 (.inl (by simp)))
    fun f z hF hw => by
      have hfs := hw.shows
      have hla : ∀ k, T.job k = .up → (P q).lane (z k) = (P q).lane ((P q).lead i0) := fun k hk => by
        rcases hw.up k hk with ⟨-, e⟩ | ⟨-, e⟩
        · rw [e]
        · exact lane_segment e rfl (lane_above hp _ _)
      have hgr : ∀ i j, T.job i = .grp j → z i = t i := fun i j hi => by
        simpa [segment_same] using hw.grp i j hi
      have hga : GA T z ((P q).tar i0) := fun k j hk => (hgr k j hk).trans (hG k j hk)
      have hdn : ∀ i, T.job i = .up → f i = .down → z i = (P q).lead i0 := fun i hi e => by
        rcases hw.up i hi with ⟨-, e'⟩ | ⟨e', -⟩
        · exact e'
        · rw [e] at e'; cases e'
      refine ⟨fun i hi => ⟨fun l' v h => ?_, .inr ⟨hfs i hi, (hw.init i hi).1⟩⟩,
        fun i hi => ⟨fun l' v h => ?_, ?_⟩,
        fun i j hi => ⟨fun l' v h => ?_, .inr ⟨hF.grp i j hi, hgr i j hi⟩⟩⟩
      · exact absurd ⟨hfs, (doneForm_exact hq0 hp le_rfl hF hga hla hi (hfs i hi)).1 ⟨_, _, h⟩, hgr⟩
          hw.ne
      · obtain ⟨h1, -⟩ | ⟨e, h1, -⟩ | ⟨k, e, h1, -, h2, h3, -⟩ | ⟨k, e, h1, -, -, -, rfl, rfl⟩ |
          ⟨e, -, h1, h2, h3, rfl, rfl⟩ := h.of_up hF hi
        · cases hfs.unique hq0 h1
        · cases hfs.unique hq0 h1
        · refine absurd ?_ h3
          rw [hdn i hi h1] at h2 ⊢
          exact hp.lane_inj _ _ h2
        · exact ⟨rfl, .inr ⟨by rw [h1]; simp, rfl⟩⟩
        · obtain rfl := pin hq0 hp le_rfl hga h2 (Col.done.inj (hfs.unique hq0 h1)).symm
            ((hla i hi).symm.trans h3)
          exact ⟨rfl, .inl rfl⟩
      · left
        rcases hw.up i hi with ⟨e, -⟩ | ⟨e, -⟩
        · refine ⟨_, _, .turn e _ hfs i0 (hdn i hi e) ?_⟩
          by_cases hr : ∃ r, f r = .up
          · exact .inr hr
          · refine .inl fun k hk => ?_
            have hk' : f k = .down := (hw.up k hk).elim And.left fun e => absurd ⟨k, e.1⟩ hr
            exact ⟨hk', hdn k hk hk'⟩
        · exact ⟨_, _, .upNext e i0 hfs hga (hla i hi)⟩
      · obtain ⟨e, h1, -⟩ := h.of_grp hF hi
        cases hfs.unique hq0 h1
  -- the frame confirms
  have s2 := stage hq P hR hf (T := T) (a := .done ((P q).occ i0)) (a' := .form) (b := .up)
    (b' := .up) (W := fun _ => (P q).above i0 ((P q).nxt i0))
    (W' := fun _ => (P q).above i0 ((P q).nxt i0)) (t := t) (t' := t) trivial trivial trivial trivial
    (fun _ => hab) (fun _ => hab) ht ht (conf_ne_frame hq0 (by simp)) fun f z hF hw => by
      have hup : LA T f z .up ((P q).above i0 ((P q).nxt i0)) := fun i hi => by
        simpa [segment_same] using hw.up i hi
      have hgr : ∀ i j, T.job i = .grp j → z i = t i := fun i j hi => by
        simpa [segment_same] using hw.grp i j hi
      have hga : GA T z ((P q).tar i0) := fun k j hk => (hgr k j hk).trans (hG k j hk)
      obtain ⟨k0, hk0⟩ := exists_job (T := T) hq0 (.inr (.inl rfl))
      have old : ∀ {l}, FS T f l → l = .done ((P q).occ i0) := hw.shows_old hq0 hup hgr
      refine ⟨fun i hi => ⟨fun l' v h => ?_, ?_⟩,
        fun i hi => ⟨fun l' v h => ?_, .inr (hup i hi)⟩,
        fun i j hi => ⟨fun l' v h => ?_, .inr ⟨hF.grp i j hi, hgr i j hi⟩⟩⟩
      · obtain ⟨rfl, ⟨-, rfl, -⟩ | ⟨e, -, -, h1, -⟩ | ⟨e, -, rfl, -⟩⟩ := h.of_init hF hi
        · exact ⟨rfl, .inl (hw.init i hi).1⟩
        · have := (h1 k0 hk0).1
          rw [(hup k0 hk0).1] at this; cases this
        · exact ⟨rfl, .inl (hw.init i hi).1⟩
      · rcases (hw.init i hi).2 with e | e
        · exact .inl ⟨_, _, .doneForm i0 e hga hup⟩
        · exact .inr ⟨e, (hw.init i hi).1⟩
      · obtain ⟨h1, -⟩ | ⟨e, h1, -⟩ | ⟨k, e, h1, -⟩ | ⟨k, e, h1, -⟩ |
          ⟨e, -, h1, h2, h3, rfl, rfl⟩ := h.of_up hF hi
        · cases old h1
        · cases old h1
        · rw [(hup i hi).1] at h1; cases h1
        · rw [(hup i hi).1] at h1; cases h1
        · rw [(hup i hi).2, lane_above hp] at h3
          obtain rfl := pin hq0 hp le_rfl hga h2 (Col.done.inj (old h1)) h3
          exact ⟨rfl, .inl rfl⟩
      · obtain ⟨e, h1, -⟩ := h.of_grp hF hi
        cases old h1
  obtain ⟨s', h1, C, h2, rfl⟩ := s1 s hat
  obtain ⟨s'', h3, C, h4, rfl⟩ := s2 s' h2
  exact ⟨s'', by omega, rest_of_conf
    (A := {z | z ∈ Cone q ∧ (P q).height z = (P q).lvl ((P q).nxt i0)}) (G := fun _ => Cone q)
    (fun _ => ⟨hab, height_above hp _ _⟩)
    (fun i j hi => by rw [hG i j hi]; exact hp.tar_mem i0 j) h4⟩

/-! ### Why `doneForm` tests the level of the next pattern -/

/-- **A weaker level test is wrong.**  Suppose `doneForm` accepted any level `j` in place of the level
of the next pattern, and level `j` is below that level.  A leader that goes up from its place in
pattern `i` may be stopped at level `j` (if it has gone at least `δ = 1`).  If all leaders are stopped
there and the frame then shows `form`, the state signals pattern `j`, and not the next pattern. -/
theorem weak_level_test {p : Plan m g μ} {S : Fin m → Finset MobilityMatters.Plane.P}
    (hq : 2 ≤ q) (hp : p.Good q S) {i j : Fin m} (hj : p.lvl j < p.lvl (p.nxt i)) :
    j ≠ p.nxt i ∧
    (∀ r, 1 ≤ dist (pnt T r (p.lead i)) (pnt T r (p.above i j)) →
      NonRigidMove 1 (pnt T r (p.lead i)) (pnt T r (p.above i (p.nxt i))) (pnt T r (p.above i j))) ∧
    ∀ s : St n g μ, Rest T .form .up {p.above i j} (fun k => {p.tar i k}) s →
      Signalled T p j s ∧ ¬ Signalled T p (p.nxt i) s := by
  refine ⟨fun e => by rw [← e] at hj; exact lt_irrefl _ hj, fun r hr => ⟨?_, .inr hr⟩,
    fun s hs => ⟨fun r => ?_, fun h => ?_⟩⟩
  · -- the level `j` is between the place and the level of the next pattern
    have hb := hp.below i j
    set A := p.lvl j - p.height (p.lead i) with hA
    set B := p.lvl (p.nxt i) - p.height (p.lead i) with hB
    have hA0 : 0 < A := sub_pos.2 hb
    have hAB : A < B := by rw [hA, hB]; linarith
    have hB0 : 0 < B := hA0.trans hAB
    refine ⟨1 - A / B, A / B, sub_nonneg.2 ((div_le_one hB0).2 hAB.le), by positivity, by ring, ?_⟩
    apply pgC_injective
    have hl : ∀ (a b : ℝ) (x y : MobilityMatters.Plane.P),
        pgC (a • x + b • y) = a • pgC x + b • pgC y := fun a b x y => by
      show pgCL _ = a • pgCL _ + b • pgCL _
      rw [map_add, map_smul, map_smul]
    have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB0.ne'
    rw [hl, pnt, pnt, pnt, pgC_offPt, pgC_offPt, pgC_offPt, above_eq hp i j, above_eq hp i (p.nxt i),
      ← hA, ← hB]
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  · obtain ⟨h1, h2, h3, h4⟩ := hs r
    refine ⟨h1, h2, fun hr => ?_, fun k hk => ?_⟩
    · obtain ⟨e, z, rfl, h⟩ := h3 hr
      exact ⟨e, _, ⟨above_mem hq hp i j, height_above hp i j⟩, h⟩
    · obtain ⟨e, z, rfl, h⟩ := h4 k hk
      exact ⟨e, _, hp.tar_mem i k, h⟩
  · obtain ⟨k, hk⟩ := exists_job (T := T) (by omega) (.inr (.inl rfl))
    obtain ⟨-, z, rfl, h1⟩ := (hs k).2.2.1 hk
    obtain ⟨-, z', ⟨-, h2⟩, h3⟩ := (h k).2.2.1 hk
    have e := mul_right_cancel₀ (sec_ne k) (h1.symm.trans h3)
    rw [← e, height_above hp] at h2
    exact hj.ne h2

/-- **All phase statements**, from P1 to P4 above and P5 (`Shows`). -/
theorem phases_of_shows (h5 : ∀ (m g μ : ℕ) (p : ℕ → Plan m g μ) (q : ℕ)
    (S : Fin m → Finset MobilityMatters.Plane.P), Shows p q S) : Phases :=
  fun m g μ p q S => ⟨signal p S, place p S, finish p S, identify p S, h5 m g μ p q S⟩

end

end MobilityMatters.Survey.PatternSequences.Lights.SymmetricPhases
