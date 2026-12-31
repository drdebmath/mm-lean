module

public import MobilityMatters.Survey.Separation.Opaque.FourRise
public import MobilityMatters.Survey.Separation.Opaque.RevisedFive

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: after an end left, the first semicircle is a clean one (`Fresh5`)

Hub task #7093, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  **The rule is our revised program,
fifth revision (`RevisedFive.rule5By`, #7046).  It is not the algorithm as printed.**  No survey row is booked.

`Fresh5` says: in a run with two colours, let all robots be on a semicircle with one of them on a heir place, and let them leave
the semicircle in the next round.  Then the first later configuration that is on a semicircle or in the end phase (`Last3`) is on
a semicircle, with nobody on a heir place and with no code.  It does not say that there is such a configuration.

| source | Lean name | status |
|---|---|---|
| repair G9 of our program (the grid points and signals of pp. 20-21), the safety statement `Fresh5` | `fresh5` | PROVED, for every choice `χ`; the hypotheses are those inside `Fresh5`: `Chooser χ`, and in `Fresh3` a run (`Stages.Run`, which contains distinct positions), two colours, a semicircle with a robot on a heir place at `t`, left at `t + 1`, and `u` the first later round on a semicircle or in the end phase |
| the round in which an end leaves | `first_round`, `first_between` | PROVED, hypotheses: distinct positions, every colour twice, two colours, a semicircle with a robot on a heir place; for `first_between` also that the next configuration is distinct and on no semicircle |
| one robot, before the ends are level | `Fall.rule`, `Fall.dest` | PROVED for every choice, hypotheses: `Fall`, distinct positions, ends not level |
| one robot, with level ends | `Hang.rule`, `Hang.dest` | PROVED, hypotheses: `Hang`, distinct positions, `Chooser χ`, somebody not yet on the new semicircle |
| one round | `Between5.next` | PROVED, hypotheses: `Between5`, distinct positions, `Chooser χ`, not on a semicircle |
| the end phase does not begin too early | `Hang.no_last` | PROVED, hypotheses: `Hang`, `Odd5`, distinct positions, every colour twice, two colours, somebody not yet on the new semicircle |
| `Distinct5`, `Lifts5`, `Widenings5` and the other parts of `Remaining5` | | not treated here |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## Is `Fresh3` still the right statement, now that the ends go up?

Yes.  It names no direction of the ends, only `Circle`, `Last3`, `NoHeir3`, `Silent3`.  The assembly (`RevisedFour.lemma4R_circle`,
`returnG9R_circle`, both through `rebuild_of`) uses it for the first round after `t` that is on a semicircle or in the end phase.
That there is one comes from `Lemma1R` and `Lemma3R`.  Nothing else about the rounds between is used.

## The argument

Let `U` be the old semicircle.
1. **After the leaving** (`Fall`) all robots are on the closed lower half of `U`, some on each side of its middle.  So all see all.
   If the leftmost and the rightmost robot are not level, the higher one is the only highest robot, and only the lower one moves: up
   to the same level and far out (`Rises`).  So the run of #7039, a landing below both ends, cannot occur.
2. **With level ends** `a`, `b` (`Hang`) every other robot is still on `U`, strictly inside the disc over `a b`, or it is on the
   new semicircle at no rational point, and on no line through an end and a robot that is still on `U`.  The robots of `U` see each
   other and the end that is on `U`.  One that does not see the other end waits, since the ends that it sees are not level.  One
   that sees both goes down: its column is its own and it is not flanked.  `Good5` then gives the second kind.  A robot on the
   new semicircle sees both ends and somebody inside; its view is not legal, and it is at no rational point; so it stays.  The
   ends stay: nobody is outside the disc or on a heir place.  So nobody makes a long move, and no false pair of level ends and no
   widening occurs.
3. **On the next semicircle** nobody is at a rational point, and heir places and code points are rational points.
4. **The end phase does not begin earlier** (`no_last`).  If somebody is on the new semicircle, its view is not legal.  Otherwise the
   highest robot sees all.  In the end phase the distances from the middle would be `r / k` of the radius, with one `r < k` for
   each colour.  If an end has risen, no two robots are equally far from the middle (`Uneven`), but every colour is on two robots.
   If both old ends left and the ends are level at once, mirror places are possible; then the old heir and the old end of
   its side are at two distances that differ by less than `1 / m` of the radius (`first_round`), so not both are of this form.

## Tests before the proof (scratch program, 1500 bits, **not exact arithmetic**)

`ownscratch/lane2/t7093`: 20438 runs from semicircles with a robot on a heir place, up to nine robots, choices aimed at lines and
levels of other robots: no violation, and after the leaving only moves of the kinds `Rises` and `Lands`.  Control: from the start of
#7039 the same program finds 10 landings below both ends in 2223 runs of rule 4, and none in 8389 runs of rule 5.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveFresh

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl flip_fst flip_snd Diam unitOf leftEnd_eq rightEnd_eq lowOf_eq)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base seg_in on_ends between_mid base_mirror disc_flip
  turn_flip bend_onC)
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid (Fresh3 Silent3 hat unit_hat heir_place noHeir3_iff low_of_cp
  end3_dest mid3_dest act3_eq hat_world Low)
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH Sil endI_one endI_neg heirIn_iff)
open MobilityMatters.Survey.Separation.Opaque.RevisedFour (OnCircle3)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.FourRise (circle_sees ratPt_of)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive

noncomputable section

open Classical

/-! ## The closed lower half of a circle -/

section Arcs

variable {o x y z a b : P} {ρ : ℝ}

/-- `x` is on the closed lower half of the circle with the centre `o` and the radius `ρ`. -/
def Arc5 (o : P) (ρ : ℝ) (x : P) : Prop := (x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2 = ρ ^ 2 ∧ x 1 ≤ o 1

theorem arc_flip (h : Arc5 o ρ x) : Arc5 (Program.flip (-1) o) ρ (Program.flip (-1) x) := by
  unfold Arc5 at *
  rw [flip_fst, flip_fst, flip_snd, flip_snd]
  exact ⟨by linear_combination h.1, h.2⟩

/-- Two places of the half circle in one column are one. -/
theorem arc_inj (hx : Arc5 o ρ x) (hy : Arc5 o ρ y) (h : x 0 = y 0) : x = y := by
  refine P_ext h ?_
  have h1 := hx.1
  have h2 := hy.1
  rw [h] at h1
  have h3 : (x 1 - o 1) ^ 2 = (y 1 - o 1) ^ 2 := by linarith
  have h5 := hx.2
  have h6 := hy.2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4 <;> linarith

/-- Nearer to the middle column is lower. -/
theorem arc_lt (hx : Arc5 o ρ x) (hy : Arc5 o ρ y) (h : (x 0 - o 0) ^ 2 < (y 0 - o 0) ^ 2) : x 1 < y 1 := by
  by_contra h3
  have h1 := hx.1
  have h2 := hy.1
  have h5 := hx.2
  have h6 := hy.2
  nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h3)) (by linarith : 0 ≤ 2 * o 1 - x 1 - y 1)]

/-- Lower is nearer to the middle column. -/
theorem arc_sq (hx : Arc5 o ρ x) (hy : Arc5 o ρ y) (h : x 1 < y 1) : (x 0 - o 0) ^ 2 < (y 0 - o 0) ^ 2 := by
  have h1 := hx.1
  have h2 := hy.1
  have h5 := hx.2
  have h6 := hy.2
  nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < 2 * o 1 - x 1 - y 1)]

/-- The open chord between two places of a circle does not meet the circle. -/
theorem arc_chord (hx : Arc5 o ρ x) (hy : Arc5 o ρ y) (hxy : x ≠ y) {t : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (h0 : z 0 = x 0 + t * (y 0 - x 0)) (h1 : z 1 = x 1 + t * (y 1 - x 1)) : ¬ Arc5 o ρ z := by
  intro hz
  have hd : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    by_contra h
    have q0 := sq_nonneg (y 0 - x 0)
    have q1 := sq_nonneg (y 1 - x 1)
    have z0 := pow_eq_zero_iff two_ne_zero |>.1 (show (y 0 - x 0) ^ 2 = 0 by linarith)
    have z1 := pow_eq_zero_iff two_ne_zero |>.1 (show (y 1 - x 1) ^ 2 = 0 by linarith)
    exact hxy (P_ext (by linarith) (by linarith))
  have h2 : 0 < t * (1 - t) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := mul_pos (mul_pos t0 (by linarith)) hd
  have h3 := hx.1
  have h4 := hy.1
  have h5 := hz.1
  rw [h0, h1] at h5
  have e : (x 0 + t * (y 0 - x 0) - o 0) ^ 2 + (x 1 + t * (y 1 - x 1) - o 1) ^ 2 =
      (1 - t) * ((x 0 - o 0) ^ 2 + (x 1 - o 1) ^ 2) + t * ((y 0 - o 0) ^ 2 + (y 1 - o 1) ^ 2) -
        t * (1 - t) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := by ring
  rw [e, h3, h4] at h5
  linarith

/-- The square of the distance to the middle of `a b`. -/
def offMid (a b x : P) : ℝ := (x 0 - midX a b) ^ 2 + (x 1 - a 1) ^ 2

theorem offMid_flip (hl : a 1 = b 1) :
    offMid (Program.flip (-1) b) (Program.flip (-1) a) (Program.flip (-1) x) = offMid a b x := by
  unfold offMid
  rw [ThreeInside.midX_flip, flip_fst, flip_snd, flip_snd, hl]; ring

/-- **A place of the old half circle is strictly inside the disc over `a b`**, if `b` is on this half circle too and the
middle of `a b` is far enough to the left, or deep enough. -/
theorem arc_inside (hb : Arc5 o ρ b) (hx : Arc5 o ρ x) (hl : a 1 = b 1)
    (h : (a 0 + b 0 - 2 * o 0) * (b 0 - x 0) + 2 * (o 1 - b 1) * (x 1 - b 1) < 0) :
    InDisc a b x ∧ ¬ OnCirc a b x := by
  have hr : radius a b ^ 2 = ((b 0 - a 0) / 2) ^ 2 := by unfold radius; rw [div_pow, sq_abs, div_pow]
  have h1 := hb.1
  have h2 := hx.1
  have key : (x 0 - midX a b) ^ 2 + (x 1 - a 1) ^ 2 < radius a b ^ 2 := by
    rw [hr, hl]; unfold midX; nlinarith
  exact ⟨key.le, key.ne⟩

theorem circ_offMid (h : OnCirc a b x) : offMid a b x = radius a b ^ 2 := h

/-- A place whose chart is a target of the protocol is a rational point. -/
theorem rat_of_cp {m : ℕ} (hm : 0 < m) {D : View m} (hab : a 0 < b 0) (h : Target (cp D a b x)) : RatPt a b x := by
  obtain ⟨-, -, h1, h2⟩ := go_spec (D := D) (z := a) hm ∅ hab h
  rwa [cp_inj hm hab h2] at h1

theorem target_idx {m : ℕ} (hm : 0 < m) {E : View m} {u : ℝ × ℝ} (hC : OnC u) (h : 0 < E.idx u) : Target u := by
  obtain ⟨h1, h2⟩ := StageGrid.idx_spec h
  obtain ⟨e, he, h3⟩ := InnerPoint.eq_polar hC h2
  rw [h3]; exact target_grid hm he h h1.le

theorem target_codes {m : ℕ} (hm : 0 < m) {E : View m} {u : ℝ × ℝ} (hC : OnC u) (h : 0 < E.code u) : Target u := by
  obtain ⟨-, h2⟩ := StageGrid.code_spec h
  obtain ⟨e, he, h3⟩ := InnerPoint.eq_polar hC h2
  rw [h3]; exact target_code hm he (StageGrid.code_lt h)

end Arcs

/-! ## Level ends: the invariant -/

section Hanging

variable {n m : ℕ} {q q' : Config n} {col : Fin n → Fin m} {a b i : Fin n} {o x : P} {ρ : ℝ} {χ : Choice}

/-- **The state after an end left and the ends are level again.**  `o`, `ρ` give the old semicircle.  One of the ends is on
it.  Every other robot is below the ends and of one of two kinds: it is on the new semicircle, at no rational point; or it is
still on the old one, strictly inside the new disc.  A robot of the first kind is not on the level of one of the second
kind, nor in its column, nor on a line through it and an end. -/
structure Hang (o : P) (ρ : ℝ) (q : Config n) (a b : Fin n) : Prop where
  base : Base q a b
  below : ∀ i, i ≠ a → i ≠ b → q i 1 < q a 1
  top : Arc5 o ρ (q a) ∨ Arc5 o ρ (q b)
  kind : ∀ i, i ≠ a → i ≠ b → (OnCirc (q a) (q b) (q i) ∧ ¬ RatPt (q a) (q b) (q i)) ∨
    (Arc5 o ρ (q i) ∧ InDisc (q a) (q b) (q i) ∧ ¬ OnCirc (q a) (q b) (q i))
  apart : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → OnCirc (q a) (q b) (q i) → ¬ OnCirc (q a) (q b) (q j) →
    q i 0 ≠ q j 0 ∧ q i 1 ≠ q j 1 ∧ turn (q a) (q j) (q i) ≠ 0 ∧ turn (q b) (q j) (q i) ≠ 0

/-- What a robot of the old semicircle does if it moves: it goes to the new one, to a good place. -/
def Lands (q : Config n) (a b i : Fin n) (x : P) : Prop :=
  i ≠ a ∧ i ≠ b ∧ ¬ OnCirc (q a) (q b) (q i) ∧ OnCirc (q a) (q b) x ∧ x 1 < q a 1 ∧ ¬ RatPt (q a) (q b) x ∧
    ∀ j, j ≠ a → j ≠ b → j ≠ i → ¬ OnCirc (q a) (q b) (q j) →
      x 0 ≠ q j 0 ∧ x 1 ≠ q j 1 ∧ turn (q a) (q j) x ≠ 0 ∧ turn (q b) (q j) x ≠ 0

theorem circ_mirror {u v y : P} (hl : u 1 = v 1) :
    OnCirc (Program.flip (-1) v) (Program.flip (-1) u) (Program.flip (-1) y) ↔ OnCirc u v y := circ_flip hl.symm

theorem rat_mirror {u v y : P} (hl : u 1 = v 1) (h : ¬ RatPt u v y) :
    ¬ RatPt (Program.flip (-1) v) (Program.flip (-1) u) (Program.flip (-1) y) := fun h' => h (by
  have := rat_flip (a := Program.flip (-1) u) (b := Program.flip (-1) v) (by rw [flip_snd, flip_snd, hl]) h'
  rwa [flip_neg, flip_neg, flip_neg] at this)

theorem Hang.mirror (H : Hang o ρ q a b) :
    Hang (Program.flip (-1) o) ρ (fun j => Program.flip (-1) (q j)) b a where
  base := base_mirror H.base
  below i hb ha := by simp only [flip_snd]; rw [← H.base.level]; exact H.below i ha hb
  top := H.top.symm.imp arc_flip arc_flip
  kind i hb ha := by
    simp only [circ_mirror H.base.level, disc_flip H.base.level]
    exact (H.kind i ha hb).imp (fun h => ⟨h.1, rat_mirror H.base.level h.2⟩) fun h => ⟨arc_flip h.1, h.2⟩
  apart i j ib ia jb ja := by
    simp only [circ_mirror H.base.level, flip_fst, flip_snd, turn_flip, neg_ne_zero]
    intro h1 h2
    obtain ⟨h3, h4, h5, h6⟩ := H.apart i j ia ib ja jb h1 h2
    exact ⟨fun h => h3 (by linarith), h4, h6, h5⟩

theorem Lands.mirror (hl : q a 1 = q b 1) (h : Lands q a b i x) :
    Lands (fun j => Program.flip (-1) (q j)) b a i (Program.flip (-1) x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h2, h1, by rwa [circ_mirror hl], by rwa [circ_mirror hl], by simp only [flip_snd]; rwa [← hl],
    rat_mirror hl h6, fun j jb ja ji hj => ?_⟩
  rw [circ_mirror hl] at hj
  obtain ⟨k1, k2, k3, k4⟩ := h7 j ja jb ji hj
  simp only [flip_fst, flip_snd, turn_flip, neg_ne_zero]
  exact ⟨fun h => k1 (by linarith), k2, k4, k3⟩

theorem Hang.disc (H : Hang o ρ q a b) (i : Fin n) : InDisc (q a) (q b) (q i) := by
  by_cases ha : i = a
  · rw [ha]; exact le_of_eq (on_ends H.base).1
  by_cases hb : i = b
  · rw [hb]; exact le_of_eq (on_ends H.base).2
  · exact (H.kind i ha hb).elim (fun h => le_of_eq h.1) fun h => h.2.1

theorem Hang.arc (H : Hang o ρ q a b) (ha : i ≠ a) (hb : i ≠ b) (h : ¬ OnCirc (q a) (q b) (q i)) : Arc5 o ρ (q i) :=
  ((H.kind i ha hb).resolve_left fun h' => h h'.1).1

theorem Hang.diam (H : Hang o ρ q a b) : Diam q a b :=
  ⟨H.base.level, H.base.lt, fun i ha hb => ⟨H.below i ha hb, H.disc i⟩⟩

/-- **The invariant is kept** if every robot stays or lands. -/
theorem Hang.next (H : Hang o ρ q a b) (h : ∀ i, q' i = q i ∨ Lands q a b i (q' i)) : Hang o ρ q' a b := by
  have ea : q' a = q a := (h a).resolve_right fun h => h.1 rfl
  have eb : q' b = q b := (h b).resolve_right fun h => h.2.1 rfl
  have hbl : ∀ i, i ≠ a → i ≠ b → q' i 1 < q a 1 := fun i ha hb => by
    rcases h i with e | e
    · rw [e]; exact H.below i ha hb
    · exact e.2.2.2.2.1
  have hbt : ∀ i, i ≠ a → i ≠ b → q a 0 < q' i 0 ∧ q' i 0 < q b 0 := fun i ha hb => by
    rcases h i with e | e
    · rw [e]; exact ⟨H.base.left i ha, H.base.right i hb⟩
    · exact circ_between H.base.lt e.2.2.2.1 e.2.2.2.2.1
  refine ⟨⟨by rw [ea, eb]; exact H.base.level, fun r hr => ?_, fun r hr => ?_, fun r ha hb => ?_, H.base.ne⟩, ?_, ?_, ?_, ?_⟩
  · by_cases e : r = b
    · rw [e, ea, eb]; exact H.base.lt
    · rw [ea]; exact (hbt r hr e).1
  · by_cases e : r = a
    · rw [e, ea, eb]; exact H.base.lt
    · rw [eb]; exact (hbt r e hr).2
  · rw [ea]; exact (hbl r ha hb).ne
  · intro i ha hb; rw [ea]; exact hbl i ha hb
  · rw [ea, eb]; exact H.top
  · intro i ha hb
    rw [ea, eb]
    rcases h i with e | e
    · rw [e]; exact H.kind i ha hb
    · exact Or.inl ⟨e.2.2.2.1, e.2.2.2.2.2.1⟩
  · intro i j ia ib ja jb h1 h2
    rw [ea, eb] at h1 h2 ⊢
    have ej : q' j = q j := (h j).resolve_right fun h' => h2 h'.2.2.2.1
    have hij : j ≠ i := fun e => h2 (e ▸ h1)
    rw [ej] at h2 ⊢
    rcases h i with e | e
    · rw [e] at h1 ⊢; exact H.apart i j ia ib ja jb h1 h2
    · exact e.2.2.2.2.2.2 j ja jb hij h2

/-! ### Who sees whom -/

theorem Hang.sees_arc (H : Hang o ρ q a b) (hq : Function.Injective q) {i j : Fin n} (hij : i ≠ j) (hi : Arc5 o ρ (q i))
    (hj : Arc5 o ρ (q j)) : SeesOpaque q i j := by
  by_contra h
  obtain ⟨l, l1, l2, hb, -⟩ := StageInside.nearest hq h
  obtain ⟨la, lb⟩ := between_mid H.base l1.symm l2.symm hb
  obtain ⟨t, t0, t1, e0, e1⟩ := hb
  exact arc_chord hi hj (hq.ne hij) t0 t1 e0 e1
    (H.arc la lb (seg_in (H.disc i) (H.disc j) (hq.ne hij) t0 t1 e0 e1).2)

/-- A robot of the new semicircle sees both ends. -/
theorem Hang.sees_end (H : Hang o ρ q a b) (hq : Function.Injective q) (ha : i ≠ a) (hb : i ≠ b)
    (hC : OnCirc (q a) (q b) (q i)) {e : Fin n} (he : e = a ∨ e = b) : SeesOpaque q i e := by
  by_contra h
  have hie : i ≠ e := by rcases he with rfl | rfl <;> assumption
  obtain ⟨l, l1, l2, hbt, -⟩ := StageInside.nearest hq h
  obtain ⟨la, lb⟩ := between_mid H.base l1.symm l2.symm hbt
  obtain ⟨t, t0, t1, e0, e1⟩ := hbt
  have h1 := (seg_in (H.disc i) (H.disc e) (hq.ne hie) t0 t1 e0 e1).2
  obtain ⟨-, -, h2, h3⟩ := H.apart i l ha hb la lb hC h1
  have h4 : turn (q e) (q l) (q i) = 0 := by unfold turn; rw [e0, e1]; ring
  rcases he with rfl | rfl
  · exact h2 h4
  · exact h3 h4

theorem Hang.ends_see (H : Hang o ρ q a b) (hq : Function.Injective q) : SeesOpaque q a b := by
  by_contra h
  obtain ⟨l, l1, l2, hbt, -⟩ := StageInside.nearest hq h
  obtain ⟨t, t0, t1, e0, e1⟩ := hbt
  have := H.below l l1 l2
  rw [e1, H.base.level, sub_self, mul_zero, add_zero] at this
  exact lt_irrefl _ this

/-! ### The ends stay -/

/-- No robot in sight of an end shows a heir place. -/
theorem Hang.no_leave (H : Hang o ρ q a b) (hq : Function.Injective q) {e : Fin n} {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ¬ Leaves3 (q a) (q b) (q e) (globalView col q e) ((globalView col q e).image Prod.fst) s := by
  rintro ⟨-, hC, -, y, hy, hy'⟩
  have hm : 0 < m := y.2.pos
  obtain ⟨hy, h1, h2⟩ := Finset.mem_filter.1 hy
  obtain ⟨_, hz, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨_, hw, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨-, je, sj⟩ := Finset.mem_filter.1 hj
  obtain ⟨c1, c2⟩ := cp_ends (D := viewAt (q a) (q b) (q e) (globalView col q e)) H.base.level H.base.lt
  have ja : j ≠ a := fun h => h1 (by rw [h]; exact c1)
  have jb : j ≠ b := fun h => h2 (by rw [h]; exact c2)
  obtain ⟨-, h3⟩ := hC _ (mem_vis.2 ⟨j, je, sj, rfl⟩) (hq.ne ja) (hq.ne jb)
  have h4 : RatPt (q a) (q b) (q j) := rat_of_cp hm H.base.lt
    (show Target (bend _ (Program.unit (q a) (q b) (q j))) by simp only at hy'; rw [hy']; exact target_heir hm hs)
  exact ((H.kind j ja jb).resolve_right fun h => h.2.2 h3).2 h4

theorem Hang.end_stays (H : Hang o ρ q a b) (hq : Function.Injective q) (hi : i = a ∨ i = b) :
    rule5By χ (q i) (globalView col q i) = q i := by
  have hW : ¬ Wide5 (q a) (q b) ((globalView col q i).image Prod.fst) := by
    rintro ⟨-, y, hy, -, h⟩
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
    exact h (H.disc j)
  have hc : (∀ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0) ∧
      ∀ y ∈ (globalView col q i).image Prod.fst, y 1 ≤ q i 1 := by
    constructor <;> intro y hy <;> obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    · rcases hi with rfl | rfl
      · exact (H.base.left j hj).ne'
      · exact (H.base.right j hj).ne
    · have hia : q i 1 = q a 1 := by rcases hi with rfl | rfl; exacts [rfl, H.base.level.symm]
      rw [hia]
      by_cases ja : j = a
      · rw [ja]
      by_cases jb : j = b
      · rw [jb, H.base.level]
      · exact (H.below j ja jb).le
  unfold rule5By endRule5
  rcases hi with rfl | rfl
  · have hB : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, H.base.ne.symm, H.ends_see hq, rfl⟩
    have hL : LeftTerm (q i) ((globalView col q i).image Prod.fst) := by
      intro y hy; obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy; exact Or.inl (H.base.left j hj)
    have hE : rightEnd ((globalView col q i).image Prod.fst) = q b := rightEnd_eq hB fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact H.base.right j fun e => hne (by rw [e])
    rw [ite_eq_left (Or.inl hL), ite_eq_left hc, ite_eq_left hL, hE, ite_eq_right hW]
    unfold endDest3
    exact ite_eq_right (H.no_leave hq (Or.inr rfl))
  · have hA : q a ∈ (globalView col q i).image Prod.fst :=
      mem_vis.2 ⟨a, H.base.ne, StageInside.sees_symm (H.ends_see hq), rfl⟩
    have hR : RightTerm (q i) ((globalView col q i).image Prod.fst) := by
      intro y hy; obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy; exact Or.inl (H.base.right j hj)
    have hL : ¬ LeftTerm (q i) ((globalView col q i).image Prod.fst) := fun h => by
      have := H.base.lt
      rcases h _ hA with h | h
      · linarith
      · linarith [h.1]
    have hE : leftEnd ((globalView col q i).image Prod.fst) = q a := leftEnd_eq hA fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact H.base.left j fun e => hne (by rw [e])
    rw [ite_eq_left (Or.inr hR), ite_eq_left hc, ite_eq_right hL, hE, ite_eq_right hW]
    unfold endDest3
    exact ite_eq_right (H.no_leave hq (Or.inl rfl))

/-! ### A robot of the new semicircle stays -/

/-- With both ends in sight the rule is that of a robot between them. -/
theorem mid5_sees (B : Base q a b) (ha : i ≠ a) (hb : i ≠ b) (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) :
    rule5By χ (q i) (globalView col q i) = midRule5By χ (q a) (q b) (q i) (globalView col q i)
      ((globalView col q i).image Prod.fst) ∧ leftEnd ((globalView col q i).image Prod.fst) = q a ∧
        rightEnd ((globalView col q i).image Prod.fst) = q b := by
  have hA : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ha.symm, sa, rfl⟩
  have hB : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, hb.symm, sb, rfl⟩
  have h1 := B.left i ha
  have h2 := B.right i hb
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨
      RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h _ hA with h | h
      · linarith
      · linarith [h.1]
    · rcases h _ hB with h | h
      · linarith
      · linarith [h.1]
  have ea : leftEnd ((globalView col q i).image Prod.fst) = q a := leftEnd_eq hA fun y hy hne => by
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact B.left j fun e => hne (by rw [e])
  have eb : rightEnd ((globalView col q i).image Prod.fst) = q b := rightEnd_eq hB fun y hy hne => by
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact B.right j fun e => hne (by rw [e])
  refine ⟨?_, ea, eb⟩
  unfold rule5By
  rw [ite_eq_right hT, ea, eb]

/-- A robot in sight that is strictly inside the disc is read as one. -/
theorem inner_mem (B : Base q a b) {l : Fin n} (l1 : l ≠ i) (sl : SeesOpaque q i l)
    (hC : ¬ OnCirc (q a) (q b) (q l)) :
    (Program.unit (q a) (q b) (q l), col l) ∈ (chart (viewAt (q a) (q b) (q i) (globalView col q i))).inner := by
  have hn : ¬ OnC (Program.unit (q a) (q b) (q l)) := fun h => hC ((unit_onC B.lt).1 h)
  have e : bend (unwarp (viewAt (q a) (q b) (q i) (globalView col q i))) (Program.unit (q a) (q b) (q l)) =
      Program.unit (q a) (q b) (q l) := by unfold bend; exact ite_eq_right fun h => hn h.1
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_, ?_⟩, fun h' => hn h'.1⟩, hn⟩
  · refine Finset.mem_image.2 ⟨(Program.unit (q a) (q b) (q l), col l), Finset.mem_image.2 ⟨(q l, col l), ?_, rfl⟩, by
      simp only [e]⟩
    exact Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l1, sl⟩, rfl⟩
  · intro h'; apply hn; simp only at h'; rw [h']; norm_num [OnC, endL]
  · intro h'; apply hn; simp only at h'; rw [h']; norm_num [OnC, endR]

/-- **No legal view on the new semicircle**: somebody is inside, and the observer is on no grid point. -/
theorem Hang.not_legal (H : Hang o ρ q a b) (hq : Function.Injective q) (ha : i ≠ a) (hb : i ≠ b)
    (hC : OnCirc (q a) (q b) (q i)) (hN : ∃ h, h ≠ a ∧ h ≠ b ∧ ¬ OnCirc (q a) (q b) (q h)) :
    (∃ l, l ≠ i ∧ l ≠ a ∧ l ≠ b ∧ SeesOpaque q i l ∧ ¬ OnCirc (q a) (q b) (q l)) ∧
      ¬ LegalAt (q a) (q b) (q i) (globalView col q i) := by
  have hm : 0 < m := (col i).pos
  obtain ⟨h, h1, h2, h3⟩ := hN
  have hlt := H.below i ha hb
  obtain ⟨l, l1, la, lb, sl, hl⟩ := circle_sees H.base hq ha hb hC hlt (fun e => h3 (by rw [e]; exact hC)) h1 h2
    (Or.inr ⟨H.disc h, h3⟩)
  have hlb := H.below l la lb
  have hlC := (hl.resolve_left (not_le.2 hlb)).2
  refine ⟨⟨l, l1, la, lb, sl, hlC⟩, fun hL => ?_⟩
  have hin := inner_mem (col := col) H.base l1 sl hlC
  set E := chart (viewAt (q a) (q b) (q i) (globalView col q i))
  have h4 : ¬ (E.Arc E.me ∨ E.arcs.Nonempty) := fun h' => by
    have := hL.2.2.2
    rw [ite_eq_left h'] at this
    rw [this.1] at hin
    exact Finset.notMem_empty _ hin
  have hme : OnC E.me := (cp_low hm H.base.lt hC hlt).1
  have hR : ¬ RatPt (q a) (q b) (q i) := ((H.kind i ha hb).resolve_right fun h => h.2.2 hC).2
  rcases hL.2.1 with h5 | ⟨-, h5⟩ | ⟨h5, -⟩
  · exact h4 (Or.inl h5)
  · have h6 : 0 < E.idx E.me := by
      rcases h5 with h5 | h5
      · exact h5.1
      · unfold View.mark at h5
        by_contra h7
        rw [ite_eq_right fun h => h7 h.1] at h5
        exact lt_irrefl _ h5
    exact hR (rat_of_cp hm H.base.lt (target_idx hm hme h6))
  · exact h5 hme

theorem Hang.circ_stays (H : Hang o ρ q a b) (hq : Function.Injective q) (ha : i ≠ a) (hb : i ≠ b)
    (hC : OnCirc (q a) (q b) (q i)) (hN : ∃ h, h ≠ a ∧ h ≠ b ∧ ¬ OnCirc (q a) (q b) (q h)) :
    rule5By χ (q i) (globalView col q i) = q i := by
  have hlt := H.below i ha hb
  obtain ⟨⟨l, l1, la, lb, sl, hlC⟩, hL⟩ := H.not_legal (col := col) hq ha hb hC hN
  rw [(mid5_sees H.base ha hb (H.sees_end hq ha hb hC (Or.inl rfl)) (H.sees_end hq ha hb hC (Or.inr rfl))).1]
  have hAb : ¬ (q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y) := by
    rintro (h | ⟨y, hy, h1, h2, h3⟩)
    · exact lt_asymm h hlt
    · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
      exact not_lt.2 h3 (H.below j (fun e => h1 (by rw [e])) fun e => h2 (by rw [e]))
  unfold midRule5By circleRule5By
  rw [ite_eq_right (not_not.2 ⟨H.base.level, H.base.lt⟩), ite_eq_right hlt.ne, ite_eq_right hAb, ite_eq_left hC,
    ite_eq_right, ite_eq_right]
  · split_ifs with h1 h2
    · rfl
    · obtain ⟨r, hr⟩ := h2
      exact absurd (ratPt_of H.base.lt hC hlt hr) ((H.kind i ha hb).resolve_right fun h => h.2.2 hC).2
    · rfl
  · rintro ⟨y, hy, h, -⟩
    obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy.1
    exact h (H.disc j)
  · rintro (h | h)
    · exact h (q l) ⟨mem_vis.2 ⟨l, l1, sl, rfl⟩, hq.ne la, hq.ne lb, H.below l la lb, hlC⟩
    · exact hL h.2

/-! ### A robot of the old semicircle waits or lands -/

/-- A robot between ends in sight that are not level, with somebody higher in sight, waits. -/
theorem waits {z : P} {V : Finset (P × Fin m)}
    (hT : ¬ (LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)))
    (hl : leftEnd (V.image Prod.fst) 1 ≠ rightEnd (V.image Prod.fst) 1) (hy : ∃ y ∈ V.image Prod.fst, z 1 < y 1) :
    rule5By χ z V = z := by
  obtain ⟨y, hy, h⟩ := hy
  unfold rule5By midRule5By
  rw [ite_eq_right hT, ite_eq_left fun h => hl h.1, ite_eq_right fun h' => not_lt.2 (h'.2 y hy) h]

/-- The way down ends in the column of no robot in sight. -/
theorem down_column {S : Finset P} {u v z : P} (hχ : Chooser χ) (h : ∃ y ∈ S, y 0 ≠ z 0) (hab : u 0 < v 0)
    (hD : InDisc u v z) (hC : ¬ OnCirc u v z) {y : P} (hy : y ∈ S) (hy0 : y 0 ≠ z 0) : downBy χ u v z S 0 ≠ y 0 := by
  have h1 := horiz_pos h
  have h2 := gap_pos hab hD hC
  have h3 := horiz_le hy hy0
  unfold downBy aim5
  obtain ⟨⟨w0, w1⟩, -⟩ := hχ.unit fun w => Good5 S z
    (lower u v (z 0 + w.1 * (inward u v z * min (horiz z S / 3) (gap u v z))))
  generalize χ _ = w at w0 w1 ⊢
  show z 0 + w.1 * (inward u v z * min (horiz z S / 3) (gap u v z)) ≠ y 0
  intro e
  have h4 : |inward u v z| = 1 := by rcases inward_cases u v z with h | h <;> rw [h] <;> norm_num
  have h5 : 0 < min (horiz z S / 3) (gap u v z) := lt_min (by positivity) h2
  have h6 : min (horiz z S / 3) (gap u v z) ≤ horiz z S / 3 := min_le_left _ _
  rw [← e, add_sub_cancel_left, abs_mul, abs_mul, h4, one_mul, abs_of_pos w0, abs_of_pos h5] at h3
  nlinarith

theorem Hang.arc_moves (H : Hang o ρ q a b) (hq : Function.Injective q) (hχ : Chooser χ) (ha : i ≠ a) (hb : i ≠ b)
    (hC : ¬ OnCirc (q a) (q b) (q i)) :
    rule5By χ (q i) (globalView col q i) = q i ∨ Lands q a b i (rule5By χ (q i) (globalView col q i)) := by
  have hi := H.arc ha hb hC
  have hlt := H.below i ha hb
  have h1 := H.base.left i ha
  have h2 := H.base.right i hb
  have hiS := own_not (col := col) (i := i) hq
  -- one end is hidden: the ends in sight are not level
  by_cases sa : SeesOpaque q i a
  swap
  · left
    have sb : SeesOpaque q i b := H.top.elim (fun h => absurd (H.sees_arc hq ha hi h) sa) fun h => H.sees_arc hq hb hi h
    have hB : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, hb.symm, sb, rfl⟩
    obtain ⟨l, l1, l2, ⟨t, t0, t1, e0, -⟩, sl⟩ := StageInside.nearest hq sa
    have hl : q l 0 < q i 0 := by nlinarith [mul_pos t0 (sub_pos.2 h1)]
    have hS : q l ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨l, l1, sl, rfl⟩
    have eb : rightEnd ((globalView col q i).image Prod.fst) = q b := rightEnd_eq hB fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact H.base.right j fun e => hne (by rw [e])
    obtain ⟨k1, k2⟩ := left_mem ⟨_, hS⟩
    obtain ⟨k, -, sk, ek⟩ := mem_vis.1 k1
    refine waits (fun h => ?_) ?_ ⟨_, hB, by rw [← H.base.level]; exact hlt⟩
    · rcases h with h | h
      · rcases h _ hS with h | h
        · linarith
        · linarith [h.1]
      · rcases h _ hB with h | h
        · linarith
        · linarith [h.1]
    · rw [eb, ← ek, ← H.base.level]
      refine (H.below k (fun e => sa (e ▸ sk)) fun e => ?_).ne
      have := k2 _ hS
      rw [← ek, e] at this
      linarith
  by_cases sb : SeesOpaque q i b
  swap
  · left
    have hA : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ha.symm, sa, rfl⟩
    obtain ⟨l, l1, l2, ⟨t, t0, t1, e0, -⟩, sl⟩ := StageInside.nearest hq sb
    have hl : q i 0 < q l 0 := by nlinarith [mul_pos t0 (sub_pos.2 h2)]
    have hS : q l ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨l, l1, sl, rfl⟩
    have ea : leftEnd ((globalView col q i).image Prod.fst) = q a := leftEnd_eq hA fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact H.base.left j fun e => hne (by rw [e])
    obtain ⟨k1, k2⟩ := right_mem ⟨_, hS⟩
    obtain ⟨k, -, sk, ek⟩ := mem_vis.1 k1
    refine waits (fun h => ?_) ?_ ⟨_, hA, hlt⟩
    · rcases h with h | h
      · rcases h _ hA with h | h
        · linarith
        · linarith [h.1]
      · rcases h _ hS with h | h
        · linarith
        · linarith [h.1]
    · rw [ea, ← ek]
      refine (H.below k (fun e => ?_) fun e => sb (e ▸ sk)).ne'
      have := k2 _ hS
      rw [← ek, e] at this
      linarith
  -- both ends are in sight
  have hA : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ha.symm, sa, rfl⟩
  have hB : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, hb.symm, sb, rfl⟩
  have hcol : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨_, hA, h1.ne⟩
  rw [(mid5_sees H.base ha hb sa sb).1]
  have hAb : ¬ (q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y) := by
    rintro (h | ⟨y, hy, h1, h2, h3⟩)
    · exact lt_asymm h hlt
    · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy
      exact not_lt.2 h3 (H.below j (fun e => h1 (by rw [e])) fun e => h2 (by rw [e]))
  have hns : ¬ ((∃ y ∈ (globalView col q i).image Prod.fst, y 0 = q i 0 ∧ y 1 < q i 1) ∨
      Flanked ((globalView col q i).image Prod.fst) (q i)) := by
    rintro (⟨y, hy, h3, -⟩ | ⟨⟨y, hy, h3, h4⟩, y', hy', h5, h6⟩)
    · obtain ⟨j, ji, -, rfl⟩ := mem_vis.1 hy
      have ja : j ≠ a := fun e => h1.ne (by rw [← e, h3])
      have jb : j ≠ b := fun e => h2.ne' (by rw [← e, h3])
      by_cases hj : OnCirc (q a) (q b) (q j)
      · exact (H.apart j i ja jb ha hb hj hC).1 h3
      · exact ji (hq (arc_inj (H.arc ja jb hj) hi h3))
    · obtain ⟨j, ji, -, rfl⟩ := mem_vis.1 hy
      obtain ⟨k, ki, -, rfl⟩ := mem_vis.1 hy'
      have mid : ∀ r, q r 1 = q i 1 → r ≠ a ∧ r ≠ b := fun r hr =>
        ⟨fun e => hlt.ne (by rw [← hr, e]), fun e => hlt.ne (by rw [← hr, e, H.base.level])⟩
      have ar : ∀ r, q r 1 = q i 1 → Arc5 o ρ (q r) := fun r hr => H.arc (mid r hr).1 (mid r hr).2 fun h =>
        (H.apart r i (mid r hr).1 (mid r hr).2 ha hb h hC).2.1 hr
      have a1 := (ar j h3).1
      have a2 := (ar k h5).1
      have a3 := hi.1
      rw [h3] at a1
      rw [h5] at a2
      have f1 : (q i 0 - q j 0) * (q i 0 + q j 0 - 2 * o 0) = 0 := by linear_combination a3 - a1
      have f2 : (q k 0 - q i 0) * (q k 0 + q i 0 - 2 * o 0) = 0 := by linear_combination a2 - a3
      have g1 := (mul_eq_zero.1 f1).resolve_left (sub_pos.2 h4).ne'
      have g2 := (mul_eq_zero.1 f2).resolve_left (sub_pos.2 h6).ne'
      linarith
  unfold midRule5By looseRule5By
  rw [ite_eq_right (not_not.2 ⟨H.base.level, H.base.lt⟩), ite_eq_right hlt.ne, ite_eq_right hAb, ite_eq_right hC,
    ite_eq_right (not_not.2 (H.disc i))]
  by_cases hL : Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧
      1 < (viewAt (q a) (q b) (q i) (globalView col q i)).k ∧ LegalAt (q a) (q b) (q i) (globalView col q i)
  · rw [ite_eq_left hL]; exact Or.inl rfl
  rw [ite_eq_right hL, ite_eq_right hns]
  right
  obtain ⟨g1, g2⟩ := down_low hχ hcol H.base.lt (H.disc i) hC hlt
  have hG := down_good5 hχ hcol H.base.lt (H.disc i) hC
  refine ⟨ha, hb, hC, g1, g2.trans hlt, good5_avoids hq hG H.base.level H.base.lt (Or.inl hlt.ne'),
    fun j ja jb ji hj => ?_⟩
  have sj := H.sees_arc hq ji.symm hi (H.arc ja jb hj)
  have hS : q j ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨j, ji, sj, rfl⟩
  exact ⟨down_column hχ hcol H.base.lt (H.disc i) hC hS fun e => ji (hq (arc_inj (H.arc ja jb hj) hi e)),
    (hG.2.1 _ hS).symm, hG.2.2 _ hA _ hS (hq.ne ja.symm), hG.2.2 _ hB _ hS (hq.ne jb.symm)⟩

/-- **The moves of one robot**, in its own frame: it stays or lands. -/
theorem Hang.rule (H : Hang o ρ q a b) (hq : Function.Injective q) (hχ : Chooser χ)
    (hN : ∃ h, h ≠ a ∧ h ≠ b ∧ ¬ OnCirc (q a) (q b) (q h)) (i : Fin n) :
    rule5By χ (q i) (globalView col q i) = q i ∨ Lands q a b i (rule5By χ (q i) (globalView col q i)) := by
  by_cases ha : i = a
  · exact Or.inl (H.end_stays hq (Or.inl ha))
  by_cases hb : i = b
  · exact Or.inl (H.end_stays hq (Or.inr hb))
  by_cases hC : OnCirc (q a) (q b) (q i)
  · exact Or.inl (H.circ_stays hq ha hb hC hN)
  · exact H.arc_moves hq hχ ha hb hC

theorem dest5_eq {s : ℝ} (hs : s = 1 ∨ s = -1) (p : Config n) (i : Fin n) :
    destOf (revisedFive χ) col s p i =
      Program.flip s (rule5By χ (Program.flip s (p i)) (globalView col (fun j => Program.flip s (p j)) i)) := by
  rw [← view_flip hs]; rfl

/-- The same in the global frame. -/
theorem Hang.dest (H : Hang o ρ q a b) (hq : Function.Injective q) (hχ : Chooser χ)
    (hN : ∃ h, h ≠ a ∧ h ≠ b ∧ ¬ OnCirc (q a) (q b) (q h)) {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin n) :
    destOf (revisedFive χ) col s q i = q i ∨ Lands q a b i (destOf (revisedFive χ) col s q i) := by
  rw [dest5_eq hs]
  rcases hs with rfl | rfl
  · simp only [Distinct.flip_id]; exact H.rule hq hχ hN i
  · have hl := H.base.level
    rcases H.mirror.rule (col := col) ((Distinct.flip_injective neg_pm).comp hq) hχ (by
      obtain ⟨h, h1, h2, h3⟩ := hN
      exact ⟨h, h2, h1, by rwa [circ_mirror hl]⟩) i with h | h
    · left; rw [h]; exact flip_neg _
    · right
      have := h.mirror (by simp only [flip_snd]; exact hl.symm)
      simpa only [flip_neg] using this

end Hanging

/-! ## Between the leaving and level ends -/

section Falling

variable {n m : ℕ} {q q' : Config n} {col : Fin n → Fin m} {L R i : Fin n} {o x : P} {ρ : ℝ} {χ : Choice}

/-- **The state after an end left**: all robots are on the closed lower half of the old circle, `L` is the leftmost one
and `R` the rightmost one, on the two sides of the middle. -/
structure Fall (o : P) (ρ : ℝ) (q : Config n) (L R : Fin n) : Prop where
  arc : ∀ i, Arc5 o ρ (q i)
  left : q L 0 < o 0
  right : o 0 < q R 0
  ext : ∀ i, i ≠ L → q L 0 < q i 0
  ext' : ∀ i, i ≠ R → q i 0 < q R 0

/-- The lower end goes up to the level of the other one, far outwards. -/
def Rises (q : Config n) (L R i : Fin n) (x : P) : Prop :=
  (i = L ∧ q L 1 < q R 1 ∧ x 1 = q R 1 ∧ x 0 ≤ q L 0 - 2 * (q R 0 - q L 0)) ∨
    (i = R ∧ q R 1 < q L 1 ∧ x 1 = q L 1 ∧ q R 0 + 2 * (q R 0 - q L 0) ≤ x 0)

theorem Fall.lt (F : Fall o ρ q L R) : q L 0 < q R 0 := F.left.trans F.right

theorem Fall.ne (F : Fall o ρ q L R) : L ≠ R := fun e => lt_irrefl _ (e ▸ F.lt : q R 0 < q R 0)

theorem Fall.mirror (F : Fall o ρ q L R) : Fall (Program.flip (-1) o) ρ (fun j => Program.flip (-1) (q j)) R L where
  arc i := arc_flip (F.arc i)
  left := by simp only [flip_fst]; linarith [F.right]
  right := by simp only [flip_fst]; linarith [F.left]
  ext i hi := by simp only [flip_fst]; linarith [F.ext' i hi]
  ext' i hi := by simp only [flip_fst]; linarith [F.ext i hi]

theorem Fall.sees (F : Fall o ρ q L R) (hq : Function.Injective q) {i j : Fin n} (hij : i ≠ j) : SeesOpaque q i j := by
  by_contra h
  obtain ⟨l, -, -, ⟨t, t0, t1, e0, e1⟩, -⟩ := StageInside.nearest hq h
  exact arc_chord (F.arc i) (F.arc j) (hq.ne hij) t0 t1 e0 e1 (F.arc l)

/-- The higher end is the only highest robot. -/
theorem Fall.low_right (F : Fall o ρ q L R) (h : q L 1 < q R 1) (hi : i ≠ R) : q i 1 < q R 1 := by
  by_cases e : i = L
  · rw [e]; exact h
  have h1 := arc_sq (F.arc L) (F.arc R) h
  have h3 := F.left
  have h4 := F.right
  have h5 := F.ext i e
  have h6 := F.ext' i hi
  exact arc_lt (F.arc i) (F.arc R) (sq_lt_sq' (by nlinarith) (by linarith))

theorem Fall.low_left (F : Fall o ρ q L R) (h : q R 1 < q L 1) (hi : i ≠ L) : q i 1 < q L 1 := by
  have := F.mirror.low_right (i := i) (by simp only [flip_snd]; exact h) hi
  simpa only [flip_snd] using this

theorem highOf_eq {A : Type} {S : Finset A} {f : A → ℝ} {e : A} (he : e ∈ S) (h : ∀ y ∈ S, f y ≤ f e) :
    highOf S f = f e := by
  unfold highOf
  rw [lowOf_eq (f := fun y => -f y) he fun y hy => neg_le_neg (h y hy), neg_neg]

/-- The way out is long. -/
theorem far_ge {A : Finset P} {u v : P} (hu : u ∈ A) (hv : v ∈ A) (h : u 0 < v 0) :
    2 * (v 0 - u 0) ≤ A.card * span A := by
  have h1 := StageGrid.lowOf_le (fun y : P => y 0) hu
  have h2 := StageGrid.le_highOf (fun y : P => y 0) hv
  have h3 := StageGrid.lowOf_le (fun y : P => y 1) hu
  have h4 := StageGrid.le_highOf (fun y : P => y 1) hu
  have h5 : (2 : ℝ) ≤ A.card := by
    exact_mod_cast Finset.one_lt_card.2 ⟨u, hu, v, hv, fun e => h.ne (by rw [e])⟩
  have h6 : v 0 - u 0 ≤ span A := by
    unfold span
    simp only at h1 h2 h3 h4
    linarith
  nlinarith

/-- **The moves of one robot after an end left**, in its own frame: only the lower end moves, and it rises. -/
theorem Fall.rule (F : Fall o ρ q L R) (hq : Function.Injective q) (hl : q L 1 ≠ q R 1) (i : Fin n) :
    rule5By χ (q i) (globalView col q i) = q i ∨ Rises q L R i (rule5By χ (q i) (globalView col q i)) := by
  have mem : ∀ j, j ≠ i → q j ∈ (globalView col q i).image Prod.fst := fun j hj =>
    mem_vis.2 ⟨j, hj, F.sees hq hj.symm, rfl⟩
  have all : ∀ y ∈ insert (q i) ((globalView col q i).image Prod.fst), ∃ j, q j = y := fun y hy => by
    rcases Finset.mem_insert.1 hy with h | h
    · exact ⟨i, h.symm⟩
    · obtain ⟨j, -, -, h⟩ := mem_vis.1 h; exact ⟨j, h⟩
  have hne := F.ne
  by_cases iL : i = L
  · subst iL
    have hR := mem R hne.symm
    have hT : LeftTerm (q i) ((globalView col q i).image Prod.fst) := by
      intro y hy; obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy; exact Or.inl (F.ext j hj)
    have hE : rightEnd ((globalView col q i).image Prod.fst) = q R := rightEnd_eq hR fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact F.ext' j fun e => hne (by rw [e])
    unfold rule5By endRule5
    rw [ite_eq_left (Or.inl hT)]
    rcases lt_or_gt_of_ne hl with h | h
    · right; left
      rw [ite_eq_right fun hc => not_lt.2 (hc.2 _ hR) h, ite_eq_left hT]
      refine ⟨rfl, h, ?_, ?_⟩
      · show highOf (insert (q i) ((globalView col q i).image Prod.fst)) (fun y : P => y 1) = q R 1
        refine highOf_eq (f := fun y : P => y 1) (Finset.mem_insert_of_mem hR) fun y hy => ?_
        obtain ⟨j, rfl⟩ := all y hy
        by_cases e : j = R
        · rw [e]
        · exact (F.low_right h e).le
      · show lowOf (insert (q i) ((globalView col q i).image Prod.fst)) (fun y : P => y 0) - _ * _ ≤ _
        have h1 := far_ge (Finset.mem_insert_self (q i) ((globalView col q i).image Prod.fst))
          (Finset.mem_insert_of_mem hR) F.lt
        have h2 := StageGrid.lowOf_le (fun y : P => y 0)
          (Finset.mem_insert_self (q i) ((globalView col q i).image Prod.fst))
        simp only at h2
        linarith
    · left
      have hc : (∀ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0) ∧
          ∀ y ∈ (globalView col q i).image Prod.fst, y 1 ≤ q i 1 := by
        constructor <;> intro y hy <;> obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
        · exact (F.ext j hj).ne'
        · exact (F.low_left h hj).le
      rw [ite_eq_left hc, ite_eq_left hT, hE, ite_eq_right fun hW => hl hW.1]
      unfold endDest3; exact ite_eq_right fun h => hl h.1
  by_cases iR : i = R
  · subst iR
    have hL := mem L hne
    have hT : RightTerm (q i) ((globalView col q i).image Prod.fst) := by
      intro y hy; obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy; exact Or.inl (F.ext' j hj)
    have hT' : ¬ LeftTerm (q i) ((globalView col q i).image Prod.fst) := fun h => by
      have := F.lt
      rcases h _ hL with h | h
      · linarith
      · linarith [h.1]
    have hE : leftEnd ((globalView col q i).image Prod.fst) = q L := leftEnd_eq hL fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact F.ext j fun e => hne (by rw [e])
    unfold rule5By endRule5
    rw [ite_eq_left (Or.inr hT)]
    rcases lt_or_gt_of_ne hl with h | h
    · left
      have hc : (∀ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0) ∧
          ∀ y ∈ (globalView col q i).image Prod.fst, y 1 ≤ q i 1 := by
        constructor <;> intro y hy <;> obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
        · exact (F.ext' j hj).ne
        · exact (F.low_right h hj).le
      rw [ite_eq_left hc, ite_eq_right hT', hE, ite_eq_right fun hW => hl hW.1]
      unfold endDest3; exact ite_eq_right fun h => hl h.1
    · right; right
      rw [ite_eq_right fun hc => not_lt.2 (hc.2 _ hL) h, ite_eq_right hT']
      refine ⟨rfl, h, ?_, ?_⟩
      · show highOf (insert (q i) ((globalView col q i).image Prod.fst)) (fun y : P => y 1) = q L 1
        refine highOf_eq (f := fun y : P => y 1) (Finset.mem_insert_of_mem hL) fun y hy => ?_
        obtain ⟨j, rfl⟩ := all y hy
        by_cases e : j = L
        · rw [e]
        · exact (F.low_left h e).le
      · show _ ≤ highOf (insert (q i) ((globalView col q i).image Prod.fst)) (fun y : P => y 0) + _ * _
        have h1 := far_ge (Finset.mem_insert_of_mem hL)
          (Finset.mem_insert_self (q i) ((globalView col q i).image Prod.fst)) F.lt
        have h2 := StageGrid.le_highOf (fun y : P => y 0)
          (Finset.mem_insert_self (q i) ((globalView col q i).image Prod.fst))
        simp only at h2
        linarith
  · left
    have hL := mem L (Ne.symm iL)
    have hR := mem R (Ne.symm iR)
    have k1 := F.ext i iL
    have k2 := F.ext' i iR
    have hE : leftEnd ((globalView col q i).image Prod.fst) = q L := leftEnd_eq hL fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact F.ext j fun e => hne (by rw [e])
    have hE' : rightEnd ((globalView col q i).image Prod.fst) = q R := rightEnd_eq hR fun y hy hne => by
      obtain ⟨j, -, -, rfl⟩ := mem_vis.1 hy; exact F.ext' j fun e => hne (by rw [e])
    refine waits (fun h => ?_) (by rw [hE, hE']; exact hl) ?_
    · rcases h with h | h
      · rcases h _ hL with h | h
        · linarith
        · linarith [h.1]
      · rcases h _ hR with h | h
        · linarith
        · linarith [h.1]
    · rcases lt_or_gt_of_ne hl with h | h
      · exact ⟨_, hR, F.low_right h iR⟩
      · exact ⟨_, hL, F.low_left h iL⟩

theorem Rises.mirror (h : Rises q L R i x) :
    Rises (fun j => Program.flip (-1) (q j)) R L i (Program.flip (-1) x) := by
  unfold Rises
  simp only [flip_fst, flip_snd]
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h1, h2, h3, by linarith⟩
  · exact Or.inl ⟨h1, h2, h3, by linarith⟩

/-- The same in the global frame. -/
theorem Fall.dest (F : Fall o ρ q L R) (hq : Function.Injective q) (hl : q L 1 ≠ q R 1) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (i : Fin n) :
    destOf (revisedFive χ) col s q i = q i ∨ Rises q L R i (destOf (revisedFive χ) col s q i) := by
  rw [dest5_eq hs]
  rcases hs with rfl | rfl
  · simp only [Distinct.flip_id]; exact F.rule hq hl i
  · rcases F.mirror.rule (χ := χ) (col := col) ((Distinct.flip_injective neg_pm).comp hq)
      (by simp only [flip_snd]; exact hl.symm) i with h | h
    · left; rw [h]; exact flip_neg _
    · right
      have := h.mirror
      simpa only [flip_neg] using this

/-- **No two robots between the ends are equally far from the middle.** -/
def Uneven (q : Config n) (a b : Fin n) : Prop :=
  ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → i ≠ j → offMid (q a) (q b) (q i) ≠ offMid (q a) (q b) (q j)

/-- **The lower end rises**: then the ends are level. -/
theorem Fall.rise (F : Fall o ρ q L R) (hq : Function.Injective q) (h : q L 1 < q R 1)
    (hq' : ∀ i, i ≠ L → q' i = q i) (h1 : q' L 1 = q R 1)
    (h0 : q' L 0 ≤ q L 0 - 2 * (q R 0 - q L 0)) : Hang o ρ q' L R ∧ Uneven q' L R := by
  have eR : q' R = q R := hq' R F.ne.symm
  have k1 := F.left
  have k2 := F.right
  have kR := (F.arc R).2
  have hin : ∀ i, i ≠ L → i ≠ R → InDisc (q' L) (q' R) (q' i) ∧ ¬ OnCirc (q' L) (q' R) (q' i) := fun i iL iR => by
    rw [eR, hq' i iL]
    refine arc_inside (F.arc R) (F.arc i) h1 ?_
    have h2 := F.ext' i iR
    have h3 := F.low_right h iR
    have h4 : (q' L 0 + q R 0 - 2 * o 0) * (q R 0 - q i 0) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have h5 : (o 1 - q R 1) * (q i 1 - q R 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  refine ⟨⟨⟨by rw [eR]; exact h1, fun r hr => ?_, fun r hr => ?_, fun r rL rR => ?_, F.ne⟩, fun i iL iR => ?_,
    Or.inr (by rw [eR]; exact F.arc R), fun i iL iR => Or.inr ⟨by rw [hq' i iL]; exact F.arc i, hin i iL iR⟩,
    fun i j iL iR _ _ h2 => absurd h2 (hin i iL iR).2⟩, fun i j iL iR jL jR hij he => ?_⟩
  · rw [hq' r hr]; linarith [F.ext r hr, F.lt]
  · by_cases e : r = L
    · rw [e, eR]; linarith [F.lt]
    · rw [eR, hq' r e]; exact F.ext' r hr
  · rw [hq' r rL, h1]; exact (F.low_right h rR).ne
  · rw [hq' i iL, h1]; exact F.low_right h iR
  · unfold offMid midX at he
    rw [eR, hq' i iL, hq' j jL, h1] at he
    have a1 := (F.arc i).1
    have a2 := (F.arc j).1
    have b1 := F.low_right h iR
    have b2 := F.low_right h jR
    have c1 := F.ext i iL
    have c2 := F.ext j jL
    -- relative to the old centre
    set M := (q' L 0 + q R 0) / 2 - o 0 with hM
    set d := o 1 - q R 1 with hd
    have hMn : M < 0 := by rw [hM]; linarith
    have hd0 : 0 ≤ d := by rw [hd]; linarith
    have m1 : M < q i 0 - o 0 := by rw [hM]; linarith
    have m2 : M < q j 0 - o 0 := by rw [hM]; linarith
    have e1 : d * (q i 1 - q j 1) = M * (q i 0 - q j 0) := by rw [hd, hM]; linarith
    have e2 : (q i 0 - q j 0) * (q i 0 + q j 0 - 2 * o 0) + (q i 1 - q j 1) * (q i 1 + q j 1 - 2 * o 1) = 0 := by
      linarith
    have e3 : (q i 0 - q j 0) * (d * (q i 0 + q j 0 - 2 * o 0) + M * (q i 1 + q j 1 - 2 * o 1)) = 0 := by
      linear_combination d * e2 - (q i 1 + q j 1 - 2 * o 1) * e1
    have hX : q i 0 - q j 0 ≠ 0 := fun e => hij (hq (arc_inj (F.arc i) (F.arc j) (by linarith)))
    have e4 := (mul_eq_zero.1 e3).resolve_left hX
    have f1 : q i 1 + q j 1 - 2 * o 1 < -(2 * d) := by rw [hd]; linarith
    have f2 : 0 < M * (q i 1 + q j 1 - 2 * o 1 + 2 * d) := mul_pos_of_neg_of_neg hMn (by linarith)
    have f3 : 0 ≤ d * (q i 0 + q j 0 - 2 * o 0 - 2 * M) := mul_nonneg hd0 (by linarith)
    linarith

/-- The higher level is above all others, also if the ends are level. -/
theorem Fall.level_low (F : Fall o ρ q L R) (h : q L 1 = q R 1) (iL : i ≠ L) (iR : i ≠ R) : q i 1 < q R 1 := by
  have h1 := (F.arc L).1
  have h2 := (F.arc R).1
  rw [h] at h1
  have h3 := F.ext i iL
  have h4 := F.ext' i iR
  have h5 : (q R 0 - q L 0) * (q R 0 + q L 0 - 2 * o 0) = 0 := by linear_combination h2 - h1
  have h6 := (mul_eq_zero.1 h5).resolve_left (sub_pos.2 F.lt).ne'
  exact arc_lt (F.arc i) (F.arc R) (sq_lt_sq' (by linarith) (by linarith))

/-- **Level ends that are not the old ones**: the ends are below the old level. -/
theorem Fall.level (F : Fall o ρ q L R) (h : q L 1 = q R 1) (hC : ¬ Circle q) :
    Hang o ρ q L R ∧ q R 1 < o 1 ∧ radius (q L) (q R) ^ 2 = ρ ^ 2 - (o 1 - q R 1) ^ 2 ∧ midX (q L) (q R) = o 0 := by
  have h1 := (F.arc L).1
  have h2 := (F.arc R).1
  rw [h] at h1
  have h5 : (q R 0 - q L 0) * (q R 0 + q L 0 - 2 * o 0) = 0 := by linear_combination h2 - h1
  have h6 := (mul_eq_zero.1 h5).resolve_left (sub_pos.2 F.lt).ne'
  have hM : midX (q L) (q R) = o 0 := by unfold midX; linarith
  have hR : radius (q L) (q R) ^ 2 = ρ ^ 2 - (o 1 - q R 1) ^ 2 := by
    unfold radius
    rw [div_pow, sq_abs]
    have : q L 0 = 2 * o 0 - q R 0 := by linarith
    rw [this]; linear_combination h2
  have hd : q R 1 < o 1 := by
    refine lt_of_le_of_ne (F.arc R).2 fun e => hC ?_
    have hon : ∀ i, OnCirc (q L) (q R) (q i) := fun i => by
      unfold OnCirc; rw [hM, hR, h, e]; linear_combination (F.arc i).1
    exact ⟨L, R, ⟨h, F.lt, fun i iL iR => ⟨by rw [h]; exact F.level_low h iL iR, le_of_eq (hon i)⟩⟩,
      fun i => (unit_onC F.lt).2 (hon i)⟩
  have hin : ∀ i, i ≠ L → i ≠ R → InDisc (q L) (q R) (q i) ∧ ¬ OnCirc (q L) (q R) (q i) := fun i iL iR => by
    refine arc_inside (F.arc R) (F.arc i) h ?_
    have h7 : q L 0 + q R 0 - 2 * o 0 = 0 := by linarith
    have h8 := mul_neg_of_pos_of_neg (sub_pos.2 hd) (sub_neg.2 (F.level_low h iL iR))
    rw [h7]; linarith
  exact ⟨⟨⟨h, F.ext, F.ext', fun r rL rR => by rw [h]; exact (F.level_low h rL rR).ne, F.ne⟩,
    fun i iL iR => by rw [h]; exact F.level_low h iL iR, Or.inr (F.arc R),
    fun i iL iR => Or.inr ⟨F.arc i, hin i iL iR⟩, fun i j iL iR _ _ h2 => absurd h2 (hin i iL iR).2⟩, hd, hR, hM⟩

/-- All robots on the half circle, some on each side: there are a leftmost and a rightmost one. -/
theorem exists_fall (hq : Function.Injective q) (hA : ∀ i, Arc5 o ρ (q i)) (hl : ∃ j, q j 0 < o 0)
    (hr : ∃ j, o 0 < q j 0) : ∃ L R, Fall o ρ q L R := by
  obtain ⟨j, hj⟩ := hl
  obtain ⟨k, hk⟩ := hr
  obtain ⟨L, -, hL⟩ := Finset.exists_min_image Finset.univ (fun i => q i 0) ⟨j, Finset.mem_univ j⟩
  obtain ⟨R, -, hR⟩ := Finset.exists_max_image Finset.univ (fun i => q i 0) ⟨j, Finset.mem_univ j⟩
  exact ⟨L, R, hA, (hL j (Finset.mem_univ _)).trans_lt hj, hk.trans_le (hR k (Finset.mem_univ _)),
    fun i hi => lt_of_le_of_ne (hL i (Finset.mem_univ _)) fun e => hi (hq (arc_inj (hA i) (hA L) e.symm)),
    fun i hi => lt_of_le_of_ne (hR i (Finset.mem_univ _)) fun e => hi (hq (arc_inj (hA i) (hA R) e))⟩

end Falling

/-! ## The round in which an end leaves -/

section First

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b : Fin n} {σ : Set (Fin n)} {s : Fin n → ℝ}

/-- The places of the free grid points used by an end that leaves: less than `1 / (2 m)` of the arc below the heir place
away from it. -/
theorem leave_angle (hn : 0 < n) (hm : 0 < m) {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ n) :
    ∃ δ : ℝ, warp (numV n m) (f * (numV n m).alpha) = brk m + δ ∧ 0 < δ ∧ brk m + δ ≤ Real.pi / 2 ∧
      m * δ < Real.cos (brk m) := by
  have hI := I_alpha (D := numV n m) hm
  have ha := alpha_pos (D := numV n m) hm
  have hIn : ((numV n m).I : ℝ) = 2 * n * m := by unfold View.I; rw [numV_n hn hm]; push_cast; ring
  have hp := Real.pi_pos
  have f1 : (1 : ℝ) ≤ f := by exact_mod_cast h1
  have f2 : (f : ℝ) ≤ n := by exact_mod_cast h2
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfI : f ≤ (numV n m).I := h2.trans (I_gt hn hm).le
  have hw := (ThreeGrid.warp_bounds (D := numV n m) hm (t := f * (numV n m).alpha) (by positivity)
    (StageGrid.grid_ang hm hfI).2).2
  set α := (numV n m).alpha
  rw [hIn] at hI
  have hφ : Real.pi / 2 - brk m = Real.pi / (4 * m) := by unfold brk; ring
  have hφ0 : 0 < Real.pi / (4 * m) := by positivity
  have hnm : (1 : ℝ) ≤ n * m := by nlinarith
  have hden : 0 < Real.pi / 2 - α / 2 := by rw [← hI]; nlinarith
  have hW : warp (numV n m) (f * α) = brk m + (f * α - α / 2) * ((Real.pi / 2 - brk m) / (Real.pi / 2 - α / 2)) := by
    unfold warp; exact ite_eq_right (not_le.2 (by show α / 2 < f * α; nlinarith))
  refine ⟨(f * α - α / 2) * ((Real.pi / 2 - brk m) / (Real.pi / 2 - α / 2)), hW, ?_, by rw [← hW]; exact hw, ?_⟩
  · rw [hφ]; exact mul_pos (by nlinarith) (by positivity)
  · have hcos : Real.cos (brk m) = Real.sin (Real.pi / (4 * m)) := by
      rw [← hφ, Real.sin_pi_div_two_sub]
    have hle : Real.pi / (4 * m) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left hp.le (by norm_num); linarith
    have hs := Real.mul_le_sin hφ0.le hle
    rw [hcos, hφ]
    have k1 : (m : ℝ) * ((f * α - α / 2) * (Real.pi / (4 * m) / (Real.pi / 2 - α / 2))) <
        Real.pi / (4 * m) / 2 := by
      rw [show (m : ℝ) * ((f * α - α / 2) * (Real.pi / (4 * m) / (Real.pi / 2 - α / 2))) =
        (m * (f * α - α / 2)) * (Real.pi / (4 * m)) / (Real.pi / 2 - α / 2) by ring, div_lt_iff₀ hden,
        show Real.pi / (4 * m) / 2 * (Real.pi / 2 - α / 2) = ((Real.pi / 2 - α / 2) / 2) * (Real.pi / (4 * m)) by ring]
      refine mul_lt_mul_of_pos_right ?_ hφ0
      rw [← hI]
      have k2 : (m : ℝ) * f ≤ n * m := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right k2 ha.le, mul_le_mul_of_nonneg_right m1 ha.le]
    have k3 : Real.pi / (4 * m) / 2 < 2 / Real.pi * (Real.pi / (4 * m)) := by
      have : (1 : ℝ) / 2 < 2 / Real.pi := by rw [div_lt_div_iff₀ two_pos hp]; linarith [Real.pi_lt_four]
      nlinarith
    linarith

theorem chord_le (e x δ : ℝ) (he : e ^ 2 = 1) :
    (e * Real.cos x - e * Real.cos (x + δ)) ^ 2 + (Real.sin x - Real.sin (x + δ)) ^ 2 ≤ δ ^ 2 := by
  have h1 : (e * Real.cos x - e * Real.cos (x + δ)) ^ 2 + (Real.sin x - Real.sin (x + δ)) ^ 2 =
      2 - 2 * Real.cos δ := by
    have h2 : Real.cos δ = Real.cos (x + δ) * Real.cos x + Real.sin (x + δ) * Real.sin x := by
      rw [← Real.cos_sub, add_sub_cancel_left]
    have h3 := Real.sin_sq_add_cos_sq x
    have h4 := Real.sin_sq_add_cos_sq (x + δ)
    rw [h2]
    linear_combination (Real.cos x - Real.cos (x + δ)) ^ 2 * he + h3 + h4
  rw [h1]
  linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]

/-- **The round in which an end leaves**: all robots are on the closed lower half of the old circle, some on each side.  If
nobody is on the old level any more, then two robots are so near to each other on this circle that not both can be at the
right distance from the middle for the end phase. -/
theorem first_round (htw : Twice col) (h2 : TwoColours col) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hN : ¬ NoHeir3 m p) (hq : q = revStep3 n m col σ s p) :
    ∃ (o : P) (ρ : ℝ), (∀ i, Arc5 o ρ (q i)) ∧ (∃ j, q j 0 < o 0) ∧ (∃ j, o 0 < q j 0) ∧
      ((∀ i, q i 1 < o 1) → ∃ x e, q e 1 < q x 1 ∧
        (m : ℝ) ^ 2 * ((q x 0 - q e 0) ^ 2 + (q x 1 - q e 1) ^ 2) < ρ ^ 2 - (o 1 - q x 1) ^ 2) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hR := numV_n hn hm
  have HH := hat_world (m := m) h hp htw
  have hr := h.diam.radius_pos
  have hlt := h.diam.left
  obtain ⟨br0, br1⟩ := brk_bounds hm
  have hpi := Real.pi_pos
  have hcos : 0 < Real.cos (brk m) := Real.cos_pos_of_mem_Ioo ⟨by linarith, br1⟩
  have hin : ∀ i, i ∈ σ → q i = destOf revisedThree col (s i) p i := fun i hi => by rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  rw [noHeir3_iff hm h] at hN
  -- the robots between the ends stay
  have hmid : ∀ i, i ≠ a → i ≠ b → q i = p i := fun i ha hb => by
    by_cases hi : i ∈ σ
    · rw [hin i hi]
      have hI : HeirIn (rv (unitOf (hat m p a b) a b) col (s i) i) := (heirIn_iff HH (hs i) hR ha hb).2 hN
      refine (mid3_dest h hp htw (hs i) ha hb fun g => act3_eq g (Or.inl hI)).1 ?_
      unfold act2
      rw [ite_eq_right (not_le.2 (rv_k HH h2 (s i) i)), ite_eq_left hI]
    · exact hout i hi
  -- an end stays or goes to its side
  have hend : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → q (endI a b e') = p (endI a b e') ∨
      ((∃ k, k ≠ a ∧ k ≠ b ∧ unitOf p a b k = polar e' (brk m) 1) ∧ ∃ δ : ℝ, 0 < δ ∧ brk m + δ ≤ Real.pi / 2 ∧
        m * δ < Real.cos (brk m) ∧ Program.unit (p a) (p b) (q (endI a b e')) = polar e' (brk m + δ) 1) := by
    intro e' he'
    by_cases hi : endI a b e' ∈ σ
    · have h3 := end3_dest h hp htw h2 (hs (endI a b e')) he'
      rw [← hin _ hi] at h3
      by_cases h4 : ∃ k, k ≠ a ∧ k ≠ b ∧ unitOf (hat m p a b) a b k = heirPt (numV n m) e'
      · right
        obtain ⟨f, h5, h6, h7⟩ := h3.1 h4
        obtain ⟨k, k1, k2, k3⟩ := h4
        obtain ⟨δ, d1, d2, d3, d4⟩ := leave_angle hn hm h5 h6
        refine ⟨⟨k, k1, k2, (heir_place hm h.diam he').1 k3⟩, δ, d2, d3, d4, ?_⟩
        have h8 := congrArg (bend (warp (numV n m))) h7
        have h9 : 0 < (f : ℝ) * (numV n m).alpha := by
          have := alpha_pos (D := numV n m) hm
          have : (0 : ℝ) < f := by exact_mod_cast h5
          positivity
        unfold cp at h8
        rw [bend_back hm] at h8
        rw [h8, show (numV n m).grid e' f = polar e' (f * (numV n m).alpha) 1 from rfl,
          bend_polar (warp_half hm) he' h9 (StageGrid.grid_ang hm (h6.trans (I_gt hn hm).le)).2, d1]
      · exact Or.inl (h3.2 h4)
    · exact Or.inl (hout _ hi)
  -- from unit coordinates to places
  have put : ∀ (x : P) (e' θ : ℝ), Program.unit (p a) (p b) x = polar e' θ 1 →
      x 0 = midX (p a) (p b) + radius (p a) (p b) * (e' * Real.cos θ) ∧
        x 1 = p a 1 - radius (p a) (p b) * Real.sin θ := fun x e' θ hx => by
    have h3 : (x 0 - midX (p a) (p b)) / radius (p a) (p b) = e' * 1 * Real.cos θ := congrArg Prod.fst hx
    have h4 : (x 1 - p a 1) / radius (p a) (p b) = -(1 * Real.sin θ) := congrArg Prod.snd hx
    rw [div_eq_iff hr.ne'] at h3 h4
    exact ⟨by linarith, by linarith⟩
  have sq1 : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → e' ^ 2 = 1 := fun e' h => by rcases h with rfl | rfl <;> norm_num
  have arcp : ∀ (x : P) (e' θ : ℝ), (e' = 1 ∨ e' = -1) → 0 < θ → θ ≤ Real.pi / 2 →
      Program.unit (p a) (p b) x = polar e' θ 1 →
      Arc5 !₂[midX (p a) (p b), p a 1] (radius (p a) (p b)) x := fun x e' θ he' h0 h1 hx => by
    obtain ⟨h3, h4⟩ := put x e' θ hx
    have h5 := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h3, h4]
      linear_combination radius (p a) (p b) ^ 2 * Real.cos θ ^ 2 * sq1 e' he' +
        radius (p a) (p b) ^ 2 * Real.sin_sq_add_cos_sq θ
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h4]; nlinarith [mul_pos hr h5]
  have arc0 : ∀ i, Arc5 !₂[midX (p a) (p b), p a 1] (radius (p a) (p b)) (p i) := fun i => by
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (unit_onC hlt).1 (h.onC i)
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      by_cases ha : i = a
      · rw [ha]
      by_cases hb : i = b
      · rw [hb, h.diam.level]
      · exact (h.diam.below i ha hb).1.le
  have hr2 : radius (p a) (p b) = (p b 0 - p a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have hE : ∀ i, (∃ e' : ℝ, (e' = 1 ∨ e' = -1) ∧ i = endI a b e') ∨ (i ≠ a ∧ i ≠ b) := fun i => by
    by_cases ha : i = a
    · exact Or.inl ⟨-1, Or.inr rfl, by rw [ha, endI_neg]⟩
    by_cases hb : i = b
    · exact Or.inl ⟨1, Or.inl rfl, by rw [hb, endI_one]⟩
    · exact Or.inr ⟨ha, hb⟩
  -- the sides
  have side_heir : ∀ (j : Fin n) (e : ℝ), (e = 1 ∨ e = -1) → j ≠ a → j ≠ b → unitOf p a b j = polar e (brk m) 1 →
      0 < e * (q j 0 - midX (p a) (p b)) := fun j e he hja hjb hj => by
    rw [hmid j hja hjb, (put _ _ _ hj).1]
    have := mul_pos hr hcos
    have h3 := sq1 e he
    calc 0 < radius (p a) (p b) * Real.cos (brk m) := this
      _ = e ^ 2 * (radius (p a) (p b) * Real.cos (brk m)) := by rw [h3, one_mul]
      _ = _ := by ring
  have side_end : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → (∃ k, 0 < e' * (q k 0 - midX (p a) (p b))) := fun e' he' => by
    rcases hend e' he' with h4 | ⟨⟨k, k1, k2, k3⟩, -⟩
    · refine ⟨endI a b e', ?_⟩
      rw [h4]
      rcases he' with rfl | rfl
      · rw [endI_one]; unfold midX; linarith
      · rw [endI_neg]; unfold midX; linarith
    · exact ⟨k, side_heir k e' he' k1 k2 k3⟩
  refine ⟨!₂[midX (p a) (p b), p a 1], radius (p a) (p b), fun i => ?_, ?_, ?_, fun hlow => ?_⟩
  · rcases hE i with ⟨e', he', rfl⟩ | ⟨ha, hb⟩
    · rcases hend e' he' with h3 | ⟨-, δ, d1, d2, -, h3⟩
      · rw [h3]; exact arc0 _
      · exact arcp _ e' _ he' (by linarith) d2 h3
    · rw [hmid i ha hb]; exact arc0 i
  · obtain ⟨k, hk⟩ := side_end (-1) (Or.inr rfl)
    exact ⟨k, by simp only [Matrix.cons_val_zero]; linarith⟩
  · obtain ⟨k, hk⟩ := side_end 1 (Or.inl rfl)
    exact ⟨k, by simp only [Matrix.cons_val_zero]; linarith⟩
  · have h3 := hlow (endI a b (-1))
    rcases hend (-1) (Or.inr rfl) with h4 | ⟨⟨k, k1, k2, k3⟩, δ, d1, d2, d3, h4⟩
    · rw [h4, endI_neg] at h3
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h3
      exact absurd h3 (lt_irrefl _)
    · obtain ⟨x0, x1⟩ := put _ _ _ k3
      obtain ⟨y0, y1⟩ := put _ _ _ h4
      refine ⟨k, endI a b (-1), ?_, ?_⟩
      · rw [hmid k k1 k2, x1, y1]
        have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) d2 (by linarith : brk m < brk m + δ)
        nlinarith
      · rw [hmid k k1 k2, x0, x1, y0, y1]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        have k5 := chord_le (-1) (brk m) δ (by norm_num)
        have k6 := Real.sin_sq_add_cos_sq (brk m)
        have k7 : ((m : ℝ) * δ) ^ 2 < Real.cos (brk m) ^ 2 := by
          have : (0 : ℝ) ≤ m * δ := by positivity
          nlinarith
        have k8 := mul_le_mul_of_nonneg_left k5 (sq_nonneg (m : ℝ))
        have k9 : (m : ℝ) ^ 2 * ((-1 * Real.cos (brk m) - -1 * Real.cos (brk m + δ)) ^ 2 +
            (Real.sin (brk m) - Real.sin (brk m + δ)) ^ 2) < Real.cos (brk m) ^ 2 := by linarith [mul_pow (m : ℝ) δ 2]
        have k10 := mul_lt_mul_of_pos_left k9 (pow_pos hr 2)
        have k11 : Real.cos (brk m) ^ 2 = 1 - Real.sin (brk m) ^ 2 := by linarith
        rw [k11] at k10
        linarith

end First

/-! ## The end phase cannot begin with a robot on the old semicircle -/

section NoLast

variable {n m : ℕ} {q q' : Config n} {col : Fin n → Fin m} {a b i : Fin n} {o : P} {ρ : ℝ}

/-- **What excludes the end phase**: a robot is on the new semicircle already; or no two robots between the ends are equally
far from the middle; or two robots differ in this distance, but by less than the radius divided by the palette. -/
def Odd5 (m : ℕ) (q : Config n) (a b : Fin n) : Prop :=
  (∃ i, i ≠ a ∧ i ≠ b ∧ OnCirc (q a) (q b) (q i)) ∨ Uneven q a b ∨
    ∃ x e, e ≠ a ∧ e ≠ b ∧ offMid (q a) (q b) (q e) < offMid (q a) (q b) (q x) ∧
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ 2 = offMid (q a) (q b) (q e) → v ^ 2 = offMid (q a) (q b) (q x) →
        m * (v - u) < radius (q a) (q b)

theorem Odd5.next (h : Odd5 m q a b) (h' : ∀ i, q' i = q i ∨ Lands q a b i (q' i)) :
    Odd5 m q' a b := by
  by_cases hm : ∃ i, Lands q a b i (q' i)
  · obtain ⟨i, hi⟩ := hm
    have ea : q' a = q a := (h' a).resolve_right fun h => h.1 rfl
    have eb : q' b = q b := (h' b).resolve_right fun h => h.2.1 rfl
    exact Or.inl ⟨i, hi.1, hi.2.1, by rw [ea, eb]; exact hi.2.2.2.1⟩
  · have e : q' = q := funext fun i => (h' i).resolve_right fun h => hm ⟨i, h⟩
    rw [e]; exact h

/-- The triangle inequality in the plane, for a point and its two distances. -/
theorem dist_le {x y c d u v K : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K) (h1 : u ^ 2 = x ^ 2 + y ^ 2)
    (h2 : v ^ 2 = (x + c) ^ 2 + (y + d) ^ 2) (h3 : c ^ 2 + d ^ 2 ≤ K ^ 2) : v ≤ u + K := by
  have h4 : (x * c + y * d) ^ 2 ≤ (u * K) ^ 2 := by
    have e : (u * K) ^ 2 = (x ^ 2 + y ^ 2) * K ^ 2 := by rw [mul_pow, h1]
    rw [e]
    nlinarith [sq_nonneg (x * d - y * c), mul_le_mul_of_nonneg_left h3 (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  have h5 : x * c + y * d ≤ u * K := le_of_sq_le_sq h4 (mul_nonneg hu hK)
  exact le_of_sq_le_sq (by nlinarith) (add_nonneg hu hK)

/-- What a robot off the new semicircle reads as its distance. -/
theorem off_unit (hab : q a 0 < q b 0) {c : ℝ}
    (h : (Program.unit (q a) (q b) (q i)).1 ^ 2 + (Program.unit (q a) (q b) (q i)).2 ^ 2 = c ^ 2) :
    offMid (q a) (q b) (q i) = (c * radius (q a) (q b)) ^ 2 := by
  have hr := (radius_pos' hab).ne'
  unfold Program.unit at h
  simp only at h
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hr)] at h
  unfold offMid
  rw [h, mul_pow]

/-- **After an end left, the end phase does not begin** before all robots are on the new semicircle. -/
theorem Hang.no_last (H : Hang o ρ q a b) (hq : Function.Injective q) (htw : Twice col) (h2 : TwoColours col)
    (hO : Odd5 m q a b) (hN : ∃ h, h ≠ a ∧ h ≠ b ∧ ¬ OnCirc (q a) (q b) (q h)) : ¬ Last3 col q := by
  rintro ⟨a', b', D', hc, hL⟩
  obtain ⟨ea, eb⟩ := StageGrid.diam_unique H.diam D'
  rw [ea, eb] at hc hL
  have B := H.base
  have hR := radius_pos' B.lt
  -- a robot that sees both ends has a legal view
  have legal : ∀ i, i ≠ a → i ≠ b → SeesOpaque q i a → SeesOpaque q i b →
      LegalAt (q a) (q b) (q i) (globalView col q i) := fun i ha hb sa sb => by
    have e : Revised.viewOf col 1 q i = viewAt (q a) (q b) (q i) (globalView col q i) := by
      obtain ⟨-, e1, e2⟩ := mid5_sees (χ := chooseTwo) (col := col) B ha hb sa sb
      show viewAt (leftEnd (((globalView col q i).image fun o => (Program.flip 1 o.1, o.2)).image Prod.fst))
        (rightEnd (((globalView col q i).image fun o => (Program.flip 1 o.1, o.2)).image Prod.fst))
        (Program.flip 1 (q i)) ((globalView col q i).image fun o => (Program.flip 1 o.1, o.2)) = _
      rw [view_flip (Or.inl rfl)]
      simp only [Distinct.flip_id]
      rw [e1, e2]
    have h1 := (hL i ha hb).1
    unfold chartOf at h1
    rw [e] at h1
    exact h1
  by_cases hD : ∃ i, i ≠ a ∧ i ≠ b ∧ OnCirc (q a) (q b) (q i)
  · obtain ⟨i, ha, hb, hC⟩ := hD
    exact (H.not_legal (col := col) hq ha hb hC hN).2
      (legal i ha hb (H.sees_end hq ha hb hC (Or.inl rfl)) (H.sees_end hq ha hb hC (Or.inr rfl)))
  have hU : ∀ i, i ≠ a → i ≠ b → ¬ OnCirc (q a) (q b) (q i) := fun i ha hb hC => hD ⟨i, ha, hb, hC⟩
  -- the highest robot between the ends sees both ends and all others
  obtain ⟨h, h3, h4, -⟩ := hN
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => j ≠ a ∧ j ≠ b) (fun j => q j 1)
    ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩⟩
  obtain ⟨-, ha, hb⟩ := Finset.mem_filter.1 hi
  have hbl := H.below i ha hb
  have sees : ∀ e, e = a ∨ e = b → SeesOpaque q i e := fun e he => by
    by_contra hs
    have hie : i ≠ e := by rcases he with rfl | rfl <;> assumption
    obtain ⟨l, l1, l2, hbt, -⟩ := StageInside.nearest hq hs
    obtain ⟨la, lb⟩ := between_mid B l1.symm l2.symm hbt
    obtain ⟨t, t0, -, -, e1⟩ := hbt
    have h5 := hmax l (Finset.mem_filter.2 ⟨Finset.mem_univ _, la, lb⟩)
    have h6 : q e 1 = q a 1 := by rcases he with rfl | rfl; exacts [rfl, B.level.symm]
    rw [h6] at e1
    simp only at h5
    nlinarith [mul_pos t0 (sub_pos.2 hbl)]
  have hLeg := legal i ha hb (sees a (Or.inl rfl)) (sees b (Or.inr rfl))
  have seesM : ∀ j, j ≠ a → j ≠ b → j ≠ i → SeesOpaque q i j := fun j ja jb ji =>
    H.sees_arc hq ji.symm (H.arc ha hb (hU i ha hb)) (H.arc ja jb (hU j ja jb))
  have hmem := fun j (ja : j ≠ a) (jb : j ≠ b) (ji : j ≠ i) =>
    inner_mem (col := col) B ji (seesM j ja jb ji) (hU j ja jb)
  have hme : (chart (viewAt (q a) (q b) (q i) (globalView col q i))).me = Program.unit (q a) (q b) (q i) := by
    show bend _ (Program.unit (q a) (q b) (q i)) = _
    unfold bend; exact ite_eq_right fun h => hU i ha hb ((unit_onC B.lt).1 h.1)
  have hcol : ∀ c ∈ (chart (viewAt (q a) (q b) (q i) (globalView col q i))).seen.image Prod.snd, ∃ j, col j = c := by
    intro c hc
    obtain ⟨_, h5, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨_, h6, rfl⟩ := Finset.mem_image.1 h5
    obtain ⟨_, h7, rfl⟩ := Finset.mem_image.1 h6
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h7
    exact ⟨j, rfl⟩
  have hkm := ThreeDistinct.k_le (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
  have hkc : (chart (viewAt (q a) (q b) (q i) (globalView col q i))).k =
    ((chart (viewAt (q a) (q b) (q i) (globalView col q i))).seen.image Prod.snd).card := rfl
  unfold LegalAt at hLeg
  set E := chart (viewAt (q a) (q b) (q i) (globalView col q i))
  -- the distances of the others
  have other : ∀ j, j ≠ a → j ≠ b → j ≠ i → 1 ≤ E.rank (col j) ∧ E.rank (col j) < E.k ∧
      offMid (q a) (q b) (q j) = ((E.rank (col j) : ℝ) / E.k * radius (q a) (q b)) ^ 2 := fun j ja jb ji => by
    have h5 := hmem j ja jb ji
    have h6 := hLeg.1.2.2.2 _ h5
    have h7 : (Program.unit (q a) (q b) (q j), col j) ∈ E.seen :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h5).1).1).1
    exact ⟨(rank_bounds h7).1, h6.1, off_unit B.lt h6.2⟩
  -- its own distance
  have own : ∃ r : ℕ, 1 ≤ r ∧ r < E.k ∧ offMid (q a) (q b) (q i) = ((r : ℝ) / E.k * radius (q a) (q b)) ^ 2 := by
    have hn : ¬ OnC E.me := by rw [hme]; exact fun h => hU i ha hb ((unit_onC B.lt).1 h)
    rcases hLeg.2.1 with h5 | h5 | ⟨-, r, h5, h6, h7⟩
    · exact absurd h5.1 hn
    · exact absurd h5.1 hn
    · rw [hme] at h7; exact ⟨r, h5, h6, off_unit B.lt h7⟩
  have hk0 : 0 < E.k := by obtain ⟨r, -, h5, -⟩ := own; omega
  have hkR : (0 : ℝ) < E.k := by exact_mod_cast hk0
  have any : ∀ j, j ≠ a → j ≠ b → ∃ r : ℕ, r < E.k ∧
      offMid (q a) (q b) (q j) = ((r : ℝ) / E.k * radius (q a) (q b)) ^ 2 := fun j ja jb => by
    by_cases ji : j = i
    · obtain ⟨r, -, h5, h6⟩ := own; exact ⟨r, h5, by rw [ji]; exact h6⟩
    · obtain ⟨-, h5, h6⟩ := other j ja jb ji; exact ⟨_, h5, h6⟩
  rcases hO with h5 | h5 | ⟨x, e, ea', eb', h5, h6⟩
  · exact hD h5
  · -- two robots of one colour
    have pair : ∀ x y, x ≠ y → col y = col x → col x ≠ col a → x ≠ i → y ≠ i → False := fun x y hxy hcx hxa xi yi => by
      have xa : x ≠ a := fun e => hxa (by rw [e])
      have xb : x ≠ b := fun e => hxa (by rw [e, hc])
      have ya : y ≠ a := fun e => hxa (by rw [← hcx, e])
      have yb : y ≠ b := fun e => hxa (by rw [← hcx, e, hc])
      refine h5 x y xa xb ya yb hxy ?_
      rw [(other x xa xb xi).2.2, (other y ya yb yi).2.2, hcx]
    obtain ⟨x, hx⟩ : ∃ x, col x ≠ col a := by
      by_contra h
      push Not at h
      obtain ⟨u, v, huv⟩ := h2
      exact huv ((h u).trans (h v).symm)
    obtain ⟨y, hyx, hy⟩ := htw x
    -- so the observer has a colour different from that of the ends, and its twin is the only other robot of it
    have key : ∃ w, w ≠ i ∧ col w = col i ∧ col i ≠ col a := by
      by_cases xi : x = i
      · exact ⟨y, by rw [← xi]; exact hyx, by rw [hy, xi], by rw [← xi]; exact hx⟩
      by_cases yi : y = i
      · exact ⟨x, xi, by rw [← hy, yi], by rw [← yi, hy]; exact hx⟩
      · exact absurd (pair x y hyx.symm hy hx xi yi) id
    obtain ⟨w, wi, hw, hia⟩ := key
    have wa : w ≠ a := fun e => hia (by rw [← hw, e])
    have wb : w ≠ b := fun e => hia (by rw [← hw, e, hc])
    have hk2 : E.k ≤ 2 := by
      rw [hkc]
      refine (Finset.card_le_card (t := {col a, col i}) fun c hc' => ?_).trans Finset.card_le_two
      obtain ⟨z, rfl⟩ := hcol c hc'
      by_contra h7
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h7
      obtain ⟨z', h8, h9⟩ := htw z
      exact pair z z' h8.symm h9 h7.1 (fun e => h7.2 (by rw [e])) fun e => h7.2 (by rw [← h9, e])
    obtain ⟨r, r1, r2, r3⟩ := own
    obtain ⟨k1, k2, k3⟩ := other w wa wb wi
    refine h5 w i wa wb ha hb wi ?_
    rw [k3, r3, show E.rank (col w) = r by omega]
  · -- two distances that are too near to each other
    obtain ⟨r, r1, r2⟩ := any e ea' eb'
    obtain ⟨r', r1', r2'⟩ : ∃ r' : ℕ, r' ≤ E.k ∧
        offMid (q a) (q b) (q x) = ((r' : ℝ) / E.k * radius (q a) (q b)) ^ 2 := by
      have top : OnCirc (q a) (q b) (q x) → ∃ r' : ℕ, r' ≤ E.k ∧
          offMid (q a) (q b) (q x) = ((r' : ℝ) / E.k * radius (q a) (q b)) ^ 2 := fun h =>
        ⟨E.k, le_rfl, by rw [div_self hkR.ne', one_mul]; exact h⟩
      by_cases xa : x = a
      · exact top (by rw [xa]; exact (on_ends B).1)
      by_cases xb : x = b
      · exact top (by rw [xb]; exact (on_ends B).2)
      · obtain ⟨r', h7, h8⟩ := any x xa xb; exact ⟨r', h7.le, h8⟩
    have h7 := h6 _ _ (by positivity) (by positivity) r2.symm r2'.symm
    have h8 : r < r' := by
      by_contra h8
      have h9 : (r' : ℝ) ≤ r := by exact_mod_cast not_lt.1 h8
      refine not_le.2 h5 ?_
      rw [r2, r2']
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h9 hkR.le) hR.le) 2
    have h9 : (r : ℝ) + 1 ≤ r' := by exact_mod_cast h8
    have h10 : (E.k : ℝ) ≤ m := by exact_mod_cast hkm
    have h11 : radius (q a) (q b) ≤ E.k * ((r' : ℝ) / E.k * radius (q a) (q b) - (r : ℝ) / E.k * radius (q a) (q b)) := by
      rw [show (E.k : ℝ) * ((r' : ℝ) / E.k * radius (q a) (q b) - (r : ℝ) / E.k * radius (q a) (q b)) =
        (r' - r) * radius (q a) (q b) by field_simp]
      nlinarith
    have h12 : 0 ≤ (r' : ℝ) / E.k * radius (q a) (q b) - (r : ℝ) / E.k * radius (q a) (q b) := by
      rw [← sub_mul, ← sub_div]
      exact mul_nonneg (div_nonneg (by linarith) hkR.le) hR.le
    linarith [mul_le_mul_of_nonneg_right h10 h12]

end NoLast

/-! ## The run -/

section Main

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b L R : Fin n} {o : P} {ρ : ℝ} {χ : Choice}

/-- The two states between the leaving and the next semicircle. -/
def Between5 (m : ℕ) (o : P) (ρ : ℝ) (q : Config n) : Prop :=
  (∃ L R, Fall o ρ q L R ∧ q L 1 ≠ q R 1) ∨ ∃ a b, Hang o ρ q a b ∧ Odd5 m q a b

/-- Not all robots are on the new semicircle. -/
theorem Hang.not_all (H : Hang o ρ q a b) (hC : ¬ Circle q) : ∃ h, h ≠ a ∧ h ≠ b ∧ ¬ OnCirc (q a) (q b) (q h) := by
  by_contra hN
  push Not at hN
  refine hC ⟨a, b, H.diam, fun i => (unit_onC H.base.lt).2 ?_⟩
  by_cases ha : i = a
  · rw [ha]; exact (on_ends H.base).1
  by_cases hb : i = b
  · rw [hb]; exact (on_ends H.base).2
  · exact hN i ha hb

/-- **The two states are kept** by every step from a state that is not on a semicircle. -/
theorem Between5.next (h : Between5 m o ρ p) (hχ : Chooser χ) (hp : Function.Injective p) (hC : ¬ Circle p)
    {σ : Set (Fin n)} {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) (hq : q = step5 χ n m col σ s p) :
    Between5 m o ρ q := by
  have hin : ∀ i, i ∈ σ → q i = destOf (revisedFive χ) col (s i) p i := fun i hi => by rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  rcases h with ⟨L, R, F, hl⟩ | ⟨a, b, H, hO⟩
  · have h1 : ∀ i, q i = p i ∨ Rises p L R i (q i) := fun i => by
      by_cases hi : i ∈ σ
      · rw [hin i hi]; exact F.dest hp hl (hs i) i
      · exact Or.inl (hout i hi)
    by_cases h2 : ∃ i, Rises p L R i (q i)
    swap
    · have e : q = p := funext fun i => (h1 i).resolve_right fun h => h2 ⟨i, h⟩
      rw [e]; exact Or.inl ⟨L, R, F, hl⟩
    obtain ⟨i, ⟨rfl, h3, h4, h5⟩ | ⟨rfl, h3, h4, h5⟩⟩ := h2
    · have h6 : ∀ j, j ≠ i → q j = p j := fun j hj => (h1 j).resolve_right fun h => by
        rcases h with h | h
        · exact hj h.1
        · exact lt_asymm h3 h.2.1
      obtain ⟨H, hU⟩ := F.rise hp h3 h6 h4 h5
      exact Or.inr ⟨i, R, H, Or.inr (Or.inl hU)⟩
    · have h6 : ∀ j, j ≠ i → q j = p j := fun j hj => (h1 j).resolve_right fun h => by
        rcases h with h | h
        · exact lt_asymm h3 h.2.1
        · exact hj h.1
      obtain ⟨H, hU⟩ := F.mirror.rise (q' := fun j => Program.flip (-1) (q j))
        ((Distinct.flip_injective neg_pm).comp hp) (by simp only [flip_snd]; exact h3)
        (fun j hj => by simp only [h6 j hj]) (by simp only [flip_snd]; exact h4)
        (by simp only [flip_fst]; linarith)
      have H' := H.mirror
      simp only [flip_neg] at H'
      refine Or.inr ⟨L, i, H', Or.inr (Or.inl fun x y xa xb ya yb hxy he => hU x y xb xa yb ya hxy ?_)⟩
      rw [offMid_flip H'.base.level, offMid_flip H'.base.level]; exact he
  · have h1 : ∀ i, q i = p i ∨ Lands p a b i (q i) := fun i => by
      by_cases hi : i ∈ σ
      · rw [hin i hi]; exact H.dest hp hχ (H.not_all hC) (hs i) i
      · exact Or.inl (hout i hi)
    exact Or.inr ⟨a, b, H.next h1, hO.next h1⟩

/-- **The state after the round in which an end leaves.** -/
theorem first_between (htw : Twice col) (h2 : TwoColours col) {σ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hp : Function.Injective p) (hq' : Function.Injective q) (hCp : Circle p)
    (hN : ¬ NoHeir3 m p) (hq : q = revStep3 n m col σ s p) (hC : ¬ Circle q) : ∃ o ρ, Between5 m o ρ q := by
  obtain ⟨a, b, hD, hon⟩ := hCp
  obtain ⟨o, ρ, hA, hl, hr, hx⟩ := first_round htw h2 hs hp ⟨hD, hon⟩ hN hq
  obtain ⟨L, R, F⟩ := exists_fall hq' hA hl hr
  refine ⟨o, ρ, ?_⟩
  by_cases h : q L 1 = q R 1
  swap
  · exact Or.inl ⟨L, R, F, h⟩
  obtain ⟨H, hd, hR, hM⟩ := F.level h hC
  refine Or.inr ⟨L, R, H, Or.inr (Or.inr ?_)⟩
  have hle : ∀ i, q i 1 ≤ q R 1 := fun i => by
    by_cases iL : i = L
    · rw [iL, h]
    by_cases iR : i = R
    · rw [iR]
    · exact (F.level_low h iL iR).le
  obtain ⟨x, e, h1, h3⟩ := hx fun i => (hle i).trans_lt hd
  have hex := h1.trans_le (hle x)
  have a1 := (hA x).1
  have a2 := (hA e).1
  have hr0 := radius_pos' F.lt
  have hm : (0 : ℝ) < m := by exact_mod_cast (col L).pos
  refine ⟨x, e, fun h => ?_, fun h => ?_, ?_, fun u v hu hv h4 h5 => ?_⟩
  · rw [h] at hex; linarith
  · rw [h] at hex; exact lt_irrefl _ hex
  · unfold offMid
    rw [hM, h]
    nlinarith [mul_pos (sub_pos.2 hd) (sub_pos.2 h1)]
  · set K := √((q x 0 - q e 0) ^ 2 + (q x 1 - q e 1) ^ 2) with hK
    have hK2 : K ^ 2 = (q x 0 - q e 0) ^ 2 + (q x 1 - q e 1) ^ 2 := Real.sq_sqrt (by positivity)
    have hK0 : 0 ≤ K := Real.sqrt_nonneg _
    have h6 : v ≤ u + K := by
      refine dist_le (x := q e 0 - midX (q L) (q R)) (y := q e 1 - q L 1) (c := q x 0 - q e 0) (d := q x 1 - q e 1)
        hu hK0 h4 ?_ hK2.ge
      rw [h5]; unfold offMid; ring
    have h7 : (m * K) ^ 2 < radius (q L) (q R) ^ 2 := by
      rw [mul_pow, hK2, hR]
      refine h3.trans_le ?_
      have := hle x
      nlinarith
    have h8 : m * K < radius (q L) (q R) := lt_of_pow_lt_pow_left₀ 2 hr0.le h7
    nlinarith

/-- **`Fresh5`** (`ThreeGrid.Fresh3` for `step5 χ`): after an end left, the first configuration on a semicircle or in the
end phase is on a semicircle, with nobody on a heir place and without codes; for every choice `χ` with the properties of
`Chooser`. -/
theorem fresh5 : Fresh5 := by
  intro χ hχ n m col σ p hr h2 t u htu hC hN hO hbt hu
  have hrun : ∀ v, ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ p (v + 1) = step5 χ n m col (σ v) s (p v) := hr.step
  obtain ⟨o, ρ, h0⟩ : ∃ o ρ, Between5 m o ρ (p (t + 1)) := by
    obtain ⟨s, hs, e⟩ := hrun t
    rw [onCircle_step5 χ n m col (σ t) s (p t) (hr.inj t) hC hs] at e
    exact first_between hr.twice h2 hs (hr.inj t) (hr.inj (t + 1)) hC hN e hO
  have key : ∀ v, t + 1 ≤ v → v ≤ u → Between5 m o ρ (p v) := fun v h1 => by
    induction v, h1 using Nat.le_induction with
    | base => exact fun _ => h0
    | succ v h1 ih =>
      intro h3
      obtain ⟨s, hs, e⟩ := hrun v
      exact (ih (by omega)).next hχ (hr.inj v) (hbt v (by omega) (by omega)).1 hs e
  have hdiam : (∃ a b, Diam (p u) a b) := by
    rcases hu with ⟨a, b, hD, -⟩ | ⟨a, b, hD, -⟩ <;> exact ⟨a, b, hD⟩
  rcases key u htu le_rfl with ⟨L, R, F, hl⟩ | ⟨a, b, H, hO'⟩
  · -- the ends are not level: no semicircle and no end phase
    exfalso
    obtain ⟨a, b, hD⟩ := hdiam
    obtain ⟨h3, h4⟩ := TwoGrid.ends_unique (p := p u) (a := L) (b := R)
      ⟨F.lt, fun i iL iR => ⟨F.ext i iL, F.ext' i iR⟩⟩ (TwoGrid.diam_ends hD)
    exact hl (by rw [← h3, ← h4]; exact hD.level)
  have hCu : Circle (p u) := by
    by_contra h3
    exact H.no_last (hr.inj u) hr.twice h2 hO' (H.not_all h3) (hu.resolve_left h3)
  have hon : ∀ i, OnC (unitOf (p u) a b i) := by
    obtain ⟨a', b', hD, hon⟩ := hCu
    obtain ⟨e1, e2⟩ := StageGrid.diam_unique H.diam hD
    rwa [e1, e2] at hon
  have hm : 0 < m := (col a).pos
  -- nobody between the ends is on a target of the protocol
  have free : ∀ j, j ≠ a → j ≠ b → ¬ Target (unitOf (hat m (p u) a b) a b j) := fun j ja jb hT => by
    rw [unit_hat H.diam] at hT
    exact ((H.kind j ja jb).resolve_right fun h => h.2.2 ((unit_onC H.base.lt).1 (hon j))).2
      (rat_of_cp hm H.base.lt hT)
  refine ⟨hCu, (noHeir3_iff hm ⟨H.diam, hon⟩).2 fun j ja jb e he h3 => free j ja jb ?_, fun a' b' hD => ?_⟩
  · rw [h3]; exact target_heir hm he
  · obtain ⟨rfl, rfl⟩ := StageGrid.diam_unique H.diam hD
    intro j ja jb hA
    by_contra h3
    exact free j ja jb (target_codes hm hA.1 (Nat.pos_of_ne_zero h3))

end Main

end

end MobilityMatters.Survey.Separation.Opaque.FiveFresh
