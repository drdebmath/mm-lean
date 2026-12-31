module

public import MobilityMatters.Survey.Separation.Opaque.Stages
public import MobilityMatters.Survey.Separation.Shared.NotStagepropsRevstep

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: `Lemma1`, `Lemma2` and `Lemma3` are false for the revised program

Hub task #6898, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was not
read).  The task asks for proofs of `Stages.Lemma1`, `Stages.Lemma2` and `Stages.Lemma3` for `Stages.revStep`,
the step of the revised program (repairs G1 to G14, R1 to R5, `Opaque/Revised.lean`).  **All three statements
are refuted for this program**, for every constant `c`, with runs of one colour, without two robots at
one point.  The faults are in our revised program.  **Neither the printed Lemmas 1 to 3 nor Theorem 1 of the
paper is refuted**, and the algorithm as printed is not examined here.

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, for the revised program | `not_lemma1_revStep` | `Lemma1 revStep c` is FALSE for every `c`, PROVED, without hypotheses |
| Lemma 2, p. 18, and first half of Lemma 3, p. 19, for the revised program | `not_lemma2_revStep` | `Lemma2 revStep c` is FALSE for every `c`, PROVED, without hypotheses |
| Lemma 3, p. 19, second half, for the revised program | `not_lemma3_revStep` | `Lemma3 revStep c` is FALSE for every `c`, PROVED, without hypotheses |
| nobody ever moves from seven robots that are not triangular | `seven_stuck`, `seven_not_tri` | PROVED; hypothesis of `seven_stuck`: every sign is `1` or `-1` |
| the statements of the stages together | `not_stageProps_of_lemma1` | FALSE for every `c`, PROVED |
| the revised program solves the model, one colour | `revised_program_fails_oneColour` | FALSE, PROVED (a well-formed start) |
| the rule on integer coordinates | `rule_rests`, `stuck_of_rests`, `dest_left`, `dest_right`, `dest_rise`, `dest_half` | PROVED; hypotheses: conditions on integers, decided for each configuration |
| Lemmas 1 to 3, as printed, and for a corrected rule | none | NOT STATED |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY, not refuted |

No survey row is booked.  The refutations do not use `KeepsDistinct` or `Lemma5`, which are false for
other reasons (#6894, #6896).

## Why nobody moves (`seven`)

`0 = (0,0)`, `1 = (7,0)`, `2 = (3,-1)`, `3 = (6,-2)`, `4 = (12,-4)`, `5 = (2,2)`, `6 = (4,4)`.

* Robot `0` holds with robot `1`, because robot `2` hides the lower robots `3` and `4` from it, and robot `5`
  hides robot `6`.  Robot `1` does not hold with robot `0`: it sees robot `4` at `(12,-4)`, so it is not
  an end, and it stays by the non-terminal (second) branch of `Rests`.
* Robot `2` should make way (repair G8, `Hides`).  But robot `3` hides robot `4` from it, and robot `3` is
  inside the disc of `0` and `1`, so robot `2` sees nobody outside.  It sees robot `6`, which is outside
  the triangle, so it does not see a triangular configuration either.
* Robot `3` sees robot `4`, but not robot `0`, so it does not know the disc.
* Robot `4` is the right end, is lower than all others, and is already where Case A sends it.

G8 takes for granted that a robot that hides a lower one from an end sees it.  **Two** robots on the line
between the two ends break this.

## How a run comes to such a state

A short move can end **exactly on the level of the diameter**.  Then an end sees a new partner there, does
not hold, and goes down to the lowest level it sees (Case A).

* `eightC`, triangular: the lowest robot above has a robot vertically below, as far below the diameter
  as it is above.  Half of the way (R1) is the diameter.
* `twelveC`, nobody above: a robot inside does not see the right end, sees robots on both sides of its level,
  and rises by Case B, by a third of the distance to the nearest robot, onto the diameter.

After two and three rounds nobody ever moves again (`eight_stuck`, `twelve_stuck`).

## For a corrected rule (NOT made here, not tested)

Two things are needed: G8 has to work with several robots on the line between the ends, and a short move
should not end on the level of an end in sight.  The second alone leaves `seven`, which is a start.
The starts were found by a scratch search (`ownscratch/lane6/t6898`); the proofs do not depend on it.
-/

namespace MobilityMatters.Survey.Separation.Opaque.StageStart

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.InnerPoint
open MobilityMatters.Survey.Separation.Opaque.Distinct
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages

noncomputable section

/-! ## Configurations with integer coordinates -/

/-- The point with integer coordinates. -/
def pt (z : ℤ × ℤ) : P := !₂[(z.1 : ℝ), (z.2 : ℝ)]
/-- The configuration with integer coordinates. -/
def conf {n : ℕ} (c : Fin n → ℤ × ℤ) : Config n := fun i => pt (c i)

@[simp] theorem pt_zero (z : ℤ × ℤ) : pt z 0 = z.1 := by simp [pt]
@[simp] theorem pt_one (z : ℤ × ℤ) : pt z 1 = z.2 := by simp [pt]

theorem pt_inj {z w : ℤ × ℤ} : pt z = pt w ↔ z = w := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h0 := congrArg (fun q : P => q 0) h
  have h1 := congrArg (fun q : P => q 1) h
  simp only [pt_zero, pt_one] at h0 h1
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

section Integer

variable {n : ℕ}

/-- Robot `l` is strictly between the robots `i` and `j`. -/
def Blk (c : Fin n → ℤ × ℤ) (i j l : Fin n) : Prop :=
  ((c j).1 - (c i).1) * ((c l).2 - (c i).2) = ((c j).2 - (c i).2) * ((c l).1 - (c i).1) ∧
    0 < ((c j).1 - (c i).1) * ((c l).1 - (c i).1) + ((c j).2 - (c i).2) * ((c l).2 - (c i).2) ∧
    ((c j).1 - (c i).1) * ((c l).1 - (c i).1) + ((c j).2 - (c i).2) * ((c l).2 - (c i).2) <
      ((c j).1 - (c i).1) ^ 2 + ((c j).2 - (c i).2) ^ 2
/-- Robot `i` sees robot `j`. -/
def Vis (c : Fin n → ℤ × ℤ) (i j : Fin n) : Prop := j ≠ i ∧ ∀ l, l ≠ i → l ≠ j → ¬ Blk c i j l
/-- The place is in the closed disc with the diameter `a b`. -/
def Disc (a b q : ℤ × ℤ) : Prop :=
  (2 * q.1 - a.1 - b.1) ^ 2 + 4 * (q.2 - a.2) ^ 2 ≤ (b.1 - a.1) ^ 2
/-- The place is in the region of the diameter `a b`. -/
def Reg (a b q : ℤ × ℤ) : Prop :=
  (a.2 < q.2 ∧ 2 * (q.2 - a.2) ≤ |b.1 - a.1| - |2 * q.1 - a.1 - b.1|) ∨ (q.2 < a.2 ∧ Disc a b q)

instance (c : Fin n → ℤ × ℤ) (i j l : Fin n) : Decidable (Blk c i j l) := by unfold Blk; infer_instance
instance (c : Fin n → ℤ × ℤ) (i j : Fin n) : Decidable (Vis c i j) := by unfold Vis; infer_instance
instance (a b q : ℤ × ℤ) : Decidable (Disc a b q) := by unfold Disc; infer_instance
instance (a b q : ℤ × ℤ) : Decidable (Reg a b q) := by unfold Reg; infer_instance

/-- `W` are the robots in sight, `d` the places, `z` the own place. -/
def LeftT (d : Fin n → ℤ × ℤ) (W : Fin n → Prop) (z : ℤ × ℤ) : Prop :=
  ∀ j, W j → z.1 < (d j).1 ∨ ((d j).1 = z.1 ∧ z.2 ≤ (d j).2)
/-- The same on the right. -/
def RightT (d : Fin n → ℤ × ℤ) (W : Fin n → Prop) (z : ℤ × ℤ) : Prop :=
  ∀ j, W j → (d j).1 < z.1 ∨ ((d j).1 = z.1 ∧ z.2 ≤ (d j).2)
/-- `Program.Hold`. -/
def HoldT (d : Fin n → ℤ × ℤ) (W : Fin n → Prop) (z : ℤ × ℤ) : Prop :=
  ∃ b, W b ∧ (d b).2 = z.2 ∧ (d b).1 ≠ z.1 ∧ ∀ q, W q → d q ≠ d b → Reg z (d b) (d q)
/-- `Program.Shaped`. -/
def ShapedT (d : Fin n → ℤ × ℤ) (W : Fin n → Prop) (z a b : ℤ × ℤ) : Prop :=
  a.2 = b.2 ∧ Reg a b z ∧ ∀ q, W q → d q ≠ a → d q ≠ b → Reg a b (d q)
/-- `Program.Inner`. -/
def InnerT (d : Fin n → ℤ × ℤ) (W : Fin n → Prop) (z a b : ℤ × ℤ) : Prop :=
  ((∃ q, W q ∧ (d q).2 = z.2 ∧ (d q).1 < z.1) ∧ ∃ q, W q ∧ (d q).2 = z.2 ∧ z.1 < (d q).1) ∧
    ((∀ q, W q → z.2 ≤ (d q).2) ∨ a.2 = z.2 ∨ b.2 = z.2)
/-- The robot does not hide anybody from `e`: `e` is alone on its level, or not above, or the robot
sees nobody below `e` outside the disc of `e` and its nearest partner `d f` on the side `s`. -/
def Clear (d : Fin n → ℤ × ℤ) (W : Fin n → Prop) (z e : ℤ × ℤ) (s : ℤ) : Prop :=
  (∀ q, W q → (d q).2 = e.2 → (d q).1 = e.1) ∨ e.2 ≤ z.2 ∨
    ∃ f, W f ∧ (d f).2 = e.2 ∧ (d f).1 ≠ e.1 ∧ s * |(d f).1 - e.1| = (d f).1 - e.1 ∧
      (∀ q, W q → (d q).2 = e.2 → (d q).1 ≠ e.1 → |(d f).1 - e.1| ≤ |(d q).1 - e.1|) ∧
      (¬ Disc e (d f) z ∨ ∀ q, W q → (d q).2 < e.2 → Disc e (d f) (d q))
/-- **The robot at `z` stays**, as a condition on integers. -/
def Rests (d : Fin n → ℤ × ℤ) (W : Fin n → Prop) (z : ℤ × ℤ) : Prop :=
  ((LeftT d W z ∨ RightT d W z) ∧ (HoldT d W z ∨
    ((∀ j, W j → z.2 ≤ (d j).2) ∧ (RightT d W z → ∀ j, W j → (d j).2 + (d j).1 ≤ z.2 + z.1) ∧
      (¬ RightT d W z → ∀ j, W j → (d j).2 - (d j).1 ≤ z.2 - z.1)))) ∨
  (¬ LeftT d W z ∧ ¬ RightT d W z ∧ ∃ a, W a ∧ LeftT d W (d a) ∧ ∃ b, W b ∧ RightT d W (d b) ∧
    ¬ ShapedT d W z (d a) (d b) ∧ ¬ InnerT d W z (d a) (d b) ∧ Clear d W z (d a) 1 ∧
      Clear d W z (d b) (-1))

section Dec
variable (d : Fin n → ℤ × ℤ) (W : Fin n → Prop) [DecidablePred W] (z a b : ℤ × ℤ) (s : ℤ)
instance : Decidable (LeftT d W z) := by unfold LeftT; infer_instance
instance : Decidable (RightT d W z) := by unfold RightT; infer_instance
instance : Decidable (HoldT d W z) := by unfold HoldT; infer_instance
instance : Decidable (ShapedT d W z a b) := by unfold ShapedT; infer_instance
instance : Decidable (InnerT d W z a b) := by unfold InnerT; infer_instance
instance : Decidable (Clear d W z a s) := by unfold Clear; infer_instance
instance : Decidable (Rests d W z) := by unfold Rests; infer_instance
end Dec

/-- The mirror image, `s = 1` or `s = -1`. -/
def mir (s : ℤ) (c : Fin n → ℤ × ℤ) : Fin n → ℤ × ℤ := fun i => (s * (c i).1, (c i).2)

/-! ## The integer conditions are those of the rule -/

theorem disc_iff {a b q : ℤ × ℤ} : InDisc (pt a) (pt b) (pt q) ↔ Disc a b q := by
  have e : (((2 * q.1 - a.1 - b.1) ^ 2 + 4 * (q.2 - a.2) ^ 2 : ℤ) : ℝ) ≤ (((b.1 - a.1) ^ 2 : ℤ) : ℝ) ↔
      Disc a b q := by unfold Disc; exact Int.cast_le
  rw [← e]
  unfold InDisc midX radius
  simp only [pt_zero, pt_one]
  rw [div_pow, sq_abs]
  push_cast
  constructor <;> intro h <;> linarith

theorem reg_iff {a b q : ℤ × ℤ} : InRegion (pt a) (pt b) (pt q) ↔ Reg a b q := by
  have e : ((2 * (q.2 - a.2) : ℤ) : ℝ) ≤ ((|b.1 - a.1| - |2 * q.1 - a.1 - b.1| : ℤ) : ℝ) ↔
      2 * (q.2 - a.2) ≤ |b.1 - a.1| - |2 * q.1 - a.1 - b.1| := Int.cast_le
  have h : |(q.1 : ℝ) - (a.1 + b.1) / 2| = |2 * (q.1 : ℝ) - a.1 - b.1| / 2 := by
    rw [show (q.1 : ℝ) - (a.1 + b.1) / 2 = (2 * (q.1 : ℝ) - a.1 - b.1) / 2 by ring, abs_div]
    norm_num
  unfold InRegion Reg
  rw [disc_iff, ← e]
  unfold midX radius
  simp only [pt_zero, pt_one, h, Int.cast_lt]
  push_cast
  refine or_congr (and_congr_right fun _ => ?_) Iff.rfl
  constructor <;> intro h <;> linarith

theorem sees_iff {c : Fin n → ℤ × ℤ} (hc : Function.Injective c) {i j : Fin n} (hij : j ≠ i) :
    SeesOpaque (conf c) i j ↔ Vis c i j := by
  have hne : c i ≠ c j := hc.ne hij.symm
  have hL : 0 < ((c j).1 - (c i).1) ^ 2 + ((c j).2 - (c i).2) ^ 2 := by
    by_contra h
    have h1 : ((c j).1 - (c i).1) ^ 2 = 0 := by nlinarith [sq_nonneg ((c j).1 - (c i).1), sq_nonneg ((c j).2 - (c i).2)]
    have h2 : ((c j).2 - (c i).2) ^ 2 = 0 := by nlinarith [sq_nonneg ((c j).1 - (c i).1), sq_nonneg ((c j).2 - (c i).2)]
    rw [sq_eq_zero_iff] at h1 h2
    exact hne (Prod.ext (by omega) (by omega))
  have hR : (0 : ℝ) < ((c j).1 - (c i).1 : ℝ) ^ 2 + ((c j).2 - (c i).2 : ℝ) ^ 2 := by exact_mod_cast hL
  constructor
  · refine fun h => ⟨hij, fun l h1 h2 hb => ?_⟩
    obtain ⟨e, h3, h4⟩ := hb
    have e' : ((c j).1 - (c i).1 : ℝ) * ((c l).2 - (c i).2) = ((c j).2 - (c i).2) * ((c l).1 - (c i).1) := by
      exact_mod_cast e
    have h3' : (0 : ℝ) < ((c j).1 - (c i).1) * ((c l).1 - (c i).1) + ((c j).2 - (c i).2) * ((c l).2 - (c i).2) := by
      exact_mod_cast h3
    have h4' : ((c j).1 - (c i).1 : ℝ) * ((c l).1 - (c i).1) + ((c j).2 - (c i).2) * ((c l).2 - (c i).2) <
        ((c j).1 - (c i).1) ^ 2 + ((c j).2 - (c i).2) ^ 2 := by exact_mod_cast h4
    set A : ℝ := (c j).1 - (c i).1 with hA
    set B : ℝ := (c j).2 - (c i).2 with hB
    set X : ℝ := (c l).1 - (c i).1 with hX
    set Y : ℝ := (c l).2 - (c i).2 with hY
    have hx : (A * X + B * Y) / (A ^ 2 + B ^ 2) * A = X := by
      rw [div_mul_eq_mul_div, div_eq_iff hR.ne']; linear_combination B * e'
    have hy : (A * X + B * Y) / (A ^ 2 + B ^ 2) * B = Y := by
      rw [div_mul_eq_mul_div, div_eq_iff hR.ne']; linear_combination (-A) * e'
    refine h l h1 h2 ⟨1 - (A * X + B * Y) / (A ^ 2 + B ^ 2), (A * X + B * Y) / (A ^ 2 + B ^ 2), ?_,
      div_pos h3' hR, by ring, ?_⟩
    · rw [sub_pos, div_lt_one hR]; exact h4'
    · refine P_ext ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conf, pt_zero]
        linear_combination hx
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conf, pt_one]
        linear_combination hy
  · refine fun h => sees_of fun l h1 h2 b hb hb1 e0 e1 => h.2 l h1 h2 ?_
    simp only [conf, pt_zero, pt_one] at e0 e1
    have x0 : ((c l).1 - (c i).1 : ℝ) = b * ((c j).1 - (c i).1) := by linarith
    have y0 : ((c l).2 - (c i).2 : ℝ) = b * ((c j).2 - (c i).2) := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have : ((c j).1 - (c i).1 : ℝ) * ((c l).2 - (c i).2) = ((c j).2 - (c i).2) * ((c l).1 - (c i).1) := by
        rw [x0, y0]; ring
      exact_mod_cast this
    · have : (0 : ℝ) < ((c j).1 - (c i).1) * ((c l).1 - (c i).1) + ((c j).2 - (c i).2) * ((c l).2 - (c i).2) := by
        rw [x0, y0]; nlinarith [mul_pos hb hR]
      exact_mod_cast this
    · have : ((c j).1 - (c i).1 : ℝ) * ((c l).1 - (c i).1) + ((c j).2 - (c i).2) * ((c l).2 - (c i).2) <
        ((c j).1 - (c i).1) ^ 2 + ((c j).2 - (c i).2) ^ 2 := by
        rw [x0, y0]; nlinarith [mul_pos (sub_pos.2 hb1) hR]
      exact_mod_cast this

/-- `S` is the set of the places `d j` of the robots `W`. -/
def Shows (S : Finset P) (d : Fin n → ℤ × ℤ) (W : Fin n → Prop) : Prop :=
  ∀ q, q ∈ S ↔ ∃ j, W j ∧ pt (d j) = q

variable {S : Finset P} {d : Fin n → ℤ × ℤ} {W : Fin n → Prop} {z a b : ℤ × ℤ}

theorem Shows.all (H : Shows S d W) {A : P → Prop} : (∀ q ∈ S, A q) ↔ ∀ j, W j → A (pt (d j)) :=
  ⟨fun h j hj => h _ ((H _).2 ⟨j, hj, rfl⟩), fun h q hq => by
    obtain ⟨j, hj, rfl⟩ := (H q).1 hq; exact h j hj⟩
theorem Shows.ex (H : Shows S d W) {A : P → Prop} : (∃ q ∈ S, A q) ↔ ∃ j, W j ∧ A (pt (d j)) :=
  ⟨fun ⟨q, hq, h⟩ => by obtain ⟨j, hj, rfl⟩ := (H q).1 hq; exact ⟨j, hj, h⟩,
    fun ⟨j, hj, h⟩ => ⟨_, (H _).2 ⟨j, hj, rfl⟩, h⟩⟩

theorem leftT_iff (H : Shows S d W) : LeftTerm (pt z) S ↔ LeftT d W z := by
  unfold LeftTerm LeftT; rw [H.all]
  simp only [pt_zero, pt_one, Int.cast_lt, Int.cast_le, Int.cast_inj]
theorem rightT_iff (H : Shows S d W) : RightTerm (pt z) S ↔ RightT d W z := by
  unfold RightTerm RightT; rw [H.all]
  simp only [pt_zero, pt_one, Int.cast_lt, Int.cast_le, Int.cast_inj]
theorem holdT_iff (H : Shows S d W) : Hold (pt z) S ↔ HoldT d W z := by
  unfold Hold HoldT; rw [H.ex]
  simp only [H.all, pt_zero, pt_one, Int.cast_inj, ne_eq, pt_inj, reg_iff]
theorem shapedT_iff (H : Shows S d W) : Shaped (pt a) (pt b) (pt z) S ↔ ShapedT d W z a b := by
  unfold Shaped ShapedT
  simp only [H.all, pt_one, Int.cast_inj, ne_eq, pt_inj, reg_iff]
theorem innerT_iff (H : Shows S d W) : Program.Inner (pt a) (pt b) (pt z) S ↔ InnerT d W z a b := by
  unfold Program.Inner Between InnerT
  simp only [H.all, H.ex, pt_zero, pt_one, Int.cast_inj, Int.cast_lt, Int.cast_le]

theorem leftEnd_pt (H : Shows S d W) {i : Fin n} (hi : W i) (h : LeftT d W (d i)) :
    leftEnd S = pt (d i) :=
  leftEnd_eq ((H _).2 ⟨i, hi, rfl⟩) ((leftT_iff H).2 h)
theorem rightEnd_pt (H : Shows S d W) {i : Fin n} (hi : W i) (h : RightT d W (d i)) :
    rightEnd S = pt (d i) :=
  rightEnd_eq ((H _).2 ⟨i, hi, rfl⟩) ((rightT_iff H).2 h)

theorem lowOf_eq {A : Type} {T : Finset A} {f : A → ℝ} {q : A} (hq : q ∈ T) (h : ∀ r ∈ T, f q ≤ f r) :
    lowOf T f = f q := by
  obtain ⟨r, hr, he⟩ := lowOf_mem ⟨q, hq⟩ f
  exact le_antisymm (lowOf_le hq f) (by rw [← he]; exact h r hr)
theorem highOf_eq {A : Type} {T : Finset A} {f : A → ℝ} {q : A} (hq : q ∈ T) (h : ∀ r ∈ T, f r ≤ f q) :
    highOf T f = f q := by
  unfold highOf
  rw [lowOf_eq (f := fun q => -f q) hq fun r hr => neg_le_neg (h r hr), neg_neg]

theorem not_hides (H : Shows S d W) {e : ℤ × ℤ} {s : ℤ} (h : Clear d W z e s) :
    ¬ Hides (pt e) (partner (s : ℝ) (pt e) S) (pt z) S := by
  classical
  rintro ⟨h1, h2, h3, h4⟩
  rcases h with h | h | ⟨f, hf, hl, hx, hs, hm, h⟩
  · obtain ⟨q, hq⟩ := h1
    simp only [levelOf, Finset.mem_filter] at hq
    obtain ⟨hq, hq1, hq0⟩ := hq
    obtain ⟨j, hj, rfl⟩ := (H q).1 hq
    simp only [pt_zero, pt_one, Int.cast_inj, ne_eq] at hq1 hq0
    exact hq0 (h j hj hq1)
  · simp only [pt_one, Int.cast_lt] at h2; omega
  · have hp : partner (s : ℝ) (pt e) S = pt (d f) := by
      have hmem : pt (d f) ∈ levelOf (pt e) S := by
        simp only [levelOf, Finset.mem_filter, pt_zero, pt_one, Int.cast_inj, ne_eq]
        exact ⟨(H _).2 ⟨f, hf, rfl⟩, hl, hx⟩
      have hlow : lowOf (levelOf (pt e) S) (fun q => |q 0 - pt e 0|) = |((d f).1 : ℝ) - e.1| := by
        rw [lowOf_eq hmem]
        · simp
        · intro r hr
          simp only [levelOf, Finset.mem_filter] at hr
          obtain ⟨hr, hr1, hr0⟩ := hr
          obtain ⟨j, hj, rfl⟩ := (H r).1 hr
          simp only [pt_zero, pt_one, Int.cast_inj, ne_eq] at hr1 hr0 ⊢
          exact_mod_cast hm j hj hr1 hr0
      have hs' : (s : ℝ) * |((d f).1 : ℝ) - e.1| = (d f).1 - e.1 := by exact_mod_cast hs
      unfold partner
      rw [hlow, pt_zero, hs']
      refine P_ext ?_ ?_
      · simp
      · simp [hl]
    rw [hp] at h3 h4
    rcases h with h | h
    · exact h (disc_iff.1 h3)
    · obtain ⟨j, hj, h5, h6⟩ := (H.ex (A := fun q => q 1 < pt e 1 ∧ ¬ InDisc (pt e) (pt (d f)) q)).1 h4
      simp only [pt_one, Int.cast_lt] at h5
      exact h6 (disc_iff.2 (h j hj h5))

variable {m : ℕ} {V : Finset (P × Fin m)}

/-- An end that sees no robot to hold with goes to the lowest level `y` in sight, on the side of the
right end. -/
theorem dest_right (H : Shows (V.image Prod.fst) d W) (hR : RightT d W z) (hh : ¬ HoldT d W z) {y : ℤ}
    (hy : y = z.2 ∨ ∃ j, W j ∧ (d j).2 = y) (hz : y ≤ z.2) (hl : ∀ j, W j → y ≤ (d j).2)
    (hx : ∀ j, W j → (d j).2 + (d j).1 ≤ z.2 + z.1) :
    Revised.rule (pt z) V = pt (z.2 + z.1 - y, y) := by
  classical
  rw [Revised.rule_terminal (Or.inr ((rightT_iff H).2 hR))]
  unfold Program.rule
  simp only
  rw [ite_eq_left (Or.inr ((rightT_iff H).2 hR)), ite_eq_right (mt (holdT_iff H).1 hh),
    ite_eq_left ((rightT_iff H).2 hR)]
  have hb : bottom (insert (pt z) (V.image Prod.fst)) = (y : ℝ) := by
    obtain ⟨q, hq, he⟩ : ∃ q ∈ insert (pt z) (V.image Prod.fst), q 1 = (y : ℝ) := by
      rcases hy with e | ⟨j, hj, e⟩
      · exact ⟨_, Finset.mem_insert_self _ _, by rw [pt_one, e]⟩
      · exact ⟨_, Finset.mem_insert_of_mem ((H _).2 ⟨j, hj, rfl⟩), by rw [pt_one, e]⟩
    unfold bottom
    rw [lowOf_eq hq, he]
    intro r hr
    rw [he]
    rcases Finset.mem_insert.1 hr with rfl | hr
    · rw [pt_one]; exact_mod_cast hz
    · obtain ⟨j, hj, rfl⟩ := (H r).1 hr; rw [pt_one]; exact_mod_cast hl j hj
  have ht : highOf (insert (pt z) (V.image Prod.fst)) (fun q => q 1 + q 0) = (z.2 : ℝ) + z.1 := by
    rw [highOf_eq (Finset.mem_insert_self _ _)]
    · simp
    · intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact le_rfl
      · obtain ⟨j, hj, rfl⟩ := (H r).1 hr
        simp only [pt_zero, pt_one]; exact_mod_cast hx j hj
  unfold dropR
  rw [hb, ht]
  exact P_ext (by simp) (by simp)

/-- The same for the left end. -/
theorem dest_left (H : Shows (V.image Prod.fst) d W) (hL : LeftT d W z) (hR : ¬ RightT d W z)
    (hh : ¬ HoldT d W z) {y : ℤ} (hy : y = z.2 ∨ ∃ j, W j ∧ (d j).2 = y) (hz : y ≤ z.2)
    (hl : ∀ j, W j → y ≤ (d j).2) (hx : ∀ j, W j → (d j).2 - (d j).1 ≤ z.2 - z.1) :
    Revised.rule (pt z) V = pt (y - (z.2 - z.1), y) := by
  classical
  rw [Revised.rule_terminal (Or.inl ((leftT_iff H).2 hL))]
  unfold Program.rule
  simp only
  rw [ite_eq_left (Or.inl ((leftT_iff H).2 hL)), ite_eq_right (mt (holdT_iff H).1 hh),
    ite_eq_right (mt (rightT_iff H).1 hR)]
  have hb : bottom (insert (pt z) (V.image Prod.fst)) = (y : ℝ) := by
    obtain ⟨q, hq, he⟩ : ∃ q ∈ insert (pt z) (V.image Prod.fst), q 1 = (y : ℝ) := by
      rcases hy with e | ⟨j, hj, e⟩
      · exact ⟨_, Finset.mem_insert_self _ _, by rw [pt_one, e]⟩
      · exact ⟨_, Finset.mem_insert_of_mem ((H _).2 ⟨j, hj, rfl⟩), by rw [pt_one, e]⟩
    unfold bottom
    rw [lowOf_eq hq, he]
    intro r hr
    rw [he]
    rcases Finset.mem_insert.1 hr with rfl | hr
    · rw [pt_one]; exact_mod_cast hz
    · obtain ⟨j, hj, rfl⟩ := (H r).1 hr; rw [pt_one]; exact_mod_cast hl j hj
  have ht : highOf (insert (pt z) (V.image Prod.fst)) (fun q => q 1 - q 0) = (z.2 : ℝ) - z.1 := by
    rw [highOf_eq (Finset.mem_insert_self _ _)]
    · simp
    · intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact le_rfl
      · obtain ⟨j, hj, rfl⟩ := (H r).1 hr
        simp only [pt_zero, pt_one]; exact_mod_cast hx j hj
  unfold dropL
  rw [hb, ht]
  exact P_ext (by simp) (by simp)

/-- **The integer condition is right**: a robot with `Rests` stays. -/
theorem rule_rests (H : Shows (V.image Prod.fst) d W) (h : Rests d W z) :
    Revised.rule (pt z) V = pt z := by
  classical
  rcases h with ⟨hT, h⟩ | ⟨hL, hR, a, ha, ha', b, hb, hb', hS, hI, hA, hB⟩
  · by_cases hh : HoldT d W z
    · have hT' : LeftTerm (pt z) (V.image Prod.fst) ∨ RightTerm (pt z) (V.image Prod.fst) :=
        hT.imp (leftT_iff H).2 (rightT_iff H).2
      rw [Revised.rule_terminal hT']
      unfold Program.rule
      simp only
      rw [ite_eq_left hT', ite_eq_left ((holdT_iff H).2 hh)]
    · obtain ⟨h1, h2, h3⟩ := h.resolve_left hh
      by_cases hR : RightT d W z
      · rw [dest_right H hR hh (Or.inl rfl) le_rfl h1 (h2 hR)]
        congr 1; exact Prod.ext (by simp) rfl
      · rw [dest_left H (hT.resolve_right hR) hR hh (Or.inl rfl) le_rfl h1 (h3 hR)]
        congr 1; exact Prod.ext (by simp) rfl
  · have hT : ¬ (LeftTerm (pt z) (V.image Prod.fst) ∨ RightTerm (pt z) (V.image Prod.fst)) := by
      rw [leftT_iff H, rightT_iff H]; tauto
    have h1 := not_hides H hA
    have h2 := not_hides H hB
    push_cast at h1 h2
    unfold Revised.rule
    simp only
    rw [leftEnd_pt H ha ha', rightEnd_pt H hb hb', ite_eq_right hT, ite_eq_right (mt (shapedT_iff H).1 hS),
      ite_eq_right (mt (innerT_iff H).1 hI), ite_eq_right h1, ite_eq_right h2]

/-! ## Steps -/

variable {c : Fin n → ℤ × ℤ} {col : Fin n → Fin m}

theorem flip_conf (s : ℤ) (c : Fin n → ℤ × ℤ) (j : Fin n) :
    flip (s : ℝ) (conf c j) = pt (mir s c j) := by
  refine P_ext ?_ ?_ <;> simp [mir, conf]

theorem shows_local (hc : Function.Injective c) (s : ℤ) (i : Fin n) :
    Shows ((localView col (s : ℝ) (conf c) i).image Prod.fst) (mir s c) (Vis c i) := by
  intro q
  rw [mem_localPos]
  constructor
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, (sees_iff hc h1).1 h2, (flip_conf s c j).symm⟩
  · rintro ⟨j, h, rfl⟩; exact ⟨j, h.1, (sees_iff hc h.1).2 h, flip_conf s c j⟩

/-- **A configuration in which nobody moves**, by integer conditions, for all signs. -/
theorem stuck_of_rests (hc : Function.Injective c) (h1 : ∀ i, Rests (mir 1 c) (Vis c i) (mir 1 c i))
    (h2 : ∀ i, Rests (mir (-1) c) (Vis c i) (mir (-1) c i)) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : stepOf revised col σ s (conf c) = conf c := by
  classical
  funext i
  by_cases hi : i ∈ σ
  · rw [stepOf, ite_eq_left hi]
    have key : ∀ e : ℤ, (e : ℝ) = 1 ∨ (e : ℝ) = -1 → Rests (mir e c) (Vis c i) (mir e c i) →
        destOf revised col (e : ℝ) (conf c) i = conf c i := by
      intro e he h
      show flip (e : ℝ) (Revised.rule (flip (e : ℝ) (conf c i)) (localView col (e : ℝ) (conf c) i)) = _
      rw [flip_conf, rule_rests (shows_local hc e i) h, ← flip_conf, flip_flip he]
    rcases hs i with e | e
    · rw [e]; exact_mod_cast key 1 (by simp) (h1 i)
    · rw [e]; exact_mod_cast key (-1) (by simp) (h2 i)
  · rw [stepOf, ite_eq_right hi]

/-- One robot moves, in the global orientation. -/
theorem step_single (hc : Function.Injective c) {k : Fin n} {w : ℤ × ℤ} {c' : Fin n → ℤ × ℤ}
    (hc' : ∀ i, c' i = if i = k then w else c i)
    (h : ∀ V : Finset (P × Fin m), Shows (V.image Prod.fst) c (Vis c k) → Revised.rule (pt (c k)) V = pt w) :
    conf c' = stepOf revised col {k} (fun _ => 1) (conf c) := by
  classical
  funext i
  by_cases hi : i = k
  · subst hi
    rw [stepOf, ite_eq_left (Set.mem_singleton _)]
    show pt (c' i) = flip 1 (Revised.rule (flip 1 (conf c i)) (localView col 1 (conf c) i))
    have hm : mir 1 c = c := by funext j; simp [mir]
    have := shows_local (col := col) hc 1 i
    rw [hm] at this
    push_cast at this
    rw [flip_id, flip_id, hc', ite_eq_left rfl]
    exact (h _ this).symm
  · rw [stepOf, ite_eq_right (by simpa using hi)]
    show pt (c' i) = pt (c i)
    rw [hc', ite_eq_right hi]

/-- `Revised.turn` on integers. -/
def turnZ (p q r : ℤ × ℤ) : ℤ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
/-- `Revised.circ` on integers. -/
def circZ (p q r z : ℤ × ℤ) : ℤ :=
  turnZ p q r * ((z.1 - p.1) ^ 2 + (z.2 - p.2) ^ 2) - turnZ p q z * ((r.1 - p.1) ^ 2 + (r.2 - p.2) ^ 2) +
    turnZ p r z * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2)

/-- If the first point of `pick` is on no circle, it is taken. -/
theorem pick_first (H : Shows S d W) {f : ℕ → P} {w : ℤ × ℤ} (hf : f 0 = pt w)
    (h : ∀ p, W p → ∀ q, W q → ∀ r, W r → turnZ (d p) (d q) (d r) ≠ 0 → circZ (d p) (d q) (d r) w ≠ 0) :
    pick S f = pt w := by
  classical
  have ht : ∀ p q r : ℤ × ℤ, turn (pt p) (pt q) (pt r) = (turnZ p q r : ℝ) := by
    intro p q r; simp only [turn, turnZ, pt_zero, pt_one]; push_cast; ring
  have h0 : OffCircles S (f 0) := by
    intro p hp q hq r hr h1
    obtain ⟨i, hi, rfl⟩ := (H p).1 hp
    obtain ⟨j, hj, rfl⟩ := (H q).1 hq
    obtain ⟨k, hk, rfl⟩ := (H r).1 hr
    rw [ht] at h1
    have := h i hi j hj k hk (by exact_mod_cast h1)
    have e : circ (pt (d i)) (pt (d j)) (pt (d k)) (pt w) = (circZ (d i) (d j) (d k) w : ℝ) := by
      simp only [circ, circZ, ht, pt_zero, pt_one]; push_cast; ring
    rw [hf, e]
    exact_mod_cast this
  unfold pick least
  split_ifs with hx
  · have h1 : Nat.find hx = 0 := (Nat.find_eq_zero hx).2 h0
    rw [h1, hf]
  · exact hf

/-- **Case B of stage 1** (p. 7, R5): the robot rises to `w`, a third of the distance to the nearest robot
`d e`, which is on its level. -/
theorem dest_rise (H : Shows (V.image Prod.fst) d W) (hL : ¬ LeftT d W z) (hR : ¬ RightT d W z)
    {a b e : Fin n} (ha : W a) (ha' : LeftT d W (d a)) (hb : W b) (hb' : RightT d W (d b))
    (hS : ¬ ShapedT d W z (d a) (d b)) (hI : InnerT d W z (d a) (d b)) (he : W e) (he' : (d e).2 = z.2)
    (hn : ∀ j, W j → ((d e).1 - z.1) ^ 2 ≤ ((d j).1 - z.1) ^ 2 + ((d j).2 - z.2) ^ 2) {w : ℤ × ℤ}
    (hw : w.1 = z.1) (hw' : 3 * (w.2 - z.2) = |(d e).1 - z.1|)
    (ho : ∀ p, W p → ∀ q, W q → ∀ r, W r → turnZ (d p) (d q) (d r) ≠ 0 →
      circZ (d p) (d q) (d r) w ≠ 0) : Revised.rule (pt z) V = pt w := by
  classical
  have hT : ¬ (LeftTerm (pt z) (V.image Prod.fst) ∨ RightTerm (pt z) (V.image Prod.fst)) := by
    rw [leftT_iff H, rightT_iff H]; tauto
  unfold Revised.rule
  simp only
  rw [leftEnd_pt H ha ha', rightEnd_pt H hb hb', ite_eq_right hT, ite_eq_right (mt (shapedT_iff H).1 hS),
    ite_eq_left ((innerT_iff H).2 hI)]
  have hd : ∀ q : ℤ × ℤ, dist (pt q) (pt z) = √(((q.1 : ℝ) - z.1) ^ 2 + ((q.2 : ℝ) - z.2) ^ 2) := by
    intro q
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, pt_zero, pt_one]
  have h1 : near (pt z) (V.image Prod.fst) = |((d e).1 : ℝ) - z.1| := by
    unfold near
    have e1 : dist (pt (d e)) (pt z) = |((d e).1 : ℝ) - z.1| := by
      rw [hd, he', sub_self]
      simp [Real.sqrt_sq_eq_abs]
    rw [lowOf_eq ((H _).2 ⟨e, he, rfl⟩), e1]
    intro r hr
    obtain ⟨j, hj, rfl⟩ := (H r).1 hr
    rw [e1, hd]
    exact Real.abs_le_sqrt (by exact_mod_cast hn j hj)
  have h2 : 3 * ((w.2 : ℝ) - z.2) = |((d e).1 : ℝ) - z.1| := by exact_mod_cast hw'
  unfold rise
  refine pick_first H ?_ ho
  rw [h1, ← h2]
  refine P_ext ?_ ?_
  · simp [hw]
  · simp

/-- **Case C.2 of stage 2** (p. 9, R1, R5): the lowest robot above the diameter has the robot `d u` next
below it on its vertical line, and `d e` is a nearest robot to the side.  It goes to `w`. -/
theorem dest_half (H : Shows (V.image Prod.fst) d W) (hL : ¬ LeftT d W z) (hR : ¬ RightT d W z)
    {a b e u : Fin n} (ha : W a) (ha' : LeftT d W (d a)) (hb : W b) (hb' : RightT d W (d b))
    (hS : ShapedT d W z (d a) (d b)) (hz : (d a).2 < z.2)
    (hlow : ∀ j, W j → ¬ ((d a).2 < (d j).2 ∧ (d j).2 < z.2)) (hu : W u) (hu0 : (d u).1 = z.1)
    (hu1 : (d u).2 < z.2) (hu2 : ∀ j, W j → (d j).1 = z.1 → (d j).2 < z.2 → (d j).2 ≤ (d u).2)
    (he : W e) (he' : (d e).1 ≠ z.1)
    (hn : ∀ j, W j → (d j).1 ≠ z.1 → |(d e).1 - z.1| ≤ |(d j).1 - z.1|)
    (hm : 2 * z.1 ≤ (d a).1 + (d b).1) {w : ℤ × ℤ} (hw : 3 * (w.1 - z.1) = |(d e).1 - z.1|)
    (hw' : 2 * w.2 = z.2 + (d u).2)
    (ho : ∀ p, W p → ∀ q, W q → ∀ r, W r → turnZ (d p) (d q) (d r) ≠ 0 →
      circZ (d p) (d q) (d r) w ≠ 0) : Revised.rule (pt z) V = pt w := by
  classical
  have hT : ¬ (LeftTerm (pt z) (V.image Prod.fst) ∨ RightTerm (pt z) (V.image Prod.fst)) := by
    rw [leftT_iff H, rightT_iff H]; tauto
  have h1 : ¬ ∃ q ∈ V.image Prod.fst, pt (d a) 1 < q 1 ∧ q 1 < pt z 1 := by
    rw [H.ex]
    rintro ⟨j, hj, h⟩
    simp only [pt_one, Int.cast_lt] at h
    exact hlow j hj h
  have h2 : ∃ q ∈ V.image Prod.fst, q 0 = pt z 0 ∧ q 1 < pt z 1 :=
    ⟨_, (H _).2 ⟨u, hu, rfl⟩, by simp only [pt_zero, hu0], by simp only [pt_one]; exact_mod_cast hu1⟩
  unfold Revised.rule
  simp only
  rw [leftEnd_pt H ha ha', rightEnd_pt H hb hb', ite_eq_right hT, ite_eq_left ((shapedT_iff H).2 hS)]
  unfold Revised.shapedDest
  rw [ite_eq_left (by simp only [pt_one]; exact_mod_cast hz), ite_eq_right h1]
  unfold Revised.project
  rw [ite_eq_left h2]
  have h3 : horiz (pt z) (V.image Prod.fst) = |((d e).1 : ℝ) - z.1| := by
    rw [horiz_eq ((H _).2 ⟨e, he, rfl⟩) (by simp only [pt_zero]; exact_mod_cast he')]
    · simp
    · intro r hr hr0
      obtain ⟨j, hj, rfl⟩ := (H r).1 hr
      simp only [pt_zero, ne_eq, Int.cast_inj] at hr0 ⊢
      exact_mod_cast hn j hj hr0
  have h4 : highOf ((V.image Prod.fst).filter fun q => q 0 = pt z 0 ∧ q 1 < pt z 1) (fun q => q 1) =
      ((d u).2 : ℝ) := by
    rw [highOf_eq (q := pt (d u)), pt_one]
    · refine Finset.mem_filter.2 ⟨(H _).2 ⟨u, hu, rfl⟩, ?_⟩
      simp only [pt_zero, pt_one, hu0]; exact ⟨trivial, by exact_mod_cast hu1⟩
    · intro r hr
      obtain ⟨hr, h5, h6⟩ := Finset.mem_filter.1 hr
      obtain ⟨j, hj, rfl⟩ := (H r).1 hr
      simp only [pt_zero, pt_one, Int.cast_inj, Int.cast_lt] at h5 h6 ⊢
      exact_mod_cast hu2 j hj h5 h6
  have h5 : pt z 0 ≤ midX (pt (d a)) (pt (d b)) := by
    unfold midX
    have : (2 * z.1 : ℝ) ≤ (d a).1 + (d b).1 := by exact_mod_cast hm
    simp only [pt_zero]; linarith
  have h6 : 3 * ((w.1 : ℝ) - z.1) = |((d e).1 : ℝ) - z.1| := by exact_mod_cast hw
  have h7 : 2 * (w.2 : ℝ) = z.2 + (d u).2 := by exact_mod_cast hw'
  refine pick_first H ?_ ho
  rw [h3, h4, ← h6, ite_eq_left h5]
  refine P_ext ?_ ?_
  · simp
  · simp; linarith

/-! ## Goals on integers -/

theorem conf_injective (hc : Function.Injective c) : Function.Injective (conf c) :=
  fun _ _ h => hc (pt_inj.1 h)

theorem not_tri (h : ∀ a b, (c a).2 = (c b).2 → (c a).1 < (c b).1 → ∃ i, i ≠ a ∧ i ≠ b ∧
    ¬ Reg (c a) (c b) (c i)) : ¬ Tri (conf c) := by
  rintro ⟨a, b, h1, h2, h3⟩
  simp only [conf, pt_zero, pt_one, Int.cast_inj, Int.cast_lt] at h1 h2
  obtain ⟨i, ha, hb, hi⟩ := h a b h1 h2
  exact hi (reg_iff.1 (h3 i ha hb))

theorem diam_facts {a b : Fin n} (h : Diam (conf c) a b) : (c a).2 = (c b).2 ∧ (c a).1 < (c b).1 ∧
    ∀ i, i ≠ a → i ≠ b → (c i).2 < (c a).2 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [conf, pt_zero, pt_one, Int.cast_inj, Int.cast_lt] at h1 h2 h3
  exact ⟨h1, h2, fun i ha hb => (h3 i ha hb).1⟩

theorem not_under (h : ∀ a b, (c a).2 = (c b).2 → (c a).1 < (c b).1 → ∃ i, i ≠ a ∧ i ≠ b ∧
    ((c a).2 ≤ (c i).2 ∨ ¬ Disc (c a) (c b) (c i))) : ¬ Under (conf c) := by
  rintro ⟨a, b, hd⟩
  obtain ⟨h1, h2, h3⟩ := diam_facts hd
  obtain ⟨i, ha, hb, hi | hi⟩ := h a b h1 h2
  · exact absurd (h3 i ha hb) (not_lt.2 hi)
  · exact hi (disc_iff.1 (hd.below i ha hb).2)

theorem Legal.under {p : Config n} (h : Legal col p) : Under p := by
  obtain ⟨a, b, h, -⟩ := h; exact ⟨a, b, h⟩

end Integer

/-! ## Lemma 1: seven robots that never move -/

/-- One colour for all robots. -/
def one (n : ℕ) : Fin n → Fin 1 := fun _ => 0

/-- **Seven robots**: `0` holds with `1`; `1` sees `4` at `(12, -4)`, so it is not an end and stays
by the non-terminal branch of `Rests`.  `2` hides the lower robots `3` and `4` from `0`, `3` hides
`4` from `2`, and `5` hides `6` from `0`. -/
def sevenC : Fin 7 → ℤ × ℤ := ![(0, 0), (7, 0), (3, -1), (6, -2), (12, -4), (2, 2), (4, 4)]
/-- The configuration. -/
def seven : Config 7 := conf sevenC

theorem sevenC_injective : Function.Injective sevenC := by decide

/-- **Nobody moves**, for every set of active robots and all signs. -/
theorem seven_stuck (σ : Set (Fin 7)) {s : Fin 7 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    stepOf revised (one 7) σ s seven = seven :=
  stuck_of_rests sevenC_injective (by decide +kernel) (by decide +kernel) σ hs

/-- It is not triangular. -/
theorem seven_not_tri : ¬ Tri seven := not_tri (by decide +kernel)

theorem all_ssync (n : ℕ) [NeZero n] : IsSSync (fun _ => Set.univ : RoundSchedule (Fin n)) :=
  ⟨fun _ => ⟨0, trivial⟩, fun _ t => ⟨t, le_rfl, trivial⟩⟩

theorem one_twice (n : ℕ) (hn : 2 ≤ n) : Twice (one n) := by
  intro i
  by_cases h : i = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff], rfl⟩
  · exact ⟨⟨0, by omega⟩, fun e => h e.symm, rfl⟩

/-- Staying is a run of the revised program. -/
theorem seven_run : Run revStep (one 7) (fun _ => Set.univ) fun _ => seven :=
  ⟨one_twice 7 (by decide), all_ssync 7, fun _ => conf_injective sevenC_injective,
    fun _ => ⟨fun _ => 1, fun _ => Or.inl rfl, (seven_stuck _ fun _ => Or.inl rfl).symm⟩⟩

/-- **`Stages.Lemma1` is false for the revised program**, for every constant. -/
theorem not_lemma1_revStep (c : ℕ) : ¬ Lemma1 revStep c := by
  intro h
  obtain ⟨T, hT⟩ := exists_epochsBetween (all_ssync 7).2 (c * 7) 0
  obtain ⟨u, -, -, hu⟩ := h false 7 1 (one 7) _ _ seven_run 0 T (fun e => by cases e) hT
  exact seven_not_tri hu.1

/-- So `Stages.theorem1_of_stages` cannot be used for the revised program, also apart from
`KeepsDistinct` and `Lemma5`. -/
theorem not_stageProps_of_lemma1 (c : ℕ) : ¬ StageProps revStep c :=
  MobilityMatters.Survey.Separation.Shared.not_stageProps_of_field (fun h => h.lemma1) (not_lemma1_revStep c)

/-- The seven robots are on no common circle: three of them are on one line. -/
theorem seven_not_separated : ¬ SemicirclesAt (one 7) seven := by
  rintro ⟨o, rad, up, idx, -, -, hmem⟩
  have hd : ∀ i, (((sevenC i).1 : ℝ) - o 0) ^ 2 + (((sevenC i).2 : ℝ) - o 1) ^ 2 =
      ((idx 0 : ℝ) * rad) ^ 2 := by
    intro i
    have h : dist (seven i) o = (idx 0 : ℝ) * rad := (hmem i).1
    rw [← h, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp only [Real.dist_eq, sq_abs, seven, conf, pt_zero, pt_one]
  have h0 := hd 0
  have h5 := hd 5
  have h6 := hd 6
  simp [sevenC] at h0 h5 h6
  linarith

/-- The seven robots as an instance of the model. -/
def sevenWorld : ColouredWorld := ⟨7, 1, one 7, seven⟩

theorem sevenWorld_wellFormed : sevenWorld.WellFormed :=
  ⟨by decide, conf_injective sevenC_injective,
    show ∀ i, ∃ j, j ≠ i ∧ one 7 j = one 7 i from one_twice 7 (by decide)⟩

/-- The seven robots as a world of the model. -/
def sevenW : model_v_opaque.World := ⟨sevenWorld, sevenWorld_wellFormed⟩

/-- **The revised program does not solve the model with one colour either**: from this well-formed start
nobody ever moves, and it is not separated. -/
theorem revised_program_fails_oneColour : ¬ model_v_opaque.Solves Revised.program sevenW := by
  intro h
  have ha := syncRun_admitted Revised.program sevenWorld (by decide) sevenW.junk
  obtain ⟨s, hs, h0, h1⟩ := run_eq_stepOf revised_equivariant sevenWorld _ _ ha
  obtain ⟨T, hT⟩ : GoalOpaque (one 7) (syncRun Revised.program sevenWorld sevenW.junk).pos := h _ ha
  have hp : ∀ t, (syncRun Revised.program sevenWorld sevenW.junk).pos t = seven := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      exact (h1 t).trans ((congrArg (stepOf revised (one 7) _ (s t)) ih).trans (seven_stuck _ (hs t)))
  have h2 := hT.2
  rw [hp T] at h2
  exact seven_not_separated h2

/-! ## Lemma 2: from a triangular configuration into such a state -/

/-- **Eight robots in a triangular configuration.**  Robot `3` is vertically below robot `2`, as far
below the diameter as robot `2` is above it. -/
def eightC : Fin 8 → ℤ × ℤ :=
  ![(0, 0), (48, 0), (14, 2), (14, -2), (7, -1), (8, -8), (4, 4), (20, 20)]
/-- Robot `2` has gone half of the way to robot `3` and is on the diameter. -/
def eightC1 : Fin 8 → ℤ × ℤ :=
  ![(0, 0), (48, 0), (16, 0), (14, -2), (7, -1), (8, -8), (4, 4), (20, 20)]
/-- Robot `1` has gone down to the lowest level. -/
def eightC2 : Fin 8 → ℤ × ℤ :=
  ![(0, 0), (56, -8), (16, 0), (14, -2), (7, -1), (8, -8), (4, 4), (20, 20)]
/-- The run. -/
def eightRun : ℕ → Config 8
  | 0 => conf eightC
  | 1 => conf eightC1
  | _ + 2 => conf eightC2
/-- The schedule: robot `2`, robot `1`, then all robots in every round. -/
def eightSched : RoundSchedule (Fin 8)
  | 0 => {2}
  | 1 => {1}
  | _ + 2 => Set.univ

theorem eightC_injective : Function.Injective eightC := by decide
theorem eightC1_injective : Function.Injective eightC1 := by decide
theorem eightC2_injective : Function.Injective eightC2 := by decide

theorem eight_step0 : conf eightC1 = stepOf revised (one 8) {2} (fun _ => 1) (conf eightC) :=
  step_single (w := (16, 0)) eightC_injective (by decide) fun V H =>
    dest_half H (a := 0) (b := 1) (u := 3) (e := 7) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem eight_step1 : conf eightC2 = stepOf revised (one 8) {1} (fun _ => 1) (conf eightC1) :=
  step_single (w := (56, -8)) eightC1_injective (by decide) fun V H =>
    dest_right H (y := -8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- **Then nobody moves any more**, for all sets of active robots and all signs. -/
theorem eight_stuck (σ : Set (Fin 8)) {s : Fin 8 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    stepOf revised (one 8) σ s (conf eightC2) = conf eightC2 :=
  stuck_of_rests eightC2_injective (by decide +kernel) (by decide +kernel) σ hs

theorem eight_tri : Tri (conf eightC) := by
  refine ⟨0, 1, by simp [conf, eightC], by simp [conf, eightC], fun i h0 h1 => reg_iff.2 ?_⟩
  revert i; decide +kernel

theorem eight_not_under (t : ℕ) : ¬ Under (eightRun t) := by
  match t with
  | 0 => exact not_under (by decide +kernel)
  | 1 => exact not_under (by decide +kernel)
  | _ + 2 => exact not_under (by decide +kernel)

theorem eight_run : Run revStep (one 8) eightSched eightRun := by
  refine ⟨one_twice 8 (by decide), ⟨fun t => ?_, fun i t => ⟨t + 2, by omega, trivial⟩⟩, fun t => ?_,
    fun t => ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩⟩
  · match t with
    | 0 => exact ⟨2, rfl⟩
    | 1 => exact ⟨1, rfl⟩
    | _ + 2 => exact ⟨0, trivial⟩
  · match t with
    | 0 => exact conf_injective eightC_injective
    | 1 => exact conf_injective eightC1_injective
    | _ + 2 => exact conf_injective eightC2_injective
  · match t with
    | 0 => exact eight_step0
    | 1 => exact eight_step1
    | _ + 2 => exact (eight_stuck _ fun _ => Or.inl rfl).symm

/-- **`Stages.Lemma2` is false for the revised program**, for every constant. -/
theorem not_lemma2_revStep (c : ℕ) : ¬ Lemma2 revStep c := by
  intro h
  obtain ⟨T, hT⟩ := exists_epochsBetween eight_run.ssync.2 (c * 8) 0
  obtain ⟨u, -, -, hu⟩ := h false 8 1 (one 8) _ _ eight_run 0 T ⟨eight_tri, fun e => by cases e⟩ hT
  exact eight_not_under u hu.1

/-! ## Lemma 3: the same with nobody above the diameter -/

/-- **Twelve robots, nobody above the diameter.**  Robot `5` hides the right end from robot `2`, which
sees the robots `3` and `4` on its level. -/
def twelveC : Fin 12 → ℤ × ℤ :=
  ![(24, 24), (216, 24), (90, 18), (72, 18), (198, 18), (153, 21), (192, 0), (108, -60), (150, -30),
    (60, -12), (44, 4), (66, 6)]
/-- Robot `2` has risen to the diameter. -/
def twelveC1 : Fin 12 → ℤ × ℤ :=
  ![(24, 24), (216, 24), (90, 24), (72, 18), (198, 18), (153, 21), (192, 0), (108, -60), (150, -30),
    (60, -12), (44, 4), (66, 6)]
/-- Robot `0` has gone down to the lowest level it sees. -/
def twelveC2 : Fin 12 → ℤ × ℤ :=
  ![(0, 0), (216, 24), (90, 24), (72, 18), (198, 18), (153, 21), (192, 0), (108, -60), (150, -30),
    (60, -12), (44, 4), (66, 6)]
/-- Robot `1` has gone down to the lowest level it sees. -/
def twelveC3 : Fin 12 → ℤ × ℤ :=
  ![(0, 0), (300, -60), (90, 24), (72, 18), (198, 18), (153, 21), (192, 0), (108, -60), (150, -30),
    (60, -12), (44, 4), (66, 6)]
/-- The run. -/
def twelveRun : ℕ → Config 12
  | 0 => conf twelveC
  | 1 => conf twelveC1
  | 2 => conf twelveC2
  | _ + 3 => conf twelveC3
/-- The schedule: the robots `2`, `0`, `1`, then all robots in every round. -/
def twelveSched : RoundSchedule (Fin 12)
  | 0 => {2}
  | 1 => {0}
  | 2 => {1}
  | _ + 3 => Set.univ

theorem twelveC_injective : Function.Injective twelveC := by decide +kernel
theorem twelveC1_injective : Function.Injective twelveC1 := by decide +kernel
theorem twelveC2_injective : Function.Injective twelveC2 := by decide +kernel
theorem twelveC3_injective : Function.Injective twelveC3 := by decide +kernel

theorem twelve_step0 : conf twelveC1 = stepOf revised (one 12) {2} (fun _ => 1) (conf twelveC) :=
  step_single (w := (90, 24)) twelveC_injective (by decide) fun V H =>
    dest_rise H (a := 0) (b := 4) (e := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

theorem twelve_step1 : conf twelveC2 = stepOf revised (one 12) {0} (fun _ => 1) (conf twelveC1) :=
  step_single (w := (0, 0)) twelveC1_injective (by decide) fun V H =>
    dest_left H (y := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem twelve_step2 : conf twelveC3 = stepOf revised (one 12) {1} (fun _ => 1) (conf twelveC2) :=
  step_single (w := (300, -60)) twelveC2_injective (by decide) fun V H =>
    dest_right H (y := -60) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- **Then nobody moves any more**, for all sets of active robots and all signs. -/
theorem twelve_stuck (σ : Set (Fin 12)) {s : Fin 12 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    stepOf revised (one 12) σ s (conf twelveC3) = conf twelveC3 :=
  stuck_of_rests twelveC3_injective (by decide +kernel) (by decide +kernel) σ hs

theorem twelve_under : Under (conf twelveC) := by
  refine ⟨0, 1, by simp [conf, twelveC], by norm_num [conf, twelveC], fun i h0 h1 => ⟨?_, disc_iff.2 ?_⟩⟩
  · simp only [conf, pt_one, Int.cast_lt]; revert i; decide +kernel
  · revert i; decide +kernel

/-- The diameter robots of the start. -/
theorem twelve_diam {a b : Fin 12} (h : Diam (conf twelveC) a b) : a = 0 ∧ b = 1 := by
  have key : ∀ a b : Fin 12, (twelveC a).2 = (twelveC b).2 ∧ (twelveC a).1 < (twelveC b).1 ∧
      (∀ i, i ≠ a → i ≠ b → (twelveC i).2 < (twelveC a).2) → a = 0 ∧ b = 1 := by decide +kernel
  exact key a b (diam_facts h)

/-- A robot strictly inside, in unit coordinates. -/
theorem twelve_inside : ¬ OnC (Program.unit (pt (twelveC 0)) (pt (twelveC 1)) (pt (twelveC 3))) := by
  unfold OnC Program.unit midX radius
  simp only [pt_zero, pt_one, twelveC]
  norm_num

theorem twelve_not_circle : ¬ Circle (conf twelveC) := by
  rintro ⟨a, b, h, hC⟩
  obtain ⟨rfl, rfl⟩ := twelve_diam h
  exact twelve_inside (hC 3)

/-- With one colour no robot inside has a legal view. -/
theorem twelve_not_legal : ¬ Legal (one 12) (conf twelveC) := by
  rintro ⟨a, b, h, -, hL⟩
  obtain ⟨rfl, rfl⟩ := twelve_diam h
  have H := shows_local (col := one 12) twelveC_injective 1 3
  have hm : mir 1 twelveC = twelveC := by funext j; simp [mir]
  rw [hm] at H
  push_cast at H
  have hme : (Revised.viewOf (one 12) 1 (conf twelveC) 3).me =
      Program.unit (pt (twelveC 0)) (pt (twelveC 1)) (pt (twelveC 3)) := by
    show Program.unit (leftEnd ((localView (one 12) 1 (conf twelveC) 3).image Prod.fst))
      (rightEnd ((localView (one 12) 1 (conf twelveC) 3).image Prod.fst)) (flip 1 (conf twelveC 3)) = _
    rw [leftEnd_pt H (i := 0) (by decide +kernel) (by decide +kernel),
      rightEnd_pt H (i := 1) (by decide +kernel) (by decide +kernel), flip_id]
    rfl
  have hk : (Revised.viewOf (one 12) 1 (conf twelveC) 3).k ≤ 1 := by
    unfold View.k
    exact (Finset.card_le_univ _).trans (by simp)
  have hin : ¬ OnC (Revised.viewOf (one 12) 1 (conf twelveC) 3).me := by rw [hme]; exact twelve_inside
  rcases (hL 3 (by decide) (by decide)).1.2.1 with h | h | ⟨-, j, h1, h2, -⟩
  · exact hin h.1
  · exact hin h.1
  · omega

theorem twelve_not_goal (t : ℕ) : ¬ (Circle (twelveRun t) ∨ Legal (one 12) (twelveRun t)) := by
  match t with
  | 0 => exact fun h => h.elim twelve_not_circle twelve_not_legal
  | 1 => exact fun h => not_under (c := twelveC1) (by decide +kernel) (h.elim Circle.under Legal.under)
  | 2 => exact fun h => not_under (c := twelveC2) (by decide +kernel) (h.elim Circle.under Legal.under)
  | _ + 3 => exact fun h => not_under (c := twelveC3) (by decide +kernel) (h.elim Circle.under Legal.under)

theorem twelve_run : Run revStep (one 12) twelveSched twelveRun := by
  refine ⟨one_twice 12 (by decide), ⟨fun t => ?_, fun i t => ⟨t + 3, by omega, trivial⟩⟩, fun t => ?_,
    fun t => ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩⟩
  · match t with
    | 0 => exact ⟨2, rfl⟩
    | 1 => exact ⟨0, rfl⟩
    | 2 => exact ⟨1, rfl⟩
    | _ + 3 => exact ⟨0, trivial⟩
  · match t with
    | 0 => exact conf_injective twelveC_injective
    | 1 => exact conf_injective twelveC1_injective
    | 2 => exact conf_injective twelveC2_injective
    | _ + 3 => exact conf_injective twelveC3_injective
  · match t with
    | 0 => exact twelve_step0
    | 1 => exact twelve_step1
    | 2 => exact twelve_step2
    | _ + 3 => exact (twelve_stuck _ fun _ => Or.inl rfl).symm

/-- **`Stages.Lemma3` is false for the revised program**, for every constant. -/
theorem not_lemma3_revStep (c : ℕ) : ¬ Lemma3 revStep c := by
  intro h
  obtain ⟨T, hT⟩ := exists_epochsBetween twelve_run.ssync.2 (c * 12) 0
  obtain ⟨u, -, -, hu⟩ := h false 12 1 (one 12) _ _ twelve_run 0 T ⟨twelve_under, fun e => by cases e⟩ hT
  exact twelve_not_goal u (hu.imp (fun h => h.1) id)

end

end MobilityMatters.Survey.Separation.Opaque.StageStart
