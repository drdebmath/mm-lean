module

public import MobilityMatters.Survey.Separation.Opaque.Program
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: when do the positions stay distinct?

Hub task #6878, on the repaired Con-SemCirc-Separation (repairs G1 to G14) of
`Survey/Separation/Opaque/Program.lean`, for [Pyati2026Separation], Theorem 1.  Source: arXiv version
2510.22434; stage 1 pp. 6-8, stage 2 pp. 9-10, stages 3 to 5 pp. 10-15.  Meeting during a move is not
part of this file.

**The unrestricted statement is false.**  From distinct places, `absStep` can bring two robots to one
point, already in the first round of an admitted run from a well-formed start (`run_collides`).  This
concerns the repaired program of #6853.  It does not refute the paper's Theorem 1.

| statement | Lean name | status |
|---|---|---|
| distinct places stay distinct, for every configuration | `collision_stage2`, `collision_stage4` | FALSE, counterexamples PROVED |
| the same in an admitted run of the program | `run_collides` | FALSE, counterexample PROVED |
| stages 1 and 2 (pp. 6-10), two robots, whatever the others do | `absStep_ne` | PROVED (CONDITIONAL: one level) |
| stages 1 and 2, all robots | `absStep_injective` | PROVED (CONDITIONAL: no `FarAt`, one level) |
| the same, no three robots in one column | `absStep_injective_of_column` | PROVED (CONDITIONAL: no `FarAt`) |
| the moves `.go` and `.jump` of the stages 3 to 5 (pp. 10-15) | none | NOT STATED |
| Theorem 1, p. 23, "without collision" | none | NOT STATED |

## The restriction

* **No active robot is `FarAt`**: none carries out a move `.go` or `.jump` of the stages 3 to 5.  Robots
  that stay or project in those stages are covered.
* **One level**: two active robots of one column that may step aside (`AsideAt`) see their diameter
  robots at one height (`levelAt`).  This holds if no three robots are in one column.

Hidden robots, mirrored frames and any set of active robots are allowed.  The proof: every such move is
of one of the kinds of `Kind`.  A robot leaves its column by at most a third of the gap to the next
column, and this gap is exact, since the nearest robot on a ray is in sight (`exists_sees`).  A vertical
move passes nobody.  The extreme robots go outwards.

## The counterexamples

* `collision_stage2` (`nine`): one colour, all signs `1`.  Two robots hide the extreme robots from
  robot `1`.  So the robots `0` and `1` of one column see different diameters, and both step aside
  to `(1/6, -3/10)`: the height is half of the way to the diameter **in sight**.
* `collision_stage4` (`four`): two colours, all signs, everybody in sight of the two robots that meet.
  One robot is elected and goes to the code point `0`, while a robot inside projects to it.

Two more, only run in the transcription `port.py` of #6853 and not proved here, are in the notes of
#6878: two leaders that send two robots to the lowest point, and two robots that count different
numbers of colours in stage 3.
-/

namespace MobilityMatters.Survey.Separation.Opaque.Distinct

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program

noncomputable section

open Classical

/-! ## What a robot knows although robots are hidden -/

theorem lowOf_le {A : Type} {S : Finset A} {q : A} (hq : q ∈ S) (f : A → ℝ) :
    lowOf S f ≤ f q := by
  rw [lowOf, dite_eq_left ⟨q, hq⟩]; exact Finset.inf'_le _ hq

theorem le_highOf {A : Type} {S : Finset A} {q : A} (hq : q ∈ S) (f : A → ℝ) :
    f q ≤ highOf S f := by
  have := lowOf_le hq fun q => -f q
  unfold highOf; linarith

/-- `S` is what a robot at `z` sees of the set `A` of the other robots: on the ray to every robot
of `A` there is one in sight, at most as far. -/
structure Sight (z : P) (S : Finset P) (A : Set P) : Prop where
  sub : ∀ q ∈ S, q ∈ A
  ray : ∀ q ∈ A, ∃ q' ∈ S, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ q' 0 - z 0 = t * (q 0 - z 0) ∧
    q' 1 - z 1 = t * (q 1 - z 1)
  own : z ∉ A

/-- The kinds of moves of the stages 1 and 2, for a robot at `z` with the other robots `A`: stay; an
extreme robot goes outwards; a vertical move that passes nobody; a step aside by a third of the
horizontal gap (then `sd`), half of the way to the level `lev`. -/
def Kind (z : P) (A : Set P) (sd : Prop) (lev : ℝ) (q : P) : Prop :=
  q = z ∨
  ((∀ r ∈ A, z 0 < r 0 ∨ (r 0 = z 0 ∧ z 1 ≤ r 1)) ∧ q 0 < z 0) ∨
  ((∀ r ∈ A, r 0 < z 0 ∨ (r 0 = z 0 ∧ z 1 ≤ r 1)) ∧ z 0 < q 0) ∨
  (q 0 = z 0 ∧ ∀ r ∈ A, r 0 = z 0 → (z 1 < r 1 → q 1 < r 1) ∧ (r 1 < z 1 → z 1 ≤ q 1)) ∨
  (sd ∧ (∃ r ∈ A, r 0 < z 0) ∧ (∃ r ∈ A, z 0 < r 0) ∧ q 1 = (z 1 + lev) / 2 ∧
    ∃ h, 0 < h ∧ |q 0 - z 0| = h / 3 ∧ ∀ r ∈ A, r 0 ≠ z 0 → h ≤ |r 0 - z 0|)

/-- In different columns the moves stay in the own third of the gap. -/
theorem kind_ne_of_lt {z w q q' : P} {A B : Set P} {sd sd' : Prop} {l l' : ℝ} (hw : w ∈ A)
    (hz : z ∈ B) (h : Kind z A sd l q) (h' : Kind w B sd' l' q') (hlt : z 0 < w 0) : q ≠ q' := by
  have h1 : q 0 ≤ z 0 + (w 0 - z 0) / 3 := by
    rcases h with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, d, hd, he, hm⟩
    · rw [h]; linarith
    · linarith
    · rcases h w hw with h | ⟨h, -⟩ <;> linarith
    · linarith
    · have h2 := hm w hw hlt.ne'
      rw [abs_of_pos (by linarith)] at h2
      have := le_abs_self (q 0 - z 0)
      linarith
  have h2 : w 0 - (w 0 - z 0) / 3 ≤ q' 0 := by
    rcases h' with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, -, -, d, hd, he, hm⟩
    · rw [h]; linarith
    · rcases h z hz with h | ⟨h, -⟩ <;> linarith
    · linarith
    · linarith
    · have h2 := hm z hz hlt.ne
      rw [abs_sub_comm, abs_of_pos (by linarith)] at h2
      have := neg_abs_le (q' 0 - w 0)
      linarith
  intro h; rw [h] at h1; linarith

/-- In one column: the order is kept, unless both robots step aside from different levels. -/
theorem kind_ne_of_col {z w q q' : P} {A B : Set P} {sd sd' : Prop} {l l' : ℝ} (hw : w ∈ A)
    (hz : z ∈ B) (hAB : ∀ r, r ≠ z → r ∈ B → r ∈ A) (h : Kind z A sd l q) (h' : Kind w B sd' l' q')
    (hl : sd → sd' → l = l') (h0 : w 0 = z 0) (hlt : z 1 < w 1) : q ≠ q' := by
  have h1 : (q 0 = z 0 ∧ q 1 < w 1) ∨ (q 0 < z 0 ∧ ∀ r ∈ A, z 0 ≤ r 0) ∨
      (z 0 < q 0 ∧ ∀ r ∈ A, r 0 ≤ z 0) ∨ (sd ∧ q 1 = (z 1 + l) / 2 ∧ q 0 ≠ z 0) := by
    rcases h with h | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨hs, -, -, h1, d, hd, he, -⟩
    · exact Or.inl ⟨by rw [h], by rw [h]; exact hlt⟩
    · refine Or.inr (Or.inl ⟨h2, fun r hr => ?_⟩)
      rcases h r hr with h | ⟨h, -⟩ <;> linarith
    · refine Or.inr (Or.inr (Or.inl ⟨h2, fun r hr => ?_⟩))
      rcases h r hr with h | ⟨h, -⟩ <;> linarith
    · exact Or.inl ⟨h, (h2 w hw h0).1 hlt⟩
    · refine Or.inr (Or.inr (Or.inr ⟨hs, h1, fun h => ?_⟩))
      rw [h, sub_self, abs_zero] at he; linarith
  have h2 : (q' 0 = z 0 ∧ w 1 ≤ q' 1) ∨ (sd' ∧ (∃ r ∈ B, r 0 < z 0) ∧ (∃ r ∈ B, z 0 < r 0) ∧
      q' 1 = (w 1 + l') / 2 ∧ q' 0 ≠ z 0) := by
    rw [← h0]
    rcases h' with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h2⟩ | ⟨hs, hL, hR, h1, d, hd, he, -⟩
    · exact Or.inl ⟨by rw [h], by rw [h]⟩
    · exfalso; rcases h z hz with h | ⟨-, h⟩ <;> linarith
    · exfalso; rcases h z hz with h | ⟨-, h⟩ <;> linarith
    · exact Or.inl ⟨h, (h2 z hz h0.symm).2 hlt⟩
    · refine Or.inr ⟨hs, hL, hR, h1, fun h => ?_⟩
      rw [h, sub_self, abs_zero] at he; linarith
  rintro rfl
  have key : ∀ r ∈ B, r 0 ≠ z 0 → r ∈ A := fun r hr hne => hAB r (fun h => hne (by rw [h])) hr
  rcases h2 with ⟨a2, b2⟩ | ⟨hs', ⟨r, hr, hr0⟩, ⟨r', hr', hr0'⟩, b2, c2⟩
  · rcases h1 with ⟨-, b⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, -, a⟩
    · linarith
    · linarith
    · linarith
    · exact a a2
  · rcases h1 with ⟨a, -⟩ | ⟨-, a⟩ | ⟨-, a⟩ | ⟨hs, a, -⟩
    · exact c2 a
    · linarith [a r (key r hr hr0.ne)]
    · linarith [a r' (key r' hr' hr0'.ne')]
    · have := hl hs hs'
      linarith

@[simp] theorem flip_zero (s : ℝ) (q : P) : flip s q 0 = s * q 0 := by simp [Program.flip]
@[simp] theorem flip_one (s : ℝ) (q : P) : flip s q 1 = q 1 := by simp [Program.flip]

theorem flip_id (q : P) : flip 1 q = q := P_ext (by simp) (by simp)

/-- The kind of a move does not depend on the direction of the first axis. -/
theorem kind_flip {s : ℝ} (hs : s = 1 ∨ s = -1) {z q : P} {A : Set P} {sd : Prop} {l : ℝ}
    (h : Kind (flip s z) (flip s '' A) sd l q) : Kind z A sd l (flip s q) := by
  rcases hs with rfl | rfl
  · have he : flip 1 = id := funext flip_id
    simpa [he] using h
  · simp only [Kind, Set.forall_mem_image, Set.exists_mem_image, flip_zero, flip_one] at h ⊢
    rcases h with h | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨hs, ⟨r, hr, hr0⟩, ⟨r', hr', hr0'⟩, h1, d, hd, he, hm⟩
    · left; rw [h, flip_flip (Or.inr rfl)]
    · refine Or.inr (Or.inr (Or.inl ⟨fun r hr => ?_, by linarith⟩))
      rcases h hr with h | ⟨h, h3⟩
      · left; linarith
      · right; exact ⟨by linarith, h3⟩
    · refine Or.inr (Or.inl ⟨fun r hr => ?_, by linarith⟩)
      rcases h hr with h | ⟨h, h3⟩
      · left; linarith
      · right; exact ⟨by linarith, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, fun r hr h0 => h2 hr (by linarith)⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, ⟨r', hr', by linarith⟩, ⟨r, hr, by linarith⟩, h1,
        d, hd, ?_, fun r hr h0 => ?_⟩)))
      · rw [← he, ← abs_neg]; congr 1; ring
      · have := hm hr (fun h => h0 (by linarith))
        rw [← abs_neg]; convert this using 2; ring

/-! ## The cases of the rule -/

section Cases

variable {z : P} {S : Finset P} {A : Set P} (H : Sight z S A)
include H

theorem leftTerm_all (h : LeftTerm z S) : ∀ r ∈ A, z 0 < r 0 ∨ (r 0 = z 0 ∧ z 1 ≤ r 1) := by
  intro r hr
  obtain ⟨q, hq, t, ht, -, h0, h1⟩ := H.ray r hr
  rcases h q hq with h | ⟨h, h'⟩
  · left
    have : 0 < t * (r 0 - z 0) := by linarith
    linarith [(mul_pos_iff_of_pos_left ht).1 this]
  · right
    have e : t * (r 0 - z 0) = 0 := by linarith
    have : 0 ≤ t * (r 1 - z 1) := by linarith
    exact ⟨by linarith [(mul_eq_zero.1 e).resolve_left ht.ne'],
      by linarith [(mul_nonneg_iff_of_pos_left ht).1 this]⟩

theorem rightTerm_all (h : RightTerm z S) : ∀ r ∈ A, r 0 < z 0 ∨ (r 0 = z 0 ∧ z 1 ≤ r 1) := by
  intro r hr
  obtain ⟨q, hq, t, ht, -, h0, h1⟩ := H.ray r hr
  rcases h q hq with h | ⟨h, h'⟩
  · left
    have : 0 < t * (z 0 - r 0) := by linarith
    linarith [(mul_pos_iff_of_pos_left ht).1 this]
  · right
    have e : t * (r 0 - z 0) = 0 := by linarith
    have : 0 ≤ t * (r 1 - z 1) := by linarith
    exact ⟨by linarith [(mul_eq_zero.1 e).resolve_left ht.ne'],
      by linarith [(mul_nonneg_iff_of_pos_left ht).1 this]⟩

/-- A robot of the own column hides behind one that is in sight, on the same side. -/
theorem col_ray {r : P} (hr : r ∈ A) (h0 : r 0 = z 0) : ∃ q ∈ S, q 0 = z 0 ∧
    (z 1 < r 1 → z 1 < q 1 ∧ q 1 ≤ r 1) ∧ (r 1 < z 1 → q 1 < z 1) := by
  obtain ⟨q, hq, t, ht, ht1, e0, e1⟩ := H.ray r hr
  refine ⟨q, hq, by rw [h0, sub_self, mul_zero] at e0; linarith, fun h => ?_, fun h => ?_⟩
  · have := mul_pos ht (sub_pos.2 h)
    have := mul_le_mul_of_nonneg_right ht1 (sub_pos.2 h).le
    constructor <;> linarith
  · have := mul_pos ht (sub_pos.2 h)
    linarith

theorem kind_dropL (hL : LeftTerm z S) (sd : Prop) (l : ℝ) :
    Kind z A sd l (dropL (insert z S) (bottom (insert z S))) := by
  have hz := Finset.mem_insert_self z S
  have h1 : bottom (insert z S) ≤ z 1 := lowOf_le hz _
  have h2 := le_highOf hz (fun q : P => q 1 - q 0)
  simp only at h2
  rcases h1.lt_or_eq with h | h
  · exact Or.inr (Or.inl ⟨leftTerm_all H hL, by simp [dropL]; linarith⟩)
  · rcases h2.lt_or_eq with h' | h'
    · exact Or.inr (Or.inl ⟨leftTerm_all H hL, by simp [dropL]; linarith⟩)
    · exact Or.inl (P_ext (by simp [dropL]; linarith) (by simp [dropL]; linarith))

theorem kind_dropR (hR : RightTerm z S) (sd : Prop) (l : ℝ) :
    Kind z A sd l (dropR (insert z S) (bottom (insert z S))) := by
  have hz := Finset.mem_insert_self z S
  have h1 : bottom (insert z S) ≤ z 1 := lowOf_le hz _
  have h2 := le_highOf hz (fun q : P => q 1 + q 0)
  simp only at h2
  rcases h1.lt_or_eq with h | h
  · exact Or.inr (Or.inr (Or.inl ⟨rightTerm_all H hR, by simp [dropR]; linarith⟩))
  · rcases h2.lt_or_eq with h' | h'
    · exact Or.inr (Or.inr (Or.inl ⟨rightTerm_all H hR, by simp [dropR]; linarith⟩))
    · exact Or.inl (P_ext (by simp [dropR]; linarith) (by simp [dropR]; linarith))

omit H in
/-- The place of the diameter robots in sight. -/
theorem ends_mem (hS : S.Nonempty) : (∃ a ∈ S, a 0 = leftEnd S 0) ∧ (∃ b ∈ S, b 0 = rightEnd S 0) ∧
    leftEnd S 0 ≤ rightEnd S 0 := by
  obtain ⟨a, ha, he⟩ := lowOf_mem hS (fun q : P => q 0)
  obtain ⟨b, hb, he'⟩ := lowOf_mem hS (fun q : P => -q 0)
  refine ⟨⟨a, ha, by simp [leftEnd, he]⟩, ⟨b, hb, by simp [rightEnd, highOf, ← he']⟩, ?_⟩
  have := le_highOf ha (fun q : P => q 0)
  simp only [leftEnd, rightEnd]; simp; simp only at he; linarith

omit H in
/-- A robot in the region of `a b` is strictly between them, and not above its projection. -/
theorem region_facts {a b : P} (hab : a 0 ≤ b 0) (h : InRegion a b z) :
    a 0 < z 0 ∧ z 0 < b 0 ∧ a 1 - √(radius a b ^ 2 - (z 0 - midX a b) ^ 2) ≤ z 1 := by
  have hr : radius a b = (b 0 - a 0) / 2 := by rw [radius, abs_of_nonneg (by linarith)]
  have h1 : |z 0 - midX a b| < radius a b := by
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · linarith
    · refine abs_lt_of_sq_lt_sq ?_ (by rw [hr]; linarith)
      unfold InDisc at h'
      nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h)]
  have h2 := abs_lt.1 h1
  refine ⟨?_, ?_, ?_⟩
  · have := h2.1; rw [hr, midX] at this; linarith
  · have := h2.2; rw [hr, midX] at this; linarith
  · rcases h with ⟨h, -⟩ | ⟨h, h'⟩
    · linarith [Real.sqrt_nonneg (radius a b ^ 2 - (z 0 - midX a b) ^ 2)]
    · have : a 1 - z 1 ≤ √(radius a b ^ 2 - (z 0 - midX a b) ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        unfold InDisc at h'; nlinarith
      linarith

theorem kind_project (hS : S.Nonempty) (hz : InRegion (leftEnd S) (rightEnd S) z) :
    Kind z A (∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) (leftEnd S 1)
      (project (leftEnd S) (rightEnd S) z S) := by
  obtain ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩, hab⟩ := ends_mem hS
  obtain ⟨h1, h2, h3⟩ := region_facts hab hz
  unfold project
  by_cases hq : ∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1
  · rw [ite_eq_left hq]
    have hne : (S.filter fun q => q 0 ≠ z 0).Nonempty :=
      ⟨a, Finset.mem_filter.2 ⟨ha, by rw [ea]; exact h1.ne⟩⟩
    have hpos : 0 < horiz z S := by
      obtain ⟨q, hq, he⟩ := lowOf_mem hne (fun q : P => |q 0 - z 0|)
      unfold horiz; rw [← he]
      exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hq).2)
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, ⟨a, H.sub a ha, by rw [ea]; exact h1⟩,
      ⟨b, H.sub b hb, by rw [eb]; exact h2⟩, by simp, horiz z S, hpos, ?_, fun r hr h0 => ?_⟩)))
    · have : ∀ e : ℝ, |e| = 1 → |z 0 + e * (horiz z S / 3) - z 0| = horiz z S / 3 := by
        intro e he
        rw [add_sub_cancel_left, abs_mul, he, one_mul, abs_of_pos (by linarith)]
      split_ifs
      · simpa using this 1 (by simp)
      · simpa using this (-1) (by simp)
    · obtain ⟨q, hq, t, ht, ht1, e0, -⟩ := H.ray r hr
      have hq0 : q 0 ≠ z 0 := by
        intro h; rw [h, sub_self] at e0
        exact h0 (by linarith [(mul_eq_zero.1 e0.symm).resolve_left ht.ne'])
      have h4 : horiz z S ≤ |q 0 - z 0| := lowOf_le (Finset.mem_filter.2 ⟨hq, hq0⟩) _
      rw [e0, abs_mul, abs_of_pos ht] at h4
      nlinarith [abs_nonneg (r 0 - z 0)]
  · rw [ite_eq_right hq]
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, fun r hr h0 => ⟨fun h => ?_, fun h => ?_⟩⟩)))
    · simp; linarith
    · obtain ⟨q, hq', e0, -, h'⟩ := col_ray H hr h0
      exact absurd ⟨q, hq', e0, h' h⟩ hq

theorem kind_near (sd : Prop) (l : ℝ) : Kind z A sd l !₂[z 0, z 1 + near z S / 3] := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, fun r hr h0 => ?_⟩)))
  obtain ⟨q, hq, e0, h1, -⟩ := col_ray H hr h0
  have hn : 0 ≤ near z S := by
    obtain ⟨q, -, he⟩ := lowOf_mem ⟨q, hq⟩ (fun q : P => dist q z)
    unfold near; rw [← he]; exact dist_nonneg
  refine ⟨fun h => ?_, fun _ => by simp; linarith⟩
  have h2 : near z S ≤ dist q z := lowOf_le hq _
  have h3 := h1 h
  have : dist q z = q 1 - z 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, e0, sub_self, abs_zero,
      zero_pow two_ne_zero, zero_add, Real.sqrt_sq (abs_nonneg _), abs_of_pos (by linarith)]
  simp; linarith

theorem kind_expose {e p : P} (hh : Hides e p z S) (sd : Prop) (l : ℝ) :
    Kind z A sd l (expose e p z S) := by
  obtain ⟨-, hlt, hd, -⟩ := hh
  have hw : 0 < radius e p - |z 0 - midX e p| := by
    have : |z 0 - midX e p| < radius e p := by
      refine abs_lt_of_sq_lt_sq ?_ (by unfold radius; positivity)
      unfold InDisc at hd
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt)]
    linarith
  unfold expose
  by_cases hq : ∃ q ∈ S, q 0 = z 0 ∧ z 1 < q 1 ∧ q 1 ≤ e 1
  · rw [ite_eq_left hq]; exact Or.inl rfl
  rw [ite_eq_right hq]
  have above : ∀ r ∈ A, r 0 = z 0 → z 1 < r 1 → ∃ q ∈ S, e 1 < q 1 ∧ q 1 ≤ r 1 := by
    intro r hr h0 h
    obtain ⟨q, hq', e0, h1, -⟩ := col_ray H hr h0
    refine ⟨q, hq', ?_, (h1 h).2⟩
    by_contra h2
    exact hq ⟨q, hq', e0, (h1 h).1, not_lt.1 h2⟩
  by_cases hU : (S.filter fun q => e 1 < q 1).Nonempty
  · rw [ite_eq_left hU]
    have hn : 0 < lowOf (S.filter fun q => e 1 < q 1) (fun q => q 1 - e 1) := by
      obtain ⟨q, hq, he⟩ := lowOf_mem hU (fun q : P => q 1 - e 1)
      rw [← he]; exact sub_pos.2 (Finset.mem_filter.1 hq).2
    have hm := lt_min hw hn
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, fun r hr h0 => ⟨fun h => ?_, fun _ => ?_⟩⟩)))
    · obtain ⟨q, hq', h1, h2⟩ := above r hr h0 h
      have h3 := lowOf_le (show q ∈ S.filter fun q => e 1 < q 1 from Finset.mem_filter.2 ⟨hq', h1⟩)
        (fun q : P => q 1 - e 1)
      have h4 := (min_le_right (radius e p - |z 0 - midX e p|) _).trans h3
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h4 ⊢
      linarith
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
  · rw [ite_eq_right hU]
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, fun r hr h0 => ⟨fun h => ?_, fun _ => ?_⟩⟩)))
    · obtain ⟨q, hq', h1, -⟩ := above r hr h0 h
      exact absurd ⟨q, Finset.mem_filter.2 ⟨hq', h1⟩⟩ hU
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith

end Cases

variable {n m : ℕ}

/-- The observer is no extreme robot and sees the triangular configuration of the two extreme robots
in sight. -/
def InShape (z : P) (V : Finset (P × Fin m)) : Prop :=
  ¬ (LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)) ∧
    Shaped (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z (V.image Prod.fst)

/-- **The robot carries out a move `.go` or `.jump` of the stages 3 to 5.** -/
def Far (z : P) (V : Finset (P × Fin m)) : Prop :=
  InShape z V ∧ ¬ leftEnd (V.image Prod.fst) 1 < z 1 ∧
    (¬ ∃ q ∈ V.image Prod.fst, leftEnd (V.image Prod.fst) 1 < q 1) ∧
    (discView (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V).act ≠ .stay ∧
    (discView (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V).act ≠ .project

/-- The robot sees the triangular configuration and a robot vertically below: only then can it step
aside. -/
def Aside (z : P) (V : Finset (P × Fin m)) : Prop :=
  InShape z V ∧ ∃ q ∈ V.image Prod.fst, q 0 = z 0 ∧ q 1 < z 1

/-- **Every move of the stages 1 and 2 is of one of the kinds.** -/
theorem kind_rule {z : P} {V : Finset (P × Fin m)} {A : Set P} (H : Sight z (V.image Prod.fst) A)
    (hF : ¬ Far z V) : Kind z A (Aside z V) (leftEnd (V.image Prod.fst) 1) (rule z V) := by
  unfold rule
  simp only
  by_cases hT : LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)
  · rw [ite_eq_left hT]
    split_ifs with h1 h2
    · exact Or.inl rfl
    · exact kind_dropR H h2 _ _
    · exact kind_dropL H (hT.resolve_right h2) _ _
  rw [ite_eq_right hT]
  by_cases hs : Shaped (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z (V.image Prod.fst)
  · rw [ite_eq_left hs]
    have hS : (V.image Prod.fst).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hT (Or.inl (by rw [h]; intro q hq; simp at hq))
    have hP : Kind z A (Aside z V) (leftEnd (V.image Prod.fst) 1) (project (leftEnd (V.image Prod.fst))
        (rightEnd (V.image Prod.fst)) z (V.image Prod.fst)) := by
      rcases kind_project H hS hs.2.1 with h | h | h | h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨⟨hT, hs⟩, h⟩, h'⟩)))
    unfold shapedDest
    split_ifs with h1 h2 h3 h4
    · exact Or.inl rfl
    · exact hP
    · exact Or.inl rfl
    · exact hP
    · have h5 : ¬ ((discView (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V).act ≠
          .stay ∧ (discView (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) z V).act ≠
          .project) := fun h => hF ⟨⟨hT, hs⟩, h1, h3, h⟩
      rcases not_and_or.1 h5 with h | h
      · rw [not_not.1 h]; exact Or.inl rfl
      · rw [not_not.1 h]; exact hP
  rw [ite_eq_right hs]
  split_ifs with h1 h2 h3
  · exact kind_near H _ _
  · exact kind_expose H h2 _ _
  · exact kind_expose H h3 _ _
  · exact Or.inl rfl

/-! ## The abstract step -/

/-- The view of robot `i` in its own coordinates, with the sign `s`. -/
def localView (col : Fin n → Fin m) (s : ℝ) (p : Config n) (i : Fin n) : Finset (P × Fin m) :=
  (globalView col p i).image fun o => (flip s o.1, o.2)

theorem mem_localPos {col : Fin n → Fin m} {s : ℝ} {p : Config n} {i : Fin n} {q : P} :
    q ∈ (localView col s p i).image Prod.fst ↔ ∃ j, j ≠ i ∧ SeesOpaque p i j ∧ flip s (p j) = q := by
  simp only [localView, globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨_, ⟨j, ⟨h, h'⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨j, h, h', rfl⟩
  · rintro ⟨j, h, h', rfl⟩; exact ⟨_, ⟨_, ⟨j, ⟨h, h'⟩, rfl⟩, rfl⟩, rfl⟩

/-- **The nearest robot on a ray is in sight.** -/
theorem exists_sees {p : Config n} (hp : Function.Injective p) {i j : Fin n} (hj : j ≠ i) :
    ∃ k, k ≠ i ∧ SeesOpaque p i k ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      p k 0 - p i 0 = t * (p j 0 - p i 0) ∧ p k 1 - p i 1 = t * (p j 1 - p i 1) := by
  let T : Finset (Fin n) := Finset.univ.filter fun k => k ≠ i ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      p k 0 - p i 0 = t * (p j 0 - p i 0) ∧ p k 1 - p i 1 = t * (p j 1 - p i 1)
  have hT : T.Nonempty := ⟨j, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
                                 exact ⟨hj, 1, one_pos, le_rfl, by ring, by ring⟩⟩
  obtain ⟨k, hk, hmin⟩ := T.exists_min_image (fun k => |p k 0 - p i 0| + |p k 1 - p i 1|) hT
  obtain ⟨hki, t, ht, ht1, e0, e1⟩ := (Finset.mem_filter.1 hk).2
  refine ⟨k, hki, ?_, t, ht, ht1, e0, e1⟩
  rintro l hl - ⟨a, b, ha, hb, hab, h⟩
  have h0 := congrArg (fun q : P => q 0) h
  have h1 := congrArg (fun q : P => q 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have ea : a = 1 - b := by linarith
  subst ea
  have d0 : p l 0 - p i 0 = b * (p k 0 - p i 0) := by rw [← h0]; ring
  have d1 : p l 1 - p i 1 = b * (p k 1 - p i 1) := by rw [← h1]; ring
  have hlT : l ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, b * t, mul_pos hb ht,
    by nlinarith, by rw [d0, e0]; ring, by rw [d1, e1]; ring⟩
  have h2 := hmin l hlT
  simp only at h2
  rw [d0, d1, abs_mul, abs_mul, abs_of_pos hb, ← mul_add] at h2
  have hpos : 0 < |p k 0 - p i 0| + |p k 1 - p i 1| := by
    by_contra h3
    have a0 := abs_nonneg (p k 0 - p i 0)
    have a1 := abs_nonneg (p k 1 - p i 1)
    exact hki (hp (P_ext (sub_eq_zero.1 (abs_eq_zero.1 (by linarith)))
      (sub_eq_zero.1 (abs_eq_zero.1 (by linarith)))))
  nlinarith

theorem flip_injective {s : ℝ} (hs : s = 1 ∨ s = -1) : Function.Injective (flip s) := by
  intro x y h; rw [← flip_flip hs x, h, flip_flip hs]

theorem sight_local (col : Fin n → Fin m) {s : ℝ} (hs : s = 1 ∨ s = -1) {p : Config n}
    (hp : Function.Injective p) (i : Fin n) :
    Sight (flip s (p i)) ((localView col s p i).image Prod.fst) (flip s '' {r | ∃ j, j ≠ i ∧ p j = r}) := by
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · obtain ⟨j, hj, -, rfl⟩ := mem_localPos.1 hq
    exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨k, hk, hv, t, ht, ht1, e0, e1⟩ := exists_sees hp hj
    refine ⟨_, mem_localPos.2 ⟨k, hk, hv, rfl⟩, t, ht, ht1, ?_, ?_⟩
    · simp only [flip_zero]; linear_combination s * e0
    · simpa only [flip_one] using e1
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
    exact hj (hp (flip_injective hs h))

/-- Robot `i` is active and carries out `.go` or `.jump`. -/
def FarAt (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n) (i : Fin n) : Prop :=
  i ∈ σ ∧ Far (flip (s i) (p i)) (localView col (s i) p i)
/-- Robot `i` is active, sees the triangular configuration, and a robot vertically below. -/
def AsideAt (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n) (i : Fin n) : Prop :=
  i ∈ σ ∧ Aside (flip (s i) (p i)) (localView col (s i) p i)
/-- The level of the diameter robot robot `i` sees. -/
def levelAt (col : Fin n → Fin m) (s : Fin n → ℝ) (p : Config n) (i : Fin n) : ℝ :=
  leftEnd ((localView col (s i) p i).image Prod.fst) 1

theorem kind_step (col : Fin n → Fin m) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {p : Config n} (hp : Function.Injective p) {i : Fin n}
    (hF : ¬ FarAt col σ s p i) :
    Kind (p i) {r | ∃ j, j ≠ i ∧ p j = r} (AsideAt col σ s p i) (levelAt col s p i)
      (absStep col σ s p i) := by
  by_cases hi : i ∈ σ
  · rw [absStep, ite_eq_left hi]
    have h := kind_flip (hs i) (kind_rule (sight_local col (hs i) hp i) (fun h => hF ⟨hi, h⟩))
    have e : AsideAt col σ s p i ↔ Aside (flip (s i) (p i)) (localView col (s i) p i) :=
      and_iff_right hi
    rw [propext e]; exact h
  · rw [absStep, ite_eq_right hi]; exact Or.inl rfl

/-- **Two robots of the stages 1 and 2 have distinct places after a round**, whatever the others do
and whoever is hidden: neither carries out a move of the stages 3 to 5, and if both may step aside
from one column, they see their diameters on one level. -/
theorem absStep_ne (col : Fin n → Fin m) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {p : Config n} (hp : Function.Injective p) {i j : Fin n}
    (hij : i ≠ j) (hi : ¬ FarAt col σ s p i) (hj : ¬ FarAt col σ s p j)
    (hl : p i 0 = p j 0 → AsideAt col σ s p i → AsideAt col σ s p j →
      levelAt col s p i = levelAt col s p j) :
    absStep col σ s p i ≠ absStep col σ s p j := by
  have ki := kind_step col σ hs hp hi
  have kj := kind_step col σ hs hp hj
  have mi : p j ∈ {r | ∃ k, k ≠ i ∧ p k = r} := ⟨j, hij.symm, rfl⟩
  have mj : p i ∈ {r | ∃ k, k ≠ j ∧ p k = r} := ⟨i, hij, rfl⟩
  rcases lt_trichotomy (p i 0) (p j 0) with h | h | h
  · exact kind_ne_of_lt mi mj ki kj h
  · have key : ∀ (a b : Fin n) (r : P), r ≠ p a → r ∈ {r | ∃ k, k ≠ b ∧ p k = r} →
        r ∈ {r | ∃ k, k ≠ a ∧ p k = r} := by
      rintro a b r hr ⟨k, -, rfl⟩
      exact ⟨k, fun h => hr (by rw [h]), rfl⟩
    rcases lt_trichotomy (p i 1) (p j 1) with h' | h' | h'
    · exact kind_ne_of_col mi mj (key i j) ki kj (hl h) h.symm h'
    · exact absurd (hp (P_ext h h')) hij
    · exact (kind_ne_of_col mj mi (key j i) kj ki (fun a b => (hl h b a).symm) h h').symm
  · exact (kind_ne_of_lt mj mi kj ki h).symm

/-- **The positions stay distinct in the stages 1 and 2**, if no active robot carries out a move of the
stages 3 to 5 and the robots that may step aside from one column see one level. -/
theorem absStep_injective (col : Fin n → Fin m) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {p : Config n} (hp : Function.Injective p)
    (hF : ∀ i, ¬ FarAt col σ s p i)
    (hl : ∀ i j, p i 0 = p j 0 → AsideAt col σ s p i → AsideAt col σ s p j →
      levelAt col s p i = levelAt col s p j) :
    Function.Injective (absStep col σ s p) := by
  intro i j h
  by_contra hij
  exact absStep_ne col σ hs hp hij (hF i) (hF j) (hl i j) h

/-- **The same without a condition on levels**, if no three robots are in one column. -/
theorem absStep_injective_of_column (col : Fin n → Fin m) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {p : Config n} (hp : Function.Injective p)
    (hF : ∀ i, ¬ FarAt col σ s p i)
    (hc : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ (p i 0 = p j 0 ∧ p j 0 = p k 0)) :
    Function.Injective (absStep col σ s p) := by
  have below : ∀ i, AsideAt col σ s p i → ∃ k, p k 0 = p i 0 ∧ p k 1 < p i 1 := by
    rintro i ⟨-, -, q, hq, h0, h1⟩
    obtain ⟨k, -, -, rfl⟩ := mem_localPos.1 hq
    simp only [flip_zero, flip_one] at h0 h1
    refine ⟨k, mul_left_cancel₀ ?_ h0, h1⟩
    rcases hs i with h | h <;> rw [h] <;> norm_num
  refine absStep_injective col σ hs hp hF fun i j h hi hj => ?_
  by_cases hij : i = j
  · rw [hij]
  exfalso
  obtain ⟨k, k0, k1⟩ := below i hi
  obtain ⟨l, l0, l1⟩ := below j hj
  have hki : k ≠ i := fun e => by rw [e] at k1; exact lt_irrefl _ k1
  have hlj : l ≠ j := fun e => by rw [e] at l1; exact lt_irrefl _ l1
  by_cases hkj : k = j
  · by_cases hli : l = i
    · rw [hkj] at k1; rw [hli] at l1; linarith
    · exact hc i j l hij (Ne.symm hlj) (Ne.symm hli) ⟨h, l0.symm⟩
  · exact hc i j k hij (Ne.symm hkj) (Ne.symm hki) ⟨h, by rw [k0, h]⟩

/-! ## The statement without a restriction is false: a round of stage 2 -/

theorem leftEnd_eq {S : Finset P} {a : P} (ha : a ∈ S)
    (h : ∀ q ∈ S, a 0 < q 0 ∨ (q 0 = a 0 ∧ a 1 ≤ q 1)) : leftEnd S = a := by
  have e0 : lowOf S (fun q => q 0) = a 0 := by
    obtain ⟨q, hq, he⟩ := lowOf_mem ⟨a, ha⟩ (fun q : P => q 0)
    have h1 := lowOf_le ha (fun q : P => q 0)
    simp only at he h1
    rcases h q hq with h | ⟨h, -⟩ <;> linarith
  have ha' : a ∈ S.filter fun q => q 0 = a 0 := Finset.mem_filter.2 ⟨ha, rfl⟩
  have e1 : lowOf (S.filter fun q => q 0 = a 0) (fun q => q 1) = a 1 := by
    obtain ⟨q, hq, he⟩ := lowOf_mem ⟨a, ha'⟩ (fun q : P => q 1)
    have h1 := lowOf_le ha' (fun q : P => q 1)
    obtain ⟨hq, h0⟩ := Finset.mem_filter.1 hq
    simp only at he h1
    rcases h q hq with h | ⟨-, h⟩ <;> linarith
  unfold leftEnd
  rw [e0, e1]
  exact P_ext (by simp) (by simp)

theorem rightEnd_eq {S : Finset P} {b : P} (hb : b ∈ S)
    (h : ∀ q ∈ S, q 0 < b 0 ∨ (q 0 = b 0 ∧ b 1 ≤ q 1)) : rightEnd S = b := by
  have e0 : highOf S (fun q => q 0) = b 0 := by
    obtain ⟨q, hq, he⟩ := lowOf_mem ⟨b, hb⟩ (fun q : P => -q 0)
    have h1 := le_highOf hb (fun q : P => q 0)
    have h2 : highOf S (fun q => q 0) = q 0 := by
      show -lowOf S (fun q => -q 0) = q 0
      rw [← he, neg_neg]
    simp only at h1
    rcases h q hq with h | ⟨h, -⟩ <;> linarith
  have hb' : b ∈ S.filter fun q => q 0 = b 0 := Finset.mem_filter.2 ⟨hb, rfl⟩
  have e1 : lowOf (S.filter fun q => q 0 = b 0) (fun q => q 1) = b 1 := by
    obtain ⟨q, hq, he⟩ := lowOf_mem ⟨b, hb'⟩ (fun q : P => q 1)
    have h1 := lowOf_le hb' (fun q : P => q 1)
    obtain ⟨hq, h0⟩ := Finset.mem_filter.1 hq
    simp only at he h1
    rcases h q hq with h | ⟨-, h⟩ <;> linarith
  unfold rightEnd
  rw [e0, e1]
  exact P_ext (by simp) (by simp)

theorem horiz_eq {z q : P} {S : Finset P} (hq : q ∈ S) (h0 : q 0 ≠ z 0)
    (h : ∀ r ∈ S, r 0 ≠ z 0 → |q 0 - z 0| ≤ |r 0 - z 0|) : horiz z S = |q 0 - z 0| := by
  have hm : q ∈ S.filter fun q => q 0 ≠ z 0 := Finset.mem_filter.2 ⟨hq, h0⟩
  refine le_antisymm (lowOf_le hm fun q : P => |q 0 - z 0|) ?_
  obtain ⟨r, hr, he⟩ := lowOf_mem ⟨q, hm⟩ (fun q : P => |q 0 - z 0|)
  unfold horiz; rw [← he]
  exact h r (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr).2

/-- The rule in a view of the triangular shape with the extreme robots `a` and `b`. -/
theorem rule_shaped {z a b : P} {V : Finset (P × Fin m)} (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst)
    (hL : ∀ q ∈ V.image Prod.fst, a 0 < q 0 ∨ (q 0 = a 0 ∧ a 1 ≤ q 1))
    (hR : ∀ q ∈ V.image Prod.fst, q 0 < b 0 ∨ (q 0 = b 0 ∧ b 1 ≤ q 1))
    (haz : a 0 < z 0) (hzb : z 0 < b 0) (hs : Shaped a b z (V.image Prod.fst)) :
    rule z V = shapedDest a b z V (V.image Prod.fst) := by
  have hT : ¬ (LeftTerm z (V.image Prod.fst) ∨ RightTerm z (V.image Prod.fst)) := by
    rintro (h | h)
    · rcases h a ha with h | ⟨h, -⟩ <;> linarith
    · rcases h b hb with h | ⟨h, -⟩ <;> linarith
  unfold rule
  simp only
  rw [ite_eq_right hT, leftEnd_eq ha hL, rightEnd_eq hb hR, ite_eq_left hs]

/-- Robots `0`, `1`, `2` are in one column; `7` and `8` hide the extreme robots `5` and `6` from `1`. -/
def nineX : Fin 9 → ℝ := ![0, 0, 0, -1, 1, -8/5, 8/5, -1/2, 1/2]
/-- The ordinates. -/
def nineY : Fin 9 → ℝ := ![-1/10, -3/5, -9/10, 0, 0, -1/2, -1/2, -91/160, -91/160]
/-- **The start of the collision in stage 2.** -/
def nine : Config 9 := fun i => !₂[nineX i, nineY i]
/-- One colour. -/
def nineCol : Fin 9 → Fin 1 := fun _ => 0

@[simp] theorem nine_zero (i : Fin 9) : nine i 0 = nineX i := by simp [nine]
@[simp] theorem nine_one (i : Fin 9) : nine i 1 = nineY i := by simp [nine]

theorem nine_injective : Function.Injective nine := by
  intro i j h
  have h0 := congrArg (fun q : P => q 0) h
  have h1 := congrArg (fun q : P => q 1) h
  simp only [nine_zero, nine_one] at h0 h1
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; norm_num [nineX] at h0; done)
    | (exfalso; norm_num [nineY] at h1)

/-- Robot `i` sees robot `j` if no other one is between them, in coordinates. -/
theorem sees_of {p : Config n} {i j : Fin n}
    (h : ∀ l, l ≠ i → l ≠ j → ∀ b : ℝ, 0 < b → b < 1 → p i 0 + b * (p j 0 - p i 0) = p l 0 →
      p i 1 + b * (p j 1 - p i 1) = p l 1 → False) : SeesOpaque p i j := by
  rintro l hl hl' ⟨a, b, ha, hb, hab, he⟩
  have h0 := congrArg (fun q : P => q 0) he
  have h1 := congrArg (fun q : P => q 1) he
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have ea : a = 1 - b := by linarith
  subst ea
  exact h l hl hl' b hb (by linarith) (by rw [← h0]; ring) (by rw [← h1]; ring)

theorem nine_sees : SeesOpaque nine 0 5 ∧ SeesOpaque nine 0 6 ∧ SeesOpaque nine 0 1 ∧
    SeesOpaque nine 0 7 ∧ SeesOpaque nine 1 3 ∧ SeesOpaque nine 1 4 ∧ SeesOpaque nine 1 2 ∧
    SeesOpaque nine 1 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine sees_of fun l hl hl' b h0 h1 e0 e1 => ?_
    simp only [nine_zero, nine_one] at e0 e1
    fin_cases l <;> first
      | exact hl rfl
      | exact hl' rfl
      | (norm_num [nineX] at e0; done)
      | (norm_num [nineY] at e1; done)
      | (norm_num [nineX] at e0; linarith)
      | (norm_num [nineY] at e1; linarith)
      | (norm_num [nineX] at e0; norm_num [nineY] at e1; linarith)

/-- Robot `1` does not see the extreme robots. -/
theorem nine_hidden : ¬ SeesOpaque nine 1 5 ∧ ¬ SeesOpaque nine 1 6 := by
  constructor
  · intro h
    refine h 7 (by decide) (by decide) ⟨11/16, 5/16, by norm_num, by norm_num, by norm_num, ?_⟩
    refine P_ext ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nine_zero, nine_one] <;>
      norm_num [nineX, nineY]
  · intro h
    refine h 8 (by decide) (by decide) ⟨11/16, 5/16, by norm_num, by norm_num, by norm_num, ?_⟩
    refine P_ext ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nine_zero, nine_one] <;>
      norm_num [nineX, nineY]

theorem nine_mem {i j : Fin 9} (hj : j ≠ i) (h : SeesOpaque nine i j) :
    nine j ∈ (localView nineCol 1 nine i).image Prod.fst :=
  mem_localPos.2 ⟨j, hj, h, flip_id _⟩

theorem nine_dest_zero : absDest nineCol 1 nine 0 = !₂[1/6, -3/10] := by
  obtain ⟨s5, s6, s1, s7, -⟩ := nine_sees
  have m5 := nine_mem (by decide) s5
  have m6 := nine_mem (by decide) s6
  have m1 := nine_mem (by decide) s1
  have m7 := nine_mem (by decide) s7
  have all : ∀ Q : P → Prop, (∀ j, j ≠ 0 → Q (nine j)) →
      ∀ q ∈ (localView nineCol 1 nine 0).image Prod.fst, Q q := by
    intro Q h q hq
    obtain ⟨j, hj, -, rfl⟩ := mem_localPos.1 hq
    rw [flip_id]; exact h j hj
  show flip 1 (rule (flip 1 (nine 0)) (localView nineCol 1 nine 0)) = _
  rw [flip_id, flip_id, rule_shaped (a := nine 5) (b := nine 6) m5 m6
    (all _ (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | norm_num [nineX, nineY]))
    (all _ (by intro j hj; fin_cases j <;> first | exact absurd rfl hj | norm_num [nineX, nineY]))
    (by norm_num [nineX]) (by norm_num [nineX])
    ⟨by norm_num [nineY], by norm_num [InRegion, InDisc, midX, radius, nineX, nineY],
      all (fun q => q ≠ nine 5 → q ≠ nine 6 → InRegion (nine 5) (nine 6) q) (by
        intro j hj h5 h6
        fin_cases j <;> first | exact absurd rfl hj | exact absurd rfl h5 | exact absurd rfl h6 |
          norm_num [InRegion, InDisc, midX, radius, nineX, nineY, abs_div])⟩]
  have hh : horiz (nine 0) ((localView nineCol 1 nine 0).image Prod.fst) = 1/2 := by
    rw [horiz_eq m7 (by norm_num [nineX]) (all _ (by
      intro j hj
      fin_cases j <;> first | exact absurd rfl hj | norm_num [nineX, abs_div]))]
    norm_num [nineX, abs_div]
  unfold shapedDest
  rw [ite_eq_left (by norm_num [nineY]), ite_eq_right, project, ite_eq_left ⟨_, m1, by norm_num [nineX],
    by norm_num [nineY]⟩, hh]
  · refine P_ext ?_ ?_ <;> norm_num [midX, nineX, nineY]
  · rintro ⟨q, hq, h1, h2⟩
    revert h1 h2
    refine all (fun q => nine 5 1 < q 1 → q 1 < nine 0 1 → False) ?_ q hq
    intro j hj
    fin_cases j <;> first | exact absurd rfl hj | norm_num [nineY]

theorem nine_dest_one : absDest nineCol 1 nine 1 = !₂[1/6, -3/10] := by
  obtain ⟨-, -, -, -, s3, s4, s2, s7⟩ := nine_sees
  have m3 := nine_mem (by decide) s3
  have m4 := nine_mem (by decide) s4
  have m2 := nine_mem (by decide) s2
  have m7 := nine_mem (by decide) s7
  have all : ∀ Q : P → Prop, (∀ j, j ≠ 1 → j ≠ 5 → j ≠ 6 → Q (nine j)) →
      ∀ q ∈ (localView nineCol 1 nine 1).image Prod.fst, Q q := by
    intro Q h q hq
    obtain ⟨j, hj, hv, rfl⟩ := mem_localPos.1 hq
    rw [flip_id]
    exact h j hj (fun e => nine_hidden.1 (e ▸ hv)) (fun e => nine_hidden.2 (e ▸ hv))
  show flip 1 (rule (flip 1 (nine 1)) (localView nineCol 1 nine 1)) = _
  rw [flip_id, flip_id, rule_shaped (a := nine 3) (b := nine 4) m3 m4
    (all _ (by
      intro j hj h5 h6
      fin_cases j <;> first | exact absurd rfl hj | exact absurd rfl h5 | exact absurd rfl h6 |
        norm_num [nineX, nineY]))
    (all _ (by
      intro j hj h5 h6
      fin_cases j <;> first | exact absurd rfl hj | exact absurd rfl h5 | exact absurd rfl h6 |
        norm_num [nineX, nineY]))
    (by norm_num [nineX]) (by norm_num [nineX])
    ⟨by norm_num [nineY], by norm_num [InRegion, InDisc, midX, radius, nineX, nineY],
      all (fun q => q ≠ nine 3 → q ≠ nine 4 → InRegion (nine 3) (nine 4) q) (by
        intro j hj h5 h6 h3 h4
        fin_cases j <;> first | exact absurd rfl hj | exact absurd rfl h5 | exact absurd rfl h6 |
          exact absurd rfl h3 | exact absurd rfl h4 |
          norm_num [InRegion, InDisc, midX, radius, nineX, nineY, abs_div])⟩]
  have hh : horiz (nine 1) ((localView nineCol 1 nine 1).image Prod.fst) = 1/2 := by
    rw [horiz_eq m7 (by norm_num [nineX]) (all _ (by
      intro j hj h5 h6
      fin_cases j <;> first | exact absurd rfl hj | norm_num [nineX, abs_div]))]
    norm_num [nineX, abs_div]
  have hact : (discView (nine 3) (nine 4) (nine 1) (localView nineCol 1 nine 1)).act = .project := by
    unfold DiscView.act
    have hk : (discView (nine 3) (nine 4) (nine 1) (localView nineCol 1 nine 1)).k ≤ 1 :=
      (Finset.card_le_univ _).trans (by simp)
    rw [ite_eq_left hk, ite_eq_right]
    norm_num [OnC, discView, Program.unit, midX, radius, nineX, nineY]
  unfold shapedDest
  rw [ite_eq_right (by norm_num [nineY]), ite_eq_right, hact, perform, project,
    ite_eq_left ⟨_, m2, by norm_num [nineX], by norm_num [nineY]⟩, hh]
  · refine P_ext ?_ ?_ <;> norm_num [midX, nineX, nineY]
  · rintro ⟨q, hq, h1⟩
    revert h1
    refine all (fun q => nine 3 1 < q 1 → False) ?_ q hq
    intro j hj h5 h6
    fin_cases j <;> first | exact absurd rfl hj | norm_num [nineY]

/-- **Counterexample in stage 2**: nine robots of one colour at distinct places, all active, all with
the sign `1`.  The robots `0` and `1` of one column see different diameters, because `7` and `8` hide
the extreme robots from `1`, and both step aside to `(1/6, -3/10)`. -/
theorem collision_stage2 : Function.Injective nine ∧
    ¬ Function.Injective (absStep nineCol Set.univ (fun _ => 1) nine) := by
  refine ⟨nine_injective, fun h => ?_⟩
  have e : absStep nineCol Set.univ (fun _ => 1) nine 0 =
      absStep nineCol Set.univ (fun _ => 1) nine 1 := by
    rw [absStep, ite_eq_left (Set.mem_univ _), absStep, ite_eq_left (Set.mem_univ _),
      nine_dest_zero, nine_dest_one]
  exact absurd (h e) (by decide)

/-! ## The statement without a restriction is false: everybody sees everybody -/

/-- `cos (π / 4)`. -/
def cQ : ℝ := √2 / 2
/-- The angle between the lowest point and the code point `0`, for four robots and two colours. -/
def eps : ℝ := Real.pi / 32 * ((0 : ℕ) + 1) / ((308 : ℕ) + 1)

theorem cQ_bounds : 7 / 10 < cQ ∧ cQ < 71 / 100 ∧ cQ ^ 2 = 1 / 2 := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 2
  unfold cQ
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem eps_bounds : 0 < eps ∧ eps < 1 / 100 := by
  have h := Real.pi_pos
  have h' := Real.pi_le_four
  constructor
  · unfold eps; positivity
  · unfold eps; push_cast; linarith

theorem sinEps_bounds : 0 < Real.sin eps ∧ Real.sin eps < 1 / 100 := by
  obtain ⟨h0, h1⟩ := eps_bounds
  have := Real.two_le_pi
  exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith), (Real.sin_lt h0).trans h1⟩

/-- The abscissas. -/
def fourX : Fin 4 → ℝ := ![-1, 1, cQ, Real.sin eps]
/-- The ordinates. -/
def fourY : Fin 4 → ℝ := ![0, 0, -cQ, -1/4]
/-- **The start of the collision in stage 4**: two diameter robots, a robot on a grid point of the
semicircle, and a robot inside, above the code point `0`. -/
def four : Config 4 := fun i => !₂[fourX i, fourY i]
/-- Two colours, each on two robots. -/
def fourCol : Fin 4 → Fin 2 := ![0, 1, 0, 1]

@[simp] theorem four_zero (i : Fin 4) : four i 0 = fourX i := by simp [four]
@[simp] theorem four_one (i : Fin 4) : four i 1 = fourY i := by simp [four]

theorem four_injective : Function.Injective four := by
  obtain ⟨c0, c1, -⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinEps_bounds
  intro i j h
  have h0 := congrArg (fun q : P => q 0) h
  simp only [four_zero] at h0
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [fourX] at h0; linarith)

theorem four_sees : ∀ i j : Fin 4, 2 ≤ i → j ≠ i → SeesOpaque four i j := by
  obtain ⟨c0, c1, -⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinEps_bounds
  intro i j hi hj
  refine sees_of fun l hl hl' b h0 h1 a0 a1 => ?_
  simp only [four_zero, four_one] at a0 a1
  fin_cases i <;> first | exact absurd hi (by decide) | skip
  all_goals fin_cases j <;> first | exact hj rfl | skip
  all_goals fin_cases l <;> first | exact hl rfl | exact hl' rfl | skip
  all_goals simp [fourX, fourY] at a0 a1
  all_goals nlinarith

theorem four_mem {s : ℝ} {i j : Fin 4} (hi : 2 ≤ i) (hj : j ≠ i) :
    flip s (four j) ∈ (localView fourCol s four i).image Prod.fst :=
  mem_localPos.2 ⟨j, hj, four_sees i j hi hj, rfl⟩

/-- The left end of the diameter. -/
def eL : P := !₂[-1, 0]
/-- The right end of the diameter. -/
def eR : P := !₂[1, 0]

theorem midX_e : midX eL eR = 0 := by simp [midX, eL, eR]
theorem radius_e : radius eL eR = 1 := by norm_num [radius, eL, eR]
theorem unit_e (q : P) : Program.unit eL eR q = (q 0, q 1) := by
  simp [Program.unit, midX_e, radius_e]; simp [eL]

/-- The coloured places in the view of robot `i`, in unit coordinates. -/
theorem four_seen {s : ℝ} {i : Fin 4} (hi : 2 ≤ i) (z : P) :
    (discView eL eR z (localView fourCol s four i)).seen =
      (Finset.univ.filter fun j => j ≠ i).image fun j => ((s * fourX j, fourY j), fourCol j) := by
  ext o
  simp only [discView, localView, globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, unit_e]
  constructor
  · rintro ⟨_, ⟨_, ⟨j, ⟨hj, -⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨j, hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨_, ⟨j, ⟨hj, four_sees i j hi hj⟩, rfl⟩, rfl⟩, by simp⟩

/-- In the view of robot `i ≥ 2` the shape is there, for both signs. -/
theorem four_rule {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin 4} (hi : 2 ≤ i) :
    rule (flip s (four i)) (localView fourCol s four i) =
      perform eL eR (flip s (four i)) ((localView fourCol s four i).image Prod.fst)
        (discView eL eR (flip s (four i)) (localView fourCol s four i)).act := by
  obtain ⟨c0, c1, c2⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinEps_bounds
  have h0i : (0 : Fin 4) ≠ i := by rintro rfl; exact absurd hi (by decide)
  have h1i : (1 : Fin 4) ≠ i := by rintro rfl; exact absurd hi (by decide)
  have m0 := four_mem (s := s) hi h0i
  have m1 := four_mem (s := s) hi h1i
  have hends : (flip s (four 0) = eL ∧ flip s (four 1) = eR) ∨
      (flip s (four 1) = eL ∧ flip s (four 0) = eR) := by
    rcases hs with rfl | rfl
    · left; constructor <;> refine P_ext ?_ ?_ <;> simp [fourX, fourY, eL, eR]
    · right; constructor <;> refine P_ext ?_ ?_ <;> simp [fourX, fourY, eL, eR]
  have hL : eL ∈ (localView fourCol s four i).image Prod.fst := by
    rcases hends with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [← h] <;> assumption
  have hR : eR ∈ (localView fourCol s four i).image Prod.fst := by
    rcases hends with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [← h] <;> assumption
  -- the places of the two other robots
  have low : ∀ j : Fin 4, 2 ≤ j → -1 < flip s (four j) 0 ∧ flip s (four j) 0 < 1 ∧
      flip s (four j) 1 < 0 ∧ InRegion eL eR (flip s (four j)) := by
    intro j hj
    have hy : fourY j < 0 := by
      fin_cases j <;> first | exact absurd hj (by decide) | (simp [fourY]; try linarith)
    have hx : fourX j ^ 2 + fourY j ^ 2 ≤ 1 := by
      fin_cases j <;> first | exact absurd hj (by decide) | (simp [fourX, fourY]; nlinarith)
    have hx1 : fourX j ^ 2 < 1 := by nlinarith
    have hx2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hx1)
    have hss : (s * fourX j) ^ 2 = fourX j ^ 2 := by rcases hs with rfl | rfl <;> ring
    refine ⟨?_, ?_, by simpa using hy, Or.inr ⟨by simpa [eL] using hy, ?_⟩⟩
    · rcases hs with rfl | rfl <;> simp <;> linarith
    · rcases hs with rfl | rfl <;> simp <;> linarith
    · unfold InDisc
      rw [midX_e, radius_e, flip_zero, flip_one, four_zero, four_one, sub_zero, hss]
      simpa [eL] using hx
  have all : ∀ q ∈ (localView fourCol s four i).image Prod.fst, q = eL ∨ q = eR ∨
      (-1 < q 0 ∧ q 0 < 1 ∧ q 1 < 0 ∧ InRegion eL eR q) := by
    intro q hq
    obtain ⟨j, -, -, rfl⟩ := mem_localPos.1 hq
    by_cases hj : 2 ≤ j
    · exact Or.inr (Or.inr (low j hj))
    · have : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 4, ¬ 2 ≤ j → j = 0 ∨ j = 1) j hj
      rcases this with rfl | rfl <;> rcases hends with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  have L0 : eL 0 = -1 := by simp [eL]
  have L1 : eL 1 = 0 := by simp [eL]
  have R0 : eR 0 = 1 := by simp [eR]
  have R1 : eR 1 = 0 := by simp [eR]
  obtain ⟨z0, z1, z2, z3⟩ := low i hi
  rw [rule_shaped hL hR ?_ ?_ (by rw [L0]; exact z0) (by rw [R0]; exact z1) ⟨by rw [L1, R1], z3, ?_⟩]
  · unfold shapedDest
    rw [ite_eq_right (by rw [L1]; exact not_lt.2 z2.le), ite_eq_right]
    rintro ⟨q, hq, h⟩
    rw [L1] at h
    rcases all q hq with rfl | rfl | ⟨-, -, h', -⟩ <;> linarith
  · intro q hq
    rcases all q hq with rfl | rfl | ⟨h, -⟩
    · exact Or.inr ⟨rfl, le_rfl⟩
    · left; rw [L0, R0]; norm_num
    · left; rw [L0]; exact h
  · intro q hq
    rcases all q hq with rfl | rfl | ⟨-, h, -⟩
    · left; rw [L0, R0]; norm_num
    · exact Or.inr ⟨rfl, le_rfl⟩
    · left; rw [R0]; exact h
  · intro q hq h h'
    rcases all q hq with h1 | h1 | h1
    · exact absurd h1 h
    · exact absurd h1 h'
    · exact h1.2.2.2

/-- The view of robot `i` in unit coordinates. -/
def fourView (s : ℝ) (i : Fin 4) : DiscView 2 :=
  ⟨(s * fourX i, fourY i),
    (Finset.univ.filter fun j => j ≠ i).image fun j => ((s * fourX j, fourY j), fourCol j)⟩

theorem fourView_eq (s : ℝ) {i : Fin 4} (hi : 2 ≤ i) :
    discView eL eR (flip s (four i)) (localView fourCol s four i) = fourView s i := by
  have h1 := four_seen (s := s) hi (flip s (four i))
  have h2 : (discView eL eR (flip s (four i)) (localView fourCol s four i)).me =
      (s * fourX i, fourY i) := by
    show Program.unit eL eR _ = _
    rw [unit_e]; simp
  unfold fourView
  rw [← h1, ← h2]

theorem mem_seen {s : ℝ} {i : Fin 4} {o : (ℝ × ℝ) × Fin 2} :
    o ∈ (fourView s i).seen ↔ ∃ j, j ≠ i ∧ ((s * fourX j, fourY j), fourCol j) = o := by
  simp [fourView]

/-- Both colours are in sight. -/
theorem four_k (s : ℝ) {i : Fin 4} (hi : 2 ≤ i) : (fourView s i).k = 2 := by
  have : (fourView s i).seen.image Prod.snd = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro c
    rw [Finset.mem_image]
    have h0i : (0 : Fin 4) ≠ i := by rintro rfl; exact absurd hi (by decide)
    have h1i : (1 : Fin 4) ≠ i := by rintro rfl; exact absurd hi (by decide)
    fin_cases c
    · exact ⟨_, mem_seen.2 ⟨0, h0i, rfl⟩, rfl⟩
    · exact ⟨_, mem_seen.2 ⟨1, h1i, rfl⟩, rfl⟩
  rw [DiscView.k, this]; rfl

/-- The place of a robot in the plane, with its sign, determines the robot. -/
theorem four_place {s : ℝ} (hs : s = 1 ∨ s = -1) {j l : Fin 4}
    (h : (s * fourX j, fourY j) = (s * fourX l, fourY l)) : j = l := by
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  simp only at h0 h1
  refine four_injective (P_ext ?_ ?_)
  · rw [four_zero, four_zero]; rcases hs with rfl | rfl <;> linarith
  · rw [four_one, four_one]; exact h1

theorem four_n {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin 4) : (fourView s i).n = 4 := by
  have : (fourView s i).seen.card = 3 := by
    rw [fourView, Finset.card_image_of_injective]
    · revert i; decide
    · intro j l h
      exact four_place hs (congrArg Prod.fst h)
  rw [DiscView.n, this]

/-- The two diameter robots have different colours, so the view is no final stage. -/
theorem four_not_legit {s : ℝ} (i : Fin 4) :
    ¬ (fourView s i).SameEnds := by
  have hy : ∀ (j : Fin 4) (x : ℝ), (s * fourX j, fourY j) = (x, (0 : ℝ)) → j = 0 ∨ j = 1 := by
    intro j x h
    have h1 := congrArg Prod.snd h
    have c0 := cQ_bounds.1
    simp only at h1
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [fourY] at h1; linarith
    · simp [fourY] at h1
  rintro ⟨c, h, h'⟩
  obtain ⟨j, -, hj⟩ := mem_seen.1 h
  obtain ⟨l, -, hl⟩ := mem_seen.1 h'
  have ej := congrArg Prod.fst hj
  have el := congrArg Prod.fst hl
  have cj : fourCol j = c := congrArg Prod.snd hj
  have cl : fourCol l = c := congrArg Prod.snd hl
  have hjl : j = l := by
    have hc : fourCol j = fourCol l := cj.trans cl.symm
    rcases hy j _ ej with rfl | rfl <;> rcases hy l _ el with rfl | rfl <;>
      first | rfl | exact absurd hc (by decide)
  subst hjl
  have := congrArg Prod.fst (ej.symm.trans el)
  simp only [endL, endR] at this
  norm_num at this

/-- Robot `3`, inside, projects to the semicircle. -/
theorem four_dest_three {s : ℝ} (hs : s = 1 ∨ s = -1) :
    absDest fourCol s four 3 = !₂[Real.sin eps, -Real.cos eps] := by
  obtain ⟨c0, c1, c2⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinEps_bounds
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hC : ¬ OnC (fourView s 3).me := by
    show ¬ ((s * Real.sin eps) ^ 2 + (-1/4 : ℝ) ^ 2 = 1)
    rw [mul_pow, pow_two s, hss]; nlinarith
  have hact : (fourView s 3).act = .project := by
    unfold DiscView.act
    rw [ite_eq_right (by rw [four_k s (by decide)]; norm_num), ite_eq_left hC,
      ite_eq_right fun h => four_not_legit 3 h.1.1.2.1]
  show flip s (rule (flip s (four 3)) (localView fourCol s four 3)) = _
  rw [four_rule hs (by decide), fourView_eq s (by decide), hact, perform, project, ite_eq_right]
  · have hcos : 0 < Real.cos eps := by
      have := eps_bounds
      have := Real.two_le_pi
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hq : √(radius eL eR ^ 2 - (flip s (four 3) 0 - midX eL eR) ^ 2) = Real.cos eps := by
      rw [radius_e, midX_e, flip_zero, four_zero, sub_zero, mul_pow, pow_two s, hss, one_mul, one_pow]
      show √(1 - Real.sin eps ^ 2) = _
      rw [← Real.cos_sq', Real.sqrt_sq hcos.le]
    rw [hq]
    refine P_ext ?_ ?_
    · simp [← mul_assoc, hss, fourX]
    · simp [eL]
  · rintro ⟨q, hq, h0, -⟩
    obtain ⟨j, hj, -, rfl⟩ := mem_localPos.1 hq
    simp only [flip_zero, four_zero] at h0
    have h0 : fourX j = fourX 3 := by rcases hs with rfl | rfl <;> linarith
    fin_cases j <;> first | exact hj rfl | (simp [fourX] at h0; linarith)

/-- Robot `2`, on the semicircle, is elected and goes to the code point `0`. -/
theorem four_dest_two {s : ℝ} (hs : s = 1 ∨ s = -1) :
    absDest fourCol s four 2 = !₂[Real.sin eps, -Real.cos eps] := by
  obtain ⟨c0, c1, c2⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinEps_bounds
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpi := Real.pi_pos
  have hme : (fourView s 2).me = (s * cQ, -cQ) := rfl
  have hC : OnC (fourView s 2).me := by
    show (s * cQ) ^ 2 + (-cQ) ^ 2 = 1
    rw [mul_pow, pow_two s, hss]; linarith
  have hI : (fourView s 2).I = 16 := by rw [DiscView.I, four_n hs, four_k s (by decide)]
  have hG : (fourView s 2).G = 308 := by
    rw [DiscView.G, DiscView.M, hI, four_k s (by decide)]
  have hal : (fourView s 2).alpha = Real.pi / 32 := by
    rw [DiscView.alpha, hI]; push_cast; ring
  have hA : ¬ (fourView s 2).Arc (fourView s 2).me := by
    rintro ⟨-, h⟩
    rw [hme, hI, hal] at h
    have h2 : Real.sin (Real.pi / 4) < Real.sin (((16 : ℕ) - 1) * (Real.pi / 32)) := by
      apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> push_cast <;> linarith
    rw [Real.sin_pi_div_four] at h2
    simp only [cQ] at h
    linarith
  -- the only robot in sight off the diameter is inside
  have hoth : ∀ o ∈ (fourView s 2).others, ¬ OnC o.1 := by
    intro o ho
    obtain ⟨ho, hl, hr⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, rfl⟩ := mem_seen.1 ho
    have h3 : ¬ OnC (s * Real.sin eps, (-1/4 : ℝ)) := by
      show ¬ ((s * Real.sin eps) ^ 2 + (-1/4 : ℝ) ^ 2 = 1)
      rw [mul_pow, pow_two s, hss]; nlinarith
    fin_cases j
    · exfalso
      rcases hs with rfl | rfl
      · exact hl (by simp [endL, fourX, fourY])
      · exact hr (by simp [endR, fourX, fourY])
    · exfalso
      rcases hs with rfl | rfl
      · exact hr (by simp [endR, fourX, fourY])
      · exact hl (by simp [endL, fourX, fourY])
    · exact absurd rfl hj
    · exact h3
  have harcs : (fourView s 2).arcs = ∅ :=
    Finset.filter_eq_empty_iff.2 fun o ho h => hoth o ho h.1
  have honW : (fourView s 2).onW = ∅ :=
    Finset.filter_eq_empty_iff.2 fun o ho h => hoth o (Finset.mem_filter.1 ho).1 h
  have hin : (fourView s 2).inner.Nonempty := by
    have h3 : ((s * Real.sin eps, (-1/4 : ℝ)), (1 : Fin 2)) ∈ (fourView s 2).others := by
      refine Finset.mem_filter.2 ⟨mem_seen.2 ⟨3, by decide, rfl⟩, fun h => ?_, fun h => ?_⟩
      · have := congrArg Prod.snd h; norm_num [endL] at this
      · have := congrArg Prod.snd h; norm_num [endR] at this
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h3, fun h => hoth _ h3 h.1⟩, hoth _ h3⟩⟩
  have hidx : 0 < (fourView s 2).idx (fourView s 2).me := by
    have hex : ∃ i : ℕ, 0 < i ∧ i < (fourView s 2).I ∧
        (fourView s 2).me.2 = -Real.sin (i * (fourView s 2).alpha) := by
      refine ⟨8, by norm_num, by rw [hI]; norm_num, ?_⟩
      rw [hal, hme, show ((8 : ℕ) : ℝ) * (Real.pi / 32) = Real.pi / 4 by push_cast; ring,
        Real.sin_pi_div_four]; rfl
    rw [DiscView.idx, dite_eq_left hex]
    exact (Nat.find_spec hex).1
  have hgrid : (fourView s 2).GridOK := by
    refine ⟨Or.inr ⟨hA, Or.inl (by rw [harcs]; simp)⟩, ?_, fun _ _ => hidx⟩
    rw [honW]; intro o ho; simp at ho
  have hown : ownSide (fourView s 2).me = s := by
    rw [hme]
    rcases hs with rfl | rfl
    · have : (0 : ℝ) < 1 * cQ := by linarith
      simp only [ownSide, side, ite_eq_left this]; norm_num
    · have h1 : ¬ (0 : ℝ) < -1 * cQ := by linarith
      have h2 : -1 * cQ < 0 := by linarith
      simp only [ownSide, side, ite_eq_right h1, ite_eq_left h2]; norm_num
  have hact : (fourView s 2).act = .go ((fourView s 2).codePt s 0) := by
    unfold DiscView.act
    rw [ite_eq_right (by rw [four_k s (by decide)]; norm_num), ite_eq_right (not_not.2 hC),
      ite_eq_right (not_not.2 hgrid), ite_eq_right hA, ite_eq_right (by rw [harcs]; simp)]
    unfold DiscView.unled
    rw [ite_eq_right fun h => four_not_legit 2 h.1.1.2.1, ite_eq_right (by rw [honW]; simp),
      ite_eq_right (by rintro ⟨⟨o, ho, -⟩, -⟩; rw [honW] at ho; simp at ho), ite_eq_left hin, hown]
  show flip s (rule (flip s (four 2)) (localView fourCol s four 2)) = _
  rw [four_rule hs (by decide), fourView_eq s (by decide), hact, perform, DiscView.codePt, hal, hG,
    midX_e, radius_e]
  have hang : Real.pi / 2 - Real.pi / 32 * ((0 : ℕ) + 1) / ((308 : ℕ) + 1) = Real.pi / 2 - eps := rfl
  rw [hang]
  refine P_ext ?_ ?_
  · simp [polar, Real.cos_pi_div_two_sub, ← mul_assoc, hss]
  · simp [polar, Real.sin_pi_div_two_sub, eL]

/-- **Counterexample in the stages 3 to 5**, with everybody in sight of robots `2` and `3`: four robots
at distinct places, two of each colour, all active.  Robot `2` is elected and goes to the code point
`0`, robot `3` inside projects to the same point.  This holds for all signs. -/
theorem collision_stage4 {s : Fin 4 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Function.Injective four ∧ ¬ Function.Injective (absStep fourCol Set.univ s four) := by
  refine ⟨four_injective, fun h => ?_⟩
  have e : absStep fourCol Set.univ s four 2 = absStep fourCol Set.univ s four 3 := by
    rw [absStep, ite_eq_left (Set.mem_univ _), absStep, ite_eq_left (Set.mem_univ _),
      four_dest_two (hs 2), four_dest_three (hs 3)]
  exact absurd (h e) (by decide)

/-- The same start as an instance of the model. -/
def fourWorld : ColouredWorld := ⟨4, 2, fourCol, four⟩

theorem fourWorld_wellFormed : fourWorld.WellFormed :=
  ⟨by decide, four_injective, show ∀ i, ∃ j, j ≠ i ∧ fourCol j = fourCol i by decide⟩

/-- **Two robots collide in an admitted run of the program**: from a well-formed start with distinct
places, the places at time `1` are not distinct. -/
theorem run_collides : ∃ (w : ColouredWorld) (j0 : Fin w.m) (e : SepRun axes_v_opaque program w j0),
    w.WellFormed ∧ Admitted axes_v_opaque w e ∧ Function.Injective (e.pos 0) ∧
      ¬ Function.Injective (e.pos 1) := by
  have ha := syncRun_admitted program fourWorld (by decide) (0 : Fin 2)
  obtain ⟨s, hs, h0, h1⟩ := run_eq_absStep fourWorld (0 : Fin 2) _ ha
  refine ⟨fourWorld, (0 : Fin 2), _, fourWorld_wellFormed, ha, by rw [h0]; exact four_injective, ?_⟩
  rw [h1 0]
  exact (collision_stage4 (hs 0)).2

end

end MobilityMatters.Survey.Separation.Opaque.Distinct
