module

public import MobilityMatters.Survey.MutualVisibility.CrashOneAxisSemantics
public import MobilityMatters.Survey.MutualVisibility.Shared.LeastboundLe

@[expose] public section

/-!
# Mutual visibility, lights, mobility faults, ASYNC, one axis: [Poudel2021FaultTolerant] Theorem 1.1

Hub task #6467.  The row `obligation_Poudel2021FaultTolerant_crash_one_axis_0` over the
hand-written model `model_crash_one_axis` (`CrashOneAxisSemantics.lean`, #827): `N ≥ 3` robots at
distinct points, opaque, one-axis agreement, non-rigid ASYNC event runs, any set of robots that
lose their mobility at any times (they keep *Look*, *Compute* and their light): three colours and
`4 N + 2` epochs, without collisions.

**The program** (`rul`, `prog`) is Algorithm 3 (pp. 127-128) with colours `Off = 0`, `Transit = 1`,
`Final = 2`.  Two points differ from the fault-free program `ProgramNC.poudelProgNC`:
* **Endpoint** (`Endp`): on one side of its line every *seen* robot is `Final`.  The fault-free
  program asks for no seen robot on one side; then two faulty robots that turn `Final` at the ends
  of a line would block the robots between them for ever.
* **Destination** (`Gd`, `dest_exists`): any point whose displacement satisfies finitely many
  strict inequalities (the visible area and the cones of Algorithm 4, pp. 128-130): above the lower
  robots, less than half a line gap, the shadow on the line from every other robot moved by less
  than half a line gap, no line through two robots crossed, no line to a robot kept.  The
  inequalities do not change under scaling and reflection (`Gd.frame`), hold for hidden robots when
  they hold for the seen ones (`Gd.all`) and for every shorter stop (`Gd.scale`).

**The proof** works on traces (`Tr`), the runs without the engine (`ofRun`).  By strong induction
on time (`Tr.hyp`): when a robot decides to move, all robots of lower start lines are `Final`, the
robots of its line are `Final` or at their start, and one side of its line is `Final`.  A robot that
stops on the way is a shorter good move, and a robot that never leaves its start is on its start
line, above every robot of the line that moved; so the correct robots see each other past both.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| Alg. 3, pp. 127-128, with the endpoint rule for faulty robots | `rul`, `prog`, `algo` | DEFINITION |
| Alg. 4, pp. 128-130, destination region (as strict inequalities), non-empty | `Gd`, `Gd.exists` | DEFINITION, PROVED |
| Lemma 5.1 p. 131 (no robot leaves its line before the lower lines are `Final`) | `Tr.K`, `Tr.K_step`, `Tr.hyp` | PROVED |
| Lemma 5.2 p. 131, as used (one side of the line is `Final` at a decision) | `Tr.K`, `Tr.hyp` | PROVED |
| Lemma 5.3 p. 131 (sight past moved and faulty robots) | `Tr.no_between`, `Tr.sees` | PROVED for two correct robots, all robots `Final` |
| Lemma 5.4 p. 132 (at most one move) | `Tr.track` | PROVED in the form of the record of the one move |
| Lemma 5.5 p. 132 (no collision, faulty robots included) | `Tr.inj_step`, `Tr.hyp` | PROVED |
| Lemma 5.6 p. 132 (no deadlock) | `Tr.quiet` | PROVED |
| Lemma 5.7 p. 132 (`O(N)` epochs) | `Tr.all_final` | PROVED with `4 N + 2` (the paper: `2 N + 1`); the row uses `4 N + 4` |
| Lemma 5.8 p. 133 (non-rigid moves) | `Gd.scale`, `Tr.stop_param` | PROVED |
| Theorem 1.1 p. 117, on every admitted world | `solver` | PROVED |
| Theorem 1.1 p. 117, the row at the model | `obligation_Poudel2021FaultTolerant_crash_one_axis_0_discharged` | PROVED |
| colour optimality of the variant | — | NOT STATED here (its lower half needs irrevocable termination, #1405) |

**Declared deviations.**  Those of the model: `f ≤ N - 1` (the paper: `f ≤ N`; see the note in
the model file), frames chosen anew at every activation (stronger than the paper), `δ = 1`,
termination read as stillness.  The destination is an unspecified point of the region
(`Classical.choose`), and the paper's own statement that a robot moves at most once is not part of
the goal.  A robot that is alone on or below its line turns `Final` without moving
(`Lon`).
-/

namespace MobilityMatters.Survey.MutualVisibility.CrashOneAxis.Poudel2021FaultTolerant

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-! ## Good displacements (plane geometry in coordinates relative to the robot) -/

/-- A displacement `(u, v)` is **good** for a robot at the origin among the robots at the relative
positions `A` (Algorithm 4 as strict inequalities): down, not flatter than the diagonal, shorter
than half of every line gap, above every lower robot, moving the shadow of the robot on its line by
less than half a line gap, crossing no line through two robots, and parallel to no line to a
robot. -/
def Gd (A : Set (ℝ × ℝ)) (u v : ℝ) : Prop :=
  v < 0 ∧ |u| ≤ -v ∧
  (∀ a ∈ A, a.2 = 0 → a.1 ≠ 0 → 2 * (-v) < |a.1|) ∧
  (∀ a ∈ A, a.2 ≠ 0 → -v < |a.2|) ∧
  (∀ a ∈ A, ∀ b ∈ A, a.2 ≠ 0 → b.2 = 0 → b.1 ≠ 0 →
    2 * |a.2 * u - a.1 * v| < |b.1| * (|a.2| + v)) ∧
  (∀ a ∈ A, ∀ b ∈ A, a.1 * b.2 - a.2 * b.1 ≠ 0 →
    |a.2 * u - a.1 * v| + |b.2 * u - b.1 * v| < |a.1 * b.2 - a.2 * b.1|) ∧
  (∀ a ∈ A, a ≠ 0 → a.2 * u - a.1 * v ≠ 0)

/-- For every fixed `K` and every positive bound `M`, all sufficiently small positive `e` satisfy `e * K < M`.
The eventual statement is in `nhdsWithin 0 (Set.Ioi 0)`, so only positive `e` near `0` are considered. -/
theorem ev_small {K M : ℝ} (hM : 0 < M) : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), e * K < M := by
  have h : Filter.Tendsto (fun e : ℝ => e * K) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 * K)) :=
    ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul] at h
  exact h.eventually (gt_mem_nhds hM)

/-- **Good displacements exist** among finitely many robots. -/
theorem Gd.exists {A : Set (ℝ × ℝ)} (hA : A.Finite) : ∃ u v, Gd A u v := by
  obtain ⟨κ, hκ, hbad⟩ : ∃ κ ∈ Set.Icc (-1 : ℝ) 1, κ ∉ (fun a : ℝ × ℝ => -a.1 / a.2) '' A :=
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff (hA.image _)).nonempty
  have hne : ∀ a ∈ A, a ≠ 0 → a.2 * κ + a.1 ≠ 0 := by
    intro a ha h0 h
    by_cases h2 : a.2 = 0
    · exact h0 (Prod.ext (by simpa [h2] using h) h2)
    · refine hbad ⟨a, ha, ?_⟩
      show -a.1 / a.2 = κ
      rw [div_eq_iff h2]
      linarith
  have e1 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ A, a.1 ≠ 0 → e * 2 < |a.1| := by
    refine (Filter.eventually_all_finite hA).2 fun a _ => ?_
    by_cases h : a.1 = 0
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    · exact (ev_small (abs_pos.2 h)).mono fun _ h' _ => h'
  have e2 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ A, a.2 ≠ 0 → e * 1 < |a.2| := by
    refine (Filter.eventually_all_finite hA).2 fun a _ => ?_
    by_cases h : a.2 = 0
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    · exact (ev_small (abs_pos.2 h)).mono fun _ h' _ => h'
  have e3 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ A, ∀ b ∈ A, a.2 ≠ 0 → b.1 ≠ 0 →
      e * (2 * |a.2 * κ + a.1| + |b.1|) < |b.1| * |a.2| := by
    refine (Filter.eventually_all_finite hA).2 fun a _ =>
      (Filter.eventually_all_finite hA).2 fun b _ => ?_
    by_cases h : a.2 = 0
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    by_cases h1 : b.1 = 0
    · exact Filter.Eventually.of_forall fun _ _ h' => absurd h1 h'
    · exact (ev_small (mul_pos (abs_pos.2 h1) (abs_pos.2 h))).mono fun _ h' _ _ => h'
  have e4 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ A, ∀ b ∈ A,
      a.1 * b.2 - a.2 * b.1 ≠ 0 →
      e * (|a.2 * κ + a.1| + |b.2 * κ + b.1|) < |a.1 * b.2 - a.2 * b.1| := by
    refine (Filter.eventually_all_finite hA).2 fun a _ =>
      (Filter.eventually_all_finite hA).2 fun b _ => ?_
    by_cases h : a.1 * b.2 - a.2 * b.1 = 0
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    · exact (ev_small (abs_pos.2 h)).mono fun _ h' _ => h'
  obtain ⟨e, he, h1, h2, h3, h4⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (e1.and (e2.and (e3.and e4)))).exists
  have he' : (0 : ℝ) < e := he
  have key : ∀ a : ℝ × ℝ, a.2 * (e * κ) - a.1 * (-e) = e * (a.2 * κ + a.1) := fun a => by ring
  have kab : ∀ a : ℝ × ℝ, |a.2 * (e * κ) - a.1 * (-e)| = e * |a.2 * κ + a.1| := fun a => by
    rw [key, abs_mul, abs_of_pos he']
  refine ⟨e * κ, -e, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos he', neg_neg]
    exact mul_le_of_le_one_right he'.le (abs_le.2 hκ)
  · intro a ha _ h
    have := h1 a ha h
    linarith
  · intro a ha h
    have := h2 a ha h
    linarith
  · intro a ha b hb h _ h'
    rw [kab]
    have := h3 a ha b hb h h'
    nlinarith
  · intro a ha b hb h
    rw [kab, kab]
    have := h4 a ha b hb h
    nlinarith
  · intro a ha h
    rw [key]
    exact mul_ne_zero he'.ne' (hne a ha h)

/-- A shorter move in a good direction is good (non-rigid stops). -/
theorem Gd.scale {A : Set (ℝ × ℝ)} {u v τ : ℝ} (h : Gd A u v) (h0 : 0 < τ) (h1 : τ ≤ 1) :
    Gd A (τ * u) (τ * v) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  have key : ∀ a : ℝ × ℝ, a.2 * (τ * u) - a.1 * (τ * v) = τ * (a.2 * u - a.1 * v) :=
    fun a => by ring
  have kab : ∀ a : ℝ × ℝ, |a.2 * (τ * u) - a.1 * (τ * v)| = τ * |a.2 * u - a.1 * v| :=
    fun a => by rw [key, abs_mul, abs_of_pos h0]
  have hv : v ≤ τ * v := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos h0]; nlinarith
  · intro a ha h2 h3; have := g3 a ha h2 h3; linarith
  · intro a ha h2; have := g4 a ha h2; linarith
  · intro a ha b hb h2 h3 h4
    rw [kab]
    have := g5 a ha b hb h2 h3 h4
    have hb' := abs_pos.2 h4
    have e1 : 2 * |a.2 * u - a.1 * v| * τ ≤ 2 * |a.2 * u - a.1 * v| :=
      mul_le_of_le_one_right (by positivity) h1
    have e2 : |b.1| * (|a.2| + v) ≤ |b.1| * (|a.2| + τ * v) :=
      mul_le_mul_of_nonneg_left (by linarith) hb'.le
    linarith
  · intro a ha b hb h2
    rw [kab, kab]
    have := g6 a ha b hb h2
    have e1 : (|a.2 * u - a.1 * v| + |b.2 * u - b.1 * v|) * τ
        ≤ |a.2 * u - a.1 * v| + |b.2 * u - b.1 * v| :=
      mul_le_of_le_one_right (by positivity) h1
    linarith
  · intro a ha h2
    rw [key]
    exact mul_ne_zero h0.ne' (g7 a ha h2)

/-- **Hidden robots**: a displacement good for the seen robots is good for all robots, since a
hidden robot is behind a seen one. -/
theorem Gd.all {A B : Set (ℝ × ℝ)} {u v : ℝ} (h : Gd A u v)
    (hB : ∀ b ∈ B, b ≠ 0 → ∃ a ∈ A, a ≠ 0 ∧ ∃ l : ℝ, 1 ≤ l ∧ b = (l * a.1, l * a.2)) :
    Gd B u v := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  have n1 : ∀ b : ℝ × ℝ, b.1 ≠ 0 → b ≠ 0 := fun b h h' => h (by rw [h']; rfl)
  have n2 : ∀ b : ℝ × ℝ, b.2 ≠ 0 → b ≠ 0 := fun b h h' => h (by rw [h']; rfl)
  have key : ∀ (l a1 a2 : ℝ), l * a2 * u - l * a1 * v = l * (a2 * u - a1 * v) :=
    fun l a1 a2 => by ring
  refine ⟨g1, g2, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb h2 h3
    obtain ⟨a, ha, h0, l, hl, rfl⟩ := hB b hb (n1 _ h3)
    have hl0 : (0 : ℝ) < l := by linarith
    have a2 : a.2 = 0 := (mul_eq_zero.1 h2).resolve_left hl0.ne'
    have a1 : a.1 ≠ 0 := (mul_ne_zero_iff.1 h3).2
    have := g3 a ha a2 a1
    show _ < |l * a.1|
    rw [abs_mul, abs_of_pos hl0]
    nlinarith [abs_nonneg a.1]
  · intro b hb h2
    obtain ⟨a, ha, h0, l, hl, rfl⟩ := hB b hb (n2 _ h2)
    have hl0 : (0 : ℝ) < l := by linarith
    have a2 : a.2 ≠ 0 := (mul_ne_zero_iff.1 h2).2
    have := g4 a ha a2
    show _ < |l * a.2|
    rw [abs_mul, abs_of_pos hl0]
    nlinarith [abs_nonneg a.2]
  · intro b hb c hc h2 h3 h4
    obtain ⟨a, ha, h0, l, hl, rfl⟩ := hB b hb (n2 _ h2)
    obtain ⟨d, hd, h0', m, hm, rfl⟩ := hB c hc (n1 _ h4)
    have hl0 : (0 : ℝ) < l := by linarith
    have hm0 : (0 : ℝ) < m := by linarith
    have a2 : a.2 ≠ 0 := (mul_ne_zero_iff.1 h2).2
    have d2 : d.2 = 0 := (mul_eq_zero.1 h3).resolve_left hm0.ne'
    have d1 : d.1 ≠ 0 := (mul_ne_zero_iff.1 h4).2
    have h5 := g5 a ha d hd a2 d2 d1
    have h6 := g4 a ha a2
    show 2 * |l * a.2 * u - l * a.1 * v| < |m * d.1| * (|l * a.2| + v)
    rw [key, abs_mul, abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos hm0]
    have hd' := abs_pos.2 d1
    have s1 : l * (2 * |a.2 * u - a.1 * v|) < l * (|d.1| * (|a.2| + v)) :=
      mul_lt_mul_of_pos_left h5 hl0
    have s2 : l * (|a.2| + v) ≤ l * |a.2| + v := by nlinarith
    have s3 : |d.1| * (l * (|a.2| + v)) ≤ |d.1| * (l * |a.2| + v) :=
      mul_le_mul_of_nonneg_left s2 hd'.le
    have s4 : 0 ≤ |d.1| * (l * |a.2| + v) :=
      mul_nonneg hd'.le (le_trans (mul_nonneg hl0.le (by linarith)) s2)
    have s5 : |d.1| * (l * |a.2| + v) ≤ m * (|d.1| * (l * |a.2| + v)) :=
      le_mul_of_one_le_left s4 hm
    nlinarith
  · intro b hb c hc h2
    have hb0 : b ≠ 0 := by rintro rfl; simp at h2
    have hc0 : c ≠ 0 := by rintro rfl; simp at h2
    obtain ⟨a, ha, h0, l, hl, rfl⟩ := hB b hb hb0
    obtain ⟨d, hd, h0', m, hm, rfl⟩ := hB c hc hc0
    have hl0 : (0 : ℝ) < l := by linarith
    have hm0 : (0 : ℝ) < m := by linarith
    have ecr : l * a.1 * (m * d.2) - l * a.2 * (m * d.1) = l * m * (a.1 * d.2 - a.2 * d.1) := by
      ring
    have hcr : a.1 * d.2 - a.2 * d.1 ≠ 0 := by
      intro h; apply h2; show l * a.1 * (m * d.2) - l * a.2 * (m * d.1) = 0
      rw [ecr, h, mul_zero]
    have h5 := g6 a ha d hd hcr
    show |l * a.2 * u - l * a.1 * v| + |m * d.2 * u - m * d.1 * v| <
      |l * a.1 * (m * d.2) - l * a.2 * (m * d.1)|
    rw [ecr, key, key, abs_mul, abs_mul, abs_mul, abs_of_pos hl0, abs_of_pos hm0,
      abs_of_pos (mul_pos hl0 hm0)]
    have x := abs_nonneg (a.2 * u - a.1 * v)
    have y := abs_nonneg (d.2 * u - d.1 * v)
    have s1 : l * |a.2 * u - a.1 * v| ≤ l * m * |a.2 * u - a.1 * v| :=
      mul_le_mul_of_nonneg_right (by nlinarith) x
    have s2 : m * |d.2 * u - d.1 * v| ≤ l * m * |d.2 * u - d.1 * v| :=
      mul_le_mul_of_nonneg_right (by nlinarith) y
    have s3 := mul_lt_mul_of_pos_left h5 (mul_pos hl0 hm0)
    nlinarith
  · intro b hb h2
    obtain ⟨a, ha, h0, l, hl, rfl⟩ := hB b hb h2
    show l * a.2 * u - l * a.1 * v ≠ 0
    rw [key]
    exact mul_ne_zero (by linarith) (g7 a ha h0)

/-- **Frames**: goodness does not depend on the scale and the reflection of a one-axis frame. -/
theorem Gd.frame {A : Set (ℝ × ℝ)} {u v s ρ : ℝ} (hs : 0 < s) (hρ : ρ = 1 ∨ ρ = -1)
    (h : Gd ((fun a : ℝ × ℝ => (s * (ρ * a.1), s * a.2)) '' A) (s * (ρ * u)) (s * v)) :
    Gd A u v := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  have hρa : |ρ| = 1 := by rcases hρ with rfl | rfl <;> simp
  have hρ2 : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hρ0 : ρ ≠ 0 := by rcases hρ with rfl | rfl <;> norm_num
  have ab1 : ∀ x : ℝ, |s * (ρ * x)| = s * |x| := fun x => by
    rw [abs_mul, abs_mul, hρa, one_mul, abs_of_pos hs]
  have ab2 : ∀ x : ℝ, |s * x| = s * |x| := fun x => by rw [abs_mul, abs_of_pos hs]
  have ab3 : ∀ x : ℝ, |s * s * (ρ * x)| = s * s * |x| := fun x => by
    rw [abs_mul, abs_mul ρ, hρa, one_mul, abs_of_pos (mul_pos hs hs)]
  have key : ∀ a : ℝ × ℝ, s * a.2 * (s * (ρ * u)) - s * (ρ * a.1) * (s * v) =
      s * s * (ρ * (a.2 * u - a.1 * v)) := fun a => by ring
  have m : ∀ a ∈ A, (s * (ρ * a.1), s * a.2) ∈
      (fun a : ℝ × ℝ => (s * (ρ * a.1), s * a.2)) '' A := fun a ha => ⟨a, ha, rfl⟩
  have n1 : ∀ x : ℝ, x ≠ 0 → s * (ρ * x) ≠ 0 := fun x h => mul_ne_zero hs.ne' (mul_ne_zero hρ0 h)
  have n2 : ∀ x : ℝ, x ≠ 0 → s * x ≠ 0 := fun x h => mul_ne_zero hs.ne' h
  have c1 : ∀ {x y : ℝ}, s * x < s * y → x < y := fun h => lt_of_mul_lt_mul_left h hs.le
  have c2 : ∀ {x y : ℝ}, s * s * x < s * s * y → x < y :=
    fun h => lt_of_mul_lt_mul_left h (mul_pos hs hs).le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact c1 (by simpa using g1)
  · rw [ab1] at g2
    exact le_of_mul_le_mul_left (by linarith) hs
  · intro a ha h2 h3
    have h := g3 _ (m a ha) (by show s * a.2 = 0; rw [h2, mul_zero]) (n1 _ h3)
    dsimp only at h
    rw [ab1] at h
    exact c1 (by linarith)
  · intro a ha h2
    have h := g4 _ (m a ha) (n2 _ h2)
    dsimp only at h
    rw [ab2] at h
    exact c1 (by linarith)
  · intro a ha b hb h2 h3 h4
    have h := g5 _ (m a ha) _ (m b hb) (n2 _ h2) (by show s * b.2 = 0; rw [h3, mul_zero]) (n1 _ h4)
    dsimp only at h
    rw [key, ab3, ab1, ab2] at h
    exact c2 (by linarith)
  · intro a ha b hb h2
    have e : s * (ρ * a.1) * (s * b.2) - s * a.2 * (s * (ρ * b.1)) =
        s * s * (ρ * (a.1 * b.2 - a.2 * b.1)) := by ring
    have h := g6 _ (m a ha) _ (m b hb) (by
      dsimp only
      rw [e]; exact mul_ne_zero (mul_pos hs hs).ne' (mul_ne_zero hρ0 h2))
    dsimp only at h
    rw [key, key, e, ab3, ab3, ab3] at h
    exact c2 (by linarith)
  · intro a ha h2 h3
    refine g7 _ (m a ha) ?_ (by dsimp only; rw [key, h3]; ring)
    intro h0
    apply h2
    have e1 : s * (ρ * a.1) = 0 := congrArg Prod.fst h0
    have e2 : s * a.2 = 0 := congrArg Prod.snd h0
    refine Prod.ext ?_ ?_
    · exact by_contra fun h => n1 _ h e1
    · exact by_contra fun h => n2 _ h e2

/-- **General position**: after a good move the robot is collinear with no two other robots. -/
theorem Gd.general {A : Set (ℝ × ℝ)} {u v : ℝ} (h : Gd A u v) {a b : ℝ × ℝ} (ha : a ∈ A)
    (hb : b ∈ A) (ha0 : a ≠ 0) (hab : a ≠ b) :
    (a.1 - u) * (b.2 - v) - (a.2 - v) * (b.1 - u) ≠ 0 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
  have e : (a.1 - u) * (b.2 - v) - (a.2 - v) * (b.1 - u) =
      (a.1 * b.2 - a.2 * b.1) + (a.2 * u - a.1 * v) - (b.2 * u - b.1 * v) := by ring
  rw [e]
  by_cases hc : a.1 * b.2 - a.2 * b.1 = 0
  · intro h
    have ga := g7 a ha ha0
    have h' : a.2 * u - a.1 * v = b.2 * u - b.1 * v := by linarith
    -- `b = μ a`
    have k1 : a.1 * (a.2 * u - a.1 * v) = b.1 * (a.2 * u - a.1 * v) := by
      linear_combination a.1 * h' + u * hc
    have k2 : a.2 * (a.2 * u - a.1 * v) = b.2 * (a.2 * u - a.1 * v) := by
      linear_combination a.2 * h' + v * hc
    exact hab (Prod.ext (mul_right_cancel₀ ga k1) (mul_right_cancel₀ ga k2))
  · have h6 := g6 a ha b hb hc
    intro h
    have : a.1 * b.2 - a.2 * b.1 = (b.2 * u - b.1 * v) - (a.2 * u - a.1 * v) := by linarith
    rw [this] at h6
    have := abs_sub (b.2 * u - b.1 * v) (a.2 * u - a.1 * v)
    linarith

/-- The signed form of `Gd.general`. -/
theorem Gd.general_pos {A : Set (ℝ × ℝ)} {u v : ℝ} (h : Gd A u v) {a b : ℝ × ℝ} (ha : a ∈ A)
    (hb : b ∈ A) (hc : 0 < a.1 * b.2 - a.2 * b.1) :
    0 < (a.1 - u) * (b.2 - v) - (a.2 - v) * (b.1 - u) := by
  have h6 := h.2.2.2.2.2.1 a ha b hb hc.ne'
  rw [abs_of_pos hc] at h6
  have h1 := neg_abs_le (a.2 * u - a.1 * v)
  have h2 := le_abs_self (b.2 * u - b.1 * v)
  nlinarith

/-- **Two robots of one line that moved at the same time** are not collinear with a third robot
off the line, that both saw: each stays within half the gap as seen from the third robot. -/
theorem Gd.two {A B : Set (ℝ × ℝ)} {u v u' v' h a1 a2 : ℝ} (hA : Gd A u v) (hB : Gd B u' v')
    (h0 : h ≠ 0) (ha2 : a2 ≠ 0) (m1 : (a1, a2) ∈ A) (m2 : (h, (0 : ℝ)) ∈ A)
    (m3 : (a1 - h, a2) ∈ B) (m4 : (-h, (0 : ℝ)) ∈ B) :
    (a1 - u) * (a2 - v') - (a2 - v) * (a1 - h - u') ≠ 0 := by
  have p1 := hA.2.2.2.2.1 _ m1 _ m2 ha2 rfl h0
  have p2 := hB.2.2.2.2.1 _ m3 _ m4 ha2 rfl (neg_ne_zero.2 h0)
  have q1 := hA.2.2.2.1 _ m1 ha2
  have q2 := hB.2.2.2.1 _ m3 ha2
  have v1 := hA.1
  have v2 := hB.1
  dsimp only at p1 p2 q1 q2
  rw [abs_neg] at p2
  have hh := abs_pos.2 h0
  have w1 : |a2| + v ≤ |a2 - v| := by
    have := abs_sub_abs_le_abs_sub a2 v
    rw [abs_of_neg v1] at this; linarith
  have w2 : |a2| + v' ≤ |a2 - v'| := by
    have := abs_sub_abs_le_abs_sub a2 v'
    rw [abs_of_neg v2] at this; linarith
  have r1 : 2 * |a2 * u - a1 * v| < |h| * |a2 - v| :=
    lt_of_lt_of_le p1 (mul_le_mul_of_nonneg_left w1 hh.le)
  have r2 : 2 * |a2 * u' - (a1 - h) * v'| < |h| * |a2 - v'| :=
    lt_of_lt_of_le p2 (mul_le_mul_of_nonneg_left w2 hh.le)
  have t1 : 0 < |a2 - v| := by linarith
  have t2 : 0 < |a2 - v'| := by linarith
  intro hc
  have e : (a2 - v) * (a2 - v') * h =
      (a2 - v') * (a2 * u - a1 * v) - (a2 - v) * (a2 * u' - (a1 - h) * v') := by
    linear_combination a2 * hc
  have e' : |a2 - v| * |a2 - v'| * |h| ≤
      |a2 - v'| * |a2 * u - a1 * v| + |a2 - v| * |a2 * u' - (a1 - h) * v'| := by
    rw [← abs_mul, ← abs_mul, e, ← abs_mul, ← abs_mul]
    exact abs_sub _ _
  have s1 := mul_lt_mul_of_pos_left r1 t2
  have s2 := mul_lt_mul_of_pos_left r2 t1
  nlinarith

/-- **A later mover of a line passes above the segment** from an earlier mover `V` of its side to
the other endpoint `(h, 0) + (p, q)` of the line that is moving at the same time. -/
theorem Gd.above {A : Set (ℝ × ℝ)} {u v g h a b p q : ℝ} (hA : Gd A u v)
    (hh : 0 < h) (hb : b < 0) (hab : |a| ≤ -b) (hg : 2 * (-b) < g) (hq : q < 0) (hpq : |p| ≤ -q)
    (m1 : (-g + a, b) ∈ A) (m2 : (h, (0 : ℝ)) ∈ A) :
    0 < (-g + a - u) * (q - v) - (b - v) * (h + p - u) := by
  have h1 := hA.general_pos m1 m2 (by show 0 < (-g + a) * 0 - b * h; nlinarith)
  have h2 := hA.2.2.2.1 _ m1 hb.ne
  have h3 := hA.2.1
  dsimp only at h1 h2
  rw [abs_of_neg hb] at h2
  obtain ⟨a1, a2⟩ := abs_le.1 hab
  obtain ⟨p1, p2⟩ := abs_le.1 hpq
  obtain ⟨u1, u2⟩ := abs_le.1 h3
  have α : -b + v < g - a + u := by linarith
  have β : 0 < -b + v := by linarith
  have s1 : (-b + v) * (-q) < (g - a + u) * (-q) := mul_lt_mul_of_pos_right α (by linarith)
  have s2 : (-b + v) * (-p) ≤ (-b + v) * (-q) := mul_le_mul_of_nonneg_left (by linarith) β.le
  nlinarith

/-! ## The program -/

/-- Some seen robot strictly South of `p` is not `Final` (colour `2`). -/
def Blk (p : P) (O : Finset (P × Fin 3)) : Prop := ∃ x ∈ O, x.1 1 < p 1 ∧ x.2 ≠ 2

/-- Every seen robot is strictly North of `p`. -/
def Lon (p : P) (O : Finset (P × Fin 3)) : Prop := ∀ x ∈ O, x.1 1 ≤ p 1 → x.1 = p

/-- `p` is an **endpoint** of its line: on one side `ς` every seen robot of the line is `Final`
(a robot that lost its mobility turns `Final` on the line and must not hold up the others). -/
def Endp (p : P) (O : Finset (P × Fin 3)) : Prop :=
  ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ x ∈ O, x.1 1 = p 1 → ς * x.1 0 < ς * p 0 → x.2 = 2

/-- The seen robots relative to `p`. -/
def rel (p : P) (O : Finset (P × Fin 3)) : Set (ℝ × ℝ) :=
  (fun x : P × Fin 3 => (x.1 0 - p 0, x.1 1 - p 1)) '' (O : Set (P × Fin 3))

/-- A good destination exists. -/
theorem dest_exists (p : P) (O : Finset (P × Fin 3)) :
    ∃ q : P, Gd (rel p O) (q 0 - p 0) (q 1 - p 1) := by
  obtain ⟨u, v, h⟩ := Gd.exists ((O.finite_toSet).image
    (fun x : P × Fin 3 => (x.1 0 - p 0, x.1 1 - p 1)))
  refine ⟨!₂[p 0 + u, p 1 + v], ?_⟩
  simpa [rel] using h

open Classical in
/-- **The rule** (Algorithm 3 of [Poudel2021FaultTolerant], pp. 127-128): colours `Off = 0`,
`Transit = 1`, `Final = 2`; new colour and destination. -/
noncomputable def rul (p : P) (c : Fin 3) (O : Finset (P × Fin 3)) : Fin 3 × P :=
  if c = 2 ∨ Blk p O ∨ (c = 0 ∧ ¬ Lon p O ∧ ¬ Endp p O) then (c, p)
  else if c = 0 ∧ ¬ Lon p O then (1, (dest_exists p O).choose)
  else (2, p)

/-- What the rule does: stay, turn `Final` in place, or turn `Transit` and make a good move. -/
def Spec (p : P) (c : Fin 3) (O : Finset (P × Fin 3)) (c' : Fin 3) (q : P) : Prop :=
  (c' = c ∧ q = p ∧ (c = 2 ∨ Blk p O ∨ (c = 0 ∧ ¬ Endp p O))) ∨
  (c ≠ 2 ∧ ¬ Blk p O ∧ (c = 0 → Lon p O) ∧ c' = 2 ∧ q = p) ∨
  (c = 0 ∧ ¬ Blk p O ∧ ¬ Lon p O ∧ Endp p O ∧ c' = 1 ∧ Gd (rel p O) (q 0 - p 0) (q 1 - p 1))

/-- The rule meets its description. -/
theorem rul_spec (p : P) (c : Fin 3) (O : Finset (P × Fin 3)) :
    Spec p c O (rul p c O).1 (rul p c O).2 := by
  classical
  unfold rul
  split_ifs with h1 h2
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.1, h.2.2⟩)
  · push Not at h1
    exact Or.inr (Or.inr ⟨h2.1, h1.2.1, h2.2, h1.2.2 h2.1 h2.2, rfl, (dest_exists p O).choose_spec⟩)
  · push Not at h1 h2
    exact Or.inr (Or.inl ⟨h1.1, h1.2.1, h2, rfl, rfl⟩)

/-- **The program**: three colours, `Off` at the start; a `Final` robot terminates. -/
noncomputable def prog : PlaneUniformProgram axes_crash_one_axis where
  c := 3
  init := fun _ => false
  initLight := (0 : Fin 3)
  compute := fun _ v =>
    (fun _ => false, (rul v.own (v.ownLight.getD (0 : Fin 3)) v.othersLights).1,
      (rul v.own (v.ownLight.getD (0 : Fin 3)) v.othersLights).2)
  halt := fun _ v => decide (v.ownLight = some (2 : Fin 3))

/-! ## The rule in global coordinates -/

/-- An axis-aligned frame: `h01` and `h11` say the rotation `F.R` has second column `(0, 1)`.
Then the first diagonal entry `F.R 0 0` is `1` or `-1`, the local first-coordinate difference is
`F.scale * (F.R 0 0 * (a 0 - b 0))`, and the local second-coordinate difference is
`F.scale * (a 1 - b 1)`: the second axis is preserved in direction and only scaled. -/
theorem frame_coord (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    (F.R 0 0 = 1 ∨ F.R 0 0 = -1) ∧
    (∀ a b : P, F.toLocal a 0 - F.toLocal b 0 = F.scale * (F.R 0 0 * (a 0 - b 0))) ∧
    (∀ a b : P, F.toLocal a 1 - F.toLocal b 1 = F.scale * (a 1 - b 1)) := by
  have h10 : F.R 1 0 = 0 := by
    have h := congrFun (congrFun F.orthogonal 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] using h
  refine ⟨?_, ?_, ?_⟩
  · have h := congrFun (congrFun F.orthogonal 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10] at h
    have hz : (F.R 0 0 - 1) * (F.R 0 0 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith
    · right; linarith
  · intro a b
    simp [Frame.toLocal, h01]
    ring
  · intro a b
    simp [Frame.toLocal, h10, h11]
    ring

/-- **One-axis frames do not change the rule.** -/
theorem Spec.frame (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) {p : P} {c c' : Fin 3}
    {O : Finset (P × Fin 3)} {q : P}
    (h : Spec (F.toLocal p) c (O.image (fun x => (F.toLocal x.1, x.2))) c' q) :
    Spec p c O c' (F.toGlobal q) := by
  classical
  obtain ⟨hρ, hx, hy⟩ := frame_coord F h01 h11
  have hs := F.scale_pos
  have y1 : ∀ a b : P, F.toLocal a 1 < F.toLocal b 1 ↔ a 1 < b 1 := fun a b => by
    rw [← sub_neg, hy, ← sub_neg (a := a 1)]
    constructor
    · intro h; nlinarith
    · intro h; exact mul_neg_of_pos_of_neg hs h
  have y2 : ∀ a b : P, F.toLocal a 1 ≤ F.toLocal b 1 ↔ a 1 ≤ b 1 := fun a b => by
    rw [← not_lt, ← not_lt, y1]
  have y3 : ∀ a b : P, F.toLocal a 1 = F.toLocal b 1 ↔ a 1 = b 1 := fun a b => by
    rw [le_antisymm_iff, le_antisymm_iff, y2, y2]
  have inj : ∀ a b : P, F.toLocal a = F.toLocal b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal], fun h => by rw [h]⟩
  have hB : Blk (F.toLocal p) (O.image (fun x => (F.toLocal x.1, x.2))) ↔ Blk p O := by
    simp only [Blk, Finset.exists_mem_image, y1]
  have hL : Lon (F.toLocal p) (O.image (fun x => (F.toLocal x.1, x.2))) ↔ Lon p O := by
    simp only [Lon, Finset.forall_mem_image, y2, inj]
  have hside : ∀ (ς : ℝ) (a : P), F.scale * (ς * F.toLocal a 0 - ς * F.toLocal p 0) =
      F.scale * F.scale * ((F.R 0 0 * ς) * a 0 - (F.R 0 0 * ς) * p 0) := fun ς a => by
    have := hx a p
    linear_combination F.scale * ς * this
  have hside' : ∀ (ς : ℝ) (a : P), ς * F.toLocal a 0 < ς * F.toLocal p 0 ↔
      (F.R 0 0 * ς) * a 0 < (F.R 0 0 * ς) * p 0 := fun ς a => by
    have e := hside ς a
    have hs2 := mul_pos hs hs
    constructor
    · intro h; by_contra h'; nlinarith
    · intro h; by_contra h'; nlinarith
  have hE : Endp (F.toLocal p) (O.image (fun x => (F.toLocal x.1, x.2))) ↔ Endp p O := by
    simp only [Endp, Finset.forall_mem_image, y3, hside']
    constructor
    · rintro ⟨ς, h, h'⟩
      refine ⟨F.R 0 0 * ς, ?_, h'⟩
      rcases hρ with e | e <;> rcases h with rfl | rfl <;> rw [e] <;> norm_num
    · rintro ⟨ς, h, h'⟩
      refine ⟨F.R 0 0 * ς, ?_, ?_⟩
      · rcases hρ with e | e <;> rcases h with rfl | rfl <;> rw [e] <;> norm_num
      · have e : F.R 0 0 * (F.R 0 0 * ς) = ς := by rcases hρ with e | e <;> rw [e] <;> ring
        rw [e]; exact h'
  have hq : F.toLocal (F.toGlobal q) = q := F.toLocal_toGlobal q
  have hq' : q = F.toLocal p → F.toGlobal q = p := fun h => by rw [h, F.toGlobal_toLocal]
  rcases h with ⟨a, b, d⟩ | ⟨a, b, d, e, f⟩ | ⟨a, b, d, e, f, g⟩
  · rw [hB, hE] at d
    exact Or.inl ⟨a, hq' b, d⟩
  · rw [hB] at b; rw [hL] at d
    exact Or.inr (Or.inl ⟨a, b, d, e, hq' f⟩)
  · rw [hB] at b; rw [hL] at d; rw [hE] at e
    refine Or.inr (Or.inr ⟨a, b, d, e, f, ?_⟩)
    rw [← hq, hx, hy] at g
    refine Gd.frame hs hρ ?_
    convert g using 1
    simp only [rel, Finset.coe_image, Set.image_image, hx, hy]

/-! ## What a robot sees -/

open Classical in
/-- What robot `i` reads in the configuration `cf` (global positions and colours): its own entry
and those of the robots in opaque sight.  (As `SafetySight.gview` of the fault-free row, whose
file would take this file over the closure budget.) -/
noncomputable def gv {k : ℕ} (cf : Fin k → P × Fin 3) (i : Fin k) : Finset (P × Fin 3) :=
  (Finset.univ.filter (fun j => j = i ∨ (j ≠ i ∧ SeesOpaque (fun l => (cf l).1) i j))).image cf

/-- Membership in the view `gv cf i` of robot `i` in the configuration `cf`: `x` is in the view
exactly when `x = cf j` for some robot `j` which is either `i` itself or a different robot `j`
with `SeesOpaque (fun l => (cf l).1) i j`, i.e. `j` is opaque-visible from `i` by position. -/
theorem mem_gv {k : ℕ} (cf : Fin k → P × Fin 3) (i : Fin k) (x : P × Fin 3) :
    x ∈ gv cf i ↔ ∃ j, (j = i ∨ (j ≠ i ∧ SeesOpaque (fun l => (cf l).1) i j)) ∧ cf j = x := by
  simp [gv]

/-- The view in the frame `F` is the image of the global view. -/
theorem view_gv {k : ℕ} (F : Frame) (cf : Fin k → P × Fin 3) (i : Fin k) :
    Common.Multiplicity.observe .none ((F.toLocal (cf i).1, (cf i).2) ::ₘ
      sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) F (fun j => (cf j).1) (fun j => (cf j).2) i) =
      (gv cf i).image (fun x => (F.toLocal x.1, x.2)) := by
  apply Finset.ext
  intro x
  rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons, Finset.mem_image]
  constructor
  · rintro (rfl | hx)
    · exact ⟨cf i, (mem_gv cf i _).2 ⟨i, Or.inl rfl, rfl⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
      have hj' : j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
          (fun c i j => SeesOpaque c i j) (fun j => (cf j).1) i := hj
      simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ,
        true_and] at hj'
      exact ⟨cf j, (mem_gv cf i _).2 ⟨j, Or.inr ⟨hj'.1.1, hj'.2⟩, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hj | ⟨hji, hs⟩, rfl⟩ := (mem_gv cf i y).1 hy
    · subst hj
      exact Or.inl rfl
    · right
      refine Multiset.mem_map.2 ⟨j, ?_, rfl⟩
      show j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) (fun j => (cf j).1) i
      simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hji, trivial⟩, hs⟩

/-- A point of `P` is determined by its two coordinates: if `a` and `b` agree at `0` and at `1`,
then `a = b`. -/
theorem P_ext {a b : P} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i <;> assumption

/-- **The nearest robot towards another one is seen.** -/
theorem nearest {k : ℕ} (cf : Fin k → P × Fin 3) (i j : Fin k) (hne : (cf j).1 ≠ (cf i).1) :
    ∃ z, z ≠ i ∧ cf z ∈ gv cf i ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ n : Fin 2, (cf z).1 n = (cf i).1 n + θ * ((cf j).1 n - (cf i).1 n) := by
  classical
  set N : ℝ := |(cf j).1 0 - (cf i).1 0| + |(cf j).1 1 - (cf i).1 1| with hN
  have hNpos : 0 < N := by
    by_contra h
    have a0 := abs_nonneg ((cf j).1 0 - (cf i).1 0)
    have a1 := abs_nonneg ((cf j).1 1 - (cf i).1 1)
    have h0 : |(cf j).1 0 - (cf i).1 0| = 0 := by linarith
    have h1 : |(cf j).1 1 - (cf i).1 1| = 0 := by linarith
    exact hne (P_ext (sub_eq_zero.1 (abs_eq_zero.1 h0)) (sub_eq_zero.1 (abs_eq_zero.1 h1)))
  set f : Fin k → ℝ := fun l => |(cf l).1 0 - (cf i).1 0| + |(cf l).1 1 - (cf i).1 1| with hf
  let S := Finset.univ.filter (fun l => l ≠ i ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ n : Fin 2, (cf l).1 n = (cf i).1 n + θ * ((cf j).1 n - (cf i).1 n))
  have hj : j ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hne (by rw [h]), 1, one_pos, le_rfl,
      fun n => by ring⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image S f ⟨j, hj⟩
  obtain ⟨-, hzi, θ, h0, h1, hθ⟩ := Finset.mem_filter.1 hz
  have val : ∀ (l : Fin k) (θ : ℝ), 0 < θ →
      (∀ n : Fin 2, (cf l).1 n = (cf i).1 n + θ * ((cf j).1 n - (cf i).1 n)) → f l = θ * N := by
    intro l θ h h'
    simp only [hf, hN]
    rw [h' 0, h' 1, add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos h]
    ring
  refine ⟨z, hzi, (mem_gv cf i _).2 ⟨z, Or.inr ⟨hzi, ?_⟩, rfl⟩, θ, h0, h1, hθ⟩
  intro l hli hlz hseg
  rw [openSegment_eq_image_lineMap] at hseg
  obtain ⟨t, ht, hl⟩ := hseg
  have hl' : ∀ n : Fin 2, (cf l).1 n = (cf i).1 n + (t * θ) * ((cf j).1 n - (cf i).1 n) := by
    intro n
    have := congrArg (fun x : P => x n) hl
    simp only [AffineMap.lineMap_apply_module] at this
    rw [← this]
    simp [hθ n]
    ring
  have htθ : 0 < t * θ := mul_pos ht.1 h0
  have hle := hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hli, t * θ, htθ, by
    nlinarith [ht.2], hl'⟩)
  rw [val z θ h0 hθ, val l _ htθ hl'] at hle
  have : t * θ < θ := by nlinarith [ht.2]
  nlinarith

/-- The robots of the configuration `cf` relative to `p`. -/
def relA {k : ℕ} (cf : Fin k → P × Fin 3) (p : P) : Set (ℝ × ℝ) :=
  Set.range (fun j => ((cf j).1 0 - p 0, (cf j).1 1 - p 1))

/-- A move good among the seen robots is good among all robots. -/
theorem Gd.to_all {k : ℕ} {cf : Fin k → P × Fin 3} {i : Fin k} {u v : ℝ}
    (h : Gd (rel (cf i).1 (gv cf i)) u v) : Gd (relA cf (cf i).1) u v := by
  refine h.all ?_
  rintro _ ⟨j, rfl⟩ hb
  have hne : (cf j).1 ≠ (cf i).1 := fun h => hb (by simp [h])
  obtain ⟨z, hzi, hz, θ, h0, h1, hθ⟩ := nearest cf i j hne
  refine ⟨_, ⟨cf z, hz, rfl⟩, ?_, θ⁻¹, (one_le_inv₀ h0).2 h1, ?_⟩
  · intro h'
    have e0 : (cf z).1 0 - (cf i).1 0 = 0 := congrArg Prod.fst h'
    have e1 : (cf z).1 1 - (cf i).1 1 = 0 := congrArg Prod.snd h'
    rw [hθ, add_sub_cancel_left] at e0 e1
    exact hne (P_ext (sub_eq_zero.1 ((mul_eq_zero.1 e0).resolve_left h0.ne'))
      (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left h0.ne')))
  · dsimp only
    rw [hθ, hθ, add_sub_cancel_left, add_sub_cancel_left, inv_mul_cancel_left₀ h0.ne',
      inv_mul_cancel_left₀ h0.ne']

/-! ## One step of a mobility run -/

/-- **What one event does to robot `i`** in a run with mobility faults. -/
theorem mstep {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (d : Assemble.PlaneEvents.MobilityData n) (adv : sys.Adv) (t : ℕ)
    (s : Assemble.PlaneEvents.EState sys S) (e : Assemble.PlaneEvents.Ev n sys.Pos) (i : Fin n) :
    ((s.mrun alg paths d adv t e).seen i = s.seen i ∧
      (s.mrun alg paths d adv t e).phase i = s.phase i ∧
      ¬ (e = .compute i ∧ ∃ a cf, s.phase i = .looked a cf)) ∨
    (e = .look i ∧ s.phase i = .idle ∧ (s.mrun alg paths d adv t e).seen i = s.seen i ∧
      (s.mrun alg paths d adv t e).phase i = .looked adv s.seen) ∨
    (e = .compute i ∧ ∃ a cf, s.phase i = .looked a cf ∧
      ((s.mrun alg paths d adv t e).seen i).1 = (s.seen i).1 ∧
      ((s.mrun alg paths d adv t e).seen i).2 = paths.write (sys.look a cf i) (s.seen i).2
        (alg.compute (s.conf i).2 (sys.look a cf i)).2.1 ∧
      (s.mrun alg paths d adv t e).phase i =
        .moving (sys.move a cf i (alg.compute (s.conf i).2 (sys.look a cf i)).2.2)) ∨
    (∃ y q, s.phase i = .moving y ∧ paths.on (s.seen i).1 y q ∧
      (s.mrun alg paths d adv t e).seen i = (q, (s.seen i).2) ∧
      (s.mrun alg paths d adv t e).phase i = .moving y) ∨
    (∃ y, s.phase i = .moving y ∧ (s.mrun alg paths d adv t e).seen i = (y, (s.seen i).2) ∧
      (s.mrun alg paths d adv t e).phase i = .idle) ∨
    (∃ y, s.phase i = .moving y ∧ i ∈ d.faulty ∧
      (s.mrun alg paths d adv t e).seen i = s.seen i ∧
      (s.mrun alg paths d adv t e).phase i = .idle) := by
  classical
  rcases e with _ | j | j | ⟨j, q⟩ | j
  · exact Or.inl ⟨rfl, rfl, fun h => by cases h.1⟩
  · by_cases hij : i = j
    · subst hij
      rcases hp : s.phase i with _ | ⟨a, cf⟩ | y
      · refine Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩) <;>
          simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp,
            Assemble.PlaneEvents.EState.seen]
      all_goals
        refine Or.inl ⟨?_, ?_, fun h => by cases h.1⟩ <;>
          simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp,
            Assemble.PlaneEvents.EState.seen]
    · refine Or.inl ⟨?_, ?_, fun h => by cases h.1⟩ <;>
        rcases hp : s.phase j with _ | ⟨a, cf⟩ | y <;>
        simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp,
          Assemble.PlaneEvents.EState.seen, Function.update_of_ne hij]
  · by_cases hij : i = j
    · subst hij
      rcases hp : s.phase i with _ | ⟨a, cf⟩ | y
      · refine Or.inl ⟨?_, ?_, fun h => by obtain ⟨-, a, cf, h⟩ := h; cases h⟩ <;>
          simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp,
            Assemble.PlaneEvents.EState.seen]
      · refine Or.inr (Or.inr (Or.inl ⟨rfl, a, cf, rfl, ?_, ?_, ?_⟩)) <;>
          simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp,
            Assemble.PlaneEvents.EState.seen, Assemble.PlaneEvents.conf_update_self]
      · refine Or.inl ⟨?_, ?_, fun h => by obtain ⟨-, a, cf, h⟩ := h; cases h⟩ <;>
          simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp,
            Assemble.PlaneEvents.EState.seen]
    · refine Or.inl ⟨?_, ?_, fun h => hij (by have := h.1; injection this with h; exact h.symm)⟩ <;>
        rcases hp : s.phase j with _ | ⟨a, cf⟩ | y <;>
        simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp,
          Assemble.PlaneEvents.EState.seen, Function.update_of_ne hij,
          Assemble.PlaneEvents.conf_update_ne hij]
  · by_cases hj : d.Immobile t j
    · exact Or.inl ⟨by simp [Assemble.PlaneEvents.EState.mrun, hj],
        by simp [Assemble.PlaneEvents.EState.mrun, hj], fun h => by cases h.1⟩
    by_cases hij : i = j
    · subst hij
      rcases hp : s.phase i with _ | ⟨a, cf⟩ | y
      · refine Or.inl ⟨?_, ?_, fun h => by cases h.1⟩ <;>
          simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp, hj,
            Assemble.PlaneEvents.EState.seen]
      · refine Or.inl ⟨?_, ?_, fun h => by cases h.1⟩ <;>
          simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp, hj,
            Assemble.PlaneEvents.EState.seen]
      · by_cases ho : paths.on (s.conf i).1.1 y q
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨y, q, rfl, ho, ?_, ?_⟩))) <;>
            simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp, hj, ho,
              Assemble.PlaneEvents.EState.seen, Assemble.PlaneEvents.conf_update_self]
        · refine Or.inl ⟨?_, ?_, fun h => by cases h.1⟩ <;>
            simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp, hj, ho,
              Assemble.PlaneEvents.EState.seen]
    · refine Or.inl ⟨?_, ?_, fun h => by cases h.1⟩ <;>
        rcases hp : s.phase j with _ | ⟨a, cf⟩ | y <;>
        simp only [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp, hj,
          Assemble.PlaneEvents.EState.seen, ite_false] <;>
        split_ifs <;> simp [Assemble.PlaneEvents.conf_update_ne hij]
  · by_cases hij : i = j
    · subst hij
      rcases hp : s.phase i with _ | ⟨a, cf⟩ | y
      · refine Or.inl ⟨?_, ?_, fun h => by cases h.1⟩ <;>
          simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp,
            Assemble.PlaneEvents.EState.seen]
      · refine Or.inl ⟨?_, ?_, fun h => by cases h.1⟩ <;>
          simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp,
            Assemble.PlaneEvents.EState.seen]
      · by_cases hj : d.Immobile t i
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨y, rfl, hj.1, ?_, ?_⟩)))) <;>
            simp [Assemble.PlaneEvents.EState.mrun, hp, hj, Assemble.PlaneEvents.EState.seen]
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, rfl, ?_, ?_⟩)))) <;>
            simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp, hj,
              Assemble.PlaneEvents.EState.seen, Assemble.PlaneEvents.conf_update_self]
    · refine Or.inl ⟨?_, ?_, fun h => by cases h.1⟩ <;>
        by_cases hj : d.Immobile t j <;>
        rcases hp : s.phase j with _ | ⟨a, cf⟩ | y <;>
        simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp, hj,
          Assemble.PlaneEvents.EState.seen, Function.update_of_ne hij,
          Assemble.PlaneEvents.conf_update_ne hij]

/-! ## Traces: the runs of the program without the engine -/

/-- The phase of a robot, with the configuration it saw. -/
inductive Pha (k : ℕ) where
  /-- waiting -/
  | idle : Pha k
  /-- holding a snapshot -/
  | looked (cf : Fin k → P × Fin 3) : Pha k
  /-- moving to a point -/
  | moving (y : P) : Pha k

/-- A **trace** of the program: positions, colours and phases over time, with the steps the rule
and the mobility faults allow.  Every admitted mobility run gives one (`Tr.ofRun`). -/
structure Tr (k : ℕ) where
  /-- positions and colours -/
  C : ℕ → Fin k → P × Fin 3
  /-- phases -/
  Ph : ℕ → Fin k → Pha k
  /-- the event is the *Look* of the robot -/
  lk : ℕ → Fin k → Prop
  /-- the robot completes a cycle -/
  cp : ℕ → Fin k → Prop
  /-- the robots with a mobility fault -/
  faulty : Set (Fin k)
  col0 : ∀ i, (C 0 i).2 = 0
  ph0 : ∀ i, Ph 0 i = .idle
  inj0 : ∀ i j, i ≠ j → (C 0 i).1 ≠ (C 0 j).1
  lk_uniq : ∀ t i j, lk t i → lk t j → i = j
  look_step : ∀ t i, lk t i → Ph t i = .idle → Ph (t + 1) i = .looked (C t)
  cp_step : ∀ t i, cp t i → (∃ y, Ph t i = .moving y) ∧ Ph (t + 1) i = .idle
  step : ∀ t i,
    (C (t + 1) i = C t i ∧ Ph (t + 1) i = Ph t i) ∨
    (lk t i ∧ Ph t i = .idle ∧ C (t + 1) i = C t i ∧ Ph (t + 1) i = .looked (C t)) ∨
    (∃ cf q τ, Ph t i = .looked cf ∧ (C (t + 1) i).1 = (C t i).1 ∧
      Spec (cf i).1 (cf i).2 (gv cf i) (C (t + 1) i).2 q ∧
      Ph (t + 1) i = .moving (stopPoint (cf i).1 q τ 1)) ∨
    (∃ y q, Ph t i = .moving y ∧ q ∈ segment ℝ (C t i).1 y ∧ C (t + 1) i = (q, (C t i).2) ∧
      Ph (t + 1) i = .moving y) ∨
    (∃ y, Ph t i = .moving y ∧ C (t + 1) i = (y, (C t i).2) ∧ Ph (t + 1) i = .idle) ∨
    (∃ y, Ph t i = .moving y ∧ i ∈ faulty ∧ C (t + 1) i = C t i ∧ Ph (t + 1) i = .idle)

namespace Tr

variable {k : ℕ} (T : Tr k)

/-- The abscissa of robot `i` at time `t`. -/
noncomputable abbrev X (t : ℕ) (i : Fin k) : ℝ := (T.C t i).1 0
/-- The height of robot `i` at time `t`. -/
noncomputable abbrev Y (t : ℕ) (i : Fin k) : ℝ := (T.C t i).1 1
/-- The colour of robot `i` at time `t`. -/
abbrev c (t : ℕ) (i : Fin k) : Fin 3 := (T.C t i).2

/-- Robot `i` looks at time `s` and its rule answers with a move. -/
def Dec (s : ℕ) (i : Fin k) : Prop :=
  T.lk s i ∧ T.c s i = 0 ∧ ¬ Blk (T.C s i).1 (gv (T.C s) i) ∧ ¬ Lon (T.C s i).1 (gv (T.C s) i) ∧
    Endp (T.C s i).1 (gv (T.C s) i)

/-- Robot `i` is `Off` at time `s` and sees only robots North of it. -/
def LonT (s : ℕ) (i : Fin k) : Prop := T.c s i = 0 ∧ Lon (T.C s i).1 (gv (T.C s) i)

/-- At time `t` robot `i` stands at its start plus `(u, v)`, a part (possibly none) of the good
move it decided at time `s`. -/
def Move (t : ℕ) (i : Fin k) (s : ℕ) (u v : ℝ) : Prop :=
  s < t ∧ T.Dec s i ∧ T.X t i = T.X 0 i + u ∧ T.Y t i = T.Y 0 i + v ∧
    ((u = 0 ∧ v = 0) ∨ Gd (relA (T.C s) (T.C 0 i).1) u v)

/-- What the past of robot `i` tells about its state at time `t`. -/
def Track (t : ℕ) (i : Fin k) : Prop :=
  (∀ cf, T.Ph t i = .looked cf → ∃ s < t, T.lk s i ∧ cf = T.C s ∧ T.C s i = T.C t i) ∧
  ((T.c t i = 0 ∧ (T.C t i).1 = (T.C 0 i).1 ∧ ∀ y, T.Ph t i = .moving y → y = (T.C t i).1) ∨
   (T.c t i = 2 ∧ (T.C t i).1 = (T.C 0 i).1 ∧ (∃ s < t, T.LonT s i) ∧
      ∀ y, T.Ph t i = .moving y → y = (T.C t i).1) ∨
   (T.c t i = 1 ∧ ∃ s y τ, T.Ph t i = .moving y ∧ 0 ≤ τ ∧ τ ≤ 1 ∧
      Gd (relA (T.C s) (T.C 0 i).1) (y 0 - T.X 0 i) (y 1 - T.Y 0 i) ∧
      T.Move t i s (τ * (y 0 - T.X 0 i)) (τ * (y 1 - T.Y 0 i))) ∨
   (T.c t i ≠ 0 ∧ (∃ s u v, T.Move t i s u v ∧ (i ∉ T.faulty → v < 0)) ∧
      ∀ y, T.Ph t i = .moving y → y = (T.C t i).1))

/-- Exhaustion of the three colours: every `c : Fin 3` is `0`, `1` or `2`. -/
theorem f3 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

/-- Stopping from `p` towards the same point `p` (with travel parameter `τ` and speed limit `1`)
gives `p` itself. -/
theorem stop_self (p : P) (τ : ℝ) : stopPoint p p τ 1 = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- A point `z` on the real segment from `p` to `q` is a convex combination of the endpoints:
there is `τ` with `0 ≤ τ ≤ 1` such that, coordinate by coordinate, `z n = p n + τ * (q n - p n)`. -/
theorem seg_param {p q z : P} (h : z ∈ segment ℝ p q) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ ∀ n : Fin 2, z n = p n + τ * (q n - p n) := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨τ, h, rfl⟩ := h
  refine ⟨τ, h.1, h.2, fun n => ?_⟩
  simp [AffineMap.lineMap_apply_module]
  ring

/-- For distinct endpoints `q ≠ p`, the stopped point `stopPoint p q τ 1` is a strictly positive
fraction `σ ≤ 1` of the way from `p` towards `q`: there is `σ` with `0 < σ ≤ 1` and
`stopPoint p q τ 1 n = p n + σ * (q n - p n)` for every coordinate `n`. -/
theorem stop_param {p q : P} (h : q ≠ p) (τ : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ n : Fin 2, stopPoint p q τ 1 n = p n + σ * (q n - p n) := by
  obtain ⟨σ, h0, h1, hσ⟩ := seg_param (stopPoint_mem_segment p q τ 1)
  refine ⟨σ, lt_of_le_of_ne h0 fun h0' => ?_, h1, hσ⟩
  have e : stopPoint p q τ 1 = p := P_ext (by rw [hσ, ← h0']; ring) (by rw [hσ, ← h0']; ring)
  rcases stopPoint_reaches_or_far p q τ 1 with h2 | h2
  · exact h (h2.symm.trans e)
  · rw [e, dist_self] at h2; linarith

variable {T}

/-- A move record persists over one step when the robot's position is unchanged: if
`T.Move t i s u v` holds (the move decided at time `s` with displacement `(u, v)`) and the first
component of `(T.C (t + 1) i)` equals that of `(T.C t i)`, then `T.Move (t + 1) i s u v` holds
with the same decision time `s` and displacement. -/
theorem Move.keep {t : ℕ} {i : Fin k} {s : ℕ} {u v : ℝ} (h : T.Move t i s u v)
    (hC : (T.C (t + 1) i).1 = (T.C t i).1) : T.Move (t + 1) i s u v := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨by omega, b, ?_, ?_, e⟩
  · show (T.C (t + 1) i).1 0 = _; rw [hC]; exact c
  · show (T.C (t + 1) i).1 1 = _; rw [hC]; exact d

/-- Lemma 5.4: every robot has the record of its one move at every time. -/
theorem track (t : ℕ) (i : Fin k) : T.Track t i := by
  induction t with
  | zero =>
    refine ⟨fun cf h => ?_, Or.inl ⟨T.col0 i, rfl, fun y h => ?_⟩⟩ <;>
      rw [T.ph0 i] at h <;> cases h
  | succ t ih =>
    obtain ⟨hL, hS⟩ := ih
    -- a step that keeps position and colour and leaves no pending target
    have keep : T.C (t + 1) i = T.C t i → (∀ y, T.Ph (t + 1) i = .moving y → T.Ph t i = .moving y) →
        ((∃ y, T.Ph t i = .moving y) → T.Ph (t + 1) i = T.Ph t i ∨ i ∈ T.faulty) →
        ((T.c (t+1) i = 0 ∧ (T.C (t+1) i).1 = (T.C 0 i).1 ∧
            ∀ y, T.Ph (t+1) i = .moving y → y = (T.C (t+1) i).1) ∨
         (T.c (t+1) i = 2 ∧ (T.C (t+1) i).1 = (T.C 0 i).1 ∧ (∃ s < t+1, T.LonT s i) ∧
            ∀ y, T.Ph (t+1) i = .moving y → y = (T.C (t+1) i).1) ∨
         (T.c (t+1) i = 1 ∧ ∃ s y τ, T.Ph (t+1) i = .moving y ∧ 0 ≤ τ ∧ τ ≤ 1 ∧
            Gd (relA (T.C s) (T.C 0 i).1) (y 0 - T.X 0 i) (y 1 - T.Y 0 i) ∧
            T.Move (t+1) i s (τ * (y 0 - T.X 0 i)) (τ * (y 1 - T.Y 0 i))) ∨
         (T.c (t+1) i ≠ 0 ∧ (∃ s u v, T.Move (t+1) i s u v ∧ (i ∉ T.faulty → v < 0)) ∧
            ∀ y, T.Ph (t+1) i = .moving y → y = (T.C (t+1) i).1)) := by
      intro hC hP hF
      have hc : T.c (t + 1) i = T.c t i := by show (T.C (t + 1) i).2 = _; rw [hC]
      rw [hc, hC]
      rcases hS with ⟨a, b, d⟩ | ⟨a, b, ⟨s, hs, e⟩, d⟩ | ⟨a, s, y, τ, p, h0, h1, g, m⟩ |
        ⟨a, ⟨s, u, v, m, f⟩, d⟩
      · exact Or.inl ⟨a, b, fun y h => d y (hP y h)⟩
      · exact Or.inr (Or.inl ⟨a, b, ⟨s, by omega, e⟩, fun y h => d y (hP y h)⟩)
      · rcases hF ⟨y, p⟩ with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨a, s, y, τ, h.trans p, h0, h1, g, m.keep (by rw [hC])⟩))
        · by_cases hq : T.Ph (t + 1) i = T.Ph t i
          · exact Or.inr (Or.inr (Or.inl
              ⟨a, s, y, τ, hq.trans p, h0, h1, g, m.keep (by rw [hC])⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨by rw [a]; decide,
              ⟨s, _, _, m.keep (by rw [hC]), fun h' => absurd h h'⟩, fun z hz => ?_⟩))
            exact absurd (hz.trans (hP z hz).symm) hq
      · exact Or.inr (Or.inr (Or.inr ⟨a, ⟨s, u, v, m.keep (by rw [hC]), f⟩,
          fun y h => d y (hP y h)⟩))
    rcases T.step t i with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨cf, q, τ, h1, h2, h3, h4⟩ |
      ⟨y, q, h1, h2, h3, h4⟩ | ⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3, h4⟩
    · refine ⟨fun cf h => ?_, keep h1 (fun y h => by rw [← h2]; exact h) fun _ => Or.inl h2⟩
      obtain ⟨s, a, b, e, f⟩ := hL cf (h2 ▸ h)
      exact ⟨s, by omega, b, e, f.trans h1.symm⟩
    · refine ⟨fun cf h => ?_, keep h3 (fun y h => by rw [h4] at h; cases h)
        fun ⟨y, h⟩ => by rw [h2] at h; cases h⟩
      rw [h4] at h
      cases h
      exact ⟨t, by omega, h1, rfl, h3.symm⟩
    · refine ⟨fun cf h => (by rw [h4] at h; cases h), ?_⟩
      obtain ⟨s, hs, hl, rfl, hC⟩ := hL cf h1
      rw [hC] at h3 h4
      have hc : (T.C t i).2 = T.c t i := rfl
      rw [hc] at h3
      rcases h3 with ⟨a, b, -⟩ | ⟨a, b, d, e, f⟩ | ⟨a, b, d, e, f, g⟩
      · rw [b, stop_self] at h4
        have hC' : T.C (t + 1) i = T.C t i := Prod.ext h2 a
        have hm : ∀ y, T.Ph (t + 1) i = .moving y → y = (T.C (t + 1) i).1 := fun y h => by
          rw [h4] at h; cases h; exact h2.symm
        have hc' : T.c (t + 1) i = T.c t i := a
        rcases hS with ⟨a, b, d⟩ | ⟨a, b, ⟨s', hs', e⟩, d⟩ | ⟨a, s, y, τ, p, -⟩ |
          ⟨a, ⟨s', u, v, m, f⟩, d⟩
        · exact Or.inl ⟨hc'.trans a, h2.trans b, hm⟩
        · exact Or.inr (Or.inl ⟨hc'.trans a, h2.trans b, ⟨s', by omega, e⟩, hm⟩)
        · rw [h1] at p; cases p
        · exact Or.inr (Or.inr (Or.inr ⟨by rw [hc']; exact a, ⟨s', u, v, m.keep h2, f⟩, hm⟩))
      · rw [f, stop_self] at h4
        have hm : ∀ y, T.Ph (t + 1) i = .moving y → y = (T.C (t + 1) i).1 := fun y h => by
          rw [h4] at h; cases h; exact h2.symm
        rcases hS with ⟨a, b', -⟩ | ⟨a', -⟩ | ⟨a, s, y, τ, p, -⟩ | ⟨a', ⟨s', u, v, m, f⟩, -⟩
        · refine Or.inr (Or.inl ⟨e, h2.trans b', ⟨s, by omega, ?_, ?_⟩, hm⟩)
          · show (T.C s i).2 = 0; rw [hC]; exact a
          · rw [hC]; exact d a
        · exact absurd a' a
        · rw [h1] at p; cases p
        · refine Or.inr (Or.inr (Or.inr ⟨?_, ⟨s', u, v, m.keep h2, f⟩, hm⟩))
          show (T.C (t + 1) i).2 ≠ 0
          rw [e]; decide
      · rcases hS with ⟨a, b', -⟩ | ⟨a', -⟩ | ⟨a', -⟩ | ⟨a', -⟩
        · have hne : q ≠ (T.C t i).1 := by
            rintro rfl
            have := g.1
            simp at this
          obtain ⟨σ, σ0, σ1, hσ⟩ := stop_param hne τ
          have hg : Gd (relA (T.C s) (T.C 0 i).1) (q 0 - T.X 0 i) (q 1 - T.Y 0 i) := by
            have g' := Gd.to_all (cf := T.C s) (i := i) (u := q 0 - (T.C t i).1 0)
              (v := q 1 - (T.C t i).1 1) (by rw [hC]; exact g)
            rw [hC, b'] at g'
            exact g'
          refine Or.inr (Or.inr (Or.inl ⟨f, s, _, 0, h4, le_rfl, zero_le_one, ?_, ?_⟩))
          · have := hg.scale σ0 σ1
            rw [hσ, hσ, b']
            simpa using this
          · refine ⟨by omega, ⟨hl, ?_, ?_, ?_, ?_⟩, ?_, ?_, Or.inl ⟨by ring, by ring⟩⟩
            · show (T.C s i).2 = 0; rw [hC]; exact a
            · rw [hC]; exact b
            · rw [hC]; exact d
            · rw [hC]; exact e
            · show (T.C (t + 1) i).1 0 = _; rw [h2, b']; ring
            · show (T.C (t + 1) i).1 1 = _; rw [h2, b']; ring
        all_goals
          rw [a] at a'
          exact absurd a' (by decide)
    · refine ⟨fun cf h => (by rw [h4] at h; cases h), ?_⟩
      by_cases hy : y = (T.C t i).1
      · have hq : q = (T.C t i).1 := by
          rw [hy, segment_same] at h2; exact h2
        have hC : T.C (t + 1) i = T.C t i := by rw [h3, hq]
        exact keep hC (fun z h => by rw [h4] at h; cases h; exact h1)
          fun _ => Or.inl (h4.trans h1.symm)
      · rcases hS with ⟨-, -, d⟩ | ⟨-, -, -, d⟩ | ⟨a, s, y', τ, p, t0, t1, g, m⟩ | ⟨-, -, d⟩
        · exact absurd (d y h1) hy
        · exact absurd (d y h1) hy
        · rw [h1] at p; cases p
          obtain ⟨σ, σ0, σ1, hσ⟩ := seg_param h2
          obtain ⟨m1, m2, m3, m4, m5⟩ := m
          have m3' : (T.C t i).1 0 = _ := m3
          have m4' : (T.C t i).1 1 = _ := m4
          have e0 : 0 ≤ τ + σ * (1 - τ) := by nlinarith
          have e1 : τ + σ * (1 - τ) ≤ 1 := by nlinarith
          refine Or.inr (Or.inr (Or.inl ⟨?_, s, y, τ + σ * (1 - τ), h4, e0, e1, g,
            by omega, m2, ?_, ?_, ?_⟩))
          · show (T.C (t + 1) i).2 = 1; rw [h3]; exact a
          · show (T.C (t + 1) i).1 0 = _
            rw [h3]; show q 0 = _
            rw [hσ, m3']; ring
          · show (T.C (t + 1) i).1 1 = _
            rw [h3]; show q 1 = _
            rw [hσ, m4']; ring
          · rcases e0.eq_or_lt with h | h
            · left; rw [← h]; constructor <;> ring
            · exact Or.inr (g.scale h e1)
        · exact absurd (d y h1) hy
    · refine ⟨fun cf h => (by rw [h3] at h; cases h), ?_⟩
      have hm : ∀ z, T.Ph (t + 1) i = .moving z → z = (T.C (t + 1) i).1 := fun z h => by
        rw [h3] at h; cases h
      have hc : T.c (t + 1) i = T.c t i := by show (T.C (t + 1) i).2 = _; rw [h2]
      have hp : (T.C (t + 1) i).1 = y := by rw [h2]
      rcases hS with ⟨a, b, d⟩ | ⟨a, b, ⟨s, hs, e⟩, d⟩ | ⟨a, s, y', τ, p, t0, t1, g, m⟩ |
        ⟨a, ⟨s, u, v, m, f⟩, d⟩
      · exact Or.inl ⟨hc.trans a, hp.trans ((d y h1).trans b), hm⟩
      · exact Or.inr (Or.inl ⟨hc.trans a, hp.trans ((d y h1).trans b), ⟨s, by omega, e⟩, hm⟩)
      · rw [h1] at p; cases p
        refine Or.inr (Or.inr (Or.inr ⟨by rw [hc, a]; decide,
          ⟨s, _, _, ⟨by have := m.1; omega, m.2.1, ?_, ?_, Or.inr g⟩, fun _ => g.1⟩, hm⟩))
        · show (T.C (t + 1) i).1 0 = _; rw [hp]; ring
        · show (T.C (t + 1) i).1 1 = _; rw [hp]; ring
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [hc]; exact a,
          ⟨s, u, v, m.keep (hp.trans (d y h1)), f⟩, hm⟩))
    · exact ⟨fun cf h => (by rw [h4] at h; cases h),
        keep h3 (fun z h => by rw [h4] at h; cases h) fun _ => Or.inr h2⟩

/-- Colours do not decrease in one step: for robot `i`, `T.c t i ≤ T.c (t + 1) i` in the order
of `Fin 3` (`0` = `Off`, `1` = `Transit`, `2` = `Final`). -/
theorem c_step (t : ℕ) (i : Fin k) : T.c t i ≤ T.c (t + 1) i := by
  have h0 : ∀ c d : Fin 3, d = c → c ≤ d := by decide
  rcases T.step t i with ⟨h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨cf, q, τ, h1, -, h3, -⟩ |
      ⟨y, q, -, -, h1, -⟩ | ⟨y, -, h1, -⟩ | ⟨y, -, -, h1, -⟩
  · exact h0 _ _ (by show (T.C (t + 1) i).2 = _; rw [h1])
  · exact h0 _ _ (by show (T.C (t + 1) i).2 = _; rw [h1])
  · obtain ⟨s, -, -, rfl, hC⟩ := (track t i).1 cf h1
    rw [hC] at h3
    rcases h3 with ⟨a, -⟩ | ⟨-, -, -, a, -⟩ | ⟨a, -⟩
    · exact h0 _ _ a
    · show T.c t i ≤ (T.C (t + 1) i).2
      rw [a]; exact Fin.le_last _
    · show (T.C t i).2 ≤ _
      rw [a]; exact Fin.zero_le _
  · exact h0 _ _ (by show (T.C (t + 1) i).2 = _; rw [h1])
  · exact h0 _ _ (by show (T.C (t + 1) i).2 = _; rw [h1])
  · exact h0 _ _ (by show (T.C (t + 1) i).2 = _; rw [h1])

/-- Colours are monotone in time: if `s ≤ t`, then `T.c s i ≤ T.c t i` for robot `i`. -/
theorem c_mono (i : Fin k) {s t : ℕ} (h : s ≤ t) : T.c s i ≤ T.c t i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (c_step _ i)

/-- Once `Final`: if `s ≤ t` and `T.c s i = 2`, then `T.c t i = 2` as well, since `2` is the
largest colour and colours are monotone (`c_mono`). -/
theorem fin_mono (i : Fin k) {s t : ℕ} (h : s ≤ t) (hs : T.c s i = 2) : T.c t i = 2 := by
  have := c_mono (T := T) i h
  rw [hs] at this
  exact le_antisymm (Fin.le_last _) this

theorem off_mono (i : Fin k) {s t : ℕ} (h : s ≤ t) (hs : T.c t i = 0) : T.c s i = 0 := by
  have := c_mono (T := T) i h
  rw [hs] at this
  exact le_antisymm this (Fin.zero_le _)

/-- A coloured robot without a pending move never moves again. -/
theorem rest_step {t : ℕ} {i : Fin k} (h0 : T.c t i ≠ 0)
    (h : ∀ y, T.Ph t i = .moving y → y = (T.C t i).1) :
    (T.C (t + 1) i).1 = (T.C t i).1 ∧ T.c (t + 1) i ≠ 0 ∧
      ∀ y, T.Ph (t + 1) i = .moving y → y = (T.C (t + 1) i).1 := by
  have h0' : T.c (t + 1) i ≠ 0 := fun h' => h0 (off_mono i (Nat.le_succ t) h')
  rcases T.step t i with ⟨h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨cf, q, τ, h1, h2, h3, h4⟩ |
      ⟨y, q, h1, h2, h3, h4⟩ | ⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3, h4⟩
  · exact ⟨by rw [h1], h0', fun y hy => by rw [h1]; exact h y (h2 ▸ hy)⟩
  · exact ⟨by rw [h1], h0', fun y hy => by rw [h2] at hy; cases hy⟩
  · obtain ⟨s, -, -, rfl, hC⟩ := (track t i).1 cf h1
    rw [hC] at h3 h4
    have hq : q = (T.C t i).1 := by
      rcases h3 with ⟨-, a, -⟩ | ⟨-, -, -, -, a⟩ | ⟨a, -⟩
      · exact a
      · exact a
      · exact absurd a h0
    rw [hq, stop_self] at h4
    exact ⟨h2, h0', fun y hy => by rw [h4] at hy; cases hy; exact h2.symm⟩
  · have hy := h y h1
    have hq : q = (T.C t i).1 := by rw [hy, segment_same] at h2; exact h2
    refine ⟨by rw [h3]; exact hq, h0', fun z hz => ?_⟩
    rw [h4] at hz; cases hz
    rw [h3]; exact hy.trans hq.symm
  · exact ⟨by rw [h2]; exact h y h1, h0', fun z hz => by rw [h3] at hz; cases hz⟩
  · exact ⟨by rw [h3], h0', fun z hz => by rw [h4] at hz; cases hz⟩

theorem rest_keep {t : ℕ} {i : Fin k} (h0 : T.c t i ≠ 0)
    (h : ∀ y, T.Ph t i = .moving y → y = (T.C t i).1) {t' : ℕ} (ht : t ≤ t') :
    (T.C t' i).1 = (T.C t i).1 ∧ T.c t' i ≠ 0 ∧
      ∀ y, T.Ph t' i = .moving y → y = (T.C t' i).1 := by
  induction ht with
  | refl => exact ⟨rfl, h0, h⟩
  | step _ ih =>
    obtain ⟨a, b, d⟩ := rest_step ih.2.1 ih.2.2
    exact ⟨a.trans ih.1, b, d⟩

theorem rest_from {t : ℕ} {i : Fin k} (h0 : T.c t i ≠ 0)
    (h : ∀ y, T.Ph t i = .moving y → y = (T.C t i).1) {t' : ℕ} (ht : t ≤ t') :
    (T.C t' i).1 = (T.C t i).1 := by
  exact (rest_keep h0 h ht).1

/-- **A `Final` robot never moves.** -/
theorem fin_static {t t' : ℕ} {i : Fin k} (h : T.c t i = 2) (ht : t ≤ t') :
    (T.C t' i).1 = (T.C t i).1 := by
  refine rest_from (by rw [h]; decide) ?_ ht
  rcases (track t i).2 with ⟨a, -⟩ | ⟨-, -, -, d⟩ | ⟨a, -⟩ | ⟨-, -, d⟩
  · rw [h] at a; exact absurd a (by decide)
  · exact d
  · rw [h] at a; exact absurd a (by decide)
  · exact d

theorem off_start {t : ℕ} {i : Fin k} (h : T.c t i = 0) : (T.C t i).1 = (T.C 0 i).1 := by
  rcases (track t i).2 with ⟨-, a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
  · exact a
  · rw [h] at a; exact absurd a (by decide)
  · rw [h] at a; exact absurd a (by decide)
  · exact absurd h a

/-- A coloured robot has the record of a move. -/
theorem record {t : ℕ} {i : Fin k} (h : T.c t i ≠ 0) :
    (T.c t i = 2 ∧ (T.C t i).1 = (T.C 0 i).1 ∧ ∃ s < t, T.LonT s i) ∨
      ∃ s u v, T.Move t i s u v := by
  rcases (track t i).2 with ⟨a, -⟩ | ⟨a, b, d, -⟩ | ⟨-, s, y, τ, -, -, -, -, m⟩ | ⟨-, ⟨s, u, v, m, -⟩, -⟩
  · exact absurd a h
  · exact Or.inl ⟨a, b, d⟩
  · exact Or.inr ⟨s, _, _, m⟩
  · exact Or.inr ⟨s, u, v, m⟩

theorem record_correct {t : ℕ} {i : Fin k} (h : T.c t i = 2) (hi : i ∉ T.faulty) :
    ((T.C t i).1 = (T.C 0 i).1 ∧ ∃ s < t, T.LonT s i) ∨
      ∃ s u v, T.Move t i s u v ∧ v < 0 := by
  rcases (track t i).2 with ⟨a, -⟩ | ⟨a, b, d, -⟩ | ⟨a, -⟩ | ⟨-, ⟨s, u, v, m, f⟩, -⟩
  · rw [h] at a; exact absurd a (by decide)
  · exact Or.inl ⟨b, d⟩
  · rw [h] at a; exact absurd a (by decide)
  · exact Or.inr ⟨s, u, v, m, f hi⟩

theorem Move.v_le {t s : ℕ} {i : Fin k} {u v : ℝ} (m : T.Move t i s u v) : v ≤ 0 := by
  rcases m.2.2.2.2 with h | h
  · exact h.2.le
  · exact h.1.le

theorem Move.gd {t s : ℕ} {i : Fin k} {u v : ℝ} (m : T.Move t i s u v) (h : v < 0) :
    Gd (relA (T.C s) (T.C 0 i).1) u v := by
  rcases m.2.2.2.2 with h' | h'
  · exact absurd h'.2 h.ne
  · exact h'

theorem Move.start {t s : ℕ} {i : Fin k} {u v : ℝ} (m : T.Move t i s u v) :
    (T.C s i).1 = (T.C 0 i).1 := off_start m.2.1.2.1

theorem Y_le (t : ℕ) (i : Fin k) : T.Y t i ≤ T.Y 0 i := by
  by_cases h : T.c t i = 0
  · show (T.C t i).1 1 ≤ _; rw [off_start h]
  · rcases record h with ⟨-, h, -⟩ | ⟨s, u, v, m⟩
    · show (T.C t i).1 1 ≤ _; rw [h]
    · rw [m.2.2.2.1]; linarith [m.v_le]

/-! ## The invariant at the *Look* of a robot that decides to move -/

/-- No two robots share a point at time `t`. -/
def Inj (T : Tr k) (t : ℕ) : Prop := ∀ i j, i ≠ j → (T.C t i).1 ≠ (T.C t j).1

/-- When robot `i` decides at time `s`: the lower start lines are `Final` (Lemma 5.1), the robots
of its line are `Final` or at their start, and on one side of its line all robots are `Final`
(Lemma 5.2). -/
def K (T : Tr k) (s : ℕ) (i : Fin k) : Prop :=
  (∀ j, T.Y 0 j < T.Y 0 i → T.c s j = 2) ∧
  (∀ j, T.Y 0 j = T.Y 0 i → T.c s j = 2 ∨ (T.C s j).1 = (T.C 0 j).1) ∧
  ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧
    ∀ j, T.Y 0 j = T.Y 0 i → ς * T.X 0 j < ς * T.X 0 i → T.c s j = 2

/-- The induction hypothesis at time `s`. -/
def Hyp (T : Tr k) (s : ℕ) : Prop := Inj T s ∧ ∀ i, T.Dec s i → K T s i

theorem lon_low {s : ℕ} {i : Fin k} (hI : Inj T s) (h : T.LonT s i) {j : Fin k} (hj : j ≠ i) :
    T.Y 0 i < T.Y 0 j := by
  by_contra hlt
  obtain ⟨z, hzi, hz, θ, h0, h1, hθ⟩ := nearest (T.C s) i j (hI j i hj)
  have e1 := hθ 1
  have hs : (T.C s i).1 1 = T.Y 0 i := by rw [off_start h.1]
  have hle : (T.C s j).1 1 ≤ T.Y 0 j := Y_le s j
  refine hI z i hzi (h.2 _ hz ?_)
  rw [e1]
  nlinarith

/-- `Final` robots do not start above other robots. -/
theorem ord {t : ℕ} (IH : ∀ s < t, Hyp T s) {z m : Fin k} (hz : T.c t z = 2) (hm : T.c t m ≠ 2) :
    T.Y 0 z ≤ T.Y 0 m := by
  have hne : m ≠ z := fun h => hm (h ▸ hz)
  rcases record (T := T) (t := t) (i := z) (by rw [hz]; decide) with ⟨-, -, s, hs, hl⟩ | ⟨s, u, v, mv⟩
  · exact (lon_low (IH s hs).1 hl hne).le
  · by_contra h
    exact hm (fin_mono m mv.1.le (((IH s mv.1).2 z mv.2.1).1 m (not_le.1 h)))

/-- **General position in a run**: a robot that moved is collinear with no two robots that have
not moved since its *Look*. -/
theorem gen {t s : ℕ} {i a b : Fin k} {u v : ℝ} (m : T.Move t i s u v) (hv : v < 0)
    (hI : Inj T s) (hai : a ≠ i) (hab : a ≠ b) (ha : (T.C s a).1 = (T.C t a).1)
    (hb : (T.C s b).1 = (T.C t b).1) :
    (T.X t a - T.X t i) * (T.Y t b - T.Y t i) - (T.Y t a - T.Y t i) * (T.X t b - T.X t i) ≠ 0 := by
  have hs := m.start
  have h := (m.gd hv).general (a := ((T.C s a).1 0 - (T.C 0 i).1 0, (T.C s a).1 1 - (T.C 0 i).1 1))
    (b := ((T.C s b).1 0 - (T.C 0 i).1 0, (T.C s b).1 1 - (T.C 0 i).1 1)) ⟨a, rfl⟩ ⟨b, rfl⟩
    (by
      intro h
      apply hI a i hai
      rw [hs]
      exact P_ext (sub_eq_zero.1 (congrArg Prod.fst h)) (sub_eq_zero.1 (congrArg Prod.snd h)))
    (by
      intro h
      apply hI a b hab
      have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      dsimp only at h0 h1
      exact P_ext (by linarith) (by linarith))
  have e0 := m.2.2.1
  have e1 := m.2.2.2.1
  dsimp only at h
  rw [ha, hb] at h
  intro h'
  apply h
  rw [e0, e1] at h'
  linear_combination h'

/-- **Two simultaneous movers of a line** are not collinear with a third robot off the line that
has not moved since both *Looks*. -/
theorem par {t s s' : ℕ} {i j w : Fin k} {u v u' v' : ℝ} (m : T.Move t i s u v) (hv : v < 0)
    (m' : T.Move t j s' u' v') (hv' : v' < 0) (hij : i ≠ j) (hy : T.Y 0 i = T.Y 0 j)
    (hj : (T.C s j).1 = (T.C 0 j).1) (hi : (T.C s' i).1 = (T.C 0 i).1)
    (hw : (T.C s w).1 = (T.C t w).1) (hw' : (T.C s' w).1 = (T.C t w).1)
    (hwy : T.Y t w ≠ T.Y 0 i) :
    (T.X t w - T.X t i) * (T.Y t w - T.Y t j) - (T.Y t w - T.Y t i) * (T.X t w - T.X t j) ≠ 0 := by
  have hx : T.X 0 j - T.X 0 i ≠ 0 := fun h =>
    T.inj0 i j hij (P_ext (by have : T.X 0 j = T.X 0 i := by linarith
                              exact this.symm) hy)
  have h := Gd.two (h := T.X 0 j - T.X 0 i) (a1 := T.X t w - T.X 0 i) (a2 := T.Y t w - T.Y 0 i)
    (m.gd hv) (m'.gd hv') hx (sub_ne_zero.2 hwy)
    ⟨w, by dsimp only; rw [hw]⟩
    ⟨j, by dsimp only; rw [hj]; exact Prod.ext rfl (sub_eq_zero.2 hy.symm)⟩
    ⟨w, by dsimp only; rw [hw']; refine Prod.ext ?_ ?_
           · dsimp only; ring
           · dsimp only; rw [show (T.C 0 j).1 1 = T.Y 0 i from hy.symm]⟩
    ⟨i, by dsimp only; rw [hi]; refine Prod.ext ?_ ?_
           · dsimp only; ring
           · exact sub_eq_zero.2 hy⟩
  intro h'
  apply h
  rw [m.2.2.1, m.2.2.2.1, m'.2.2.1, m'.2.2.2.1] at h'
  rw [← hy] at h'
  linear_combination h'

/-- Two movers: one was `Final` at the *Look* of the other, or they are of one line and each saw
the other at its start. -/
theorem pairs {t s s' : ℕ} (IH : ∀ s < t, Hyp T s) {i j : Fin k} {u v u' v' : ℝ}
    (m : T.Move t i s u v) (m' : T.Move t j s' u' v') :
    T.c s j = 2 ∨ T.c s' i = 2 ∨ (T.Y 0 i = T.Y 0 j ∧ (T.C s j).1 = (T.C 0 j).1 ∧
      (T.C s' i).1 = (T.C 0 i).1) := by
  have k1 := (IH s m.1).2 i m.2.1
  have k2 := (IH s' m'.1).2 j m'.2.1
  rcases lt_trichotomy (T.Y 0 i) (T.Y 0 j) with h | h | h
  · exact Or.inr (Or.inl (k2.1 i h))
  · rcases k1.2.1 j h.symm with h1 | h1
    · exact Or.inl h1
    rcases k2.2.1 i h with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h, h1, h2⟩)
  · exact Or.inl (k1.1 j h)

/-- A mover does not meet a robot that has not moved since its *Look*. -/
theorem ne_static {t s : ℕ} {i j : Fin k} {u v : ℝ} (hI : Inj T s) (m : T.Move t i s u v)
    (hij : j ≠ i) (hj : (T.C s j).1 = (T.C t j).1) : (T.C t i).1 ≠ (T.C t j).1 := by
  intro h
  have e0 := m.2.2.1
  have e1 := m.2.2.2.1
  have hne : (T.C s j).1 ≠ (T.C 0 i).1 := by rw [← m.start]; exact hI j i hij
  rcases m.2.2.2.2 with ⟨rfl, rfl⟩ | g
  · apply hne
    rw [hj, ← h]
    exact P_ext (by simpa using e0) (by simpa using e1)
  · refine g.2.2.2.2.2.2 ((T.C s j).1 0 - (T.C 0 i).1 0, (T.C s j).1 1 - (T.C 0 i).1 1) ⟨j, rfl⟩
      ?_ ?_
    · intro h'
      exact hne (P_ext (sub_eq_zero.1 (congrArg Prod.fst h')) (sub_eq_zero.1 (congrArg Prod.snd h')))
    · dsimp only
      rw [hj, ← h]
      rw [show (T.C t i).1 0 = T.X 0 i + u from e0, show (T.C t i).1 1 = T.Y 0 i + v from e1]
      ring

/-- **No collision** (Lemma 5.5), from the invariant at the earlier times. -/
theorem inj_step {t : ℕ} (IH : ∀ s < t, Hyp T s) : Inj T t := by
  -- a coloured robot against an `Off` one
  have h1 : ∀ i j, i ≠ j → T.c t i ≠ 0 → T.c t j = 0 → (T.C t i).1 ≠ (T.C t j).1 := by
    intro i j hij hi hj
    rcases record hi with ⟨-, h, -⟩ | ⟨s, u, v, m⟩
    · rw [h, off_start hj]; exact T.inj0 i j hij
    · exact ne_static (IH s m.1).1 m hij.symm
        ((off_start (off_mono j m.1.le hj)).trans (off_start hj).symm)
  intro i j hij
  by_cases hi : T.c t i = 0
  · by_cases hj : T.c t j = 0
    · rw [off_start hi, off_start hj]; exact T.inj0 i j hij
    · exact (h1 j i hij.symm hj hi).symm
  by_cases hj : T.c t j = 0
  · exact h1 i j hij hi hj
  rcases record hi with ⟨-, h, s, hs, hl⟩ | ⟨s, u, v, m⟩
  · have low := lon_low (IH s hs).1 hl hij.symm
    rcases record hj with ⟨-, h', -⟩ | ⟨s', u', v', m'⟩
    · rw [h, h']; exact T.inj0 i j hij
    · have := ((IH s' m'.1).2 j m'.2.1).1 i low
      exact (ne_static (IH s' m'.1).1 m' hij (fin_static this m'.1.le).symm).symm
  rcases record hj with ⟨-, h', s', hs', hl'⟩ | ⟨s', u', v', m'⟩
  · have low := lon_low (IH s' hs').1 hl' hij
    have := ((IH s m.1).2 i m.2.1).1 j low
    exact ne_static (IH s m.1).1 m hij.symm (fin_static this m.1.le).symm
  rcases pairs IH m m' with h | h | ⟨hy, hsj, hsi⟩
  · exact ne_static (IH s m.1).1 m hij.symm (fin_static h m.1.le).symm
  · exact (ne_static (IH s' m'.1).1 m' hij (fin_static h m'.1.le).symm).symm
  intro h
  have x0 : T.X t i = T.X t j := congrArg (fun p : P => p 0) h
  have y0 : T.Y t i = T.Y t j := congrArg (fun p : P => p 1) h
  rw [m.2.2.1, m'.2.2.1] at x0
  rw [m.2.2.2.1, m'.2.2.2.1] at y0
  have hx : T.X 0 j - T.X 0 i ≠ 0 := fun h =>
    T.inj0 i j hij (P_ext (by have : T.X 0 j = T.X 0 i := by linarith
                              exact this.symm) hy)
  have hvv : v = v' := by linarith
  rcases m.v_le.eq_or_lt with hv | hv
  · have hv' : v' = 0 := by linarith
    have hu : u = 0 := by
      rcases m.2.2.2.2 with h | h
      · exact h.1
      · exact absurd hv h.1.ne
    have hu' : u' = 0 := by
      rcases m'.2.2.2.2 with h | h
      · exact h.1
      · exact absurd hv' h.1.ne
    apply hx; linarith
  · have g := m.gd hv
    have g' := m'.gd (hvv ▸ hv)
    have b1 := g.2.2.1 (T.X 0 j - T.X 0 i, 0)
      ⟨j, by dsimp only; rw [hsj]; exact Prod.ext rfl (sub_eq_zero.2 hy.symm)⟩ rfl hx
    have b2 := g'.2.2.1 (T.X 0 i - T.X 0 j, 0)
      ⟨i, by dsimp only; rw [hsi]; exact Prod.ext rfl (sub_eq_zero.2 hy)⟩ rfl
      (fun h => hx (by dsimp only at h; linarith))
    dsimp only at b1 b2
    rw [abs_sub_comm] at b2
    obtain ⟨u1, u2⟩ := abs_le.1 g.2.1
    obtain ⟨u3, u4⟩ := abs_le.1 g'.2.1
    have : |T.X 0 j - T.X 0 i| ≤ -v + -v' := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

/-- **The invariant at a deciding *Look*** (Lemmas 5.1, 5.2), from the invariant before. -/
theorem K_step {s : ℕ} (IH : ∀ s' < s, Hyp T s') (hI : Inj T s) {v : Fin k} (hD : T.Dec s v) :
    K T s v := by
  obtain ⟨-, hc, hB, -, hE⟩ := hD
  have hv : (T.C s v).1 = (T.C 0 v).1 := off_start hc
  have hv0 : T.X s v = T.X 0 v := congrArg (fun p : P => p 0) hv
  have hv1 : T.Y s v = T.Y 0 v := congrArg (fun p : P => p 1) hv
  -- `v` has not moved since any earlier time
  have hvs : ∀ s' ≤ s, (T.C s' v).1 = (T.C s v).1 := fun s' h =>
    (off_start (off_mono v h hc)).trans hv.symm
  have seen_fin : ∀ z, T.C s z ∈ gv (T.C s) v → T.Y s z < T.Y 0 v → T.c s z = 2 := by
    intro z hz h
    by_contra h'
    exact hB ⟨_, hz, by rw [← hv1] at h; exact h, h'⟩
  -- a robot of a lower line, or of the line and off it, cannot be hidden and not `Final`
  have low : ∀ m, T.Y s m < T.Y 0 v → T.c s m ≠ 2 → False := by
    intro m hy hm
    have hmv : m ≠ v := by rintro rfl; rw [hv1] at hy; exact lt_irrefl _ hy
    obtain ⟨z, hzv, hz, θ, h0, h1, hθ⟩ := nearest (T.C s) v m (hI m v hmv)
    have ex : T.X s z = T.X s v + θ * (T.X s m - T.X s v) := hθ 0
    have ey : T.Y s z = T.Y s v + θ * (T.Y s m - T.Y s v) := hθ 1
    have hzy : T.Y s z < T.Y 0 v := by rw [ey, hv1]; nlinarith
    have hz2 := seen_fin z hz hzy
    have hzm : z ≠ m := fun h => hm (h ▸ hz2)
    have hθ1 : θ < 1 := lt_of_le_of_ne h1 fun h => hI z m hzm
      (P_ext (by have := ex; rw [h] at this; show T.X s z = T.X s m; linarith)
        (by have := ey; rw [h] at this; show T.Y s z = T.Y s m; linarith))
    have hzm' : T.Y s m < T.Y s z := by rw [ey, hv1]; nlinarith
    have hord := ord IH hz2 hm
    have hzle := Y_le (T := T) s z
    have hmc : T.c s m ≠ 0 := fun h => by
      have : T.Y s m = T.Y 0 m := congrArg (fun p : P => p 1) (off_start h)
      linarith
    rcases record hmc with ⟨h, -⟩ | ⟨sm, u, w, mm⟩
    · exact hm h
    have hw : w < 0 := by
      have := mm.2.2.2.1
      linarith
    have col0 : (T.X s z - T.X s m) * (T.Y s v - T.Y s m) -
        (T.Y s z - T.Y s m) * (T.X s v - T.X s m) = 0 := by rw [ex, ey]; ring
    -- `z` static since the Look of `m`
    have stat : (T.C sm z).1 = (T.C s z).1 → False := fun h =>
      gen mm hw (IH sm mm.1).1 hzm hzv h (hvs sm mm.1.le) col0
    have kk := (IH sm mm.1).2 m mm.2.1
    rcases hord.lt_or_eq with hlt | heq
    · exact stat (fin_static (kk.1 z hlt) mm.1.le).symm
    rcases record (T := T) (t := s) (i := z) (by rw [hz2]; decide) with
      ⟨-, -, s', hs', hl⟩ | ⟨sz, u', w', mz⟩
    · exact absurd (lon_low (IH s' hs').1 hl hzm.symm) (by rw [heq]; exact lt_irrefl _)
    rcases pairs IH mm mz with h | h | ⟨-, hsz, hsm⟩
    · exact stat (fin_static h mm.1.le).symm
    · exact hm (fin_mono m mz.1.le h)
    rcases mz.v_le.eq_or_lt with hw' | hw'
    · apply stat
      rw [hsz]
      rcases mz.2.2.2.2 with h | h
      · exact P_ext (by have := mz.2.2.1; rw [h.1, add_zero] at this; exact this.symm)
          (by have := mz.2.2.2.1; rw [h.2, add_zero] at this; exact this.symm)
      · exact absurd hw' h.1.ne
    by_cases hvm : T.Y 0 v = T.Y 0 m
    · -- `m`, `z`, `v` on one line: `v` is between
      have xne : ∀ a b, a ≠ b → T.Y 0 a = T.Y 0 b → T.X 0 a ≠ T.X 0 b := fun a b h h' h'' =>
        T.inj0 a b h (P_ext h'' h')
      have nz : T.c sm z ≠ 2 := fun h => stat (fin_static h mm.1.le).symm
      have nv : ∀ s' ≤ s, T.c s' v ≠ 2 := fun s' h => by
        rw [off_mono v h hc]; decide
      have nm : T.c sz m ≠ 2 := fun h => hm (fin_mono m mz.1.le h)
      obtain ⟨-, -, ς, hς, h1⟩ := kk
      obtain ⟨-, -, ς', hς', h2⟩ := (IH sz mz.1).2 z mz.2.1
      have a1 := fun h => nz (h1 z heq h)
      have a2 := fun h => nv sm mm.1.le (h1 v hvm h)
      have a3 := fun h => nm (h2 m heq.symm h)
      have a4 := fun h => nv sz mz.1.le (h2 v (hvm.trans heq.symm) h)
      have x1 := xne z m hzm heq
      have x2 := xne v m hmv.symm hvm
      have x3 := xne z v hzv (heq.trans hvm.symm)
      have gz := mz.gd hw'
      have b := gz.2.2.1 (T.X 0 v - T.X 0 z, 0)
        ⟨v, by dsimp only; rw [hvs sz mz.1.le, hv]
               exact Prod.ext rfl (sub_eq_zero.2 (hvm.trans heq.symm))⟩ rfl (sub_ne_zero.2 x3.symm)
      have gm := mm.gd hw
      have b' := gm.2.2.1 (T.X 0 v - T.X 0 m, 0)
        ⟨v, by dsimp only; rw [hvs sm mm.1.le, hv]
               exact Prod.ext rfl (sub_eq_zero.2 hvm)⟩ rfl (sub_ne_zero.2 x2)
      dsimp only at b b'
      obtain ⟨u1, u2⟩ := abs_le.1 gz.2.1
      obtain ⟨u3, u4⟩ := abs_le.1 gm.2.1
      have e1 := mz.2.2.1
      have e2 := mm.2.2.1
      have ex' : T.X s z - T.X 0 v = θ * (T.X s m - T.X 0 v) := by rw [ex, hv0]; ring
      rcases lt_or_gt_of_ne x2 with h | h
      · -- v left of m, so z left of v
        have hz' : T.X 0 z < T.X 0 v := by
          rcases lt_or_gt_of_ne x3 with h3 | h3
          · exact h3
          · exfalso
            rcases hς with rfl | rfl <;> rcases hς' with rfl | rfl <;>
              rcases lt_or_gt_of_ne x1 with h4 | h4 <;>
              first
              | exact a1 (by linarith)
              | exact a2 (by linarith)
              | exact a3 (by linarith)
              | exact a4 (by linarith)
        rw [abs_of_pos (by linarith)] at b
        rw [abs_of_neg (by linarith)] at b'
        have p1 : T.X s z - T.X 0 v < 0 := by linarith
        have p2 : 0 < T.X s m - T.X 0 v := by linarith
        have := mul_pos h0 p2
        linarith
      · have hz' : T.X 0 v < T.X 0 z := by
          rcases lt_or_gt_of_ne x3 with h3 | h3
          · exfalso
            rcases hς with rfl | rfl <;> rcases hς' with rfl | rfl <;>
              rcases lt_or_gt_of_ne x1 with h4 | h4 <;>
              first
              | exact a1 (by linarith)
              | exact a2 (by linarith)
              | exact a3 (by linarith)
              | exact a4 (by linarith)
          · exact h3
        rw [abs_of_neg (by linarith)] at b
        rw [abs_of_pos (by linarith)] at b'
        have p1 : 0 < T.X s z - T.X 0 v := by linarith
        have p2 : T.X s m - T.X 0 v < 0 := by linarith
        have := mul_neg_of_pos_of_neg h0 p2
        linarith
    · -- `v` off the line of `m` and `z`
      refine par mm hw mz hw' hzm.symm heq.symm hsz hsm (hvs sm mm.1.le) (hvs sz mz.1.le)
        (by rw [hv1]; exact hvm) ?_
      rw [ex, ey]; ring
  have i1 : ∀ j, T.Y 0 j < T.Y 0 v → T.c s j = 2 := fun j h => by
    by_contra h'
    exact low j (lt_of_le_of_lt (Y_le s j) h) h'
  have i2 : ∀ j, T.Y 0 j = T.Y 0 v → T.c s j = 2 ∨ (T.C s j).1 = (T.C 0 j).1 := by
    intro j h
    by_cases h2 : T.c s j = 2
    · exact Or.inl h2
    right
    by_cases h0 : T.c s j = 0
    · exact off_start h0
    rcases record h0 with ⟨h, -⟩ | ⟨sj, u, w, m⟩
    · exact absurd h h2
    rcases m.2.2.2.2 with h' | h'
    · exact P_ext (by have := m.2.2.1; rw [h'.1, add_zero] at this; exact this)
        (by have := m.2.2.2.1; rw [h'.2, add_zero] at this; exact this)
    · exact absurd h2 (fun _ => low j (by rw [m.2.2.2.1, h]; linarith [h'.1]) h2)
  refine ⟨i1, i2, ?_⟩
  obtain ⟨ς, hς, hE⟩ := hE
  refine ⟨ς, hς, fun j hjy hjx => ?_⟩
  by_contra hj
  have hjs := (i2 j hjy).resolve_left hj
  have hjv : j ≠ v := by rintro rfl; exact lt_irrefl _ hjx
  obtain ⟨z, hzv, hz, θ, h0, h1, hθ⟩ := nearest (T.C s) v j (hI j v hjv)
  have ex : T.X s z = T.X s v + θ * (T.X s j - T.X s v) := hθ 0
  have ey : T.Y s z = T.Y s v + θ * (T.Y s j - T.Y s v) := hθ 1
  have jx : T.X s j = T.X 0 j := congrArg (fun p : P => p 0) hjs
  have jy : T.Y s j = T.Y 0 j := congrArg (fun p : P => p 1) hjs
  rw [hv0, jx] at ex
  rw [hv1, jy, hjy, sub_self, mul_zero, add_zero] at ey
  have sx : ς * T.X s z < ς * T.X 0 v := by
    rw [ex]
    have : θ * (ς * T.X 0 j - ς * T.X 0 v) < 0 := mul_neg_of_pos_of_neg h0 (by linarith)
    linarith
  have hz2 : T.c s z = 2 := hE _ hz (ey.trans hv1.symm) (by
    show ς * T.X s z < ς * T.X s v
    rw [hv0]; exact sx)
  have hzj : z ≠ j := fun h => hj (h ▸ hz2)
  have hzy : T.Y 0 z = T.Y 0 v := le_antisymm (by rw [← hjy]; exact ord IH hz2 hj)
    (by rw [← ey]; exact Y_le s z)
  rcases record (T := T) (t := s) (i := z) (by rw [hz2]; decide) with
    ⟨-, -, s', hs', hl⟩ | ⟨sz, u, w, m⟩
  · exact absurd (lon_low (IH s' hs').1 hl hzj.symm) (by rw [hzy, hjy]; exact lt_irrefl _)
  have hzx : T.X s z = T.X 0 z := by
    rcases m.2.2.2.2 with h' | h'
    · have := m.2.2.1; rw [h'.1, add_zero] at this; exact this
    · exfalso
      have := m.2.2.2.1
      rw [ey, hzy] at this
      linarith [h'.1]
  have hzj0 : T.X 0 z ≠ T.X 0 j := fun h => T.inj0 z j hzj (P_ext h (hzy.trans hjy.symm))
  have sx' : ς * T.X 0 j < ς * T.X 0 z := by
    have hne : ς * T.X 0 j ≠ ς * T.X 0 z := by
      rcases hς with rfl | rfl <;> intro h <;> exact hzj0 (by linarith)
    refine lt_of_le_of_ne ?_ hne
    rw [← hzx, ex]
    have : (1 - θ) * (ς * T.X 0 j - ς * T.X 0 v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  rw [hzx] at sx
  obtain ⟨-, -, ς', hς', h2⟩ := (IH sz m.1).2 z m.2.1
  have a1 : ¬ ς' * T.X 0 j < ς' * T.X 0 z := fun h =>
    hj (fin_mono j m.1.le (h2 j (hjy.trans hzy.symm) h))
  have a2 : ¬ ς' * T.X 0 v < ς' * T.X 0 z := fun h => by
    have := h2 v hzy.symm h
    rw [off_mono v m.1.le hc] at this
    exact absurd this (by decide)
  rcases hς with rfl | rfl <;> rcases hς' with rfl | rfl <;>
    exact a1 (by linarith)

/-- **The invariant holds at all times.** -/
theorem hyp (T : Tr k) (t : ℕ) : Hyp T t := by
  induction t using Nat.strong_induction_on with
  | _ t IH =>
    have h := inj_step IH
    exact ⟨h, fun i hi => K_step IH h hi⟩

/-! ## All robots `Final`: the correct robots see each other -/

/-- Reflection of a good move. -/
theorem _root_.MobilityMatters.Survey.MutualVisibility.CrashOneAxis.Poudel2021FaultTolerant.Gd.flip
    {A : Set (ℝ × ℝ)} {u v : ℝ} (h : Gd A u v) :
    Gd ((fun a : ℝ × ℝ => (-a.1, a.2)) '' A) (-u) v := by
  refine Gd.frame (s := 1) (ρ := -1) one_pos (Or.inr rfl) ?_
  convert h using 1
  · rw [Set.image_image]
    simp
  · ring
  · ring

/-- A `Final` or moving robot stays above the robots of the lower start lines. -/
theorem hgt {t : ℕ} {l i : Fin k} (hi : T.c t i ≠ 0) (h : T.Y 0 l < T.Y 0 i) :
    T.Y t l < T.Y t i := by
  have hli : l ≠ i := by rintro rfl; exact lt_irrefl _ h
  rcases record hi with ⟨-, -, s, hs, hl⟩ | ⟨s, u, v, m⟩
  · exact absurd (lon_low (hyp T s).1 hl hli) (not_lt.2 h.le)
  have hf := ((hyp T s).2 i m.2.1).1 l h
  have hst := fin_static hf m.1.le
  have hle := Y_le (T := T) t l
  have e := m.2.2.2.1
  rcases m.2.2.2.2 with h' | h'
  · rw [e, h'.2]; linarith
  · have := h'.2.2.2.1 (T.X t l - T.X 0 i, T.Y t l - T.Y 0 i)
      ⟨l, by dsimp only; rw [← hst]⟩ (by dsimp only; linarith)
    dsimp only at this
    rw [abs_of_neg (by linarith)] at this
    rw [e]; linarith

/-- Three movers of one line, the last *Look* seeing the second robot `Final` and the first not. -/
theorem triple_aux {t s s₁ s₂ : ℕ} {w a b : Fin k} {u v u₁ v₁ u₂ v₂ : ℝ}
    (m : T.Move t w s u v) (hv : v < 0) (m₁ : T.Move t a s₁ u₁ v₁) (hv₁ : v₁ < 0)
    (m₂ : T.Move t b s₂ u₂ v₂) (hv₂ : v₂ < 0) (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b)
    (hya : T.Y 0 a = T.Y 0 w) (hyb : T.Y 0 b = T.Y 0 w) (h₁ : s₁ < s) (h₂ : s₂ < s)
    (ha : T.c s a ≠ 2) (hb : T.c s b = 2) :
    (T.X t a - T.X t w) * (T.Y t b - T.Y t w) - (T.Y t a - T.Y t w) * (T.X t b - T.X t w) ≠ 0 := by
  have kw := (hyp T s).2 w m.2.1
  have ka := (hyp T s₁).2 a m₁.2.1
  have kb := (hyp T s₂).2 b m₂.2.1
  have w0 : T.c s w = 0 := m.2.1.2.1
  have was : (T.C s a).1 = (T.C 0 a).1 := (kw.2.1 a hya).resolve_left ha
  have wst : ∀ s' ≤ s, (T.C s' w).1 = (T.C 0 w).1 := fun s' h => off_start (off_mono w h w0)
  have bst : (T.C s b).1 = (T.C t b).1 := (fin_static hb m.1.le).symm
  have yb := m₂.2.2.2.1
  by_cases hb1 : T.c s₁ b = 2
  · have := par m₁ hv₁ m hv hwa.symm hya (wst s₁ h₁.le) was
      (fin_static hb1 m₁.1.le).symm bst (by rw [yb, hya, hyb]; linarith)
    intro h
    apply this
    linear_combination -h
  have xne : ∀ a b, a ≠ b → T.Y 0 a = T.Y 0 b → T.X 0 a ≠ T.X 0 b := fun a b h h' h'' =>
    T.inj0 a b h (P_ext h'' h')
  have nw : ∀ s' ≤ s, T.c s' w ≠ 2 := fun s' h => by rw [off_mono w h w0]; decide
  have na : T.c s₂ a ≠ 2 := fun h => ha (fin_mono a h₂.le h)
  obtain ⟨-, -, ς, hς, h1⟩ := ka
  obtain ⟨-, -, ς', hς', h2⟩ := kb
  have a1 := fun h => hb1 (h1 b (hyb.trans hya.symm) h)
  have a2 := fun h => nw s₁ h₁.le (h1 w hya.symm h)
  have a3 := fun h => na (h2 a (hya.trans hyb.symm) h)
  have a4 := fun h => nw s₂ h₂.le (h2 w hyb.symm h)
  have x1 := xne a b hab (hya.trans hyb.symm)
  have x2 := xne a w hwa.symm hya
  have x3 := xne b w hwb.symm hyb
  have gw := m.gd hv
  have gb := m₂.gd hv₂
  have gg := gb.2.2.1 (T.X 0 w - T.X 0 b, 0)
    ⟨w, by dsimp only; rw [wst s₂ h₂.le]; exact Prod.ext rfl (sub_eq_zero.2 hyb.symm)⟩ rfl
    (sub_ne_zero.2 x3.symm)
  dsimp only at gg
  have mb : (T.X t b - T.X 0 w, v₂) ∈ relA (T.C s) (T.C 0 w).1 :=
    ⟨b, by dsimp only; rw [bst]; exact Prod.ext rfl (by
      show T.Y t b - T.Y 0 w = v₂; rw [yb, hyb]; ring)⟩
  have ma : (T.X 0 a - T.X 0 w, (0 : ℝ)) ∈ relA (T.C s) (T.C 0 w).1 :=
    ⟨a, by dsimp only; rw [was]; exact Prod.ext rfl (sub_eq_zero.2 hya)⟩
  have xb := m₂.2.2.1
  have xa := m₁.2.2.1
  have ya := m₁.2.2.2.1
  have xw := m.2.2.1
  have yw := m.2.2.2.1
  rcases lt_or_gt_of_ne x3 with h | h
  · have h' : T.X 0 w < T.X 0 a := by
      rcases lt_or_gt_of_ne x2 with h3 | h3
      · exfalso
        rcases hς with rfl | rfl <;> rcases hς' with rfl | rfl <;>
          rcases lt_or_gt_of_ne x1 with h4 | h4 <;>
          first
          | exact a1 (by linarith)
          | exact a2 (by linarith)
          | exact a3 (by linarith)
          | exact a4 (by linarith)
      · exact h3
    rw [abs_of_pos (by linarith)] at gg
    have := Gd.above (g := T.X 0 w - T.X 0 b) (h := T.X 0 a - T.X 0 w) (a := u₂) (b := v₂)
      (p := u₁) (q := v₁) gw (by linarith) hv₂ gb.2.1 gg hv₁ (m₁.gd hv₁).2.1
      (by convert mb using 2; rw [xb]; ring) ma
    intro hc
    rw [xa, xb, xw, ya, yb, yw, hya, hyb] at hc
    refine this.ne' ?_
    linear_combination -hc
  · have h' : T.X 0 a < T.X 0 w := by
      rcases lt_or_gt_of_ne x2 with h3 | h3
      · exact h3
      · exfalso
        rcases hς with rfl | rfl <;> rcases hς' with rfl | rfl <;>
          rcases lt_or_gt_of_ne x1 with h4 | h4 <;>
          first
          | exact a1 (by linarith)
          | exact a2 (by linarith)
          | exact a3 (by linarith)
          | exact a4 (by linarith)
    rw [abs_of_neg (by linarith)] at gg
    have := Gd.above (g := T.X 0 b - T.X 0 w) (h := T.X 0 w - T.X 0 a) (a := -u₂) (b := v₂)
      (p := -u₁) (q := v₁) gw.flip (by linarith) hv₂ (by rw [abs_neg]; exact gb.2.1)
      (by linarith) hv₁ (by rw [abs_neg]; exact (m₁.gd hv₁).2.1)
      ⟨_, mb, by dsimp only; rw [xb]; exact Prod.ext (by dsimp only; ring) rfl⟩
      ⟨_, ma, by dsimp only; exact Prod.ext (by dsimp only; ring) rfl⟩
    intro hc
    rw [xa, xb, xw, ya, yb, yw, hya, hyb] at hc
    refine this.ne' ?_
    linear_combination hc

/-- **Three movers of one line are not collinear** (the third looked last). -/
theorem triple {t s s₁ s₂ : ℕ} {w a b : Fin k} {u v u₁ v₁ u₂ v₂ : ℝ}
    (m : T.Move t w s u v) (hv : v < 0) (m₁ : T.Move t a s₁ u₁ v₁) (hv₁ : v₁ < 0)
    (m₂ : T.Move t b s₂ u₂ v₂) (hv₂ : v₂ < 0) (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b)
    (hya : T.Y 0 a = T.Y 0 w) (hyb : T.Y 0 b = T.Y 0 w) (h₁ : s₁ < s) (h₂ : s₂ < s) :
    (T.X t a - T.X t w) * (T.Y t b - T.Y t w) - (T.Y t a - T.Y t w) * (T.X t b - T.X t w) ≠ 0 := by
  by_cases ha : T.c s a = 2
  · by_cases hb : T.c s b = 2
    · exact gen m hv (hyp T s).1 hwa.symm hab (fin_static ha m.1.le).symm
        (fin_static hb m.1.le).symm
    · have := triple_aux m hv m₂ hv₂ m₁ hv₁ hwb hwa hab.symm hyb hya h₂ h₁ hb ha
      intro h; apply this; linear_combination -h
  by_cases hb : T.c s b = 2
  · exact triple_aux m hv m₁ hv₁ m₂ hv₂ hwa hwb hab hya hyb h₁ h₂ ha hb
  exfalso
  have xne : ∀ a b, a ≠ b → T.Y 0 a = T.Y 0 b → T.X 0 a ≠ T.X 0 b := fun a b h h' h'' =>
    T.inj0 a b h (P_ext h'' h')
  have nw : ∀ s' ≤ s, T.c s' w ≠ 2 := fun s' h => by rw [off_mono w h m.2.1.2.1]; decide
  have na : ∀ s' ≤ s, T.c s' a ≠ 2 := fun s' h h' => ha (fin_mono a h h')
  have nb : ∀ s' ≤ s, T.c s' b ≠ 2 := fun s' h h' => hb (fin_mono b h h')
  obtain ⟨-, -, ς, hς, h1⟩ := (hyp T s).2 w m.2.1
  obtain ⟨-, -, ς₁, hς₁, h2⟩ := (hyp T s₁).2 a m₁.2.1
  obtain ⟨-, -, ς₂, hς₂, h3⟩ := (hyp T s₂).2 b m₂.2.1
  have a1 := fun h => na s le_rfl (h1 a hya h)
  have a2 := fun h => nb s le_rfl (h1 b hyb h)
  have a3 := fun h => nw s₁ h₁.le (h2 w hya.symm h)
  have a4 := fun h => nb s₁ h₁.le (h2 b (hyb.trans hya.symm) h)
  have a5 := fun h => nw s₂ h₂.le (h3 w hyb.symm h)
  have a6 := fun h => na s₂ h₂.le (h3 a (hya.trans hyb.symm) h)
  have x1 := xne a b hab (hya.trans hyb.symm)
  have x2 := xne a w hwa.symm hya
  have x3 := xne b w hwb.symm hyb
  rcases hς with rfl | rfl <;> rcases hς₁ with rfl | rfl <;> rcases hς₂ with rfl | rfl <;>
    rcases lt_or_gt_of_ne x1 with y1 | y1 <;> rcases lt_or_gt_of_ne x2 with y2 | y2 <;>
    rcases lt_or_gt_of_ne x3 with y3 | y3 <;>
    first
    | exact a1 (by linarith)
    | exact a2 (by linarith)
    | exact a3 (by linarith)
    | exact a4 (by linarith)
    | exact a5 (by linarith)
    | exact a6 (by linarith)

/-- No robot is between two correct robots once all robots are `Final`. -/
theorem no_between {t : ℕ} (hall : ∀ i, T.c t i = 2) {i j l : Fin k} (hi : i ∉ T.faulty)
    (hj : j ∉ T.faulty) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) (hy : T.Y 0 i ≤ T.Y 0 j)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (ex : T.X t l = T.X t i + θ * (T.X t j - T.X t i))
    (ey : T.Y t l = T.Y t i + θ * (T.Y t j - T.Y t i)) : False := by
  have ne0 : ∀ i, T.c t i ≠ 0 := fun i => by rw [hall i]; decide
  have mid : ¬ (T.Y t l < T.Y t i ∧ T.Y t l < T.Y t j) ∧
      ¬ (T.Y t i < T.Y t l ∧ T.Y t j < T.Y t l) := by
    rw [ey]
    constructor <;> rintro ⟨h, h'⟩ <;> nlinarith
  have fin_at : ∀ {a b : Fin k} {s : ℕ} {u v : ℝ}, T.Move t a s u v → T.Y 0 b < T.Y 0 a →
      (T.C s b).1 = (T.C t b).1 := fun {a b s u v} m h =>
    (fin_static (((hyp T s).2 a m.2.1).1 b h) m.1.le).symm
  have nolon : ∀ {a b : Fin k} {s : ℕ}, T.LonT s a → b ≠ a → T.Y 0 b ≤ T.Y 0 a → False :=
    fun {a b s} h hne hle => absurd (lon_low (hyp T s).1 h hne) (not_lt.2 hle)
  -- `j` moved
  obtain ⟨sj, uj, vj, mj, hvj⟩ := (record_correct (hall j) hj).resolve_left
    fun ⟨_, s, _, h⟩ => nolon h hij hy
  have yj := mj.2.2.2.1
  rcases lt_trichotomy (T.Y 0 l) (T.Y 0 j) with hl | hl | hl
  · rcases hy.lt_or_eq with hy' | hy'
    · refine gen mj hvj (hyp T sj).1 hij hli.symm (fin_at mj hy') (fin_at mj hl) ?_
      rw [ex, ey]; ring
    · exact mid.1 ⟨hgt (ne0 i) (by rw [hy']; exact hl), hgt (ne0 j) hl⟩
  · obtain ⟨sl, ul, vl, ml⟩ := (record (ne0 l)).resolve_left
      fun ⟨_, _, s, _, h⟩ => nolon h hli.symm (by rw [hl]; exact hy)
    have yl := ml.2.2.2.1
    have hvl : vl < 0 := by
      rcases ml.v_le.eq_or_lt with h | h
      · exfalso
        have hyi := Y_le (T := T) t i
        rcases hy.lt_or_eq with hy' | hy'
        · exact mid.2 ⟨by rw [yl, h, hl]; linarith, by rw [yl, yj, h, hl]; linarith⟩
        · obtain ⟨si, ui, vi, mi, hvi⟩ := (record_correct (hall i) hi).resolve_left
            fun ⟨_, s, _, h⟩ => nolon h hij.symm hy'.ge
          have yi := mi.2.2.2.1
          exact mid.2 ⟨by rw [yl, yi, h, hl, hy']; linarith, by rw [yl, yj, h, hl]; linarith⟩
      · exact h
    rcases hy.lt_or_eq with hy' | hy'
    · have hy'' : T.Y 0 i < T.Y 0 l := by rw [hl]; exact hy'
      rcases pairs (fun s _ => hyp T s) mj ml with h | h | ⟨-, h, h'⟩
      · refine gen mj hvj (hyp T sj).1 hij hli.symm (fin_at mj hy')
          (fin_static h mj.1.le).symm ?_
        rw [ex, ey]; ring
      · refine gen ml hvl (hyp T sl).1 hli.symm hij (fin_at ml hy'')
          (fin_static h ml.1.le).symm ?_
        rw [ex, ey]; ring
      · refine par mj hvj ml hvl hlj.symm hl.symm h h' (fin_at mj hy') (fin_at ml hy'') ?_ ?_
        · have := Y_le (T := T) t i
          exact (lt_of_le_of_lt this hy').ne
        · rw [ex, ey]; ring
    · obtain ⟨si, ui, vi, mi, hvi⟩ := (record_correct (hall i) hi).resolve_left
        fun ⟨_, s, _, h⟩ => nolon h hij.symm hy'.ge
      have dl : ∀ {a b : Fin k} {s s' : ℕ} {u v u' v' : ℝ}, a ≠ b → T.Move t a s u v →
          T.Move t b s' u' v' → s ≠ s' := fun {a b s s' u v u' v'} hab m m' h => by
        subst h
        exact hab (T.lk_uniq s a b m.2.1.1 m'.2.1.1)
      have d1 := dl hij mi mj
      have d2 := dl hli ml mi
      have d3 := dl hlj ml mj
      have hyl : T.Y 0 i = T.Y 0 l := hy'.trans hl.symm
      have big : (si < sj ∧ sl < sj) ∨ (si < sl ∧ sj < sl) ∨ (sj < si ∧ sl < si) := by omega
      rcases big with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · refine triple mj hvj mi hvi ml hvl hij.symm hlj.symm hli.symm hy' hl h h' ?_
        rw [ex, ey]; ring
      · refine triple ml hvl mi hvi mj hvj hli hlj hij hyl hl.symm h h' ?_
        rw [ex, ey]; ring
      · refine triple mi hvi mj hvj ml hvl hij hli.symm hlj.symm hy'.symm hyl.symm h h' ?_
        rw [ex, ey]; ring
  · exact mid.2 ⟨hgt (ne0 l) (lt_of_le_of_lt hy hl), hgt (ne0 l) hl⟩

/-- **Final sight**: once all robots are `Final`, every two correct robots see each other, past
the faulty robots that stopped on the way or never left their start (Lemma 5.3). -/
theorem sees {t : ℕ} (hall : ∀ i, T.c t i = 2) {i j : Fin k} (hi : i ∉ T.faulty)
    (hj : j ∉ T.faulty) (hij : i ≠ j) : SeesOpaque (fun l => (T.C t l).1) i j := by
  intro l hli hlj hseg
  rw [openSegment_eq_image_lineMap] at hseg
  obtain ⟨θ, hθ, hl⟩ := hseg
  have e : ∀ n : Fin 2, (T.C t l).1 n = (T.C t i).1 n + θ * ((T.C t j).1 n - (T.C t i).1 n) := by
    intro n
    have := congrArg (fun x : P => x n) hl
    simp only [AffineMap.lineMap_apply_module] at this
    rw [← this]; simp; ring
  rcases le_total (T.Y 0 i) (T.Y 0 j) with h | h
  · exact no_between hall hi hj hij hli hlj h hθ.1 hθ.2 (e 0) (e 1)
  · refine no_between hall hj hi hij.symm hlj hli h (θ := 1 - θ) (by linarith [hθ.2])
      (by linarith [hθ.1]) ?_ ?_
    · have := e 0
      show (T.C t l).1 0 = (T.C t j).1 0 + (1 - θ) * ((T.C t i).1 0 - (T.C t j).1 0)
      rw [this]; ring
    · have := e 1
      show (T.C t l).1 1 = (T.C t j).1 1 + (1 - θ) * ((T.C t i).1 1 - (T.C t j).1 1)
      rw [this]; ring

/-! ## Epochs -/

/-- Between a *Look* and the end of the cycle the robot applies the rule to what it saw. -/
theorem cycle_rule {a b : ℕ} {i : Fin k} (hl : T.lk a i) (hp : T.Ph a i = .idle) (hab : a ≤ b)
    (hb : T.cp b i) : ∃ m, a < m ∧ m < b ∧ ∃ q, Spec (T.C a i).1 (T.C a i).2 (gv (T.C a) i)
      (T.C (m + 1) i).2 q := by
  obtain ⟨⟨y, hy⟩, -⟩ := T.cp_step b i hb
  have hab' : a + 1 ≤ b := by
    rcases hab.eq_or_lt with h | h
    · rw [← h, hp] at hy; cases hy
    · exact h
  have key : ∀ t, a + 1 ≤ t → t ≤ b → T.Ph t i = .looked (T.C a) ∨
      ∃ m, a < m ∧ m < t ∧ ∃ q, Spec (T.C a i).1 (T.C a i).2 (gv (T.C a) i)
        (T.C (m + 1) i).2 q := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact Or.inl (T.look_step a i hl hp)
    | succ t ht ih =>
      intro htb
      rcases ih (by omega) with h | ⟨m, h1, h2, h3⟩
      · rcases T.step t i with ⟨-, h2⟩ | ⟨-, h2, -⟩ | ⟨cf, q, τ, h2, -, h3, -⟩ |
          ⟨y, q, h2, -⟩ | ⟨y, h2, -⟩ | ⟨y, h2, -⟩
        · exact Or.inl (h2.trans h)
        · rw [h] at h2; cases h2
        · rw [h] at h2; cases h2
          exact Or.inr ⟨t, by omega, by omega, q, h3⟩
        all_goals rw [h] at h2; cases h2
      · exact Or.inr ⟨m, h1, by omega, h3⟩
  rcases key b hab' le_rfl with h | h
  · rw [hy] at h; cases h
  · exact h

/-- An epoch: every robot looks and then completes a cycle, or is `Final` at its end. -/
def Ep (T : Tr k) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i, T.c u i = 2 ∨ ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧ T.lk a i ∧ T.Ph a i = .idle ∧ T.cp b i

/-- `m` consecutive epochs. -/
def Eps (T : Tr k) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, Ep T s u ∧ Eps T m u t

theorem Eps.le : ∀ {m s t : ℕ}, Eps T m s t → s ≤ t
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, h, h'⟩ => h.1.trans (Eps.le h')

/-- **No deadlock** (Lemma 5.6): two epochs in which no colour changes start with all robots
`Final`. -/
theorem quiet {s u w : ℕ} (h1 : Ep T s u) (h2 : Ep T u w) (hc : ∀ i, T.c w i = T.c s i) :
    ∀ i, T.c s i = 2 := by
  classical
  by_contra hne
  push Not at hne
  have const : ∀ i t, s ≤ t → t ≤ w → T.c t i = T.c s i := fun i t a b =>
    le_antisymm ((c_mono i b).trans (hc i).le) (c_mono i a)
  have hsu := h1.1
  have huw := h2.1
  -- from `u` on nothing moves
  have still : ∀ i t, u ≤ t → t ≤ w → (T.C t i).1 = (T.C u i).1 := by
    intro i t hut htw
    have ct := const i t (by omega) htw
    have cu := const i u hsu huw
    by_cases h0 : T.c s i = 0
    · rw [off_start (ct.trans h0), off_start (cu.trans h0)]
    refine rest_from (by rw [cu]; exact h0) ?_ hut
    rcases h1.2 i with h | ⟨a, b, ha, hab, hb, -, -, hcp⟩
    · rcases (track u i).2 with ⟨a, -⟩ | ⟨-, -, -, d⟩ | ⟨a, -⟩ | ⟨-, -, d⟩
      · rw [h] at a; exact absurd a (by decide)
      · exact d
      · rw [h] at a; exact absurd a (by decide)
      · exact d
    · have hid := (T.cp_step b i hcp).2
      exact (rest_keep (t := b + 1) (by rw [const i (b + 1) (by omega) (by omega)]; exact h0)
        (fun y hy => by rw [hid] at hy; cases hy) (by omega)).2.2
  -- a robot that is not `Final` is blocked or not an endpoint at some time after `u`
  have act : ∀ i, T.c s i ≠ 2 → ∃ a, u ≤ a ∧ a ≤ w ∧ (Blk (T.C a i).1 (gv (T.C a) i) ∨
      (T.c s i = 0 ∧ ¬ Endp (T.C a i).1 (gv (T.C a) i))) := by
    intro i hi
    rcases h2.2 i with h | ⟨a, b, ha, hab, hb, hl, hp, hcp⟩
    · exact absurd ((hc i).symm.trans h) hi
    obtain ⟨m, h1, h2, q, h3⟩ := cycle_rule hl hp hab hcp
    have c1 : (T.C a i).2 = T.c s i := const i a (by omega) (by omega)
    have c2 : (T.C (m + 1) i).2 = T.c s i := const i (m + 1) (by omega) (by omega)
    rw [c1, c2] at h3
    refine ⟨a, ha, by omega, ?_⟩
    rcases h3 with ⟨-, -, h | h | h⟩ | ⟨-, -, -, h, -⟩ | ⟨h, -, -, -, h', -⟩
    · exact absurd h hi
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hi
    · rw [h] at h'; exact absurd h' (by decide)
  by_cases hT : ∃ i, T.c s i = 1
  · obtain ⟨i₀, hi₀⟩ := hT
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => T.c s i = 1)
      (fun i => T.Y u i) ⟨i₀, by simp [hi₀]⟩
    have hm1 : T.c s m = 1 := (Finset.mem_filter.1 hm).2
    obtain ⟨a, hua, haw, h | h⟩ := act m (by rw [hm1]; decide)
    · obtain ⟨x, hx, hy, hx2⟩ := h
      obtain ⟨z, -, rfl⟩ := (mem_gv _ _ _).1 hx
      have cz := const z a (by omega) haw
      have cm := const m a (by omega) haw
      have hz2 : T.c s z ≠ 2 := by rw [← cz]; exact hx2
      rcases f3 (T.c s z) with h | h | h
      · rcases record (T := T) (t := a) (i := m) (by rw [cm, hm1]; decide) with
          ⟨h', -⟩ | ⟨sm, uu, v, mm⟩
        · rw [cm, hm1] at h'; exact absurd h' (by decide)
        · have h3 : T.Y 0 z < T.Y 0 m := by
            have e : (T.C a z).1 1 = T.Y 0 z := by rw [off_start (cz.trans h)]
            rw [e] at hy
            exact lt_of_lt_of_le hy (Y_le a m)
          exact hx2 (fin_mono z mm.1.le (((hyp T sm).2 m mm.2.1).1 z h3))
      · have := hmin z (by simp [h])
        rw [still z a hua haw, still m a hua haw] at hy
        exact absurd hy (not_lt.2 this)
      · exact hz2 h
    · rw [hm1] at h; exact absurd h.1 (by decide)
  · push Not at hT
    have h02 : ∀ i, T.c s i ≠ 2 → T.c s i = 0 := fun i hi => by
      rcases f3 (T.c s i) with h | h | h
      · exact h
      · exact absurd h (hT i)
      · exact absurd h hi
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => T.c s i ≠ 2)
      (fun i => T.Y 0 i) ⟨i₀, by simp [hi₀]⟩
    obtain ⟨m, hm, hmin'⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => T.c s i ≠ 2 ∧ T.Y 0 i = T.Y 0 m₀)
      (fun i => T.X 0 i) ⟨m₀, by simp [(Finset.mem_filter.1 hm₀).2]⟩
    obtain ⟨-, hm2, hmy⟩ := Finset.mem_filter.1 hm
    obtain ⟨a, hua, haw, h⟩ := act m hm2
    have st : ∀ z, T.c s z ≠ 2 → (T.C a z).1 = (T.C 0 z).1 := fun z hz =>
      off_start ((const z a (by omega) haw).trans (h02 z hz))
    have nf : ∀ z, (T.C a z).2 ≠ 2 → T.c s z ≠ 2 := fun z hz => by
      rw [← const z a (by omega) haw]; exact hz
    rcases h with h | ⟨-, h⟩
    · obtain ⟨x, hx, hy, hx2⟩ := h
      obtain ⟨z, -, rfl⟩ := (mem_gv _ _ _).1 hx
      rw [st z (nf z hx2), st m hm2] at hy
      have h4 := hmin z (by simp [nf z hx2])
      have h5 : (T.C 0 m).1 1 = T.Y 0 m₀ := hmy
      rw [h5] at hy
      exact absurd hy (not_lt.2 h4)
    · refine h ⟨1, Or.inl rfl, fun x hx hy hxl => ?_⟩
      obtain ⟨z, -, rfl⟩ := (mem_gv _ _ _).1 hx
      by_contra hx2
      rw [st z (nf z hx2), st m hm2] at hy hxl
      have h4 := hmin' z (Finset.mem_filter.2 ⟨Finset.mem_univ _, nf z hx2, hy.trans hmy⟩)
      rw [one_mul, one_mul] at hxl
      exact absurd hxl (not_lt.2 h4)

/-- The progress measure: the sum of the colours. -/
def pot (T : Tr k) (t : ℕ) : ℕ := ∑ i, (T.c t i).val

theorem pot_le (t : ℕ) : pot T t ≤ 2 * k := by
  have : pot T t ≤ ∑ _i : Fin k, 2 :=
    Finset.sum_le_sum fun i _ => by have := (T.c t i).isLt; omega
  simpa [mul_comm] using this

theorem count : ∀ (n : ℕ) {s t : ℕ}, Eps T (2 * n) s t →
    (∀ i, T.c t i = 2) ∨ pot T s + n ≤ pot T t
  | 0, s, t, h => Or.inr (by
      rw [add_zero]; exact Finset.sum_le_sum fun i _ => c_mono i h)
  | n + 1, s, t, h => by
    obtain ⟨u, hu, w, hw, hr⟩ := (show Eps T (2 * n + 1 + 1) s t from h)
    have hsw : s ≤ w := hu.1.trans hw.1
    by_cases hc : ∀ i, T.c w i = T.c s i
    · exact Or.inl fun i => fin_mono i (hsw.trans hr.le) (quiet hu hw hc i)
    have lt : pot T s < pot T w := by
      push Not at hc
      obtain ⟨i, hi⟩ := hc
      refine Finset.sum_lt_sum (fun j _ => c_mono j hsw) ⟨i, Finset.mem_univ _, ?_⟩
      exact lt_of_le_of_ne (c_mono (T := T) i hsw) fun h => hi (Fin.ext h.symm)
    rcases count n hr with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

/-- **`4 k + 2` epochs suffice** (Lemma 5.7): then every robot is `Final`. -/
theorem all_final {t : ℕ} (h : Eps T (4 * k + 2) 0 t) : ∀ i, T.c t i = 2 := by
  rcases count (T := T) (2 * k + 1) (s := 0) (t := t)
    (by rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring]; exact h) with h | h
  · exact h
  · have := pot_le (T := T) t
    omega

/-- A robot that completes cycles for ever has a full cycle after every time. -/
theorem cycle_exists {i : Fin k} (hf : ∀ t₀, ∃ t ≥ t₀, T.cp t i) (s : ℕ) :
    ∃ a b, s ≤ a ∧ a ≤ b ∧ T.lk a i ∧ T.Ph a i = .idle ∧ T.cp b i := by
  obtain ⟨b₁, hb₁, h₁⟩ := hf s
  obtain ⟨b₂, hb₂, h₂⟩ := hf (b₁ + 1)
  have key : ∀ t, b₁ + 1 ≤ t → T.Ph t i = .idle ∨
      ∃ a, b₁ + 1 ≤ a ∧ a < t ∧ T.lk a i ∧ T.Ph a i = .idle := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact Or.inl (T.cp_step b₁ i h₁).2
    | succ t ht ih =>
      rcases ih with h | ⟨a, h1, h2, h3⟩
      · rcases T.step t i with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨cf, q, τ, h2, -⟩ |
          ⟨y, q, h2, -⟩ | ⟨y, h2, -⟩ | ⟨y, h2, -⟩
        · exact Or.inl (h2.trans h)
        · exact Or.inr ⟨t, ht, by omega, h1, h⟩
        all_goals rw [h] at h2; cases h2
      · exact Or.inr ⟨a, h1, by omega, h3⟩
  rcases key b₂ hb₂ with h | ⟨a, h1, h2, h3, h4⟩
  · obtain ⟨⟨y, hy⟩, -⟩ := T.cp_step b₂ i h₂
    rw [h] at hy; cases hy
  · exact ⟨a, b₂, by omega, h2.le, h3, h4, h₂⟩

end Tr

/-! ## The runs of the model are traces -/

/-- The mobility runs of the program run by `k` robots on the instance `inst`. -/
abbrev Run (k : ℕ) (inst : PlaneInstance k) :=
  PlaneMobilityRun axes_crash_one_axis ((prog.run k).at inst.pattern)

/-- A mobility run is **admitted** on the instance `inst`. -/
def Adm {k : ℕ} (inst : PlaneInstance k) (r : Run k inst) : Prop :=
  parts_crash_one_axis.mobilityAdmitted axes_crash_one_axis
    (PlaneInstance.initialConf axes_crash_one_axis ((prog.run k).at inst.pattern) rfl inst) r

/-- The phase of the engine without the adversary's choice. -/
def toPha {k : ℕ} {inst : PlaneInstance k} :
    Assemble.PlaneEvents.Phase (PlaneAlgo.system axes_crash_one_axis ((prog.run k).at inst.pattern)) →
      Pha k
  | .idle => .idle
  | .looked _ cf => .looked cf
  | .moving y => .moving y

/-- The adversary's choice held with a snapshot is one of the run. -/
theorem looked_adv {k : ℕ} {inst : PlaneInstance k} (r : Run k inst) : ∀ t i a cf,
    (r.state t).phase i = .looked a cf → ∃ m, a = r.adv m := by
  intro t
  induction t with
  | zero => intro i a cf h; cases h
  | succ t ih =>
    intro i a cf h
    rcases mstep r.data (r.adv t) t (r.state t) (r.ev t) i with ⟨-, h2, -⟩ | ⟨-, -, -, h2⟩ |
      ⟨-, a', cf', -, -, -, h2⟩ | ⟨y, q, -, -, -, h2⟩ | ⟨y, -, -, h2⟩ | ⟨y, -, -, -, h2⟩
    · exact ih i a cf (h2.symm.trans h)
    · have := h2.symm.trans h
      cases this
      exact ⟨t, rfl⟩
    all_goals
      have := h2.symm.trans h
      cases this

/-- **The *Compute* in global coordinates**: on the snapshot `cf` the robot follows the rule on
what it sees, up to the non-rigid stop the adversary chooses. -/
theorem compute_spec {k : ℕ} (inst : PlaneInstance k) (adv : PlaneAdv k) (cf : Fin k → P × Fin 3)
    (i : Fin k) (st : planeState axes_crash_one_axis.memory)
    (hR : (adv.frames i).R 0 1 = 0 ∧ (adv.frames i).R 1 1 = 1) :
    ∃ q : P, Spec (cf i).1 (cf i).2 (gv cf i)
        ((PlaneAlgo.algorithm axes_crash_one_axis ((prog.run k).at inst.pattern)).compute st
          ((PlaneAlgo.system axes_crash_one_axis ((prog.run k).at inst.pattern)).look
            adv cf i)).2.1 q ∧
      (PlaneAlgo.system axes_crash_one_axis ((prog.run k).at inst.pattern)).move adv cf i
        ((PlaneAlgo.algorithm axes_crash_one_axis ((prog.run k).at inst.pattern)).compute st
          ((PlaneAlgo.system axes_crash_one_axis ((prog.run k).at inst.pattern)).look
            adv cf i)).2.2 = stopPoint (cf i).1 q (adv.travel i) 1 := by
  refine ⟨(adv.frames i).toGlobal (rul ((adv.frames i).toLocal (cf i).1) (cf i).2
    (Common.Multiplicity.observe .none (((adv.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
      sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) (adv.frames i) (fun j => (cf j).1)
        (fun j => (cf j).2) i))).2, ?_, rfl⟩
  show Spec _ _ _ (rul ((adv.frames i).toLocal (cf i).1) (cf i).2
    (Common.Multiplicity.observe .none (((adv.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
      sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) (adv.frames i) (fun j => (cf j).1)
        (fun j => (cf j).2) i))).1 _
  rw [view_gv]
  exact Spec.frame (adv.frames i) hR.1 hR.2 (rul_spec _ _ _)

/-- **The trace of an admitted run.** -/
noncomputable def ofRun {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    (r : Run k inst) (hadm : Adm inst r) : Tr k where
  C t := (r.state t).seen
  Ph t i := toPha ((r.state t).phase i)
  lk t i := r.ev t = .look i
  cp t i := Assemble.PlaneEvents.MRun.Completes r t i
  faulty := r.data.faulty
  col0 i := by
    have h : (r.c₀ i).1.2 = (PlaneInstance.initialConf axes_crash_one_axis
        ((prog.run k).at inst.pattern) rfl inst i).1.2 := by rw [hadm.1]
    exact h
  ph0 i := rfl
  inj0 i j hij := by
    show ((r.c₀ i).1.1 : P) ≠ (r.c₀ j).1.1
    rw [hadm.1]
    exact fun h => hij (hinj h)
  lk_uniq t i j h h' := by
    rw [h] at h'
    injection h'
  look_step t i hl hp := by
    have hp' : (r.state t).phase i = .idle := by
      rcases h : (r.state t).phase i with _ | ⟨a, cf⟩ | y
      · rfl
      · rw [h] at hp; cases hp
      · rw [h] at hp; cases hp
    show toPha (((r.state t).mrun _ _ r.data (r.adv t) t (r.ev t)).phase i) = _
    rw [hl]
    simp [Assemble.PlaneEvents.EState.mrun, Assemble.PlaneEvents.EState.run, hp', toPha]
  cp_step t i h := by
    obtain ⟨he, y, hy⟩ := h
    refine ⟨⟨y, by rw [hy]; rfl⟩, ?_⟩
    show toPha (((r.state t).mrun _ _ r.data (r.adv t) t (r.ev t)).phase i) = _
    rw [he, Assemble.PlaneEvents.EState.mrun_phase]
    simp [Assemble.PlaneEvents.EState.run, hy, toPha]
  step t i := by
    rcases mstep r.data (r.adv t) t (r.state t) (r.ev t) i with ⟨h1, h2, -⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨-, a, cf, h1, h2, h3, h4⟩ | ⟨y, q, h1, h2, h3, h4⟩ | ⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, congrArg toPha h2⟩
    · exact Or.inr (Or.inl ⟨h1, congrArg toPha h2, h3, congrArg toPha h4⟩)
    · refine Or.inr (Or.inr (Or.inl ?_))
      obtain ⟨m, hm⟩ := looked_adv r t i a cf h1
      obtain ⟨adv, rfl⟩ : ∃ adv : PlaneAdv k, (adv : (PlaneAlgo.system axes_crash_one_axis
          ((prog.run k).at inst.pattern)).Adv) = a := ⟨a, rfl⟩
      obtain ⟨cf, rfl⟩ : ∃ cf' : Fin k → P × Fin 3, cf' = cf := ⟨cf, rfl⟩
      have hR : (adv.frames i).R 0 1 = 0 ∧ (adv.frames i).R 1 1 = 1 := by
        have h := hadm.2.1 m i
        rw [← hm] at h
        exact mem_oneAxisFrames_similarity.1 h
      obtain ⟨q, hq, hq'⟩ := compute_spec inst adv cf i ((r.state t).conf i).2 hR
      refine ⟨cf, q, adv.travel i, congrArg toPha h1, h2, ?_,
        (congrArg toPha h4).trans (congrArg Pha.moving hq')⟩
      have e := h3
      rw [Assemble.PlaneEvents.planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl)] at e
      exact (congrArg (fun c : Fin 3 => Spec (cf i).1 (cf i).2 (gv cf i) c q) e).mpr hq
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨y, q, congrArg toPha h1, h2, h3, congrArg toPha h4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, congrArg toPha h1, h2, congrArg toPha h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨y, congrArg toPha h1, h2, h3, congrArg toPha h4⟩))))

/-- The engine's waiting phase. -/
theorem toPha_idle {k : ℕ} {inst : PlaneInstance k} {p : Assemble.PlaneEvents.Phase
    (PlaneAlgo.system axes_crash_one_axis ((prog.run k).at inst.pattern))} :
    toPha p = .idle ↔ p = .idle := by
  rcases p with _ | ⟨a, cf⟩ | y <;> simp [toPha]

/-- A robot that terminates is `Final`. -/
theorem halts_final {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    (r : Run k inst) (hadm : Adm inst r) {t : ℕ} {i : Fin k}
    (h : PlaneMobilityRun.HaltsAt r t i) : (ofRun hinj r hadm).c t i = 2 := by
  obtain ⟨-, -, a, cf, hp, hh⟩ := h
  obtain ⟨s, -, -, rfl, hC⟩ := (Tr.track (T := ofRun hinj r hadm) t i).1 cf (congrArg toPha hp)
  have h1 : (some ((ofRun hinj r hadm).C s i).2 : Option (Fin 3)) = some 2 := of_decide_eq_true hh
  have h2 := Option.some.inj h1
  rw [hC] at h2
  exact h2

theorem epoch_ep {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    (r : Run k inst) (hadm : Adm inst r) {s u : ℕ}
    (h : PlaneMobilityRun.EpochOn r Set.univ s u) : Tr.Ep (ofRun hinj r hadm) s u := by
  refine ⟨h.1, fun i => ?_⟩
  rcases h.2 i (Set.mem_univ i) with ⟨t, ht, hh⟩ | ⟨a, b, h1, h2, h3, h4, h5⟩
  · exact Or.inl (Tr.fin_mono i ht.le (halts_final hinj r hadm hh))
  · exact Or.inr ⟨a, b, h1, h2, h3, h4.1, congrArg toPha h4.2, h5⟩

theorem epochs_eps {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    (r : Run k inst) (hadm : Adm inst r) : ∀ {m s t : ℕ},
    PlaneMobilityRun.EpochsOn r Set.univ m s t → Tr.Eps (ofRun hinj r hadm) m s t
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨u, h1, h2⟩ => ⟨u, epoch_ep hinj r hadm h1, epochs_eps hinj r hadm h2⟩

/-- **Epochs exist** in every admitted run. -/
theorem epochs_exist {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    (r : Run k inst) (hadm : Adm inst r) (m : ℕ) :
    ∃ t, PlaneMobilityRun.EpochsOn r Set.univ m 0 t := by
  classical
  have one : ∀ s, ∃ u, PlaneMobilityRun.EpochOn r Set.univ s u := by
    intro s
    have hN : ∀ i, ∃ N : ℕ, (∃ t < N, PlaneMobilityRun.HaltsAt r t i) ∨
        ∃ a b, s ≤ a ∧ a ≤ b ∧ b < N ∧ Assemble.PlaneEvents.MRun.Looks r a i ∧
          Assemble.PlaneEvents.MRun.Completes r b i := by
      intro i
      by_cases hh : ∃ t, PlaneMobilityRun.HaltsAt r t i
      · obtain ⟨t, ht⟩ := hh
        exact ⟨t + 1, Or.inl ⟨t, by omega, ht⟩⟩
      · obtain ⟨a, b, h1, h2, h3, h4, h5⟩ :=
          Tr.cycle_exists (T := ofRun hinj r hadm) (hadm.2.2.2.1 i hh) s
        exact ⟨b + 1, Or.inr ⟨a, b, h1, h2, by omega, ⟨h3, toPha_idle.1 h4⟩, h5⟩⟩
    choose N hN using hN
    refine ⟨s + Finset.univ.sup N, Nat.le_add_right _ _, fun i _ => ?_⟩
    have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
    rcases hN i with ⟨t, ht, h⟩ | ⟨a, b, h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨t, by omega, h⟩
    · exact Or.inr ⟨a, b, h1, h2, by omega, h4, h5⟩
  have key : ∀ m s, ∃ t, PlaneMobilityRun.EpochsOn r Set.univ m s t := by
    intro m
    induction m with
    | zero => exact fun s => ⟨s, le_rfl⟩
    | succ m ih =>
      intro s
      obtain ⟨u, hu⟩ := one s
      obtain ⟨t, ht⟩ := ih u
      exact ⟨t, u, hu, ht⟩
  exact key m 0

/-- **Every admitted run meets the goal from the end of `4 k + 2` epochs on**: no two robots ever
collide, the correct robots stand still and see each other. -/
theorem run_goal {k : ℕ} {inst : PlaneInstance k} (hinj : Function.Injective inst.start)
    (r : Run k inst) (hadm : Adm inst r) {t₀ : ℕ}
    (h : PlaneMobilityRun.EpochsOn r Set.univ (4 * k + 2) 0 t₀) :
    mutualVisibilityFromScoped .all .terminating (correctRobots r.data.faulty) r.posAt t₀ := by
  have hall := Tr.all_final (epochs_eps hinj r hadm h)
  refine ⟨fun t i _ j hij => (Tr.hyp (ofRun hinj r hadm) t).1 i j hij, fun i _ t ht => ?_,
    fun t ht i hi j hj hij => ?_⟩
  · exact Tr.fin_static (hall i) ht
  · have hi' : i ∉ r.data.faulty := by simpa [correctRobots] using hi
    have hj' : j ∉ r.data.faulty := by simpa [correctRobots] using hj
    exact Tr.sees (T := ofRun hinj r hadm) (fun l => Tr.fin_mono l ht (hall l)) hi' hj' hij

/-! ## The row -/

/-- The program as an algorithm of the model. -/
noncomputable def algo : model_crash_one_axis.Algo :=
  ⟨prog, parts_crash_one_axis.uniform_admissible axes_crash_one_axis goal_crash_one_axis rfl prog⟩

/-- The least bound is at most every bound (thin application of `Shared.leastBound_le_of`, task 6552). -/
theorem leastBound_le' {B : ℕ → Prop} {m : ℕ} (h : B m) : Compose.leastBound B ≤ m :=
  Shared.leastBound_le_of h

/-- The run of the program on a team of at least two robots. -/
theorem uniformRun_algo {k : ℕ} (hT : TeamOk goal_crash_one_axis.team k) :
    Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
      (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis rfl)
      algo () k = ⟨k, prog.run k, algo.2 k hT⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left hT

/-- **The program solves the variant**, for every team, start, fault set, fault times, ASYNC
non-rigid schedule and one-axis frames, within `4 N + 2` epochs and with three colours. -/
theorem solver (w : model_crash_one_axis.World) :
    model_crash_one_axis.admits algo w ∧ model_crash_one_axis.coloursAt algo w ≤ 3 ∧
      model_crash_one_axis.Solves algo w ∧ model_crash_one_axis.timeBounded algo w ∧
      model_crash_one_axis.time algo w ≤ 4 * model_crash_one_axis.size w + 4 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hT : TeamOk goal_crash_one_axis.team k := hwf.1
  have hinj : Function.Injective inst.start := hwf.2.2
  have hrun := uniformRun_algo hT
  have htb : (parts_crash_one_axis.mobilityEvents axes_crash_one_axis).timeBound k
      (prog.run k) ⟨k, inst⟩ (4 * k + 2) := fun _ r hadm _ hE => run_goal hinj r hadm hE
  have hsz : (Finset.univ.image inst.start).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (Compose.modelOf axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis).admits
      (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
        (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
          rfl) algo () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    rfl
  · show readings_crash_one_axis.colours
      (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
        (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
          rfl) algo () k).2.1.c ≤ 3
    rw [hrun]
    exact le_refl 3
  · show (Compose.modelOf axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis).Solves
      (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
        (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
          rfl) algo () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left readings_crash_one_axis_events]
    intro _ r hadm
    obtain ⟨t₀, hE⟩ := epochs_exist hinj r hadm (4 * k + 2)
    exact ⟨t₀, run_goal hinj r hadm hE⟩
  · show (Compose.modelOf axes_crash_one_axis goal_crash_one_axis
        readings_crash_one_axis).timeBounded
      (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
        (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
          rfl) algo () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left readings_crash_one_axis_events]
    exact ⟨4 * k + 2, htb⟩
  · show (Compose.modelOf axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis).time
      (Compose.uniformRun axes_crash_one_axis goal_crash_one_axis readings_crash_one_axis
        (parts_crash_one_axis.mobilityReadings_admitsIdle axes_crash_one_axis goal_crash_one_axis
          rfl) algo () k) ⟨⟨k, inst⟩, hwf⟩ ≤ 4 * (Finset.univ.image inst.start).card + 4
    rw [hrun, hsz]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left readings_crash_one_axis_events]
    exact (leastBound_le' htb).trans (by omega)

/-- **[Poudel2021FaultTolerant] Theorem 1.1**, p. 117: with one-axis agreement, three colours
suffice for mutual visibility of `N ≥ 3` robots in ASYNC with non-rigid moves and any number of
mobility faults, without collisions and in `O(N)` epochs. -/
theorem obligation_Poudel2021FaultTolerant_crash_one_axis_0_discharged :
    Claims.mutual_visibility.obligation_Poudel2021FaultTolerant_crash_one_axis_0
      model_crash_one_axis model_crash_one_axis_assumptions :=
  ⟨algo, 4, ⟨crash_one_axis_lineWorld, (solver _).1, le_refl 3⟩, fun w _ => (solver w).2.1, trivial,
    ⟨⟨4, fun w _ => (solver w).2.2.2.2⟩, fun w _ => (solver w).2.2.2.1⟩,
    fun w _ => (solver w).2.2.1⟩

end MobilityMatters.Survey.MutualVisibility.CrashOneAxis.Poudel2021FaultTolerant
