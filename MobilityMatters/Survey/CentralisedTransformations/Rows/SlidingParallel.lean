module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.ToLine
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.FromLine

@[expose] public section

/-!
# Centralised transformations, variant `sliding`: the parallel-time rows

Hub task #150.  The rows of the survey on the measure `time` of the variant "Rotation and sliding"
are read over `model_sliding_parallel` (valid parallel steps, `Assemble/Matter/Centralised/
Parallel.lean`; [Michail2019Transformation] §2 fn. 1 p. 6, §5.1 p. 32), scored by the number of
parallel steps `parTime`.

## The lower bound `Ω(n)`: the distance argument

Instances: `LadderLower.ladderInstance m` (hub task #111), the ladder of `n = 2 (m + 1)` cells into
the line of as many cells.  The ladder lies in the box `[0, m + 1]²` (`ladder_box`).  In a valid
parallel step every module that moves makes one rotation or one sliding, which changes each of its
coordinates by at most one (`LadderLower.move_width`, `move_height`), and every other module stays,
so after `T` steps the shape lies in `[-T, m + 1 + T]²` (`box_step`, `box_run`).  The target line,
placed anywhere (a quarter turn and a translation, `Placed`), has two cells `2 m + 1` apart in one
coordinate (`placed_line_far`), hence `2 m + 1 ≤ m + 1 + 2 T`, `m ≤ 2 T` and `n ≤ 4 T + 2`
(`ladder_parTime`).  The bound holds under either reading of the parallel step (it uses only the
allowed moves, not the swept areas nor connectivity).

The survey cites Proposition 15 (p. 34) for this lower bound: two shapes at distance `d(A, B) = 2`
that need `Ω(n)` parallel time.  The row (`NeedsOmegaTimeT M size`) asks only for some family of
instances; it is proved here with the ladder-to-line family, whose `Ω(n)` comes from the
displacement alone.  The stronger statement of Proposition 15 (the shapes at distance 2) is
NOT FORMALISED.

## The upper bound `O(n)`: to a line and back

[Michail2019Transformation] Theorem 19 (p. 32), with Proposition 14 (p. 32) as its ladder case:
the start shape goes to a line placed anywhere in `O(n)` valid parallel steps
(`SlidingParallel.toLine`, hub task #1718) and the line goes to the target placed anywhere in
`O(n)` steps (`SlidingParallel.fromLine`, hub task #1719, "and inversely"); `glue` concatenates the
two runs (`glue_valid`, `plan_exists`).  The algorithm chooses, for each instance, the glued plan.

The statement is the paper's; the schedule behind `toLine` and `fromLine` is **not** the paper's
pipelined perimeter walk.  The shape is first compacted into a skyline by a schedule of our own
(`compact_skyline`, hub task #1765: modules move as holes inside a thick body, an idea from
Akitaya et al., *Sliding Squares in Parallel*, arXiv 2412.05523v2), then the skyline is drained into
the line (`skyline_drain`, hub task #1764), which generalises the pipelining of Proposition 14.

## Table

| source | Lean name | status |
|---|---|---|
| distance per step (§2 p. 6, fn. 1) | `box_step`, `box_run` | PROVED |
| ladder → line needs `Ω(n)` parallel steps | `ladder_parTime` | PROVED |
| row `lb_Michail2019Transformation_sliding_1` (`Ω(n)`; Prop. 15 cited by the survey) | `obligation_lb_Michail2019Transformation_sliding_1` | PROVED (ladder → line family; Prop. 15's distance-2 pair NOT FORMALISED) |
| Thm 19 p. 32, shape → line (own schedule, not the paper's perimeter walk) | `SlidingParallel.toLine` (ToLine.lean) | PROVED |
| Thm 19 p. 32, line → shape (own schedule, reversed) | `SlidingParallel.fromLine` (FromLine.lean) | PROVED |
| Thm 19 p. 32, any shape → any shape of the same size, through a line | `plan_exists` | PROVED |
| row `Michail2019Transformation_sliding_0` (`O(n)`, Prop. 14, Thm 19) | `obligation_Michail2019Transformation_sliding_0` | PROVED |
| row `optimal_time_sliding` (`Θ(n)`) | `obligation_optimal_time_sliding` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.

[Michail2019Transformation]: https://arxiv.org/abs/1703.04381
-/

namespace MobilityMatters.Survey.CentralisedTransformations.RowsSlidingParallel

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Survey.CentralisedTransformations.Models
open MobilityMatters.Survey.CentralisedTransformations.LadderLower

/-! ## The lower bound: the distance argument -/

/-- The cell `x` lies in the box `[-r, a + r] × [-r, a + r]`. -/
def InBox (r : ℕ) (a : ℤ) (x : Cell) : Prop :=
  -(r : ℤ) ≤ x.1 ∧ x.1 ≤ a + r ∧ -(r : ℤ) ≤ x.2 ∧ x.2 ≤ a + r

/-- One valid parallel step widens the box containing the shape by at most one cell on each
side: every module moves to a cell at distance at most one in each coordinate. -/
theorem box_step {S S' : Set Cell} {P : Finset Cell} {f : Cell → Cell} {a : ℤ} {r : ℕ}
    (h : ValidParallelStep Problems.RotationOrSlidingMove S S' P f)
    (hS : ∀ x ∈ S, InBox r a x) : ∀ x ∈ S', InBox (r + 1) a x := by
  obtain ⟨⟨hmove, -, -, -, hS'⟩, -, -⟩ := h
  intro x hx
  rw [hS'] at hx
  unfold InBox
  push_cast
  rcases hx with ⟨hxS, -⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hS x hxS
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hm := hmove p hp
    have hpS : p ∈ S := by rcases hm with h | h <;> exact h.1
    obtain ⟨h1, h2, h3, h4⟩ := hS p hpS
    have hw := move_width hm
    have hh := move_height hm
    exact ⟨by linarith [hw.1], by linarith [hw.2], by linarith [hh.1], by linarith [hh.2]⟩

/-- After `t` valid parallel steps the shape lies in the start box widened by `t`. -/
theorem box_run {c : ℕ → Set Cell} {P : ℕ → Finset Cell} {f : ℕ → Cell → Cell} {a : ℤ}
    {T : ℕ} (h0 : ∀ x ∈ c 0, InBox 0 a x)
    (hs : ∀ t < T, ValidParallelStep Problems.RotationOrSlidingMove (c t) (c (t + 1))
      (P t) (f t)) :
    ∀ t ≤ T, ∀ x ∈ c t, InBox t a x := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih => intro ht; exact box_step (hs t (by omega)) (ih (by omega))

/-- The ladder of `2 (m + 1)` cells lies in the box `[0, m + 1]²`. -/
theorem ladder_box (m : ℕ) : ∀ x ∈ ladder (2 * (m + 1)), InBox 0 ((m : ℤ) + 1) x := by
  rintro _ ⟨k, hk, rfl⟩
  simp only [Set.mem_Iio] at hk
  have h1 : (k + 1) / 2 ≤ m + 1 := by omega
  have h2 : k / 2 ≤ m + 1 := by omega
  have h1' : (((k + 1) / 2 : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast h1
  have h2' : ((k / 2 : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast h2
  have h3 : (0 : ℤ) ≤ (((k + 1) / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
  have h4 : (0 : ℤ) ≤ ((k / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
  unfold InBox ladderCell
  simp only [Nat.cast_zero, neg_zero, add_zero]
  exact ⟨h3, h1', h4, h2'⟩

/-- A line of `n` cells placed anywhere has two cells `n - 1` apart in one coordinate. -/
theorem placed_line_far {n : ℕ} (hn : 0 < n) {S : Set Cell} (h : Placed (line n) S) :
    ∃ a ∈ S, ∃ b ∈ S, ((n : ℤ) - 1 ≤ |b.1 - a.1|) ∨ ((n : ℤ) - 1 ≤ |b.2 - a.2|) := by
  obtain ⟨k, hk, v, rfl⟩ := h
  have h0 : lineCell 0 ∈ line n := ⟨0, hn, rfl⟩
  have h1 : lineCell (n - 1) ∈ line n := ⟨n - 1, by simp only [Set.mem_Iio]; omega, rfl⟩
  refine ⟨_, ⟨_, h0, rfl⟩, _, ⟨_, h1, rfl⟩, ?_⟩
  have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  interval_cases k
  · left; simp [rotQ, lineCell, hc, le_abs_self]
  · right; simp [rotQ, lineCell, Problems.rot90, hc, le_abs_self]
  · left; simp [rotQ, lineCell, Problems.rot90, hc]
    rw [abs_sub_comm]; linarith [le_abs_self ((n : ℤ) - 1)]
  · right; simp [rotQ, lineCell, Problems.rot90, hc]
    rw [abs_sub_comm]; linarith [le_abs_self ((n : ℤ) - 1)]

/-- The parallel time of a time-bounded plan is a parallel time bound. -/
theorem parTime_spec (alg : model_sliding_parallel.Algo) (w : model_sliding_parallel.World)
    (hb : model_sliding_parallel.timeBounded alg w) :
    ParTimeBound parts_sliding (alg w) w (model_sliding_parallel.time alg w) := by
  show ParTimeBound parts_sliding (alg w) w (parTime parts_sliding (alg w) w)
  unfold parTime
  split
  · rename_i h; classical exact Nat.find_spec h
  · exact absurd hb ‹_›

/-- **The distance bound**: on the ladder instance of size `2 (m + 1)`, every time-bounded plan
takes at least `m / 2` parallel steps.  The ladder lies in the box `[0, m + 1]²`; after `T`
parallel steps the shape lies in `[-T, m + 1 + T]²`; a line of `2 m + 2` cells, placed anywhere,
has two cells `2 m + 1` apart in one coordinate. -/
theorem ladder_parTime (alg : model_sliding_parallel.Algo) (m : ℕ)
    (hb : model_sliding_parallel.timeBounded alg (ladderInstance m)) :
    m ≤ 2 * model_sliding_parallel.time alg (ladderInstance m) := by
  obtain ⟨h0, T, hTm, hP, hs⟩ := parTime_spec alg _ hb
  have hbox := box_run (a := (m : ℤ) + 1) (c := (alg (ladderInstance m)).shapes)
    (by rw [h0]; exact ladder_box m) hs T le_rfl
  obtain ⟨a, ha, b, hb', hab⟩ := placed_line_far (n := 2 * (m + 1)) (by omega) hP
  obtain ⟨a1, a2, a3, a4⟩ := hbox a ha
  obtain ⟨b1, b2, b3, b4⟩ := hbox b hb'
  have key : (m : ℤ) ≤ 2 * T := by
    push_cast at hab
    rcases hab with h | h
    · have := abs_le.mpr (show -((m : ℤ) + 1 + 2 * T) ≤ b.1 - a.1 ∧
        b.1 - a.1 ≤ (m : ℤ) + 1 + 2 * T from ⟨by linarith, by linarith⟩)
      linarith
    · have := abs_le.mpr (show -((m : ℤ) + 1 + 2 * T) ≤ b.2 - a.2 ∧
        b.2 - a.2 ≤ (m : ℤ) + 1 + 2 * T from ⟨by linarith, by linarith⟩)
      linarith
  have : m ≤ 2 * T := by exact_mod_cast key
  omega

/-- **[Michail2019Transformation], `Ω(n)` parallel time** (the survey cites Proposition 15, p. 34),
on the generated row over `model_sliding_parallel`: the ladder-to-line instances. -/
theorem obligation_lb_Michail2019Transformation_sliding_1 :
    Claims.centralised_transformations.obligation_lb_Michail2019Transformation_sliding_1
      model_sliding_parallel model_sliding_parallel_assumptions := by
  intro alg _
  refine ⟨4, by norm_num, fun N => ⟨ladderInstance N, trivial, trivial, ?_, ?_⟩⟩
  · show N ≤ (ladder (2 * (N + 1))).ncard
    rw [ladder_ncard]; omega
  · by_cases hb : model_sliding_parallel.timeBounded alg (ladderInstance N)
    · right
      have h := ladder_parTime alg N hb
      show (ladder (2 * (N + 1))).ncard ≤ _
      rw [ladder_ncard]; omega
    · exact Or.inl hb

/-! ## The upper bound: to a line and back -/

/-- Two runs, one after the other: the run `c₁` for `T₁` steps, then the run `c₂`. -/
def glue (T₁ : ℕ) (c₁ c₂ : ℕ → Set Cell) (P₁ P₂ : ℕ → Finset Cell)
    (f₁ f₂ : ℕ → Cell → Cell) : ParPlan where
  shapes t := if t < T₁ then c₁ t else c₂ (t - T₁)
  moved t := if t < T₁ then P₁ t else P₂ (t - T₁)
  dest t := if t < T₁ then f₁ t else f₂ (t - T₁)

/-- The glued plan makes valid parallel steps when both runs do and the first ends where the
second starts. -/
theorem glue_valid {Move : Set Cell → Cell → Cell → Prop} {T₁ T₂ : ℕ} {c₁ c₂ : ℕ → Set Cell}
    {P₁ P₂ : ℕ → Finset Cell} {f₁ f₂ : ℕ → Cell → Cell}
    (h1 : ∀ t < T₁, ValidParallelStep Move (c₁ t) (c₁ (t + 1)) (P₁ t) (f₁ t))
    (h2 : ∀ t < T₂, ValidParallelStep Move (c₂ t) (c₂ (t + 1)) (P₂ t) (f₂ t))
    (hm : c₁ T₁ = c₂ 0) :
    ∀ t < T₁ + T₂, ValidParallelStep Move ((glue T₁ c₁ c₂ P₁ P₂ f₁ f₂).shapes t)
      ((glue T₁ c₁ c₂ P₁ P₂ f₁ f₂).shapes (t + 1)) ((glue T₁ c₁ c₂ P₁ P₂ f₁ f₂).moved t)
      ((glue T₁ c₁ c₂ P₁ P₂ f₁ f₂).dest t) := by
  intro t ht
  by_cases h : t < T₁
  · by_cases h' : t + 1 < T₁
    · simp only [glue, h, h', ↓reduceIte]; exact h1 t h
    · have e : t + 1 = T₁ := by omega
      have hc : c₂ (t + 1 - T₁) = c₁ (t + 1) := by rw [e, Nat.sub_self, hm]
      simp only [glue, h, h', ↓reduceIte]
      rw [hc]; exact h1 t h
  · have h' : ¬ t + 1 < T₁ := by omega
    simp only [glue, h, h', ↓reduceIte]
    have e : t + 1 - T₁ = t - T₁ + 1 := by omega
    rw [e]; exact h2 _ (by omega)

/-- A connected shape is nonempty, so an instance has at least one module. -/
theorem start_ncard_pos (w : Instance) : 0 < w.start.ncard := by
  obtain ⟨⟨x, hx⟩⟩ := w.start_connected.nonempty
  exact (Set.ncard_pos w.start_finite).mpr ⟨x, hx⟩

/-- The target shape of an instance is finite (it has as many modules as the start, at least one). -/
theorem target_finite (w : Instance) : w.target.Finite := by
  by_contra h
  have h1 := Set.Infinite.ncard h
  have h2 := start_ncard_pos w
  rw [w.same_size] at h2
  omega

/-- **To a line and back**: for one constant `K`, every instance has a plan reaching its target
within `K n + K` valid parallel steps. -/
theorem plan_exists : ∃ K : ℕ, ∀ w : Instance, ∃ pl : ParPlan,
    ParTimeBound parts_sliding pl w (K * w.start.ncard + K) := by
  obtain ⟨K₁, hA⟩ := SlidingParallel.toLine
  obtain ⟨K₂, hB⟩ := SlidingParallel.fromLine
  refine ⟨K₁ + K₂, fun w => ?_⟩
  obtain ⟨c₁, P₁, f₁, T₁, h0, hL, hT₁, hs₁⟩ := hA w.start w.start_connected w.start_finite
  rw [w.same_size] at hL
  obtain ⟨c₂, P₂, f₂, T₂, h0', hF, hT₂, hs₂⟩ :=
    hB w.target w.target_connected (target_finite w) _ hL
  rw [← w.same_size] at hT₂
  refine ⟨glue T₁ c₁ c₂ P₁ P₂ f₁ f₂, ?_⟩
  unfold ParTimeBound
  refine ⟨?_, T₁ + T₂, ?_, ?_, glue_valid hs₁ hs₂ h0'.symm⟩
  · show (if 0 < T₁ then c₁ 0 else c₂ (0 - T₁)) = w.start
    split_ifs with h
    · exact h0
    · have hz : T₁ = 0 := by omega
      subst hz
      rw [Nat.sub_zero, h0', h0]
  · rw [add_mul]; linarith
  · show Placed w.target (if T₁ + T₂ < T₁ then c₁ (T₁ + T₂) else c₂ (T₁ + T₂ - T₁))
    simp only [show ¬ (T₁ + T₂ < T₁) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact hF

/-- **[Michail2019Transformation] Proposition 14 and Theorem 19 (p. 32)**: `O(n)` parallel time, on
the generated row over `model_sliding_parallel`. -/
theorem obligation_Michail2019Transformation_sliding_0 :
    Claims.centralised_transformations.obligation_Michail2019Transformation_sliding_0
      model_sliding_parallel model_sliding_parallel_assumptions := by
  obtain ⟨K, hK⟩ := plan_exists
  choose pl hpl using hK
  refine ⟨pl, 0, ⟨⟨trivialInstance, trivial, trivial⟩, trivial, trivial, ?_, ?_⟩⟩
  · refine ⟨⟨K, fun w _ => parTime_le (hpl w)⟩, fun w _ => ⟨_, hpl w⟩⟩
  · intro w _
    exact (parGoalOf_iff_exists_parTimeBound _ _ _).2 ⟨_, hpl w⟩

/-- **`Θ(n)` parallel time**: the two rows above. -/
theorem obligation_optimal_time_sliding :
    Claims.centralised_transformations.obligation_optimal_time_sliding
      model_sliding_parallel model_sliding_parallel_assumptions :=
  ⟨obligation_Michail2019Transformation_sliding_0,
    obligation_lb_Michail2019Transformation_sliding_1⟩

end MobilityMatters.Survey.CentralisedTransformations.RowsSlidingParallel
