module

public import MobilityMatters.Survey.CentralisedTransformations.Models.Assumptions.Sliding
public import MobilityMatters.Survey.CentralisedTransformations.LadderLower
public import MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten

@[expose] public section

/-!
# Centralised transformations, variant `sliding`: `O(n²)` moves, and `Θ(n²)` is tight

The two upper rows of the variant "Rotation and sliding" over the generated model `model_sliding`
(sequential moves, goal up to placement `RunGoalPlaced`, hub task 178).

## The argument

[Michail2019Transformation] Theorem 14 (p. 29): "It suffices to show that any connected shape `A`
can be transformed to a spanning line `L` ... by reversibility of these movements, `A` and `B` can
be transformed to each other via `L`."  With the count of Theorem 15 (p. 29–30, `Θ(n²)`
movements):

* `SlidingFlatten.flatten` (hub subtask #1000 of task 763, proved): every finite connected shape reaches a
  translate of the horizontal line `hline n` in at most `C n² + C` moves.
* **Reversibility** (`move_rev`, `swap_back`, `seqRun_rev`): the inverse of a rotation is a
  rotation (around the same pivot), the inverse of a sliding is a sliding (along the same pair).
* **Translation** (`move_translate`, `seqRun_translate`) and **concatenation** (`seqRun_concat`).
* `plan_exists`: the start shape reaches the line; the target's run to the line, reversed and
  translated, takes that line to a translate of the target, which is `Placed` (quarter turn
  `k = 0`); at most `2 (C n² + C)` moves.
* The row: the plan chosen for each instance, `time ≤` the plan's length (`Nat.find_min'`).

The optimality row is the conjunction of the upper row with the lower row
`obligation_lb_Michail2019Transformation_sliding_0`, proved in `LadderLower.lean` (hub task 178);
that file is imported as the variant's lower-bound lemma file (no `Rows/` file is imported).

## Declared deviations the proof relies on (audit hub task 178, `MODEL_NOTES`)

* Goal up to placement: a translation and a quarter turn (`Placed`, G2 of the task-178 contract;
  [Michail2019Transformation] §2 p. 7, §2.1 p. 9, Def. 16 p. 30).  This proof uses translations
  only.
* Connectivity: the sequential goal does not require the intermediate shapes to be connected, so
  the upper row is weaker than Theorem 14 on that point (the row note "connectivity preserved" is
  not formalised); the lower half is at full strength (Thm 18 remark p. 31).
* Controller: a centralised plan chosen from the whole instance (`Algo := Instance → CentralPlan`),
  no computability of the plan.

## Table

| Source | Lean name | Status |
|---|---|---|
| [Michail2019Transformation] Thm 14 proof (p. 29): "reversibility of these movements" | `move_rev`, `swap_back`, `seqRun_rev` | PROVED |
| translation of moves and runs, concatenation of runs (not from the paper) | `move_translate`, `seqRun_translate`, `seqRun_concat` | PROVED |
| [Michail2019Transformation] Thm 14 with the count of Thm 15: `A → L → B` in `O(n²)` moves | `plan_exists` | PROVED (via `SlidingFlatten.flatten`, hub task 1000) |
| survey row `obligation_Michail2019Transformation_sliding_0_moves` (moves `O(n²)`) over `model_sliding` | `obligation_Michail2019Transformation_sliding_0_moves` | PROVED; connectivity of intermediate shapes not formalised (declared deviation) |
| survey row `obligation_optimal_moves_sliding` (`Θ(n²)` moves) over `model_sliding` | `obligation_optimal_moves_sliding` | PROVED; lower half `LadderLower.obligation_lb_Michail2019Transformation_sliding_0` PROVED |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.RowsSliding

open MobilityMatters.Formalization
open MobilityMatters.Survey.CentralisedTransformations.Models
open MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten

/-! ## Perpendicular unit vectors -/

/-- Facts on a unit vector `u` and a perpendicular unit vector `w`, by the eight cases. -/
theorem perp_facts {u w : Cell} (hu : u ∈ Problems.unit4)
    (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) :
    w ∈ Problems.unit4 ∧ u ≠ 0 ∧ w ≠ 0 ∧ u + w ≠ 0 ∧
      -u ∈ ({Problems.rot90 (-w), -Problems.rot90 (-w)} : Set Cell) ∧
      w ∈ ({Problems.rot90 (-u), -Problems.rot90 (-u)} : Set Cell) := by
  simp only [Problems.unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw ⊢
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl <;>
    norm_num [Problems.rot90, Prod.ext_iff]

/-! ## Reversibility of one move -/

/-- Membership in the shape after a move: `x` lies in `insert p' (S \ {p})` exactly when `x = p'` or `x ∈ S` and `x ≠ p`. Used in `move_rev`. -/
theorem mem_swap {S : Set Cell} {p p' x : Cell} :
    x ∈ insert p' (S \ {p}) ↔ x = p' ∨ (x ∈ S ∧ x ≠ p) := by
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, ne_eq]

/-- Undoing a move gives the shape back. -/
theorem swap_back {S : Set Cell} {p p' : Cell} (hp : p ∈ S) (hp' : p' ∉ S) :
    insert p (insert p' (S \ {p}) \ {p'}) = S := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨rfl | ⟨hx, -⟩, hne⟩)
    · exact hp
    · exact absurd rfl hne
    · exact hx
  · intro hx
    by_cases hxp : x = p
    · exact Or.inl hxp
    · exact Or.inr ⟨Or.inr ⟨hx, hxp⟩, fun h => hp' (h ▸ hx)⟩

/-- **Reversibility** ([Michail2019Transformation] Thm 14 proof, p. 29): the module that moved from
`p` to `p'` can move back by a rotation (around the same pivot) or a sliding (along the same two
modules). -/
theorem move_rev {S : Set Cell} {p p' : Cell} (h : Problems.RotationOrSlidingMove S p p') :
    Problems.RotationOrSlidingMove (insert p' (S \ {p})) p' p := by
  have hs := rotationOrSlidingMove_sound S p p' h
  have hin : ∀ x, x ∈ S → x ≠ p → x ∈ insert p' (S \ {p}) :=
    fun x hx hxp => mem_swap.2 (Or.inr ⟨hx, hxp⟩)
  have hout : ∀ x, x ∉ S → x ≠ p' → x ∉ insert p' (S \ {p}) := by
    intro x hx hxp' hm
    rcases mem_swap.1 hm with h1 | ⟨h1, -⟩
    · exact hxp' h1
    · exact hx h1
  have hpS : p ∉ insert p' (S \ {p}) := by
    intro hm
    rcases mem_swap.1 hm with h1 | ⟨-, h1⟩
    · exact hs.2 (h1 ▸ hs.1)
    · exact h1 rfl
  have hp'S : p' ∈ insert p' (S \ {p}) := Set.mem_insert _ _
  rcases h with ⟨hp, u, hu, w, hw, h1, h2, h3, h4⟩ | ⟨hp, w, hw, u, hu, h1, h2, h3, h4⟩
  · obtain ⟨hwu, hu0, -, -, hrev, -⟩ := perp_facts hu hw
    left
    refine ⟨hp'S, -w, neg_unit4 hwu, -u, hrev, ?_, ?_, ?_, hpS⟩
    · have e : p' + -w = p + u := by rw [h3]; abel
      rw [e]
      exact hin _ h1 (fun h => hu0 (by simpa using h))
    · have e : p' + -u = p + w := by rw [h3]; abel
      rw [e]
      exact hout _ h2 (fun h => hu0 (by rw [h3] at h; simpa using h))
    · rw [h3]; abel
  · obtain ⟨-, -, hu0, hwu, -, hu'⟩ := perp_facts hw hu
    right
    refine ⟨hp'S, -w, neg_unit4 hw, u, hu', ?_, ?_, ?_, hpS⟩
    · have e : p' + u = p + w + u := by rw [h3]
      rw [e]
      exact hin _ h2 (fun h => hwu (by simpa [add_assoc] using h))
    · have e : p' + -w + u = p + u := by rw [h3]; abel
      rw [e]
      exact hin _ h1 (fun h => hu0 (by simpa using h))
    · rw [h3]; abel

/-- A run read backwards is a run. -/
theorem seqRun_rev {c : ℕ → Set Cell} {T : ℕ} (h : SeqRun c T) :
    SeqRun (fun t => c (T - t)) T := by
  intro t ht
  obtain ⟨p, p', hm, he⟩ := h (T - (t + 1)) (by omega)
  have e1 : T - (t + 1) + 1 = T - t := by omega
  rw [e1] at he
  have hs := rotationOrSlidingMove_sound _ _ _ hm
  refine ⟨p', p, ?_, ?_⟩
  · show Problems.RotationOrSlidingMove (c (T - t)) p' p
    rw [he]
    exact move_rev hm
  · show c (T - (t + 1)) = insert p (c (T - t) \ {p'})
    rw [he, swap_back hs.1 hs.2]

/-! ## Translations and concatenation -/

/-- A move translated by `d` is a move. -/
theorem move_translate {S : Set Cell} {p p' : Cell} (d : Cell)
    (h : Problems.RotationOrSlidingMove S p p') :
    Problems.RotationOrSlidingMove ((fun x => x + d) '' S) (p + d) (p' + d) := by
  have key : ∀ x, x + d ∈ (fun y => y + d) '' S ↔ x ∈ S :=
    fun x => (add_left_injective d).mem_set_image
  rcases h with ⟨hp, u, hu, w, hw, h1, h2, h3, h4⟩ | ⟨hp, w, hw, u, hu, h1, h2, h3, h4⟩
  · left
    refine ⟨(key p).2 hp, u, hu, w, hw, ?_, ?_, ?_, ?_⟩
    · have e : p + d + u = p + u + d := by abel
      rw [e, key]; exact h1
    · have e : p + d + w = p + w + d := by abel
      rw [e, key]; exact h2
    · rw [h3]; abel
    · rw [key]; exact h4
  · right
    refine ⟨(key p).2 hp, w, hw, u, hu, ?_, ?_, ?_, ?_⟩
    · have e : p + d + u = p + u + d := by abel
      rw [e, key]; exact h1
    · have e : p + d + w + u = p + w + u + d := by abel
      rw [e, key]; exact h2
    · rw [h3]; abel
    · rw [key]; exact h4

/-- A run translated by `d` is a run. -/
theorem seqRun_translate {c : ℕ → Set Cell} {T : ℕ} (d : Cell) (h : SeqRun c T) :
    SeqRun (fun t => (fun x => x + d) '' c t) T := by
  intro t ht
  obtain ⟨p, p', hm, he⟩ := h t ht
  refine ⟨p + d, p' + d, move_translate d hm, ?_⟩
  show (fun x => x + d) '' c (t + 1) = insert (p' + d) ((fun x => x + d) '' c t \ {p + d})
  rw [he, Set.image_insert_eq, Set.image_sdiff (add_left_injective d), Set.image_singleton]

/-- Two translations compose. -/
theorem image_add_add (L : Set Cell) (a b : Cell) :
    (fun x => x + b) '' ((fun x => x + a) '' L) = (fun x => x + (a + b)) '' L := by
  rw [Set.image_image]
  congr 1
  funext x
  abel

/-- The run `c₁` up to `T₁`, then the run `c₂`. -/
def concatRun (c₁ c₂ : ℕ → Set Cell) (T₁ : ℕ) : ℕ → Set Cell :=
  fun t => if t ≤ T₁ then c₁ t else c₂ (t - T₁)

/-- Before the switch time, `concatRun c₁ c₂ T₁` agrees with `c₁`: for `t ≤ T₁` its value at `t` is `c₁ t`. Used in `seqRun_concat` and `plan_exists`. -/
theorem concat_left {c₁ c₂ : ℕ → Set Cell} {T₁ t : ℕ} (ht : t ≤ T₁) :
    concatRun c₁ c₂ T₁ t = c₁ t := by
  simp [concatRun, ht]

/-- After the switch time, `concatRun c₁ c₂ T₁` follows `c₂`: if the runs meet (`c₁ T₁ = c₂ 0`) and `T₁ ≤ t`, its value at `t` is `c₂ (t - T₁)`. The meeting hypothesis is needed only at `t = T₁`. Used in `seqRun_concat` and `plan_exists`. -/
theorem concat_right {c₁ c₂ : ℕ → Set Cell} {T₁ t : ℕ} (hj : c₁ T₁ = c₂ 0) (ht : T₁ ≤ t) :
    concatRun c₁ c₂ T₁ t = c₂ (t - T₁) := by
  unfold concatRun
  split_ifs with h
  · have e : t = T₁ := by omega
    rw [e, Nat.sub_self]
    exact hj
  · rfl

/-- Two runs that meet concatenate. -/
theorem seqRun_concat {c₁ c₂ : ℕ → Set Cell} {T₁ T₂ : ℕ} (h1 : SeqRun c₁ T₁)
    (h2 : SeqRun c₂ T₂) (hj : c₁ T₁ = c₂ 0) : SeqRun (concatRun c₁ c₂ T₁) (T₁ + T₂) := by
  intro t ht
  by_cases h : t < T₁
  · obtain ⟨p, p', hm, he⟩ := h1 t h
    refine ⟨p, p', ?_, ?_⟩
    · rw [concat_left (le_of_lt h)]; exact hm
    · rw [concat_left (by omega : t + 1 ≤ T₁), concat_left (le_of_lt h)]; exact he
  · obtain ⟨p, p', hm, he⟩ := h2 (t - T₁) (by omega)
    have e : t + 1 - T₁ = t - T₁ + 1 := by omega
    refine ⟨p, p', ?_, ?_⟩
    · rw [concat_right hj (by omega : T₁ ≤ t)]; exact hm
    · rw [concat_right hj (by omega : T₁ ≤ t + 1), concat_right hj (by omega : T₁ ≤ t), e]
      exact he

/-! ## The transformation of an instance -/

/-- The run `c` over `T` steps, read backwards and translated by `d`. -/
def revTr (c : ℕ → Set Cell) (T : ℕ) (d : Cell) : ℕ → Set Cell :=
  fun t => (fun x => x + d) '' c (T - t)

/-- **[Michail2019Transformation] Theorem 14 with the count of Theorem 15**: every instance has a
run from its start shape to a placed copy of its target shape with at most `2 (C n² + C)` moves.
PROVED via `SlidingFlatten.flatten` (hub task 1000). -/
theorem plan_exists : ∃ C : ℕ, ∀ w : Instance, ∃ (c : ℕ → Set Cell) (T : ℕ),
    c 0 = w.start ∧ Placed w.target (c T) ∧ SeqRun c T ∧
      T ≤ 2 * (C * w.start.ncard ^ 2 + C) := by
  obtain ⟨C, hC⟩ := flatten
  refine ⟨C, fun w => ?_⟩
  have hne : w.start.Nonempty :=
    Set.nonempty_coe_sort.mp (SimpleGraph.Connected.nonempty w.start_connected)
  have hpos : 0 < w.start.ncard := (Set.ncard_pos w.start_finite).2 hne
  have hBf : w.target.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [← w.same_size]; omega)
  obtain ⟨cA, TA, vA, hA0, hAr, hAT, hAle⟩ := hC w.start w.start_connected w.start_finite
  obtain ⟨cB, TB, vB, hB0, hBr, hBT, hBle⟩ := hC w.target w.target_connected hBf
  rw [← w.same_size] at hBT hBle
  have hr : SeqRun (revTr cB TB (vA - vB)) TB := seqRun_translate _ (seqRun_rev hBr)
  have hvd : vB + (vA - vB) = vA := by abel
  have hj : cA TA = revTr cB TB (vA - vB) 0 := by
    show cA TA = (fun x => x + (vA - vB)) '' cB (TB - 0)
    rw [Nat.sub_zero, hBT, hAT, image_add_add, hvd]
  refine ⟨concatRun cA (revTr cB TB (vA - vB)) TA, TA + TB, ?_, ?_, seqRun_concat hAr hr hj, ?_⟩
  · rw [concat_left (Nat.zero_le _)]; exact hA0
  · rw [concat_right hj (by omega), Nat.add_sub_cancel_left]
    refine ⟨0, by norm_num, vA - vB, ?_⟩
    show (fun x => x + (vA - vB)) '' cB (TB - TB) = _
    rw [Nat.sub_self, hB0]
    simp [rotQ]
  · rw [two_mul]; exact Nat.add_le_add hAle hBle

/-! ## The rows -/

/-- **[Michail2019Transformation], Theorems 14–15**: `O(n²)` sequential moves suffice for every
instance, on the generated row over the generated model `model_sliding`.  PROVED via
`SlidingFlatten.flatten` (hub task 1000). -/
theorem obligation_Michail2019Transformation_sliding_0_moves :
    Claims.centralised_transformations.obligation_Michail2019Transformation_sliding_0_moves
      model_sliding model_sliding_assumptions := by
  obtain ⟨C, hC⟩ := plan_exists
  choose c T h0 hP hR hT using hC
  refine ⟨fun w => (⟨c w, T w⟩ : Assemble.Matter.CentralPlan), 2 * C,
    ⟨trivialInstance, trivial, trivial⟩, trivial, trivial,
    ⟨⟨2 * C, fun w _ => ?_⟩, fun w _ => ⟨T w, h0 w, T w, le_rfl, hP w, hR w⟩⟩,
    fun w _ => ⟨h0 w, T w, hP w, hR w⟩⟩
  have hb : Assemble.Matter.Centralised.TimeBound parts_sliding
      (⟨c w, T w⟩ : Assemble.Matter.CentralPlan) w (T w) :=
    ⟨h0 w, T w, le_rfl, hP w, hR w⟩
  have hle : Assemble.Matter.Centralised.time parts_sliding
      (⟨c w, T w⟩ : Assemble.Matter.CentralPlan) w ≤ T w := by
    unfold Assemble.Matter.Centralised.time
    split
    · rename_i hex
      classical exact Nat.find_min' hex hb
    · exact Nat.zero_le _
  show Assemble.Matter.Centralised.time parts_sliding
      (⟨c w, T w⟩ : Assemble.Matter.CentralPlan) w ≤ 2 * C * w.start.ncard ^ 2 + 2 * C
  calc _ ≤ T w := hle
    _ ≤ 2 * (C * w.start.ncard ^ 2 + C) := hT w
    _ = 2 * C * w.start.ncard ^ 2 + 2 * C := by ring

/-- **[Michail2019Transformation], Theorems 14, 15 and 18**: `Θ(n²)` sequential moves, on the
generated optimality row over `model_sliding`: the upper row above and the lower row of
`LadderLower.lean` (hub task 178). -/
theorem obligation_optimal_moves_sliding :
    Claims.centralised_transformations.obligation_optimal_moves_sliding
      model_sliding model_sliding_assumptions :=
  ⟨obligation_Michail2019Transformation_sliding_0_moves,
    LadderLower.obligation_lb_Michail2019Transformation_sliding_0⟩

end MobilityMatters.Survey.CentralisedTransformations.RowsSliding
