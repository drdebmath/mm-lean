module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Thin.Width2
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Thin.Width3
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.A1Thin.Width4

@[expose] public section

/-! Bramas2026AsyncGrid, §4.1; supplementary thin-grid cases (GR4). -/

/-!
| Source | Lean name | Status |
|---|---|---|
| Grids with at most four nodes (excluded by the paper, GR4) | `a1Cover` | PROVED |
| Supplementary thin grids in the hub model: widths two and three, and a side-four rule set of the hub's own (wall following, not the paper's special rules of §4.1, PDF p. 10, footnote 4) | `a1Thin` | PROVED (hub task 601) from `a1ThinWidth2` (#607), `a1ThinWidth3` (#608), `a1ThinWidth4` (#609) |
| `1 × b` and `a × 1` lines with more than four nodes | none | NOT FORMALISED: outside the contract (ruling of 21 Nov 2026); `A1Thin/Width1.lean` (#606, cancelled) is kept as a record and is not imported |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- The stationary rule: every robot stays where it is. -/
def a1StayRule : Rule 1 := fun _ => (0, .stay)

/-- A placement of four robots covering every node of a grid with at most four nodes:
robot `i` stands on node `(i mod a, (i div a) mod b)`. -/
def a1CoverStart (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 4) : Fin a × Fin b :=
  (⟨i.val % a, Nat.mod_lt _ ha⟩, ⟨(i.val / a) % b, Nat.mod_lt _ hb⟩)

theorem a1CoverStart_surjective (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 4) :
    Function.Surjective (a1CoverStart a b ha hb) := by
  rintro ⟨x, y⟩
  have hx := x.isLt
  have hy := y.isLt
  have hlt : x.val + a * y.val < 4 := by
    have : x.val + a * y.val < a * b := by
      calc x.val + a * y.val < a + a * y.val := by omega
        _ = a * (y.val + 1) := by ring
        _ ≤ a * b := Nat.mul_le_mul_left _ hy
    omega
  refine ⟨⟨x.val + a * y.val, hlt⟩, ?_⟩
  have hapos : 0 < a := ha
  have h1 : (x.val + a * y.val) % a = x.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have h2 : (x.val + a * y.val) / a = y.val := by
    rw [Nat.add_mul_div_left _ _ hapos, Nat.div_eq_of_lt hx, zero_add]
  simp only [a1CoverStart]
  ext
  · simp [h1]
  · simp [h2, Nat.mod_eq_of_lt hy]

open MobilityMatters.Common in
/-- On a grid with at most four nodes, four robots that never move cover every node
(stationary cover; the paper excludes these grids, GR4). -/
theorem a1Cover (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 4) :
    ∃ (start : Fin 4 → Fin a × Fin b) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule := by
  refine ⟨a1CoverStart a b ha hb, a1StayRule, ?_⟩
  intro e h0 _ _ v T
  have hconst : ∀ t, e.conf t = e.conf 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [e.step_eq t, ih]
      funext i
      by_cases hi : i ∈ e.sched t
      · refine Prod.ext (Prod.ext ?_ (Subsingleton.elim (α := Fin 1) _ _))
          (Subsingleton.elim (α := Fin 1) _ _)
        simp only [step, hi, ite_true]
        rfl
      · exact step_inactive _ _ _ _ _ hi
  obtain ⟨i, hi⟩ := a1CoverStart_surjective a b ha hb hab v
  refine ⟨T, le_rfl, i, ?_⟩
  rw [hconst T, h0]
  exact hi

/-- A per-grid certificate for A1 on the thin grids that are not lines: both sides at least two
and one side at most four, or at most four nodes. The `1 × b` and `a × 1` lines with more than
four nodes are excluded (coordinator ruling of 21 Nov 2026 on #601: Bramas2026AsyncGrid §2,
PDF p. 4, quantifies only over grids with at least `n` lines and columns, engine finding GR4,
and the searches of #606 indicate that no such rule explores long lines). -/
theorem a1Thin (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsize : (2 ≤ a ∧ 2 ≤ b ∧ (a ≤ 4 ∨ b ≤ 4)) ∨ a * b ≤ 4) :
    ∃ (start : Fin 4 → Fin a × Fin b) (rule : Rule 1),
      Explores (fun _ => 0) 0 start rule := by
  rcases hsize with ⟨h2a, h2b, h⟩ | hab
  swap
  · exact a1Cover a b ha hb hab
  by_cases hab : a * b ≤ 4
  · exact a1Cover a b ha hb hab
  rw [not_le] at hab
  rcases h with h | h
  · interval_cases a
    · exact a1ThinWidth2 2 b (Or.inl ⟨rfl, by omega⟩)
    · rcases (show b = 2 ∨ 3 ≤ b by omega) with hb2 | hb3
      · exact a1ThinWidth2 3 b (Or.inr ⟨hb2, le_rfl⟩)
      · exact a1ThinWidth3 3 b (Or.inl ⟨rfl, hb3⟩)
    · rcases (show b = 2 ∨ b = 3 ∨ 4 ≤ b by omega) with hb2 | hb3 | hb4
      · exact a1ThinWidth2 4 b (Or.inr ⟨hb2, by norm_num⟩)
      · exact a1ThinWidth3 4 b (Or.inr ⟨hb3, by norm_num⟩)
      · exact a1ThinWidth4 4 b (Or.inl ⟨rfl, hb4⟩)
  · interval_cases b
    · exact a1ThinWidth2 a 2 (Or.inr ⟨rfl, by omega⟩)
    · rcases (show a = 2 ∨ 3 ≤ a by omega) with ha2 | ha3
      · exact a1ThinWidth2 a 3 (Or.inl ⟨ha2, le_rfl⟩)
      · exact a1ThinWidth3 a 3 (Or.inr ⟨rfl, ha3⟩)
    · rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with ha2 | ha3 | ha4
      · exact a1ThinWidth2 a 4 (Or.inl ⟨ha2, by norm_num⟩)
      · exact a1ThinWidth3 a 4 (Or.inl ⟨ha3, by norm_num⟩)
      · exact a1ThinWidth4 a 4 (Or.inr ⟨rfl, ha4⟩)

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
