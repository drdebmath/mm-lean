module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFourSED

@[expose] public section

/-!
# Shared helpers: a period-2 real list alternates (cleanup #6676)

Shared by `AsyncCirclePhaseMoveAllStart` (`mas_par`, `mas_rev`) and `AsyncPreRegularCoverBiJob`
(`bj_par`, `bj_rev`), which proved identical statements.

| Source | Lean name | Status |
| --- | --- | --- |
| §3 period 2: entries depend on the parity of the index | `dup_mas_par` | PROVED |
| §3 period 2, even length: reverse is the rotation by one | `dup_mas_rev` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

/-- A real list invariant under `rotate 2` (length at least 2) has period 2: at every index `j` inside the list, `A[j]? = A[j % 2]?`. -/
theorem dup_mas_par {A : List ℝ} (h2 : A.rotate 2 = A) (hl : 2 ≤ A.length) {j : ℕ}
    (hj : j < A.length) : A[j]? = A[j % 2]? := by
  have e := congrArg (fun l : List ℝ => l[0]?) (p4s_rot_mod h2 j)
  rw [List.getElem?_rotate (by omega), List.getElem?_rotate (by omega), Nat.zero_add,
    Nat.zero_add, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega : j % 2 < A.length)] at e
  exact e

/-- A real list of even length at least 2 invariant under `rotate 2` is its own reverse up to one cyclic shift: `A.reverse = A.rotate 1`. -/
theorem dup_mas_rev {A : List ℝ} (h2 : A.rotate 2 = A) (hl : 2 ≤ A.length)
    (hev : A.length % 2 = 0) : A.reverse = A.rotate 1 := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < A.length
  · rw [List.getElem?_rotate hi, List.getElem?_reverse hi,
      dup_mas_par h2 hl (by omega : A.length - 1 - i < A.length),
      dup_mas_par h2 hl (Nat.mod_lt _ (by omega))]
    have hpar : (A.length - 1 - i) % 2 = ((i + 1) % A.length) % 2 := by
      rcases Nat.lt_or_ge (i + 1) A.length with h | h
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show i + 1 = A.length by omega, Nat.mod_self]; omega
    rw [hpar]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
