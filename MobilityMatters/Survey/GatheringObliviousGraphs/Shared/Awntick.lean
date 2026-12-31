module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# Division and remainder of a counter that advances one step

Shared by the 5-ring tower adversaries (`RingRRUC.FiveTowerAwayStayAllAwayNear`,
`FiveTowerMoveAAllAwayAcross`, `FiveTowerMoveAAllAwayNear`), which each carried an identical copy.

| source | Lean | status |
|---|---|---|
| arithmetic helper (no paper statement) | `tick_div_mod`, `tick_step` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- `t = r + k * q` with `r < k` gives `t / k = q` and `t % k = r`. -/
theorem tick_div_mod {k q r t : ℕ} (hk : 0 < k) (hr : r < k)
    (ht : t = r + k * q) : t / k = q ∧ t % k = r := by
  have hm : t % k = r := by
    calc
      t % k = (r + k * q) % k := congrArg (fun x => x % k) ht
      _ = r := by
        rw [Nat.add_mod]
        simp [Nat.mod_eq_of_lt hr]
  have hh : k * (t / k) = k * q := by
    have hd := Nat.mod_add_div t k
    omega
  refine ⟨?_, hm⟩
  exact Nat.eq_of_mul_eq_mul_left hk hh

/-- One step of a counter `t` read as (quotient, remainder) modulo `k`. -/
theorem tick_step (k t : ℕ) (hk : 0 < k) :
    ((t + 1) / k = t / k ∧ (t + 1) % k = t % k + 1) ∨
    ((t + 1) / k = t / k + 1 ∧ (t + 1) % k = 0 ∧ t % k + 1 = k) := by
  have hd := Nat.mod_add_div t k
  have hlt := Nat.mod_lt t hk
  by_cases hr : t % k + 1 < k
  · exact Or.inl (tick_div_mod hk hr (by omega : t + 1 = (t % k + 1) + k * (t / k)))
  · have he : t % k + 1 = k := by omega
    have ht : t + 1 = 0 + k * (t / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨hq, hm⟩ := tick_div_mod hk hk ht
    exact Or.inr ⟨hq, hm, he⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
