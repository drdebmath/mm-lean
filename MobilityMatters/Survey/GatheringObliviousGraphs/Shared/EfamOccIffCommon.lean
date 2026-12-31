module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared: occupancy and one-step update for 5-ring block plans

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim): occupancy of a block plan at a turn, from the blocks | `common_occ_iff` | PROVED |
| helper (no survey claim): the configuration at the next turn of a chained plan | `common_cfg_next` | PROVED |

Reusable helpers for the `FiveFourEsmoFwdAMove` and `FiveFourEsmoFwdTIsoMoveFree` files of
`RingRRUC`. Their per-file private copies `efam_occ_iff` / `eftf_occ_iff` and
`efam_cfg_next` / `eftf_cfg_next` (stated for `ZMod 5`) are kept as thin applications of
`common_occ_iff` and `common_cfg_next`, preserving their names and statements. The per-file
`_N`, `_D` and `_occ` definitions delegate to `common_N`, `common_D` and `common_occ`; the per-file `_cfg` keep their own bodies, which unfold to the body of `common_cfg`. No new survey claim.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EfamOccIffCommon

open MobilityMatters.Assemble.ObliviousGraphGathering

abbrev CommonPlan := List (ZMod 5 × ZMod 5 × Bool)

/-- The starting node, in the plan's coordinates, of block `β` in `pl`. If `β` is out of range, `pl.getD` supplies `(0, 0, false)`, so the result is `0`. -/
def common_N (pl : CommonPlan) (β : ℕ) : ZMod 5 := (pl.getD β (0, 0, false)).1
/-- The displacement, in the plan's coordinates, of block `β` in `pl`. If `β` is out of range, `pl.getD` supplies `(0, 0, false)`, so the result is `0`. -/
def common_D (pl : CommonPlan) (β : ℕ) : ZMod 5 := (pl.getD β (0, 0, false)).2.1

/-- The occupied nodes when the active robot is in block `β` (`f`: an earlier robot of the
block has already moved). -/
def common_occ (pl : CommonPlan) (β : ℕ) (f : Bool) (u : ZMod 5) : Bool :=
  (List.range β).any (fun g => common_N pl g + common_D pl g == u) ||
    (f && common_N pl β + common_D pl β == u) || common_N pl β == u ||
    (List.range pl.length).any (fun g => decide (β < g) && common_N pl g == u)

/-- The occupied nodes at the turn of slot `i`, from the blocks. -/
theorem common_occ_iff {k : ℕ} (pl : CommonPlan) (bl : Fin k → ℕ) (hmono : Monotone bl)
    (hlt : ∀ j, bl j < pl.length) (hsurj : ∀ β, β < pl.length → ∃ j, bl j = β)
    (i : Fin k) (u : ZMod 5) :
    (∃ j : Fin k, common_N pl (bl j) + (if j.val < i.val then common_D pl (bl j) else 0) = u) ↔
      common_occ pl (bl i) (decide (∃ j : Fin k, j.val < i.val ∧ bl j = bl i)) u = true := by
  simp only [common_occ, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    rcases lt_trichotomy (bl j) (bl i) with h | h | h
    · have hji : j.val < i.val := by
        by_contra hc
        have := hmono (Fin.le_iff_val_le_val.mpr (not_lt.mp hc) : i ≤ j)
        omega
      rw [ite_eq_left hji] at hj
      exact Or.inl (Or.inl (Or.inl ⟨bl j, h, hj⟩))
    · by_cases hji : j.val < i.val
      · rw [ite_eq_left hji] at hj
        exact Or.inl (Or.inl (Or.inr ⟨⟨j, hji, h⟩, by rw [← h]; exact hj⟩))
      · rw [ite_eq_right hji, add_zero] at hj
        exact Or.inl (Or.inr (by rw [← h]; exact hj))
    · have hji : ¬ j.val < i.val := fun hc => by
        have := hmono (Fin.le_iff_val_le_val.mpr hc.le : j ≤ i)
        omega
      rw [ite_eq_right hji, add_zero] at hj
      exact Or.inr ⟨bl j, hlt j, h, hj⟩
  · rintro (((⟨g, hg, hu⟩ | ⟨⟨j, hji, hj⟩, hu⟩) | hu) | ⟨g, hgl, hg, hu⟩)
    · obtain ⟨j, rfl⟩ := hsurj g (by have := hlt i; omega)
      have hji : j.val < i.val := by
        by_contra hc
        have := hmono (Fin.le_iff_val_le_val.mpr (not_lt.mp hc) : i ≤ j)
        omega
      exact ⟨j, by rw [ite_eq_left hji]; exact hu⟩
    · exact ⟨j, by rw [ite_eq_left hji, hj]; exact hu⟩
    · exact ⟨i, by rw [ite_eq_right (lt_irrefl _), add_zero]; exact hu⟩
    · obtain ⟨j, rfl⟩ := hsurj g hgl
      have hji : ¬ j.val < i.val := fun hc => by
        have := hmono (Fin.le_iff_val_le_val.mpr hc.le : j ≤ i)
        omega
      exact ⟨j, by rw [ite_eq_right hji, add_zero]; exact hu⟩

/-- The positions of the slots at the turn `i` of round `r`. -/
def common_cfg {k : ℕ} (Y : ℕ → ZMod 5) (E : ℕ → Bool) (PL : ℕ → CommonPlan)
    (BL : ℕ → Fin k → ℕ) (r i : ℕ) (j : Fin k) : ZMod 5 :=
  Y r + sign (E r) * (common_N (PL r) (BL r j) + if j.val < i then common_D (PL r) (BL r j) else 0)

theorem common_cfg_next {k : ℕ} (hk : 0 < k) (Y : ℕ → ZMod 5) (E : ℕ → Bool)
    (PL : ℕ → CommonPlan) (BL : ℕ → Fin k → ℕ)
    (hchain : ∀ r j, Y r + sign (E r) * (common_N (PL r) (BL r j) + common_D (PL r) (BL r j)) =
      Y (r + 1) + sign (E (r + 1)) * common_N (PL (r + 1)) (BL (r + 1) j))
    (t : ℕ) (j : Fin k) :
    common_cfg Y E PL BL ((t + 1) / k) ((t + 1) % k) j =
      if j.val = t % k then
        Y (t / k) + sign (E (t / k)) * (common_N (PL (t / k)) (BL (t / k) j) +
          common_D (PL (t / k)) (BL (t / k) j))
      else common_cfg Y E PL BL (t / k) (t % k) j := by
  have hmk := Nat.mod_lt t hk
  have ht : t + 1 = (t % k + 1) + k * (t / k) := by
    have := Nat.mod_add_div t k
    omega
  by_cases hlast : t % k + 1 < k
  · have hd : (t + 1) / k = t / k := by
      rw [ht, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hlast, zero_add]
    have hmo : (t + 1) % k = t % k + 1 := by
      rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlast]
    rw [hd, hmo]
    unfold common_cfg
    by_cases hjt : j.val = t % k
    · rw [ite_eq_left hjt, ite_eq_left (by omega : j.val < t % k + 1)]
    · rw [ite_eq_right hjt]
      by_cases hl : j.val < t % k
      · rw [ite_eq_left hl, ite_eq_left (by omega : j.val < t % k + 1)]
      · rw [ite_eq_right hl, ite_eq_right (by omega : ¬ j.val < t % k + 1)]
  · have heq : t % k + 1 = k := by omega
    have hd : (t + 1) / k = t / k + 1 := by
      rw [ht, heq, Nat.add_mul_div_left _ _ hk, Nat.div_self hk, add_comm]
    have hmo : (t + 1) % k = 0 := by
      rw [ht, heq, Nat.add_mul_mod_self_left, Nat.mod_self]
    rw [hd, hmo]
    unfold common_cfg
    rw [ite_eq_right (Nat.not_lt_zero _), add_zero, ← hchain]
    by_cases hjt : j.val = t % k
    · rw [ite_eq_left hjt]
    · have := j.isLt
      rw [ite_eq_right hjt, ite_eq_left (by omega : j.val < t % k)]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.EfamOccIffCommon
