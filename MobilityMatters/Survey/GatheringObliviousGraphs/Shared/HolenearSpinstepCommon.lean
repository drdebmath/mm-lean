module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Round-robin schedule and spin step, shared by the five-ring tower adversaries

Source: [Navarra2025Oblivious] Theorem III.3 (p.5), the AllHoleNear / AllHoleAcross / AllAwayAcross
cases of hub tasks 1401, 1404, 1444, 1552. The files of those cases each carried a copy of these
two facts; they now apply the general forms below (each old name stays as a thin application).

| source | Lean | status |
|---|---|---|
| round-robin schedule of one order `π` is allowed | `Shared.rr_schedule_allows` | PROVED |
| the spin positions advance one step per activation | `Shared.rr_spin_step` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The robot activated at time `t` in the round-robin order `π`: `π` applied to `t % k`. -/
def rrTurn {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- A robot is the one activated at time `t` exactly when its rank in `π` is `t % k`. -/
theorem rrTurn_iff {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) :
    j = rrTurn hk π t ↔ (π.symm j).val = t % k := by
  constructor
  · rintro rfl
    simp only [rrTurn, Equiv.symm_apply_apply]
  · intro h
    have he : π.symm j = (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) := Fin.ext h
    simpa only [rrTurn, Equiv.apply_symm_apply] using congrArg (fun i => π i) he

/-- The sequential round-robin schedule of the order `π` is allowed by a sequential round-robin
scheduler. -/
theorem rr_schedule_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (fun t => ({rrTurn hk π t} : Set (Fin k))) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    let i := π.symm a
    have ht : t ≤ t * k := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left t (show 1 ≤ k by omega)
    refine ⟨t * k + i.val, by omega, ?_⟩
    have hz : (t * k) % k = 0 := by
      rw [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
    have he : (t * k + i.val) % k = i.val := by
      rw [Nat.add_mod]
      simp only [hz, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
    have hi : (⟨(t * k + i.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = i := Fin.ext he
    simp only [Set.mem_singleton_iff, rrTurn]
    rw [hi]
    exact (π.apply_symm_apply a).symm
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [rrTurn, hj]

/-- Number of completed passes through the `k` robots after `t` activations, as a ring element. -/
def rrShift (n k : ℕ) : ℕ → ZMod n :=
  Nat.rec 0 (fun t s => if t % k + 1 = k then s + 1 else s)

/-- Positions after `t` activations: start `s`, plus completed passes, plus one for earlier ranks. -/
def rrSpin {n k : ℕ} (s : Fin k → ZMod n) (π : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) : ZMod n :=
  s j + rrShift n k t + (if (π.symm j).val < t % k then 1 else 0)

/-- Activating the robot `rrTurn hk π t` moves it one step forward; the others stay. -/
theorem rr_spin_step {n k : ℕ} (s : Fin k → ZMod n) (hk : 0 < k) (hk1 : 1 < k)
    (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) :
    rrSpin s π (t + 1) j =
      if j = rrTurn hk π t then rrSpin s π t j + 1 else rrSpin s π t j := by
  have hr := Nat.mod_lt t hk
  have hj := (π.symm j).isLt
  have hmod : (t + 1) % k = (t % k + 1) % k := by
    rw [Nat.add_mod t 1 k, Nat.mod_eq_of_lt hk1]
  have hshift : rrShift n k (t + 1) =
      if t % k + 1 = k then rrShift n k t + 1 else rrShift n k t := rfl
  simp only [rrSpin, hshift, rrTurn_iff hk π t j]
  by_cases hw : t % k + 1 = k
  · have hnext : (t + 1) % k = 0 := by rw [hmod, hw, Nat.mod_self]
    have hzero : ¬ (π.symm j).val < 0 := by omega
    rw [ite_eq_left hw, hnext, ite_eq_right hzero]
    by_cases he : (π.symm j).val = t % k
    · have hb : ¬ (π.symm j).val < t % k := by omega
      rw [ite_eq_right hb, ite_eq_left he]
      ring
    · have hb : (π.symm j).val < t % k := by omega
      rw [ite_eq_left hb, ite_eq_right he]
      ring
  · have hnext : (t + 1) % k = t % k + 1 :=
      hmod.trans (Nat.mod_eq_of_lt (by omega))
    rw [ite_eq_right hw, hnext]
    by_cases he : (π.symm j).val = t % k
    · have hb : (π.symm j).val < t % k + 1 := by omega
      have hn : ¬ (π.symm j).val < t % k := by omega
      rw [ite_eq_left hb, ite_eq_right hn, ite_eq_left he]
      ring
    · have hb : (π.symm j).val < t % k + 1 ↔ (π.symm j).val < t % k := by omega
      simp only [hb, ite_eq_right he]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
