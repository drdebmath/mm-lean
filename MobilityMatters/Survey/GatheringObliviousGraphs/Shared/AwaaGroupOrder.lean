module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# A round-robin order that lists the robots group by group

Shared lemma of the 5-ring tower adversaries (`RingRRUC/FiveTowerAwayStayAllAwayAcross`,
`FiveTowerAwayStayAllHoleAcross`, `FiveTowerMoveAAllHoleAcross`): for every split of the
robots into three groups `g`, some permutation `π` (the cyclic round-robin order) lists the
robots of a smaller group first.  The proof takes a robot of least group first and recurses
on the others.

| source | Lean name | status |
|---|---|---|
| helper of [Navarra2025Oblivious] Thm III.3 (p.5) adversaries | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.group_order` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- Some round-robin order lists the robots group by group: a robot of a smaller group
comes earlier. -/
theorem group_order {k : ℕ} (g : Fin k → Fin 3) :
    ∃ π : Equiv.Perm (Fin k), ∀ i j, g (π i) < g (π j) → i < j := by
  classical
  induction k with
  | zero =>
    refine ⟨Equiv.refl _, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ k ih =>
    have hex : ∃ v : ℕ, ∃ i : Fin (k + 1), (g i).val = v :=
      ⟨(g 0).val, 0, rfl⟩
    obtain ⟨m, hm⟩ := Nat.find_spec hex
    have hmin (i : Fin (k + 1)) : g m ≤ g i := by
      change (g m).val ≤ (g i).val
      rw [hm]
      exact Nat.find_min' hex ⟨i, rfl⟩
    let s : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 m
    have hs0 : s 0 = m := by simp [s]
    obtain ⟨q, hq⟩ := ih (fun i => g (s i.succ))
    let extendFun (f : Fin k → Fin k) (i : Fin (k + 1)) : Fin (k + 1) :=
      Fin.cases (motive := fun _ => Fin (k + 1)) 0 (fun j => (f j).succ) i
    let q' : Equiv.Perm (Fin (k + 1)) :=
      { toFun := extendFun q
        invFun := extendFun q.symm
        left_inv := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [extendFun]
          · simp [extendFun]
        right_inv := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [extendFun]
          · simp [extendFun] }
    have hq0 : q' 0 = 0 := by
      change extendFun q 0 = 0
      simp [extendFun]
    have hqs (i : Fin k) : q' i.succ = (q i).succ := by
      change extendFun q i.succ = (q i).succ
      simp [extendFun]
    refine ⟨q'.trans s, ?_⟩
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        exact (lt_irrefl _ h).elim
      · intro _
        exact Nat.succ_pos _
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        simp only [Equiv.trans_apply, hq0, hs0] at h
        exact (not_lt_of_ge (hmin _) h).elim
      · intro h
        simp only [Equiv.trans_apply, hqs] at h
        exact Nat.succ_lt_succ (hq i j h)

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
