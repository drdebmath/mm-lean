module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# Shared helpers of the 5-ring case files (RingRRUC), second part

One copy of the helper statements that the `FiveTower*` and `FiveFour*` case files used to prove
separately: the view of a robot when exactly three or four given nodes are occupied, the view `V3` of
the robot on `3`, a round-robin order sorted by rank, and two small facts on residues and
orientations.

| source | Lean | status |
|---|---|---|
| views without multiplicity detection, helper of [Navarra2025Oblivious] Theorem III.3, p.5 | `cap_count_eq_ite_three`, `view_eq_ite_three`, `cap_count_eq_ite_four`, `view_eq_ite_four`, `view_eq_ite_of_bool` | PROVED |
| the view `V3` on the 5-ring | `tower5_v3_true`, `tower5_v3_false` | PROVED |
| order by rank, residues, orientations | `exists_perm_monotone_rank`, `mod_eq_ite_of_lt_two_mul`, `sign_beq` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views of given occupied nodes -/

/-- The capped count when exactly the nodes `a, b, d` are occupied. -/
theorem cap_count_eq_ite_three {n k : ℕ} (c : Fin k → ZMod n) (a b d : ZMod n)
    (hall : ∀ j, c j = a ∨ c j = b ∨ c j = d) (ha : ∃ j, c j = a) (hb : ∃ j, c j = b)
    (hd : ∃ j, c j = d) (y : ZMod n) :
    cap .none (count c y) = if (y = a ∨ y = b ∨ y = d) then 1 else 0 := by
  show min (count c y) 1 = _
  split_ifs with h
  · have hex : ∃ j, c j = y := by
      rcases h with h | h | h
      · obtain ⟨j, hj⟩ := ha
        exact ⟨j, hj.trans h.symm⟩
      · obtain ⟨j, hj⟩ := hb
        exact ⟨j, hj.trans h.symm⟩
      · obtain ⟨j, hj⟩ := hd
        exact ⟨j, hj.trans h.symm⟩
    obtain ⟨j, hj⟩ := hex
    have : 0 < count c y :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    omega
  · have : count c y = 0 := by
      unfold count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have := hall j
      rw [hj] at this
      exact h this
    simp [this]

/-- The view of a robot on `p` when exactly the nodes `a, b, d` are occupied. -/
theorem view_eq_ite_three {n k : ℕ} (c : Fin k → ZMod n) (a b d : ZMod n)
    (hall : ∀ j, c j = a ∨ c j = b ∨ c j = d) (ha : ∃ j, c j = a) (hb : ∃ j, c j = b)
    (hd : ∃ j, c j = d) (p : ZMod n) (o : Bool) :
    view .none c p o = fun z => if (p + sign o * z = a ∨ p + sign o * z = b ∨
      p + sign o * z = d) then 1 else 0 :=
  funext fun _ => cap_count_eq_ite_three c a b d hall ha hb hd _

/-- The capped count when exactly the nodes `a, b, d, e` are occupied. -/
theorem cap_count_eq_ite_four {n k : ℕ} (c : Fin k → ZMod n) (a b d e : ZMod n)
    (hall : ∀ j, c j = a ∨ c j = b ∨ c j = d ∨ c j = e) (ha : ∃ j, c j = a)
    (hb : ∃ j, c j = b) (hd : ∃ j, c j = d) (he : ∃ j, c j = e) (y : ZMod n) :
    cap .none (count c y) = if (y = a ∨ y = b ∨ y = d ∨ y = e) then 1 else 0 := by
  show min (count c y) 1 = _
  split_ifs with h
  · have hex : ∃ j, c j = y := by
      rcases h with h | h | h | h
      · obtain ⟨j, hj⟩ := ha
        exact ⟨j, hj.trans h.symm⟩
      · obtain ⟨j, hj⟩ := hb
        exact ⟨j, hj.trans h.symm⟩
      · obtain ⟨j, hj⟩ := hd
        exact ⟨j, hj.trans h.symm⟩
      · obtain ⟨j, hj⟩ := he
        exact ⟨j, hj.trans h.symm⟩
    obtain ⟨j, hj⟩ := hex
    have : 0 < count c y :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    omega
  · have : count c y = 0 := by
      unfold count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have := hall j
      rw [hj] at this
      exact h this
    simp [this]

/-- The view of a robot on `p` when exactly the nodes `a, b, d, e` are occupied. -/
theorem view_eq_ite_four {n k : ℕ} (c : Fin k → ZMod n) (a b d e : ZMod n)
    (hall : ∀ j, c j = a ∨ c j = b ∨ c j = d ∨ c j = e) (ha : ∃ j, c j = a)
    (hb : ∃ j, c j = b) (hd : ∃ j, c j = d) (he : ∃ j, c j = e) (p : ZMod n) (o : Bool) :
    view .none c p o = fun z => if (p + sign o * z = a ∨ p + sign o * z = b ∨
      p + sign o * z = d ∨ p + sign o * z = e) then 1 else 0 :=
  funext fun _ => cap_count_eq_ite_four c a b d e hall ha hb hd he _

/-- The view of a robot of the 5-ring when the occupied nodes are given by a Boolean pattern `R`. -/
theorem view_eq_ite_of_bool {k : ℕ} (c : Fin k → ZMod 5) (R : ZMod 5 → Bool)
    (hR : ∀ x, (∃ i, c i = x) ↔ R x = true) (p : ZMod 5) (o : Bool) :
    view .none c p o = fun z => if R (p + sign o * z) = true then 1 else 0 :=
  tower5_view_indicator c (fun x => R x = true) (fun x => (hR x).symm) p o

/-- `V3` seen from `3` in `{0,1,3}`, orientation `true`. -/
theorem tower5_v3_true :
    (fun z : ZMod 5 => if ((3 : ZMod 5) + sign true * z = 0 ∨ (3 : ZMod 5) + sign true * z = 1 ∨
      (3 : ZMod 5) + sign true * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- `V3` seen from `3` in `{0,1,3}`, orientation `false`. -/
theorem tower5_v3_false :
    (fun z : ZMod 5 => if ((3 : ZMod 5) + sign false * z = 0 ∨ (3 : ZMod 5) + sign false * z = 1 ∨
      (3 : ZMod 5) + sign false * z = 3) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-! ## Order, residues, orientations -/

/-- Enumerate the robots in increasing order of rank, breaking ties by robot index. -/
theorem exists_perm_monotone_rank {k : ℕ} (hk : 0 < k) (rank : Fin k → ℕ) :
    ∃ π : Equiv.Perm (Fin k), Monotone (fun i => rank (π i)) := by
  classical
  let key : Fin k → ℕ := fun i => rank i * k + i.val
  have hmod (i : Fin k) : key i % k = i.val := by
    simp [key, Nat.mod_eq_of_lt i.isLt]
  have hdiv (i : Fin k) : key i / k = rank i := by
    change (rank i * k + i.val) / k = rank i
    rw [Nat.mul_comm (rank i) k, Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, add_zero]
  let emb : Fin k ↪ ℕ := ⟨key, fun i j hij => Fin.ext (by rw [← hmod i, hij, hmod j])⟩
  let u : Finset (Fin k) := Finset.univ
  let ordered := (u.map emb).orderIsoOfFin (k := k) (by simp [u])
  let mapped := u.equivMap emb
  let forget : ↥u ≃ Fin k := Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i)
  let π := ordered.toEquiv.trans (mapped.symm.trans forget)
  have he (i : Fin k) : key (π i) = (ordered i).val :=
    congrArg Subtype.val (mapped.apply_symm_apply (ordered i))
  refine ⟨π, fun i j hij => ?_⟩
  change rank (π i) ≤ rank (π j)
  rw [← hdiv (π i), ← hdiv (π j), he, he]
  exact Nat.div_le_div_right (ordered.monotone hij)

/-- For `x < 2 * k`, the residue `x % k` is `x` if `x < k` and `x - k` otherwise. -/
theorem mod_eq_ite_of_lt_two_mul {k x : ℕ} (hx : x < 2 * k) :
    x % k = if x < k then x else x - k := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The orientation `b == u` is the product of the orientations `b` and `u`. -/
theorem sign_beq (b u : Bool) : (sign (b == u) : ZMod 5) = sign b * sign u := by
  cases b <;> cases u <;> decide

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
