module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# Five-ring round-robin adversary: three-consecutive centre and ends can stay

| source | Lean name | status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, case lemma | `fiveTower_moveT_towardOneFreeze` | PROVED |

Proof (hub task 1536).  The adversary activates the robot `C` on `3` first (round robin with
`C` first) and sends it to `4`: its view is `{0, 2, 3}` in both orientations and the rule does not
stay there, so one orientation moves it to `4`.  The occupied nodes are then `{0, 1, 4}` for good:
a robot on `0` has the symmetric view `{0, 1, -1}` (stays), a robot on `1` gets the view
`{0, 1, 2}` with orientation `false`, a robot on `4` gets `{0, 1, 2}` with orientation `true`
(both stay).  So the positions are constant after round 0 and never gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Views of three occupied nodes -/

/-- View of a robot on node `0` (orientation `true`) when exactly the nodes `0`, `1`, `4` are occupied: the indicator function of occupied nodes, read from the robot, equals the symmetric view `{0, 1, -1}` on `ZMod 5`. -/
theorem tf_w0 :
    (fun z : ZMod 5 => if ((0 : ZMod 5) + sign true * z = 0 ∨ (0 : ZMod 5) + sign true * z = 1 ∨
      (0 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- View of a robot on node `1` (orientation `false`) when exactly the nodes `0`, `1`, `4` are occupied: it equals the view `{0, 1, 2}` on `ZMod 5`. -/
theorem tf_w1 :
    (fun z : ZMod 5 => if ((1 : ZMod 5) + sign false * z = 0 ∨ (1 : ZMod 5) + sign false * z = 1 ∨
      (1 : ZMod 5) + sign false * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-- View of a robot on node `4` (orientation `true`) when exactly the nodes `0`, `1`, `4` are occupied: it equals the view `{0, 1, 2}` on `ZMod 5`. -/
theorem tf_w4 :
    (fun z : ZMod 5 => if ((4 : ZMod 5) + sign true * z = 0 ∨ (4 : ZMod 5) + sign true * z = 1 ∨
      (4 : ZMod 5) + sign true * z = 4) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z
  decide

/-! ## The configuration after round 0 and the orientations afterwards -/

/-- The configuration after the robot `C` has moved to `4`. -/
def tf_c1 {n k : ℕ} (s : Fin k → ZMod n) (C : Fin k) : Fin k → ZMod n :=
  fun j => if j = C then 4 else s j

/-- The positions: the start, then `tf_c1` for good. -/
def tf_pos {n k : ℕ} (s c1 : Fin k → ZMod n) (t : ℕ) : Fin k → ZMod n :=
  if t = 0 then s else c1

/-- The orientation of a robot on `p` after round 0. -/
def tf_o1 {n : ℕ} (p : ZMod n) : Bool := if p = 1 then false else true

/-- At time `0` the positions `tf_pos s c1` are the start configuration `s`. -/
theorem tf_pos_zero {n k : ℕ} (s c1 : Fin k → ZMod n) : tf_pos s c1 0 = s := if_pos rfl

/-- From time `t + 1` on, the positions `tf_pos s c1` are the configuration `c1`, for every `t`. -/
theorem tf_pos_succ {n k : ℕ} (s c1 : Fin k → ZMod n) (t : ℕ) : tf_pos s c1 (t + 1) = c1 :=
  if_neg (Nat.succ_ne_zero t)

theorem tf_pos_eq {n k : ℕ} (s : Fin k → ZMod n) (C : Fin k) (t : ℕ) (j : Fin k)
    (hj : j ≠ C) : tf_pos s (tf_c1 s C) t j = s j := by
  unfold tf_pos
  split_ifs
  · rfl
  · exact if_neg hj

/-- The two steps of the adversary on the numerals of the ring of five nodes. -/
theorem tf_core {n : ℕ} (h5 : n = 5) (alg : RingProgram) (s : Fin alg.robots → ZMod n)
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1)
    (C : Fin alg.robots) (hC : s C = 3) (hc : ∀ j, s j = 3 → j = C)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hmiddle : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) = .stay)
    (hend : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay) :
    ∃ (o0 : Bool) (o1 : Fin alg.robots → Bool) (j0 j1 : Fin alg.robots),
      dest .none alg s o0 C = 4 ∧
      (∀ j, dest .none alg (tf_c1 s C) (o1 j) j = tf_c1 s C j) ∧
      j0 ≠ C ∧ j1 ≠ C ∧ s j0 = 0 ∧ s j1 = 1 := by
  subst h5
  obtain ⟨j0, hj0⟩ := h0
  obtain ⟨j1, hj1⟩ := h1
  have hj0C : j0 ≠ C := fun h => by
    rw [h, hC] at hj0
    revert hj0
    decide
  have hj1C : j1 ≠ C := fun h => by
    rw [h, hC] at hj1
    revert hj1
    decide
  have hs3 : ∀ j, j ≠ C → s j = 0 ∨ s j = 1 := fun j hj => by
    rcases hall j with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hc j h) hj
  have eC : tf_c1 s C C = 4 := if_pos rfl
  have e0 : tf_c1 s C j0 = 0 := (if_neg hj0C).trans hj0
  have e1 : tf_c1 s C j1 = 1 := (if_neg hj1C).trans hj1
  have hall' : ∀ j, tf_c1 s C j = 0 ∨ tf_c1 s C j = 1 ∨ tf_c1 s C j = 4 := by
    intro j
    by_cases hj : j = C
    · right; right
      rw [hj]
      exact eC
    · have e : tf_c1 s C j = s j := if_neg hj
      rw [e]
      rcases hs3 j hj with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hv1 := view_eq_ite_three (tf_c1 s C) 0 1 4 hall' ⟨j0, e0⟩ ⟨j1, e1⟩ ⟨C, eC⟩
  have hv0 := view_eq_ite_three s 0 1 3 hall ⟨j0, hj0⟩ ⟨j1, hj1⟩ ⟨C, hC⟩
  obtain ⟨o0, hd0⟩ : ∃ o0 : Bool, dest .none alg s o0 C = 4 := by
    rcases hmv : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with _ | _ | _
    · exact absurd hmv h3
    · refine ⟨true, ?_⟩
      show s C + sign true * (alg.move 5 (view .none s (s C) true)).delta = 4
      rw [hC, hv0, tower5_v3_true, hmv]
      decide
    · refine ⟨false, ?_⟩
      show s C + sign false * (alg.move 5 (view .none s (s C) false)).delta = 4
      rw [hC, hv0, tower5_v3_false, hmv]
      decide
  refine ⟨o0, fun j => tf_o1 (tf_c1 s C j), j0, j1, hd0, ?_, hj0C, hj1C, hj0, hj1⟩
  intro j
  show tf_c1 s C j + sign (tf_o1 (tf_c1 s C j)) *
    (alg.move 5 (view .none (tf_c1 s C) (tf_c1 s C j) (tf_o1 (tf_c1 s C j)))).delta =
      tf_c1 s C j
  rcases hall' j with h | h | h <;> rw [h]
  · rw [show tf_o1 (0 : ZMod 5) = true by decide, hv1, tf_w0, hmiddle]
    decide
  · rw [show tf_o1 (1 : ZMod 5) = false by decide, hv1, tf_w1, hend]
    decide
  · rw [show tf_o1 (4 : ZMod 5) = true by decide, hv1, tf_w4, hend]
    decide

theorem fiveTower_moveT_towardOneFreeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hc : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hmiddle : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) = .stay)
    (hend : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨i0, i0', -, hi0, -⟩, ⟨i1, hi1⟩, ⟨C, hC⟩⟩ := hn
  have hk : 0 < alg.robots := Fin.pos C
  obtain ⟨o0, o1, j0, j1, hd0, hd1, hj0C, hj1C, hs0, hs1⟩ :=
    tf_core h5 alg (w.start alg.robots) hall ⟨i0, hi0⟩ ⟨i1, hi1⟩ C hC
      (fun j hj => hc j C hj hC) h3 hmiddle hend
  let π : Equiv.Perm (Fin alg.robots) := Equiv.swap ⟨0, hk⟩ C
  have hπ0 : π ⟨0, hk⟩ = C := Equiv.swap_apply_left _ _
  have hz : (⟨0 % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = ⟨0, hk⟩ :=
    Fin.ext (Nat.zero_mod _)
  have eC : tf_c1 (w.start alg.robots) C C = 4 := if_pos rfl
  refine ⟨{ pos := tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C)
            active := fun t => {π ⟨t % alg.robots, Nat.mod_lt _ hk⟩}
            orient := fun t j => if t = 0 then o0 else o1 j
            start := ?_
            step_active := fun t j hj => ?_
            step_idle := fun t j hj => ?_
            sched := ?_ }, ?_⟩
  · exact tf_pos_zero _ _
  · have hj' : j = π ⟨t % alg.robots, Nat.mod_lt _ hk⟩ := hj
    rw [hm]
    by_cases ht : t = 0
    · subst ht
      have hjC : j = C := by rw [hj', hz, hπ0]
      show tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) (0 + 1) j =
        dest .none alg (tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) 0)
          (if (0 : ℕ) = 0 then o0 else o1 j) j
      rw [tf_pos_succ, tf_pos_zero, if_pos rfl, hjC, eC]
      exact hd0.symm
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      show tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) (t' + 1 + 1) j =
        dest .none alg (tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) (t' + 1))
          (if t' + 1 = 0 then o0 else o1 j) j
      rw [tf_pos_succ, tf_pos_succ, if_neg (Nat.succ_ne_zero _)]
      exact (hd1 j).symm
  · by_cases ht : t = 0
    · subst ht
      have hjC : j ≠ C := fun h => hj (Set.mem_singleton_iff.mpr (by rw [hz, hπ0]; exact h))
      show tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) (0 + 1) j =
        tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) 0 j
      rw [tf_pos_succ, tf_pos_zero]
      exact if_neg hjC
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      show tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) (t' + 1 + 1) j =
        tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) (t' + 1) j
      rw [tf_pos_succ, tf_pos_succ]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, fun a t => ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩⟩,
      ⟨π, fun t j htj => ?_⟩⟩
    · have := Nat.le_mul_of_pos_left t hk
      omega
    · have hfin : (⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩ :
          Fin alg.robots) = π.symm a :=
        Fin.ext (by simp [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm a).isLt])
      show a = π ⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk⟩
      rw [hfin]
      exact (π.apply_symm_apply a).symm
    · show ({π ⟨t % alg.robots, Nat.mod_lt _ hk⟩} : Set (Fin alg.robots)) = {π j}
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots) = j from Fin.ext htj]
  · refine not_gathers_of_forall fun t hg => ?_
    have h01 : tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) t j0 =
        tf_pos (w.start alg.robots) (tf_c1 (w.start alg.robots) C) t j1 := hg j0 j1
    rw [tf_pos_eq _ C t j0 hj0C, tf_pos_eq _ C t j1 hj1C, hs0, hs1] at h01
    haveI : Fact (1 < w.n) := ⟨by omega⟩
    exact zero_ne_one h01

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
