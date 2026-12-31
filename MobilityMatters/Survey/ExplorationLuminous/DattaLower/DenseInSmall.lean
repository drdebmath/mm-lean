module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1: border robots only step in, three or four robots

Subtask of hub task 75.  [Datta2013Local], Lemma 3.4, p. 8: with `R_in` only, three robots end
in a tower of three and four robots in two adjacent towers of two; in both cases the scheduler
returns to an earlier placement or reaches a deadlock with an unvisited node.

| source | Lean name | status |
|---|---|---|
| Lemma 3.4 (`k = 3`, `k = 4`), for `n < 2k` | `dense_in_small` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInSmall

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- The case `k = 3`, `n = 4`. -/
theorem in3_4 (R : ℕ → ℕ → ℕ → Option Bool)
    (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true) (hM : R 1 1 1 = none) : Defeats 4 3 R := by
  have : Nonempty (Fin 3) := ⟨0⟩
  obtain ⟨o0, h0⟩ := (DenseThree.move_opts R (![0, 1, 2] : Fin 3 → ZMod 4) 0 0 1 1
    (by decide) (by decide) (by decide)).2.1 (Or.inl hY)
  obtain ⟨o1, h1⟩ := (DenseThree.move_opts R (![0, 1, 2] : Fin 3 → ZMod 4) 1 1 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hM)
  obtain ⟨o2, h2⟩ := (DenseThree.move_opts R (![0, 1, 2] : Fin 3 → ZMod 4) 2 1 1 0
    (by decide) (by decide) (by decide)).2.2 (Or.inl hX)
  have rAG : ringNext R (![0, 1, 2] : Fin 3 → ZMod 4) (DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)).1 (DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)).2 = (![1, 1, 1] : Fin 3 → ZMod 4) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide))
  by_cases h3 : R 0 3 0 = none
  · obtain ⟨g0, hg0⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 4) 0 0 3 0
      (by decide) (by decide) (by decide)).1 (Or.inl h3)
    obtain ⟨g1, hg1⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 4) 1 0 3 0
      (by decide) (by decide) (by decide)).1 (Or.inl h3)
    obtain ⟨g2, hg2⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 4) 2 0 3 0
      (by decide) (by decide) (by decide)).1 (Or.inl h3)
    refine DenseThree.defeats_of_frozen R (![0, 1, 2] : Fin 3 → ZMod 4) (by decide) [DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] ![g0, g1, g2] ?_ 3 ?_
    · have hP : exec (ringNext R) (![0, 1, 2] : Fin 3 → ZMod 4) [DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] = (![1, 1, 1] : Fin 3 → ZMod 4) := by simp [exec, rAG]
      rw [hP]
      funext i
      rw [DenseSwap.ringNext_eq]
      fin_cases i <;> simp <;> first | (rw [hg0]; decide) | (rw [hg1]; decide) | (rw [hg2]; decide) | decide | rfl
    · intro m i
      rcases m with _ | m
      · simp [exec]
        fin_cases i <;> decide
      simp [exec, rAG]
      fin_cases i <;> decide
  have h3' : R 0 3 0 = some true ∨ R 0 3 0 = some false := by
    rcases DenseThree.opt_cases (R 0 3 0) with h | h | h
    · exact absurd h h3
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨y0, hy0⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 4) 0 0 3 0
    (by decide) (by decide) (by decide)).2.2 h3'.symm
  obtain ⟨y2, hy2⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 4) 2 0 3 0
    (by decide) (by decide) (by decide)).2.1 h3'
  have rGA : ringNext R (![1, 1, 1] : Fin 3 → ZMod 4) (DenseThree.rnd (![some y0, none, some y2] : Fin 3 → Option Bool)).1 (DenseThree.rnd (![some y0, none, some y2] : Fin 3 → Option Bool)).2 = (![0, 1, 2] : Fin 3 → ZMod 4) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hy0]; decide) | (rw [hy2]; decide))
  refine DenseThree.defeats_of_cycle R (![0, 1, 2] : Fin 3 → ZMod 4) (![0, 1, 2] : Fin 3 → ZMod 4) (by decide) [] (by simp [exec, rAG, rGA]) (DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)) [DenseThree.rnd (![some y0, none, some y2] : Fin 3 → Option Bool)] 0 ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [DenseThree.rnd]
  · simp only [exec, rAG, rGA]
    funext i
    fin_cases i <;> decide
  · rw [rAG]
    decide

/-- The case `k = 3`, `n = 5`. -/
theorem in3_5 (R : ℕ → ℕ → ℕ → Option Bool)
    (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true) (hM : R 1 1 1 = none) : Defeats 5 3 R := by
  have : Nonempty (Fin 3) := ⟨0⟩
  obtain ⟨o0, h0⟩ := (DenseThree.move_opts R (![0, 1, 2] : Fin 3 → ZMod 5) 0 0 1 1
    (by decide) (by decide) (by decide)).2.1 (Or.inl hY)
  obtain ⟨o1, h1⟩ := (DenseThree.move_opts R (![0, 1, 2] : Fin 3 → ZMod 5) 1 1 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hM)
  obtain ⟨o2, h2⟩ := (DenseThree.move_opts R (![0, 1, 2] : Fin 3 → ZMod 5) 2 1 1 0
    (by decide) (by decide) (by decide)).2.2 (Or.inl hX)
  have rAG : ringNext R (![0, 1, 2] : Fin 3 → ZMod 5) (DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)).1 (DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)).2 = (![1, 1, 1] : Fin 3 → ZMod 5) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide))
  by_cases h3 : R 0 3 0 = none
  · obtain ⟨g0, hg0⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 5) 0 0 3 0
      (by decide) (by decide) (by decide)).1 (Or.inl h3)
    obtain ⟨g1, hg1⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 5) 1 0 3 0
      (by decide) (by decide) (by decide)).1 (Or.inl h3)
    obtain ⟨g2, hg2⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 5) 2 0 3 0
      (by decide) (by decide) (by decide)).1 (Or.inl h3)
    refine DenseThree.defeats_of_frozen R (![0, 1, 2] : Fin 3 → ZMod 5) (by decide) [DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] ![g0, g1, g2] ?_ 3 ?_
    · have hP : exec (ringNext R) (![0, 1, 2] : Fin 3 → ZMod 5) [DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] = (![1, 1, 1] : Fin 3 → ZMod 5) := by simp [exec, rAG]
      rw [hP]
      funext i
      rw [DenseSwap.ringNext_eq]
      fin_cases i <;> simp <;> first | (rw [hg0]; decide) | (rw [hg1]; decide) | (rw [hg2]; decide) | decide | rfl
    · intro m i
      rcases m with _ | m
      · simp [exec]
        fin_cases i <;> decide
      simp [exec, rAG]
      fin_cases i <;> decide
  have h3' : R 0 3 0 = some true ∨ R 0 3 0 = some false := by
    rcases DenseThree.opt_cases (R 0 3 0) with h | h | h
    · exact absurd h h3
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨y0, hy0⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 5) 0 0 3 0
    (by decide) (by decide) (by decide)).2.2 h3'.symm
  obtain ⟨y2, hy2⟩ := (DenseThree.move_opts R (![1, 1, 1] : Fin 3 → ZMod 5) 2 0 3 0
    (by decide) (by decide) (by decide)).2.1 h3'
  have rGA : ringNext R (![1, 1, 1] : Fin 3 → ZMod 5) (DenseThree.rnd (![some y0, none, some y2] : Fin 3 → Option Bool)).1 (DenseThree.rnd (![some y0, none, some y2] : Fin 3 → Option Bool)).2 = (![0, 1, 2] : Fin 3 → ZMod 5) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hy0]; decide) | (rw [hy2]; decide))
  refine DenseThree.defeats_of_cycle R (![0, 1, 2] : Fin 3 → ZMod 5) (![0, 1, 2] : Fin 3 → ZMod 5) (by decide) [] (by simp [exec, rAG, rGA]) (DenseThree.rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)) [DenseThree.rnd (![some y0, none, some y2] : Fin 3 → Option Bool)] 0 ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [DenseThree.rnd]
  · simp only [exec, rAG, rGA]
    funext i
    fin_cases i <;> decide
  · rw [rAG]
    decide

/-- The case `k = 4`, `n = 5`. -/
theorem in4_5 (R : ℕ → ℕ → ℕ → Option Bool)
    (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true) (hM : R 1 1 1 = none) : Defeats 5 4 R := by
  have : Nonempty (Fin 4) := ⟨0⟩
  obtain ⟨o0, h0⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 5) 0 0 1 1
    (by decide) (by decide) (by decide)).2.1 (Or.inl hY)
  obtain ⟨o1, h1⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 5) 1 1 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hM)
  obtain ⟨o2, h2⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 5) 2 1 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hM)
  obtain ⟨o3, h3⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 5) 3 1 1 0
    (by decide) (by decide) (by decide)).2.2 (Or.inl hX)
  have rAH : ringNext R (![0, 1, 2, 3] : Fin 4 → ZMod 5) (DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)).2 = (![1, 1, 2, 2] : Fin 4 → ZMod 5) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide) | (rw [h3]; decide))
  by_cases hs : R 0 2 2 = none ∨ R 2 2 0 = none
  · obtain ⟨s0, hs0⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 0 0 2 2
      (by decide) (by decide) (by decide)).1 hs
    obtain ⟨s1, hs1⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 1 0 2 2
      (by decide) (by decide) (by decide)).1 hs
    obtain ⟨s2, hs2⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 2 2 2 0
      (by decide) (by decide) (by decide)).1 hs.symm
    obtain ⟨s3, hs3⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 3 2 2 0
      (by decide) (by decide) (by decide)).1 hs.symm
    refine DenseThree.defeats_of_frozen R (![0, 1, 2, 3] : Fin 4 → ZMod 5) (by decide) [DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)] ![s0, s1, s2, s3] ?_ 4 ?_
    · have hP : exec (ringNext R) (![0, 1, 2, 3] : Fin 4 → ZMod 5) [DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)] = (![1, 1, 2, 2] : Fin 4 → ZMod 5) := by simp [exec, rAH]
      rw [hP]
      funext i
      rw [DenseSwap.ringNext_eq]
      fin_cases i <;> simp <;> first | (rw [hs0]; decide) | (rw [hs1]; decide) | (rw [hs2]; decide) | (rw [hs3]; decide) | decide | rfl
    · intro m i
      rcases m with _ | m
      · simp [exec]
        fin_cases i <;> decide
      simp [exec, rAH]
      fin_cases i <;> decide
  by_cases ha : R 0 2 2 = some false ∨ R 2 2 0 = some true
  · obtain ⟨a0, ha0⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 0 0 2 2
      (by decide) (by decide) (by decide)).2.2 ha
    obtain ⟨a3, ha3⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 3 2 2 0
      (by decide) (by decide) (by decide)).2.1 ha.symm
    have rHA : ringNext R (![1, 1, 2, 2] : Fin 4 → ZMod 5) (DenseThree.rnd (![some a0, none, none, some a3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some a0, none, none, some a3] : Fin 4 → Option Bool)).2 = (![0, 1, 2, 3] : Fin 4 → ZMod 5) :=
      DenseThree.round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [ha0]; decide) | (rw [ha3]; decide))
    refine DenseThree.defeats_of_cycle R (![0, 1, 2, 3] : Fin 4 → ZMod 5) (![0, 1, 2, 3] : Fin 4 → ZMod 5) (by decide) [] (by simp [exec, rAH, rHA]) (DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)) [DenseThree.rnd (![some a0, none, none, some a3] : Fin 4 → Option Bool)] 0 ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [DenseThree.rnd]
    · simp only [exec, rAH, rHA]
      funext i
      fin_cases i <;> decide
    · rw [rAH]
      decide
  have ht : R 0 2 2 = some true ∨ R 2 2 0 = some false := by
    push Not at hs ha
    rcases DenseThree.opt_cases (R 0 2 2) with h | h | h
    · exact absurd h hs.1
    · exact absurd h ha.1
    · exact Or.inl h
  obtain ⟨b0, hb0⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 0 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  obtain ⟨b3, hb3⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 3 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c0, hc0⟩ := (DenseThree.move_opts R (![2, 1, 2, 1] : Fin 4 → ZMod 5) 0 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c3, hc3⟩ := (DenseThree.move_opts R (![2, 1, 2, 1] : Fin 4 → ZMod 5) 3 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  obtain ⟨b1, hb1⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 1 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  obtain ⟨b2, hb2⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 5) 2 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c1, hc1⟩ := (DenseThree.move_opts R (![1, 2, 1, 2] : Fin 4 → ZMod 5) 1 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c2, hc2⟩ := (DenseThree.move_opts R (![1, 2, 1, 2] : Fin 4 → ZMod 5) 2 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  have r1 : ringNext R (![1, 1, 2, 2] : Fin 4 → ZMod 5) (DenseThree.rnd (![some b0, none, none, some b3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some b0, none, none, some b3] : Fin 4 → Option Bool)).2 = (![2, 1, 2, 1] : Fin 4 → ZMod 5) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hb0]; decide) | (rw [hb3]; decide))
  have r2 : ringNext R (![2, 1, 2, 1] : Fin 4 → ZMod 5) (DenseThree.rnd (![some c0, none, none, some c3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some c0, none, none, some c3] : Fin 4 → Option Bool)).2 = (![1, 1, 2, 2] : Fin 4 → ZMod 5) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hc0]; decide) | (rw [hc3]; decide))
  have r3 : ringNext R (![1, 1, 2, 2] : Fin 4 → ZMod 5) (DenseThree.rnd (![none, some b1, some b2, none] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![none, some b1, some b2, none] : Fin 4 → Option Bool)).2 = (![1, 2, 1, 2] : Fin 4 → ZMod 5) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hb1]; decide) | (rw [hb2]; decide))
  have r4 : ringNext R (![1, 2, 1, 2] : Fin 4 → ZMod 5) (DenseThree.rnd (![none, some c1, some c2, none] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![none, some c1, some c2, none] : Fin 4 → Option Bool)).2 = (![1, 1, 2, 2] : Fin 4 → ZMod 5) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hc1]; decide) | (rw [hc2]; decide))
  refine DenseThree.defeats_of_cycle R (![0, 1, 2, 3] : Fin 4 → ZMod 5) (![1, 1, 2, 2] : Fin 4 → ZMod 5) (by decide) [DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)] (by simp [exec, rAH, r1, r2, r3, r4]) (DenseThree.rnd (![some b0, none, none, some b3] : Fin 4 → Option Bool)) [DenseThree.rnd (![some c0, none, none, some c3] : Fin 4 → Option Bool), DenseThree.rnd (![none, some b1, some b2, none] : Fin 4 → Option Bool), DenseThree.rnd (![none, some c1, some c2, none] : Fin 4 → Option Bool)] 0 ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [DenseThree.rnd]
  · simp only [exec, rAH, r1, r2, r3, r4]
    funext i
    fin_cases i <;> decide
  · rw [r1]
    decide

/-- The case `k = 4`, `n = 6`. -/
theorem in4_6 (R : ℕ → ℕ → ℕ → Option Bool)
    (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true) (hM : R 1 1 1 = none) : Defeats 6 4 R := by
  have : Nonempty (Fin 4) := ⟨0⟩
  obtain ⟨o0, h0⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 6) 0 0 1 1
    (by decide) (by decide) (by decide)).2.1 (Or.inl hY)
  obtain ⟨o1, h1⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 6) 1 1 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hM)
  obtain ⟨o2, h2⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 6) 2 1 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hM)
  obtain ⟨o3, h3⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 6) 3 1 1 0
    (by decide) (by decide) (by decide)).2.2 (Or.inl hX)
  have rAH : ringNext R (![0, 1, 2, 3] : Fin 4 → ZMod 6) (DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)).2 = (![1, 1, 2, 2] : Fin 4 → ZMod 6) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide) | (rw [h3]; decide))
  by_cases hs : R 0 2 2 = none ∨ R 2 2 0 = none
  · obtain ⟨s0, hs0⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 0 0 2 2
      (by decide) (by decide) (by decide)).1 hs
    obtain ⟨s1, hs1⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 1 0 2 2
      (by decide) (by decide) (by decide)).1 hs
    obtain ⟨s2, hs2⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 2 2 2 0
      (by decide) (by decide) (by decide)).1 hs.symm
    obtain ⟨s3, hs3⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 3 2 2 0
      (by decide) (by decide) (by decide)).1 hs.symm
    refine DenseThree.defeats_of_frozen R (![0, 1, 2, 3] : Fin 4 → ZMod 6) (by decide) [DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)] ![s0, s1, s2, s3] ?_ 4 ?_
    · have hP : exec (ringNext R) (![0, 1, 2, 3] : Fin 4 → ZMod 6) [DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)] = (![1, 1, 2, 2] : Fin 4 → ZMod 6) := by simp [exec, rAH]
      rw [hP]
      funext i
      rw [DenseSwap.ringNext_eq]
      fin_cases i <;> simp <;> first | (rw [hs0]; decide) | (rw [hs1]; decide) | (rw [hs2]; decide) | (rw [hs3]; decide) | decide | rfl
    · intro m i
      rcases m with _ | m
      · simp [exec]
        fin_cases i <;> decide
      simp [exec, rAH]
      fin_cases i <;> decide
  by_cases ha : R 0 2 2 = some false ∨ R 2 2 0 = some true
  · obtain ⟨a0, ha0⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 0 0 2 2
      (by decide) (by decide) (by decide)).2.2 ha
    obtain ⟨a3, ha3⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 3 2 2 0
      (by decide) (by decide) (by decide)).2.1 ha.symm
    have rHA : ringNext R (![1, 1, 2, 2] : Fin 4 → ZMod 6) (DenseThree.rnd (![some a0, none, none, some a3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some a0, none, none, some a3] : Fin 4 → Option Bool)).2 = (![0, 1, 2, 3] : Fin 4 → ZMod 6) :=
      DenseThree.round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [ha0]; decide) | (rw [ha3]; decide))
    refine DenseThree.defeats_of_cycle R (![0, 1, 2, 3] : Fin 4 → ZMod 6) (![0, 1, 2, 3] : Fin 4 → ZMod 6) (by decide) [] (by simp [exec, rAH, rHA]) (DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)) [DenseThree.rnd (![some a0, none, none, some a3] : Fin 4 → Option Bool)] 0 ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [DenseThree.rnd]
    · simp only [exec, rAH, rHA]
      funext i
      fin_cases i <;> decide
    · rw [rAH]
      decide
  have ht : R 0 2 2 = some true ∨ R 2 2 0 = some false := by
    push Not at hs ha
    rcases DenseThree.opt_cases (R 0 2 2) with h | h | h
    · exact absurd h hs.1
    · exact absurd h ha.1
    · exact Or.inl h
  obtain ⟨b0, hb0⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 0 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  obtain ⟨b3, hb3⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 3 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c0, hc0⟩ := (DenseThree.move_opts R (![2, 1, 2, 1] : Fin 4 → ZMod 6) 0 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c3, hc3⟩ := (DenseThree.move_opts R (![2, 1, 2, 1] : Fin 4 → ZMod 6) 3 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  obtain ⟨b1, hb1⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 1 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  obtain ⟨b2, hb2⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 6) 2 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c1, hc1⟩ := (DenseThree.move_opts R (![1, 2, 1, 2] : Fin 4 → ZMod 6) 1 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c2, hc2⟩ := (DenseThree.move_opts R (![1, 2, 1, 2] : Fin 4 → ZMod 6) 2 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  have r1 : ringNext R (![1, 1, 2, 2] : Fin 4 → ZMod 6) (DenseThree.rnd (![some b0, none, none, some b3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some b0, none, none, some b3] : Fin 4 → Option Bool)).2 = (![2, 1, 2, 1] : Fin 4 → ZMod 6) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hb0]; decide) | (rw [hb3]; decide))
  have r2 : ringNext R (![2, 1, 2, 1] : Fin 4 → ZMod 6) (DenseThree.rnd (![some c0, none, none, some c3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some c0, none, none, some c3] : Fin 4 → Option Bool)).2 = (![1, 1, 2, 2] : Fin 4 → ZMod 6) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hc0]; decide) | (rw [hc3]; decide))
  have r3 : ringNext R (![1, 1, 2, 2] : Fin 4 → ZMod 6) (DenseThree.rnd (![none, some b1, some b2, none] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![none, some b1, some b2, none] : Fin 4 → Option Bool)).2 = (![1, 2, 1, 2] : Fin 4 → ZMod 6) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hb1]; decide) | (rw [hb2]; decide))
  have r4 : ringNext R (![1, 2, 1, 2] : Fin 4 → ZMod 6) (DenseThree.rnd (![none, some c1, some c2, none] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![none, some c1, some c2, none] : Fin 4 → Option Bool)).2 = (![1, 1, 2, 2] : Fin 4 → ZMod 6) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hc1]; decide) | (rw [hc2]; decide))
  refine DenseThree.defeats_of_cycle R (![0, 1, 2, 3] : Fin 4 → ZMod 6) (![1, 1, 2, 2] : Fin 4 → ZMod 6) (by decide) [DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)] (by simp [exec, rAH, r1, r2, r3, r4]) (DenseThree.rnd (![some b0, none, none, some b3] : Fin 4 → Option Bool)) [DenseThree.rnd (![some c0, none, none, some c3] : Fin 4 → Option Bool), DenseThree.rnd (![none, some b1, some b2, none] : Fin 4 → Option Bool), DenseThree.rnd (![none, some c1, some c2, none] : Fin 4 → Option Bool)] 0 ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [DenseThree.rnd]
  · simp only [exec, rAH, r1, r2, r3, r4]
    funext i
    fin_cases i <;> decide
  · rw [r1]
    decide

/-- The case `k = 4`, `n = 7`. -/
theorem in4_7 (R : ℕ → ℕ → ℕ → Option Bool)
    (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true) (hM : R 1 1 1 = none) : Defeats 7 4 R := by
  have : Nonempty (Fin 4) := ⟨0⟩
  obtain ⟨o0, h0⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 7) 0 0 1 1
    (by decide) (by decide) (by decide)).2.1 (Or.inl hY)
  obtain ⟨o1, h1⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 7) 1 1 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hM)
  obtain ⟨o2, h2⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 7) 2 1 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hM)
  obtain ⟨o3, h3⟩ := (DenseThree.move_opts R (![0, 1, 2, 3] : Fin 4 → ZMod 7) 3 1 1 0
    (by decide) (by decide) (by decide)).2.2 (Or.inl hX)
  have rAH : ringNext R (![0, 1, 2, 3] : Fin 4 → ZMod 7) (DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)).2 = (![1, 1, 2, 2] : Fin 4 → ZMod 7) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide) | (rw [h3]; decide))
  by_cases hs : R 0 2 2 = none ∨ R 2 2 0 = none
  · obtain ⟨s0, hs0⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 0 0 2 2
      (by decide) (by decide) (by decide)).1 hs
    obtain ⟨s1, hs1⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 1 0 2 2
      (by decide) (by decide) (by decide)).1 hs
    obtain ⟨s2, hs2⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 2 2 2 0
      (by decide) (by decide) (by decide)).1 hs.symm
    obtain ⟨s3, hs3⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 3 2 2 0
      (by decide) (by decide) (by decide)).1 hs.symm
    refine DenseThree.defeats_of_frozen R (![0, 1, 2, 3] : Fin 4 → ZMod 7) (by decide) [DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)] ![s0, s1, s2, s3] ?_ 4 ?_
    · have hP : exec (ringNext R) (![0, 1, 2, 3] : Fin 4 → ZMod 7) [DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)] = (![1, 1, 2, 2] : Fin 4 → ZMod 7) := by simp [exec, rAH]
      rw [hP]
      funext i
      rw [DenseSwap.ringNext_eq]
      fin_cases i <;> simp <;> first | (rw [hs0]; decide) | (rw [hs1]; decide) | (rw [hs2]; decide) | (rw [hs3]; decide) | decide | rfl
    · intro m i
      rcases m with _ | m
      · simp [exec]
        fin_cases i <;> decide
      simp [exec, rAH]
      fin_cases i <;> decide
  by_cases ha : R 0 2 2 = some false ∨ R 2 2 0 = some true
  · obtain ⟨a0, ha0⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 0 0 2 2
      (by decide) (by decide) (by decide)).2.2 ha
    obtain ⟨a3, ha3⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 3 2 2 0
      (by decide) (by decide) (by decide)).2.1 ha.symm
    have rHA : ringNext R (![1, 1, 2, 2] : Fin 4 → ZMod 7) (DenseThree.rnd (![some a0, none, none, some a3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some a0, none, none, some a3] : Fin 4 → Option Bool)).2 = (![0, 1, 2, 3] : Fin 4 → ZMod 7) :=
      DenseThree.round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [ha0]; decide) | (rw [ha3]; decide))
    refine DenseThree.defeats_of_cycle R (![0, 1, 2, 3] : Fin 4 → ZMod 7) (![0, 1, 2, 3] : Fin 4 → ZMod 7) (by decide) [] (by simp [exec, rAH, rHA]) (DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)) [DenseThree.rnd (![some a0, none, none, some a3] : Fin 4 → Option Bool)] 0 ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [DenseThree.rnd]
    · simp only [exec, rAH, rHA]
      funext i
      fin_cases i <;> decide
    · rw [rAH]
      decide
  have ht : R 0 2 2 = some true ∨ R 2 2 0 = some false := by
    push Not at hs ha
    rcases DenseThree.opt_cases (R 0 2 2) with h | h | h
    · exact absurd h hs.1
    · exact absurd h ha.1
    · exact Or.inl h
  obtain ⟨b0, hb0⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 0 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  obtain ⟨b3, hb3⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 3 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c0, hc0⟩ := (DenseThree.move_opts R (![2, 1, 2, 1] : Fin 4 → ZMod 7) 0 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c3, hc3⟩ := (DenseThree.move_opts R (![2, 1, 2, 1] : Fin 4 → ZMod 7) 3 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  obtain ⟨b1, hb1⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 1 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  obtain ⟨b2, hb2⟩ := (DenseThree.move_opts R (![1, 1, 2, 2] : Fin 4 → ZMod 7) 2 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c1, hc1⟩ := (DenseThree.move_opts R (![1, 2, 1, 2] : Fin 4 → ZMod 7) 1 2 2 0
    (by decide) (by decide) (by decide)).2.2 ht.symm
  obtain ⟨c2, hc2⟩ := (DenseThree.move_opts R (![1, 2, 1, 2] : Fin 4 → ZMod 7) 2 0 2 2
    (by decide) (by decide) (by decide)).2.1 ht
  have r1 : ringNext R (![1, 1, 2, 2] : Fin 4 → ZMod 7) (DenseThree.rnd (![some b0, none, none, some b3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some b0, none, none, some b3] : Fin 4 → Option Bool)).2 = (![2, 1, 2, 1] : Fin 4 → ZMod 7) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hb0]; decide) | (rw [hb3]; decide))
  have r2 : ringNext R (![2, 1, 2, 1] : Fin 4 → ZMod 7) (DenseThree.rnd (![some c0, none, none, some c3] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![some c0, none, none, some c3] : Fin 4 → Option Bool)).2 = (![1, 1, 2, 2] : Fin 4 → ZMod 7) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hc0]; decide) | (rw [hc3]; decide))
  have r3 : ringNext R (![1, 1, 2, 2] : Fin 4 → ZMod 7) (DenseThree.rnd (![none, some b1, some b2, none] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![none, some b1, some b2, none] : Fin 4 → Option Bool)).2 = (![1, 2, 1, 2] : Fin 4 → ZMod 7) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hb1]; decide) | (rw [hb2]; decide))
  have r4 : ringNext R (![1, 2, 1, 2] : Fin 4 → ZMod 7) (DenseThree.rnd (![none, some c1, some c2, none] : Fin 4 → Option Bool)).1 (DenseThree.rnd (![none, some c1, some c2, none] : Fin 4 → Option Bool)).2 = (![1, 1, 2, 2] : Fin 4 → ZMod 7) :=
    DenseThree.round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hc1]; decide) | (rw [hc2]; decide))
  refine DenseThree.defeats_of_cycle R (![0, 1, 2, 3] : Fin 4 → ZMod 7) (![1, 1, 2, 2] : Fin 4 → ZMod 7) (by decide) [DenseThree.rnd (![some o0, some o1, some o2, some o3] : Fin 4 → Option Bool)] (by simp [exec, rAH, r1, r2, r3, r4]) (DenseThree.rnd (![some b0, none, none, some b3] : Fin 4 → Option Bool)) [DenseThree.rnd (![some c0, none, none, some c3] : Fin 4 → Option Bool), DenseThree.rnd (![none, some b1, some b2, none] : Fin 4 → Option Bool), DenseThree.rnd (![none, some c1, some c2, none] : Fin 4 → Option Bool)] 0 ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [DenseThree.rnd]
  · simp only [exec, rAH, r1, r2, r3, r4]
    funext i
    fin_cases i <;> decide
  · rw [r1]
    decide

/-- **Border robots only step in, three or four robots**: the scheduler defeats the rule. -/
theorem dense_in_small (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (h3 : 3 ≤ k) (h4 : k ≤ 4)
    (R : ℕ → ℕ → ℕ → Option Bool) (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true)
    (hM : R 1 1 1 = none) : Defeats n k R := by
  have hk34 : k = 3 ∨ k = 4 := by omega
  rcases hk34 with rfl | rfl
  · have h45 : n = 4 ∨ n = 5 := by omega
    rcases h45 with rfl | rfl
    · exact in3_4 R hX hY hM
    · exact in3_5 R hX hY hM
  · have h567 : n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases h567 with rfl | rfl | rfl
    · exact in4_5 R hX hY hM
    · exact in4_6 R hX hY hM
    · exact in4_7 R hX hY hM

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInSmall
