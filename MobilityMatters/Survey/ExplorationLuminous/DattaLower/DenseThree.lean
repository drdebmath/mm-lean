module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1: three robots, the middle one moves

Subtask of hub task 13.  Three robots on a ring of four or five nodes; the border robots of the
block stay under both orientations and the middle robot moves (`R_swp` only).  This is the case
`k = 3` of [Datta2013Local], Lemma 3.3, p. 7: the middle robot steps onto a border robot, and
the proof goes through the views with a tower of two or three robots (`R 0 2 0`, the isolated
robot, `R 0 1 2` / `R 2 1 0`, `R 1 2 0` / `R 0 2 1`, `R 0 3 0`).  Every branch ends in a
recurrent class or in a placement where everybody can stay while the node `3` (for the block
`0, 1, 2`) has not been visited; the branches are listed in the notes of hub task 13 and all
of them are proved here (`three_4`, `three_5`); none failed.

| source | Lean name | status |
|---|---|---|
| Lemma 3.3, case `k = 3`, for `n ∈ {4, 5}` | `dense_three` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- What a robot can do, from the numbers of robots on the node before it, on its node and on
the node after it: the scheduler chooses the orientation. -/
theorem move_opts {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n) (i : Fin k)
    (a b c : ℕ) (ha : DenseSwap.cnt p (p i - 1) = a) (hb : DenseSwap.cnt p (p i) = b)
    (hc : DenseSwap.cnt p (p i + 1) = c) :
    (R a b c = none ∨ R c b a = none → ∃ o, DenseSwap.rdest R p i o = p i) ∧
    (R a b c = some true ∨ R c b a = some false → ∃ o, DenseSwap.rdest R p i o = p i + 1) ∧
    (R a b c = some false ∨ R c b a = some true → ∃ o, DenseSwap.rdest R p i o = p i - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h)
    · exact ⟨true, by rw [DenseSwap.rdest_true, ha, hb, hc, h]⟩
    · exact ⟨false, by rw [DenseSwap.rdest_false, ha, hb, hc, h]⟩
  · rintro (h | h)
    · exact ⟨true, by rw [DenseSwap.rdest_true, ha, hb, hc, h]⟩
    · exact ⟨false, by rw [DenseSwap.rdest_false, ha, hb, hc, h]⟩
  · rintro (h | h)
    · exact ⟨true, by rw [DenseSwap.rdest_true, ha, hb, hc, h]⟩
    · exact ⟨false, by rw [DenseSwap.rdest_false, ha, hb, hc, h]⟩

/-- A round given robot by robot: `none` for a robot that is not activated, `some o` for a robot
activated with the orientation `o`. -/
theorem round_eq {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p q : Fin k → ZMod n)
    (a : Fin k → Option Bool)
    (h : ∀ i, (match a i with
      | none => p i
      | some o => DenseSwap.rdest R p i o) = q i) :
    ringNext R p (Finset.univ.filter (fun i => (a i).isSome)) (fun i => (a i).getD true) = q := by
  funext i
  rw [DenseSwap.ringNext_eq, ← h i]
  cases h' : a i <;> simp [h']

/-- One round commutes with a rotation of the ring. -/
theorem ringNext_shift {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (p : Fin k → ZMod n)
    (c : ZMod n) (s : Finset (Fin k)) (o : Fin k → Bool) :
    ringNext R (fun i => p i + c) s o = fun i => ringNext R p s o i + c := by
  funext i
  have hcnt : ∀ v : ZMod n, (Finset.univ.filter (fun j => p j + c = v + c)).card =
      (Finset.univ.filter (fun j => p j = v)).card := by
    intro v
    congr 1
    ext j
    simp
  have e1 : p i + c - (if o i then 1 else -1) = (p i - (if o i then 1 else -1)) + c := by ring
  have e2 : p i + c + (if o i then 1 else -1) = (p i + (if o i then 1 else -1)) + c := by ring
  simp only [ringNext]
  split
  · rw [e1, e2, hcnt, hcnt, hcnt]
    split <;> rfl
  · rfl

/-- **A schedule commutes with a rotation of the ring**: running the schedule `l` (a list of
rounds, each an activated set with orientations) from the placement `p` rotated by `c` ends on
the placement reached from `p`, rotated by `c`.  Proved by induction on `l` from
`ringNext_shift`; it holds for every rule `R`, since a robot's move depends only on the counts
of robots on its neighbourhood.  Used in `defeats_of_cycle`, to rerun the cycle `s :: l₂` from
every rotated copy of `P`. -/
theorem exec_shift {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool) (c : ZMod n)
    (l : List (Finset (Fin k) × (Fin k → Bool))) :
    ∀ p : Fin k → ZMod n, exec (ringNext R) (fun i => p i + c) l =
      fun i => exec (ringNext R) p l i + c := by
  induction l with
  | nil => intro p; rfl
  | cons s l ih =>
    intro p
    show exec (ringNext R) (ringNext R (fun i => p i + c) s.1 s.2) l = _
    rw [ringNext_shift, ih]
    rfl

/-- **A cycle up to a rotation**: after the prefix `l₀` the robots are on `P`; the schedule
`s :: l₂` activates every robot, changes the positions in its first round and ends on `P`
rotated by `d`.  Then the scheduler defeats the rule. -/
theorem defeats_of_cycle {n k : ℕ} [Nonempty (Fin k)] (R : ℕ → ℕ → ℕ → Option Bool)
    (p₀ P : Fin k → ZMod n) (hinj : Function.Injective p₀)
    (l₀ : List (Finset (Fin k) × (Fin k → Bool))) (h₀ : exec (ringNext R) p₀ l₀ = P)
    (s : Finset (Fin k) × (Fin k → Bool)) (l₂ : List (Finset (Fin k) × (Fin k → Bool)))
    (d : ZMod n) (hall : ∀ i, ∃ a ∈ s :: l₂, i ∈ a.1)
    (hback : exec (ringNext R) P (s :: l₂) = fun i => P i + d)
    (hmove : ringNext R P s.1 s.2 ≠ P) : Defeats n k R := by
  obtain ⟨pos, act, orient, hp0, hstep, hfair, hchange⟩ :=
    exists_fair_run (ringNext (n := n) (k := k) R) (fun p => ∃ c : ZMod n, p = fun i => P i + c)
      (fun p hp i => by
        obtain ⟨c, rfl⟩ := hp
        refine ⟨[], s, l₂, ⟨d + c, ?_⟩, ?_, ?_⟩
        · show exec (ringNext R) (fun i => P i + c) (s :: l₂) = _
          rw [exec_shift, hback]
          funext i
          ring
        · simpa using hall i
        · show ringNext R (fun i => P i + c) s.1 s.2 ≠ fun i => P i + c
          rw [ringNext_shift]
          intro h
          apply hmove
          funext i
          exact add_right_cancel (congrFun h i))
      p₀ l₀ ⟨0, by rw [h₀]; funext i; simp⟩
  refine ⟨p₀, hinj, pos, act, orient, hp0, hstep, hfair, ?_⟩
  rintro ⟨-, T, hT⟩
  obtain ⟨t, ht, hne⟩ := hchange T
  exact hne (by rw [hT (t + 1) (by omega), hT t ht])

/-- **A deadlock with an unvisited node**: after the prefix `l₀` every robot can stay, and the
node `v` is not occupied at any round of the prefix. -/
theorem defeats_of_frozen {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool)
    (p₀ : Fin k → ZMod n) (hinj : Function.Injective p₀)
    (l₀ : List (Finset (Fin k) × (Fin k → Bool))) (o : Fin k → Bool)
    (ho : ringNext R (exec (ringNext R) p₀ l₀) Finset.univ o = exec (ringNext R) p₀ l₀)
    (v : ZMod n) (hv : ∀ m i, exec (ringNext R) p₀ (l₀.take m) i ≠ v) : Defeats n k R := by
  obtain ⟨pos, act, orient, hp0, hstep, hfair, hpre⟩ :=
    exists_frozen_run (ringNext (n := n) (k := k) R) p₀ l₀ o ho
  refine ⟨p₀, hinj, pos, act, orient, hp0, hstep, hfair, ?_⟩
  rintro ⟨hvis, -⟩
  obtain ⟨t, i, hti⟩ := hvis v
  obtain ⟨m, hm⟩ := hpre t
  exact hv m i (by rw [← hm]; exact hti)


/-- A round given robot by robot. -/
def rnd {k : ℕ} (a : Fin k → Option Bool) : Finset (Fin k) × (Fin k → Bool) :=
  (Finset.univ.filter (fun i => (a i).isSome), fun i => (a i).getD true)

/-- The three values of a rule's answer `Option Bool`: `none` (stay), `some false` or
`some true` (move in one of the two directions).  The case split behind every branch of the
plan: used with `rcases` in `three_5` and `three_4` here, and in `DenseInSmall`,
`DenseInLargeCompress`, `DenseInLargeFreeze`, `DenseInLargeOneSingleton`,
`DenseInLargePeelAway` and `DenseInLargePeelTowards`. -/
theorem opt_cases (x : Option Bool) : x = none ∨ x = some false ∨ x = some true := by
  cases x with
  | none => exact Or.inl rfl
  | some b => cases b <;> simp

/-- Five nodes: the branches (i), (ii), (iii) of the plan. -/
theorem three_5 (R : ℕ → ℕ → ℕ → Option Bool)
    (hX : R 1 1 0 = none) (hY : R 0 1 1 = none) (hM : R 1 1 1 ≠ none) : Defeats 5 3 R := by
  have hM' : R 1 1 1 = some true ∨ R 1 1 1 = some false := by
    rcases opt_cases (R 1 1 1) with h | h | h
    · exact absurd h hM
    · exact Or.inr h
    · exact Or.inl h
  have : Nonempty (Fin 3) := ⟨0⟩
  obtain ⟨o0, h0⟩ := (move_opts R (![0, 1, 2] : Fin 3 → ZMod 5) 0 0 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hY)
  obtain ⟨o1, h1⟩ := (move_opts R (![0, 1, 2] : Fin 3 → ZMod 5) 1 1 1 1
    (by decide) (by decide) (by decide)).2.1 hM'
  obtain ⟨o2, h2⟩ := (move_opts R (![0, 1, 2] : Fin 3 → ZMod 5) 2 1 1 0
    (by decide) (by decide) (by decide)).1 (Or.inl hX)
  have rAB : ringNext R (![0, 1, 2] : Fin 3 → ZMod 5) (rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)).1 (rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)).2 = (![0, 2, 2] : Fin 3 → ZMod 5) :=
    round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide))
  by_cases hT : R 0 2 0 = none
  swap
  · have hT' : R 0 2 0 = some false ∨ R 0 2 0 = some true := by
      rcases opt_cases (R 0 2 0) with h | h | h
      · exact absurd h hT
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨o3, h3⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 5) 1 0 2 0
      (by decide) (by decide) (by decide)).2.2 hT'
    have rBA : ringNext R (![0, 2, 2] : Fin 3 → ZMod 5) (rnd (![none, some o3, none] : Fin 3 → Option Bool)).1 (rnd (![none, some o3, none] : Fin 3 → Option Bool)).2 = (![0, 1, 2] : Fin 3 → ZMod 5) :=
      round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [h3]; decide))
    refine defeats_of_cycle R (![0, 1, 2] : Fin 3 → ZMod 5) (![0, 1, 2] : Fin 3 → ZMod 5) (by decide) [] (by simp [exec, rAB, rBA]) (rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)) [rnd (![none, some o3, none] : Fin 3 → Option Bool)] 0 ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [rnd]
    · simp only [exec, rAB, rBA]
      funext i
      fin_cases i <;> decide
    · rw [rAB]
      decide
  obtain ⟨t1, ht1⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 5) 1 0 2 0
    (by decide) (by decide) (by decide)).1 (Or.inl hT)
  obtain ⟨t2, ht2⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 5) 2 0 2 0
    (by decide) (by decide) (by decide)).1 (Or.inl hT)
  by_cases hI : R 0 1 0 = none
  · obtain ⟨ob, hob⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 5) 0 0 1 0
      (by decide) (by decide) (by decide)).1 (Or.inl hI)
    refine defeats_of_frozen R (![0, 1, 2] : Fin 3 → ZMod 5) (by decide) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] ![ob, t1, t2] ?_ 3 ?_
    · have hP : exec (ringNext R) (![0, 1, 2] : Fin 3 → ZMod 5) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] = (![0, 2, 2] : Fin 3 → ZMod 5) := by simp [exec, rAB]
      rw [hP]
      funext i
      rw [DenseSwap.ringNext_eq]
      fin_cases i <;> simp <;> first | (rw [hob]; decide) | (rw [ht1]; decide) | (rw [ht2]; decide) | decide | rfl
    · intro m i
      rcases m with _ | m
      · simp [exec]
        fin_cases i <;> decide
      simp [exec, rAB]
      fin_cases i <;> decide
  have hI' : R 0 1 0 = some true ∨ R 0 1 0 = some false := by
    rcases opt_cases (R 0 1 0) with h | h | h
    · exact absurd h hI
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨om, hom⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 5) 0 0 1 0
    (by decide) (by decide) (by decide)).2.2 hI'.symm
  obtain ⟨op, hop⟩ := (move_opts R (![4, 2, 2] : Fin 3 → ZMod 5) 0 0 1 0
    (by decide) (by decide) (by decide)).2.1 hI'
  have rBB : ringNext R (![0, 2, 2] : Fin 3 → ZMod 5) (rnd (![some om, some t1, some t2] : Fin 3 → Option Bool)).1 (rnd (![some om, some t1, some t2] : Fin 3 → Option Bool)).2 = (![4, 2, 2] : Fin 3 → ZMod 5) :=
    round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hom]; decide) | (rw [ht1]; decide) | (rw [ht2]; decide))
  have rB5 : ringNext R (![4, 2, 2] : Fin 3 → ZMod 5) (rnd (![some op, none, none] : Fin 3 → Option Bool)).1 (rnd (![some op, none, none] : Fin 3 → Option Bool)).2 = (![0, 2, 2] : Fin 3 → ZMod 5) :=
    round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hop]; decide))
  refine defeats_of_cycle R (![0, 1, 2] : Fin 3 → ZMod 5) (![0, 2, 2] : Fin 3 → ZMod 5) (by decide) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] (by simp [exec, rAB, rBB, rB5]) (rnd (![some om, some t1, some t2] : Fin 3 → Option Bool)) [rnd (![some op, none, none] : Fin 3 → Option Bool)] 0 ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [rnd]
  · simp only [exec, rAB, rBB, rB5]
    funext i
    fin_cases i <;> decide
  · rw [rBB]
    decide

/-- Four nodes: the branches (i), (ii), (iv) of the plan. -/
theorem three_4 (R : ℕ → ℕ → ℕ → Option Bool)
    (hX : R 1 1 0 = none) (hY : R 0 1 1 = none) (hM : R 1 1 1 ≠ none) : Defeats 4 3 R := by
  have hM' : R 1 1 1 = some true ∨ R 1 1 1 = some false := by
    rcases opt_cases (R 1 1 1) with h | h | h
    · exact absurd h hM
    · exact Or.inr h
    · exact Or.inl h
  have : Nonempty (Fin 3) := ⟨0⟩
  obtain ⟨o0, h0⟩ := (move_opts R (![0, 1, 2] : Fin 3 → ZMod 4) 0 0 1 1
    (by decide) (by decide) (by decide)).1 (Or.inl hY)
  obtain ⟨o1, h1⟩ := (move_opts R (![0, 1, 2] : Fin 3 → ZMod 4) 1 1 1 1
    (by decide) (by decide) (by decide)).2.1 hM'
  obtain ⟨o2, h2⟩ := (move_opts R (![0, 1, 2] : Fin 3 → ZMod 4) 2 1 1 0
    (by decide) (by decide) (by decide)).1 (Or.inl hX)
  have rAB : ringNext R (![0, 1, 2] : Fin 3 → ZMod 4) (rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)).1 (rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)).2 = (![0, 2, 2] : Fin 3 → ZMod 4) :=
    round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [h0]; decide) | (rw [h1]; decide) | (rw [h2]; decide))
  by_cases hT : R 0 2 0 = none
  swap
  · have hT' : R 0 2 0 = some false ∨ R 0 2 0 = some true := by
      rcases opt_cases (R 0 2 0) with h | h | h
      · exact absurd h hT
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨o3, h3⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 4) 1 0 2 0
      (by decide) (by decide) (by decide)).2.2 hT'
    have rBA : ringNext R (![0, 2, 2] : Fin 3 → ZMod 4) (rnd (![none, some o3, none] : Fin 3 → Option Bool)).1 (rnd (![none, some o3, none] : Fin 3 → Option Bool)).2 = (![0, 1, 2] : Fin 3 → ZMod 4) :=
      round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [h3]; decide))
    refine defeats_of_cycle R (![0, 1, 2] : Fin 3 → ZMod 4) (![0, 1, 2] : Fin 3 → ZMod 4) (by decide) [] (by simp [exec, rAB, rBA]) (rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)) [rnd (![none, some o3, none] : Fin 3 → Option Bool)] 0 ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [rnd]
    · simp only [exec, rAB, rBA]
      funext i
      fin_cases i <;> decide
    · rw [rAB]
      decide
  obtain ⟨t1, ht1⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 4) 1 0 2 0
    (by decide) (by decide) (by decide)).1 (Or.inl hT)
  obtain ⟨t2, ht2⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 4) 2 0 2 0
    (by decide) (by decide) (by decide)).1 (Or.inl hT)
  by_cases hI : R 0 1 0 = none
  · obtain ⟨ob, hob⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 4) 0 0 1 0
      (by decide) (by decide) (by decide)).1 (Or.inl hI)
    refine defeats_of_frozen R (![0, 1, 2] : Fin 3 → ZMod 4) (by decide) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] ![ob, t1, t2] ?_ 3 ?_
    · have hP : exec (ringNext R) (![0, 1, 2] : Fin 3 → ZMod 4) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] = (![0, 2, 2] : Fin 3 → ZMod 4) := by simp [exec, rAB]
      rw [hP]
      funext i
      rw [DenseSwap.ringNext_eq]
      fin_cases i <;> simp <;> first | (rw [hob]; decide) | (rw [ht1]; decide) | (rw [ht2]; decide) | decide | rfl
    · intro m i
      rcases m with _ | m
      · simp [exec]
        fin_cases i <;> decide
      simp [exec, rAB]
      fin_cases i <;> decide
  have hI' : R 0 1 0 = some true ∨ R 0 1 0 = some false := by
    rcases opt_cases (R 0 1 0) with h | h | h
    · exact absurd h hI
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨om, hom⟩ := (move_opts R (![0, 2, 2] : Fin 3 → ZMod 4) 0 0 1 0
    (by decide) (by decide) (by decide)).2.1 hI'
  have rBD : ringNext R (![0, 2, 2] : Fin 3 → ZMod 4) (rnd (![some om, some t1, some t2] : Fin 3 → Option Bool)).1 (rnd (![some om, some t1, some t2] : Fin 3 → Option Bool)).2 = (![1, 2, 2] : Fin 3 → ZMod 4) :=
    round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hom]; decide) | (rw [ht1]; decide) | (rw [ht2]; decide))
  by_cases hSa : R 0 1 2 = some false ∨ R 2 1 0 = some true
  · obtain ⟨oa, hoa⟩ := (move_opts R (![1, 2, 2] : Fin 3 → ZMod 4) 0 0 1 2
      (by decide) (by decide) (by decide)).2.2 hSa
    have rDB : ringNext R (![1, 2, 2] : Fin 3 → ZMod 4) (rnd (![some oa, none, none] : Fin 3 → Option Bool)).1 (rnd (![some oa, none, none] : Fin 3 → Option Bool)).2 = (![0, 2, 2] : Fin 3 → ZMod 4) :=
      round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [hoa]; decide))
    refine defeats_of_cycle R (![0, 1, 2] : Fin 3 → ZMod 4) (![0, 2, 2] : Fin 3 → ZMod 4) (by decide) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)] (by simp [exec, rAB, rBD, rDB]) (rnd (![some om, some t1, some t2] : Fin 3 → Option Bool)) [rnd (![some oa, none, none] : Fin 3 → Option Bool)] 0 ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [rnd]
    · simp only [exec, rAB, rBD, rDB]
      funext i
      fin_cases i <;> decide
    · rw [rBD]
      decide
  by_cases hTa : R 1 2 0 = some true ∨ R 0 2 1 = some false
  · obtain ⟨oe, hoe⟩ := (move_opts R (![1, 2, 2] : Fin 3 → ZMod 4) 2 1 2 0
      (by decide) (by decide) (by decide)).2.1 hTa
    have rDE : ringNext R (![1, 2, 2] : Fin 3 → ZMod 4) (rnd (![none, none, some oe] : Fin 3 → Option Bool)).1 (rnd (![none, none, some oe] : Fin 3 → Option Bool)).2 = (![1, 2, 3] : Fin 3 → ZMod 4) :=
      round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [hoe]; decide))
    refine defeats_of_cycle R (![0, 1, 2] : Fin 3 → ZMod 4) (![0, 1, 2] : Fin 3 → ZMod 4) (by decide) [] (by simp [exec, rAB, rBD, rDE]) (rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)) [rnd (![some om, some t1, some t2] : Fin 3 → Option Bool), rnd (![none, none, some oe] : Fin 3 → Option Bool)] 1 ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [rnd]
    · simp only [exec, rAB, rBD, rDE]
      funext i
      fin_cases i <;> decide
    · rw [rAB]
      decide
  push Not at hSa hTa
  by_cases hSs : R 0 1 2 = none ∨ R 2 1 0 = none
  · obtain ⟨os, hos⟩ := (move_opts R (![1, 2, 2] : Fin 3 → ZMod 4) 0 0 1 2
      (by decide) (by decide) (by decide)).1 hSs
    by_cases hTs : R 1 2 0 = none ∨ R 0 2 1 = none
    · obtain ⟨u1, hu1⟩ := (move_opts R (![1, 2, 2] : Fin 3 → ZMod 4) 1 1 2 0
        (by decide) (by decide) (by decide)).1 hTs
      obtain ⟨u2, hu2⟩ := (move_opts R (![1, 2, 2] : Fin 3 → ZMod 4) 2 1 2 0
        (by decide) (by decide) (by decide)).1 hTs
      refine defeats_of_frozen R (![0, 1, 2] : Fin 3 → ZMod 4) (by decide) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool), rnd (![some om, some t1, some t2] : Fin 3 → Option Bool)] ![os, u1, u2] ?_ 3 ?_
      · have hP : exec (ringNext R) (![0, 1, 2] : Fin 3 → ZMod 4) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool), rnd (![some om, some t1, some t2] : Fin 3 → Option Bool)] = (![1, 2, 2] : Fin 3 → ZMod 4) := by simp [exec, rAB, rBD]
        rw [hP]
        funext i
        rw [DenseSwap.ringNext_eq]
        fin_cases i <;> simp <;> first | (rw [hos]; decide) | (rw [hu1]; decide) | (rw [hu2]; decide) | decide | rfl
      · intro m i
        rcases m with _ | m
        · simp [exec]
          fin_cases i <;> decide
        rcases m with _ | m
        · simp [exec, rAB]
          fin_cases i <;> decide
        simp [exec, rAB, rBD]
        fin_cases i <;> decide
    have hTt : R 1 2 0 = some false ∨ R 0 2 1 = some true := by
      push Not at hTs
      rcases opt_cases (R 1 2 0) with h | h | h
      · exact absurd h hTs.1
      · exact Or.inl h
      · exact absurd h hTa.1
    obtain ⟨w1, hw1⟩ := (move_opts R (![1, 2, 2] : Fin 3 → ZMod 4) 1 1 2 0
      (by decide) (by decide) (by decide)).2.2 hTt
    obtain ⟨w2, hw2⟩ := (move_opts R (![1, 2, 2] : Fin 3 → ZMod 4) 2 1 2 0
      (by decide) (by decide) (by decide)).2.2 hTt
    obtain ⟨x1, hx1⟩ := (move_opts R (![1, 1, 2] : Fin 3 → ZMod 4) 1 0 2 1
      (by decide) (by decide) (by decide)).2.1 hTt.symm
    obtain ⟨x2, hx2⟩ := (move_opts R (![1, 2, 1] : Fin 3 → ZMod 4) 2 0 2 1
      (by decide) (by decide) (by decide)).2.1 hTt.symm
    have rDF : ringNext R (![1, 2, 2] : Fin 3 → ZMod 4) (rnd (![some os, some w1, none] : Fin 3 → Option Bool)).1 (rnd (![some os, some w1, none] : Fin 3 → Option Bool)).2 = (![1, 1, 2] : Fin 3 → ZMod 4) :=
      round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [hos]; decide) | (rw [hw1]; decide))
    have rFD : ringNext R (![1, 1, 2] : Fin 3 → ZMod 4) (rnd (![none, some x1, none] : Fin 3 → Option Bool)).1 (rnd (![none, some x1, none] : Fin 3 → Option Bool)).2 = (![1, 2, 2] : Fin 3 → ZMod 4) :=
      round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [hx1]; decide))
    have rDF2 : ringNext R (![1, 2, 2] : Fin 3 → ZMod 4) (rnd (![none, none, some w2] : Fin 3 → Option Bool)).1 (rnd (![none, none, some w2] : Fin 3 → Option Bool)).2 = (![1, 2, 1] : Fin 3 → ZMod 4) :=
      round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [hw2]; decide))
    have rF2D : ringNext R (![1, 2, 1] : Fin 3 → ZMod 4) (rnd (![none, none, some x2] : Fin 3 → Option Bool)).1 (rnd (![none, none, some x2] : Fin 3 → Option Bool)).2 = (![1, 2, 2] : Fin 3 → ZMod 4) :=
      round_eq R _ _ _ (by
        intro i
        fin_cases i <;> simp <;> first | (rw [hx2]; decide))
    refine defeats_of_cycle R (![0, 1, 2] : Fin 3 → ZMod 4) (![1, 2, 2] : Fin 3 → ZMod 4) (by decide) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool), rnd (![some om, some t1, some t2] : Fin 3 → Option Bool)] (by simp [exec, rAB, rBD, rDF, rFD, rDF2, rF2D]) (rnd (![some os, some w1, none] : Fin 3 → Option Bool)) [rnd (![none, some x1, none] : Fin 3 → Option Bool), rnd (![none, none, some w2] : Fin 3 → Option Bool), rnd (![none, none, some x2] : Fin 3 → Option Bool)] 0 ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [rnd]
    · simp only [exec, rAB, rBD, rDF, rFD, rDF2, rF2D]
      funext i
      fin_cases i <;> decide
    · rw [rDF]
      decide
  have hSt : R 0 1 2 = some true ∨ R 2 1 0 = some false := by
    push Not at hSs
    rcases opt_cases (R 0 1 2) with h | h | h
    · exact absurd h hSs.1
    · exact absurd h hSa.1
    · exact Or.inl h
  obtain ⟨og, hog⟩ := (move_opts R (![1, 2, 2] : Fin 3 → ZMod 4) 0 0 1 2
    (by decide) (by decide) (by decide)).2.1 hSt
  have rDG : ringNext R (![1, 2, 2] : Fin 3 → ZMod 4) (rnd (![some og, none, none] : Fin 3 → Option Bool)).1 (rnd (![some og, none, none] : Fin 3 → Option Bool)).2 = (![2, 2, 2] : Fin 3 → ZMod 4) :=
    round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hog]; decide))
  by_cases h3 : R 0 3 0 = none
  · obtain ⟨g0, hg0⟩ := (move_opts R (![2, 2, 2] : Fin 3 → ZMod 4) 0 0 3 0
      (by decide) (by decide) (by decide)).1 (Or.inl h3)
    obtain ⟨g1, hg1⟩ := (move_opts R (![2, 2, 2] : Fin 3 → ZMod 4) 1 0 3 0
      (by decide) (by decide) (by decide)).1 (Or.inl h3)
    obtain ⟨g2, hg2⟩ := (move_opts R (![2, 2, 2] : Fin 3 → ZMod 4) 2 0 3 0
      (by decide) (by decide) (by decide)).1 (Or.inl h3)
    refine defeats_of_frozen R (![0, 1, 2] : Fin 3 → ZMod 4) (by decide) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool), rnd (![some om, some t1, some t2] : Fin 3 → Option Bool), rnd (![some og, none, none] : Fin 3 → Option Bool)] ![g0, g1, g2] ?_ 3 ?_
    · have hP : exec (ringNext R) (![0, 1, 2] : Fin 3 → ZMod 4) [rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool), rnd (![some om, some t1, some t2] : Fin 3 → Option Bool), rnd (![some og, none, none] : Fin 3 → Option Bool)] = (![2, 2, 2] : Fin 3 → ZMod 4) := by simp [exec, rAB, rBD, rDG]
      rw [hP]
      funext i
      rw [DenseSwap.ringNext_eq]
      fin_cases i <;> simp <;> first | (rw [hg0]; decide) | (rw [hg1]; decide) | (rw [hg2]; decide) | decide | rfl
    · intro m i
      rcases m with _ | m
      · simp [exec]
        fin_cases i <;> decide
      rcases m with _ | m
      · simp [exec, rAB]
        fin_cases i <;> decide
      rcases m with _ | m
      · simp [exec, rAB, rBD]
        fin_cases i <;> decide
      simp [exec, rAB, rBD, rDG]
      fin_cases i <;> decide
  have h3' : R 0 3 0 = some true ∨ R 0 3 0 = some false := by
    rcases opt_cases (R 0 3 0) with h | h | h
    · exact absurd h h3
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨y0, hy0⟩ := (move_opts R (![2, 2, 2] : Fin 3 → ZMod 4) 0 0 3 0
    (by decide) (by decide) (by decide)).2.2 h3'.symm
  obtain ⟨y2, hy2⟩ := (move_opts R (![2, 2, 2] : Fin 3 → ZMod 4) 2 0 3 0
    (by decide) (by decide) (by decide)).2.1 h3'
  have rGE : ringNext R (![2, 2, 2] : Fin 3 → ZMod 4) (rnd (![some y0, none, some y2] : Fin 3 → Option Bool)).1 (rnd (![some y0, none, some y2] : Fin 3 → Option Bool)).2 = (![1, 2, 3] : Fin 3 → ZMod 4) :=
    round_eq R _ _ _ (by
      intro i
      fin_cases i <;> simp <;> first | (rw [hy0]; decide) | (rw [hy2]; decide))
  refine defeats_of_cycle R (![0, 1, 2] : Fin 3 → ZMod 4) (![0, 1, 2] : Fin 3 → ZMod 4) (by decide) [] (by simp [exec, rAB, rBD, rDG, rGE]) (rnd (![some o0, some o1, some o2] : Fin 3 → Option Bool)) [rnd (![some om, some t1, some t2] : Fin 3 → Option Bool), rnd (![some og, none, none] : Fin 3 → Option Bool), rnd (![some y0, none, some y2] : Fin 3 → Option Bool)] 1 ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [rnd]
  · simp only [exec, rAB, rBD, rDG, rGE]
    funext i
    fin_cases i <;> decide
  · rw [rAB]
    decide

/-- **Three robots, the middle one moves**: the scheduler defeats the rule. -/
theorem dense_three (n : ℕ) (hk : 3 < n) (hd : n < 6) (R : ℕ → ℕ → ℕ → Option Bool)
    (hX : R 1 1 0 = none) (hY : R 0 1 1 = none) (hM : R 1 1 1 ≠ none) : Defeats n 3 R := by
  have h45 : n = 4 ∨ n = 5 := by omega
  rcases h45 with rfl | rfl
  · exact three_4 R hX hY hM
  · exact three_5 R hX hY hM

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree
