module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseSwap
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseThree

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1: dense rings, a border robot can step out

Subtask of hub task 13.  The ring is **dense** (`n < 2k`, so some robots are adjacent in every
towerless start).  A robot at the border of a block sees `(1, 1, 0)` or `(0, 1, 1)`, according
to the orientation the scheduler gives it; it can **step out** of the block when
`R 1 1 0 = some true` or `R 0 1 1 = some false`.  This is the rule `R_out` of
[Datta2013Local] (Lemma 3.1, p. 6; Lemmas 3.9 and 3.10, pp. 11-12).

Proof (as formalised).  For `k ≥ 3`: the placements `gapPos a` put the robots on the interval
`0, …, k` minus the node `a`.  A border robot next to the hole steps into it under `R_out`
(`gap_forward`, `gap_backward`), so the hole moves between the interior positions (`gap_paths`).
The end robots are served by `left_end` and `right_end`: an isolated end robot stays if
`R 0 1 0 = none` and otherwise steps into the hole; for `n = k + 1` it is a border robot and steps
out of its block into the hole.  Every service loop begins with the move of the hole from `1` to
`2` and returns to `gapPos 1` (`gap_service`, `out_many`), so `exists_fair_run` gives a fair run
that changes infinitely often.  For `k = 2`, `n = 3` is forced, and two outward moves translate
the block (`out_two`).  Only the views `(0,1,1)`, `(1,1,0)` and `(0,1,0)` are read, so `R 1 1 1`
and the tower views are irrelevant.

| source | Lean name | status |
|---|---|---|
| Lemmas 3.1, 3.9, 3.10 (`R_out`), for `n < 2k` | `dense_out` | PROVED |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseOut

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- The labelled placement with a hole at `a` in the interval `0,...,k`. -/
def gapPos {n k : ℕ} (a : ℕ) (j : Fin k) : ZMod n :=
  ((if j.val < a then j.val else j.val + 1 : ℕ) : ZMod n)

/-- The tower count of `gapPos a` at a node `v < n`: it is `1` if `v ≤ k` and `v ≠ a` (an occupied node of the interval `0,...,k` minus the hole `a`) and `0` otherwise. Needs `k < n` and `a ≤ k`. It is how the views of the robots next to the hole are read (`DenseSwap.cnt`), and it is used in `gap_forward`, `gap_backward`, `left_end` and `right_end`. -/
lemma gap_count {n k : ℕ} (hk : k < n) (a : ℕ) (ha : a ≤ k)
    (v : ℕ) (hv : v < n) :
    DenseSwap.cnt (gapPos (n := n) (k := k) a) (v : ZMod n) =
      if v ≤ k ∧ v ≠ a then 1 else 0 := by
  classical
  have eqv (j : Fin k) : gapPos (n := n) a j = (v : ZMod n) ↔
      (if j.val < a then j.val else j.val + 1) = v := by
    constructor
    · apply DenseSwap.natCast_inj_of_lt _ hv
      have := j.isLt
      split_ifs <;> omega
    · intro h; exact congrArg (fun x : ℕ => (x : ZMod n)) h
  unfold DenseSwap.cnt
  split_ifs with h
  · let j : Fin k := ⟨if v < a then v else v - 1, by split_ifs <;> omega⟩
    rw [Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, eqv]
    constructor
    · intro e
      apply Fin.ext
      dsimp [j]
      split_ifs at e ⊢ <;> omega
    · rintro rfl
      dsimp [j]
      split_ifs <;> omega
  · rw [Finset.card_eq_zero]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, eqv]
    have := j.isLt
    split_ifs <;> omega

/-- The placement `gapPos a` is injective for `k < n`: distinct robots sit on distinct nodes (no towers), as the initial configuration of a run requires. It is used in `out_many` (as `gap_inj hk 1`) to supply the towerless start `gapPos 1` of the fair run. -/
lemma gap_inj {n k : ℕ} (hk : k < n) (a : ℕ) :
    Function.Injective (gapPos (n := n) (k := k) a) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have e := DenseSwap.natCast_inj_of_lt (n := n)
    (a := if i.val < a then i.val else i.val + 1)
    (b := if j.val < a then j.val else j.val + 1)
    (by split_ifs <;> omega) (by split_ifs <;> omega) h
  apply Fin.ext
  split_ifs at e <;> omega

/-- Moving the robot just after the hole one node to the left. -/
lemma gap_forward {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool)
    (hout : R 1 1 0 = some true ∨ R 0 1 1 = some false)
    (a : ℕ) (ha : a + 1 < k) :
    ∃ o : Bool, ringNext (n := n) (k := k) R (gapPos a) {⟨a, by omega⟩} (fun _ => o) =
      gapPos (a + 1) := by
  let i : Fin k := ⟨a, by omega⟩
  have hp : gapPos (n := n) a i = ((a + 1 : ℕ) : ZMod n) := by simp [gapPos, i]
  have hl : DenseSwap.cnt (gapPos (n := n) (k := k) a) (gapPos a i - 1) = 0 := by
    rw [hp, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      gap_count hk a (by omega) a (by omega)]
    simp
  have ho : DenseSwap.cnt (gapPos (n := n) (k := k) a) (gapPos a i) = 1 := by
    rw [hp, gap_count hk a (by omega) (a+1) (by omega)]
    simp [show a+1 ≤ k by omega]
  have hr : DenseSwap.cnt (gapPos (n := n) (k := k) a) (gapPos a i + 1) = 1 := by
    have e : gapPos (n := n) a i + 1 = ((a+2 : ℕ) : ZMod n) := by rw [hp]; push_cast; ring
    rw [e, gap_count hk a (by omega) (a+2) (by omega)]
    simp [show a+2 ≤ k by omega]
  obtain ⟨o, ho'⟩ := (DenseThree.move_opts R (gapPos a) i 0 1 1 hl ho hr).2.2 hout.symm
  refine ⟨o, ?_⟩
  funext j
  rw [DenseSwap.ringNext_eq]
  simp only [Finset.mem_singleton]
  change (if j = i then DenseSwap.rdest R (gapPos a) j o else gapPos a j) = _
  by_cases hji : j = i
  · subst j
    simp only [ite_true, ho']
    rw [hp]
    simp [gapPos, i]
  · have hn : j.val ≠ a := by intro e; apply hji; exact Fin.ext e
    simp only [ite_eq_right hji]
    unfold gapPos
    congr 1
    split_ifs <;> omega

/-- Moving the robot just before the hole one node to the right. -/
lemma gap_backward {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool)
    (hout : R 1 1 0 = some true ∨ R 0 1 1 = some false)
    (a : ℕ) (ha : 2 ≤ a) (hak : a ≤ k) :
    ∃ o : Bool, ringNext (n := n) (k := k) R (gapPos a) {⟨a-1, by omega⟩} (fun _ => o) =
      gapPos (a-1) := by
  let i : Fin k := ⟨a-1, by omega⟩
  have hp : gapPos (n := n) a i = ((a-1 : ℕ) : ZMod n) := by simp [gapPos, i, show a-1<a by omega]
  have hl : DenseSwap.cnt (gapPos (n := n) (k := k) a) (gapPos a i - 1) = 1 := by
    have e : gapPos (n := n) a i - 1 = ((a-2 : ℕ) : ZMod n) := by
      rw [hp, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, gap_count hk a hak (a-2) (by omega)]
    simp [show a-2 ≤ k by omega, show a-2 ≠ a by omega]
  have ho : DenseSwap.cnt (gapPos (n := n) (k := k) a) (gapPos a i) = 1 := by
    rw [hp, gap_count hk a hak (a-1) (by omega)]
    simp [show a-1 ≤ k by omega, show a-1 ≠ a by omega]
  have hr : DenseSwap.cnt (gapPos (n := n) (k := k) a) (gapPos a i + 1) = 0 := by
    have e : gapPos (n := n) a i + 1 = (a : ZMod n) := by
      rw [hp, Nat.cast_sub (by omega)]; simp
    rw [e, gap_count hk a hak a (by omega)]; simp
  obtain ⟨o, ho'⟩ := (DenseThree.move_opts R (gapPos a) i 1 1 0 hl ho hr).2.1 hout
  refine ⟨o, ?_⟩
  funext j
  rw [DenseSwap.ringNext_eq]
  simp only [Finset.mem_singleton]
  change (if j = i then DenseSwap.rdest R (gapPos a) j o else gapPos a j) = _
  by_cases hji : j = i
  · subst j
    simp only [ite_true, ho']
    rw [hp]
    simp [gapPos, i, Nat.cast_sub (show 1 ≤ a by omega)]
  · have hn : j.val ≠ a-1 := by intro e; apply hji; exact Fin.ext e
    simp only [ite_eq_right hji]
    unfold gapPos
    congr 1
    split_ifs <;> omega

/-- A singleton round, with every other robot unchanged. -/
lemma singleton_round {n k : ℕ} (R : ℕ → ℕ → ℕ → Option Bool)
    (p q : Fin k → ZMod n) (i : Fin k) (o : Bool)
    (hi : DenseSwap.rdest R p i o = q i) (h : ∀ j, j ≠ i → p j = q j) :
    ringNext (n := n) (k := k) R p {i} (fun _ => o) = q := by
  funext j
  rw [DenseSwap.ringNext_eq]
  by_cases e : j = i
  · subst j; simpa using hi
  · simpa [e] using h j e

/-- At the left end the isolated robot stays, or enters the hole. -/
lemma left_end {n k : ℕ} (hk : k < n) (h2 : 2 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool)
    (hout : R 1 1 0 = some true ∨ R 0 1 1 = some false) :
    ∃ o : Bool, DenseSwap.rdest R (gapPos (n := n) 1) (⟨0, by omega⟩ : Fin k) o = 0 ∨
      DenseSwap.rdest R (gapPos (n := n) 1) (⟨0, by omega⟩ : Fin k) o = 1 := by
  let i : Fin k := ⟨0, by omega⟩
  have hp : gapPos (n := n) 1 i = 0 := by simp [gapPos, i]
  have hl : DenseSwap.cnt (gapPos (n := n) (k := k) 1) (gapPos 1 i - 1) =
      if n = k+1 then 1 else 0 := by
    have e : gapPos (n := n) 1 i - 1 = ((n-1 : ℕ) : ZMod n) := by
      rw [hp, Nat.cast_sub (by omega)]; simp
    rw [e, gap_count hk 1 (by omega) (n-1) (by omega)]
    split_ifs <;> omega
  have ho : DenseSwap.cnt (gapPos (n := n) (k := k) 1) (gapPos 1 i) = 1 := by
    rw [hp, ← Nat.cast_zero, gap_count hk 1 (by omega) 0 (by omega)]; simp
  have hr : DenseSwap.cnt (gapPos (n := n) (k := k) 1) (gapPos 1 i + 1) = 0 := by
    rw [hp, zero_add]
    simpa using (gap_count hk 1 (by omega) 1 (by omega))
  by_cases hn : n = k+1
  · rw [ite_eq_left hn] at hl
    obtain ⟨o, h⟩ := (DenseThree.move_opts R (gapPos 1) i 1 1 0 hl ho hr).2.1 hout
    exact ⟨o, Or.inr (by simpa [hp] using h)⟩
  · rw [ite_eq_right hn] at hl
    cases hR : R 0 1 0 with
    | none =>
      exact ⟨true, Or.inl (by rw [DenseSwap.rdest_true, hl, ho, hr, hR, hp])⟩
    | some b =>
      cases b
      · exact ⟨false, Or.inr (by rw [DenseSwap.rdest_false, hr, ho, hl, hR, hp]; simp)⟩
      · exact ⟨true, Or.inr (by rw [DenseSwap.rdest_true, hl, ho, hr, hR, hp]; simp)⟩

/-- At the right end the isolated robot stays, or enters the hole. -/
lemma right_end {n k : ℕ} (hk : k < n) (h2 : 2 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool)
    (hout : R 1 1 0 = some true ∨ R 0 1 1 = some false) :
    ∃ o : Bool, DenseSwap.rdest R (gapPos (n := n) (k-1)) (⟨k-1, by omega⟩ : Fin k) o = (k : ZMod n) ∨
      DenseSwap.rdest R (gapPos (n := n) (k-1)) (⟨k-1, by omega⟩ : Fin k) o = ((k-1 : ℕ) : ZMod n) := by
  let i : Fin k := ⟨k-1, by omega⟩
  have hp : gapPos (n := n) (k-1) i = (k : ZMod n) := by
    simp [gapPos, i, show k-1+1=k by omega]
  have hl : DenseSwap.cnt (gapPos (n := n) (k := k) (k-1)) (gapPos (k-1) i - 1) = 0 := by
    have e : ((k-1 : ℕ) : ZMod n) = (k : ZMod n)-1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hp, ← e, gap_count hk (k-1) (by omega) (k-1) (by omega)]; simp
  have ho : DenseSwap.cnt (gapPos (n := n) (k := k) (k-1)) (gapPos (k-1) i) = 1 := by
    rw [hp, gap_count hk (k-1) (by omega) k hk]
    simp [show k ≠ k-1 by omega]
  have hr : DenseSwap.cnt (gapPos (n := n) (k := k) (k-1)) (gapPos (k-1) i + 1) =
      if n = k+1 then 1 else 0 := by
    by_cases hn : n = k+1
    · have e : gapPos (n := n) (k-1) i + 1 = 0 := by rw [hp, ← Nat.cast_add_one, ← hn]; simp
      rw [e, ← Nat.cast_zero, gap_count hk (k-1) (by omega) 0 (by omega)]
      simp [hn, show 0 ≠ k-1 by omega]
    · rw [hp, ← Nat.cast_add_one, gap_count hk (k-1) (by omega) (k+1) (by omega)]
      simp [hn]
  by_cases hn : n = k+1
  · rw [ite_eq_left hn] at hr
    obtain ⟨o, h⟩ := (DenseThree.move_opts R (gapPos (k-1)) i 0 1 1 hl ho hr).2.2 hout.symm
    exact ⟨o, Or.inr (by simpa [hp, Nat.cast_sub (show 1 ≤ k by omega)] using h)⟩
  · rw [ite_eq_right hn] at hr
    cases hR : R 0 1 0 with
    | none => exact ⟨true, Or.inl (by rw [DenseSwap.rdest_true, hl, ho, hr, hR, hp])⟩
    | some b =>
      cases b
      · exact ⟨true, Or.inr (by rw [DenseSwap.rdest_true, hl, ho, hr, hR, hp, Nat.cast_sub (by omega)]; simp)⟩
      · exact ⟨false, Or.inr (by rw [DenseSwap.rdest_false, hr, ho, hl, hR, hp, Nat.cast_sub (by omega)]; simp)⟩

/-- Paths between the interior positions of the hole and the base placement. -/
lemma gap_paths {n k : ℕ} (hk : k < n) (R : ℕ → ℕ → ℕ → Option Bool)
    (hout : R 1 1 0 = some true ∨ R 0 1 1 = some false)
    (a : ℕ) (ha : 1 ≤ a) (hak : a < k) :
    ∃ l m : List (Finset (Fin k) × (Fin k → Bool)),
      exec (ringNext (n := n) (k := k) R) (gapPos (n := n) 1) l = gapPos a ∧
      exec (ringNext (n := n) (k := k) R) (gapPos (n := n) a) m = gapPos 1 := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases hz : a = 0
    · subst a; exact ⟨[], [], rfl, rfl⟩
    obtain ⟨l, m, hl, hm⟩ := ih (by omega) (by omega)
    obtain ⟨o, ho⟩ := gap_forward hk R hout a hak
    obtain ⟨u, hu⟩ := gap_backward hk R hout (a+1) (by omega) (by omega)
    refine ⟨l ++ [({⟨a, by omega⟩}, fun _ => o)], ({⟨a, by omega⟩}, fun _ => u) :: m, ?_, ?_⟩
    · simp only [exec_append, hl, exec]; exact ho
    · simp only [exec]; simpa only [Nat.add_sub_cancel] using (congrArg (fun p => exec (ringNext (n := n) (k := k) R) p m) hu).trans hm

/-- Each robot has an activation loop at an interior position of the hole. -/
lemma gap_service {n k : ℕ} (hk : k < n) (h3 : 3 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool)
    (hout : R 1 1 0 = some true ∨ R 0 1 1 = some false) (i : Fin k) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ ∃ l : List (Finset (Fin k) × (Fin k → Bool)),
      exec (ringNext (n := n) (k := k) R) (gapPos (n := n) a) l = gapPos a ∧ ∃ s ∈ l, i ∈ s.1 := by
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · have ei : i = ⟨0, by omega⟩ := Fin.ext h0
    obtain ⟨o, ho | ho⟩ := left_end hk (by omega) R hout
    · have hs : ringNext (n := n) (k := k) R (gapPos (n := n) 1) {i} (fun _ => o) = gapPos 1 := by
        apply singleton_round
        · simpa [ei, gapPos] using ho
        · intro j _; rfl
      exact ⟨1, by omega, by omega, [({i}, fun _ => o)], by simpa [exec] using hs,
        ({i}, fun _ => o), by simp, by simp⟩
    · have hs : ringNext (n := n) (k := k) R (gapPos (n := n) 1) {i} (fun _ => o) = gapPos 0 := by
        apply singleton_round
        · simpa [ei, gapPos] using ho
        · intro j hj
          have hj0 : j.val ≠ 0 := by intro e; apply hj; exact Fin.ext (e.trans h0.symm)
          simp [gapPos, show ¬ j.val < 1 by omega]
      obtain ⟨u, hu⟩ := gap_forward hk R hout 0 (by omega)
      refine ⟨1, by omega, by omega, [({i}, fun _ => o), ({i}, fun _ => u)], ?_, ({i}, fun _ => o), by simp, by simp⟩
      simp only [exec, hs]
      simpa [ei] using hu
  · by_cases ht : i.val = k-1
    · have ei : i = ⟨k-1, by omega⟩ := Fin.ext ht
      obtain ⟨o, ho | ho⟩ := right_end hk (by omega) R hout
      · have hs : ringNext (n := n) (k := k) R (gapPos (n := n) (k-1)) {i} (fun _ => o) = gapPos (k-1) := by
          apply singleton_round
          · simpa [ei, gapPos, show k-1+1=k by omega] using ho
          · intro j _; rfl
        exact ⟨k-1, by omega, by omega, [({i}, fun _ => o)], by simpa [exec] using hs,
          ({i}, fun _ => o), by simp, by simp⟩
      · have hs : ringNext (n := n) (k := k) R (gapPos (n := n) (k-1)) {i} (fun _ => o) = gapPos k := by
          apply singleton_round
          · simpa [ei, gapPos, show k-1<k by omega] using ho
          · intro j hj
            have hjt : j.val ≠ k-1 := by intro e; apply hj; exact Fin.ext (e.trans ht.symm)
            simp [gapPos, show j.val < k-1 by omega, j.isLt]
        obtain ⟨u, hu⟩ := gap_backward hk R hout k (by omega) (by omega)
        refine ⟨k-1, by omega, by omega, [({i}, fun _ => o), ({i}, fun _ => u)], ?_, ({i}, fun _ => o), by simp, by simp⟩
        simp only [exec, hs]
        simpa [ei] using hu
    · obtain ⟨o, ho⟩ := gap_forward hk R hout i.val (by omega)
      obtain ⟨u, hu⟩ := gap_backward hk R hout (i.val+1) (by omega) (by omega)
      refine ⟨i.val, by omega, hi, [({i}, fun _ => o), ({i}, fun _ => u)], ?_, ({i}, fun _ => o), by simp, by simp⟩
      simp only [exec]
      have e : (⟨i.val, by omega⟩ : Fin k) = i := rfl
      rw [e] at ho
      rw [ho]
      simpa using hu

/-- For at least three robots the hole has a nonconstant fair recurrence. -/
lemma out_many {n k : ℕ} (hk : k < n) (h3 : 3 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool)
    (hout : R 1 1 0 = some true ∨ R 0 1 1 = some false) : Defeats n k R := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨o, ho⟩ := gap_forward hk R hout 1 (by omega)
  obtain ⟨_, back, _, hback⟩ := gap_paths hk R hout 2 (by omega) (by omega)
  have hne : ringNext (n := n) (k := k) R (gapPos 1) {⟨1, by omega⟩} (fun _ => o) ≠ gapPos (n := n) (k := k) 1 := by
    rw [ho]
    intro e
    have e' := congrFun e (⟨1, by omega⟩ : Fin k)
    have h12 : ((1 : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by simpa [gapPos] using e'
    have hnat := DenseSwap.natCast_inj_of_lt (n := n) (a := 1) (b := 2) (by omega) (by omega) h12
    omega
  obtain ⟨pos, act, orient, hp0, hstep, hfair, hchange⟩ :=
    exists_fair_run (ringNext (n := n) (k := k) R) (fun p => p = gapPos 1)
      (fun p hp i => by
        subst p
        obtain ⟨a, ha, hak, l, hl, s, hs, his⟩ := gap_service hk h3 R hout i
        obtain ⟨there, home, hthere, hhome⟩ := gap_paths hk R hout a ha hak
        refine ⟨[], ({⟨1, by omega⟩}, fun _ => o), back ++ there ++ l ++ home, ?_, ?_, ?_⟩
        · simp only [List.nil_append, exec, ho, exec_append, hback, hthere, hl, hhome]
        · exact ⟨s, by simp only [List.nil_append, List.mem_cons, List.mem_append]; tauto, his⟩
        · exact hne)
      (gapPos 1) [] rfl
  refine ⟨gapPos 1, gap_inj hk 1, pos, act, orient, hp0, hstep, hfair, ?_⟩
  rintro ⟨_, T, hT⟩
  obtain ⟨t, ht, hnt⟩ := hchange T
  exact hnt (by rw [hT (t+1) (by omega), hT t ht])

/-- Two robots on three nodes: two outward moves translate the block. -/
lemma out_two (R : ℕ → ℕ → ℕ → Option Bool)
    (hout : R 1 1 0 = some true ∨ R 0 1 1 = some false) : Defeats 3 2 R := by
  have : Nonempty (Fin 2) := ⟨0⟩
  obtain ⟨o, ho⟩ := (DenseThree.move_opts R (![0,1] : Fin 2 → ZMod 3) 1 1 1 0
    (by decide) (by decide) (by decide)).2.1 hout
  obtain ⟨u, hu⟩ := (DenseThree.move_opts R (![0,2] : Fin 2 → ZMod 3) 0 1 1 0
    (by decide) (by decide) (by decide)).2.1 hout
  have r1 : ringNext R (![0,1] : Fin 2 → ZMod 3) {1} (fun _ => o) = ![0,2] := by
    apply singleton_round
    · simpa using ho.trans (show (1 : ZMod 3)+1=2 by decide)
    · intro j hj; fin_cases j <;> simp_all
  have r2 : ringNext R (![0,2] : Fin 2 → ZMod 3) {0} (fun _ => u) = ![1,2] := by
    apply singleton_round
    · simpa using hu
    · intro j hj; fin_cases j <;> simp_all
  apply DenseThree.defeats_of_cycle R (![0,1] : Fin 2 → ZMod 3) ![0,1]
    (by decide) [] rfl ({1}, fun _ => o) [({0}, fun _ => u)] 1
  · intro i; fin_cases i <;> simp
  · simp only [exec, r1, r2]
    funext i; fin_cases i <;> decide
  · rw [r1]; decide

/-- **Dense ring, stepping out is possible**: the scheduler defeats the rule. -/
theorem dense_out (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (R : ℕ → ℕ → ℕ → Option Bool)
    (hout : R 1 1 0 = some true ∨ R 0 1 1 = some false) : Defeats n k R := by
  by_cases h3 : 3 ≤ k
  · exact out_many hk h3 R hout
  · have hk2 : k = 2 := by omega
    have hn3 : n = 3 := by omega
    subst k; subst n
    exact out_two R hout

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseOut
