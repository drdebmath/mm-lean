module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreStarts
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreSingle

@[expose] public section

/-!
# Exploration: a round of walker steps keeps the towers-completed reading with more steps

Subtask of hub task 2398 (FlocchiniTeams/Explore.lean, [Flocchini2013Ring] Thm 3.3), hub task 2496.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.4 pp.17-18 (Exploration phase).

Pure counting about `applyMoves`, `walkerMoves` and `ringCount`.  Two structural facts of the
towers-completed configuration are subtasks: `ex_starts_le` (#2870, `ExploreStarts.lean`: at
most `applyMoves D done x` walkers start on `x`, so the truncated subtraction in `applyMoves` is
exact) and `ex_walker_single` (#2871, `ExploreSingle.lean`: the node of an unfinished walker holds
at most one robot).  From them: the robot on the node of an unfinished walker is unique
(`hone`), no other walker stands there (`hdist`), so every moving robot is exactly one unfinished
walker making one step, and moving robots and advanced walkers are in bijection
(`Finset.card_bij`).  `steps'[j] = steps[j] + 1` for the walkers whose robot moved; the node
counts follow from one-round robot counting and the same counting over walker indices
(`er_apply`: `applyMoves A (walkerMoves n W s) x = A x + #{j | cur j = x} - #{j | start j = x}`).

| Item | Lean | Status |
|---|---|---|
| list filters as index counts; walker moves by index; the configuration by walkers | `er_filter_card`, `er_wm_getD`, `er_apply` | PROVED |
| a walker player pair names an unfinished walker | `er_mem_wp` | PROVED |
| a round in which robots move only along walker players is read through (D, done, steps') with each step count up by at most one | `ex_round` | PROVED (uses `ex_starts_le` #2870 and `ex_walker_single` #2871, both proved) |

`#print axioms ex_round`: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The current node of walker `j` after `s`. -/
def erCur (n : ℕ) (W : List (ℕ × ℕ × Bool)) (s : List ℕ) (j : ℕ) : ℕ :=
  stepFrom n (W.getD j (0, 0, true)).1 (s.getD j 0) (W.getD j (0, 0, true)).2.2

/-- A list filter length as a count of indices. -/
theorem er_filter_card {α : Type*} (d : α) (p : α → Bool) :
    ∀ L : List α, (L.filter p).length =
      ((Finset.range L.length).filter fun j => p (L.getD j d) = true).card
  | [] => by simp
  | a :: L => by
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← Finset.card_filter, ← er_filter_card d p L, List.filter_cons]
    by_cases h : p a <;> simp [h]

/-- Old name of `stepFrom_lt`, for files outside the scope of hub task 4638. -/
alias er_stepFrom_lt := stepFrom_lt

/-- For `x < n`, the canonical representative `z.val` of `z : ZMod n` equals `x` iff `z = (x : ZMod n)`. Needs `NeZero n` for `ZMod.val`; the direction `←` uses `x < n` (`ZMod.val_natCast_of_lt`). Used only by `er_cfg`. -/
theorem er_val_iff (n : ℕ) [NeZero n] (z : ZMod n) (x : ℕ) (hx : x < n) :
    z.val = x ↔ z = (x : ZMod n) := by
  constructor
  · rintro rfl; exact (ZMod.natCast_zmod_val z).symm
  · rintro rfl; exact ZMod.val_natCast_of_lt hx

/-- The node count `cfgOf d x` of a robot placement `d : Fin k → ZMod n` at a node `x < n` is the number of robots `i` with `(d i).val = x`; it rewrites `ringCount` through `er_val_iff`. Used in `ex_round` for `hone` (at most one robot gives `i = i'`) and for the robot counting `hR` of the new placement `c'`. -/
theorem er_cfg (n k : ℕ) [NeZero n] (d : Fin k → ZMod n) (x : ℕ) (hx : x < n) :
    cfgOf d x = (Finset.univ.filter fun i => (d i).val = x).card := by
  unfold cfgOf ringCount
  congr 1
  apply Finset.filter_congr
  intro i _
  exact (er_val_iff n (d i) x hx).symm

/-- `walkerMoves n W s` has one move per walker when the step list `s` has the length of the walker list `W` (`hs`), because it zips `W` with `s`. Used in `er_apply` to turn `er_filter_card` into a count over `Finset.range W.length`. -/
theorem er_wm_length (n : ℕ) (W : List (ℕ × ℕ × Bool)) (s : List ℕ) (hs : s.length = W.length) :
    (walkerMoves n W s).length = W.length := by
  simp [walkerMoves, hs]

/-- For `j < W.length` and `s.length = W.length`, move `j` of `walkerMoves n W s` is (start node of walker `j`, `erCur n W s j`). This reads the list of moves by walker index. Used in `er_apply` to identify the counts of arrival and departure nodes. -/
theorem er_wm_getD (n : ℕ) (W : List (ℕ × ℕ × Bool)) (s : List ℕ) (hs : s.length = W.length)
    (j : ℕ) (hj : j < W.length) :
    (walkerMoves n W s).getD j (0, 0) = ((W.getD j (0, 0, true)).1, erCur n W s j) := by
  have hjs : j < s.length := hs ▸ hj
  have hz : j < (W.zip s).length := by simp [hj, hjs]
  have hm : j < (walkerMoves n W s).length := by simpa [walkerMoves] using hz
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  simp [walkerMoves, erCur, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hjs, List.getElem_zip]

/-- The configuration after the walker moves, counted by walkers. -/
theorem er_apply (n : ℕ) (A : ℕ → ℕ) (W : List (ℕ × ℕ × Bool)) (s : List ℕ)
    (hs : s.length = W.length) (x : ℕ) :
    applyMoves A (walkerMoves n W s) x =
      A x + ((Finset.range W.length).filter fun j => erCur n W s j = x).card -
        ((Finset.range W.length).filter fun j => (W.getD j (0, 0, true)).1 = x).card := by
  unfold applyMoves
  rw [er_filter_card (0, 0) _ (walkerMoves n W s), er_filter_card (0, 0) _ (walkerMoves n W s),
    er_wm_length n W s hs]
  congr 2
  · congr 1
    apply Finset.filter_congr
    intro j hj
    rw [er_wm_getD n W s hs j (Finset.mem_range.1 hj)]
    simp
  · apply Finset.filter_congr
    intro j hj
    rw [er_wm_getD n W s hs j (Finset.mem_range.1 hj)]
    simp

theorem er_mem_wp (n : ℕ) (W : List (ℕ × ℕ × Bool)) (s : List ℕ) (hs : s.length = W.length)
    (x y : ℕ) (h : (x, y) ∈ walkerPlayers n W s) :
    ∃ j < W.length, s.getD j 0 < (W.getD j (0, 0, true)).2.1 ∧ erCur n W s j = x ∧
      stepFrom n (W.getD j (0, 0, true)).1 (s.getD j 0 + 1) (W.getD j (0, 0, true)).2.2 = y := by
  unfold walkerPlayers at h
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h
  obtain ⟨hqz, hql⟩ := List.mem_filter.1 hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqz
  have hjW : j < W.length := by simp at hj; omega
  have hjs : j < s.length := by simp at hj; omega
  refine ⟨j, hjW, ?_⟩
  simp only [List.getElem_zip, decide_eq_true_eq, Prod.mk.injEq] at hql hqe
  simp only [erCur, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjW,
    List.getElem?_eq_getElem hjs, Option.getD_some]
  exact ⟨hql, hqe.1, hqe.2⟩

theorem ex_round (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (c c' : Fin k → ZMod n)
    (hex : EXFrom n (cfgOf c) D done steps)
    (hsum : (∑ z ∈ Finset.range n, D z) = k)
    (hmv : ∀ i, c' i = c i ∨ ((c i).val, (c' i).val) ∈ walkerPlayers n (walkers n D done) steps) :
    ∃ steps', EXFrom n (cfgOf c') D done steps' ∧
      (∀ j, steps.getD j 0 ≤ steps'.getD j 0 ∧ steps'.getD j 0 ≤ steps.getD j 0 + 1) ∧
      ∀ i, c' i ≠ c i → ∃ j, steps.getD j 0 < steps'.getD j 0 := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨hD, hsel, hrest, hlen, hbd, hcfg⟩ := id hex
  set W := walkers n D done with hW
  set m := W.length with hm
  set A := applyMoves D done with hA
  set s := steps with hs
  -- abbreviations
  let st : ℕ → ℕ := fun j => (W.getD j (0, 0, true)).1
  let len : ℕ → ℕ := fun j => (W.getD j (0, 0, true)).2.1
  let cur1 : ℕ → ℕ := fun j => stepFrom n (st j) (s.getD j 0 + 1) (W.getD j (0, 0, true)).2.2
  let S : ℕ → ℕ := fun x => ((Finset.range m).filter fun j => st j = x).card
  let Cnt : List ℕ → ℕ → ℕ := fun t x => ((Finset.range m).filter fun j => erCur n W t j = x).card
  have hS : ∀ x < n, S x ≤ A x := by
    intro x hx
    have h := ex_starts_le n k hk hkn hc D done steps c hex hsum x hx
    rw [er_filter_card (0, 0, true) _ W] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
  have hG : ∀ x < n, cfgOf c x + S x = A x + Cnt s x := by
    intro x hx
    have h1 := hcfg x hx
    rw [er_apply n A W s hlen x, ← hm] at h1
    have := hS x hx
    simp only [S, Cnt, st] at this ⊢
    omega
  -- an unfinished walker's node holds one robot
  have hone : ∀ j < m, s.getD j 0 < len j → ∀ i i', (c i).val = erCur n W s j →
      (c i').val = erCur n W s j → i = i' := by
    intro j hj hlt i i' hi hi'
    have h1 := ex_walker_single n k hk hkn hc D done steps c hex hsum j hj hlt
    change cfgOf c (erCur n W s j) ≤ 1 at h1
    have hx : erCur n W s j < n := stepFrom_lt _ _ _ _ hn
    rw [er_cfg n k c _ hx] at h1
    exact Finset.card_le_one.1 h1 i (by simp [hi]) i' (by simp [hi'])
  -- distinct walkers are on distinct nodes when one is unfinished
  have hdist : ∀ j < m, s.getD j 0 < len j → ∀ j' < m, erCur n W s j' = erCur n W s j →
      j' = j := by
    intro j hj hlt j' hj' heq
    by_contra hne
    have hx : erCur n W s j < n := stepFrom_lt _ _ _ _ hn
    have h1 := ex_walker_single n k hk hkn hc D done steps c hex hsum j hj hlt
    change cfgOf c (erCur n W s j) ≤ 1 at h1
    have h2 := hG _ hx
    have h3 := hS _ hx
    have h4 : 1 < Cnt s (erCur n W s j) :=
      Finset.one_lt_card.2 ⟨j, by simp [Finset.mem_filter, hj], j', by simp [hj', heq], fun h => hne h.symm⟩
    omega
  -- every moving robot is the robot of an unfinished walker
  have hpair : ∀ i, c' i ≠ c i → ∃ j < m, s.getD j 0 < len j ∧ erCur n W s j = (c i).val ∧
      cur1 j = (c' i).val := fun i hi =>
    er_mem_wp n W s hlen _ _ ((hmv i).resolve_left hi)
  let bumped : ℕ → Prop := fun j => s.getD j 0 < len j ∧ ∃ i, c' i ≠ c i ∧ (c i).val = erCur n W s j
  let s' : List ℕ := (List.range m).map fun j => s.getD j 0 + if bumped j then 1 else 0
  have hs'len : s'.length = m := by simp [s']
  have hs'get : ∀ j, s'.getD j 0 = if j < m then s.getD j 0 + (if bumped j then 1 else 0) else 0 := by
    intro j
    by_cases hj : j < m
    · simp [s', hj, List.getD_eq_getElem?_getD]
    · simp [s', hj, List.getD_eq_getElem?_getD]
  have hsz : ∀ j, ¬ j < m → s.getD j 0 = 0 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  have hcur' : ∀ j < m, erCur n W s' j = if bumped j then cur1 j else erCur n W s j := by
    intro j hj
    simp only [erCur, cur1, st, hs'get j, hj, ite_true]
    split_ifs <;> simp
  -- the bijection between moving robots and bumped walkers
  have hbij : ∀ P : ℕ → ℕ → Prop,
      (Finset.univ.filter fun i => c' i ≠ c i ∧ P (c i).val (c' i).val).card =
        ((Finset.range m).filter fun j => bumped j ∧ P (erCur n W s j) (cur1 j)).card := by
    intro P
    refine Finset.card_bij (fun i hi => Classical.choose (hpair i (Finset.mem_filter.1 hi).2.1))
      ?_ ?_ ?_
    · intro i hi
      have hmi := (Finset.mem_filter.1 hi).2
      obtain ⟨hjm, hlt, he, he1⟩ := Classical.choose_spec (hpair i hmi.1)
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hjm, ⟨hlt, i, hmi.1, he.symm⟩, ?_⟩
      rw [he, he1]; exact hmi.2
    · intro i₁ hi₁ i₂ hi₂ heq
      have hm1 := (Finset.mem_filter.1 hi₁).2.1
      have hm2 := (Finset.mem_filter.1 hi₂).2.1
      obtain ⟨hjm, hlt, he, -⟩ := Classical.choose_spec (hpair i₁ hm1)
      obtain ⟨-, -, he', -⟩ := Classical.choose_spec (hpair i₂ hm2)
      rw [← heq] at he'
      exact hone _ hjm hlt i₁ i₂ he.symm he'.symm
    · intro j hj
      obtain ⟨hjm, ⟨hlt, i, hmi, hci⟩, hP⟩ := Finset.mem_filter.1 hj
      have hjm' := Finset.mem_range.1 hjm
      obtain ⟨hj'm, -, he', he1'⟩ := Classical.choose_spec (hpair i hmi)
      have hjj : Classical.choose (hpair i hmi) = j :=
        hdist j hjm' hlt _ hj'm (he'.trans hci)
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmi, ?_⟩, hjj⟩
      rw [← hci, ← hjj, he1'] at hP; exact hP
  refine ⟨s', ⟨hD, hsel, hrest, hs'len, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    rw [hs'get j]
    split_ifs with hj hb
    · exact hb.1
    · exact hbd j
    · exact Nat.zero_le _
  · intro x hx
    rw [er_apply n A W s' hs'len x, ← hm]
    -- robot counting
    have hR : cfgOf c' x + (Finset.univ.filter fun i => c' i ≠ c i ∧ (c i).val = x).card =
        cfgOf c x + (Finset.univ.filter fun i => c' i ≠ c i ∧ (c' i).val = x).card := by
      rw [er_cfg n k c' x hx, er_cfg n k c x hx]
      simp only [Finset.card_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h1 : c' i = c i
      · simp [h1]
      · simp [h1]; split_ifs <;> omega
    -- walker counting
    have hWc : Cnt s' x + ((Finset.range m).filter fun j => bumped j ∧ erCur n W s j = x).card =
        Cnt s x + ((Finset.range m).filter fun j => bumped j ∧ cur1 j = x).card := by
      simp only [Cnt, Finset.card_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcur' j (Finset.mem_range.1 hj)]
      by_cases hb : bumped j <;> simp only [hb, ite_true, ite_false, true_and, false_and] <;>
        split_ifs <;> omega
    have e1 : (Finset.univ.filter fun i => c' i ≠ c i ∧ (c i).val = x).card =
        ((Finset.range m).filter fun j => bumped j ∧ erCur n W s j = x).card := by
      convert hbij (fun a _ => a = x)
    have e2 : (Finset.univ.filter fun i => c' i ≠ c i ∧ (c' i).val = x).card =
        ((Finset.range m).filter fun j => bumped j ∧ cur1 j = x).card := by
      convert hbij (fun _ b => b = x)
    have h0 := hG x hx
    have h3 := hS x hx
    have key : cfgOf c' x = A x + Cnt s' x - S x := by omega
    exact key
  · intro j
    rw [hs'get j]
    split_ifs with hj hb
    · omega
    · omega
    · rw [hsz j hj]; omega
  · intro i hi
    obtain ⟨hjm, hlt, he, -⟩ := Classical.choose_spec (hpair i hi)
    refine ⟨Classical.choose (hpair i hi), ?_⟩
    have hb : bumped (Classical.choose (hpair i hi)) := ⟨hlt, i, hi, he.symm⟩
    rw [hs'get]
    simp only [hjm, hb, ite_true]
    omega

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
