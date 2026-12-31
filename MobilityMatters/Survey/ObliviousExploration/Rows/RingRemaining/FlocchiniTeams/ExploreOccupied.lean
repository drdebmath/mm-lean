module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.ExploreStarts

@[expose] public section

/-!
# Exploration: every walker's current node holds a robot

Subtask of hub task 2398 (FlocchiniTeams/Explore.lean, [Flocchini2013Ring] Thm 3.3).
[Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.4 pp.17-18 (Exploration phase).

Pure counting.  `applyMoves A (walkerMoves n W steps) x = A x + #in - #out` with `A = applyMoves D
done`: the walker `j` itself brings one move into its current node `x` (`#in ≥ 1`), and the moves
out of `x` are the walkers starting on `x` (`eo_zip_filter_length`), at most `A x` of them by the
sibling stub `ex_starts_le` (hub task 2870, `ExploreStarts.lean`: the walkers start on distinct
robots of the towers-completed configuration).  So the count at `x` is positive, and `cfgOf c =
ringCount c` gives a robot there.

| Item | Lean | Status |
|---|---|---|
| filtering a zip on its first component | `eo_zip_filter_length` | PROVED |
| the current node stepFrom start steps[j] of every walker j is occupied | `ex_walker_occupied` | PROVED (uses `ex_starts_le`, hub task 2870, proved) |

`#print axioms ex_walker_occupied`: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Filtering a zip on its first component keeps as many entries as filtering the first list. -/
theorem eo_zip_filter_length {α β : Type*} (p : α → Bool) :
    ∀ (W : List α) (s : List β), s.length = W.length →
      ((W.zip s).filter fun q => p q.1).length = (W.filter p).length
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: W, b :: s, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zip_cons_cons, List.filter_cons]
    by_cases hp : p a <;> simp [hp, eo_zip_filter_length p W s h]

theorem ex_walker_occupied (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) (c : Fin k → ZMod n)
    (hex : EXFrom n (cfgOf c) D done steps)
    (hsum : (∑ z ∈ Finset.range n, D z) = k)
    (j : ℕ) (hj : j < (walkers n D done).length) :
    ∃ i, (c i).val = stepFrom n ((walkers n D done).getD j (0, 0, true)).1 (steps.getD j 0)
      ((walkers n D done).getD j (0, 0, true)).2.2 := by
  have hex' := hex
  obtain ⟨_, _, _, hlen, _, hsame⟩ := hex'
  have hn : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hxn : stepFrom n ((walkers n D done).getD j (0, 0, true)).1 (steps.getD j 0)
      ((walkers n D done).getD j (0, 0, true)).2.2 < n := by
    unfold stepFrom fw bw; split_ifs <;> exact Nat.mod_lt _ hn
  generalize hx : stepFrom n ((walkers n D done).getD j (0, 0, true)).1 (steps.getD j 0)
      ((walkers n D done).getD j (0, 0, true)).2.2 = x at hxn ⊢
  have hmem : (((walkers n D done).getD j (0, 0, true)).1, x) ∈
      walkerMoves n (walkers n D done) steps := by
    unfold walkerMoves
    apply List.mem_map.2
    refine ⟨((walkers n D done).getD j (0, 0, true), steps.getD j 0), ?_, by rw [← hx]⟩
    have hjs : j < steps.length := hlen ▸ hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjs, Option.getD_some]
    exact List.mem_iff_getElem.2 ⟨j, by simp [hj, hjs], by simp [List.getElem_zip]⟩
  have hin : 0 < ((walkerMoves n (walkers n D done) steps).filter fun q => q.2 == x).length :=
    List.length_pos_of_mem (List.mem_filter.2 ⟨hmem, by simp⟩)
  have hout : ((walkerMoves n (walkers n D done) steps).filter fun q => q.1 == x).length =
      ((walkers n D done).filter fun q => q.1 == x).length := by
    unfold walkerMoves
    rw [List.filter_map, List.length_map]
    exact eo_zip_filter_length (fun q : ℕ × ℕ × Bool => q.1 == x) _ _ hlen
  have hle := ex_starts_le n k hk hkn hc D done steps c hex hsum x hxn
  have hpos : 0 < cfgOf c x := by
    rw [hsame x hxn]
    unfold applyMoves
    rw [hout]
    unfold applyMoves at hle
    omega
  unfold cfgOf ringCount at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨i, by rw [hi]; exact ZMod.val_natCast_of_lt hxn⟩

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
