module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.TowersTargets

@[expose] public section

/-!
# Tower-Creation: one round of remaining moves keeps the uncompleted-towers form

Subtask of hub task 2397 (FlocchiniTeams/Towers.lean, [Flocchini2013Ring] Thm 3.2), hub task 2486.
[Flocchini2013Ring] Algorithmica 65(3) 2013, Sec. 3.3 pp.15-16 (Tower-Creation).

Pure counting about `applyMoves`, `ringCount` and `tcPlayers`.  `tc_round`: the new selection is a
sublist of `tcPlayers n D` that is a permutation of `done ++ N`, `N` the moves of the robots that
moved (`List.Nodup.subperm`).  Its sources are `Nodup` because a remaining source carries exactly one
robot: `D x ≤ 1` (`IsFinal`), no move of `done` leaves it, and no target of a Tower-Creation move is a
source (`tc_target_ne_source`, subtask #2866, `TowersTargets.lean`, which needs the block structure
of a no-towers-final configuration).  The node counts then follow from one-round robot counting
(`tcr_count`) and the facts that every source is a robot of `D` and every target a node
(`tcr_players`).  `tc_source_occupied` needs only `tcr_players`.  The total of `D` is `k`
(`tcr_sum`), as `tc_target_ne_source` requires.

| Item | Lean | Status |
|---|---|---|
| sources of Tower-Creation pairs are robots of `D`, targets are nodes | `tcr_players` | PROVED |
| the total of `D` is the number of robots | `tcr_sum` | PROVED |
| one-round robot counting | `tcr_count` | PROVED |
| a round of remaining Tower-Creation moves gives `D` after a larger selection | `tc_round` | PROVED (uses `tc_target_ne_source`, #2866) |
| every remaining Tower-Creation player is a robot | `tc_source_occupied` | PROVED |

`#print axioms` (`tc_round`, `tc_source_occupied`): `propext`,
`Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Membership in the occupied-node list: `x ∈ occ n g` iff `x` is a node (`x < n`) with `g x > 0`. Used in this file by `tcr_pj_lt`, `tc_source_occupied`. -/
theorem tcr_mem_occ (n : ℕ) (g : ℕ → ℕ) (x : ℕ) : x ∈ occ n g ↔ x < n ∧ 0 < g x := by
  simp [occ, List.mem_filter, List.mem_range]

/-- If some node is occupied (`0 < kk n g`), the cyclic selection `pj n g j` is an occupied node, because it is the entry of `occ n g` at index `j % kk n g`. Used by `tcr_pj_lt`. -/
theorem tcr_pj_mem (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (h : 0 < kk n g) : pj n g j ∈ occ n g := by
  unfold pj
  have hl : j % kk n g < (occ n g).length := Nat.mod_lt _ h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  exact List.getElem_mem hl

/-- For `0 < n`, `pj n g j` is a node (`< n`) for every `j`: an occupied node when `kk n g > 0` (`tcr_pj_mem`, `tcr_mem_occ`), otherwise the default `0`. -/
theorem tcr_pj_lt (n : ℕ) (g : ℕ → ℕ) (j : ℕ) (hn : 0 < n) : pj n g j < n := by
  by_cases h : 0 < kk n g
  · exact ((tcr_mem_occ n g _).1 (tcr_pj_mem n g j h)).1
  · unfold pj
    have h0 : (occ n g).length = 0 := by unfold kk at h; omega
    rw [List.length_eq_zero_iff] at h0
    simp [h0, hn]

/-- Every Tower-Creation pair: its source is a robot of `g`, its target a node (`exc_players`). -/
theorem tcr_players (n : ℕ) (g : ℕ → ℕ) (hn : 0 < n) (p : ℕ × ℕ) (hp : p ∈ tcPlayers n g) :
    p.1 ∈ occ n g ∧ p.2 < n :=
  exc_players n g hn p hp

theorem tcr_val_eq (n : ℕ) [NeZero n] (z : ZMod n) (x : ℕ) (hx : x < n) :
    z.val = x ↔ z = (x : ZMod n) := by
  constructor
  · rintro rfl; exact (ZMod.natCast_zmod_val z).symm
  · rintro rfl; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]

/-- Robots as a list count. -/
theorem tcr_card_list {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ((List.finRange k).filter fun i => decide (P i)).length := by
  rw [Fin.univ_def]; rfl

/-- At most one move of `done` leaves `z`, and only from a robot of `D` (`exc_src_le`). -/
theorem tcr_src_le (n : ℕ) (hn : 0 < n) (D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hsel : Selection n D done) (z : ℕ) :
    (done.filter fun q => q.1 == z).length ≤ D z :=
  exc_src_le n hn D done hsel z

/-- The total of `D` is the number of robots (`exc_sum`). -/
theorem tcr_sum (n k : ℕ) [NeZero n] (D : ℕ → ℕ) (done : List (ℕ × ℕ))
    (hsel : Selection n D done) (c : Fin k → ZMod n)
    (hcfg : SameOn n (cfgOf c) (applyMoves D done)) :
    ∑ z ∈ Finset.range n, D z = k :=
  exc_sum n k (Nat.pos_of_ne_zero (NeZero.ne n)) D done hsel c hcfg

/-- Robot counting for one round: stayers keep their node, movers leave one node for another. -/
theorem tcr_count {n k : ℕ} (c c' : Fin k → ZMod n) (X : ZMod n) (l : List (Fin k)) :
    (l.countP fun j => decide (c' j = X)) + (l.countP fun j => decide (c' j ≠ c j ∧ c j = X)) =
      (l.countP fun j => decide (c j = X)) + (l.countP fun j => decide (c' j ≠ c j ∧ c' j = X)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons]
    generalize l.countP (fun j => decide (c' j = X)) = A at ih ⊢
    generalize l.countP (fun j => decide (c' j ≠ c j ∧ c j = X)) = B at ih ⊢
    generalize l.countP (fun j => decide (c j = X)) = C at ih ⊢
    generalize l.countP (fun j => decide (c' j ≠ c j ∧ c' j = X)) = E at ih ⊢
    by_cases h1 : c' j = X <;> by_cases h2 : c j = X <;> by_cases h3 : c' j = c j <;>
      simp [h1, h2, h3, eq_comm (a := X)] <;> omega

theorem tc_round (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hD : IsFinal n D) (done : List (ℕ × ℕ)) (hsel : Selection n D done)
    (c c' : Fin k → ZMod n) (hcfg : SameOn n (cfgOf c) (applyMoves D done))
    (hmv : ∀ i, c' i = c i ∨ ((c i).val, (c' i).val) ∈ tcRest n D done) :
    ∃ done', Selection n D done' ∧ SameOn n (cfgOf c') (applyMoves D done') ∧
      (∀ z, z ∈ done.map Prod.fst → z ∈ done'.map Prod.fst) ∧
      ∀ i, c' i ≠ c i → (c i).val ∈ done'.map Prod.fst := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hn : 0 < n := by omega
  have hsum := tcr_sum n k D done hsel c hcfg
  -- a remaining source carries exactly one robot
  have hone : ∀ i j, ((c i).val, (c' i).val) ∈ tcRest n D done → c j = c i → j = i := by
    intro i j hi hji
    have hxn : (c i).val < n := ZMod.val_lt _
    have hT : (done.filter fun q => q.2 == (c i).val) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq hqx
      have hq2 : q.2 = (c i).val := by simpa using hqx
      exact tc_target_ne_source n k hk hkn hc D hsum hD _ q (List.mem_filter.1 hi).1
        (hsel.1.subset hq) hq2
    have hc1 : cfgOf c (c i).val ≤ 1 := by
      rw [hcfg _ hxn]; unfold applyMoves; rw [hT]; have := hD.1 _ hxn; simp; omega
    unfold cfgOf ringCount at hc1
    rw [ZMod.natCast_zmod_val] at hc1
    exact Finset.card_le_one.1 hc1 j (by simp [hji]) i (by simp)
  let moved := (List.finRange k).filter fun i => decide (c' i ≠ c i)
  let N := moved.map fun i => ((c i).val, (c' i).val)
  have hN : ∀ q ∈ N, q ∈ tcRest n D done := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    have : c' i ≠ c i := by simpa [moved] using hi
    exact (hmv i).resolve_left this
  have hNfst : (N.map Prod.fst).Nodup := by
    rw [List.map_map]
    refine List.Nodup.map_on ?_ ((List.nodup_finRange k).filter _)
    intro i hi j _ hij
    have hi' : c' i ≠ c i := by simpa [moved] using hi
    have hrest := (hmv i).resolve_left hi'
    simp only [Function.comp] at hij
    exact (hone i j hrest (ZMod.val_injective n hij).symm).symm
  have hdisj : ∀ q ∈ N, q.1 ∉ done.map Prod.fst := by
    intro q hq hm
    have := (List.mem_filter.1 (hN q hq)).2
    simp [hm] at this
  have hLfst : ((done ++ N).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hsel.2, hNfst, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    exact hdisj q hq ha
  have hLsub : done ++ N ⊆ tcPlayers n D := by
    intro q hq
    rcases List.mem_append.1 hq with h | h
    · exact hsel.1.subset h
    · exact (List.mem_filter.1 (hN q h)).1
  obtain ⟨done', hperm, hsub⟩ := (List.Nodup.of_map Prod.fst hLfst).subperm hLsub
  have hpf := hperm.map Prod.fst
  refine ⟨done', ⟨hsub, hpf.nodup_iff.2 hLfst⟩, ?_, ?_, ?_⟩
  · intro x hx
    have hlen : ∀ P : ℕ × ℕ → Bool,
        (done'.filter P).length = (done.filter P).length + (N.filter P).length := by
      intro P; rw [(hperm.filter P).length_eq, List.filter_append, List.length_append]
    have hsrc := tcr_src_le n hn D done hsel x
    have hc0 := hcfg x hx
    unfold applyMoves at hc0 ⊢
    rw [hlen, hlen]
    have hNt : (N.filter fun q => q.2 == x).length = ((List.finRange k).filter fun j =>
        decide (c' j ≠ c j ∧ c' j = (x : ZMod n))).length := by
      simp only [N, moved, List.filter_map, List.length_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro j _
      have hb : ((c' j).val == x) = decide (c' j = (x : ZMod n)) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact tcr_val_eq n _ x hx
      simp only [Function.comp]
      rw [hb, Bool.decide_and, Bool.and_comm]
    have hNs : (N.filter fun q => q.1 == x).length = ((List.finRange k).filter fun j =>
        decide (c' j ≠ c j ∧ c j = (x : ZMod n))).length := by
      simp only [N, moved, List.filter_map, List.length_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro j _
      have hb : ((c j).val == x) = decide (c j = (x : ZMod n)) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact tcr_val_eq n _ x hx
      simp only [Function.comp]
      rw [hb, Bool.decide_and, Bool.and_comm]
    have hcl : ∀ (d : Fin k → ZMod n), cfgOf d x =
        ((List.finRange k).filter fun j => decide (d j = (x : ZMod n))).length := by
      intro d; unfold cfgOf ringCount; exact tcr_card_list _
    have hcount := tcr_count c c' (x : ZMod n) (List.finRange k)
    simp only [List.countP_eq_length_filter] at hcount
    rw [← hNt, ← hNs, ← hcl, ← hcl] at hcount
    omega
  · intro z hz
    have : z ∈ (done ++ N).map Prod.fst := by
      rw [List.map_append]; exact List.mem_append_left _ hz
    exact hpf.mem_iff.2 this
  · intro i hi
    have : (c i).val ∈ (done ++ N).map Prod.fst := by
      rw [List.map_append]; apply List.mem_append_right
      exact List.mem_map.2 ⟨((c i).val, (c' i).val), List.mem_map.2 ⟨i, by simp [moved, hi], rfl⟩, rfl⟩
    exact hpf.mem_iff.2 this

theorem tc_source_occupied (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (hc : Nat.Coprime n k)
    (D : ℕ → ℕ) (hD : IsFinal n D) (done : List (ℕ × ℕ)) (hsel : Selection n D done)
    (c : Fin k → ZMod n) (hcfg : SameOn n (cfgOf c) (applyMoves D done)) (x y : ℕ)
    (hxy : (x, y) ∈ tcRest n D done) : ∃ i, (c i).val = x := by
  clear hc hD hsel
  have : NeZero n := ⟨by omega⟩
  have hn : 0 < n := by omega
  unfold tcRest at hxy
  rw [List.mem_filter] at hxy
  obtain ⟨hxn, hDx⟩ := (tcr_mem_occ n D x).1 (tcr_players n D hn _ hxy.1).1
  have hS : (done.filter fun q => q.1 == x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq hqx
    have : q.1 = x := by simpa using hqx
    have hm : x ∈ done.map Prod.fst := List.mem_map.2 ⟨q, hq, this⟩
    simp [hm] at hxy
  have h1 : 1 ≤ cfgOf c x := by
    rw [hcfg x hxn]; unfold applyMoves; rw [hS]; simp; omega
  unfold cfgOf ringCount at h1
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h1
  rw [Finset.mem_filter] at hi
  exact ⟨i, (tcr_val_eq n (c i) x hxn).2 hi.2⟩

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
