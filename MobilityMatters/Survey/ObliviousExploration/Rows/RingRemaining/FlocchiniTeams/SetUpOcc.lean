module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules
public import MobilityMatters.Survey.ObliviousExploration.Rows.Shared.Helpers18
public import Mathlib.Data.List.Range
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# the occupied nodes of a configuration: positions, gaps, interdistance

Subtask of hub task 2395 (FlocchiniTeams/SetUpStep.lean). See the brief.
Pure list arithmetic on the Set-Up reading of `Rules.lean` (`occ`, `kk`, `pj`, `gap`, `dmin`, `fw`):
`occ` is strictly increasing (`occ_pairwise`), so an occupied node between two consecutive entries
would sit between their indices (`occ_not_between`); the wrap-around case uses the last and the
first entry. `kk_cfgOf` counts: with at most one robot per node, the number of occupied nodes is
`∑_{x<n} cfgOf c x` (`filter_length_eq_sum`), and that sum is `k` (`sum_cfgOf`, fibres of
`fun j => (c j).val`).

| Item | Lean | Status | `#print axioms` |
|---|---|---|---|
| the robot `j` is on an occupied node `< n` | `pj_occupied` | PROVED | propext, Quot.sound |
| the nodes strictly between robot `j` and the next robot are empty | `between_empty` | PROVED | propext, Classical.choice, Quot.sound |
| two or more robots: every gap is positive | `gap_pos` | PROVED | propext, Classical.choice, Quot.sound |
| the interdistance is at most every gap | `dmin_le_gap` | PROVED | propext, Quot.sound |
| a tower-free placement of `k` robots has `k` occupied nodes | `kk_cfgOf` | PROVED | propext, Classical.choice, Quot.sound |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Membership in the list of occupied nodes. -/
theorem mem_occ (n : ℕ) (g : ℕ → ℕ) (x : ℕ) : x ∈ occ n g ↔ x < n ∧ 0 < g x := by
  simp [occ, List.mem_filter, List.mem_range]

/-- The occupied nodes are strictly increasing. -/
theorem occ_pairwise (n : ℕ) (g : ℕ → ℕ) : (occ n g).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- In the occupied nodes, a smaller entry has a smaller index. -/
theorem occ_idx_lt (n : ℕ) (g : ℕ → ℕ) (m i : ℕ) (hm : m < (occ n g).length)
    (hi : i < (occ n g).length) (h : (occ n g)[m] < (occ n g)[i]) : m < i := by
  have hp := List.pairwise_iff_getElem.mp (occ_pairwise n g)
  by_contra hc
  rcases Nat.lt_or_ge i m with h1 | h1
  · exact absurd (hp i m hi hm h1) (by omega)
  · have : i = m := by omega
    subst this; omega

/-- An occupied node strictly between two entries of the list sits strictly between their
indices. -/
theorem occ_not_between (n : ℕ) (g : ℕ → ℕ) (i : ℕ) (hi : i + 1 < (occ n g).length) (y : ℕ)
    (h1 : (occ n g)[i] < y) (h2 : y < (occ n g)[i + 1]) (hy : y < n) : g y = 0 := by
  by_contra hne
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((mem_occ n g y).mpr ⟨hy, by omega⟩)
  have a := occ_idx_lt n g i m (by omega) hm h1
  have b := occ_idx_lt n g m (i + 1) hm hi h2
  omega

/-- When some node is occupied (`0 < kk n g`), the position `pj n g j` of robot `j` is the entry of the occupied-node list `occ n g` at index `j % kk n g`, so indices wrap around the ring. -/
theorem pj_eq (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (j : ℕ) :
    pj n g j = (occ n g)[j % kk n g]'(Nat.mod_lt _ hk) := by
  have h : j % kk n g < (occ n g).length := Nat.mod_lt _ hk
  unfold pj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- For `0 < K`, the successor of `j` modulo `K` either increments `j % K` (when `j % K + 1 < K`) or wraps to `0` (when `j % K + 1 = K`). -/
theorem succ_mod_cases (K j : ℕ) (hK : 0 < K) :
    (j % K + 1 < K ∧ (j + 1) % K = j % K + 1) ∨ (j % K + 1 = K ∧ (j + 1) % K = 0) := by
  have hlt := Nat.mod_lt j hK
  have e : (j + 1) % K = (j % K + 1) % K := (Nat.mod_add_mod j K 1).symm
  rcases Nat.lt_or_ge (j % K + 1) K with h | h
  · exact Or.inl ⟨h, by rw [e, Nat.mod_eq_of_lt h]⟩
  · have h' : j % K + 1 = K := by omega
    exact Or.inr ⟨h', by rw [e, h', Nat.mod_self]⟩

/-- For `a, b < n`, the clockwise distance `(b + n - a) % n` from `a` to `b` is `b - a` if `a ≤ b` and `b + n - a` otherwise. -/
theorem sub_mod_eq (n a b : ℕ) (ha : a < n) (hb : b < n) :
    (b + n - a) % n = if a ≤ b then b - a else b + n - a := by
  split_ifs with h
  · have : b + n - a = (b - a) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- When some node is occupied, the position of robot `j` is a node below `n` carrying at least one robot (`0 < g`). -/
theorem pj_occupied (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (j : ℕ) :
    pj n g j < n ∧ 0 < g (pj n g j) := by
  rw [pj_eq n g hk j]
  exact (mem_occ n g _).mp (List.getElem_mem _)

/-- Strictly between robot `j` and the next robot (`0 < t < gap n g j`), the node `t` steps forward from `pj n g j` is empty. With fewer than two occupied nodes the gap is `0`, so the hypothesis is impossible; otherwise the claim follows from the strictly increasing order of `occ`, treating the wrap-around case separately. -/
theorem between_empty (n : ℕ) (g : ℕ → ℕ) (j t : ℕ) (ht0 : 0 < t) (ht : t < gap n g j) :
    g (fw n (pj n g j) t) = 0 := by
  rcases Nat.lt_or_ge (kk n g) 2 with hk | hk
  · exfalso
    have hg : gap n g j = 0 := by
      unfold gap
      rcases Nat.lt_or_ge (kk n g) 1 with h0 | h1
      · have : kk n g = 0 := by omega
        have hocc : occ n g = [] := List.length_eq_zero_iff.mp this
        simp [pj, hocc]
      · have : kk n g = 1 := by omega
        have e : ∀ i, pj n g i = pj n g 0 := by
          intro i; simp [pj, this, Nat.mod_one]
        rw [e (j + 1), e j, Nat.add_sub_cancel_left, Nat.mod_self]
    omega
  have hK : 0 < kk n g := by omega
  have hlen : kk n g = (occ n g).length := rfl
  have hpo := pj_occupied n g hK j
  have hpo' := pj_occupied n g hK (j + 1)
  unfold gap at ht
  rw [sub_mod_eq n _ _ hpo.1 hpo'.1] at ht
  unfold fw
  rcases succ_mod_cases (kk n g) j hK with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ea : pj n g j = (occ n g)[j % kk n g]'(by omega) := pj_eq n g hK j
    have eb : pj n g (j + 1) = (occ n g)[j % kk n g + 1]'(by omega) := by
      rw [pj_eq n g hK (j + 1)]; simp only [h2]
    have hab : pj n g j < pj n g (j + 1) := by
      rw [ea, eb]
      exact List.pairwise_iff_getElem.mp (occ_pairwise n g) _ _ _ _ (by omega)
    simp only [hab.le, ↓reduceIte] at ht
    rw [Nat.mod_eq_of_lt (by omega)]
    exact occ_not_between n g (j % kk n g) (by omega) _ (by rw [← ea]; omega)
      (by rw [← eb]; omega) (by omega)
  · have ea : pj n g j = (occ n g)[(occ n g).length - 1]'(by omega) := by
      rw [pj_eq n g hK j]; congr 1; omega
    have eb : pj n g (j + 1) = (occ n g)[0]'(by omega) := by
      rw [pj_eq n g hK (j + 1)]; simp only [h2]
    have hba : pj n g (j + 1) < pj n g j := by
      rw [ea, eb]
      exact List.pairwise_iff_getElem.mp (occ_pairwise n g) _ _ _ _ (by omega)
    simp only [show ¬ pj n g j ≤ pj n g (j + 1) by omega, ↓reduceIte] at ht
    by_contra hne
    have hmem := (mem_occ n g _).mpr ⟨Nat.mod_lt _ (by omega), Nat.pos_of_ne_zero hne⟩
    obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp hmem
    rcases Nat.lt_or_ge (pj n g j + t) n with hs | hs
    · rw [Nat.mod_eq_of_lt hs] at hmeq
      have := occ_idx_lt n g ((occ n g).length - 1) m (by omega) hm (by rw [hmeq, ← ea]; omega)
      omega
    · have e2 : (pj n g j + t) % n = pj n g j + t - n := by
        rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)]
      rw [e2] at hmeq
      have := occ_idx_lt n g m 0 hm (by omega) (by rw [hmeq, ← eb]; omega)
      omega

/-- With at least two occupied nodes (`2 ≤ kk n g`), the positions `pj n g j` and `pj n g (j + 1)` are distinct occupied nodes, so the clockwise distance `gap n g j` from the first to the next is positive. -/
theorem gap_pos (n : ℕ) (g : ℕ → ℕ) (hk : 2 ≤ kk n g) (j : ℕ) : 0 < gap n g j := by
  have hK : 0 < kk n g := by omega
  have hlen : kk n g = (occ n g).length := rfl
  have hpo := pj_occupied n g hK j
  have hpo' := pj_occupied n g hK (j + 1)
  have hne : pj n g j ≠ pj n g (j + 1) := by
    rcases succ_mod_cases (kk n g) j hK with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ea : pj n g j = (occ n g)[j % kk n g]'(by omega) := pj_eq n g hK j
      have eb : pj n g (j + 1) = (occ n g)[j % kk n g + 1]'(by omega) := by
        rw [pj_eq n g hK (j + 1)]; simp only [h2]
      have : pj n g j < pj n g (j + 1) := by
        rw [ea, eb]
        exact List.pairwise_iff_getElem.mp (occ_pairwise n g) _ _ _ _ (by omega)
      omega
    · have ea : pj n g j = (occ n g)[(occ n g).length - 1]'(by omega) := by
        rw [pj_eq n g hK j]; congr 1; omega
      have eb : pj n g (j + 1) = (occ n g)[0]'(by omega) := by
        rw [pj_eq n g hK (j + 1)]; simp only [h2]
      have : pj n g (j + 1) < pj n g j := by
        rw [ea, eb]
        exact List.pairwise_iff_getElem.mp (occ_pairwise n g) _ _ _ _ (by omega)
      omega
  unfold gap
  rw [sub_mod_eq n _ _ hpo.1 hpo'.1]
  split_ifs <;> omega

/-- Folding `min` over `l` starting from `n` gives a value at most every member `x` of `l`: each `min` step can only lower the accumulator, and the step at `x` makes it at most `x`. -/
theorem foldr_min_le (n : ℕ) (l : List ℕ) (x : ℕ) (hx : x ∈ l) : l.foldr min n ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih h)

/-- The gap `gap n g j` depends on `j` only through `j % kk n g`: reducing `j` modulo `kk n g` leaves both `pj n g j` and `pj n g (j + 1)` unchanged, so the gap is unchanged. -/
theorem gap_mod (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : gap n g (j % kk n g) = gap n g j := by
  have e1 : pj n g (j % kk n g) = pj n g j := by simp [pj]
  have e2 : pj n g (j % kk n g + 1) = pj n g (j + 1) := by
    unfold pj
    congr 1
    rw [Nat.add_mod (j % kk n g), Nat.mod_mod, ← Nat.add_mod]
  unfold gap
  rw [e1, e2]

/-- Under `0 < kk n g`, the index `j % kk n g` lies in `List.range (kk n g)`, so `gap n g j` (which equals `gap n g (j % kk n g)`) is one of the values folded into the interdistance `dmin n g`, and `dmin n g` is at most it. -/
theorem dmin_le_gap (n : ℕ) (g : ℕ → ℕ) (hk : 0 < kk n g) (j : ℕ) : dmin n g ≤ gap n g j := by
  rw [← gap_mod]
  exact foldr_min_le n _ _
    (List.mem_map.mpr ⟨j % kk n g, List.mem_range.mpr (Nat.mod_lt _ hk), rfl⟩)

/-- When every node `x < m` carries at most one robot (`g x ≤ 1`), the length of the filtered `List.range m` counts exactly the nodes with `0 < g x`, and each such node contributes `g x = 1` to the sum, so the length equals `∑ x ∈ Finset.range m, g x`. -/
theorem filter_length_eq_sum (g : ℕ → ℕ) (m : ℕ) (h : ∀ x < m, g x ≤ 1) :
    ((List.range m).filter fun x => decide (0 < g x)).length = ∑ x ∈ Finset.range m, g x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ,
      ih (fun x hx => h x (by omega))]
    have := h m (by omega)
    rcases Nat.lt_or_ge 0 (g m) with h0 | h0
    · simp [h0]; omega
    · have : g m = 0 := by omega
      simp [this]

/-- For `0 < n`, every robot `j : Fin k` lies on a node `(c j).val < n`, so summing the robot counts `cfgOf c x` over all nodes `x < n` counts each of the `k` robots exactly once, giving `k`. -/
theorem sum_cfgOf (n k : ℕ) (hn : 0 < n) (c : Fin k → ZMod n) :
    ∑ x ∈ Finset.range n, cfgOf c x = k := by
  have : NeZero n := ⟨by omega⟩
  have h := Finset.card_eq_sum_card_fiberwise (f := fun j => (c j).val) (s := Finset.univ)
    (t := Finset.range n) (fun j _ => by simpa using ZMod.val_lt (c j))
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x < n := Finset.mem_range.mp hx
  unfold cfgOf ringCount
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro e; rw [e, ZMod.val_natCast_of_lt hx']
  · intro e; rw [← ZMod.natCast_zmod_val (c j), e]

/-- For a placement `c` with `0 < n` and at most one robot per node (`cfgOf c x ≤ 1` for `x < n`), the number of occupied nodes `kk n (cfgOf c)` is the filtered-range length of `range n`, which equals the sum of `cfgOf c` over those nodes, and that sum is `k`. -/
theorem kk_cfgOf (n k : ℕ) (hn : 0 < n) (c : Fin k → ZMod n) (hfree : ∀ x < n, cfgOf c x ≤ 1) :
    kk n (cfgOf c) = k := by
  exact (filter_length_eq_sum _ n hfree).trans (sum_cfgOf n k hn c)

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
