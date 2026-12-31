module

public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTree
public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTreeRun

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: the revealer's state, first and last stage of [Disser2020General] Lemma 4.1 with `L = 1` (subtask of hub task 476)

Integer form of Lemma 4.1 (pp.6-9, Algorithm 1 p.7, Claims 1-3 pp.8-9) with `L = 1` and team `n`,
`r` for `1/α`, `s_i = r^(m-1-i)`, `t_i = i(i+1)/2`, against the canonical run `ptPos`
(`TreeNAgents/ParentTreeRun.lean`).  `RevealStateN … i` is the state at the round `t_i`: a
parent-array tree on `N ≤ n` nodes of height `≤ i` whose size is accounted, and a set `K_i` of
`r^(m-i) = s_{i-1}` nodes of depth `i`, in pairwise different root branches (`ancN par 1`), that
no agent visits before `t_i`.  The stage `i → i + 1` is `revealN_stage`
(`TreeNAgents/RevealStageN.lean`).

* `revealN_base` (stage 0, `T_0`): the root and `r^(m-1)` leaves; `K_1` = the leaves.
* `revealN_final` (stage `m - 1`): take `v ∈ K_{m-1}` and attach `n - N ≥ 1` new leaves below it,
  so exactly `n` nodes and height `m`; `v` stays unvisited before `t_{m-1} = m(m-1)/2`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

/-- The ancestor of `v` at the level `d` (for `d ≤ lvl par v`): `lvl par v - d` parent steps.
`ancN par 1 v` is the root branch of a non-root node `v`. -/
def ancN (par : ℕ → ℕ) (d v : ℕ) : ℕ := par^[lvl par v - d] v

/-- The revealer's state at the round `t_i = i(i+1)/2` ([Disser2020General] Lemma 4.1, `L = 1`,
team `n`). -/
def RevealStateN (u : GraphUniformProgram) (n m r i : ℕ) : Prop :=
  ∃ N : ℕ, ∃ par : ℕ → ℕ, ∃ hpar : ParentOk N par, ∃ hN : 1 ≤ N, ∃ hNn : N ≤ n,
    ∃ K : Finset ℕ,
      K.card = r ^ (m - i) ∧
      (∀ x, x < N → lvl par x ≤ i) ∧
      r * N ≤ r * (1 + ∑ j ∈ Finset.range i, r ^ (m - 1 - j)) + n * ∑ j ∈ Finset.range i, j ∧
      (∀ v ∈ K, v < N ∧ lvl par v = i ∧
        ∀ t, t < i * (i + 1) / 2 → ∀ j,
          (ptPos u n N par hpar hN hNn t j).val ≠ v) ∧
      (∀ v ∈ K, ∀ w ∈ K, ancN par 1 v = ancN par 1 w → v = w)

/-- Helper (hub task 490, niketan).  Status of this file ([Disser2020General] Lemma 4.1, `L = 1`):

| source | Lean name | status |
|---|---|---|
| Algorithm 1 p.7, stage 0 (root and `r^(m-1)` leaves, state at `t_1 = 1`) | `revealN_base` | PROVED |
| Lemma 4.1 Claims 1 and 3 pp.8-9 (last stage: `n - N ≥ 1` leaves below `v`, exactly `n` nodes, height `m`, a node unvisited before `t_{m-1}`; padding to `n` nodes is a PAPER FIX, the paper builds `≤ n` nodes) | `revealN_final` | PROVED |
| size accounting `∑_{j<M} r^(M-j) + 1 ≤ 2 r^M`, `2 ∑_{j<M} j ≤ M²` | `rn_geom`, `rn_tri2`, `rn_size` | PROVED |

The star `rnStar`: every node's parent is the root. -/
def rnStar (_x : ℕ) : ℕ := 0

theorem rnStar_lvl {x : ℕ} (hx : 1 ≤ x) : lvl rnStar x = 1 := by
  rw [lvl_of_lt (par := rnStar) hx (by unfold rnStar; omega)]
  unfold rnStar
  rw [lvl_zero]

/-- Levels of old nodes do not change when the parent array is extended. -/
theorem rn_lvl_ext {N : ℕ} {par par' : ℕ → ℕ} (hpar : ParentOk N par)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x) :
    ∀ x, x < N → lvl par' x = lvl par x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.eq_zero_or_pos x with h0 | hx1
    · subst h0
      rw [lvl_zero, lvl_zero]
    · have hp := hpar x hx1 hx
      have hp' : par' x < x := by
        rw [hagree x hx1 hx]
        exact hp
      rw [lvl_of_lt hx1 hp, lvl_of_lt hx1 hp', hagree x hx1 hx,
        ih (par x) hp (lt_trans hp hx)]

/-- `∑_{j<M} r^(M-j) + 1 ≤ 2 r^M` for `r ≥ 2`. -/
theorem rn_geom (r : ℕ) (hr : 2 ≤ r) :
    ∀ M, ∑ j ∈ Finset.range M, r ^ (M - j) + 1 ≤ 2 * r ^ M := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    have h2 : 2 * r ^ M ≤ r ^ (M + 1) := by
      rw [pow_succ, mul_comm (r ^ M) r]
      exact Nat.mul_le_mul_right _ hr
    omega

/-- `2 ∑_{j<M} j ≤ M²`. -/
theorem rn_tri2 : ∀ M, (∑ j ∈ Finset.range M, j) * 2 ≤ M * M := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, add_mul, mul_add, one_mul, mul_one]
    omega

/-- The size accounting of the last stage: room for at least one new leaf. -/
theorem rn_size {n m r N : ℕ} (hr : 2 ≤ r)
    (hn : r * (2 + 4 * r ^ (m - 1)) + n * m ^ 2 ≤ 2 * r * n)
    (hsize : r * N ≤ r * (1 + ∑ j ∈ Finset.range (m - 1), r ^ (m - 1 - j)) +
        n * ∑ j ∈ Finset.range (m - 1), j) :
    N + 1 ≤ n := by
  have hS1 := rn_geom r hr (m - 1)
  have hS2 : (∑ j ∈ Finset.range (m - 1), j) * 2 ≤ m ^ 2 := by
    calc (∑ j ∈ Finset.range (m - 1), j) * 2 ≤ (m - 1) * (m - 1) := rn_tri2 (m - 1)
      _ ≤ m * m := Nat.mul_le_mul (Nat.sub_le m 1) (Nat.sub_le m 1)
      _ = m ^ 2 := (sq m).symm
  generalize ∑ j ∈ Finset.range (m - 1), r ^ (m - 1 - j) = S1 at hS1 hsize
  generalize ∑ j ∈ Finset.range (m - 1), j = S2 at hS2 hsize
  generalize r ^ (m - 1) = R at hS1 hn
  have a1 : r * (S1 + 1) ≤ r * (2 * R) := Nat.mul_le_mul_left _ hS1
  have a2 : n * (S2 * 2) ≤ n * m ^ 2 := Nat.mul_le_mul_left _ hS2
  have e1 : r * (1 + S1) = r * (S1 + 1) := by rw [Nat.add_comm 1 S1]
  have e2 : n * (S2 * 2) = 2 * (n * S2) := by
    rw [Nat.mul_comm S2 2, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
  have e3 : r * (2 + 4 * R) = 2 * r + 2 * (r * (2 * R)) := by
    rw [Nat.mul_add, show 4 * R = 2 * (2 * R) by omega, ← Nat.mul_assoc r 2,
      Nat.mul_comm r 2, Nat.mul_assoc 2 r]
  have e4 : 2 * r * n = 2 * (r * n) := Nat.mul_assoc 2 r n
  have h3 : r * (N + 1) ≤ r * n := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

/-- The final tree: the old tree, then leaves `N, N + 1, …` below `v`. -/
def rnFinParent (N v : ℕ) (par : ℕ → ℕ) (x : ℕ) : ℕ := if x < N then par x else v

/-- **Stage 0** ([Disser2020General] Algorithm 1 p.7 with `L = 1`): the state at `t_1 = 1`. -/
theorem revealN_base (u : GraphUniformProgram) (n m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hn : 1 + r ^ (m - 1) ≤ n) :
    RevealStateN u n m r 1 := by
  have hR : 1 ≤ r ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hpar : ParentOk (1 + r ^ (m - 1)) rnStar := by
    unfold ParentOk
    intro x hx _
    unfold rnStar
    omega
  have hN1 : 1 ≤ 1 + r ^ (m - 1) := by omega
  unfold RevealStateN
  refine ⟨1 + r ^ (m - 1), rnStar, hpar, hN1, hn, Finset.Icc 1 (r ^ (m - 1)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · intro x _
    rcases Nat.eq_zero_or_pos x with h0 | hx1
    · subst h0
      rw [lvl_zero]
      omega
    · rw [rnStar_lvl hx1]
  · simp only [Finset.sum_range_one, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
    exact le_rfl
  · intro v hv
    rw [Finset.mem_Icc] at hv
    refine ⟨by omega, rnStar_lvl hv.1, ?_⟩
    intro t ht j heq
    have ht0 : t = 0 := by omega
    subst ht0
    rw [ptPos_zero] at heq
    omega
  · intro v hv w hw hvw
    rw [Finset.mem_Icc] at hv hw
    unfold ancN at hvw
    rw [rnStar_lvl hv.1, rnStar_lvl hw.1] at hvw
    simpa using hvw

/-- **The last stage** ([Disser2020General] Lemma 4.1, Claims 1 and 3, `L = 1`): from the state
at `t_{m-1}`, a tree on exactly `n` nodes of height `m` with a node unvisited before `t_{m-1}`. -/
theorem revealN_final (u : GraphUniformProgram) (n m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hn1 : 1 ≤ n) (hn : r * (2 + 4 * r ^ (m - 1)) + n * m ^ 2 ≤ 2 * r * n)
    (hst : RevealStateN u n m r (m - 1)) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < m * (m - 1) / 2 → ∀ i,
        (ptPos u n n par hpar hn1 le_rfl t i).val ≠ v := by
  obtain ⟨N, par, hpar, hN, hNn, K, hK, hlvl, hsize, hKv, -⟩ := hst
  rw [show m - (m - 1) = 1 by omega, pow_one] at hK
  obtain ⟨v, hv⟩ : K.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hvN, hvl, hvis⟩ := hKv v hv
  have hN1 : N + 1 ≤ n := rn_size hr hn hsize
  have hagree : ∀ x, 1 ≤ x → x < N → rnFinParent N v par x = par x := by
    intro x _ hx
    unfold rnFinParent
    rw [ite_eq_left hx]
  have hpar' : ParentOk n (rnFinParent N v par) := by
    unfold ParentOk
    intro x hx1 _
    by_cases hxN : x < N
    · rw [hagree x hx1 hxN]
      exact hpar x hx1 hxN
    · unfold rnFinParent
      rw [ite_eq_right hxN]
      omega
  have hnewlvl : ∀ x, N ≤ x → lvl (rnFinParent N v par) x = m := by
    intro x hx
    have hx1 : 1 ≤ x := by omega
    have hp : rnFinParent N v par x = v := by
      unfold rnFinParent
      rw [ite_eq_right (show ¬ x < N by omega)]
    rw [lvl_of_lt (par := rnFinParent N v par) hx1 (by rw [hp]; omega), hp,
      rn_lvl_ext hpar hagree v hvN, hvl]
    omega
  have hT : m * (m - 1) / 2 = (m - 1) * (m - 1 + 1) / 2 := by
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mul_comm]
  refine ⟨rnFinParent N v par, hpar', ?_, v, by omega, ?_⟩
  · apply le_antisymm
    · apply Finset.sup_le
      intro w _
      show lvl (rnFinParent N v par) w.val ≤ m
      by_cases hw : w.val < N
      · rw [rn_lvl_ext hpar hagree w.val hw]
        have := hlvl w.val hw
        omega
      · exact (hnewlvl w.val (by omega)).le
    · apply Finset.le_sup_of_le (Finset.mem_univ (⟨N, by omega⟩ : Fin n))
      show m ≤ lvl (rnFinParent N v par) N
      exact (hnewlvl N le_rfl).ge
  · intro t ht i heq
    have hext := ptPos_extend u n N n par (rnFinParent N v par) hpar hpar' hN (by omega) le_rfl
      hagree {v}
      (fun x hxN _ _ => by
        rw [Finset.mem_singleton]
        unfold rnFinParent
        rw [ite_eq_right (show ¬ x < N by omega)])
      (m * (m - 1) / 2)
      (fun t ht i => by
        rw [Finset.mem_singleton]
        exact hvis t (by rw [← hT]; exact ht) i)
      t ht.le i
    exact hvis t (by rw [← hT]; exact ht) i (hext.symm.trans heq)

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary
