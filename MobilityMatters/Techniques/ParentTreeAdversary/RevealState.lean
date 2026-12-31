module

public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTreeK

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: the revealer's state, first and last stage of [Disser2020General] Lemma 4.1 (subtask of hub task 481)

Integer form of Lemma 4.1 (pp.6-9, Algorithm 1 p.7, Claims 1-3 pp.8-9), team `k`, path length
`L ≥ 1`, `r` for `1/α`, `s_i = r^(m-1-i)`, `t_i = L i(i+1)/2`, against the canonical run
`ptPosK` (`TreeGlobal/ParentTreeK.lean`).  `RevealState … i` is the state at the round `t_i`: a
parent-array tree on `N ≤ n` nodes of height `≤ L i` whose size is accounted, and a set `K_i` of
`r^(m-i) = s_{i-1}` nodes of depth `L i`, in pairwise different root branches (`ancAt par 1`),
that no agent visits before `t_i`.  The stage `i → i + 1` is `reveal_stage`
(`TreeGlobal/RevealStage.lean`).

* `reveal_base` (stage 0, `T_0`): the root and `r^(m-1)` paths of length `L`; `K_1` = their ends.
  `N = 1 + L r^(m-1)` (`≤ n` by the hypothesis); unvisited before `t_1 = L` since an agent's level
  grows by at most one per round (`ptPosK_zero`, `ptPosK_step`).
* `reveal_final` (stage `m - 1`): take `v ∈ K_{m-1}`; below it a path of `L - 1` new nodes and
  `n - N - (L - 1) ≥ 1` new leaves (depth `L m`), so exactly `n` nodes; the size accounting with
  `∑_{j<m} r^j ≤ 2 r^(m-1)` and `∑_{j<m-1} (j+1) ≤ m²` gives `N + L ≤ n`.  `v` stays unvisited
  before `t_{m-1} = L m(m-1)/2` by `ptPosK_extend` with `S = {v}`; the height is `L m`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalParentTree

/-- The ancestor of `v` at the level `d` (for `d ≤ lvl par v`): `lvl par v - d` parent steps.
`ancAt par 1 v` is the root branch of a non-root node `v`. -/
def ancAt (par : ℕ → ℕ) (d v : ℕ) : ℕ := par^[lvl par v - d] v

/-- The revealer's state at the round `t_i = L i(i+1)/2` ([Disser2020General] Lemma 4.1). -/
def RevealState (u : GraphUniformProgram) (n k L m r i : ℕ) (hk : 1 ≤ k) : Prop :=
  ∃ N : ℕ, ∃ par : ℕ → ℕ, ∃ hpar : ParentOk N par, ∃ hN : 1 ≤ N, ∃ hNn : N ≤ n,
    ∃ K : Finset ℕ,
      K.card = r ^ (m - i) ∧
      (∀ x, x < N → lvl par x ≤ L * i) ∧
      r * N ≤ r * (1 + L * ∑ j ∈ Finset.range i, r ^ (m - 1 - j)) +
        L * k * ∑ j ∈ Finset.range i, (j + 1) ∧
      (∀ v ∈ K, v < N ∧ lvl par v = L * i ∧
        ∀ t, t < L * (i * (i + 1) / 2) → ∀ j,
          (ptPosK u n N k par hpar hN hNn hk t j).val ≠ v) ∧
      (∀ v ∈ K, ∀ w ∈ K, ancAt par 1 v = ancAt par 1 w → v = w)

/-- Helper (hub task 487, niketan).  Status of this file ([Disser2020General] Lemma 4.1 pp.6-9):

| source | Lean name | status |
|---|---|---|
| Algorithm 1 p.7, stage 0 (root and `r^(m-1)` paths of length `L`, state at `t_1 = L`) | `reveal_base` | PROVED |
| Lemma 4.1 Claims 1 and 3 pp.8-9 (last stage: path of `L - 1` nodes and padding leaves, exactly `n` nodes, height `L m`, a node unvisited before `t_{m-1}`) | `reveal_final` | PROVED |
| an agent's level grows by at most one per round | `rs_lvl_pos_le` | PROVED |
| size accounting `∑_{j<m} r^j ≤ 2 r^(m-1)`, `∑_{j<m-1}(j+1) ≤ m²` | `rs_geom`, `rs_tri`, `rs_size` | PROVED |

The base tree `rsBaseParent R`: node `x ∈ (d R, (d+1) R]` is at level `d + 1`, its parent is
`x - R` (or the root for `x ≤ R`).  The final tree `rsFinParent N L v par`: the old tree on
`0, …, N - 1`, then the path `N, …, N + L - 2` below `v`, then leaves below the path's end (below
`v` when `L = 1`).

The parent of the base tree: the root for `x ≤ R`, else `x - R`. -/
def rsBaseParent (R x : ℕ) : ℕ := if x ≤ R then 0 else x - R

/-- For `R ≥ 1` and a non-root node `x ≥ 1`, the parent in the base tree is smaller than `x`; this is the `ParentOk` condition of `rsBaseParent R`. -/
theorem rsBaseParent_lt {R x : ℕ} (hR : 1 ≤ R) (hx : 1 ≤ x) : rsBaseParent R x < x := by
  unfold rsBaseParent
  split_ifs <;> omega

/-- In the base tree `rsBaseParent R` (`R ≥ 1`), every node `x ≤ d * R` has level at most `d`. Proved by induction on `d`. -/
theorem rsBase_lvl_le {R : ℕ} (hR : 1 ≤ R) :
    ∀ d x, x ≤ d * R → lvl (rsBaseParent R) x ≤ d := by
  intro d
  induction d with
  | zero =>
    intro x hx
    rw [Nat.zero_mul] at hx
    have h0 : x = 0 := by omega
    subst h0
    exact (lvl_zero _).le
  | succ d ih =>
    intro x hx
    rw [add_mul, one_mul] at hx
    rcases Nat.eq_zero_or_pos x with h0 | hx1
    · subst h0
      rw [lvl_zero]
      omega
    · rw [lvl_of_lt hx1 (rsBaseParent_lt hR hx1)]
      by_cases hxR : x ≤ R
      · have e : rsBaseParent R x = 0 := by
          unfold rsBaseParent
          rw [ite_eq_left hxR]
        rw [e, lvl_zero]
        omega
      · have e : rsBaseParent R x = x - R := by
          unfold rsBaseParent
          rw [ite_eq_right hxR]
        rw [e]
        have := ih (x - R) (by omega)
        omega

/-- In the base tree `rsBaseParent R` (`R ≥ 1`), a node `x` with `d * R < x ≤ d * R + R` has level exactly `d + 1`. -/
theorem rsBase_lvl_eq {R : ℕ} (hR : 1 ≤ R) :
    ∀ d x, d * R < x → x ≤ d * R + R → lvl (rsBaseParent R) x = d + 1 := by
  intro d
  induction d with
  | zero =>
    intro x h1 h2
    rw [Nat.zero_mul] at h1 h2
    have hx1 : 1 ≤ x := by omega
    rw [lvl_of_lt hx1 (rsBaseParent_lt hR hx1)]
    have e : rsBaseParent R x = 0 := by
      unfold rsBaseParent
      rw [ite_eq_left (show x ≤ R by omega)]
    rw [e, lvl_zero]
  | succ d ih =>
    intro x h1 h2
    rw [add_mul, one_mul] at h1 h2
    have hx1 : 1 ≤ x := by omega
    rw [lvl_of_lt hx1 (rsBaseParent_lt hR hx1)]
    have e : rsBaseParent R x = x - R := by
      unfold rsBaseParent
      rw [ite_eq_right (show ¬ x ≤ R by omega)]
    rw [e, ih (x - R) (by omega) (by omega)]

/-- Iterating the base-tree parent `j` times on a node `x ≥ j * R + 1` gives `x - j * R`, so no step reaches the root early. -/
theorem rsBase_iter (R : ℕ) :
    ∀ j x, j * R + 1 ≤ x → (rsBaseParent R)^[j] x = x - j * R := by
  intro j
  induction j with
  | zero =>
    intro x _
    simp
  | succ j ih =>
    intro x hx
    rw [add_mul, one_mul] at hx
    rw [Function.iterate_succ_apply]
    have e : rsBaseParent R x = x - R := by
      unfold rsBaseParent
      rw [ite_eq_right (show ¬ x ≤ R by omega)]
    rw [e, ih (x - R) (by omega), add_mul, one_mul]
    omega

/-- An agent's level in the canonical run is at most the round number. -/
theorem rs_lvl_pos_le (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) :
    ∀ t i, lvl par (ptPosK u n N k par hpar hN hNn hk t i).val ≤ t := by
  intro t
  induction t with
  | zero =>
    intro i
    exact le_of_eq (by rw [ptPosK_zero, lvl_zero])
  | succ t ih =>
    intro i
    rcases ptPosK_step u n N k par hpar hN hNn hk t i with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]
      exact Nat.le_succ_of_le (ih i)
    · have hl := lvl_of_lt h1
        (hpar _ h1 (ptPosK u n N k par hpar hN hNn hk (t + 1) i).isLt)
      rw [hl, h2]
      have := ih i
      omega
    · have hl := lvl_of_lt h1
        (hpar _ h1 (ptPosK u n N k par hpar hN hNn hk t i).isLt)
      rw [h2] at hl
      have := ih i
      omega

/-- Levels of old nodes do not change when the parent array is extended. -/
theorem rs_lvl_ext {N : ℕ} {par par' : ℕ → ℕ} (hpar : ParentOk N par)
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

/-- The final tree: the old tree, a path of `L - 1` new nodes below `v`, then leaves. -/
def rsFinParent (N L v : ℕ) (par : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < N then par x
  else if min x (N + L - 1) = N then v else min x (N + L - 1) - 1

/-- The final parent array agrees with the old array `par` on the old non-root nodes `1 ≤ x < N`. -/
theorem rsFin_agree (N L v : ℕ) (par : ℕ → ℕ) :
    ∀ x, 1 ≤ x → x < N → rsFinParent N L v par x = par x := by
  intro x _ hx
  unfold rsFinParent
  rw [ite_eq_left hx]

/-- For `v < N`, every new node `x ≥ N` has its parent in the final tree strictly below `x`; used for `ParentOk` of the final tree. -/
theorem rsFin_lt_of_ge {N L v : ℕ} {par : ℕ → ℕ} (hvN : v < N) {x : ℕ}
    (hx : N ≤ x) : rsFinParent N L v par x < x := by
  unfold rsFinParent
  rw [ite_eq_right (show ¬ x < N by omega)]
  split_ifs with h
  · omega
  · omega

/-- If `par` is a valid parent array on `N` nodes, `v < N` has level `A` and `L ≥ 1`, then in the final tree every new node `x ≥ N` has level `A + min (x - N + 1) L`: the path below `v` grows one level per node, and the leaves sit at level `A + L`. -/
theorem rsFin_lvl {N L v A : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hvN : v < N)
    (hL : 1 ≤ L) (hvl : lvl par v = A) :
    ∀ x, N ≤ x → lvl (rsFinParent N L v par) x = A + min (x - N + 1) L := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hxN
    have hx1 : 1 ≤ x := by omega
    have hxN' : ¬ x < N := by omega
    rw [lvl_of_lt hx1 (rsFin_lt_of_ge hvN hxN)]
    by_cases hmin : min x (N + L - 1) = N
    · have e : rsFinParent N L v par x = v := by
        unfold rsFinParent
        rw [ite_eq_right hxN', ite_eq_left hmin]
      rw [e, rs_lvl_ext hpar (rsFin_agree N L v par) v hvN, hvl]
      omega
    · have e : rsFinParent N L v par x = min x (N + L - 1) - 1 := by
        unfold rsFinParent
        rw [ite_eq_right hxN', ite_eq_right hmin]
      rw [e, ih (min x (N + L - 1) - 1) (by omega) (by omega)]
      omega

/-- `∑_{j<M} r^(M-j) + 1 ≤ 2 r^M` for `r ≥ 2`. -/
theorem rs_geom (r : ℕ) (hr : 2 ≤ r) :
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

/-- The triangular sum `∑_{j<m-1} (j+1)` is at most `m ^ 2`; each of the `m - 1` terms is at most `m`. -/
theorem rs_tri (m : ℕ) : ∑ j ∈ Finset.range (m - 1), (j + 1) ≤ m ^ 2 := by
  calc ∑ j ∈ Finset.range (m - 1), (j + 1) ≤ ∑ _j ∈ Finset.range (m - 1), m :=
        Finset.sum_le_sum (fun j hj => by rw [Finset.mem_range] at hj; omega)
    _ = (m - 1) * m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le m 1)

/-- The size accounting of the last stage: room for a path of `L - 1` nodes and a leaf. -/
theorem rs_size {n k L m r N : ℕ} (hr : 2 ≤ r)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n)
    (hsize : r * N ≤ r * (1 + L * ∑ j ∈ Finset.range (m - 1), r ^ (m - 1 - j)) +
        L * k * ∑ j ∈ Finset.range (m - 1), (j + 1)) :
    N + L ≤ n := by
  have hS1 := rs_geom r hr (m - 1)
  have hS2 := rs_tri m
  generalize ∑ j ∈ Finset.range (m - 1), r ^ (m - 1 - j) = S1 at hS1 hsize
  generalize ∑ j ∈ Finset.range (m - 1), (j + 1) = S2 at hS2 hsize
  generalize r ^ (m - 1) = R at hS1 hn
  have a1 : r * L * (S1 + 1) ≤ r * L * (2 * R) := Nat.mul_le_mul_left _ hS1
  have a2 : L * k * S2 ≤ L * k * m ^ 2 := Nat.mul_le_mul_left _ hS2
  have e1 : r * (1 + L * S1) + r * L = r + r * L * (S1 + 1) := by ring
  have e2 : r * (1 + 2 * L * R) = r + r * L * (2 * R) := by ring
  have h3 : r * (N + L) ≤ r * n := by
    have e3 : r * (N + L) = r * N + r * L := by ring
    rw [e3]
    omega
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

/-- **Stage 0** ([Disser2020General] Algorithm 1 p.7, the initial star of paths): the state at
`t_1 = L`. -/
theorem reveal_base (u : GraphUniformProgram) (n k L m r : ℕ) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n) :
    RevealState u n k L m r 1 hk := by
  have hR : 1 ≤ r ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hLR : L * r ^ (m - 1) = (L - 1) * r ^ (m - 1) + r ^ (m - 1) := by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, add_mul, one_mul]
  have hpar : ParentOk (1 + L * r ^ (m - 1)) (rsBaseParent (r ^ (m - 1))) := by
    unfold ParentOk
    intro x hx _
    exact rsBaseParent_lt hR hx
  have hN1 : 1 ≤ 1 + L * r ^ (m - 1) := by omega
  have hNn : 1 + L * r ^ (m - 1) ≤ n := by
    have e : 2 * L * r ^ (m - 1) = 2 * (L * r ^ (m - 1)) := by ring
    have h1 : r * (1 + L * r ^ (m - 1)) ≤ r * n := by
      calc r * (1 + L * r ^ (m - 1)) ≤ r * (1 + 2 * L * r ^ (m - 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ r * n := by omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hlvK : ∀ v, (L - 1) * r ^ (m - 1) + 1 ≤ v → v ≤ (L - 1) * r ^ (m - 1) + r ^ (m - 1) →
      lvl (rsBaseParent (r ^ (m - 1))) v = L := by
    intro v h1 h2
    rw [rsBase_lvl_eq hR (L - 1) v (by omega) h2]
    omega
  unfold RevealState
  refine ⟨1 + L * r ^ (m - 1), rsBaseParent (r ^ (m - 1)), hpar, hN1, hNn,
    Finset.Icc ((L - 1) * r ^ (m - 1) + 1) ((L - 1) * r ^ (m - 1) + r ^ (m - 1)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · intro x hx
    rw [mul_one]
    exact rsBase_lvl_le hR L x (by omega)
  · simp only [Finset.sum_range_one, Nat.sub_zero, zero_add, mul_one]
    omega
  · intro v hv
    rw [Finset.mem_Icc] at hv
    have hlv := hlvK v hv.1 hv.2
    refine ⟨by omega, by rw [hlv, mul_one], ?_⟩
    intro t ht j heq
    have hle := rs_lvl_pos_le u n _ k _ hpar hN1 hNn hk t j
    rw [heq, hlv] at hle
    omega
  · intro v hv w hw hvw
    rw [Finset.mem_Icc] at hv hw
    unfold ancAt at hvw
    rw [hlvK v hv.1 hv.2, hlvK w hw.1 hw.2, rsBase_iter _ (L - 1) v (by omega),
      rsBase_iter _ (L - 1) w (by omega)] at hvw
    omega

/-- **The last stage** ([Disser2020General] Lemma 4.1, Claims 1 and 3): from the state at
`t_{m-1}`, a tree on exactly `n` nodes of height `L m` with a node unvisited before `t_{m-1}`. -/
theorem reveal_final (u : GraphUniformProgram) (n k L m r : ℕ) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (hm : 2 ≤ m) (hr : 2 ≤ r) (hn1 : 1 ≤ n)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n)
    (hst : RevealState u n k L m r (m - 1) hk) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = L * m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < L * (m * (m - 1) / 2) → ∀ i,
        (ptPosK u n n k par hpar hn1 le_rfl hk t i).val ≠ v := by
  obtain ⟨N, par, hpar, hN, hNn, K, hK, hlvl, hsize, hKv, -⟩ := hst
  have hm1 : m - (m - 1) = 1 := by omega
  rw [hm1, pow_one] at hK
  obtain ⟨v, hv⟩ : K.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hvN, hvl, hvis⟩ := hKv v hv
  have hNL : N + L ≤ n := rs_size hr hn hsize
  have hLm : L * m = L * (m - 1) + L := by
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_add, mul_one]
  have hagree := rsFin_agree N L v par
  have hpar' : ParentOk n (rsFinParent N L v par) := by
    unfold ParentOk
    intro x hx1 hxn
    by_cases hxN : x < N
    · rw [hagree x hx1 hxN]
      exact hpar x hx1 hxN
    · exact rsFin_lt_of_ge hvN (by omega)
  have hT : L * (m * (m - 1) / 2) = L * ((m - 1) * (m - 1 + 1) / 2) := by
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.mul_comm (m - 1) m]
  refine ⟨rsFinParent N L v par, hpar', ?_, v, by omega, ?_⟩
  · apply le_antisymm
    · apply Finset.sup_le
      intro w _
      show lvl (rsFinParent N L v par) w.val ≤ L * m
      by_cases hw : w.val < N
      · rw [rs_lvl_ext hpar hagree w.val hw]
        have := hlvl w.val hw
        omega
      · rw [rsFin_lvl hpar hvN hL hvl w.val (by omega)]
        omega
    · apply Finset.le_sup_of_le (Finset.mem_univ (⟨N + L - 1, by omega⟩ : Fin n))
      show L * m ≤ lvl (rsFinParent N L v par) (N + L - 1)
      rw [rsFin_lvl hpar hvN hL hvl (N + L - 1) (by omega)]
      omega
  · intro t ht i heq
    have hext := ptPosK_extend u n N n k par (rsFinParent N L v par) hpar hpar' hN
      (by omega) le_rfl hk hagree {v}
      (fun x hxN _ hlt => by
        rw [Finset.mem_singleton]
        have hx' : ¬ x < N := by omega
        unfold rsFinParent at hlt ⊢
        rw [ite_eq_right hx'] at hlt ⊢
        by_cases h : min x (N + L - 1) = N
        · rw [ite_eq_left h]
        · rw [ite_eq_right h] at hlt
          omega)
      (L * (m * (m - 1) / 2))
      (fun t ht i => by
        rw [Finset.mem_singleton]
        exact hvis t (by rw [← hT]; exact ht) i)
      t ht.le i
    exact hvis t (by rw [← hT]; exact ht) i (hext.symm.trans heq)

end MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal
