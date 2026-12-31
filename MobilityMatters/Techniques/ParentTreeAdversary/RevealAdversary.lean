module

public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTree
public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTreeRun
public import MobilityMatters.Techniques.ParentTreeAdversary.RevealStateN
public import MobilityMatters.Techniques.ParentTreeAdversary.RevealStageN

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: the revealer's tree (subtask of hub task 471)

[Disser2020General] Lemma 4.1 (pp.6-9) with `L = 1`, the case Thm 2.5 (p.10) uses, played against
the canonical run of a uniform program with `k = n` agents.  For `m ≥ 3` and `n ≥ 4 (m²)^m` there
is a tree on exactly `n` nodes (a parent array, `TreeNAgents/ParentTree.lean`) of height exactly
`m` and a node that no agent visits before the round `m(m-1)/2 = t_{m-1}`.

Suggested construction (`r = m²`, `s_i = r^(m-1-i)`, `t_i = i(i+1)/2`; the runs are compared with
`ptPos_extend`):
* `T_0`: the root and `s_0` leaves (the paper's star of `⌈n/(2L)⌉` paths of length `L = 1`).
* Stage `i = 1, …, m-1`, at the round `t_i`: `K_i` is a set of `s_{i-1}` nodes of depth `i`, in
  pairwise different root branches, that no agent visited before `t_i` (`K_1` = the leaves of
  `T_0`; `K_{i+1}` = one unvisited new leaf below each node of `S_i`, the paper's Claim 2).  The
  load `ℓ(v)` of `v ∈ K_i` is the number of agents in the root branch of `v` at the round `t_i`;
  `S_i ⊆ K_i` are `s_i` nodes with `|K_i| Σ_{S_i} ℓ ≤ s_i n` (`exists_least_loaded`).  Below
  each `v ∈ S_i` attach `i ℓ(v) + 1` new leaves (`+1`: the paper attaches `L(i+1) a(v)` leaves,
  none when `a(v) = 0`; at least one is needed for Claim 2 and the height).  At the last stage
  `S_{m-1}` is one node and its leaves pad the tree to exactly `n` nodes.
* Claim 2: an agent outside the branch of `v ∈ S_i` at `t_i` is at distance `≥ i + 1` from the
  new leaves, so reaches none before `t_{i+1} = t_i + i + 1`; each of the `ℓ(v)` agents inside
  visits at most one node per round, `≤ i` leaves in the rounds `t_i + 1, …, t_i + i`.
* Size: `1 + s_0 + Σ_{i ≤ m-2} (i n / r + s_i) + 1 ≤ n/2 + 2 + 2 r^(m-1) ≤ n`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

/-- Helper (hub task 476, niketan).  Status of this file ([Disser2020General] Lemma 4.1, `L = 1`):

| source | Lean name | status |
|---|---|---|
| Lemma 4.1 proof p.8, bound (2): least-loaded `s`-subsets | `exists_least_loaded` | PROVED |
| Lemma 4.1 pp.6-9 with `L = 1`, team `n`, `r = m²` (PAPER FIX: `i ℓ(v) + 1` leaves; padding to exactly `n` nodes) | `reveal_adversary` | PROVED (via `revealN_base`, `revealN_final`, hub task 490, `TreeNAgents/RevealStateN.lean`; `revealN_stage`, hub task 491, `TreeNAgents/RevealStageN.lean`) |

`reveal_adversary` is the induction `revealN_base` (state at `t_1`), `revealN_stage`
(`t_i → t_{i+1}`, `1 ≤ i ≤ m - 2`), `revealN_final` over the invariant `RevealStateN`, with
`r = m²`: the hypothesis `n ≥ 4 (m²)^m` gives `2 + 4 (m²)^(m-1) ≤ n`, hence the size hypothesis
`r (2 + 4 r^(m-1)) + n m² ≤ 2 r n` of the stages.

The induction behind `exists_least_loaded`: remove an element of largest load. -/
theorem least_loaded_aux (ℓ : ℕ → ℕ) (s : ℕ) :
    ∀ c (K : Finset ℕ), K.card = c → s ≤ c →
      ∃ S ⊆ K, S.card = s ∧ c * (∑ x ∈ S, ℓ x) ≤ s * (∑ x ∈ K, ℓ x) := by
  intro c
  induction c with
  | zero =>
    intro K hK hs
    have h0 : s = 0 := by omega
    subst h0
    exact ⟨K, subset_rfl, hK, by simp⟩
  | succ c ih =>
    intro K hK hs
    by_cases hsc : s = c + 1
    · subst hsc
      exact ⟨K, subset_rfl, hK, le_rfl⟩
    · have hne : K.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image K ℓ hne
      have hK' : (K.erase x).card = c := by
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨S, hS, hSc, hSl⟩ := ih (K.erase x) hK' (by omega)
      refine ⟨S, hS.trans (Finset.erase_subset x K), hSc, ?_⟩
      have hsum : ∑ y ∈ K, ℓ y = ∑ y ∈ K.erase x, ℓ y + ℓ x :=
        (Finset.sum_erase_add K ℓ hx).symm
      have hSb : ∑ y ∈ S, ℓ y ≤ s * ℓ x := by
        calc ∑ y ∈ S, ℓ y ≤ ∑ _y ∈ S, ℓ x :=
              Finset.sum_le_sum (fun y hy => hmax y (Finset.mem_of_mem_erase (hS hy)))
          _ = s * ℓ x := by rw [Finset.sum_const, hSc, smul_eq_mul]
      rw [hsum]
      have e1 : (c + 1) * ∑ y ∈ S, ℓ y = c * ∑ y ∈ S, ℓ y + ∑ y ∈ S, ℓ y := by
        rw [add_mul, one_mul]
      have e2 : s * (∑ y ∈ K.erase x, ℓ y + ℓ x) = s * ∑ y ∈ K.erase x, ℓ y + s * ℓ x := by
        rw [mul_add]
      rw [e1, e2]
      omega

/-- **Least-loaded subsets** ([Disser2020General] Lemma 4.1, proof p.8, bound (2)): for `s ≤ |K|`
some `s`-subset `S ⊆ K` carries at most the fraction `s / |K|` of the total load (take the `s`
elements of least load). -/
theorem exists_least_loaded (K : Finset ℕ) (ℓ : ℕ → ℕ) (s : ℕ) (hs : s ≤ K.card) :
    ∃ S ⊆ K, S.card = s ∧ K.card * (∑ x ∈ S, ℓ x) ≤ s * (∑ x ∈ K, ℓ x) := by
  exact least_loaded_aux ℓ s K.card K rfl hs

/-- The size hypothesis of the stages for `r = m²` and `n ≥ 4 (m²)^m`. -/
theorem reveal_hyp (m n : ℕ) (hm : 3 ≤ m) (hn : 4 * (m ^ 2) ^ m ≤ n) :
    1 + (m ^ 2) ^ (m - 1) ≤ n ∧
      m ^ 2 * (2 + 4 * (m ^ 2) ^ (m - 1)) + n * m ^ 2 ≤ 2 * m ^ 2 * n := by
  have h9 : 9 ≤ m ^ 2 := by
    have := Nat.pow_le_pow_left hm 2
    simpa using this
  have hR : 1 ≤ (m ^ 2) ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hpow : (m ^ 2) ^ m = m ^ 2 * (m ^ 2) ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h9R : 9 * (m ^ 2) ^ (m - 1) ≤ m ^ 2 * (m ^ 2) ^ (m - 1) := Nat.mul_le_mul_right _ h9
  have hkey : 2 + 4 * (m ^ 2) ^ (m - 1) ≤ n := by
    rw [hpow] at hn
    omega
  refine ⟨by omega, ?_⟩
  have h1 : m ^ 2 * (2 + 4 * (m ^ 2) ^ (m - 1)) ≤ m ^ 2 * n := Nat.mul_le_mul_left _ hkey
  have e1 : n * m ^ 2 = m ^ 2 * n := Nat.mul_comm _ _
  have e2 : 2 * m ^ 2 * n = m ^ 2 * n + m ^ 2 * n := by rw [Nat.mul_assoc, Nat.two_mul]
  omega

/-- **The revealer's tree** ([Disser2020General] Lemma 4.1, `L = 1`): height `m`, exactly `n`
nodes, and a node unvisited in every round before `m(m-1)/2`. -/
theorem reveal_adversary (u : GraphUniformProgram) (m n : ℕ) (hm : 3 ≤ m)
    (hn : 4 * (m ^ 2) ^ m ≤ n) (hn1 : 1 ≤ n) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < m * (m - 1) / 2 → ∀ i,
        (ptPos u n n par hpar hn1 le_rfl t i).val ≠ v := by
  obtain ⟨hbase, hstage⟩ := reveal_hyp m n hm hn
  have hr2 : 2 ≤ m ^ 2 := by
    have := Nat.pow_le_pow_left hm 2
    simp at this
    omega
  have hall : ∀ i, 1 ≤ i → i ≤ m - 1 → RevealStateN u n m (m ^ 2) i := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro _ him
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        exact revealN_base u n m (m ^ 2) (by omega) hr2 hbase
      · exact revealN_stage u n m (m ^ 2) i hr2 hpos (by omega) hn1 hstage
          (ih hpos (by omega))
  exact revealN_final u n m (m ^ 2) (by omega) hr2 hn1 hstage (hall (m - 1) (by omega) le_rfl)

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary
