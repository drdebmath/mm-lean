module

public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.ParentTreeK
public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.RevealState
public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.RevealStage
public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.RevealParamsSmall
public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.RevealParamsLarge

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: the revealer of [Disser2020General] Lemma 4.1 for general `L` (subtask of hub task 465)

Two independent lemmas; the main file `TreeGlobal/TreeLower.lean` (hub task 465) derives
Thm 2.1 (p.4, proof pp.9-10) from them.

**`reveal_adversary_K`** ([Disser2020General] Lemma 4.1, pp.6-9, Algorithm 1 p.7, Claims 1-3
pp.8-9) in an integer form: `r` replaces `1/α`.  Against the canonical run of a uniform program
with `k` agents (`ptPosK`, `TreeGlobal/ParentTreeK.lean`): for `L ≥ 1`, `m ≥ 2`, `r ≥ 2` and
`r (1 + 2 L r^(m-1)) + L k m² ≤ r n` there is a tree on exactly `n` nodes of height exactly `L m`
and a node that no agent visits before the round `L · m(m-1)/2 = t_{m-1}`.
Suggested construction (`s_i = r^(m-1-i)`, `t_i = L i(i+1)/2`; runs compared with `ptPosK_extend`):
* `T_0`: the root and `s_0` paths of length `L`; `K_1` = their ends (depth `L`, unvisited before
  `t_1 = L`, by `ptPosK_zero`/`ptPosK_step`).
* Stage `i = 1, …, m-2` at the round `t_i`: `K_i` = `s_{i-1}` unvisited nodes of depth `L i` in
  pairwise different root branches; the load `a(v)` = agents in the root branch of `v` at `t_i`
  (`Σ_{K_i} a ≤ k`); `S_i ⊆ K_i` the `s_i` least loaded (`r Σ_{S_i} a ≤ k`; cf.
  `TreeNAgentsRevealAdversary.exists_least_loaded`, hub task 476).  Below each `v ∈ S_i` attach a
  path of `L - 1` new nodes ending in `L (i+1) a(v) + 1` new leaves (depth `L (i+1)`).  PAPER FIX
  as in hub task 471: the paper's `L(i+1)a(v)` leaves are none when `a(v) = 0`.
* Claim 2: agents outside the branch of `v` at `t_i` need `≥ L(i+1)` rounds to reach a new leaf,
  so none before `t_{i+1} = t_i + L(i+1)`; the `a(v)` agents inside visit at most
  `a(v)(L(i+1) - 1)` nodes in the rounds `t_i + 1, …, t_{i+1} - 1`: one leaf below each `v ∈ S_i`
  stays unvisited, giving `K_{i+1}`.
* Stage `m - 1` at `t_{m-1}`: one node `v ∈ K_{m-1}` (unvisited before `t_{m-1}`, the witness);
  below it a path of `L - 1` nodes and leaves padding the tree to exactly `n` nodes (at least one).
* Size before padding `≤ 1 + L Σ_{j<m} r^j + L k Σ_{i ≤ m-2} (i+1) / r`, and
  `Σ_{j<m} r^j ≤ 2 r^(m-1)`, `Σ (i+1) ≤ m²`: the hypothesis.  Height: Claim 1.

**`reveal_params`** (the parameter choice of the proof of Thm 2.1, p.10, without [Dynia]): the
constants and, for each `n, k`, parameters meeting the hypothesis of `reveal_adversary_K` with
`log₂ k (⌈n/k⌉ + L m) ≤ C max(1, log₂ log₂ k) L ⌊m(m-1)/2⌋ + C`.  The paper reduces `k < √n` to
Dynia et al.; here one choice covers every `k`.  Suggested (checked numerically for `κ ≤ 3`,
`n ≤ 2^640`, all `k`: the ratio stays below 25 once `n ≥ 2^20`): if `k log₂² n ≤ n`, `m` = the
largest `m ≥ 2` with `m^m ≤ k` (or `2`), `r = m`, `L = (r n - r) / (2 r^m + k m²)`; otherwise
`m ≈ log₂ n / ((κ + 4) log₂ log₂ n)`, `L = ⌈n/(m k)⌉`, `r ≈ 2m + 2 k m² / n + 2`.

**Route** (hub task 481, split 20 Nov 2026 into hub tasks 485-488).  `reveal_adversary_K` is the
induction `reveal_base` (state at `t_1`), `reveal_stage` (`t_i → t_{i+1}`, `1 ≤ i ≤ m-2`),
`reveal_final` (from the state at `t_{m-1}`) over the fixed invariant `RevealState`
(`TreeGlobal/RevealState.lean`).  `reveal_params` takes the larger constants of the two regimes
`k log₂² n ≤ n` (`reveal_params_small`) and `n < k log₂² n` (`reveal_params_large`).

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Lemma 4.1 pp.6-9 (integer form, team `k`, general `L`) | `reveal_adversary_K` | PROVED (from `reveal_base`, `reveal_final`, hub task 487; `reveal_stage`, hub task 488) |
| Algorithm 1 p.7, stage 0 | `reveal_base` (`TreeGlobal/RevealState.lean`) | PROVED (hub task 487) |
| Algorithm 1 p.7 one stage, Claim 2 p.8 (PAPER FIX `+1` leaf) | `reveal_stage` (`TreeGlobal/RevealStage.lean`) | PROVED (hub task 488) |
| Claims 1, 3 pp.8-9, last stage and padding to `n` nodes | `reveal_final` (`TreeGlobal/RevealState.lean`) | PROVED (hub task 487) |
| parameters, proof of Thm 2.1 p.10 (no [Dynia]) | `reveal_params` | PROVED (from `reveal_params_small`, hub task 485; `reveal_params_large`, hub task 486) |
| small teams `k log₂² n ≤ n` | `reveal_params_small` (`TreeGlobal/RevealParamsSmall.lean`) | PROVED (hub task 485) |
| large teams `n < k log₂² n`, `k ≤ n log₂^κ n` | `reveal_params_large` (`TreeGlobal/RevealParamsLarge.lean`) | PROVED (hub task 486) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalParentTree

/-- **The revealer's tree** ([Disser2020General] Lemma 4.1, integer form, team `k`): height
`L m`, exactly `n` nodes, and a node unvisited in every round before `L ⌊m(m-1)/2⌋`. -/
theorem reveal_adversary_K (u : GraphUniformProgram) (n k L m r : ℕ) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (hm : 2 ≤ m) (hr : 2 ≤ r) (hn1 : 1 ≤ n)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = L * m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < L * (m * (m - 1) / 2) → ∀ i,
        (ptPosK u n n k par hpar hn1 le_rfl hk t i).val ≠ v := by
  have key : ∀ j, j + 2 ≤ m → RevealState u n k L m r (j + 1) hk := by
    intro j
    induction j with
    | zero => intro _; exact reveal_base u n k L m r hk hL hm hr hn
    | succ j ih =>
      intro hj
      exact reveal_stage u n k L m r (j + 1) hk hL hr (by omega) (by omega) hn (ih (by omega))
  have hst := key (m - 2) (by omega)
  rw [show m - 2 + 1 = m - 1 by omega] at hst
  exact reveal_final u n k L m r hk hL hm hr hn1 hn hst

/-- **The parameters** of the proof of [Disser2020General] Thm 2.1 (p.10), for the exponent
`κ ≥ 1` (the paper's `c`): the hypothesis of `reveal_adversary_K` and the bound of
`TreeRevelationLower` with the round count `L ⌊m(m-1)/2⌋`. -/
theorem reveal_params (κ : ℕ) (hκ : 1 ≤ κ) :
    ∃ C : ℕ, 0 < C ∧ ∃ N0 : ℕ, ∀ n k : ℕ, N0 ≤ n → 1 ≤ k → k ≤ n * (Nat.log2 n) ^ κ →
      ∃ L m r : ℕ, 1 ≤ L ∧ 2 ≤ m ∧ 2 ≤ r ∧
        r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n ∧
        Nat.log2 k * ((n + k - 1) / k + L * m) ≤
          C * max 1 (Nat.log2 (Nat.log2 k)) * (L * (m * (m - 1) / 2)) + C := by
  obtain ⟨C1, hC1, N1, h1⟩ := reveal_params_small
  obtain ⟨C2, hC2, N2, h2⟩ := reveal_params_large κ hκ
  have mono : ∀ C' X Y Z : ℕ, C' ≤ max C1 C2 → Z ≤ C' * X * Y + C' →
      Z ≤ max C1 C2 * X * Y + max C1 C2 := fun C' X Y Z hC hZ =>
    le_trans hZ (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)) hC)
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), max N1 N2, ?_⟩
  intro n k hn hk hkn
  by_cases hsm : k * (Nat.log2 n) ^ 2 ≤ n
  · obtain ⟨L, m, r, a, b, c, d, e⟩ := h1 n k (le_trans (le_max_left _ _) hn) hk hsm
    exact ⟨L, m, r, a, b, c, d, mono C1 _ _ _ (le_max_left _ _) e⟩
  · obtain ⟨L, m, r, a, b, c, d, e⟩ :=
      h2 n k (le_trans (le_max_right _ _) hn) (lt_of_not_ge hsm) hkn
    exact ⟨L, m, r, a, b, c, d, mono C2 _ _ _ (le_max_right _ _) e⟩

end MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal
