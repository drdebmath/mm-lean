module

public import MobilityMatters.Assemble.GraphAgents.GlobalSync
public import MobilityMatters.Survey.CollaborativeExploration.TreeNAgents.ParentTree
public import MobilityMatters.Survey.CollaborativeExploration.TreeNAgents.RevealStageN

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: the revealer of [Disser2020General] Lemma 4.1 (`L = 1`) against the global run

Subtask of hub task 1526 (follow-up F1 of #362).  `reveal_adversary_G` is
`TreeNAgentsRevealAdversary.reveal_adversary` (TreeNAgents/RevealAdversary.lean) with the positions
of the **global synchronous run** `GlobalSync.runG` (`ptPosG`) in place of the co-located run
(`TreeNAgentsParentTree.ptPos`): since hub task 362 `model_tree_n_agents` admits only runs that
follow the global view.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealG

open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
open MobilityMatters.Assemble.GraphAgents

/-- The node of agent `i` in round `t` of the **global synchronous run** of `u` with `n` agents on
the parent-array tree `par` (the global counterpart of `ptPos`). -/
noncomputable def ptPosG (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (t : ℕ)
    (i : Fin (u.runProgram n).agents) : Fin N :=
  (GlobalSync.runG (ptInst n N par hpar hN hNn) (u.runProgram n)
    (parts_tree_n_agents.initialConf (ptInst n N par hpar hN hNn) (u.runProgram n)
      (Nat.max_eq_right (le_trans hN hNn))) t i).1.1

/-- Helper (hub task 2386).  Status of this file ([Disser2020General] Lemma 4.1 pp.6-9 with
`L = 1`, Thm 2.5 p.5, proof p.10), all against the **global synchronous run** `GlobalSync.runG`
(every agent reads the light of every other agent, wherever it is):

| source | Lean name | status |
|---|---|---|
| all `k = n` agents start at the root ([Disser2020General] p.5) | `ptPosG_zero` | PROVED |
| locality of a round (stay / child / parent) | `ptPosG_step` | PROVED (from `GlobalSync.runG_succ_pos`) |
| indistinguishability of the revealer game, Sect. 3 pp.5-6, under the global view | `roundG_extend`, `ptPosG_extend` | PROVED |
| Algorithm 1 p.7, stage 0 | `revealNG_base` | PROVED |
| Algorithm 1 p.7, Claim 2 p.8, one stage | `rsgInG`, `rsg_load_sumG`, `rsg_leafG`, `revealNG_stage` | PROVED |
| Lemma 4.1 Claims 1 and 3 pp.8-9, last stage (padding to `n` nodes is the PAPER FIX of `revealN_final`) | `revealNG_final` | PROVED |
| Lemma 4.1 with `L = 1`, `r = m²` (the proof of Thm 2.5, p.10) | `reveal_adversary_G` | PROVED |

The global look differs from the co-located one only in `others`, which now reads the light of
every other agent.  The indistinguishability induction (`roundG_extend`) already carries the
agreement of **every** agent's node, light and state, so agreement of all lights covers the global
`others` field; degree, reverse ports, node label and the co-location count agree as in
`round_extend` (old nodes off `S` keep their ports).  The stage arguments are copied from
`TreeNAgents/RevealStateN.lean`, `RevealStageN.lean` and `RevealAdversary.lean` (hub tasks 474-476,
490, 491) with `ptPosG` for `ptPos`; they use the run only through `ptPosG_zero`, `ptPosG_step`,
`ptPosG_extend`.  Helpers of `RevealStageN.lean`/`RevealStateN.lean` that do not mention the run are
imported.  A step of `ptNbr`: stay, child or parent. -/
theorem ptNbr_step_cases {N : ℕ} {par : ℕ → ℕ} {x y : ℕ}
    (h : x = y ∨ ∃ q, x = ptNbr N par y q) :
    x = y ∨ (1 ≤ x ∧ par x = y) ∨ (1 ≤ y ∧ par y = x) := by
  rcases h with h | ⟨q, rfl⟩
  · left; exact h
  · exact ptNbr_cases N par y q

/-- Every agent starts at the root (global run). -/
theorem ptPosG_zero (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (i : Fin (u.runProgram n).agents) :
    (ptPosG u n N par hpar hN hNn 0 i).val = 0 := by
  rfl

/-- One round of the global run: stay, move to a child, or move to the parent. -/
theorem ptPosG_step (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (t : ℕ)
    (i : Fin (u.runProgram n).agents) :
    (ptPosG u n N par hpar hN hNn (t + 1) i).val = (ptPosG u n N par hpar hN hNn t i).val ∨
      (1 ≤ (ptPosG u n N par hpar hN hNn (t + 1) i).val ∧
        par (ptPosG u n N par hpar hN hNn (t + 1) i).val = (ptPosG u n N par hpar hN hNn t i).val) ∨
      (1 ≤ (ptPosG u n N par hpar hN hNn t i).val ∧
        par (ptPosG u n N par hpar hN hNn t i).val = (ptPosG u n N par hpar hN hNn (t + 1) i).val) := by
  apply ptNbr_step_cases
  rcases GlobalSync.runG_succ_pos (ptInst n N par hpar hN hNn) (u.runProgram n)
      (parts_tree_n_agents.initialConf (ptInst n N par hpar hN hNn) (u.runProgram n)
        (Nat.max_eq_right (le_trans hN hNn))) t i with h | ⟨q, h⟩
  · left; exact congrArg Fin.val h
  · right; exact ⟨q.val, congrArg Fin.val h⟩

/-- One round of the **global** run on the old and on the extended tree: if every agent has the
same node (by value), light and state in both, and no agent is on `S`, the same holds after the
round.  (The global `others` field reads every agent's light, which agree by hypothesis.) -/
theorem roundG_extend (u : GraphUniformProgram) (n N N' : ℕ) (par par' : ℕ → ℕ)
    (hpar : ParentOk N par) (hpar' : ParentOk N' par') (hN : 1 ≤ N) (hNN' : N ≤ N')
    (hN'n : N' ≤ n)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    (c : GraphAgentConf (ptInst n N par hpar hN (le_trans hNN' hN'n)) (u.runProgram n))
    (c' : GraphAgentConf (ptInst n N' par' hpar' (le_trans hN hNN') hN'n) (u.runProgram n))
    (hpos : ∀ i, (c' i).1.1.val = (c i).1.1.val)
    (hlight : ∀ i, (c' i).1.2 = (c i).1.2)
    (hst : ∀ i, (c' i).2 = (c i).2)
    (hoff : ∀ i, (c i).1.1.val ∉ S) (i : Fin (u.runProgram n).agents) :
    (GlobalSync.roundG _ _ c' i).1.1.val = (GlobalSync.roundG _ _ c i).1.1.val ∧
      (GlobalSync.roundG _ _ c' i).1.2 = (GlobalSync.roundG _ _ c i).1.2 ∧
      (GlobalSync.roundG _ _ c' i).2 = (GlobalSync.roundG _ _ c i).2 := by
  classical
  have hv := hpos i
  have hvN : ((c i).1.1).val < N := (c i).1.1.isLt
  have hvS := hoff i
  have hco : ∀ a, (c' a).1.1 = (c' i).1.1 ↔ (c a).1.1 = (c i).1.1 := by
    intro a
    constructor
    · intro h
      have h' : ((c' a).1.1 : Fin N').val = ((c' i).1.1 : Fin N').val := congrArg Fin.val h
      exact Fin.ext (by rw [← hpos a, ← hpos i]; exact h')
    · intro h
      have h' : ((c a).1.1 : Fin N).val = ((c i).1.1 : Fin N).val := congrArg Fin.val h
      exact Fin.ext (by rw [hpos a, hpos i]; exact h')
  have hdeg : (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.degree (c' i).1.1 = (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.degree (c i).1.1 := by
    show ptDeg N' par' (c' i).1.1.val = ptDeg N par (c i).1.1.val
    rw [hv]; exact ptDeg_extend_off hNN' hagree hnew hvN hvS
  have hsnap : (graphAgentSystemG true (ptInst n N' par' hpar' (le_trans hN hNN') hN'n)
        (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c' j).1) i =
      (graphAgentSystemG true (ptInst n N par hpar hN (le_trans hNN' hN'n))
        (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i := by
    simp only [graphAgentSystemG, MobilityMatters.Graphs.AgentsRound.labelledAgentSystemG, Bool.cond_true]
    congr 1
    · rw [hlight i]
    · funext q
      by_cases hq : q.val < (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.degree (c i).1.1
      · have hq' : q.val < (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.degree (c' i).1.1 := by omega
        refine (if_pos hq').trans (Eq.trans ?_ (if_pos hq).symm)
        apply Fin.ext
        show ptRev N' par' (c' i).1.1.val q.val = ptRev N par (c i).1.1.val q.val
        rw [hv]; exact ptRev_extend_off hNN' hagree hnew hvN hvS q.val
      · have hq' : ¬ q.val < (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.degree (c' i).1.1 := by omega
        exact (if_neg hq').trans (if_neg hq).symm
    · exact hlight i
    · funext a
      exact if_congr Iff.rfl rfl (congrArg some (hlight a))
    · congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hco a
    · show some (c' i).1.1.val = some (c i).1.1.val
      rw [hv]
  have hout : ((u.runProgram n).toAlgorithmG
        (ptInst n N' par' hpar' (le_trans hN hNN') hN'n) true).compute
        (c' i).2
        ((graphAgentSystemG true (ptInst n N' par' hpar' (le_trans hN hNN') hN'n)
          (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c' j).1) i) =
      ((u.runProgram n).toAlgorithmG (ptInst n N par hpar hN (le_trans hNN' hN'n)) true).compute
        (c i).2
        ((graphAgentSystemG true (ptInst n N par hpar hN (le_trans hNN' hN'n))
          (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i) := by
    show (u.runProgram n).computeFixed n (c' i).2 _ = (u.runProgram n).computeFixed n (c i).2 _
    rw [hst i, hsnap]
  unfold GlobalSync.roundG MobilityMatters.Common.step
  simp only [Set.mem_univ]
  rw [hout]
  refine ⟨?_, rfl, rfl⟩
  generalize (((u.runProgram n).toAlgorithmG (ptInst n N par hpar hN (le_trans hNN' hN'n))
        true).compute
        (c i).2
        ((graphAgentSystemG true (ptInst n N par hpar hN (le_trans hNN' hN'n))
          (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i)).2.2 = act
  change MobilityMatters.Graphs.AgentsRound.AgentAct (Fin n) at act
  cases act with
  | stay => exact hv
  | leave q =>
    by_cases hq : q.val < (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.degree (c i).1.1
    · have hq' : q.val < (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.degree (c' i).1.1 := by omega
      show (if q.val < (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.degree (c' i).1.1 then
          (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.nbr (c' i).1.1 q else (c' i).1.1).val =
        (if q.val < (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.degree (c i).1.1 then
          (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.nbr (c i).1.1 q else (c i).1.1).val
      refine (congrArg Fin.val (if_pos hq')).trans (Eq.trans ?_ (congrArg Fin.val (if_pos hq)).symm)
      show ptNbr N' par' (c' i).1.1.val q.val = ptNbr N par (c i).1.1.val q.val
      rw [hv]; exact ptNbr_extend_off hNN' hagree hnew hvN hvS q.val
    · have hq' : ¬ q.val < (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.degree (c' i).1.1 := by omega
      show (if q.val < (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.degree (c' i).1.1 then
          (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.nbr (c' i).1.1 q else (c' i).1.1).val =
        (if q.val < (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.degree (c i).1.1 then
          (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.nbr (c i).1.1 q else (c i).1.1).val
      exact (congrArg Fin.val (if_neg hq')).trans (hv.trans (congrArg Fin.val (if_neg hq)).symm)
  | terminate => exact hv

/-- **Indistinguishability on the global run.**  Extending the tree below the nodes of `S` (and
below new nodes) does not change the global run before an agent reaches `S`. -/
theorem ptPosG_extend (u : GraphUniformProgram) (n N N' : ℕ) (par par' : ℕ → ℕ)
    (hpar : ParentOk N par) (hpar' : ParentOk N' par') (hN : 1 ≤ N) (hNN' : N ≤ N')
    (hN'n : N' ≤ n)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    (T : ℕ)
    (havoid : ∀ t < T, ∀ i, (ptPosG u n N par hpar hN (le_trans hNN' hN'n) t i).val ∉ S) :
    ∀ t ≤ T, ∀ i,
      (ptPosG u n N' par' hpar' (le_trans hN hNN') hN'n t i).val =
        (ptPosG u n N par hpar hN (le_trans hNN' hN'n) t i).val := by
  let w := ptInst n N par hpar hN (le_trans hNN' hN'n)
  let w' := ptInst n N' par' hpar' (le_trans hN hNN') hN'n
  let c := GlobalSync.runG w (u.runProgram n)
    (parts_tree_n_agents.initialConf w (u.runProgram n)
      (Nat.max_eq_right (le_trans hN (le_trans hNN' hN'n))))
  let c' := GlobalSync.runG w' (u.runProgram n)
    (parts_tree_n_agents.initialConf w' (u.runProgram n)
      (Nat.max_eq_right (le_trans (le_trans hN hNN') hN'n)))
  have key : ∀ t ≤ T, (∀ i, (c' t i).1.1.val = (c t i).1.1.val) ∧
      (∀ i, (c' t i).1.2 = (c t i).1.2) ∧ (∀ i, (c' t i).2 = (c t i).2) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le ht)
      have hoff : ∀ i, (c t i).1.1.val ∉ S := havoid t (Nat.lt_of_succ_le ht)
      exact ⟨fun i => (roundG_extend u n N N' par par' hpar hpar' hN hNN' hN'n hagree S hnew
          (c t) (c' t) h1 h2 h3 hoff i).1,
        fun i => (roundG_extend u n N N' par par' hpar hpar' hN hNN' hN'n hagree S hnew
          (c t) (c' t) h1 h2 h3 hoff i).2.1,
        fun i => (roundG_extend u n N N' par par' hpar hpar' hN hNN' hN'n hagree S hnew
          (c t) (c' t) h1 h2 h3 hoff i).2.2⟩
  intro t ht i
  exact (key t ht).1 i

open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary in
/-- The revealer's state at the round `t_i = i(i+1)/2` ([Disser2020General] Lemma 4.1, `L = 1`,
team `n`). -/
def RevealStateNG (u : GraphUniformProgram) (n m r i : ℕ) : Prop :=
  ∃ N : ℕ, ∃ par : ℕ → ℕ, ∃ hpar : ParentOk N par, ∃ hN : 1 ≤ N, ∃ hNn : N ≤ n,
    ∃ K : Finset ℕ,
      K.card = r ^ (m - i) ∧
      (∀ x, x < N → lvl par x ≤ i) ∧
      r * N ≤ r * (1 + ∑ j ∈ Finset.range i, r ^ (m - 1 - j)) + n * ∑ j ∈ Finset.range i, j ∧
      (∀ v ∈ K, v < N ∧ lvl par v = i ∧
        ∀ t, t < i * (i + 1) / 2 → ∀ j,
          (ptPosG u n N par hpar hN hNn t j).val ≠ v) ∧
      (∀ v ∈ K, ∀ w ∈ K, ancN par 1 v = ancN par 1 w → v = w)

open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary in
/-- **Stage 0** ([Disser2020General] Algorithm 1 p.7 with `L = 1`): the state at `t_1 = 1`. -/
theorem revealNG_base (u : GraphUniformProgram) (n m r : ℕ) (_hm : 2 ≤ m) (hr : 2 ≤ r)
    (hn : 1 + r ^ (m - 1) ≤ n) :
    RevealStateNG u n m r 1 := by
  have hR : 1 ≤ r ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hpar : ParentOk (1 + r ^ (m - 1)) rnStar := by
    unfold ParentOk
    intro x hx _
    unfold rnStar
    omega
  have hN1 : 1 ≤ 1 + r ^ (m - 1) := by omega
  unfold RevealStateNG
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
    rw [ptPosG_zero] at heq
    omega
  · intro v hv w hw hvw
    rw [Finset.mem_Icc] at hv hw
    unfold ancN at hvw
    rw [rnStar_lvl hv.1, rnStar_lvl hw.1] at hvw
    simpa using hvw

open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary in
/-- **The last stage** ([Disser2020General] Lemma 4.1, Claims 1 and 3, `L = 1`): from the state
at `t_{m-1}`, a tree on exactly `n` nodes of height `m` with a node unvisited before `t_{m-1}`. -/
theorem revealNG_final (u : GraphUniformProgram) (n m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hn1 : 1 ≤ n) (hn : r * (2 + 4 * r ^ (m - 1)) + n * m ^ 2 ≤ 2 * r * n)
    (hst : RevealStateNG u n m r (m - 1)) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < m * (m - 1) / 2 → ∀ i,
        (ptPosG u n n par hpar hn1 le_rfl t i).val ≠ v := by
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
    have hext := ptPosG_extend u n N n par (rnFinParent N v par) hpar hpar' hN (by omega) le_rfl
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

open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary in
/-- The agents in the root branch of `v` at the round `T` (the load `a(v)`). -/
noncomputable def rsgInG (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (T v : ℕ) :
    Finset (Fin (u.runProgram n).agents) :=
  Finset.univ.filter (fun j => (ptPosG u n N par hpar hN hNn T j).val ≠ 0 ∧
    ancN par 1 (ptPosG u n N par hpar hN hNn T j).val = ancN par 1 v)

open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary in
/-- The loads of nodes in pairwise different root branches sum to at most `n`. -/
theorem rsg_load_sumG (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (T : ℕ) (K : Finset ℕ)
    (hdist : ∀ v ∈ K, ∀ w ∈ K, ancN par 1 v = ancN par 1 w → v = w) :
    ∑ v ∈ K, (rsgInG u n N par hpar hN hNn T v).card ≤ n := by
  have hdisj : ∀ v ∈ K, ∀ w ∈ K, v ≠ w →
      Disjoint (rsgInG u n N par hpar hN hNn T v) (rsgInG u n N par hpar hN hNn T w) := by
    intro v hv w hw hvw
    rw [Finset.disjoint_left]
    intro j hjv hjw
    simp only [rsgInG, Finset.mem_filter, Finset.mem_univ, true_and] at hjv hjw
    exact hvw (hdist v hv w hw (hjv.2.symm.trans hjw.2))
  calc ∑ v ∈ K, (rsgInG u n N par hpar hN hNn T v).card
        = (K.biUnion (rsgInG u n N par hpar hN hNn T)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = n := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.max_eq_right (le_trans hN hNn)

open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary in
/-- **Claim 2** for one node `v`: an agent outside the branch of `v` at `T` needs `D` rounds to
reach a node of level `D` in that branch, and the `a(v)` agents inside visit at most `(D - 1) a(v)`
nodes in the rounds `T + 1, …, T + D - 1`; so one of more than `(D - 1) a(v)` such nodes is
unvisited before `T + D`. -/
theorem rsg_leafG (u : GraphUniformProgram) (n N N' : ℕ) (par p : ℕ → ℕ)
    (hpar : ParentOk N par) (hp : ParentOk N' p) (hN : 1 ≤ N) (hNn : N ≤ n) (hN'1 : 1 ≤ N')
    (hN'n : N' ≤ n) (hag : ∀ x, 1 ≤ x → x < N → p x = par x) (T D : ℕ)
    (hext : ∀ t ≤ T, ∀ j, (ptPosG u n N' p hp hN'1 hN'n t j).val =
      (ptPosG u n N par hpar hN hNn t j).val)
    (v : ℕ) (F : Finset ℕ)
    (hFc : (D - 1) * (rsgInG u n N par hpar hN hNn T v).card < F.card)
    (hFx : ∀ x ∈ F, N ≤ x ∧ lvl p x = D ∧ ancN p 1 x = ancN par 1 v) :
    ∃ x ∈ F, ∀ t, t < T + D → ∀ j, (ptPosG u n N' p hp hN'1 hN'n t j).val ≠ x := by
  have hVis : ((Finset.Ico (T + 1) (T + D) ×ˢ rsgInG u n N par hpar hN hNn T v).image
      (fun q => (ptPosG u n N' p hp hN'1 hN'n q.1 q.2).val)).card < F.card := by
    calc _ ≤ (Finset.Ico (T + 1) (T + D) ×ˢ rsgInG u n N par hpar hN hNn T v).card :=
          Finset.card_image_le
      _ = (T + D - (T + 1)) * (rsgInG u n N par hpar hN hNn T v).card := by
          rw [Finset.card_product, Nat.card_Ico]
      _ ≤ (D - 1) * (rsgInG u n N par hpar hN hNn T v).card :=
          Nat.mul_le_mul_right _ (by omega)
      _ < F.card := hFc
  by_contra hno
  push Not at hno
  refine absurd (Finset.card_le_card ?_) (not_le.2 hVis)
  intro x hx
  obtain ⟨hxN, hxl, hxB⟩ := hFx x hx
  obtain ⟨t, ht, j, hj⟩ := hno x hx
  have htT : T < t := by
    by_contra h
    push Not at h
    have e := hext t h j
    have hlt := (ptPosG u n N par hpar hN hNn t j).isLt
    omega
  have hjin : j ∈ rsgInG u n N par hpar hN hNn T v := by
    by_contra hjn
    simp only [rsgInG, Finset.mem_filter, Finset.mem_univ, true_and] at hjn
    have hp0 : rsgPot p (ancN par 1 v) (ptPosG u n N' p hp hN'1 hN'n T j).val = 0 := by
      have e := hext T le_rfl j
      have hlt := (ptPosG u n N par hpar hN hNn T j).isLt
      unfold rsgPot
      rw [ite_eq_right]
      rintro ⟨h0, hB⟩
      apply hjn
      rw [e] at h0 hB
      rw [rsg_anc_ext hpar hag 1 _ hlt] at hB
      exact ⟨h0, hB⟩
    have hd : ∀ d, rsgPot p (ancN par 1 v)
        (ptPosG u n N' p hp hN'1 hN'n (T + d) j).val ≤ d := by
      intro d
      induction d with
      | zero => rw [Nat.add_zero, hp0]
      | succ d ih =>
        have hs := rsg_pot_step hp (ancN par 1 v)
          (ptPosG u n N' p hp hN'1 hN'n (T + d) j).isLt
          (ptPosG u n N' p hp hN'1 hN'n (T + d + 1) j).isLt
          (ptPosG_step u n N' p hp hN'1 hN'n (T + d) j)
        rw [← Nat.add_assoc]
        omega
    have h1 := hd (t - T)
    rw [Nat.add_sub_cancel' htT.le, hj] at h1
    have h2 : rsgPot p (ancN par 1 v) x = D := by
      unfold rsgPot
      rw [ite_eq_left ⟨by omega, hxB⟩, hxl]
    omega
  exact Finset.mem_image.2 ⟨(t, j), Finset.mem_product.2
    ⟨Finset.mem_Ico.2 ⟨htT, ht⟩, hjin⟩, hj⟩

open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary in
/-- **One stage of the revealer** ([Disser2020General] Algorithm 1 p.7, Claim 2 p.8, `L = 1`): the
state at `t_i` gives the state at `t_{i+1}`. -/
theorem revealNG_stage (u : GraphUniformProgram) (n m r i : ℕ) (hr : 2 ≤ r) (hi : 1 ≤ i)
    (him : i + 2 ≤ m) (_hn1 : 1 ≤ n)
    (hn : r * (2 + 4 * r ^ (m - 1)) + n * m ^ 2 ≤ 2 * r * n)
    (hst : RevealStateNG u n m r i) :
    RevealStateNG u n m r (i + 1) := by
  obtain ⟨N, par, hpar, hN, hNn, K, hK, hlvl, hsize, hKv, hdist⟩ := hst
  have hsumK := rsg_load_sumG u n N par hpar hN hNn (i * (i + 1) / 2) K hdist
  have hs1 : 1 ≤ r ^ (m - 1 - i) := Nat.one_le_pow _ _ (by omega)
  have hKs : K.card = r * r ^ (m - 1 - i) := by
    rw [hK, ← pow_succ']; congr 1; omega
  obtain ⟨S, hSK, hSc, hSb⟩ := rsg_least_loaded
    (fun v => (rsgInG u n N par hpar hN hNn (i * (i + 1) / 2) v).card)
    (r ^ (m - 1 - i)) K (by
      rw [hKs]
      calc r ^ (m - 1 - i) ≤ 2 * r ^ (m - 1 - i) := by omega
        _ ≤ r * r ^ (m - 1 - i) := Nat.mul_le_mul_right _ hr)
  have hrS : r * ∑ v ∈ S, (rsgInG u n N par hpar hN hNn (i * (i + 1) / 2) v).card ≤ n := by
    have h1 : r ^ (m - 1 - i) *
        (r * ∑ v ∈ S, (rsgInG u n N par hpar hN hNn (i * (i + 1) / 2) v).card) ≤
        r ^ (m - 1 - i) * n := by
      calc _ = K.card * ∑ v ∈ S, (rsgInG u n N par hpar hN hNn (i * (i + 1) / 2) v).card := by
            rw [hKs, Nat.mul_left_comm, Nat.mul_assoc]
        _ ≤ _ := hSb
        _ ≤ _ := Nat.mul_le_mul_left _ hsumK
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  obtain ⟨N', p, hp, hN'eq, hag, hnew, hlvp, hF⟩ :=
    rsg_attach hpar i hi
      (fun v => i * (rsgInG u n N par hpar hN hNn (i * (i + 1) / 2) v).card + 1)
      (fun x hx => le_trans (hlvl x hx) (Nat.le_add_right _ _)) S
      (fun v hv => ⟨(hKv v (hSK hv)).1, (hKv v (hSK hv)).2.1⟩)
  have hsumS : ∑ v ∈ S, (i * (rsgInG u n N par hpar hN hNn (i * (i + 1) / 2) v).card + 1) =
      i * ∑ v ∈ S, (rsgInG u n N par hpar hN hNn (i * (i + 1) / 2) v).card +
        r ^ (m - 1 - i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hSc, smul_eq_mul,
      Nat.mul_one]
  have hNN' : N ≤ N' := by rw [hN'eq]; omega
  obtain ⟨hsize', hN'n⟩ := rsg_stage_size (N' := N') hr him hn rfl hrS hsize
    (by rw [hN'eq, hsumS])
  have hN'1 : 1 ≤ N' := le_trans hN hNN'
  have hext := ptPosG_extend u n N N' par p hpar hp hN hNN' hN'n hag S hnew
    (i * (i + 1) / 2) (fun t ht j hmem => (hKv _ (hSK hmem)).2.2 t ht j rfl)
  have hTT := rsg_tri_step i
  have hleaf : ∀ v ∈ S, ∃ x, (N ≤ x ∧ x < N' ∧ lvl p x = i + 1 ∧
      ancN p 1 x = ancN par 1 v) ∧
      ∀ t, t < (i + 1) * (i + 1 + 1) / 2 → ∀ j,
        (ptPosG u n N' p hp hN'1 hN'n t j).val ≠ x := by
    intro v hv
    obtain ⟨F, hFc, hFx⟩ := hF v hv
    obtain ⟨x, hxF, hx⟩ := rsg_leafG u n N N' par p hpar hp hN hNn hN'1 hN'n hag
      (i * (i + 1) / 2) (i + 1) hext v F (by rw [hFc, Nat.add_sub_cancel]; omega)
      (fun x hx => ⟨(hFx x hx).1, (hFx x hx).2.2.1, (hFx x hx).2.2.2⟩)
    exact ⟨x, hFx x hxF, by rw [hTT]; exact hx⟩
  classical
  have hg := fun v (hv : v ∈ S) => Classical.choose_spec (hleaf v hv)
  let g : ℕ → ℕ := fun v => if h : v ∈ S then Classical.choose (hleaf v h) else 0
  have hgv : ∀ v (hv : v ∈ S), g v = Classical.choose (hleaf v hv) := fun v hv => by
    simp [g, hv]
  have hganc : ∀ v ∈ S, ancN p 1 (g v) = ancN par 1 v := fun v hv => by
    rw [hgv v hv]; exact (hg v hv).1.2.2.2
  have hinj : Set.InjOn g S := by
    intro v hv w hw hvw
    exact hdist v (hSK hv) w (hSK hw)
      ((hganc v hv).symm.trans ((congrArg (ancN p 1) hvw).trans (hganc w hw)))
  refine ⟨N', p, hp, hN'1, hN'n, S.image g, ?_, ?_, hsize', ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hSc]
    congr 1; omega
  · exact hlvp
  · intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    rw [hgv v hv]
    exact ⟨(hg v hv).1.2.1, (hg v hv).1.2.2.1, (hg v hv).2⟩
  · intro v' hv' w' hw' hvw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    rw [hganc v hv, hganc w hw] at hvw
    rw [hdist v (hSK hv) w (hSK hw) hvw]

open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary in
/-- The size hypothesis of the stages for `r = m²` and `n ≥ 4 (m²)^m`. -/
theorem reveal_hypG (m n : ℕ) (hm : 3 ≤ m) (hn : 4 * (m ^ 2) ^ m ≤ n) :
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

open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary in
/-- **The revealer's tree** ([Disser2020General] Lemma 4.1, `L = 1`): height `m`, exactly `n`
nodes, and a node unvisited in every round before `m(m-1)/2`. -/
theorem reveal_adversary_G_aux (u : GraphUniformProgram) (m n : ℕ) (hm : 3 ≤ m)
    (hn : 4 * (m ^ 2) ^ m ≤ n) (hn1 : 1 ≤ n) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < m * (m - 1) / 2 → ∀ i,
        (ptPosG u n n par hpar hn1 le_rfl t i).val ≠ v := by
  obtain ⟨hbase, hstage⟩ := reveal_hypG m n hm hn
  have hr2 : 2 ≤ m ^ 2 := by
    have := Nat.pow_le_pow_left hm 2
    simp at this
    omega
  have hall : ∀ i, 1 ≤ i → i ≤ m - 1 → RevealStateNG u n m (m ^ 2) i := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro _ him
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        exact revealNG_base u n m (m ^ 2) (by omega) hr2 hbase
      · exact revealNG_stage u n m (m ^ 2) i hr2 hpos (by omega) hn1 hstage
          (ih hpos (by omega))
  exact revealNG_final u n m (m ^ 2) (by omega) hr2 hn1 hstage (hall (m - 1) (by omega) le_rfl)

/-- [Disser2020General] Lemma 4.1 with `L = 1` (the proof of Thm 2.5, p.10), against the global
run: for `m ≥ 3` and `n ≥ 4 (m²)^m` a tree on `n` nodes of height `m` with a node unvisited before
the round `m(m-1)/2`. -/
theorem reveal_adversary_G (u : GraphUniformProgram) (m n : ℕ) (hm : 3 ≤ m)
    (hn : 4 * (m ^ 2) ^ m ≤ n) (hn1 : 1 ≤ n) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < m * (m - 1) / 2 → ∀ i,
        (ptPosG u n n par hpar hn1 le_rfl t i).val ≠ v := by
  exact reveal_adversary_G_aux u m n hm hn hn1

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealG
