module

public import MobilityMatters.Assemble.GraphAgents.GlobalSync
public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.ParentTreeK
public import MobilityMatters.Survey.CollaborativeExploration.TreeGlobal.RevealStage

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: the revealer of [Disser2020General] Lemma 4.1 against the global run

Subtask of hub task 1526 (follow-up F1 of #362).  `reveal_adversary_KG` is
`TreeGlobalReveal.reveal_adversary_K` (TreeGlobal/RevealGeneral.lean) with the positions of the
**global synchronous run** `GlobalSync.runG` (`ptPosKG`) in place of the co-located run
(`TreeGlobalParentTree.ptPosK`): since hub task 362 `model_tree_global` admits only runs that
follow the global view.

Route.  The run lemmas of `TreeGlobal/ParentTreeK.lean` are restated for the global run:
`look_oldG` (the global snapshot of an agent off `S` is unchanged when the tree is extended below
`S`, provided **every** agent's position and light agree: the global `others` reads every agent's
light, so the hypothesis on all lights covers it and the co-location split of `look_old` is only
needed for the perceived count), `round_oldG`, `ptPosKG_zero`, `ptPosKG_step` (from
`GlobalSync.runG_succ_pos`) and `ptPosKG_extend` (the simulation of the two global runs, over the
whole team: before `T` no agent is in `S`).  The ptPosK-dependent part of the chain
`RevealState`/`RevealStage`/`RevealGeneral` is restated over `ptPosKG` (`RevealStateG`,
`rs_lvl_pos_leG`, `reveal_baseG`, `reveal_finalG`, `rstInG`, `rst_load_sumG`, `rst_leafG`,
`reveal_stageG`, proofs copied with `ptPosK` replaced); the tree and size lemmas are reused.

| source | Lean name | status |
|---|---|---|
| Sect. 3 pp.5-6 / Lemma 4.1: indistinguishability for the global run | `ptPosKG_extend` (via `look_oldG`, `round_oldG`) | PROVED |
| Algorithm 1 p.7 stage 0, stages, last stage | `reveal_baseG`, `reveal_stageG`, `reveal_finalG` | PROVED |
| [Disser2020General] Lemma 4.1 against the global run | `reveal_adversary_KG` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeGlobalRevealG

open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalParentTree
open MobilityMatters.Assemble.GraphAgents

/-- The node of agent `i` in round `t` of the **global synchronous run** of `u` with `k` agents on
the parent-array tree `par` (the global counterpart of `ptPosK`). -/
noncomputable def ptPosKG (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) (t : ℕ)
    (i : Fin (u.runProgram k).agents) : Fin N :=
  (GlobalSync.runG (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)
    (parts_tree_global.initialConf (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)
      (Nat.max_eq_right hk)) t i).1.1

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- The global snapshot of an agent off `S` is unchanged by extending the tree below `S`, when
every agent's position and light agree (the global view reads all lights). -/
theorem look_oldG (u : GraphUniformProgram) (n N N' k : ℕ) (par par' : ℕ → ℕ)
    (hpar : ParentOk N par) (hpar' : ParentOk N' par') (hN : 1 ≤ N) (hN' : 1 ≤ N') (hNN' : N ≤ N')
    (hNn : N ≤ n) (hN'n : N' ≤ n) (hk : 1 ≤ k)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    (c' : GraphAgentConf (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k))
    (c : GraphAgentConf (ptInstK n N k par hpar hN hNn hk) (u.runProgram k))
    (hpos : ∀ j, (c' j).1.1.val = (c j).1.1.val) (hlight : ∀ j, (c' j).1.2 = (c j).1.2)
    (i : Fin (u.runProgram k).agents) (hS : (c i).1.1.val ∉ S) :
    ((graphAgentSystemG true (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c' j).1) i :
          AgentSnap (Fin (u.runProgram k).agents) ((u.runProgram k).Mem n) (Fin n) ℕ ℕ) =
      (graphAgentSystemG true (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i := by
  have hv := (c i).1.1.isLt
  have hpos_iff : ∀ a, (c' a).1.1 = (c' i).1.1 ↔ (c a).1.1 = (c i).1.1 := by
    intro a
    exact ⟨fun h => Fin.ext ((hpos a).symm.trans ((congrArg Fin.val h).trans (hpos i))),
      fun h => Fin.ext ((hpos a).trans ((congrArg Fin.val h).trans (hpos i).symm))⟩
  have hdeg : (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 = (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1 := by
    show ptDeg N' par' (c' i).1.1.val = ptDeg N par (c i).1.1.val
    rw [hpos]; exact ptDeg_old hNN' hagree S hnew hv hS
  simp only [graphAgentSystemG, labelledAgentSystemG, Bool.cond_true]
  congr 1
  · rw [hlight]
  · funext q
    by_cases hq : q.val < (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1
    · have hq' : q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 := by omega
      refine (if_pos hq').trans (Eq.trans ?_ (if_pos hq).symm)
      apply Fin.ext
      show ptRev N' par' (c' i).1.1.val q.val = ptRev N par (c i).1.1.val q.val
      rw [hpos]; exact ptRev_old hNN' hagree S hnew hv hS q.val
    · have hq' : ¬ q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 := by omega
      exact (if_neg hq').trans (if_neg hq).symm
  · exact hlight i
  · funext a
    rw [hlight a]
    split_ifs <;> rfl
  · congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpos_iff a
  · show some (c' i).1.1.val = some (c i).1.1.val
    rw [hpos]

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- One round of the global run is unchanged by extending the tree below `S`, when no agent is in
`S` and every agent's position, light and state agree. -/
theorem round_oldG (u : GraphUniformProgram) (n N N' k : ℕ) (par par' : ℕ → ℕ)
    (hpar : ParentOk N par) (hpar' : ParentOk N' par') (hN : 1 ≤ N) (hN' : 1 ≤ N') (hNN' : N ≤ N')
    (hNn : N ≤ n) (hN'n : N' ≤ n) (hk : 1 ≤ k)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    (c' : GraphAgentConf (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k))
    (c : GraphAgentConf (ptInstK n N k par hpar hN hNn hk) (u.runProgram k))
    (hpos : ∀ j, (c' j).1.1.val = (c j).1.1.val) (hlight : ∀ j, (c' j).1.2 = (c j).1.2)
    (hst : ∀ j, (c' j).2 = (c j).2) (hS : ∀ j, (c j).1.1.val ∉ S) (i : Fin (u.runProgram k).agents) :
    (GlobalSync.roundG (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k) c' i).1.1.val =
        (GlobalSync.roundG (ptInstK n N k par hpar hN hNn hk) (u.runProgram k) c i).1.1.val ∧
      (GlobalSync.roundG (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k) c' i).1.2 =
        (GlobalSync.roundG (ptInstK n N k par hpar hN hNn hk) (u.runProgram k) c i).1.2 ∧
      (GlobalSync.roundG (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k) c' i).2 =
        (GlobalSync.roundG (ptInstK n N k par hpar hN hNn hk) (u.runProgram k) c i).2 := by
  have hl := look_oldG u n N N' k par par' hpar hpar' hN hN' hNN' hNn hN'n hk hagree S hnew c' c
    hpos hlight i (hS i)
  have hout : ((u.runProgram k).toAlgorithmG (ptInstK n N' k par' hpar' hN' hN'n hk) true).compute
      (c' i).2
      ((graphAgentSystemG true (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c' j).1) i) =
      ((u.runProgram k).toAlgorithmG (ptInstK n N k par hpar hN hNn hk) true).compute (c i).2
      ((graphAgentSystemG true (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i) := by
    show (u.runProgram k).computeFixed n (c' i).2 _ = (u.runProgram k).computeFixed n (c i).2 _
    rw [hst i, hl]
  simp only [GlobalSync.roundG, Common.step, Set.mem_univ]
  rw [hout]
  refine ⟨?_, rfl, rfl⟩
  generalize (((u.runProgram k).toAlgorithmG (ptInstK n N k par hpar hN hNn hk) true).compute
      (c i).2
      ((graphAgentSystemG true (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i)).2.2 = a
  cases a with
  | stay => exact hpos i
  | leave q =>
    have hdeg : (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 = (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1 := by
      show ptDeg N' par' (c' i).1.1.val = ptDeg N par (c i).1.1.val
      rw [hpos i]; exact ptDeg_old hNN' hagree S hnew (c i).1.1.isLt (hS i)
    by_cases hq : q.val < (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1
    · have hq' : q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 := by omega
      show (if q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 then
          (ptInstK n N' k par' hpar' hN' hN'n hk).G.nbr (c' i).1.1 q else (c' i).1.1).val =
        (if q.val < (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1 then
          (ptInstK n N k par hpar hN hNn hk).G.nbr (c i).1.1 q else (c i).1.1).val
      refine (congrArg Fin.val (if_pos hq')).trans (Eq.trans ?_ (congrArg Fin.val (if_pos hq)).symm)
      show ptNbr N' par' (c' i).1.1.val q.val = ptNbr N par (c i).1.1.val q.val
      rw [hpos i]; exact ptNbr_old hNN' hagree S hnew (c i).1.1.isLt (hS i) q.val
    · have hq' : ¬ q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 := by omega
      show (if q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 then
          (ptInstK n N' k par' hpar' hN' hN'n hk).G.nbr (c' i).1.1 q else (c' i).1.1).val =
        (if q.val < (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1 then
          (ptInstK n N k par hpar hN hNn hk).G.nbr (c i).1.1 q else (c i).1.1).val
      exact (congrArg Fin.val (if_neg hq')).trans ((hpos i).trans (congrArg Fin.val (if_neg hq)).symm)
  | terminate => exact hpos i

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- Every agent starts at the root. -/
theorem ptPosKG_zero (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k)
    (i : Fin (u.runProgram k).agents) :
    (ptPosKG u n N k par hpar hN hNn hk 0 i).val = 0 := by
  rfl

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- One round of the global run: stay, move to a child, or move to the parent. -/
theorem ptPosKG_step (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) (t : ℕ)
    (i : Fin (u.runProgram k).agents) :
    (ptPosKG u n N k par hpar hN hNn hk (t + 1) i).val =
        (ptPosKG u n N k par hpar hN hNn hk t i).val ∨
      (1 ≤ (ptPosKG u n N k par hpar hN hNn hk (t + 1) i).val ∧
        par (ptPosKG u n N k par hpar hN hNn hk (t + 1) i).val =
          (ptPosKG u n N k par hpar hN hNn hk t i).val) ∨
      (1 ≤ (ptPosKG u n N k par hpar hN hNn hk t i).val ∧
        par (ptPosKG u n N k par hpar hN hNn hk t i).val =
          (ptPosKG u n N k par hpar hN hNn hk (t + 1) i).val) := by
  rcases GlobalSync.runG_succ_pos (ptInstK n N k par hpar hN hNn hk) (u.runProgram k) _ t i with
    h | ⟨q, h⟩
  · exact Or.inl (congrArg Fin.val h)
  · have e : (ptPosKG u n N k par hpar hN hNn hk (t + 1) i).val =
        ptNbr N par (ptPosKG u n N k par hpar hN hNn hk t i).val q.val :=
      congrArg Fin.val h
    rw [e]
    exact ptNbr_cases N par _ q.val

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- **Indistinguishability on the global run.**  Extending the tree below the nodes of `S` (and
below new nodes) does not change the global run before any agent reaches `S`: the hypothesis
ranges over the whole team, since every agent reads every agent's light. -/
theorem ptPosKG_extend (u : GraphUniformProgram) (n N N' k : ℕ) (par par' : ℕ → ℕ)
    (hpar : ParentOk N par) (hpar' : ParentOk N' par') (hN : 1 ≤ N) (hNN' : N ≤ N')
    (hN'n : N' ≤ n) (hk : 1 ≤ k)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    (T : ℕ)
    (havoid : ∀ t < T, ∀ i, (ptPosKG u n N k par hpar hN (le_trans hNN' hN'n) hk t i).val ∉ S) :
    ∀ t ≤ T, ∀ i,
      (ptPosKG u n N' k par' hpar' (le_trans hN hNN') hN'n hk t i).val =
        (ptPosKG u n N k par hpar hN (le_trans hNN' hN'n) hk t i).val := by
  have key : ∀ t ≤ T, ∀ i,
      (GlobalSync.runG (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk) (u.runProgram k)
        (parts_tree_global.initialConf (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).1.1.val =
        (GlobalSync.runG (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk) (u.runProgram k)
        (parts_tree_global.initialConf (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).1.1.val ∧
      (GlobalSync.runG (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk) (u.runProgram k)
        (parts_tree_global.initialConf (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).1.2 =
        (GlobalSync.runG (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk) (u.runProgram k)
        (parts_tree_global.initialConf (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).1.2 ∧
      (GlobalSync.runG (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk) (u.runProgram k)
        (parts_tree_global.initialConf (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).2 =
        (GlobalSync.runG (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk) (u.runProgram k)
        (parts_tree_global.initialConf (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).2 := by
    intro t
    induction t with
    | zero => intro _ i; exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      intro ht i
      have ih' := ih (by omega)
      exact round_oldG u n N N' k par par' hpar hpar' hN (le_trans hN hNN') hNN'
        (le_trans hNN' hN'n) hN'n hk hagree S hnew _ _ (fun j => (ih' j).1) (fun j => (ih' j).2.1)
        (fun j => (ih' j).2.2) (fun j => havoid t (by omega) j) i
  intro t ht i
  exact (key t ht i).1

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- The revealer's state at the round `t_i = L i(i+1)/2` ([Disser2020General] Lemma 4.1). -/
def RevealStateG (u : GraphUniformProgram) (n k L m r i : ℕ) (hk : 1 ≤ k) : Prop :=
  ∃ N : ℕ, ∃ par : ℕ → ℕ, ∃ hpar : ParentOk N par, ∃ hN : 1 ≤ N, ∃ hNn : N ≤ n,
    ∃ K : Finset ℕ,
      K.card = r ^ (m - i) ∧
      (∀ x, x < N → lvl par x ≤ L * i) ∧
      r * N ≤ r * (1 + L * ∑ j ∈ Finset.range i, r ^ (m - 1 - j)) +
        L * k * ∑ j ∈ Finset.range i, (j + 1) ∧
      (∀ v ∈ K, v < N ∧ lvl par v = L * i ∧
        ∀ t, t < L * (i * (i + 1) / 2) → ∀ j,
          (ptPosKG u n N k par hpar hN hNn hk t j).val ≠ v) ∧
      (∀ v ∈ K, ∀ w ∈ K, ancAt par 1 v = ancAt par 1 w → v = w)

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- An agent's level in the canonical run is at most the round number. -/
theorem rs_lvl_pos_leG (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) :
    ∀ t i, lvl par (ptPosKG u n N k par hpar hN hNn hk t i).val ≤ t := by
  intro t
  induction t with
  | zero =>
    intro i
    exact le_of_eq (by rw [ptPosKG_zero, lvl_zero])
  | succ t ih =>
    intro i
    rcases ptPosKG_step u n N k par hpar hN hNn hk t i with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]
      exact Nat.le_succ_of_le (ih i)
    · have hl := lvl_of_lt h1
        (hpar _ h1 (ptPosKG u n N k par hpar hN hNn hk (t + 1) i).isLt)
      rw [hl, h2]
      have := ih i
      omega
    · have hl := lvl_of_lt h1
        (hpar _ h1 (ptPosKG u n N k par hpar hN hNn hk t i).isLt)
      rw [h2] at hl
      have := ih i
      omega

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- **Stage 0** ([Disser2020General] Algorithm 1 p.7, the initial star of paths): the state at
`t_1 = L`. -/
theorem reveal_baseG (u : GraphUniformProgram) (n k L m r : ℕ) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (_hm : 2 ≤ m) (hr : 2 ≤ r)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n) :
    RevealStateG u n k L m r 1 hk := by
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
  unfold RevealStateG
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
    have hle := rs_lvl_pos_leG u n _ k _ hpar hN1 hNn hk t j
    rw [heq, hlv] at hle
    omega
  · intro v hv w hw hvw
    rw [Finset.mem_Icc] at hv hw
    unfold ancAt at hvw
    rw [hlvK v hv.1 hv.2, hlvK w hw.1 hw.2, rsBase_iter _ (L - 1) v (by omega),
      rsBase_iter _ (L - 1) w (by omega)] at hvw
    omega

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- **The last stage** ([Disser2020General] Lemma 4.1, Claims 1 and 3): from the state at
`t_{m-1}`, a tree on exactly `n` nodes of height `L m` with a node unvisited before `t_{m-1}`. -/
theorem reveal_finalG (u : GraphUniformProgram) (n k L m r : ℕ) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (hm : 2 ≤ m) (hr : 2 ≤ r) (hn1 : 1 ≤ n)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n)
    (hst : RevealStateG u n k L m r (m - 1) hk) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = L * m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < L * (m * (m - 1) / 2) → ∀ i,
        (ptPosKG u n n k par hpar hn1 le_rfl hk t i).val ≠ v := by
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
    have hext := ptPosKG_extend u n N n k par (rsFinParent N L v par) hpar hpar' hN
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

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- The agents in the root branch of `v` at the round `T` (the load `a(v)`). -/
noncomputable def rstInG (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par)
    (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) (T v : ℕ) :
    Finset (Fin (u.runProgram k).agents) :=
  Finset.univ.filter (fun j => (ptPosKG u n N k par hpar hN hNn hk T j).val ≠ 0 ∧
    ancAt par 1 (ptPosKG u n N k par hpar hN hNn hk T j).val = ancAt par 1 v)

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- The loads of nodes in pairwise different root branches sum to at most `k`. -/
theorem rst_load_sumG (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) (T : ℕ) (K : Finset ℕ)
    (hdist : ∀ v ∈ K, ∀ w ∈ K, ancAt par 1 v = ancAt par 1 w → v = w) :
    ∑ v ∈ K, (rstInG u n N k par hpar hN hNn hk T v).card ≤ k := by
  have hdisj : ∀ v ∈ K, ∀ w ∈ K, v ≠ w →
      Disjoint (rstInG u n N k par hpar hN hNn hk T v) (rstInG u n N k par hpar hN hNn hk T w) := by
    intro v hv w hw hvw
    rw [Finset.disjoint_left]
    intro j hjv hjw
    simp only [rstInG, Finset.mem_filter, Finset.mem_univ, true_and] at hjv hjw
    exact hvw (hdist v hv w hw (hjv.2.symm.trans hjw.2))
  calc ∑ v ∈ K, (rstInG u n N k par hpar hN hNn hk T v).card
        = (K.biUnion (rstInG u n N k par hpar hN hNn hk T)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = k := by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.max_eq_right hk

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- **Claim 2** for one node `v`: an agent outside the branch of `v` at `T` needs `D` rounds to
reach a node of level `D` in that branch, and the `a(v)` agents inside visit at most `D a(v)` nodes
in the rounds `T + 1, …, T + D - 1`; so one of `D a(v) + 1` such nodes is unvisited before
`T + D`. -/
theorem rst_leafG (u : GraphUniformProgram) (n N N' k : ℕ) (par p : ℕ → ℕ)
    (hpar : ParentOk N par) (hp : ParentOk N' p) (hN : 1 ≤ N) (hNn : N ≤ n) (hN'1 : 1 ≤ N')
    (hN'n : N' ≤ n) (hk : 1 ≤ k) (hag : ∀ x, 1 ≤ x → x < N → p x = par x) (T D : ℕ)
    (hext : ∀ t ≤ T, ∀ j, (ptPosKG u n N' k p hp hN'1 hN'n hk t j).val =
      (ptPosKG u n N k par hpar hN hNn hk t j).val)
    (v : ℕ) (F : Finset ℕ)
    (hFc : D * (rstInG u n N k par hpar hN hNn hk T v).card < F.card)
    (hFx : ∀ x ∈ F, N ≤ x ∧ lvl p x = D ∧ ancAt p 1 x = ancAt par 1 v) :
    ∃ x ∈ F, ∀ t, t < T + D → ∀ j, (ptPosKG u n N' k p hp hN'1 hN'n hk t j).val ≠ x := by
  have hVis : ((Finset.Ico (T + 1) (T + D) ×ˢ rstInG u n N k par hpar hN hNn hk T v).image
      (fun q => (ptPosKG u n N' k p hp hN'1 hN'n hk q.1 q.2).val)).card < F.card := by
    calc _ ≤ (Finset.Ico (T + 1) (T + D) ×ˢ rstInG u n N k par hpar hN hNn hk T v).card :=
          Finset.card_image_le
      _ = (T + D - (T + 1)) * (rstInG u n N k par hpar hN hNn hk T v).card := by
          rw [Finset.card_product, Nat.card_Ico]
      _ ≤ D * (rstInG u n N k par hpar hN hNn hk T v).card := Nat.mul_le_mul_right _ (by omega)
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
    have hlt := (ptPosKG u n N k par hpar hN hNn hk t j).isLt
    omega
  have hjin : j ∈ rstInG u n N k par hpar hN hNn hk T v := by
    by_contra hjn
    simp only [rstInG, Finset.mem_filter, Finset.mem_univ, true_and] at hjn
    have hp0 : rstPot p (ancAt par 1 v) (ptPosKG u n N' k p hp hN'1 hN'n hk T j).val = 0 := by
      have e := hext T le_rfl j
      have hlt := (ptPosKG u n N k par hpar hN hNn hk T j).isLt
      unfold rstPot
      rw [ite_eq_right]
      rintro ⟨h0, hB⟩
      apply hjn
      rw [e] at h0 hB
      rw [rst_anc_ext hpar hag 1 _ hlt] at hB
      exact ⟨h0, hB⟩
    have hd : ∀ d, rstPot p (ancAt par 1 v)
        (ptPosKG u n N' k p hp hN'1 hN'n hk (T + d) j).val ≤ d := by
      intro d
      induction d with
      | zero => rw [Nat.add_zero, hp0]
      | succ d ih =>
        have hs := rst_pot_step hp (ancAt par 1 v)
          (ptPosKG u n N' k p hp hN'1 hN'n hk (T + d) j).isLt
          (ptPosKG u n N' k p hp hN'1 hN'n hk (T + d + 1) j).isLt
          (ptPosKG_step u n N' k p hp hN'1 hN'n hk (T + d) j)
        rw [← Nat.add_assoc]
        omega
    have h1 := hd (t - T)
    rw [Nat.add_sub_cancel' htT.le, hj] at h1
    have h2 : rstPot p (ancAt par 1 v) x = D := by
      unfold rstPot
      rw [ite_eq_left ⟨by omega, hxB⟩, hxl]
    omega
  exact Finset.mem_image.2 ⟨(t, j), Finset.mem_product.2
    ⟨Finset.mem_Ico.2 ⟨htT, ht⟩, hjin⟩, hj⟩

open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal MobilityMatters.Graphs.AgentsRound in
/-- **One stage of the revealer** ([Disser2020General] Algorithm 1 p.7, Claim 2 p.8): the state at
`t_i` gives the state at `t_{i+1}`. -/
theorem reveal_stageG (u : GraphUniformProgram) (n k L m r i : ℕ) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (hr : 2 ≤ r) (hi : 1 ≤ i) (him : i + 2 ≤ m)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n)
    (hst : RevealStateG u n k L m r i hk) :
    RevealStateG u n k L m r (i + 1) hk := by
  obtain ⟨N, par, hpar, hN, hNn, K, hK, hlvl, hsize, hKv, hdist⟩ := hst
  have hsumK := rst_load_sumG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) K hdist
  have hs1 : 1 ≤ r ^ (m - 1 - i) := Nat.one_le_pow _ _ (by omega)
  have hKs : K.card = r * r ^ (m - 1 - i) := by
    rw [hK, ← pow_succ']; congr 1; omega
  obtain ⟨S, hSK, hSc, hSb⟩ := rst_least_loaded
    (fun v => (rstInG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card)
    (r ^ (m - 1 - i)) K (by rw [hKs]; nlinarith)
  have hrS : r * ∑ v ∈ S, (rstInG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card
      ≤ k := by
    have h1 : r ^ (m - 1 - i) *
        (r * ∑ v ∈ S, (rstInG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card) ≤
        r ^ (m - 1 - i) * k := by
      calc _ = K.card * ∑ v ∈ S,
              (rstInG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card := by
            rw [hKs]; ring
        _ ≤ _ := hSb
        _ ≤ _ := Nat.mul_le_mul_left _ hsumK
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hLi : 1 ≤ L * i := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨N', p, hp, hN'eq, hag, hnew, hlvp, hF⟩ :=
    rst_attach hpar L (L * i) hL hLi
      (fun v => (L * i + L) * (rstInG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card
        + 1)
      (fun x hx => le_trans (hlvl x hx) (Nat.le_add_right _ _)) S
      (fun v hv => ⟨(hKv v (hSK hv)).1, (hKv v (hSK hv)).2.1⟩)
  have hsumS : ∑ v ∈ S, (L - 1 + ((L * i + L) *
      (rstInG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card + 1)) =
      r ^ (m - 1 - i) * L + L * (i + 1) *
        ∑ v ∈ S, (rstInG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card := by
    rw [Finset.sum_congr rfl (fun v _ => show L - 1 + ((L * i + L) *
      (rstInG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card + 1) =
      L + L * (i + 1) * (rstInG u n N k par hpar hN hNn hk (L * (i * (i + 1) / 2)) v).card by
        rw [show L * (i + 1) = L * i + L by ring]; omega),
      Finset.sum_add_distrib, Finset.sum_const, hSc, smul_eq_mul, ← Finset.mul_sum]
  have hNN' : N ≤ N' := by rw [hN'eq]; omega
  obtain ⟨hsize', hN'n⟩ := rst_stage_size (N' := N') hr him hn rfl hrS hsize (by rw [hN'eq, hsumS])
  have hN'1 : 1 ≤ N' := le_trans hN hNN'
  have hext := ptPosKG_extend u n N N' k par p hpar hp hN hNN' hN'n hk hag S hnew
    (L * (i * (i + 1) / 2)) (fun t ht j hmem => (hKv _ (hSK hmem)).2.2 t ht j rfl)
  have hLi1 : L * (i + 1) = L * i + L := by ring
  have hTT : L * ((i + 1) * (i + 1 + 1) / 2) = L * (i * (i + 1) / 2) + (L * i + L) := by
    rw [rst_tri_step, hLi1]
  have hleaf : ∀ v ∈ S, ∃ x, (N ≤ x ∧ x < N' ∧ lvl p x = L * i + L ∧
      ancAt p 1 x = ancAt par 1 v) ∧
      ∀ t, t < L * ((i + 1) * (i + 1 + 1) / 2) → ∀ j,
        (ptPosKG u n N' k p hp hN'1 hN'n hk t j).val ≠ x := by
    intro v hv
    obtain ⟨F, hFc, hFx⟩ := hF v hv
    obtain ⟨x, hxF, hx⟩ := rst_leafG u n N N' k par p hpar hp hN hNn hN'1 hN'n hk hag
      (L * (i * (i + 1) / 2)) (L * i + L) hext v F (by rw [hFc]; omega)
      (fun x hx => ⟨(hFx x hx).1, (hFx x hx).2.2.1, (hFx x hx).2.2.2⟩)
    exact ⟨x, hFx x hxF, by rw [hTT]; exact hx⟩
  classical
  have hg := fun v (hv : v ∈ S) => Classical.choose_spec (hleaf v hv)
  let g : ℕ → ℕ := fun v => if h : v ∈ S then Classical.choose (hleaf v h) else 0
  have hgv : ∀ v (hv : v ∈ S), g v = Classical.choose (hleaf v hv) := fun v hv => by
    simp [g, hv]
  have hganc : ∀ v ∈ S, ancAt p 1 (g v) = ancAt par 1 v := fun v hv => by
    rw [hgv v hv]; exact (hg v hv).1.2.2.2
  have hinj : Set.InjOn g S := by
    intro v hv w hw hvw
    exact hdist v (hSK hv) w (hSK hw)
      ((hganc v hv).symm.trans ((congrArg (ancAt p 1) hvw).trans (hganc w hw)))
  refine ⟨N', p, hp, hN'1, hN'n, S.image g, ?_, ?_, hsize', ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hSc]
    congr 1; omega
  · intro x hx
    rw [hLi1]; exact hlvp x hx
  · intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    rw [hgv v hv, hLi1]
    exact ⟨(hg v hv).1.2.1, (hg v hv).1.2.2.1, (hg v hv).2⟩
  · intro v' hv' w' hw' hvw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hv'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    rw [hganc v hv, hganc w hw] at hvw
    rw [hdist v (hSK hv) w (hSK hw) hvw]


/-- [Disser2020General] Lemma 4.1 (pp.6-9), integer form, team `k`, against the global run. -/
theorem reveal_adversary_KG (u : GraphUniformProgram) (n k L m r : ℕ) (hk : 1 ≤ k)
    (hL : 1 ≤ L) (hm : 2 ≤ m) (hr : 2 ≤ r) (hn1 : 1 ≤ n)
    (hn : r * (1 + 2 * L * r ^ (m - 1)) + L * k * m ^ 2 ≤ r * n) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = L * m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < L * (m * (m - 1) / 2) → ∀ i,
        (ptPosKG u n n k par hpar hn1 le_rfl hk t i).val ≠ v := by
  have key : ∀ j, j + 2 ≤ m → RevealStateG u n k L m r (j + 1) hk := by
    intro j
    induction j with
    | zero => intro _; exact reveal_baseG u n k L m r hk hL hm hr hn
    | succ j ih =>
      intro hj
      exact reveal_stageG u n k L m r (j + 1) hk hL hr (by omega) (by omega) hn (ih (by omega))
  have hst := key (m - 2) (by omega)
  rw [show m - 2 + 1 = m - 1 by omega] at hst
  exact reveal_finalG u n k L m r hk hL hm hr hn1 hn hst

end MobilityMatters.Survey.CollaborativeExploration.TreeGlobalRevealG
