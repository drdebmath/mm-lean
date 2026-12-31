module

public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTree
public import MobilityMatters.Assemble.GraphAgents.Execution

@[expose] public section

/-!
# Collaborative exploration, `tree_n_agents`: runs on parent-array trees (subtask of hub task 471)

The canonical (fully synchronous, fault-free, empty whiteboards) run of a uniform program on the
parent-array instances `ptInst` of `Techniques/ParentTreeAdversary/ParentTree.lean`, from the
initial configuration `revealInitialConf` (equal by `rfl` to the variant's, `parts_reveal_initialConf`), and the three facts the adversary of [Disser2020General] Lemma 4.1 (p.6-9) needs:

* `ptPos_zero`: every agent starts at the root `0`;
* `ptPos_step`: in one round an agent stays, moves to a child or moves to its parent;
* `ptPos_extend` (**indistinguishability**, the revealer game of Sect. 3 p.5-6): if the tree is
  extended by new nodes (indices `N ≤ x < N'`) that hang below old nodes of a set `S` or below
  new nodes, and the run on the old tree keeps every agent off `S` before the round `T`, then the
  two runs put every agent on the same node in every round `t ≤ T`.  (Away from `S` the old nodes
  have the same degree, ports, reverse ports and label in both trees; the agents' views agree.)

## Status

| Source | Lean name | Status |
|---|---|---|
| canonical run, all `k = n` agents start at the root ([Disser2020General] p.5) | `ptPos_zero` | PROVED |
| locality of a round (stay / child / parent), [Disser2020General] p.2 model | `ptPos_step` | PROVED (the case split of `round_pos`, inlined so that no composed model is imported) |
| indistinguishability of the revealer game, [Disser2020General] Sect. 3 pp.5-6 | `ptPos_extend` | PROVED |

Helpers: `kids_extend` (the new children are appended after the old ones), `kids_extend_off`,
`ptDeg_extend_off`, `ptNbr_extend_off`, `ptRev_extend_off` (an old node off `S` has the same
degree, neighbours and reverse ports), `round_extend` (one round keeps position value, light and
state equal when no agent is on `S`).  No proof here uses `sorry`; the instance `ptInst` is built
from the port-graph lemmas of `Techniques/ParentTreeAdversary/ParentTree.lean` (hub task 474), so the axiom audit of
these theorems is clean once that file is.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- The node of the agent `i` in the round `t` of the canonical run of `u` on `ptInst`. -/
noncomputable def ptPos (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (t : ℕ)
    (i : Fin (u.runProgram n).agents) : Fin N :=
  (graphAgentRun (ptInst n N par hpar hN hNn) (u.runProgram n)
    (revealInitialConf (ptInst n N par hpar hN hNn) (u.runProgram n)
      (Nat.max_eq_right (le_trans hN hNn))) t i).1.1

/-- Every agent starts at the root. -/
theorem ptPos_zero (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (i : Fin (u.runProgram n).agents) :
    (ptPos u n N par hpar hN hNn 0 i).val = 0 := by
  rfl

/-- An entry of the children list, or the default. -/
theorem kids_getD (N : ℕ) (par : ℕ → ℕ) (v p : ℕ) :
    (kids N par v).getD p v = v ∨
      (1 ≤ (kids N par v).getD p v ∧ par ((kids N par v).getD p v) = v) := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : (kids N par v)[p]? with _ | x
  · left; rfl
  · right
    have hx : x ∈ kids N par v := List.mem_of_getElem? h
    simp only [kids, List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2

/-- The node reached through any port `p` of `v` in the parent-array tree is `v` itself (port out of range), a child of `v`, or the parent of `v` (only when `v ≠ 0`). -/
theorem ptNbr_cases (N : ℕ) (par : ℕ → ℕ) (v p : ℕ) :
    ptNbr N par v p = v ∨ (1 ≤ ptNbr N par v p ∧ par (ptNbr N par v p) = v) ∨
      (1 ≤ v ∧ par v = ptNbr N par v p) := by
  unfold ptNbr
  by_cases hv : v = 0
  · rw [ite_eq_left hv]
    subst hv
    rcases kids_getD N par 0 p with h | h
    · left; exact h
    · right; left; exact h
  · rw [ite_eq_right hv]
    by_cases hp : p = 0
    · rw [ite_eq_left hp]
      right; right; exact ⟨Nat.one_le_iff_ne_zero.mpr hv, rfl⟩
    · rw [ite_eq_right hp]
      rcases kids_getD N par v (p - 1) with h | h
      · left; exact h
      · right; left; exact h

/-- One round: stay, move to a child, or move to the parent. -/
theorem ptPos_step (u : GraphUniformProgram) (n N : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (t : ℕ)
    (i : Fin (u.runProgram n).agents) :
    (ptPos u n N par hpar hN hNn (t + 1) i).val = (ptPos u n N par hpar hN hNn t i).val ∨
      (1 ≤ (ptPos u n N par hpar hN hNn (t + 1) i).val ∧
        par (ptPos u n N par hpar hN hNn (t + 1) i).val = (ptPos u n N par hpar hN hNn t i).val) ∨
      (1 ≤ (ptPos u n N par hpar hN hNn t i).val ∧
        par (ptPos u n N par hpar hN hNn t i).val = (ptPos u n N par hpar hN hNn (t + 1) i).val) := by
  unfold ptPos
  have hloc : ∀ c : GraphAgentConf (ptInst n N par hpar hN hNn) (u.runProgram n),
      (graphAgentRound _ _ c i).1.1.val = (c i).1.1.val ∨
        ∃ q : ℕ, (graphAgentRound _ _ c i).1.1.val = ptNbr N par (c i).1.1.val q := by
    intro c
    unfold graphAgentRound MobilityMatters.Common.step
    simp only [Set.mem_univ, ite_true]
    generalize (((u.runProgram n).toAlgorithm (ptInst n N par hpar hN hNn)).compute _ _).2.2 = act
    change AgentAct (Fin n) at act
    cases act with
    | stay => left; rfl
    | leave q =>
      by_cases hq : q.val < (ptInst n N par hpar hN hNn).G.degree (c i).1.1
      · right; exact ⟨q.val, congrArg Fin.val (if_pos hq)⟩
      · left; exact congrArg Fin.val (if_neg hq)
    | terminate => left; rfl
  rcases hloc (graphAgentRun (ptInst n N par hpar hN hNn) (u.runProgram n)
      (revealInitialConf (ptInst n N par hpar hN hNn) (u.runProgram n)
        (Nat.max_eq_right (le_trans hN hNn))) t) with h | ⟨q, h⟩
  · left
    exact h
  · have hv : ((graphAgentRun (ptInst n N par hpar hN hNn) (u.runProgram n)
        (revealInitialConf (ptInst n N par hpar hN hNn) (u.runProgram n)
          (Nat.max_eq_right (le_trans hN hNn))) (t + 1) i).1.1).val =
        ptNbr N par ((graphAgentRun (ptInst n N par hpar hN hNn) (u.runProgram n)
        (revealInitialConf (ptInst n N par hpar hN hNn) (u.runProgram n)
          (Nat.max_eq_right (le_trans hN hNn))) t i).1.1).val q := h
    rw [hv]
    exact ptNbr_cases N par _ q

/-- The children in the extended tree: the old children, then new nodes. -/
theorem kids_extend {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x) (w : ℕ) :
    ∃ M : List ℕ, kids N' par' w = kids N par w ++ M ∧
      ∀ x ∈ M, N ≤ x ∧ x < N' ∧ par' x = w := by
  refine ⟨((List.range (N' - N)).map (N + ·)).filter (fun x => decide (1 ≤ x ∧ par' x = w)),
    ?_, ?_⟩
  · unfold kids
    have hr : List.range N' = List.range N ++ (List.range (N' - N)).map (N + ·) := by
      rw [← List.range_add]; congr 1; omega
    rw [hr, List.filter_append]
    congr 1
    apply List.filter_congr
    intro x hx
    have hxN : x < N := List.mem_range.mp hx
    by_cases h1 : 1 ≤ x
    · simp [h1, hagree x h1 hxN]
    · simp [h1]
  · intro x hx
    simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hx
    obtain ⟨⟨a, ha, rfl⟩, -, h2⟩ := hx
    exact ⟨by omega, by omega, h2⟩

/-- Away from `S`, an old node has the same children in the extended tree. -/
theorem kids_extend_off {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x) {S : Finset ℕ}
    (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S) {v : ℕ} (hv : v < N)
    (hvS : v ∉ S) : kids N' par' v = kids N par v := by
  obtain ⟨M, hM, hMx⟩ := kids_extend hNN' hagree v
  rw [hM]
  suffices M = [] by rw [this, List.append_nil]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨h1, h2, h3⟩ := hMx x hx
  exact hvS (h3 ▸ hnew x h1 h2 (h3 ▸ hv))

/-- An old node `v ∉ S` has the same degree in the extended tree as in the old one. -/
theorem ptDeg_extend_off {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x) {S : Finset ℕ}
    (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S) {v : ℕ} (hv : v < N)
    (hvS : v ∉ S) : ptDeg N' par' v = ptDeg N par v := by
  unfold ptDeg
  rw [kids_extend_off hNN' hagree hnew hv hvS]

/-- An old node `v ∉ S` has the same neighbour behind every port `p` in the extended tree as in the old one. -/
theorem ptNbr_extend_off {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x) {S : Finset ℕ}
    (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S) {v : ℕ} (hv : v < N)
    (hvS : v ∉ S) (p : ℕ) : ptNbr N' par' v p = ptNbr N par v p := by
  unfold ptNbr
  rw [kids_extend_off hNN' hagree hnew hv hvS]
  by_cases h0 : v = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0, hagree v (Nat.one_le_iff_ne_zero.mpr h0) hv]

/-- An old node `v ∉ S` has the same reverse port behind every port `p` in the extended tree as in the old one. -/
theorem ptRev_extend_off {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x) {S : Finset ℕ}
    (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S) {v : ℕ} (hv : v < N)
    (hvS : v ∉ S) (p : ℕ) : ptRev N' par' v p = ptRev N par v p := by
  unfold ptRev
  rw [ptDeg_extend_off hNN' hagree hnew hv hvS]
  by_cases h0 : v = 0
  · simp [h0]
  · have h1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr h0
    rw [hagree v h1 hv]
    obtain ⟨M, hM, -⟩ := kids_extend hNN' hagree (par v)
    have hmem : v ∈ kids N par (par v) := by
      simp only [kids, List.mem_filter, List.mem_range, decide_eq_true_eq]
      simp [hv, h1]
    rw [hM, List.idxOf_append_of_mem hmem]

/-- Two `if`s with equivalent conditions and matching branches have matching images (used for
the masked arrival and move of the engine, whose condition is the validity of the port). -/
theorem ite_map_congr {α β γ : Sort*} {P Q : Prop} [Decidable P] [Decidable Q]
    (f : α → γ) (g : β → γ) {a c : α} {b d : β} (hPQ : P ↔ Q) (h1 : P → f a = g b)
    (h2 : ¬ P → f c = g d) : f (if P then a else c) = g (if Q then b else d) := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (hPQ.mp hP)]; exact h1 hP
  · rw [if_neg hP, if_neg (fun hQ => hP (hPQ.mpr hQ))]; exact h2 hP

/-- One round of the canonical run on the old and on the extended tree: if every agent has the
same node (by value), light and state in both, and no agent is on `S`, the same holds after the
round. -/
theorem round_extend (u : GraphUniformProgram) (n N N' : ℕ) (par par' : ℕ → ℕ)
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
    (graphAgentRound _ _ c' i).1.1.val = (graphAgentRound _ _ c i).1.1.val ∧
      (graphAgentRound _ _ c' i).1.2 = (graphAgentRound _ _ c i).1.2 ∧
      (graphAgentRound _ _ c' i).2 = (graphAgentRound _ _ c i).2 := by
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
  have hdg : (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.degree (c' i).1.1 = (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.degree (c i).1.1 := by
    show ptDeg N' par' (c' i).1.1.val = ptDeg N par (c i).1.1.val
    rw [hv]
    exact ptDeg_extend_off hNN' hagree hnew hvN hvS
  have hsnap : (graphAgentSystem (ptInst n N' par' hpar' (le_trans hN hNN') hN'n)
        (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c' j).1) i =
      (graphAgentSystem (ptInst n N par hpar hN (le_trans hNN' hN'n))
        (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i := by
    simp only [graphAgentSystem, labelledAgentSystem]
    congr 1
    · rw [hlight i]
    · funext q
      beta_reduce
      refine ite_map_congr (fun x => x) (fun x => x) (by rw [hdg]) (fun _ => ?_) (fun _ => rfl)
      · apply Fin.ext
        show ptRev N' par' (c' i).1.1.val q.val = ptRev N par (c i).1.1.val q.val
        rw [hv]
        exact ptRev_extend_off hNN' hagree hnew hvN hvS q.val
    · exact hlight i
    · funext a
      exact if_congr Iff.rfl rfl (if_congr (hco a) (congrArg some (hlight a)) rfl)
    · congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hco a
    · show some (c' i).1.1.val = some (c i).1.1.val
      rw [hv]
  have hout : ((u.runProgram n).toAlgorithm (ptInst n N' par' hpar' (le_trans hN hNN') hN'n)).compute
        (c' i).2
        ((graphAgentSystem (ptInst n N' par' hpar' (le_trans hN hNN') hN'n)
          (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c' j).1) i) =
      ((u.runProgram n).toAlgorithm (ptInst n N par hpar hN (le_trans hNN' hN'n))).compute
        (c i).2
        ((graphAgentSystem (ptInst n N par hpar hN (le_trans hNN' hN'n))
          (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i) := by
    show (u.runProgram n).computeFixed n (c' i).2 _ = (u.runProgram n).computeFixed n (c i).2 _
    rw [hst i, hsnap]
  unfold graphAgentRound MobilityMatters.Common.step
  simp only [Set.mem_univ, ite_true]
  rw [hout]
  refine ⟨?_, rfl, rfl⟩
  generalize (((u.runProgram n).toAlgorithm (ptInst n N par hpar hN (le_trans hNN' hN'n))).compute
        (c i).2
        ((graphAgentSystem (ptInst n N par hpar hN (le_trans hNN' hN'n))
          (u.runProgram n)).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i)).2.2 = act
  change AgentAct (Fin n) at act
  cases act with
  | stay => exact hv
  | leave q =>
    show (if q.val < (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.degree (c' i).1.1 then (ptInst n N' par' hpar' (le_trans hN hNN') hN'n).G.nbr (c' i).1.1 q
        else (c' i).1.1).val =
      (if q.val < (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.degree (c i).1.1 then (ptInst n N par hpar hN (le_trans hNN' hN'n)).G.nbr (c i).1.1 q else (c i).1.1).val
    refine ite_map_congr Fin.val Fin.val (by rw [hdg]) (fun _ => ?_) (fun _ => hv)
    · show ptNbr N' par' (c' i).1.1.val q.val = ptNbr N par (c i).1.1.val q.val
      rw [hv]
      exact ptNbr_extend_off hNN' hagree hnew hvN hvS q.val
  | terminate => exact hv

/-- **Indistinguishability.**  Extending the tree below the nodes of `S` (and below new nodes)
does not change the run before an agent reaches `S`. -/
theorem ptPos_extend (u : GraphUniformProgram) (n N N' : ℕ) (par par' : ℕ → ℕ)
    (hpar : ParentOk N par) (hpar' : ParentOk N' par') (hN : 1 ≤ N) (hNN' : N ≤ N')
    (hN'n : N' ≤ n)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    (T : ℕ)
    (havoid : ∀ t < T, ∀ i, (ptPos u n N par hpar hN (le_trans hNN' hN'n) t i).val ∉ S) :
    ∀ t ≤ T, ∀ i,
      (ptPos u n N' par' hpar' (le_trans hN hNN') hN'n t i).val =
        (ptPos u n N par hpar hN (le_trans hNN' hN'n) t i).val := by
  let w := ptInst n N par hpar hN (le_trans hNN' hN'n)
  let w' := ptInst n N' par' hpar' (le_trans hN hNN') hN'n
  let c := graphAgentRun w (u.runProgram n)
    (revealInitialConf w (u.runProgram n)
      (Nat.max_eq_right (le_trans hN (le_trans hNN' hN'n))))
  let c' := graphAgentRun w' (u.runProgram n)
    (revealInitialConf w' (u.runProgram n)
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
      exact ⟨fun i => (round_extend u n N N' par par' hpar hpar' hN hNN' hN'n hagree S hnew
          (c t) (c' t) h1 h2 h3 hoff i).1,
        fun i => (round_extend u n N N' par par' hpar hpar' hN hNN' hN'n hagree S hnew
          (c t) (c' t) h1 h2 h3 hoff i).2.1,
        fun i => (round_extend u n N N' par par' hpar hpar' hN hNN' hN'n hagree S hnew
          (c t) (c' t) h1 h2 h3 hoff i).2.2⟩
  intro t ht i
  exact (key t ht).1 i

end MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
