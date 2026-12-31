module

public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.HardTree
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Survey.CollaborativeExploration.Shared.RoundPos
public import MobilityMatters.Survey.CollaborativeExploration.Shared.HlevNodeat
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.HeavyTree

@[expose] public section

/-!
# Collaborative exploration, large teams: the adversary on the hard trees (window recursion)

Family lemma file (subtask of hub task 464; reusable by hub task 468, `large_local`).
[Dereniowski2015Fast] Thm 4.1, proof pp.47-48, made rigorous for local agents as in the handoff of
hub task 468 (notes 3649-3650).  The engine's agents are local (GA-global): an agent at the heavy
node `v_{i-1}` learns which node of the level `V_i` is heavy only from an agent that comes back.

`hPos X u … q t i` is the node of the agent `i` in round `t` of the synchronous run
`graphAgentRun` of `u.runProgram k` on `hardInst … q` (`LargeTeam/HardTree.lean`) from
`X.initialConf`.  The run does not read the parts `X` except through the initial configuration,
whose fields (start, labels, initial light) do not depend on `q`.

**Proof plan** (all on `ℕ`/`ℝ`, `β = Δ/2`).  Let `s_i` be the first round in which an agent is on
a node of `V_i` (level `i`, indices `1 + (i-1)Δ ≤ x < 1 + iΔ`).
1. *Indistinguishability.*  If `q, q'` agree on the levels `< i`, the two runs agree (positions and
   states of all agents) in every round `t ≤ s_i`, and in round `s_i + 1` for the agents that are
   not in `V_i` in round `s_i`: the degree, ports, reverse ports and labels of every node outside
   `V_i ∪ V_{i+1} ∪ …` do not depend on `q i, q (i+1), …`.
2. *Window counts.*  For `x ∈ V_i` let `A_x` be the agents on `x` in round `s_i` and `B_x` the
   agents that enter `x` in round `s_i + 1` (from `v_{i-1}`); `Y = Σ A_x`, `W = Σ (A_x + B_x)`.
   By 1 they do not depend on `q i`; `1 ≤ Y ≤ W ≤ k` (an agent enters `V_i` at most once in the
   two rounds).  Choose `q i` minimising `A_x W + (A_x + B_x) Y` (the sum over `x` is `2 Y W`), so
   the heavy node has `A ≤ Y/β` and `A + B ≤ W/β`.  Define `q` level by level (strong recursion).
3. *Transitions.*  Agents enter `V_{i+1}` only from `v_i`; `s_{i+1} ≥ s_i + 1`.  With
   `g = s_{i+1} - s_i - 1`:  `g = 0`: `Y' ≤ A ≤ Y/β`, `W' ≤ A + B ≤ W/β`;  `g = 1`:
   `Y' ≤ A + B ≤ W/β`, `W' ≤ k`;  `g ≥ 2`: `Y', W' ≤ k`.
4. *Invariant.*  `Y_i W_i β^(2(i-1)) ≤ k² (β k)^(s_i - s_1 - (i-1))` by induction (uses `Y ≥ 1`,
   `β k ≥ 1`); at `i = D` with `Y_D W_D ≥ 1`, `s_1 ≥ 1` and `t ≥ s_D` it gives the statement.
If level `D` is never reached the statement is vacuous.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- The node (index) of the agent `i` in the round `t` of the synchronous run of the uniform
program `u` (team `k`) on the hard instance `T(q)`, from the initial configuration of the parts
`X`. -/
noncomputable def hPos (X : MobilityMatters.Assemble.GraphAgents.Compose.Parts)
    (u : GraphUniformProgram) (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k)
    (q : ℕ → Fin Δ) (t : ℕ) (i : Fin (u.runProgram k).agents) : ℕ :=
  (graphAgentRun (hardInst D Δ κ k hD hΔ hk q) (u.runProgram k)
    (X.initialConf (hardInst D Δ κ k hD hΔ hk q) (u.runProgram k) (Nat.max_eq_right hk)) t
    i).1.1.val

/-! ## Helpers: levels, locality, indistinguishability, windows, the invariant (shared in `Lemmas/HeavyTree.lean`) -/

/-- The explicit one-round update `graphAgentRound w p c j` for agent `j` in configuration `c`: the agent moves according to `compute` applied to its state and the `look` at its current node, and the resulting node, state and light are exactly the components shown. This unfolds `graphAgentRound` and `Common.step`. -/
theorem round_apply (w : GraphAgentInstance) (p : GraphAgentProgram) (c : GraphAgentConf w p)
    (j : Fin p.agents) :
    graphAgentRound w p c j =
      (((graphAgentSystem w p).move ⟨fun _ => 0, ()⟩ (fun j => (c j).1) j
          ((p.toAlgorithm w).compute (c j).2
            ((graphAgentSystem w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) j)).2.2,
        ((p.toAlgorithm w).compute (c j).2
            ((graphAgentSystem w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) j)).2.1),
        ((p.toAlgorithm w).compute (c j).2
            ((graphAgentSystem w p).look ⟨fun _ => 0, ()⟩ (fun j => (c j).1) j)).1) := by
  unfold graphAgentRound Common.step
  rw [ite_eq_left (Set.mem_univ j)]

/-- Congruence of one round for the hard instances: if `q` and `q'` give the same degree, the same neighbour behind every port, and the same reverse port at the current node of agent `j` (hypotheses `hdeg`, `hnbr`, `hrev`), then the next configuration of `j` is the same on `hardInst ... q` and on `hardInst ... q'`. The parameters `D Δ κ k`, `hD`, `hΔ`, `hk` and the program `p` are shared. -/
theorem round_congr (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k)
    (p : GraphAgentProgram) (q q' : ℕ → Fin Δ)
    (c : GraphAgentConf (hardInst D Δ κ k hD hΔ hk q) p) (j : Fin p.agents)
    (hdeg : hDeg D Δ κ q (c j).1.1.val = hDeg D Δ κ q' (c j).1.1.val)
    (hnbr : ∀ r, hNbr D Δ κ q (c j).1.1.val r = hNbr D Δ κ q' (c j).1.1.val r)
    (hrev : ∀ r, hRev D Δ κ q (c j).1.1.val r = hRev D Δ κ q' (c j).1.1.val r) :
    graphAgentRound (hardInst D Δ κ k hD hΔ hk q) p c j =
      graphAgentRound (hardInst D Δ κ k hD hΔ hk q') p c j := by
  have e1 : (hGraph D Δ κ hD hΔ q).rev (c j).1.1 = (hGraph D Δ κ hD hΔ q').rev (c j).1.1 := by
    funext r; exact Fin.ext (hrev r.val)
  have e2 : (hGraph D Δ κ hD hΔ q).nbr (c j).1.1 = (hGraph D Δ κ hD hΔ q').nbr (c j).1.1 := by
    funext r; exact Fin.ext (hnbr r.val)
  have e3 : (hGraph D Δ κ hD hΔ q).degree (c j).1.1 = (hGraph D Δ κ hD hΔ q').degree (c j).1.1 := hdeg
  rw [round_apply, round_apply (hardInst D Δ κ k hD hΔ hk q') p c j]
  unfold graphAgentSystem labelledAgentSystem GraphAgentProgram.toAlgorithm
  simp only []
  dsimp only [hardInst]
  simp only [e1, e2, e3] <;> rfl

/-- **Locality** (the 8-line lemma `round_pos` of `Assemble/GraphAgentsFacts.lean`, re-proved
here): in a round an agent stays or moves through a port of its node. -/
theorem round_pos' (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : GraphAgentConf w p) (i : Fin p.agents) :
    (graphAgentRound w p c i).1.1 = (c i).1.1 ∨
      ∃ r, (graphAgentRound w p c i).1.1 = w.G.nbr (c i).1.1 r := by
  exact MobilityMatters.Survey.CollaborativeExploration.Shared.graphAgentRound_pos w p c i

/-- The data of the adversary argument: the parts, the program, the sizes. -/
structure HCtx where
  X : MobilityMatters.Assemble.GraphAgents.Compose.Parts
  u : GraphUniformProgram
  D : ℕ
  Δ : ℕ
  κ : ℕ
  k : ℕ
  hD : 1 ≤ D
  hΔ : 1 ≤ Δ
  hk : 1 ≤ k

/-- The hard instance `T(q)`. -/
noncomputable def HCtx.inst (H : HCtx) (q : ℕ → Fin H.Δ) : GraphAgentInstance :=
  hardInst H.D H.Δ H.κ H.k H.hD H.hΔ H.hk q

/-- The synchronous run on `T(q)`. -/
noncomputable def HCtx.run (H : HCtx) (q : ℕ → Fin H.Δ) (t : ℕ) :
    GraphAgentConf (H.inst q) (H.u.runProgram H.k) :=
  graphAgentRun (H.inst q) (H.u.runProgram H.k)
    (H.X.initialConf (H.inst q) (H.u.runProgram H.k) (Nat.max_eq_right H.hk)) t

/-- The node (index) of the agent `j` in round `t` (this is `hPos`). -/
noncomputable def HCtx.pos (H : HCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) : ℕ :=
  (H.run q t j).1.1.val

/-- The level of the agent `j` in round `t`. -/
noncomputable def HCtx.lv (H : HCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) : ℕ :=
  hLev H.D H.Δ (H.pos q t j)

/-- The labels of the parts do not depend on `q` (the hypothesis `hX`). -/
def HCtx.XOk (H : HCtx) : Prop :=
  ∀ (q q' : ℕ → Fin H.Δ) (i : Fin H.k),
    H.X.ids.visible (H.inst q) i = H.X.ids.visible (H.inst q') i

/-- At round `0` agent `j` is at node `0` in the run `H.run q 0` on `T(q)`: this is the initial configuration `H.X.initialConf`, whose starting node is the root, independent of `q`. -/
theorem HCtx.pos_zero (H : HCtx) (q : ℕ → Fin H.Δ) (j : Fin (H.u.runProgram H.k).agents) :
    H.pos q 0 j = 0 := rfl

/-- At round `0` agent `j` has level `0` in the run on `T(q)`, since it is at the root `0` by `HCtx.pos_zero` and the root has level `0` by `hLev_zero`. -/
theorem HCtx.lv_zero (H : HCtx) (q : ℕ → Fin H.Δ) (j : Fin (H.u.runProgram H.k).agents) :
    H.lv q 0 j = 0 := by
  unfold HCtx.lv; rw [H.pos_zero]; exact hLev_zero _ _

/-- The node index of agent `j` in round `t` of the run on `T(q)` is a valid node of the hard tree: `H.pos q t j < hN H.D H.Δ H.κ`. This is the bound built into the node `Fin` returned by the run. -/
theorem HCtx.pos_lt (H : HCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) : H.pos q t j < hN H.D H.Δ H.κ :=
  (H.run q t j).1.1.isLt

/-- One round changes the position of agent `j` only by staying put or by moving through a single port `r` of its current node: either `H.pos q (t + 1) j = H.pos q t j` or there is a port `r` with `H.pos q (t + 1) j = hNbr H.D H.Δ H.κ q (H.pos q t j) r` in the tree `T(q)`. This is the locality lemma `round_pos'` applied to `H.run q t`. -/
theorem HCtx.pos_step (H : HCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) :
    H.pos q (t + 1) j = H.pos q t j ∨
      ∃ r, H.pos q (t + 1) j = hNbr H.D H.Δ H.κ q (H.pos q t j) r := by
  rcases round_pos' (H.inst q) (H.u.runProgram H.k) (H.run q t) j with h | ⟨r, h⟩
  · left
    show (graphAgentRound (H.inst q) (H.u.runProgram H.k) (H.run q t) j).1.1.val = _
    rw [h]; rfl
  · right
    refine ⟨r.val, ?_⟩
    show (graphAgentRound (H.inst q) (H.u.runProgram H.k) (H.run q t) j).1.1.val = _
    rw [h]; rfl

/-- One round changes the level of agent `j` by at most one. Moreover, if the level rises (`H.lv q (t + 1) j = H.lv q t j + 1`) and the level before is at least `1`, then the agent was on the heavy node of that level, `nodeAt H.Δ (H.lv q t j) (q (H.lv q t j)).val`; and if the level is unchanged and at least `1`, then the agent stayed on the same node. This combines `HCtx.pos_step` with `hNbr_lev`. -/
theorem HCtx.lv_step (H : HCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) :
    H.lv q (t + 1) j ≤ H.lv q t j + 1 ∧
      (H.lv q (t + 1) j = H.lv q t j + 1 → 1 ≤ H.lv q t j →
        H.pos q t j = nodeAt H.Δ (H.lv q t j) (q (H.lv q t j)).val) ∧
      (H.lv q (t + 1) j = H.lv q t j → 1 ≤ H.lv q t j → H.pos q (t + 1) j = H.pos q t j) := by
  unfold HCtx.lv
  rcases H.pos_step q t j with h | ⟨r, h⟩
  · rw [h]; exact ⟨by omega, fun e => by omega, fun _ _ => rfl⟩
  · rw [h]; exact hNbr_lev H.hD H.hΔ q (H.pos_lt q t j) r

/-- An agent at level `≥ m` was at level exactly `m` at some round before. -/
theorem HCtx.reach (H : HCtx) (q : ℕ → Fin H.Δ) (j : Fin (H.u.runProgram H.k).agents) :
    ∀ (t m : ℕ), m ≤ H.lv q t j → ∃ r ≤ t, H.lv q r j = m := by
  intro t
  induction t with
  | zero => intro m hm; rw [H.lv_zero] at hm; exact ⟨0, le_rfl, by rw [H.lv_zero]; omega⟩
  | succ t ih =>
    intro m hm
    by_cases h : m ≤ H.lv q t j
    · obtain ⟨r, hr, e⟩ := ih m h; exact ⟨r, by omega, e⟩
    · have := (H.lv_step q t j).1
      exact ⟨t + 1, le_rfl, by omega⟩

/-- **Indistinguishability, one agent, one round**: if the two runs agree in round `t` and the
agent is on a level below `i`, on which `q` and `q'` agree, it does the same in both. -/
theorem HCtx.run_succ_agent (H : HCtx) {q q' : ℕ → Fin H.Δ} {i t : ℕ} (hq : Agree q q' i)
    (ht : H.run q t = H.run q' t) (j : Fin (H.u.runProgram H.k).agents)
    (hj : H.lv q t j < i) : H.run q (t + 1) j = H.run q' (t + 1) j := by
  show graphAgentRound (H.inst q) _ (H.run q t) j = graphAgentRound (H.inst q') _ (H.run q' t) j
  rw [← ht]
  exact round_congr H.D H.Δ H.κ H.k H.hD H.hΔ H.hk _ q q' _ j (hDeg_congr hq hj)
    (hNbr_congr hq hj) (hRev_congr hq hj)

/-- **Indistinguishability**: while every agent is on a level below `i`, the runs on `T(q)` and
`T(q')` agree, when `q` and `q'` agree below `i`. -/
theorem HCtx.run_eq (H : HCtx) (hX : H.XOk) {q q' : ℕ → Fin H.Δ} {i : ℕ} (hq : Agree q q' i) :
    ∀ t, (∀ r < t, ∀ j, H.lv q r j < i) → H.run q t = H.run q' t := by
  intro t
  induction t with
  | zero =>
    intro _
    funext j
    show H.X.initialConf (H.inst q) _ _ j = H.X.initialConf (H.inst q') _ _ j
    have hX' : ∀ j : Fin (H.inst q).team,
        H.X.ids.visible (H.inst q) j = H.X.ids.visible (H.inst q') j := fun j => hX q q' j
    simp only [MobilityMatters.Assemble.GraphAgents.Compose.Parts.initialConf]
    rw [hX']
    rfl
  | succ t ih =>
    intro h
    funext j
    exact H.run_succ_agent hq (ih (fun r hr => h r (by omega))) j (h t (by omega) j)

/-- Level `i` is reached in the run on `T(q)`. -/
def HCtx.Reached (H : HCtx) (q : ℕ → Fin H.Δ) (i : ℕ) : Prop := ∃ t j, H.lv q t j = i

open Classical in
/-- The first round `s_i` in which an agent is on level `i` (`0` if there is none). -/
noncomputable def HCtx.sFirst (H : HCtx) (q : ℕ → Fin H.Δ) (i : ℕ) : ℕ :=
  if h : H.Reached q i then Nat.find h else 0

/-- If level `i` is reached in the run on `T(q)` (`H.Reached q i`), then at the first such round `H.sFirst q i` some agent `j` is actually on level `i`: `H.lv q (H.sFirst q i) j = i`. This is the defining property of `Nat.find` for `H.sFirst`. -/
theorem HCtx.sFirst_spec (H : HCtx) {q : ℕ → Fin H.Δ} {i : ℕ} (h : H.Reached q i) :
    ∃ j, H.lv q (H.sFirst q i) j = i := by
  unfold HCtx.sFirst; rw [dite_eq_left h]; exact Nat.find_spec h

/-- Minimality of `H.sFirst`: before the first round in which level `i` is reached, no agent is on level `i`. For `r < H.sFirst q i` and every agent `j`, `H.lv q r j ≠ i`, assuming level `i` is reached at all (`H.Reached q i`). -/
theorem HCtx.sFirst_min (H : HCtx) {q : ℕ → Fin H.Δ} {i r : ℕ} (h : H.Reached q i)
    (hr : r < H.sFirst q i) (j : Fin (H.u.runProgram H.k).agents) : H.lv q r j ≠ i := by
  unfold HCtx.sFirst at hr; rw [dite_eq_left h] at hr
  exact fun e => Nat.find_min h hr ⟨j, e⟩

/-- If agent `j` is on level `i` in round `t` (`H.lv q t j = i`), then the first round at which level `i` is reached does not come later: `H.sFirst q i ≤ t`. -/
theorem HCtx.sFirst_le (H : HCtx) {q : ℕ → Fin H.Δ} {i t : ℕ}
    {j : Fin (H.u.runProgram H.k).agents} (e : H.lv q t j = i) : H.sFirst q i ≤ t := by
  have h : H.Reached q i := ⟨t, j, e⟩
  unfold HCtx.sFirst; rw [dite_eq_left h]; exact Nat.find_min' h ⟨j, e⟩

/-- Before the first visit of level `i`, every agent is strictly below level `i`: if `H.Reached q i` and `r < H.sFirst q i`, then `H.lv q r j < i` for every agent `j`. Uses `HCtx.reach` (levels are entered one at a time) together with `HCtx.sFirst_min`. -/
theorem HCtx.lv_lt_before (H : HCtx) {q : ℕ → Fin H.Δ} {i r : ℕ} (h : H.Reached q i)
    (hr : r < H.sFirst q i) (j : Fin (H.u.runProgram H.k).agents) : H.lv q r j < i := by
  by_contra hc
  obtain ⟨r', hr', e⟩ := H.reach q j r i (by omega)
  exact H.sFirst_min h (lt_of_le_of_lt hr' hr) j e

/-- Up to and including the first visit of level `i`, every agent is at level at most `i`: if `H.Reached q i` and `t ≤ H.sFirst q i`, then `H.lv q t j ≤ i` for every agent `j`. Uses `HCtx.reach` together with `HCtx.sFirst_min`. -/
theorem HCtx.lv_le_upto (H : HCtx) {q : ℕ → Fin H.Δ} {i t : ℕ} (h : H.Reached q i)
    (ht : t ≤ H.sFirst q i) (j : Fin (H.u.runProgram H.k).agents) : H.lv q t j ≤ i := by
  by_contra hc
  obtain ⟨r', hr', e⟩ := H.reach q j t i (by omega)
  rcases Nat.lt_or_ge r' (H.sFirst q i) with h1 | h1
  · exact H.sFirst_min h h1 j e
  · have : r' = t := by omega
    subst this; omega

/-- **Indistinguishability up to the first visit of level `i`.** -/
theorem HCtx.indist (H : HCtx) (hX : H.XOk) {q q' : ℕ → Fin H.Δ} {i : ℕ} (hq : Agree q q' i)
    (h : H.Reached q i) :
    H.Reached q' i ∧ H.sFirst q' i = H.sFirst q i ∧
      ∀ t ≤ H.sFirst q i, H.run q t = H.run q' t := by
  have hrun : ∀ t ≤ H.sFirst q i, H.run q t = H.run q' t := fun t ht =>
    H.run_eq hX hq t (fun r hr j => H.lv_lt_before h (by omega) j)
  have hlv : ∀ t ≤ H.sFirst q i, ∀ j, H.lv q' t j = H.lv q t j := by
    intro t ht j; unfold HCtx.lv HCtx.pos; rw [hrun t ht]
  obtain ⟨j, hj⟩ := H.sFirst_spec h
  have hr' : H.Reached q' i := ⟨H.sFirst q i, j, by rw [hlv _ le_rfl]; exact hj⟩
  refine ⟨hr', le_antisymm (H.sFirst_le (by rw [hlv _ le_rfl]; exact hj)) ?_, hrun⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j', hj'⟩ := H.sFirst_spec hr'
  exact H.sFirst_min h hlt j' (by rw [← hlv _ hlt.le]; exact hj')

/-- The two rounds of the window of level `i` agree (for the agents below level `i` in the
first round of the window). -/
theorem HCtx.window_agree (H : HCtx) (hX : H.XOk) {q q' : ℕ → Fin H.Δ} {i : ℕ}
    (hq : Agree q q' i) (h : H.Reached q i) (j : Fin (H.u.runProgram H.k).agents) :
    H.pos q' (H.sFirst q' i) j = H.pos q (H.sFirst q i) j ∧
      H.lv q' (H.sFirst q' i) j = H.lv q (H.sFirst q i) j ∧
      (H.lv q (H.sFirst q i) j ≠ i →
        H.pos q' (H.sFirst q' i + 1) j = H.pos q (H.sFirst q i + 1) j) := by
  obtain ⟨_, hs, hrun⟩ := H.indist hX hq h
  rw [hs]
  have e1 : H.pos q' (H.sFirst q i) j = H.pos q (H.sFirst q i) j := by
    unfold HCtx.pos; rw [hrun _ le_rfl]
  refine ⟨e1, by unfold HCtx.lv; rw [e1], fun hne => ?_⟩
  have hlt : H.lv q (H.sFirst q i) j < i := by
    have := H.lv_le_upto h le_rfl j; omega
  have := H.run_succ_agent hq (hrun _ le_rfl) j hlt
  unfold HCtx.pos; rw [this]

open Classical in
/-- `A_x`: the agents on the node `x` (column `c` of level `i`) in round `s_i`. -/
noncomputable def HCtx.Aset (H : HCtx) (q : ℕ → Fin H.Δ) (i c : ℕ) :
    Finset (Fin (H.u.runProgram H.k).agents) :=
  Finset.univ.filter (fun j => H.pos q (H.sFirst q i) j = nodeAt H.Δ i c)

open Classical in
/-- `A_x ∪ B_x`: the agents on `x` in round `s_i`, or entering it in round `s_i + 1`. -/
noncomputable def HCtx.Sset (H : HCtx) (q : ℕ → Fin H.Δ) (i c : ℕ) :
    Finset (Fin (H.u.runProgram H.k).agents) :=
  Finset.univ.filter (fun j => H.pos q (H.sFirst q i) j = nodeAt H.Δ i c ∨
    (H.lv q (H.sFirst q i) j ≠ i ∧ H.pos q (H.sFirst q i + 1) j = nodeAt H.Δ i c))

open Classical in
/-- The agents on level `i` in round `s_i` (`Y = Σ A_x`). -/
noncomputable def HCtx.Yset (H : HCtx) (q : ℕ → Fin H.Δ) (i : ℕ) :
    Finset (Fin (H.u.runProgram H.k).agents) :=
  Finset.univ.filter (fun j => H.lv q (H.sFirst q i) j = i)

open Classical in
/-- The agents on level `i` in round `s_i` or entering it in round `s_i + 1`
(`W = Σ (A_x + B_x)`). -/
noncomputable def HCtx.Wset (H : HCtx) (q : ℕ → Fin H.Δ) (i : ℕ) :
    Finset (Fin (H.u.runProgram H.k).agents) :=
  Finset.univ.filter (fun j => H.lv q (H.sFirst q i) j = i ∨
    (H.lv q (H.sFirst q i) j ≠ i ∧ H.lv q (H.sFirst q i + 1) j = i))

/-- Indistinguishability of the window sets at level `i`. If `hX` says the visible labels of
`H.X` do not depend on `q`, if `q` and `q'` agree below `i` (`Agree q q' i`, i.e.
`q l = q' l` for all `l < i`), and if level `i` is reached in the run on `T(q)`
(`H.Reached q i`), then the four window sets for `q'` at `i` coincide with those for `q`:
`H.Aset q' i c = H.Aset q i c` and `H.Sset q' i c = H.Sset q i c` for every column `c`,
and `H.Yset q' i = H.Yset q i` and `H.Wset q' i = H.Wset q i`. This is the set form of
`HCtx.window_agree`, whose statements about `H.sFirst` and `H.pos` already account for the
possible difference between `H.sFirst q' i` and `H.sFirst q i`. -/
theorem HCtx.sets_agree (H : HCtx) (hX : H.XOk) {q q' : ℕ → Fin H.Δ} {i : ℕ}
    (hq : Agree q q' i) (h : H.Reached q i) (c : ℕ) :
    H.Aset q' i c = H.Aset q i c ∧ H.Sset q' i c = H.Sset q i c ∧
      H.Yset q' i = H.Yset q i ∧ H.Wset q' i = H.Wset q i := by
  have W := H.window_agree hX hq h
  have L : ∀ j, H.lv q (H.sFirst q i) j ≠ i →
      H.lv q' (H.sFirst q' i + 1) j = H.lv q (H.sFirst q i + 1) j := by
    intro j hne; unfold HCtx.lv; rw [(W j).2.2 hne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold HCtx.Aset; apply Finset.filter_congr; intro j _; rw [(W j).1]
  · unfold HCtx.Sset; apply Finset.filter_congr; intro j _
    rw [(W j).1, (W j).2.1]
    constructor
    · rintro (h1 | ⟨h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, by rw [← (W j).2.2 h2]; exact h3⟩
    · rintro (h1 | ⟨h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, by rw [(W j).2.2 h2]; exact h3⟩
  · unfold HCtx.Yset; apply Finset.filter_congr; intro j _; rw [(W j).2.1]
  · unfold HCtx.Wset; apply Finset.filter_congr; intro j _
    rw [(W j).2.1]
    constructor
    · rintro (h1 | ⟨h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, by rw [← L j h2]; exact h3⟩
    · rintro (h1 | ⟨h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, by rw [L j h2]; exact h3⟩

/-- Any finite set `S` of agents of the run program `H.u.runProgram H.k` has cardinality at
most the team size `H.k`: `S` is a subset of `Finset.univ`, whose cardinality is the number
of agents, and that number is `H.k` because `H.hk : 1 ≤ H.k`. No hypothesis on `S` is needed. -/
theorem HCtx.card_le_k (H : HCtx) (S : Finset (Fin (H.u.runProgram H.k).agents)) :
    S.card ≤ H.k :=
  (Finset.card_le_univ S).trans (by rw [Fintype.card_fin]; exact (Nat.max_eq_right H.hk).le)

/-- If level `i` is reached in the run on `T(q)` (`H.Reached q i`), then the first-round
window `H.Yset q i` — the agents on level `i` in round `H.sFirst q i` — is nonempty:
`1 ≤ (H.Yset q i).card`. The witness is the agent supplied by `HCtx.sFirst_spec`. -/
theorem HCtx.Yset_pos (H : HCtx) {q : ℕ → Fin H.Δ} {i : ℕ} (h : H.Reached q i) :
    1 ≤ (H.Yset q i).card := by
  obtain ⟨j, hj⟩ := H.sFirst_spec h
  exact Finset.card_pos.mpr ⟨j, by unfold HCtx.Yset; simp [hj]⟩

/-- The first-round window is contained in the two-round window: `(H.Yset q i).card ≤
(H.Wset q i).card`. Indeed `H.Yset q i` consists of the agents on level `i` in round
`H.sFirst q i`, and each of them satisfies the first disjunct defining `H.Wset q i`. No
reachability hypothesis is needed. -/
theorem HCtx.Yset_le_Wset (H : HCtx) (q : ℕ → Fin H.Δ) (i : ℕ) :
    (H.Yset q i).card ≤ (H.Wset q i).card := by
  apply Finset.card_le_card
  intro j hj
  unfold HCtx.Yset at hj; unfold HCtx.Wset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact Or.inl hj

/-- The column counts of the first-round window sum to at most the size of that window:
`∑ c : Fin H.Δ, (H.Aset q i c.val).card ≤ (H.Yset q i).card`, for `1 ≤ i ≤ H.D`. The
hypotheses `hi` and `hiD` put `i` in the range where `hLev_nodeAt` applies. The sets
`H.Aset q i c.val` are pairwise disjoint (an agent has only one position, and `nodeAt` is
injective in the column), and every agent in `H.Aset q i c.val` is at the node
`nodeAt H.Δ i c.val`, hence on level `i` and in `H.Yset q i`. -/
theorem HCtx.sum_Aset (H : HCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D) :
    ∑ c : Fin H.Δ, (H.Aset q i c.val).card ≤ (H.Yset q i).card := by
  classical
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hj
    obtain ⟨c, hc⟩ := hj
    unfold HCtx.Aset at hc; unfold HCtx.Yset
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    unfold HCtx.lv; rw [hc]; exact hLev_nodeAt H.hΔ hi hiD c.isLt
  · intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j h1 h2
    unfold HCtx.Aset at h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Fin.ext (nodeAt_inj (h1.symm.trans h2)))

/-- The column counts of the two-round window sum to at most the size of that window:
`∑ c : Fin H.Δ, (H.Sset q i c.val).card ≤ (H.Wset q i).card`, for `1 ≤ i ≤ H.D`. The
hypotheses `hi` and `hiD` put `i` in the range where `hLev_nodeAt` applies. The sets
`H.Sset q i c.val` are pairwise disjoint, and every agent in `H.Sset q i c.val` is either
already on level `i` in round `H.sFirst q i` or enters the node `nodeAt H.Δ i c.val` in
round `H.sFirst q i + 1`, hence is in `H.Wset q i`. -/
theorem HCtx.sum_Sset (H : HCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D) :
    ∑ c : Fin H.Δ, (H.Sset q i c.val).card ≤ (H.Wset q i).card := by
  classical
  have hl : ∀ c : Fin H.Δ, hLev H.D H.Δ (nodeAt H.Δ i c.val) = i :=
    fun c => hLev_nodeAt H.hΔ hi hiD c.isLt
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hj
    obtain ⟨c, hc⟩ := hj
    unfold HCtx.Sset at hc; unfold HCtx.Wset
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    unfold HCtx.lv at hc ⊢
    rcases hc with h1 | ⟨h2, h3⟩
    · left; rw [h1]; exact hl c
    · right; exact ⟨h2, by rw [h3]; exact hl c⟩
  · intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j h1 h2
    unfold HCtx.Sset at h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    unfold HCtx.lv at h1 h2
    apply hne
    rcases h1 with a1 | ⟨a2, a3⟩ <;> rcases h2 with b1 | ⟨b2, b3⟩
    · exact Fin.ext (nodeAt_inj (a1.symm.trans b1))
    · exact absurd (by rw [a1]; exact hl c) b2
    · exact absurd (by rw [b1]; exact hl c') a2
    · exact Fin.ext (nodeAt_inj (a3.symm.trans b3))

/-- **The choice of the heavy node**: a column `c` with
`Δ (A_c W + (A_c + B_c) Y) ≤ 2 Y W`. -/
theorem HCtx.exists_good (H : HCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D) :
    ∃ c : Fin H.Δ, H.Δ * ((H.Aset q i c.val).card * (H.Wset q i).card +
      (H.Sset q i c.val).card * (H.Yset q i).card) ≤
        2 * (H.Yset q i).card * (H.Wset q i).card := by
  have hA := H.sum_Aset q hi hiD
  have hS := H.sum_Sset q hi hiD
  have hne : (Finset.univ : Finset (Fin H.Δ)).Nonempty := ⟨⟨0, H.hΔ⟩, Finset.mem_univ _⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le hne
    (f := fun c : Fin H.Δ => H.Δ * ((H.Aset q i c.val).card * (H.Wset q i).card +
      (H.Sset q i c.val).card * (H.Yset q i).card))
    (g := fun _ => 2 * (H.Yset q i).card * (H.Wset q i).card) (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      apply Nat.mul_le_mul_left
      nlinarith [Nat.mul_le_mul_right (H.Wset q i).card hA,
        Nat.mul_le_mul_right (H.Yset q i).card hS])
  exact ⟨c, hc⟩

open Classical in
/-- The adversary's choice of the heavy column of level `i`, from the run on `T(q)`. -/
noncomputable def HCtx.cho (H : HCtx) (q : ℕ → Fin H.Δ) (i : ℕ) : Fin H.Δ :=
  if h : ∃ c : Fin H.Δ, H.Δ * ((H.Aset q i c.val).card * (H.Wset q i).card +
      (H.Sset q i c.val).card * (H.Yset q i).card) ≤
        2 * (H.Yset q i).card * (H.Wset q i).card then h.choose else ⟨0, H.hΔ⟩

/-- The adversary's choice `H.cho q i` is a good column at level `i`: for `1 ≤ i ≤ H.D`
(`hi` and `hiD`, needed for `HCtx.exists_good`), writing `c = H.cho q i`,
`H.Δ * ((H.Aset q i c.val).card * (H.Wset q i).card + (H.Sset q i c.val).card * (H.Yset q i).card) ≤
2 * (H.Yset q i).card * (H.Wset q i).card`. That is, the chosen column is one witnessing
`HCtx.exists_good`; the `if` in the definition of `H.cho` takes the `choose` branch. -/
theorem HCtx.cho_spec (H : HCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D) :
    H.Δ * ((H.Aset q i (H.cho q i).val).card * (H.Wset q i).card +
      (H.Sset q i (H.cho q i).val).card * (H.Yset q i).card) ≤
        2 * (H.Yset q i).card * (H.Wset q i).card := by
  have h := H.exists_good q hi hiD
  unfold HCtx.cho; rw [dite_eq_left h]; exact h.choose_spec

/-- The choices level by level: `Qs i` fixes the levels below `i`. -/
noncomputable def HCtx.Qs (H : HCtx) : ℕ → ℕ → Fin H.Δ
  | 0 => fun _ => ⟨0, H.hΔ⟩
  | i + 1 => Function.update (H.Qs i) i (H.cho (H.Qs i) i)

/-- **The adversary's tree**: the heavy column of level `l` is the one chosen at stage `l`. -/
noncomputable def HCtx.qf (H : HCtx) (l : ℕ) : Fin H.Δ := H.Qs (l + 1) l

/-- The adversary's tree `H.qf` at level `i` is exactly the choice made at stage `i`:
`H.qf i = H.cho (H.Qs i) i`. By definition `H.qf i = H.Qs (i + 1) i`, and `H.Qs (i + 1)`
is `Function.update (H.Qs i) i (H.cho (H.Qs i) i)`, so this is `Function.update_self`. -/
theorem HCtx.qf_eq (H : HCtx) (i : ℕ) : H.qf i = H.cho (H.Qs i) i := by
  unfold HCtx.qf; show Function.update (H.Qs i) i (H.cho (H.Qs i) i) i = _
  rw [Function.update_self]

/-- The stage-`i` partial tree `H.Qs i` agrees with the final adversary tree `H.qf` below
`i`: for every `i`, `Agree H.qf (H.Qs i) i`, i.e. `H.qf l = H.Qs i l` for all `l < i`. This
holds because each later stage only updates the entry at its own index, never an entry
below it; the case `l = i` in the successor step is `HCtx.qf_eq`. -/
theorem HCtx.Qs_agree (H : HCtx) : ∀ i, Agree H.qf (H.Qs i) i := by
  intro i
  induction i with
  | zero => intro l hl; omega
  | succ i ih =>
    intro l hl
    show H.qf l = Function.update (H.Qs i) i (H.cho (H.Qs i) i) l
    by_cases hli : l = i
    · subst hli; rw [Function.update_self]; exact H.qf_eq l
    · rw [Function.update_of_ne hli]; exact ih l (by omega)

/-- An agent that enters level `i + 1` (`i ≥ 1`) from below comes from the heavy node of
level `i`. -/
theorem HCtx.enter (H : HCtx) (q : ℕ → Fin H.Δ) {i t : ℕ} (hi : 1 ≤ i)
    {j : Fin (H.u.runProgram H.k).agents} (h1 : H.lv q (t + 1) j = i + 1)
    (h0 : H.lv q t j < i + 1) :
    H.lv q t j = i ∧ H.pos q t j = nodeAt H.Δ i (q i).val := by
  have hs := H.lv_step q t j
  have e : H.lv q t j = i := by omega
  refine ⟨e, ?_⟩
  have := hs.2.1 (by omega) (by omega)
  rw [e] at this; exact this

/-- **Transitions**, part 1: level `i + 1` is reached after level `i`, and the agents on it in
its first round were on the heavy node of level `i` one round before. -/
theorem HCtx.trans_Y (H : HCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i)
    (h : H.Reached q (i + 1)) :
    ∃ t, t + 1 = H.sFirst q (i + 1) ∧
      ∀ j ∈ H.Yset q (i + 1), H.lv q t j = i ∧ H.pos q t j = nodeAt H.Δ i (q i).val := by
  obtain ⟨j0, hj0⟩ := H.sFirst_spec h
  have hs0 : H.sFirst q (i + 1) ≠ 0 := by
    intro e; rw [e, H.lv_zero] at hj0; omega
  refine ⟨H.sFirst q (i + 1) - 1, by omega, ?_⟩
  intro j hj
  unfold HCtx.Yset at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have e : H.sFirst q (i + 1) - 1 + 1 = H.sFirst q (i + 1) := by omega
  apply H.enter q hi (by rw [e]; exact hj)
  exact H.lv_lt_before h (by omega) j

/-- Transition between consecutive first visits, part 1. If `1 ≤ i` and level `i + 1` is
reached in the run on `T(q)` (`H.Reached q (i + 1)`), then level `i` is also reached, and
its first visit is strictly earlier: `H.Reached q i ∧ H.sFirst q i < H.sFirst q (i + 1)`.
This follows from `HCtx.trans_Y`: some agent is on level `i + 1` in round
`H.sFirst q (i + 1)`, hence was on the heavy node of level `i` one round earlier. -/
theorem HCtx.trans_s (H : HCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i)
    (h : H.Reached q (i + 1)) : H.Reached q i ∧ H.sFirst q i < H.sFirst q (i + 1) := by
  obtain ⟨t, ht, hY⟩ := H.trans_Y q hi h
  obtain ⟨j0, hj0⟩ := H.sFirst_spec h
  have hm : j0 ∈ H.Yset q (i + 1) := by unfold HCtx.Yset; simp [hj0]
  have e := (hY j0 hm).1
  exact ⟨⟨t, j0, e⟩, by have := H.sFirst_le e; omega⟩

open Classical in
/-- Transition between consecutive first visits, part 2 (the `W`-window). Let `1 ≤ i`,
suppose level `i + 1` is reached (`H.Reached q (i + 1)`), and let `t` be the round just
before its first visit (`ht : t + 1 = H.sFirst q (i + 1)`), with `hY` recording that every
agent of `H.Yset q (i + 1)` was at level `i` on the heavy node `nodeAt H.Δ i (q i).val` in
round `t` (as supplied by `HCtx.trans_Y`). Then `H.Wset q (i + 1)` is contained in the
union of the agents at that heavy node in round `t` and the agents at that heavy node in
round `t + 1`: agents already on level `i + 1` in round `t + 1` come from `hY`, and agents
entering level `i + 1` in round `t + 1` come from `HCtx.enter`. -/
theorem HCtx.trans_W (H : HCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i)
    (h : H.Reached q (i + 1)) {t : ℕ} (ht : t + 1 = H.sFirst q (i + 1))
    (hY : ∀ j ∈ H.Yset q (i + 1), H.lv q t j = i ∧ H.pos q t j = nodeAt H.Δ i (q i).val) :
    H.Wset q (i + 1) ⊆
      Finset.univ.filter (fun j => H.pos q t j = nodeAt H.Δ i (q i).val) ∪
        Finset.univ.filter (fun j => H.pos q (t + 1) j = nodeAt H.Δ i (q i).val) := by
  intro j hj
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  unfold HCtx.Wset at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rcases hj with h1 | ⟨h2, h3⟩
  · left
    exact ⟨Finset.mem_univ _, (hY j (by unfold HCtx.Yset; simp [h1])).2⟩
  · right
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle := H.lv_le_upto h le_rfl j
    rw [ht]
    exact (H.enter q hi h3 (by omega)).2

open Classical in
/-- Transition between consecutive first visits, part 3 (the `S`-window). Let `1 ≤ i ≤ H.D`
(`hi` and `hiD`, needed for `hLev_nodeAt`) and suppose level `i` is reached (`_h`,
unused in the statement of the inclusion). Then the union of the agents at the heavy node
`nodeAt H.Δ i (q i).val` in round `H.sFirst q i` and the agents at that node in round
`H.sFirst q i + 1` is contained in `H.Sset q i (q i).val`. An agent at the heavy node in
round `H.sFirst q i` satisfies the first disjunct of `H.Sset`; an agent at the heavy node
in round `H.sFirst q i + 1` either was already on level `i` (so `HCtx.lv_step` says it
stayed) or enters the node, giving the second disjunct. -/
theorem HCtx.trans_S (H : HCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D)
    (_h : H.Reached q i) :
    Finset.univ.filter (fun j => H.pos q (H.sFirst q i) j = nodeAt H.Δ i (q i).val) ∪
        Finset.univ.filter (fun j => H.pos q (H.sFirst q i + 1) j = nodeAt H.Δ i (q i).val) ⊆
      H.Sset q i (q i).val := by
  intro j hj
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj
  unfold HCtx.Sset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hj with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · by_cases hl : H.lv q (H.sFirst q i) j = i
    · left
      have hv : H.lv q (H.sFirst q i + 1) j = i := by
        unfold HCtx.lv; rw [h2]; exact hLev_nodeAt H.hΔ hi hiD (q i).isLt
      have := (H.lv_step q (H.sFirst q i) j).2.2 (by omega) (by omega)
      rw [← this]; exact h2
    · exact Or.inr ⟨hl, h2⟩

/-- **The invariant** `Y_i W_i β^(2(i-1)) ≤ k² (β k)^(s_i - s_1 - (i-1))` on the adversary's
tree. -/
theorem HCtx.inv (H : HCtx) (hX : H.XOk) (hΔ2 : 2 ≤ H.Δ) :
    ∀ i, 1 ≤ i → i ≤ H.D → H.Reached H.qf i →
      ∃ E, H.sFirst H.qf i = H.sFirst H.qf 1 + (i - 1) + E ∧
        ((H.Yset H.qf i).card : ℝ) * (H.Wset H.qf i).card * ((H.Δ : ℝ) / 2) ^ (2 * (i - 1)) ≤
          (H.k : ℝ) ^ 2 * ((H.Δ : ℝ) / 2 * H.k) ^ E := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _ _
    refine ⟨0, by omega, ?_⟩
    have hY : ((H.Yset H.qf 1).card : ℝ) ≤ H.k := by exact_mod_cast H.card_le_k _
    have hW : ((H.Wset H.qf 1).card : ℝ) ≤ H.k := by exact_mod_cast H.card_le_k _
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) (H.Yset H.qf 1).card,
      Nat.cast_nonneg (α := ℝ) (H.Wset H.qf 1).card]
  | succ i hi ih =>
    intro hiD hr
    obtain ⟨hri, hss⟩ := H.trans_s H.qf hi hr
    obtain ⟨E, hE, hinv⟩ := ih (by omega) hri
    -- the counts of level `i`, and the choice made on `Qs i`
    have hag : Agree H.qf (H.Qs i) i := H.Qs_agree i
    have hset := H.sets_agree hX hag hri
    have hcho := H.cho_spec (H.Qs i) hi (by omega)
    rw [← H.qf_eq i, (hset (H.qf i).val).1, (hset (H.qf i).val).2.1, (hset 0).2.2.1,
      (hset 0).2.2.2] at hcho
    set a := (H.Aset H.qf i (H.qf i).val).card with ha_def
    set b := (H.Sset H.qf i (H.qf i).val).card with hb_def
    set y := (H.Yset H.qf i).card with hy_def
    set w := (H.Wset H.qf i).card with hw_def
    have hy1 : 1 ≤ y := H.Yset_pos hri
    have hw1 : 1 ≤ w := le_trans hy1 (H.Yset_le_Wset _ _)
    have hA : H.Δ * a ≤ 2 * y := by
      apply Nat.le_of_mul_le_mul_right (c := w) _ (by omega)
      calc H.Δ * a * w = H.Δ * (a * w) := by ring
        _ ≤ H.Δ * (a * w + b * y) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        _ ≤ 2 * y * w := hcho
    have hB : H.Δ * b ≤ 2 * w := by
      apply Nat.le_of_mul_le_mul_right (c := y) _ (by omega)
      calc H.Δ * b * y = H.Δ * (b * y) := by ring
        _ ≤ H.Δ * (a * w + b * y) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        _ ≤ 2 * y * w := hcho
        _ = 2 * w * y := by ring
    set β : ℝ := (H.Δ : ℝ) / 2 with hβ
    have hβ1 : 1 ≤ β := by
      rw [hβ]; have : (2 : ℝ) ≤ H.Δ := by exact_mod_cast hΔ2
      linarith
    have hk1 : (1 : ℝ) ≤ H.k := by exact_mod_cast H.hk
    have hβa : β * a ≤ y := by
      have : ((H.Δ * a : ℕ) : ℝ) ≤ ((2 * y : ℕ) : ℝ) := by exact_mod_cast hA
      push_cast at this; rw [hβ]; linarith
    have hβb : β * b ≤ w := by
      have : ((H.Δ * b : ℕ) : ℝ) ≤ ((2 * w : ℕ) : ℝ) := by exact_mod_cast hB
      push_cast at this; rw [hβ]; linarith
    -- the sets of level `i + 1`
    obtain ⟨t, ht, hY⟩ := H.trans_Y H.qf hi hr
    have hW := H.trans_W H.qf hi hr ht hY
    have hS := H.trans_S H.qf hi (by omega) hri
    have hpow : ((H.Δ : ℝ) / 2) ^ (2 * (i + 1 - 1)) =
        ((H.Δ : ℝ) / 2) ^ (2 * (i - 1)) * β ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hB0 : (0 : ℝ) ≤ ((H.Δ : ℝ) / 2) ^ (2 * (i - 1)) := by positivity
    have hy'0 : (0 : ℝ) ≤ (H.Yset H.qf (i + 1)).card := Nat.cast_nonneg _
    have hw'0 : (0 : ℝ) ≤ (H.Wset H.qf (i + 1)).card := Nat.cast_nonneg _
    have hy'k : ((H.Yset H.qf (i + 1)).card : ℝ) ≤ H.k := by exact_mod_cast H.card_le_k _
    have hw'k : ((H.Wset H.qf (i + 1)).card : ℝ) ≤ H.k := by exact_mod_cast H.card_le_k _
    have hYsub : ∀ t', t' = t → H.Yset H.qf (i + 1) ⊆ Finset.univ.filter
        (fun j => H.pos H.qf t' j = nodeAt H.Δ i (H.qf i).val) := by
      classical
      intro t' e j hj; subst e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hY j hj).2
    rcases Nat.lt_or_ge t (H.sFirst H.qf i + 2) with hlt | hge
    · rcases Nat.lt_or_ge t (H.sFirst H.qf i + 1) with hlt' | hge'
      · -- `s_{i+1} = s_i + 1`
        have et : t = H.sFirst H.qf i := by omega
        refine ⟨E, by omega, ?_⟩
        have h1 : (H.Yset H.qf (i + 1)).card ≤ a := by
          rw [ha_def]; apply Finset.card_le_card
          exact (hYsub _ et.symm).trans (fun j hj => hj)
        have h2 : (H.Wset H.qf (i + 1)).card ≤ b := by
          rw [hb_def]; apply Finset.card_le_card
          refine hW.trans ?_; rw [et]; exact hS
        exact r_step0 (by linarith) hB0 hy'0 hw'0 hβa hβb (by exact_mod_cast h1)
          (by exact_mod_cast h2) hinv
      · -- `s_{i+1} = s_i + 2`
        have et : t = H.sFirst H.qf i + 1 := by omega
        refine ⟨E + 1, by omega, ?_⟩
        have h1 : (H.Yset H.qf (i + 1)).card ≤ b := by
          rw [hb_def]; apply Finset.card_le_card
          refine (hYsub _ et.symm).trans ?_
          exact (Finset.subset_union_right).trans hS
        exact (r_step1 (by linarith) (by linarith) hB0 hy'0 hw'0 (by exact_mod_cast hy1)
          (by positivity) hβb (by exact_mod_cast h1) hw'k hinv).trans (le_of_eq (by ring))
    · -- `s_{i+1} ≥ s_i + 3`
      obtain ⟨g, hg⟩ : ∃ g, t = H.sFirst H.qf i + 2 + g := ⟨t - (H.sFirst H.qf i + 2), by omega⟩
      refine ⟨E + 2 + g, by omega, ?_⟩
      have := r_step2 (β := β) (by linarith) (by linarith) hB0 hw'0
        (by exact_mod_cast hy1) (by exact_mod_cast hw1) hy'k hw'k hinv
      refine this.trans ?_
      rw [mul_assoc, ← pow_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_right₀ (by nlinarith) (by omega)

/-- **The adversary of [Dereniowski2015Fast] Thm 4.1 against local agents** (window recursion).
For every uniform program there is a choice `q` of the heavy nodes such that, on `T(q)`, an agent
is on a node of the last level `D` only in a round `t` with
`(Δ/2)^(2(D-1)) ≤ k² (Δ k / 2)^(t - D)`.  `hX` (restub 20 Nov 2026, coordinator ruling on hub
task 464): the agents' visible labels do not depend on `q` (a generic `X` could otherwise leak `q`
through the initial lights; counterexample `Counter483.hard_adversary_false`). -/
theorem hard_adversary (X : MobilityMatters.Assemble.GraphAgents.Compose.Parts)
    (u : GraphUniformProgram) (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 2 ≤ Δ) (hk : 1 ≤ k)
    (hX : ∀ (q q' : ℕ → Fin Δ) (i : Fin k),
      X.ids.visible (hardInst D Δ κ k hD (le_trans one_le_two hΔ) hk q) i =
        X.ids.visible (hardInst D Δ κ k hD (le_trans one_le_two hΔ) hk q') i) :
    ∃ q : ℕ → Fin Δ, ∀ (t : ℕ) (i : Fin (u.runProgram k).agents),
      1 + (D - 1) * Δ ≤ hPos X u D Δ κ k hD (le_trans one_le_two hΔ) hk q t i →
      hPos X u D Δ κ k hD (le_trans one_le_two hΔ) hk q t i ≤ D * Δ →
        ((Δ : ℝ) / 2) ^ (2 * (D - 1)) ≤ (k : ℝ) ^ 2 * ((Δ : ℝ) / 2 * (k : ℝ)) ^ (t - D) := by
  let H : HCtx := ⟨X, u, D, Δ, κ, k, hD, le_trans one_le_two hΔ, hk⟩
  have hXH : H.XOk := fun q q' i => hX q q' i
  refine ⟨H.qf, ?_⟩
  intro t j h1 h2
  have hlv : H.lv H.qf t j = D := hLev_top (le_trans one_le_two hΔ) hD h1 h2
  have hr : H.Reached H.qf D := ⟨t, j, hlv⟩
  obtain ⟨E, hE, hinv⟩ := H.inv hXH hΔ D hD le_rfl hr
  have hsD : H.sFirst H.qf D ≤ t := H.sFirst_le hlv
  have hr1 : H.Reached H.qf 1 := by
    obtain ⟨r, _, e⟩ := H.reach H.qf j t 1 (by rw [hlv]; exact hD)
    exact ⟨r, j, e⟩
  have hs1 : 1 ≤ H.sFirst H.qf 1 := by
    by_contra h0
    obtain ⟨j1, hj1⟩ := H.sFirst_spec hr1
    rw [show H.sFirst H.qf 1 = 0 by omega, H.lv_zero] at hj1
    omega
  have hEt : E ≤ t - D := by omega
  have hY : (1 : ℝ) ≤ (H.Yset H.qf D).card := by exact_mod_cast H.Yset_pos hr
  have hW : (1 : ℝ) ≤ (H.Wset H.qf D).card := by
    exact_mod_cast le_trans (H.Yset_pos hr) (H.Yset_le_Wset _ _)
  have hβ1 : (1 : ℝ) ≤ (Δ : ℝ) / 2 := by
    have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : (0 : ℝ) ≤ ((Δ : ℝ) / 2) ^ (2 * (D - 1)) := by positivity
  have hYW : (1 : ℝ) ≤ (H.Yset H.qf D).card * (H.Wset H.qf D).card := by nlinarith
  calc ((Δ : ℝ) / 2) ^ (2 * (D - 1))
      ≤ ((H.Yset H.qf D).card : ℝ) * (H.Wset H.qf D).card * ((Δ : ℝ) / 2) ^ (2 * (D - 1)) := by
        nlinarith
    _ ≤ (k : ℝ) ^ 2 * ((Δ : ℝ) / 2 * (k : ℝ)) ^ E := hinv
    _ ≤ (k : ℝ) ^ 2 * ((Δ : ℝ) / 2 * (k : ℝ)) ^ (t - D) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith) hEt) (by positivity)

end MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree
