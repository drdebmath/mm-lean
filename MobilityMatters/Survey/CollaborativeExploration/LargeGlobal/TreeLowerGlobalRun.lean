module

public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeGlobal
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Formalization.CollaborativeLower
public import MobilityMatters.Assemble.GraphAgents.GlobalSync
public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.HardTree
public import MobilityMatters.Survey.CollaborativeExploration.Shared.WindowAsymptotics
public import MobilityMatters.Survey.CollaborativeExploration.Shared.HlevNodeat
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.HeavyTree
public import MobilityMatters.Survey.CollaborativeExploration.Shared.HardinstOk

@[expose] public section

/-!
# Collaborative exploration, `large_global`: [Dereniowski2015Fast] Thm 4.1 (i) over the global run

Subtask of hub task 1526 (follow-up F1 of #362).  The large-team tree lower bound
`D (1 + 1/c - o(1))` (`a = 1`, real `c ≥ 1`) at the row's pin `treeMeasures axes_large_global`,
proved for `model_large_global`, which since hub task 362 admits only runs that follow the global
view (`GlobalSync.canonG`, `GlobalSync.canonG_admitted`).

**Does the window recursion survive the global view?  Yes** (hub task 2387, 3 Dec 2026).  The
recursion of `LargeTeam/HardTreeAdversary.lean` (hub task 464) uses the run only through two facts:
* *locality*: an agent stays or moves through one port per round (`GlobalSync.roundG_pos`: the
  view changes what an agent reads, not how it moves);
* *indistinguishability*: if `q, q'` agree on the levels `< i`, the runs on `T(q)`, `T(q')` agree
  (every agent's position and state) in every round `t ≤ s_i`, and in round `s_i + 1` for the
  agents not on level `i` in round `s_i`.
The second holds on the global view as well: the global snapshot of an agent reads its own node
(degree, ports, reverse ports, label) and the **lights of the whole team** in the current
configuration (`GlobalSync.lookG_others`).  Up to round `s_i` the configurations agree by
induction, so every light agrees, and the agent's own node is on a level `< i`, where `T(q)` and
`T(q')` agree (`roundG_congr`).  In round `s_i` the agents on level `i` read different degrees, but
their new lights appear only in the configuration of round `s_i + 1`; an agent outside level `i`
therefore still makes the same move in round `s_i` (`GCtx.window_agree`).  The far agents' lights
leak the heavy node one round later, exactly when an agent that came back would reveal it to a
co-located one, which the recursion already allows for (its transitions assume nothing about
round `s_i + 1` onwards).  So the invariant `Y_i W_i β^(2(i-1)) ≤ k² (βk)^(s_i - s_1 - (i-1))` and
`hard_adversaryG` hold for `GlobalSync.runG` with the same counting, which gives
`D (1 + 2/(c+1) - o(1)) ≥ D (1 + 1/c - o(1))` for `c ≥ 1` (`LargeTeamWindow.window_asymptotics`).

The adversary chain `GCtx.*` is `LargeTeamHardTree.HCtx.*` (whose run is the co-located
`graphAgentRun`) re-based on `GlobalSync.runG`; only `GCtx.run`, `GCtx.pos_step` and
`GCtx.run_succ_agent` differ (`roundG_pos`, `roundG_congr`).  The parts-only lemmas (`hLev`, the
`*_congr` lemmas of the hard tree, `r_step0/1/2`) are shared with
`LargeTeam/HardTreeAdversary.lean` through `Lemmas/HeavyTree.lean` (hub task 6480).  The analysis of `LargeTeam/WindowAsymptotics.lean` (`depthOf_theta`, `window_asymptotics`) are taken
from `Shared/WindowAsymptotics.lean` (hub task 5061; `depthOf_theta`, `window_asymptotics` are thin aliases).
The two `LargeTeam` files import the co-located run and are not needed here.

| statement | Lean name | status |
|---|---|---|
| a global round depends on the agent's node only through `T(q)` there | `roundG_congr` | PROVED |
| the adversary over the global run | `hard_adversaryG` | PROVED |
| the hard tree is admitted | `hardInstG_ok` | PROVED |
| time bridge over `GlobalSync.canonG` | `lastLevel_visitedG` | PROVED |
| [Dereniowski2015Fast] Thm 4.1 (i), p.47 | `largeGlobal_largeTeamDepthLowerG` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeGlobalTreeLowerG

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree

export MobilityMatters.Survey.CollaborativeExploration.SharedWindow (depthOf wa_le_depthOf wa_depthOf_le wa_one_le wa_key)

/-- `depthOf f = Θ(f)` (shared proof). -/
theorem depthOf_theta (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ N1 : ℕ, ∀ n, N1 ≤ n → f n ≤ 2 * (depthOf f n : ℝ) ∧ (depthOf f n : ℝ) ≤ 2 * f n :=
  MobilityMatters.Survey.CollaborativeExploration.SharedWindow.depthOf_theta f hf

/-- The asymptotics (shared proof `SharedWindow.window_asymptotics`). -/
theorem window_asymptotics (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hlog : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) Filter.atTop (nhds 0))
    (c : ℝ) (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ n, N0 ≤ n →
      2 ≤ (n - 1) / depthOf f n ∧
      ∀ T : ℕ,
        ((((n - 1) / depthOf f n : ℕ) : ℝ) / 2) ^ (2 * (depthOf f n - 1)) ≤
          ((⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ : ℕ) : ℝ) ^ 2 *
            ((((n - 1) / depthOf f n : ℕ) : ℝ) / 2 *
              ((⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ : ℕ) : ℝ)) ^ (T - depthOf f n) →
        (1 + 1 / c - ε) * (depthOf f n : ℝ) ≤ (T : ℝ) :=
  MobilityMatters.Survey.CollaborativeExploration.SharedWindow.window_asymptotics f hf hlog c hc ε hε

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The node (index) of the agent `i` in the round `t` of the **global** synchronous run
(`GlobalSync.runG`) of the uniform program `u` (team `k`) on the hard instance `T(q)`, from the
initial configuration of the parts `X`. -/
noncomputable def hPosG (X : MobilityMatters.Assemble.GraphAgents.Compose.Parts)
    (u : GraphUniformProgram) (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k)
    (q : ℕ → Fin Δ) (t : ℕ) (i : Fin (u.runProgram k).agents) : ℕ :=
  (runG (hardInst D Δ κ k hD hΔ hk q) (u.runProgram k)
    (X.initialConf (hardInst D Δ κ k hD hΔ hk q) (u.runProgram k) (Nat.max_eq_right hk)) t
    i).1.1.val

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **Indistinguishability of one global round**: the round of an agent on `T(q)` and on `T(q')`
from the same configuration agree when the two trees agree at the agent's node (degree, ports,
reverse ports).  The global snapshot reads the other agents' lights off the configuration, which
is the same in both. -/
theorem roundG_congr (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k)
    (p : GraphAgentProgram) (q q' : ℕ → Fin Δ)
    (c : GraphAgentConf (hardInst D Δ κ k hD hΔ hk q) p) (j : Fin p.agents)
    (hdeg : hDeg D Δ κ q (c j).1.1.val = hDeg D Δ κ q' (c j).1.1.val)
    (hnbr : ∀ r, hNbr D Δ κ q (c j).1.1.val r = hNbr D Δ κ q' (c j).1.1.val r)
    (hrev : ∀ r, hRev D Δ κ q (c j).1.1.val r = hRev D Δ κ q' (c j).1.1.val r) :
    roundG (hardInst D Δ κ k hD hΔ hk q) p c j =
      roundG (hardInst D Δ κ k hD hΔ hk q') p c j := by
  have e1 : (hGraph D Δ κ hD hΔ q).rev (c j).1.1 = (hGraph D Δ κ hD hΔ q').rev (c j).1.1 := by
    funext r; exact Fin.ext (hrev r.val)
  have e2 : (hGraph D Δ κ hD hΔ q).nbr (c j).1.1 = (hGraph D Δ κ hD hΔ q').nbr (c j).1.1 := by
    funext r; exact Fin.ext (hnbr r.val)
  have e3 : (hGraph D Δ κ hD hΔ q).degree (c j).1.1 = (hGraph D Δ κ hD hΔ q').degree (c j).1.1 :=
    hdeg
  rw [roundG_active, roundG_active (hardInst D Δ κ k hD hΔ hk q') p c j]
  unfold graphAgentSystemG labelledAgentSystemG
  simp only []
  dsimp only [hardInst]
  simp only [e1, e2, e3] <;> rfl

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The data of the adversary argument: the parts, the program, the sizes. -/
structure GCtx where
  X : MobilityMatters.Assemble.GraphAgents.Compose.Parts
  u : GraphUniformProgram
  D : ℕ
  Δ : ℕ
  κ : ℕ
  k : ℕ
  hD : 1 ≤ D
  hΔ : 1 ≤ Δ
  hk : 1 ≤ k

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The hard instance `T(q)`. -/
noncomputable def GCtx.inst (H : GCtx) (q : ℕ → Fin H.Δ) : GraphAgentInstance :=
  hardInst H.D H.Δ H.κ H.k H.hD H.hΔ H.hk q

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The global synchronous run (`GlobalSync.runG`) on `T(q)`. -/
noncomputable def GCtx.run (H : GCtx) (q : ℕ → Fin H.Δ) (t : ℕ) :
    GraphAgentConf (H.inst q) (H.u.runProgram H.k) :=
  runG (H.inst q) (H.u.runProgram H.k)
    (H.X.initialConf (H.inst q) (H.u.runProgram H.k) (Nat.max_eq_right H.hk)) t

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The node (index) of the agent `j` in round `t` (this is `hPosG`). -/
noncomputable def GCtx.pos (H : GCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) : ℕ :=
  (H.run q t j).1.1.val

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The level of the agent `j` in round `t`. -/
noncomputable def GCtx.lv (H : GCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) : ℕ :=
  hLev H.D H.Δ (H.pos q t j)

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The labels of the parts do not depend on `q` (the hypothesis `hX`). -/
def GCtx.XOk (H : GCtx) : Prop :=
  ∀ (q q' : ℕ → Fin H.Δ) (i : Fin H.k),
    H.X.ids.visible (H.inst q) i = H.X.ids.visible (H.inst q') i

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- In round `0`, every agent `j` of the run `H.run q` on `T(q)` is at node `0`, for any `q`. -/
theorem GCtx.pos_zero (H : GCtx) (q : ℕ → Fin H.Δ) (j : Fin (H.u.runProgram H.k).agents) :
    H.pos q 0 j = 0 := rfl

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- In round `0`, every agent `j` of the run `H.run q` on `T(q)` is at level `0`, since its position is the root `0` by `GCtx.pos_zero`. -/
theorem GCtx.lv_zero (H : GCtx) (q : ℕ → Fin H.Δ) (j : Fin (H.u.runProgram H.k).agents) :
    H.lv q 0 j = 0 := by
  unfold GCtx.lv; rw [H.pos_zero]; exact hLev_zero _ _

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- In every round `t`, the position `H.pos q t j` of agent `j` on `T(q)` is a valid node index, below `hN H.D H.Δ H.κ`. -/
theorem GCtx.pos_lt (H : GCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) : H.pos q t j < hN H.D H.Δ H.κ :=
  (H.run q t j).1.1.isLt

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- Locality in one round: from round `t` to round `t + 1`, agent `j` on `T(q)` either stays at `H.pos q t j`, or moves along a port `r` to `hNbr H.D H.Δ H.κ q (H.pos q t j) r`. -/
theorem GCtx.pos_step (H : GCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) :
    H.pos q (t + 1) j = H.pos q t j ∨
      ∃ r, H.pos q (t + 1) j = hNbr H.D H.Δ H.κ q (H.pos q t j) r := by
  rcases roundG_pos (H.inst q) (H.u.runProgram H.k) (H.run q t) j with h | ⟨r, h⟩
  · left
    show (roundG (H.inst q) (H.u.runProgram H.k) (H.run q t) j).1.1.val = _
    rw [h]; rfl
  · right
    refine ⟨r.val, ?_⟩
    show (roundG (H.inst q) (H.u.runProgram H.k) (H.run q t) j).1.1.val = _
    rw [h]; rfl

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- One round raises an agent's level by at most one: `H.lv q (t + 1) j ≤ H.lv q t j + 1`. Moreover, if the level rises by one and `1 ≤ H.lv q t j`, then `H.pos q t j` is the heavy node `nodeAt H.Δ (H.lv q t j) (q (H.lv q t j)).val` of its level; and if the level stays the same and `1 ≤ H.lv q t j`, then the agent does not move, `H.pos q (t + 1) j = H.pos q t j`. -/
theorem GCtx.lv_step (H : GCtx) (q : ℕ → Fin H.Δ) (t : ℕ)
    (j : Fin (H.u.runProgram H.k).agents) :
    H.lv q (t + 1) j ≤ H.lv q t j + 1 ∧
      (H.lv q (t + 1) j = H.lv q t j + 1 → 1 ≤ H.lv q t j →
        H.pos q t j = nodeAt H.Δ (H.lv q t j) (q (H.lv q t j)).val) ∧
      (H.lv q (t + 1) j = H.lv q t j → 1 ≤ H.lv q t j → H.pos q (t + 1) j = H.pos q t j) := by
  unfold GCtx.lv
  rcases H.pos_step q t j with h | ⟨r, h⟩
  · rw [h]; exact ⟨by omega, fun e => by omega, fun _ _ => rfl⟩
  · rw [h]; exact hNbr_lev H.hD H.hΔ q (H.pos_lt q t j) r

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- An agent at level `≥ m` was at level exactly `m` at some round before. -/
theorem GCtx.reach (H : GCtx) (q : ℕ → Fin H.Δ) (j : Fin (H.u.runProgram H.k).agents) :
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

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **Indistinguishability, one agent, one round**: if the two runs agree in round `t` and the
agent is on a level below `i`, on which `q` and `q'` agree, it does the same in both. -/
theorem GCtx.run_succ_agent (H : GCtx) {q q' : ℕ → Fin H.Δ} {i t : ℕ} (hq : Agree q q' i)
    (ht : H.run q t = H.run q' t) (j : Fin (H.u.runProgram H.k).agents)
    (hj : H.lv q t j < i) : H.run q (t + 1) j = H.run q' (t + 1) j := by
  show roundG (H.inst q) _ (H.run q t) j = roundG (H.inst q') _ (H.run q' t) j
  rw [← ht]
  exact roundG_congr H.D H.Δ H.κ H.k H.hD H.hΔ H.hk _ q q' _ j (hDeg_congr hq hj)
    (hNbr_congr hq hj) (hRev_congr hq hj)

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **Indistinguishability**: while every agent is on a level below `i`, the runs on `T(q)` and
`T(q')` agree, when `q` and `q'` agree below `i`. -/
theorem GCtx.run_eq (H : GCtx) (hX : H.XOk) {q q' : ℕ → Fin H.Δ} {i : ℕ} (hq : Agree q q' i) :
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

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- Level `i` is reached in the run on `T(q)`. -/
def GCtx.Reached (H : GCtx) (q : ℕ → Fin H.Δ) (i : ℕ) : Prop := ∃ t j, H.lv q t j = i

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open Classical in
/-- The first round `s_i` in which an agent is on level `i` (`0` if there is none). -/
noncomputable def GCtx.sFirst (H : GCtx) (q : ℕ → Fin H.Δ) (i : ℕ) : ℕ :=
  if h : H.Reached q i then Nat.find h else 0

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- If `h : H.Reached q i`, then some agent `j` is at level `i` in round `H.sFirst q i`, the first such round. -/
theorem GCtx.sFirst_spec (H : GCtx) {q : ℕ → Fin H.Δ} {i : ℕ} (h : H.Reached q i) :
    ∃ j, H.lv q (H.sFirst q i) j = i := by
  unfold GCtx.sFirst; rw [dite_eq_left h]; exact Nat.find_spec h

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- If `h : H.Reached q i` and `hr : r < H.sFirst q i`, then no agent `j` is at level `i` in the earlier round `r`. -/
theorem GCtx.sFirst_min (H : GCtx) {q : ℕ → Fin H.Δ} {i r : ℕ} (h : H.Reached q i)
    (hr : r < H.sFirst q i) (j : Fin (H.u.runProgram H.k).agents) : H.lv q r j ≠ i := by
  unfold GCtx.sFirst at hr; rw [dite_eq_left h] at hr
  exact fun e => Nat.find_min h hr ⟨j, e⟩

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- If agent `j` is at level `i` in round `t` (`e : H.lv q t j = i`), then the first such round satisfies `H.sFirst q i ≤ t`. -/
theorem GCtx.sFirst_le (H : GCtx) {q : ℕ → Fin H.Δ} {i t : ℕ}
    {j : Fin (H.u.runProgram H.k).agents} (e : H.lv q t j = i) : H.sFirst q i ≤ t := by
  have h : H.Reached q i := ⟨t, j, e⟩
  unfold GCtx.sFirst; rw [dite_eq_left h]; exact Nat.find_min' h ⟨j, e⟩

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- If `h : H.Reached q i` and `hr : r < H.sFirst q i`, then every agent `j` is strictly below level `i` in round `r`: `H.lv q r j < i`. -/
theorem GCtx.lv_lt_before (H : GCtx) {q : ℕ → Fin H.Δ} {i r : ℕ} (h : H.Reached q i)
    (hr : r < H.sFirst q i) (j : Fin (H.u.runProgram H.k).agents) : H.lv q r j < i := by
  by_contra hc
  obtain ⟨r', hr', e⟩ := H.reach q j r i (by omega)
  exact H.sFirst_min h (lt_of_le_of_lt hr' hr) j e

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- Up to the first round `H.sFirst q i` in which level `i` is reached (hypothesis `h : H.Reached q i`), no agent `j` is above level `i`: for `t ≤ H.sFirst q i`, `H.lv q t j ≤ i`. -/
theorem GCtx.lv_le_upto (H : GCtx) {q : ℕ → Fin H.Δ} {i t : ℕ} (h : H.Reached q i)
    (ht : t ≤ H.sFirst q i) (j : Fin (H.u.runProgram H.k).agents) : H.lv q t j ≤ i := by
  by_contra hc
  obtain ⟨r', hr', e⟩ := H.reach q j t i (by omega)
  rcases Nat.lt_or_ge r' (H.sFirst q i) with h1 | h1
  · exact H.sFirst_min h h1 j e
  · have : r' = t := by omega
    subst this; omega

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **Indistinguishability up to the first visit of level `i`.** -/
theorem GCtx.indist (H : GCtx) (hX : H.XOk) {q q' : ℕ → Fin H.Δ} {i : ℕ} (hq : Agree q q' i)
    (h : H.Reached q i) :
    H.Reached q' i ∧ H.sFirst q' i = H.sFirst q i ∧
      ∀ t ≤ H.sFirst q i, H.run q t = H.run q' t := by
  have hrun : ∀ t ≤ H.sFirst q i, H.run q t = H.run q' t := fun t ht =>
    H.run_eq hX hq t (fun r hr j => H.lv_lt_before h (by omega) j)
  have hlv : ∀ t ≤ H.sFirst q i, ∀ j, H.lv q' t j = H.lv q t j := by
    intro t ht j; unfold GCtx.lv GCtx.pos; rw [hrun t ht]
  obtain ⟨j, hj⟩ := H.sFirst_spec h
  have hr' : H.Reached q' i := ⟨H.sFirst q i, j, by rw [hlv _ le_rfl]; exact hj⟩
  refine ⟨hr', le_antisymm (H.sFirst_le (by rw [hlv _ le_rfl]; exact hj)) ?_, hrun⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j', hj'⟩ := H.sFirst_spec hr'
  exact H.sFirst_min h hlt j' (by rw [← hlv _ hlt.le]; exact hj')

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The two rounds of the window of level `i` agree (for the agents below level `i` in the
first round of the window). -/
theorem GCtx.window_agree (H : GCtx) (hX : H.XOk) {q q' : ℕ → Fin H.Δ} {i : ℕ}
    (hq : Agree q q' i) (h : H.Reached q i) (j : Fin (H.u.runProgram H.k).agents) :
    H.pos q' (H.sFirst q' i) j = H.pos q (H.sFirst q i) j ∧
      H.lv q' (H.sFirst q' i) j = H.lv q (H.sFirst q i) j ∧
      (H.lv q (H.sFirst q i) j ≠ i →
        H.pos q' (H.sFirst q' i + 1) j = H.pos q (H.sFirst q i + 1) j) := by
  obtain ⟨_, hs, hrun⟩ := H.indist hX hq h
  rw [hs]
  have e1 : H.pos q' (H.sFirst q i) j = H.pos q (H.sFirst q i) j := by
    unfold GCtx.pos; rw [hrun _ le_rfl]
  refine ⟨e1, by unfold GCtx.lv; rw [e1], fun hne => ?_⟩
  have hlt : H.lv q (H.sFirst q i) j < i := by
    have := H.lv_le_upto h le_rfl j; omega
  have := H.run_succ_agent hq (hrun _ le_rfl) j hlt
  unfold GCtx.pos; rw [this]

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open Classical in
/-- `A_x`: the agents on the node `x` (column `c` of level `i`) in round `s_i`. -/
noncomputable def GCtx.Aset (H : GCtx) (q : ℕ → Fin H.Δ) (i c : ℕ) :
    Finset (Fin (H.u.runProgram H.k).agents) :=
  Finset.univ.filter (fun j => H.pos q (H.sFirst q i) j = nodeAt H.Δ i c)

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open Classical in
/-- `A_x ∪ B_x`: the agents on `x` in round `s_i`, or entering it in round `s_i + 1`. -/
noncomputable def GCtx.Sset (H : GCtx) (q : ℕ → Fin H.Δ) (i c : ℕ) :
    Finset (Fin (H.u.runProgram H.k).agents) :=
  Finset.univ.filter (fun j => H.pos q (H.sFirst q i) j = nodeAt H.Δ i c ∨
    (H.lv q (H.sFirst q i) j ≠ i ∧ H.pos q (H.sFirst q i + 1) j = nodeAt H.Δ i c))

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open Classical in
/-- The agents on level `i` in round `s_i` (`Y = Σ A_x`). -/
noncomputable def GCtx.Yset (H : GCtx) (q : ℕ → Fin H.Δ) (i : ℕ) :
    Finset (Fin (H.u.runProgram H.k).agents) :=
  Finset.univ.filter (fun j => H.lv q (H.sFirst q i) j = i)

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open Classical in
/-- The agents on level `i` in round `s_i` or entering it in round `s_i + 1`
(`W = Σ (A_x + B_x)`). -/
noncomputable def GCtx.Wset (H : GCtx) (q : ℕ → Fin H.Δ) (i : ℕ) :
    Finset (Fin (H.u.runProgram H.k).agents) :=
  Finset.univ.filter (fun j => H.lv q (H.sFirst q i) j = i ∨
    (H.lv q (H.sFirst q i) j ≠ i ∧ H.lv q (H.sFirst q i + 1) j = i))

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The level-`i` agent sets agree between `T(q)` and `T(q')` when `q` and `q'` agree below `i` (`hq : Agree q q' i`), level `i` is reached on `T(q)` (`h : H.Reached q i`), and the parts' visible labels do not depend on `q` (`hX : H.XOk`): for every column `c`, `H.Aset q' i c = H.Aset q i c`, `H.Sset q' i c = H.Sset q i c`, and `H.Yset q' i = H.Yset q i` and `H.Wset q' i = H.Wset q i`. -/
theorem GCtx.sets_agree (H : GCtx) (hX : H.XOk) {q q' : ℕ → Fin H.Δ} {i : ℕ}
    (hq : Agree q q' i) (h : H.Reached q i) (c : ℕ) :
    H.Aset q' i c = H.Aset q i c ∧ H.Sset q' i c = H.Sset q i c ∧
      H.Yset q' i = H.Yset q i ∧ H.Wset q' i = H.Wset q i := by
  have W := H.window_agree hX hq h
  have L : ∀ j, H.lv q (H.sFirst q i) j ≠ i →
      H.lv q' (H.sFirst q' i + 1) j = H.lv q (H.sFirst q i + 1) j := by
    intro j hne; unfold GCtx.lv; rw [(W j).2.2 hne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold GCtx.Aset; apply Finset.filter_congr; intro j _; rw [(W j).1]
  · unfold GCtx.Sset; apply Finset.filter_congr; intro j _
    rw [(W j).1, (W j).2.1]
    constructor
    · rintro (h1 | ⟨h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, by rw [← (W j).2.2 h2]; exact h3⟩
    · rintro (h1 | ⟨h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, by rw [(W j).2.2 h2]; exact h3⟩
  · unfold GCtx.Yset; apply Finset.filter_congr; intro j _; rw [(W j).2.1]
  · unfold GCtx.Wset; apply Finset.filter_congr; intro j _
    rw [(W j).2.1]
    constructor
    · rintro (h1 | ⟨h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, by rw [← L j h2]; exact h3⟩
    · rintro (h1 | ⟨h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h2, by rw [L j h2]; exact h3⟩

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- Any `Finset` `S` of agents of `H.u.runProgram H.k` has cardinality at most `H.k`. -/
theorem GCtx.card_le_k (H : GCtx) (S : Finset (Fin (H.u.runProgram H.k).agents)) :
    S.card ≤ H.k :=
  (Finset.card_le_univ S).trans (by rw [Fintype.card_fin]; exact (Nat.max_eq_right H.hk).le)

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- If level `i` is reached on `T(q)` (`h : H.Reached q i`), then `H.Yset q i` — the agents on level `i` in round `H.sFirst q i` — is nonempty, so `1 ≤ (H.Yset q i).card`. -/
theorem GCtx.Yset_pos (H : GCtx) {q : ℕ → Fin H.Δ} {i : ℕ} (h : H.Reached q i) :
    1 ≤ (H.Yset q i).card := by
  obtain ⟨j, hj⟩ := H.sFirst_spec h
  exact Finset.card_pos.mpr ⟨j, by unfold GCtx.Yset; simp [hj]⟩

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- Every agent on level `i` in round `H.sFirst q i` is also counted in `H.Wset q i`, so `(H.Yset q i).card ≤ (H.Wset q i).card`. -/
theorem GCtx.Yset_le_Wset (H : GCtx) (q : ℕ → Fin H.Δ) (i : ℕ) :
    (H.Yset q i).card ≤ (H.Wset q i).card := by
  apply Finset.card_le_card
  intro j hj
  unfold GCtx.Yset at hj; unfold GCtx.Wset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact Or.inl hj

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- For `1 ≤ i ≤ H.D`, the sets `H.Aset q i c.val` over all columns `c : Fin H.Δ` are disjoint and each is contained in `H.Yset q i`, so `∑ c : Fin H.Δ, (H.Aset q i c.val).card ≤ (H.Yset q i).card`. -/
theorem GCtx.sum_Aset (H : GCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D) :
    ∑ c : Fin H.Δ, (H.Aset q i c.val).card ≤ (H.Yset q i).card := by
  classical
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hj
    obtain ⟨c, hc⟩ := hj
    unfold GCtx.Aset at hc; unfold GCtx.Yset
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    unfold GCtx.lv; rw [hc]; exact hLev_nodeAt H.hΔ hi hiD c.isLt
  · intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j h1 h2
    unfold GCtx.Aset at h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Fin.ext (nodeAt_inj (h1.symm.trans h2)))

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- For `1 ≤ i ≤ H.D`, the sets `H.Sset q i c.val` over all columns `c : Fin H.Δ` are disjoint and each is contained in `H.Wset q i`, so `∑ c : Fin H.Δ, (H.Sset q i c.val).card ≤ (H.Wset q i).card`. -/
theorem GCtx.sum_Sset (H : GCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D) :
    ∑ c : Fin H.Δ, (H.Sset q i c.val).card ≤ (H.Wset q i).card := by
  classical
  have hl : ∀ c : Fin H.Δ, hLev H.D H.Δ (nodeAt H.Δ i c.val) = i :=
    fun c => hLev_nodeAt H.hΔ hi hiD c.isLt
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hj
    obtain ⟨c, hc⟩ := hj
    unfold GCtx.Sset at hc; unfold GCtx.Wset
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    unfold GCtx.lv at hc ⊢
    rcases hc with h1 | ⟨h2, h3⟩
    · left; rw [h1]; exact hl c
    · right; exact ⟨h2, by rw [h3]; exact hl c⟩
  · intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j h1 h2
    unfold GCtx.Sset at h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    unfold GCtx.lv at h1 h2
    apply hne
    rcases h1 with a1 | ⟨a2, a3⟩ <;> rcases h2 with b1 | ⟨b2, b3⟩
    · exact Fin.ext (nodeAt_inj (a1.symm.trans b1))
    · exact absurd (by rw [a1]; exact hl c) b2
    · exact absurd (by rw [b1]; exact hl c') a2
    · exact Fin.ext (nodeAt_inj (a3.symm.trans b3))

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **The choice of the heavy node**: a column `c` with
`Δ (A_c W + (A_c + B_c) Y) ≤ 2 Y W`. -/
theorem GCtx.exists_good (H : GCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D) :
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

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open Classical in
/-- The adversary's choice of the heavy column of level `i`, from the run on `T(q)`. -/
noncomputable def GCtx.cho (H : GCtx) (q : ℕ → Fin H.Δ) (i : ℕ) : Fin H.Δ :=
  if h : ∃ c : Fin H.Δ, H.Δ * ((H.Aset q i c.val).card * (H.Wset q i).card +
      (H.Sset q i c.val).card * (H.Yset q i).card) ≤
        2 * (H.Yset q i).card * (H.Wset q i).card then h.choose else ⟨0, H.hΔ⟩

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The chosen column `H.cho q i` is good for `1 ≤ i ≤ H.D`: `H.Δ * ((H.Aset q i (H.cho q i).val).card * (H.Wset q i).card + (H.Sset q i (H.cho q i).val).card * (H.Yset q i).card) ≤ 2 * (H.Yset q i).card * (H.Wset q i).card`. -/
theorem GCtx.cho_spec (H : GCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D) :
    H.Δ * ((H.Aset q i (H.cho q i).val).card * (H.Wset q i).card +
      (H.Sset q i (H.cho q i).val).card * (H.Yset q i).card) ≤
        2 * (H.Yset q i).card * (H.Wset q i).card := by
  have h := H.exists_good q hi hiD
  unfold GCtx.cho; rw [dite_eq_left h]; exact h.choose_spec

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The choices level by level: `Qs i` fixes the levels below `i`. -/
noncomputable def GCtx.Qs (H : GCtx) : ℕ → ℕ → Fin H.Δ
  | 0 => fun _ => ⟨0, H.hΔ⟩
  | i + 1 => Function.update (H.Qs i) i (H.cho (H.Qs i) i)

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **The adversary's tree**: the heavy column of level `l` is the one chosen at stage `l`. -/
noncomputable def GCtx.qf (H : GCtx) (l : ℕ) : Fin H.Δ := H.Qs (l + 1) l

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The adversary's tree `H.qf` at level `i` is the column chosen at stage `i`: `H.qf i = H.cho (H.Qs i) i`. -/
theorem GCtx.qf_eq (H : GCtx) (i : ℕ) : H.qf i = H.cho (H.Qs i) i := by
  unfold GCtx.qf; show Function.update (H.Qs i) i (H.cho (H.Qs i) i) i = _
  rw [Function.update_self]

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- For every `i`, the adversary's tree `H.qf` and the stage-`i` approximation `H.Qs i` agree below `i`: `Agree H.qf (H.Qs i) i`. -/
theorem GCtx.Qs_agree (H : GCtx) : ∀ i, Agree H.qf (H.Qs i) i := by
  intro i
  induction i with
  | zero => intro l hl; omega
  | succ i ih =>
    intro l hl
    show H.qf l = Function.update (H.Qs i) i (H.cho (H.Qs i) i) l
    by_cases hli : l = i
    · subst hli; rw [Function.update_self]; exact H.qf_eq l
    · rw [Function.update_of_ne hli]; exact ih l (by omega)

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- An agent that enters level `i + 1` (`i ≥ 1`) from below comes from the heavy node of
level `i`. -/
theorem GCtx.enter (H : GCtx) (q : ℕ → Fin H.Δ) {i t : ℕ} (hi : 1 ≤ i)
    {j : Fin (H.u.runProgram H.k).agents} (h1 : H.lv q (t + 1) j = i + 1)
    (h0 : H.lv q t j < i + 1) :
    H.lv q t j = i ∧ H.pos q t j = nodeAt H.Δ i (q i).val := by
  have hs := H.lv_step q t j
  have e : H.lv q t j = i := by omega
  refine ⟨e, ?_⟩
  have := hs.2.1 (by omega) (by omega)
  rw [e] at this; exact this

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **Transitions**, part 1: level `i + 1` is reached after level `i`, and the agents on it in
its first round were on the heavy node of level `i` one round before. -/
theorem GCtx.trans_Y (H : GCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i)
    (h : H.Reached q (i + 1)) :
    ∃ t, t + 1 = H.sFirst q (i + 1) ∧
      ∀ j ∈ H.Yset q (i + 1), H.lv q t j = i ∧ H.pos q t j = nodeAt H.Δ i (q i).val := by
  obtain ⟨j0, hj0⟩ := H.sFirst_spec h
  have hs0 : H.sFirst q (i + 1) ≠ 0 := by
    intro e; rw [e, H.lv_zero] at hj0; omega
  refine ⟨H.sFirst q (i + 1) - 1, by omega, ?_⟩
  intro j hj
  unfold GCtx.Yset at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have e : H.sFirst q (i + 1) - 1 + 1 = H.sFirst q (i + 1) := by omega
  apply H.enter q hi (by rw [e]; exact hj)
  exact H.lv_lt_before h (by omega) j

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- For `1 ≤ i`, if level `i + 1` is reached on `T(q)` (`h : H.Reached q (i + 1)`), then level `i` is reached earlier: `H.Reached q i` and `H.sFirst q i < H.sFirst q (i + 1)`. -/
theorem GCtx.trans_s (H : GCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i)
    (h : H.Reached q (i + 1)) : H.Reached q i ∧ H.sFirst q i < H.sFirst q (i + 1) := by
  obtain ⟨t, ht, hY⟩ := H.trans_Y q hi h
  obtain ⟨j0, hj0⟩ := H.sFirst_spec h
  have hm : j0 ∈ H.Yset q (i + 1) := by unfold GCtx.Yset; simp [hj0]
  have e := (hY j0 hm).1
  exact ⟨⟨t, j0, e⟩, by have := H.sFirst_le e; omega⟩

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open Classical in
/-- Let `t + 1 = H.sFirst q (i + 1)` be the round before the first round on level `i + 1`, with `1 ≤ i`, `H.Reached q (i + 1)`, and every `j ∈ H.Yset q (i + 1)` at level `i` on the heavy node `nodeAt H.Δ i (q i).val` in round `t` (`hY`). Then every agent of `H.Wset q (i + 1)` is at that heavy node in round `t` or in round `t + 1`. -/
theorem GCtx.trans_W (H : GCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i)
    (h : H.Reached q (i + 1)) {t : ℕ} (ht : t + 1 = H.sFirst q (i + 1))
    (hY : ∀ j ∈ H.Yset q (i + 1), H.lv q t j = i ∧ H.pos q t j = nodeAt H.Δ i (q i).val) :
    H.Wset q (i + 1) ⊆
      Finset.univ.filter (fun j => H.pos q t j = nodeAt H.Δ i (q i).val) ∪
        Finset.univ.filter (fun j => H.pos q (t + 1) j = nodeAt H.Δ i (q i).val) := by
  intro j hj
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  unfold GCtx.Wset at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rcases hj with h1 | ⟨h2, h3⟩
  · left
    exact ⟨Finset.mem_univ _, (hY j (by unfold GCtx.Yset; simp [h1])).2⟩
  · right
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle := H.lv_le_upto h le_rfl j
    rw [ht]
    exact (H.enter q hi h3 (by omega)).2

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open Classical in
theorem GCtx.trans_S (H : GCtx) (q : ℕ → Fin H.Δ) {i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ H.D)
    (_h : H.Reached q i) :
    Finset.univ.filter (fun j => H.pos q (H.sFirst q i) j = nodeAt H.Δ i (q i).val) ∪
        Finset.univ.filter (fun j => H.pos q (H.sFirst q i + 1) j = nodeAt H.Δ i (q i).val) ⊆
      H.Sset q i (q i).val := by
  intro j hj
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj
  unfold GCtx.Sset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hj with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · by_cases hl : H.lv q (H.sFirst q i) j = i
    · left
      have hv : H.lv q (H.sFirst q i + 1) j = i := by
        unfold GCtx.lv; rw [h2]; exact hLev_nodeAt H.hΔ hi hiD (q i).isLt
      have := (H.lv_step q (H.sFirst q i) j).2.2 (by omega) (by omega)
      rw [← this]; exact h2
    · exact Or.inr ⟨hl, h2⟩

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **The invariant** `Y_i W_i β^(2(i-1)) ≤ k² (β k)^(s_i - s_1 - (i-1))` on the adversary's
tree. -/
theorem GCtx.inv (H : GCtx) (hX : H.XOk) (hΔ2 : 2 ≤ H.Δ) :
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

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- **The adversary of [Dereniowski2015Fast] Thm 4.1 against agents on the global view** (window
recursion of `LargeTeamHardTree.hard_adversary`, over `GlobalSync.runG`).
For every uniform program there is a choice `q` of the heavy nodes such that, on `T(q)`, an agent
is on a node of the last level `D` only in a round `t` with
`(Δ/2)^(2(D-1)) ≤ k² (Δ k / 2)^(t - D)`.  `hX` (restub 20 Nov 2026, coordinator ruling on hub
task 464): the agents' visible labels do not depend on `q` (a generic `X` could otherwise leak `q`
through the initial lights; counterexample `Counter483.hard_adversary_false`). -/
theorem hard_adversaryG (X : MobilityMatters.Assemble.GraphAgents.Compose.Parts)
    (u : GraphUniformProgram) (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 2 ≤ Δ) (hk : 1 ≤ k)
    (hX : ∀ (q q' : ℕ → Fin Δ) (i : Fin k),
      X.ids.visible (hardInst D Δ κ k hD (le_trans one_le_two hΔ) hk q) i =
        X.ids.visible (hardInst D Δ κ k hD (le_trans one_le_two hΔ) hk q') i) :
    ∃ q : ℕ → Fin Δ, ∀ (t : ℕ) (i : Fin (u.runProgram k).agents),
      1 + (D - 1) * Δ ≤ hPosG X u D Δ κ k hD (le_trans one_le_two hΔ) hk q t i →
      hPosG X u D Δ κ k hD (le_trans one_le_two hΔ) hk q t i ≤ D * Δ →
        ((Δ : ℝ) / 2) ^ (2 * (D - 1)) ≤ (k : ℝ) ^ 2 * ((Δ : ℝ) / 2 * (k : ℝ)) ^ (t - D) := by
  let H : GCtx := ⟨X, u, D, Δ, κ, k, hD, le_trans one_le_two hΔ, hk⟩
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

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The hard instance is admitted by the variant when `n ≤ k` (as `LargeGlobalTreeLower.hardInst_ok`,
which imports this file). -/
theorem hardInstG_ok (D Δ κ k : ℕ) (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) (q : ℕ → Fin Δ)
    (hkn : hN D Δ κ ≤ k) :
    parts_large_global.instanceOk axes_large_global (hardInst D Δ κ k hD hΔ hk q) := by
  exact MobilityMatters.Survey.CollaborativeExploration.Shared.hardInst_instanceOk_large_global
    D Δ κ k hD hΔ hk q hkn

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
/-- The global synchronous run of a uniform program from the initial configuration of the parts
of `large_global` (`GlobalSync.canonG`). -/
noncomputable def canonG (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  GlobalSync.canonG parts_large_global w (u.runProgram w.team) (Nat.max_eq_right w.hteam)

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Schedule in
/-- The global run is admitted by `large_global` (`GlobalSync.canonG_admitted`). -/
theorem canonG_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    parts_large_global.timing.predicate (canonG u w).sched ∧
    (canonG u w).conf 0 =
      parts_large_global.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_large_global.execOk axes_large_global w (Nat.max_eq_right w.hteam) (canonG u w) ∧
    execDelay (canonG u w) = 0 :=
  GlobalSync.canonG_admitted parts_large_global axes_large_global rfl rfl rfl
    (fun h => absurd h (by decide)) w _ _

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open MobilityMatters.Assemble.GraphAgents.Compose in
/-- **The time bridge over the global run**: a bounded time covers `canonG`, so some agent is on
a node of the last level in a round `s ≤ time`. -/
theorem lastLevel_visitedG (alg : model_large_global.Algo) (D Δ κ k : ℕ) (hD : 1 ≤ D)
    (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) (q : ℕ → Fin Δ)
    (hb : model_large_global.timeBounded alg (hardInst D Δ κ k hD hΔ hk q)) :
    ∃ s ≤ model_large_global.time alg (hardInst D Δ κ k hD hΔ hk q), ∃ i,
      hPosG parts_large_global alg.1 D Δ κ k hD hΔ hk q s i = 1 + (D - 1) * Δ := by
  obtain ⟨h, t, ht⟩ := hb
  obtain ⟨htim, hconf, hok, hdel⟩ := canonG_admitted alg.1 (hardInst D Δ κ k hD hΔ hk q)
  obtain ⟨r, hr, hgoal⟩ := leastTime_spec
    (B := parts_large_global.TimeBound axes_large_global
      (alg.1.runAlgorithm (hardInst D Δ κ k hD hΔ hk q).team) (hardInst D Δ κ k hD hΔ hk q))
    h ⟨t, ht⟩ (canonG alg.1 (hardInst D Δ κ k hD hΔ hk q)) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  have hlt : 1 + (D - 1) * Δ < hN D Δ κ := by
    unfold hN
    have : (D - 1) * Δ + Δ = D * Δ := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  obtain ⟨s, hs, a, ha⟩ := hgoal ⟨1 + (D - 1) * Δ, hlt⟩
  exact ⟨s, le_trans hs hr, a, congrArg Fin.val ha⟩

open Filter MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.GlobalSync
  MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree in
open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The proof of `largeGlobal_largeTeamDepthLowerG`: the hard tree `T(q)` of `hard_adversaryG` at
`D = depthOf f n`, `Δ = (n - 1)/D`, `κ = (n - 1) % D`, `k = ⌈D n^c⌉`, the time bridge
`lastLevel_visitedG` and `window_asymptotics`. -/
theorem largeTeamDepthLowerG_aux (c : ℝ) (hc : 1 ≤ c) :
    LargeTeamDepthLower model_large_global (treeMeasures axes_large_global (by decide)) 1 c := by
  intro f _ hf hlog
  obtain ⟨N1, hN1⟩ := depthOf_theta f hf
  refine ⟨depthOf f, 2, two_pos, N1, hN1, ?_⟩
  intro ε hε
  obtain ⟨N0, hN0⟩ := window_asymptotics f hf hlog c hc ε hε
  refine ⟨max N0 1, fun n hn alg _ => ?_⟩
  obtain ⟨hΔ2, hT⟩ := hN0 n (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hD : 1 ≤ depthOf f n := le_max_left _ _
  have hΔ : 1 ≤ (n - 1) / depthOf f n := le_trans one_le_two hΔ2
  have hsize : hN (depthOf f n) ((n - 1) / depthOf f n) ((n - 1) % depthOf f n) = n := by
    unfold hN
    have := Nat.div_add_mod (n - 1) (depthOf f n)
    omega
  have hkn : n ≤ ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ c := by
      have := Real.rpow_le_rpow_of_exponent_le hn1' hc
      rwa [Real.rpow_one] at this
    have hD' : (1 : ℝ) ≤ depthOf f n := by exact_mod_cast hD
    have h2 : (n : ℝ) ^ c ≤ (depthOf f n : ℝ) * (n : ℝ) ^ c :=
      le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hD'
    have h3 := Nat.le_ceil ((depthOf f n : ℝ) * (n : ℝ) ^ c)
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  have hk : 1 ≤ ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ := le_trans hn1 hkn
  obtain ⟨q, hq⟩ := hard_adversaryG parts_large_global alg.1 (depthOf f n)
    ((n - 1) / depthOf f n) ((n - 1) % depthOf f n) ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ hD hΔ2 hk
    (fun _ _ _ => rfl)
  refine ⟨hardInst (depthOf f n) ((n - 1) / depthOf f n) ((n - 1) % depthOf f n)
    ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ hD hΔ hk q, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · exact (composeU_admits axes_large_global familyGoal false parts_large_global alg _).2
      (hardInstG_ok _ _ _ _ hD hΔ hk q (hsize.symm ▸ hkn))
  · exact hardInst_isTree _ _ _ _ hD hΔ hk q
  · exact hsize
  · exact hardInst_depth _ _ _ _ hD hΔ hk q
  · by_cases hb : model_large_global.timeBounded alg (hardInst (depthOf f n)
      ((n - 1) / depthOf f n) ((n - 1) % depthOf f n) ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ hD hΔ hk q)
    · right
      obtain ⟨s, hs, i, hi⟩ := lastLevel_visitedG alg (depthOf f n) ((n - 1) / depthOf f n)
        ((n - 1) % depthOf f n) ⌈(depthOf f n : ℝ) * (n : ℝ) ^ c⌉₊ hD hΔ hk q hb
      have hlev := hq s i (le_of_eq hi.symm) (by
        rw [hi]
        have : (depthOf f n - 1) * ((n - 1) / depthOf f n) + (n - 1) / depthOf f n =
            depthOf f n * ((n - 1) / depthOf f n) := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega)
      have h1 := hT s hlev
      have h2 := (Nat.cast_le (α := ℝ)).mpr hs
      rw [one_div] at h1 ⊢
      linarith
    · left; exact hb

/-- [Dereniowski2015Fast] Thm 4.1 (i) p.47 at the variant's model and the family's tree measures,
for every real `c ≥ 1`, over the global view. -/
theorem largeGlobal_largeTeamDepthLowerG (c : ℝ) (hc : 1 ≤ c) :
    LargeTeamDepthLower model_large_global (treeMeasures axes_large_global (by decide)) 1 c := by
  exact largeTeamDepthLowerG_aux c hc

end MobilityMatters.Survey.CollaborativeExploration.LargeGlobalTreeLowerG
