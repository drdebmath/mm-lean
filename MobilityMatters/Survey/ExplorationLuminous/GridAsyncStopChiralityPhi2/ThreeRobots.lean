module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopChiralityPhi2

@[expose] public section

/-!
# exploration-luminous/grid_async_stop_chirality_phi2: Nagahama2022Grid Algorithm 8 (three robots, two colours) explores every grid and stops under fair SSYNC

Subtask of hub task 769 (row `obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_1` of the variant `grid_async_stop_chirality_phi2`).
Source: [Nagahama2022Grid] §4.3.3 (PDF p. 19), Algorithm 8: three robots, two colours, φ = 2, common chirality, ASYNC (hence fair SSYNC).  Statement fixed by the stub; only the proof is open.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopChiralityPhi2

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models

/-!
## Status (hub task 1115)

| source | Lean name | status |
|---|---|---|
| [Nagahama2022Grid] §4.3.3 (PDF p. 19, Algorithm 8): three robots, two colours, `φ = 2`, common chirality, terminating exploration of every grid (upper bound of row `obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_1`) | `threeRobotsTwoColours` | PROVED in the generated model (all grids `a, b ≥ 1`, GR4); the witness is not the paper's Algorithm 8 (see below) |
| the rule (lights only, local names, rotation frames; a decision list) | `TT.ruleF`, `TT.rule`, `TT.prog` | definitions |
| the rule on every view that occurs (21 views, each unit vector and bit) | `TT.ev_A_s0` … `TT.ev_C_q1`, `TT.ev_static` | PROVED |
| what each robot computes through any rotation frame; at most one robot enabled | `TT.robot`, `TT.out_en`, `TT.out_other` | PROVED |
| one round under any activated set; fairness activates the enabled robot | `TT.round`, `TT.progress` | PROVED |
| the sweep visits every node and ends in a configuration with no enabled robot (a side `≥ 3`) | `TT.tour` (frames `TT.F1`, `TT.F2`) | PROVED |
| the `2 × 2` grid (one move) | `TT.sq_tour` | PROVED |
| the grids with at most two nodes (no move; the lights settle) | `TT.goal_static` | PROVED |
| [Nagahama2022Grid] Algorithm 8 itself (its rules R1-R16 and Figs. 15-16) | — | NOT FORMALISED (not needed for the existential statement) |

**The witness is not the paper's Algorithm 8.**  The statement is an existence statement over the
model's algorithms; the Lean witness is our own sequential algorithm with the same resources
(three robots, two colours, `φ = 2`, common chirality, lights the only memory, designated start).
`A` (light `0`), `B` (light `β`, the direction bit) and `C` (light `1`) stand on three neighbouring
lines, `n` the unit from `A`'s line to `C`'s, and travel along `T = turn β n` (a left quarter turn of
`n` for `β = 0`, a right one for `β = 1`; the common chirality makes this well defined).  `A` steps
along `T`, then `B` (it sees `A` diagonally and `C` beside it), then `C` (it sees `B` diagonally).
At the wall `C` steps along `n`, `B` steps along `n` and flips its light, `A` steps along `n`: the
three robots sweep one new line per pass with the travel reversed.  When `C` is on the last line
and `A` is at the wall, no robot is enabled.  On the `2 × 2` grid the robots stand in an L and one
of them steps into the fourth node; on the grids with at most two nodes they stand still (a tower
of `B` and `C`).  The rule does not read the grid sides; the designated start does.  Its proof
does not depend on Algorithm 8, whose correctness the source argues by figures only.  A Python
simulation (every grid `1 ≤ a, b ≤ 12`, random activated sets and random rotation frames) was run
before the proof.

Deviations of the model used (audit #243, engine findings cited, not re-reported):
* GR-async: `scheduler = async` is fair SSYNC with atomic Look-Compute-Move rounds; the proof
  covers every fair round schedule and every choice of rotation frames per robot and round, not
  the paper's ASYNC with interleaved phases.
* GR3 (fixed, hub task #1513): the compute does not read the sides; the designated start
  (`TT.initPos`) depends on them.
* GR4: every grid with `a, b ≥ 1` is covered, wider than the source's `m ≥ 2, n ≥ 3`.
* G1: the goal is "every node visited and the configuration eventually constant"; the run ends in
  a configuration in which no robot is enabled (a fixed point of the abstract move), and on the
  grids with at most two nodes the lights become constant after each robot's first activation.
* Towers: they occur only on the grids with at most two nodes (`B` and `C` share a node, and on
  the `1 × 1` grid all three); elsewhere the robots never share a node and each robot reads its own
  light as the single colour on its node (GR-self does not arise).
-/

/-! ### The rule (lights only, local names, rotation frames) -/

open MobilityMatters.Assemble.GridEgo in
/-- A quarter turn: left for the bit `0`, right for the bit `1`. -/
def TT.turn (c : Fin 2) (u : ℤ × ℤ) : ℤ × ℤ := if c = 0 then qRot u else qRotInv u

/-- The four unit vectors, in a fixed order. -/
def TT.U : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- The unit vectors with a colour, in a fixed order. -/
def TT.UC : List ((ℤ × ℤ) × Fin 2) :=
  [((1, 0), 0), ((1, 0), 1), ((0, 1), 0), ((0, 1), 1), ((-1, 0), 0), ((-1, 0), 1),
   ((0, -1), 0), ((0, -1), 1)]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
/-- The rule on the colours of the view (`col`, local names) and its visible nodes (`vis`): a
decision list, searched in the fixed order of `TT.U` / `TT.UC`. -/
noncomputable def TT.ruleF (col : ℤ × ℤ → Multiset (Fin 2)) (vis : Set (ℤ × ℤ)) :
    Fin 2 × RobotAct (ℤ × ℤ) :=
  let o : Fin 2 := if col 0 = {1} then 1 else 0
  match TT.UC.find? (fun q => decide (o = 0 ∧ col q.1 = {q.2} ∧ col (q.1 + q.1) = {1})) with
  | some q => (0, if TT.turn q.2 q.1 ∈ vis then .step (TT.turn q.2 q.1) else .stay)
  | none =>
  match TT.UC.find? (fun q => decide (o = 1 ∧ col q.1 = {q.2} ∧ col (q.1 + q.1) = {0})) with
  | some q => (1, if TT.turn q.2 (-q.1) ∉ vis ∧ -q.1 ∈ vis then .step (-q.1) else .stay)
  | none =>
  match TT.UC.find? (fun q => decide (col q.1 = {1} ∧ col (TT.turn q.2 q.1 - q.1) = {0})) with
  | some q => (o, .step (TT.turn q.2 q.1))
  | none =>
  match TT.U.find? (fun m => decide (col (-m) = {0} ∧ col (m + m) = {1})) with
  | some m => (1 - o, .step m)
  | none =>
  match TT.U.find? (fun u => decide (col u = {1} ∧ col (u + qRot u) = {0})) with
  | some u => (o, .step (qRot u))
  | none =>
  if TT.U.any (fun u => decide (col u ≠ 0)) then (o, .stay) else
  match TT.UC.find? (fun q => decide (o = 1 ∧ col (TT.turn q.2 q.1 - q.1) = {q.2})) with
  | some q => (1, .step (TT.turn q.2 q.1))
  | none =>
  match TT.U.find? (fun u => decide (o = 0 ∧ col (u + u) ≠ 0)) with
  | some u => (0, .step u)
  | none => (o, .stay)

open MobilityMatters.Graphs in
/-- **The rule** (the light is the only memory; the rule does not read the grid sides). -/
noncomputable def TT.rule (v : HopView (ℤ × ℤ) (Fin 2)) : Fin 2 × RobotAct (ℤ × ℤ) :=
  TT.ruleF v.colours v.visible

/-- A view with two other robots: own colour `o`, colour `c1` at `G1`, `c2` at `G2`. -/
def TT.E2 (o : Fin 2) (G1 : ℤ × ℤ) (c1 : Fin 2) (G2 : ℤ × ℤ) (c2 : Fin 2) (δ : ℤ × ℤ) :
    Multiset (Fin 2) :=
  if δ = 0 then {o} else if δ = G1 then {c1} else if δ = G2 then {c2} else 0

/-- A view with one other robot. -/
def TT.E1 (o : Fin 2) (G1 : ℤ × ℤ) (c1 : Fin 2) (δ : ℤ × ℤ) : Multiset (Fin 2) :=
  if δ = 0 then {o} else if δ = G1 then {c1} else 0

open MobilityMatters.Assemble.GridEgo in
theorem TT.unit_cases {u : ℤ × ℤ} (h : mNorm u = 1) :
    u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) := by
  obtain ⟨x, y⟩ := u
  simp only [mNorm] at h
  simp only [Prod.mk.injEq]
  omega

/-! ### The rule on the views that occur (evaluated for each unit `N` and bit) -/

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TT.ev_A_s0 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 0 N β (N + N) 1) vis
      = (0, if TT.turn β N ∈ vis then .step (TT.turn β N) else .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_A_s1 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E1 0 (N - TT.turn β N) β) vis = (0, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E1]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_A_s2 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E1 0 N β) vis = (0, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E1]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_A_w2 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E1 0 (N + N) (1 - β)) vis = (0, .step N) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E1]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_A_q0 {N : ℤ × ℤ} (hN : mNorm N = 1) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 0 (-TT.turn 1 N) 1 (N - TT.turn 1 N) 1) vis = (0, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_A_q1 {N : ℤ × ℤ} (hN : mNorm N = 1) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 0 (-TT.turn 1 N) 1 N 1) vis = (0, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_B_s0 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 β (-N) 0 N 1) vis = (β, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_B_s1 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 β (TT.turn β N - N) 0 N 1) vis = (β, .step (TT.turn β N)) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_B_s2 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 β (-N) 0 (N - TT.turn β N) 1) vis = (β, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_B_w1 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 β (-N) 0 (N + N) 1) vis = (1 - β, .step N) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_B_w2 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 (1 - β) (-(N + N)) 0 N 1) vis = (1 - β, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_B_q0 {N : ℤ × ℤ} (hN : mNorm N = 1) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 1 (TT.turn 1 N) 0 N 1) vis = (1, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_B_q1 {N : ℤ × ℤ} (hN : mNorm N = 1) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 1 (TT.turn 1 N) 0 (N + TT.turn 1 N) 1) vis = (1, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TT.ev_C_s0 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 1 (-(N + N)) 0 (-N) β) vis
      = (1, if TT.turn β N ∉ vis ∧ N ∈ vis then .step N else .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_C_s1 {N : ℤ × ℤ} (hN : mNorm N = 1) (γ : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E1 1 (-N) γ) vis = (1, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases γ <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E1]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_C_s2 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E1 1 (TT.turn β N - N) β) vis = (1, .step (TT.turn β N)) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E1]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_C_w1 {N : ℤ × ℤ} (hN : mNorm N = 1) (β : Fin 2) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E1 1 (-(N + N)) β) vis = (1, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;> fin_cases β <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E1]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_C_q0 {N : ℤ × ℤ} (hN : mNorm N = 1) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 1 (TT.turn 1 N - N) 0 (-N) 1) vis = (1, .step (TT.turn 1 N)) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
theorem TT.ev_C_q1 {N : ℤ × ℤ} (hN : mNorm N = 1) (vis : Set (ℤ × ℤ)) :
    TT.ruleF (TT.E2 1 (-N) 0 (-N - TT.turn 1 N) 1) vis = (1, .stay) := by
  rcases TT.unit_cases hN with rfl | rfl | rfl | rfl <;>
    simp [TT.ruleF, TT.UC, TT.U, List.find?, TT.turn, qRot, qRotInv, TT.E2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
/-- The rule on the views of the grids with at most two nodes (all robots within one hop, a
tower of `B` and `C`, `A` showing `0`): the robot stays and shows `0`. -/
theorem TT.ev_static (col : ℤ × ℤ → Multiset (Fin 2)) (vis : Set (ℤ × ℤ))
    (h1 : ∀ δ, col δ ≠ {1}) (h2 : ∀ u : ℤ × ℤ, mNorm u = 1 → col (u + u) = 0) :
    TT.ruleF col vis = (0, .stay) := by
  have e1 := h2 (1, 0) rfl; have e2 := h2 (0, 1) rfl
  have e3 := h2 (-1, 0) rfl; have e4 := h2 (0, -1) rfl
  simp only [Prod.mk_add_mk] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  simp [TT.ruleF, TT.UC, TT.U, List.find?, h1, e1, e2, e3, e4]

/-! ### The egocentric view of three robots -/

theorem TT.fin3_map {α : Type*} (P : Fin 3 → Prop) [DecidablePred P] (g : Fin 3 → α) :
    (Finset.univ.filter P).val.map g =
      (if P 0 then {g 0} else 0) + (if P 1 then {g 1} else 0) + (if P 2 then {g 2} else 0) := by
  have : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := rfl
  rw [Finset.filter_val, this]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;>
    simp [h0, h1, h2, Multiset.filter_singleton]

open MobilityMatters.Assemble.GridEgo in
theorem TT.view_cols {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2)
    (i : Fin 3) (δ : ℤ × ℤ) :
    (egoView a b 2 adv cfg i).colours δ =
      (if mNorm (gAx (cfg 0).1 - gAx (cfg i).1) ≤ 2 ∧
          (adv i).fwd (gAx (cfg 0).1 - gAx (cfg i).1) = δ then {(cfg 0).2} else 0) +
      (if mNorm (gAx (cfg 1).1 - gAx (cfg i).1) ≤ 2 ∧
          (adv i).fwd (gAx (cfg 1).1 - gAx (cfg i).1) = δ then {(cfg 1).2} else 0) +
      (if mNorm (gAx (cfg 2).1 - gAx (cfg i).1) ≤ 2 ∧
          (adv i).fwd (gAx (cfg 2).1 - gAx (cfg i).1) = δ then {(cfg 2).2} else 0) :=
  TT.fin3_map _ _

open MobilityMatters.Assemble.GridEgo in
theorem TT.selfT (c : Fin 2) (δ : ℤ × ℤ) :
    (if mNorm (0 : ℤ × ℤ) ≤ 2 ∧ (0 : ℤ × ℤ) = δ then ({c} : Multiset (Fin 2)) else 0) =
      if δ = 0 then {c} else 0 := by
  by_cases h : δ = 0
  · subst h; simp [mNorm]
  · have h' : ¬ (mNorm (0 : ℤ × ℤ) ≤ 2 ∧ (0 : ℤ × ℤ) = δ) := fun h' => h h'.2.symm
    rw [ite_eq_right_iff.mpr (fun h2 => absurd h2 h'), ite_eq_right_iff.mpr (fun h2 => absurd h2 h)]

open MobilityMatters.Assemble.GridEgo in
theorem TT.view0 {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2)
    {g1 g2 : ℤ × ℤ} {o c1 c2 : Fin 2}
    (hg1 : gAx (cfg 1).1 - gAx (cfg 0).1 = g1) (hg2 : gAx (cfg 2).1 - gAx (cfg 0).1 = g2)
    (h0 : (cfg 0).2 = o) (h1 : (cfg 1).2 = c1) (h2 : (cfg 2).2 = c2) (δ : ℤ × ℤ) :
    (egoView a b 2 adv cfg 0).colours δ = (if δ = 0 then {o} else 0) +
      (if mNorm g1 ≤ 2 ∧ (adv 0).fwd g1 = δ then {c1} else 0) +
      (if mNorm g2 ≤ 2 ∧ (adv 0).fwd g2 = δ then {c2} else 0) := by
  rw [TT.view_cols, hg1, hg2, sub_self, GFrame.fwd_zero, h0, h1, h2, TT.selfT]

open MobilityMatters.Assemble.GridEgo in
theorem TT.view1 {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2)
    {g1 g2 : ℤ × ℤ} {o c1 c2 : Fin 2}
    (hg1 : gAx (cfg 0).1 - gAx (cfg 1).1 = g1) (hg2 : gAx (cfg 2).1 - gAx (cfg 1).1 = g2)
    (h0 : (cfg 1).2 = o) (h1 : (cfg 0).2 = c1) (h2 : (cfg 2).2 = c2) (δ : ℤ × ℤ) :
    (egoView a b 2 adv cfg 1).colours δ = (if δ = 0 then {o} else 0) +
      (if mNorm g1 ≤ 2 ∧ (adv 1).fwd g1 = δ then {c1} else 0) +
      (if mNorm g2 ≤ 2 ∧ (adv 1).fwd g2 = δ then {c2} else 0) := by
  rw [TT.view_cols, hg1, hg2, sub_self, GFrame.fwd_zero, h0, h1, h2, TT.selfT]
  abel

open MobilityMatters.Assemble.GridEgo in
theorem TT.view2 {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2)
    {g1 g2 : ℤ × ℤ} {o c1 c2 : Fin 2}
    (hg1 : gAx (cfg 0).1 - gAx (cfg 2).1 = g1) (hg2 : gAx (cfg 1).1 - gAx (cfg 2).1 = g2)
    (h0 : (cfg 2).2 = o) (h1 : (cfg 0).2 = c1) (h2 : (cfg 1).2 = c2) (δ : ℤ × ℤ) :
    (egoView a b 2 adv cfg 2).colours δ = (if δ = 0 then {o} else 0) +
      (if mNorm g1 ≤ 2 ∧ (adv 2).fwd g1 = δ then {c1} else 0) +
      (if mNorm g2 ≤ 2 ∧ (adv 2).fwd g2 = δ then {c2} else 0) := by
  rw [TT.view_cols, hg1, hg2, sub_self, GFrame.fwd_zero, h0, h1, h2, TT.selfT]
  abel

open MobilityMatters.Assemble.GridEgo in
theorem TT.E2_of {f : GFrame} {o c1 c2 : Fin 2} {g1 g2 G1 G2 : ℤ × ℤ}
    (hm1 : mNorm g1 ≤ 2) (hm2 : mNorm g2 ≤ 2) (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (h12 : g1 ≠ g2)
    (hG1 : f.fwd g1 = G1) (hG2 : f.fwd g2 = G2) (δ : ℤ × ℤ) :
    (if δ = 0 then ({o} : Multiset (Fin 2)) else 0) +
      (if mNorm g1 ≤ 2 ∧ f.fwd g1 = δ then {c1} else 0) +
      (if mNorm g2 ≤ 2 ∧ f.fwd g2 = δ then {c2} else 0) = TT.E2 o G1 c1 G2 c2 δ := by
  subst hG1 hG2
  have F1 : f.fwd g1 ≠ 0 := fun h => h1 (GFrame.fwd_injective _ (h.trans (GFrame.fwd_zero _).symm))
  have F2 : f.fwd g2 ≠ 0 := fun h => h2 (GFrame.fwd_injective _ (h.trans (GFrame.fwd_zero _).symm))
  have F12 : f.fwd g1 ≠ f.fwd g2 := fun h => h12 (GFrame.fwd_injective _ h)
  unfold TT.E2
  rcases eq_or_ne δ 0 with rfl | h0
  · simp [F1, F2]
  · rcases eq_or_ne δ (f.fwd g1) with rfl | h1'
    · simp [hm1, F1, Ne.symm F12]
    · rcases eq_or_ne δ (f.fwd g2) with rfl | h2'
      · simp [hm2, F2, F12, h1']
      · simp [h0, h1', h2', Ne.symm h1', Ne.symm h2']

open MobilityMatters.Assemble.GridEgo in
theorem TT.E1_of {f : GFrame} {o c1 c2 : Fin 2} {g1 g2 G1 : ℤ × ℤ}
    (hm1 : mNorm g1 ≤ 2) (hm2 : ¬ mNorm g2 ≤ 2) (h1 : g1 ≠ 0) (hG1 : f.fwd g1 = G1)
    (δ : ℤ × ℤ) :
    (if δ = 0 then ({o} : Multiset (Fin 2)) else 0) +
      (if mNorm g1 ≤ 2 ∧ f.fwd g1 = δ then {c1} else 0) +
      (if mNorm g2 ≤ 2 ∧ f.fwd g2 = δ then {c2} else 0) = TT.E1 o G1 c1 δ := by
  subst hG1
  have F1 : f.fwd g1 ≠ 0 := fun h => h1 (GFrame.fwd_injective _ (h.trans (GFrame.fwd_zero _).symm))
  unfold TT.E1
  rcases eq_or_ne δ 0 with rfl | h0
  · simp [F1, hm2]
  · rcases eq_or_ne δ (f.fwd g1) with rfl | h1'
    · simp [hm1, hm2, F1]
    · simp [h0, h1', Ne.symm h1', hm2]

open MobilityMatters.Assemble.GridEgo in
theorem TT.E1_of' {f : GFrame} {o c1 c2 : Fin 2} {g1 g2 G2 : ℤ × ℤ}
    (hm1 : ¬ mNorm g1 ≤ 2) (hm2 : mNorm g2 ≤ 2) (h2 : g2 ≠ 0) (hG2 : f.fwd g2 = G2)
    (δ : ℤ × ℤ) :
    (if δ = 0 then ({o} : Multiset (Fin 2)) else 0) +
      (if mNorm g1 ≤ 2 ∧ f.fwd g1 = δ then {c1} else 0) +
      (if mNorm g2 ≤ 2 ∧ f.fwd g2 = δ then {c2} else 0) = TT.E1 o G2 c2 δ := by
  subst hG2
  have F2 : f.fwd g2 ≠ 0 := fun h => h2 (GFrame.fwd_injective _ (h.trans (GFrame.fwd_zero _).symm))
  unfold TT.E1
  rcases eq_or_ne δ 0 with rfl | h0
  · simp [F2, hm1]
  · rcases eq_or_ne δ (f.fwd g2) with rfl | h2'
    · simp [hm1, hm2, F2]
    · simp [h0, h2', Ne.symm h2', hm1]

/-- The node at axial coordinates inside the grid. -/
def TT.InG (a b : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < a ∧ 0 ≤ z.2 ∧ z.2 < b

/-- The node with given axial coordinates. -/
def TT.nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : TT.InG a b z) : Fin a × Fin b :=
  (⟨z.1.toNat, by unfold TT.InG at h; omega⟩, ⟨z.2.toNat, by unfold TT.InG at h; omega⟩)

open MobilityMatters.Assemble.GridEgo in
theorem TT.gAx_nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : TT.InG a b z) : gAx (TT.nodeAt z h) = z := by
  obtain ⟨x, y⟩ := z
  unfold TT.InG at h
  simp only [gAx, TT.nodeAt, Prod.mk.injEq]
  constructor <;> simp <;> omega

open MobilityMatters.Assemble.GridEgo in
theorem TT.InG_gAx {a b : ℕ} (w : Fin a × Fin b) : TT.InG a b (gAx w) := by
  have h1 := w.1.isLt; have h2 := w.2.isLt
  simp only [gAx, TT.InG]; omega

open MobilityMatters.Assemble.GridEgo in
theorem TT.vis {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2)
    (i : Fin 3) (s : ℤ × ℤ) (hs : mNorm s ≤ 2) :
    (adv i).fwd s ∈ (egoView a b 2 adv cfg i).visible ↔ TT.InG a b (gAx (cfg i).1 + s) := by
  constructor
  · rintro ⟨w, -, hw⟩
    have h := GFrame.fwd_injective _ hw
    rw [show gAx (cfg i).1 + s = gAx w by rw [← h]; abel]
    exact TT.InG_gAx w
  · intro h
    refine ⟨TT.nodeAt _ h, ?_, ?_⟩ <;> rw [TT.gAx_nodeAt, add_sub_cancel_left]
    exact hs

open MobilityMatters.Assemble.GridEgo MobilityMatters.Graphs in
theorem TT.move_step {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2)
    (i : Fin 3) (d : ℤ × ℤ) (hd : mNorm d = 1) (hin : TT.InG a b (gAx (cfg i).1 + d)) :
    gAx ((egoSystem a b 2 (Fin 2) 3).move adv cfg i (.step ((adv i).fwd d))) =
      gAx (cfg i).1 + d := by
  have hw0 : gAx (TT.nodeAt _ hin) - gAx (cfg i).1 = d := by
    rw [TT.gAx_nodeAt, add_sub_cancel_left]
  have hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (cfg i).1) = 1 ∧
      (adv i).fwd (gAx w - gAx (cfg i).1) = (adv i).fwd d :=
    ⟨_, by rw [hw0]; exact hd, by rw [hw0]⟩
  show gAx (dite _ _ _) = _
  rw [dite_eq_left hex]
  have hs := (Classical.choose_spec hex).2
  have h' : gAx (Classical.choose hex) - gAx (cfg i).1 = d := GFrame.fwd_injective _ hs
  exact sub_eq_iff_eq_add'.mp h'

open MobilityMatters.Assemble.GridEgo in
theorem TT.fwd_turn {f : GFrame} (hf : f.Oriented) (c : Fin 2) (u : ℤ × ℤ) :
    f.fwd (TT.turn c u) = TT.turn c (f.fwd u) := by
  have hm : f.mirror = false := hf
  have hinv : ∀ k : ℕ, ∀ v, qRot^[k] (qRotInv v) = qRotInv (qRot^[k] v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', ih, GFrame.qRot_qRotInv, Function.iterate_succ_apply',
        GFrame.qRotInv_qRot]
  simp only [GFrame.fwd, hm, Bool.false_eq_true, ↓reduceIte, TT.turn]
  split_ifs
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  · exact hinv _ _

/-! ### The abstract configurations

`A` (robot `0`, light `0`), `B` (robot `1`, light the bit `β`), `C` (robot `2`, light `1`) stand
on three neighbouring lines, `n` the unit from `A`'s line to `C`'s, `T = turn β n` the direction of
travel.  `s0`: `A, B, C` at `p, p+n, p+2n`; `A` steps along `T` (`s1`), then `B` (`s2`), then `C`
(`s0`).  At the wall: `C` steps along `n` (`w1`), `B` steps along `n` and flips its light (`w2`),
`A` steps along `n` (`s0`, one line further, travel reversed).  `q0`, `q1`: the `2 × 2` grid. -/

/-- The phases. -/
inductive TT.Ph
  | s0 | s1 | s2 | w1 | w2 | q0 | q1

/-- An abstract configuration. -/
structure TT.St where
  p : ℤ × ℤ
  n : ℤ × ℤ
  β : Fin 2
  ph : TT.Ph

/-- The node of `A`. -/
def TT.posA : TT.St → ℤ × ℤ
  | ⟨p, _, _, .s0⟩ => p
  | ⟨p, _, _, .s1⟩ => p
  | ⟨p, _, _, .s2⟩ => p
  | ⟨p, _, _, .w1⟩ => p
  | ⟨p, _, _, .w2⟩ => p
  | ⟨p, n, β, .q0⟩ => p + TT.turn β n
  | ⟨p, n, β, .q1⟩ => p + TT.turn β n

/-- The node of `B`. -/
def TT.posB : TT.St → ℤ × ℤ
  | ⟨p, n, _, .s0⟩ => p + n
  | ⟨p, n, β, .s1⟩ => p + n - TT.turn β n
  | ⟨p, n, _, .s2⟩ => p + n
  | ⟨p, n, _, .w1⟩ => p + n
  | ⟨p, n, _, .w2⟩ => p + n + n
  | ⟨p, _, _, .q0⟩ => p
  | ⟨p, _, _, .q1⟩ => p

/-- The node of `C`. -/
def TT.posC : TT.St → ℤ × ℤ
  | ⟨p, n, _, .s0⟩ => p + n + n
  | ⟨p, n, β, .s1⟩ => p + n + n - TT.turn β n
  | ⟨p, n, β, .s2⟩ => p + n + n - TT.turn β n
  | ⟨p, n, _, .w1⟩ => p + n + n + n
  | ⟨p, n, _, .w2⟩ => p + n + n + n
  | ⟨p, n, _, .q0⟩ => p + n
  | ⟨p, n, β, .q1⟩ => p + n + TT.turn β n

/-- The light of `B`. -/
def TT.colB : TT.St → Fin 2
  | ⟨_, _, β, .w2⟩ => 1 - β
  | ⟨_, _, β, .s0⟩ => β
  | ⟨_, _, β, .s1⟩ => β
  | ⟨_, _, β, .s2⟩ => β
  | ⟨_, _, β, .w1⟩ => β
  | ⟨_, _, β, .q0⟩ => β
  | ⟨_, _, β, .q1⟩ => β

/-- The node of robot `i`. -/
def TT.posX (s : TT.St) (i : Fin 3) : ℤ × ℤ :=
  if i = 0 then TT.posA s else if i = 1 then TT.posB s else TT.posC s

/-- The light of robot `i`. -/
def TT.colX (s : TT.St) (i : Fin 3) : Fin 2 :=
  if i = 0 then 0 else if i = 1 then TT.colB s else 1

open Classical in
/-- The enabled robot. -/
noncomputable def TT.en (a b : ℕ) : TT.St → Fin 3
  | ⟨p, n, β, .s0⟩ => if TT.InG a b (p + TT.turn β n) then 0 else 2
  | ⟨_, _, _, .s1⟩ => 1
  | ⟨_, _, _, .s2⟩ => 2
  | ⟨_, _, _, .w1⟩ => 1
  | ⟨_, _, _, .w2⟩ => 0
  | ⟨_, _, _, .q0⟩ => 2
  | ⟨_, _, _, .q1⟩ => 0

open Classical in
/-- The abstract move (a terminal configuration is a fixed point). -/
noncomputable def TT.nxt (a b : ℕ) : TT.St → TT.St
  | ⟨p, n, β, .s0⟩ => if TT.InG a b (p + TT.turn β n) then ⟨p + TT.turn β n, n, β, .s1⟩
      else if TT.InG a b (p + n + n + n) then ⟨p, n, β, .w1⟩ else ⟨p, n, β, .s0⟩
  | ⟨p, n, β, .s1⟩ => ⟨p, n, β, .s2⟩
  | ⟨p, n, β, .s2⟩ => ⟨p, n, β, .s0⟩
  | ⟨p, n, β, .w1⟩ => ⟨p, n, β, .w2⟩
  | ⟨p, n, β, .w2⟩ => ⟨p + n, n, 1 - β, .s0⟩
  | ⟨p, n, β, .q0⟩ => ⟨p, n, β, .q1⟩
  | ⟨p, n, β, .q1⟩ => ⟨p, n, β, .q1⟩

open Classical in
/-- The output of `A` in global terms: new light and global displacement. -/
noncomputable def TT.outA (a b : ℕ) : TT.St → Fin 2 × Option (ℤ × ℤ)
  | ⟨p, n, β, .s0⟩ => (0, if TT.InG a b (p + TT.turn β n) then some (TT.turn β n) else none)
  | ⟨_, n, _, .w2⟩ => (0, some n)
  | ⟨_, _, _, .s1⟩ => (0, none)
  | ⟨_, _, _, .s2⟩ => (0, none)
  | ⟨_, _, _, .w1⟩ => (0, none)
  | ⟨_, _, _, .q0⟩ => (0, none)
  | ⟨_, _, _, .q1⟩ => (0, none)

/-- The output of `B`. -/
def TT.outB : TT.St → Fin 2 × Option (ℤ × ℤ)
  | ⟨_, n, β, .s1⟩ => (β, some (TT.turn β n))
  | ⟨_, n, β, .w1⟩ => (1 - β, some n)
  | ⟨_, _, β, .w2⟩ => (1 - β, none)
  | ⟨_, _, β, .s0⟩ => (β, none)
  | ⟨_, _, β, .s2⟩ => (β, none)
  | ⟨_, _, β, .q0⟩ => (β, none)
  | ⟨_, _, β, .q1⟩ => (β, none)

open Classical in
/-- The output of `C`. -/
noncomputable def TT.outC (a b : ℕ) : TT.St → Fin 2 × Option (ℤ × ℤ)
  | ⟨p, n, β, .s0⟩ => (1, if ¬ TT.InG a b (p + n + n + TT.turn β n) ∧ TT.InG a b (p + n + n + n)
      then some n else none)
  | ⟨_, n, β, .s2⟩ => (1, some (TT.turn β n))
  | ⟨_, n, β, .q0⟩ => (1, some (TT.turn β n))
  | ⟨_, _, _, .s1⟩ => (1, none)
  | ⟨_, _, _, .w1⟩ => (1, none)
  | ⟨_, _, _, .w2⟩ => (1, none)
  | ⟨_, _, _, .q1⟩ => (1, none)

/-- The output of robot `i`. -/
noncomputable def TT.out (a b : ℕ) (s : TT.St) (i : Fin 3) : Fin 2 × Option (ℤ × ℤ) :=
  if i = 0 then TT.outA a b s else if i = 1 then TT.outB s else TT.outC a b s

/-- The invariant of the reachable configurations. -/
def TT.Inv (a b : ℕ) (s : TT.St) : Prop :=
  (s.n = (1, 0) ∨ s.n = (0, 1)) ∧ (∀ j, TT.InG a b (TT.posX s j)) ∧
    ((s.ph = .q0 ∨ s.ph = .q1) → s.β = 1) ∧ (s.ph = .q0 → TT.InG a b (s.p + s.n + TT.turn s.β s.n))

theorem TT.fin3 (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

theorem TT.inv_of {a b : ℕ} {s : TT.St} (hn : s.n = (1, 0) ∨ s.n = (0, 1))
    (hA : TT.InG a b (TT.posA s)) (hB : TT.InG a b (TT.posB s)) (hC : TT.InG a b (TT.posC s))
    (hq : (s.ph = .q0 ∨ s.ph = .q1) → s.β = 1)
    (hq0 : s.ph = .q0 → TT.InG a b (s.p + s.n + TT.turn s.β s.n)) : TT.Inv a b s :=
  ⟨hn, fun j => by rcases TT.fin3 j with rfl | rfl | rfl <;> simpa [TT.posX], hq, hq0⟩

theorem TT.inv_A {a b : ℕ} {s : TT.St} (h : TT.Inv a b s) : TT.InG a b (TT.posA s) := by
  simpa [TT.posX] using h.2.1 0
theorem TT.inv_B {a b : ℕ} {s : TT.St} (h : TT.Inv a b s) : TT.InG a b (TT.posB s) := by
  simpa [TT.posX] using h.2.1 1
theorem TT.inv_C {a b : ℕ} {s : TT.St} (h : TT.Inv a b s) : TT.InG a b (TT.posC s) := by
  simpa [TT.posX] using h.2.1 2

open MobilityMatters.Assemble.GridEgo in
/-- Rectangle facts. -/
theorem TT.geo {a b : ℕ} {p n : ℤ × ℤ} (β : Fin 2) (hn : n = (1, 0) ∨ n = (0, 1)) :
    (TT.InG a b p → TT.InG a b (p + n - TT.turn β n) → TT.InG a b (p + n)) ∧
    (TT.InG a b p → TT.InG a b (p + n + n - TT.turn β n) → TT.InG a b (p + n + n)) ∧
    (TT.InG a b (p + n) → TT.InG a b (p + n + n + n) → TT.InG a b (p + n + n)) ∧
    (TT.InG a b p → TT.InG a b (p + n + n) → TT.InG a b (p + n)) ∧
    (TT.InG a b p → TT.InG a b (p + n + n) →
      (TT.InG a b (p + TT.turn β n) ↔ TT.InG a b (p + n + n + TT.turn β n))) := by
  obtain ⟨x, y⟩ := p
  rcases hn with rfl | rfl <;> fin_cases β <;>
    simp [TT.turn, qRot, qRotInv, TT.InG] <;> omega

open MobilityMatters.Assemble.GridEgo in
theorem TT.unit_n {s : TT.St} {a b : ℕ} (h : TT.Inv a b s) : mNorm s.n = 1 := by
  rcases h.1 with h | h <;> rw [h] <;> rfl

open MobilityMatters.Assemble.GridEgo in
theorem TT.mNorm_turn {u : ℤ × ℤ} (hu : mNorm u = 1) (c : Fin 2) : mNorm (TT.turn c u) = 1 := by
  rcases TT.unit_cases hu with rfl | rfl | rfl | rfl <;>
    by_cases hc : c = 0 <;> simp [TT.turn, hc, qRot, qRotInv, mNorm]

/-- Facts about the global offsets, checked on the two axes and both bits. -/
theorem TT.gf {n : ℤ × ℤ} (hn : n = (1, 0) ∨ n = (0, 1)) (β : Fin 2)
    (P : ℤ × ℤ → ℤ × ℤ → Prop)
    (h : ∀ β : Fin 2, P (1, 0) (TT.turn β (1, 0)) ∧ P (0, 1) (TT.turn β (0, 1))) :
    P n (TT.turn β n) := by
  rcases hn with rfl | rfl
  · exact (h β).1
  · exact (h β).2

theorem TT.posX0 (s : TT.St) : TT.posX s 0 = TT.posA s := rfl
theorem TT.posX1 (s : TT.St) : TT.posX s 1 = TT.posB s := rfl
theorem TT.posX2 (s : TT.St) : TT.posX s 2 = TT.posC s := rfl
theorem TT.colX0 (s : TT.St) : TT.colX s 0 = 0 := rfl
theorem TT.colX1 (s : TT.St) : TT.colX s 1 = TT.colB s := rfl
theorem TT.colX2 (s : TT.St) : TT.colX s 2 = 1 := rfl
theorem TT.out0 {a b : ℕ} (s : TT.St) : TT.out a b s 0 = TT.outA a b s := rfl
theorem TT.out1 {a b : ℕ} (s : TT.St) : TT.out a b s 1 = TT.outB s := rfl
theorem TT.out2 {a b : ℕ} (s : TT.St) : TT.out a b s 2 = TT.outC a b s := rfl

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
/-- The action in a frame. -/
def TT.actOf (f : GFrame) : Option (ℤ × ℤ) → RobotAct (ℤ × ℤ)
  | none => .stay
  | some d => .step (f.fwd d)

open MobilityMatters.Assemble.GridEgo in
/-- **The bridge**: what each robot computes, through any rotation frame. -/
theorem TT.robot {a b : ℕ} {s : TT.St} (hinv : TT.Inv a b s) (adv : Fin 3 → GFrame)
    (cfg : Fin 3 → (Fin a × Fin b) × Fin 2) (hpos : ∀ j, gAx (cfg j).1 = TT.posX s j)
    (hcol : ∀ j, (cfg j).2 = TT.colX s j) (i : Fin 3) (hor : (adv i).Oriented) :
    TT.rule (egoView a b 2 adv cfg i) =
      ((TT.out a b s i).1, TT.actOf (adv i) (TT.out a b s i).2) := by
  obtain ⟨p, n, β, ph⟩ := s
  have hn : n = (1, 0) ∨ n = (0, 1) := hinv.1
  have hq : (ph = .q0 ∨ ph = .q1) → β = 1 := hinv.2.2.1
  have hN : mNorm ((adv i).fwd n) = 1 := by
    rw [GFrame.mNorm_fwd]; rcases hn with rfl | rfl <;> rfl
  have hn2 : mNorm n ≤ 2 := by rcases hn with rfl | rfl <;> decide
  have hT2 : ∀ c : Fin 2, mNorm (TT.turn c n) ≤ 2 := fun c => by
    rw [TT.mNorm_turn (by rcases hn with rfl | rfl <;> rfl)]; omega
  have hvis : ∀ d, mNorm d ≤ 2 → ((adv i).fwd d ∈ (egoView a b 2 adv cfg i).visible ↔
      TT.InG a b (TT.posX ⟨p, n, β, ph⟩ i + d)) := fun d hd => by
    rw [TT.vis adv cfg i d hd, hpos]
  have hM : ∀ c : Fin 2, (adv i).fwd (TT.turn c n) = TT.turn c ((adv i).fwd n) :=
    fun c => TT.fwd_turn hor c n
  rcases TT.fin3 i with rfl | rfl | rfl <;> cases ph
  -- robot A
  · -- s0
    have hE : (egoView a b 2 adv cfg 0).colours =
        TT.E2 0 ((adv 0).fwd n) β ((adv 0).fwd n + (adv 0).fwd n) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn β
        (fun n _ => mNorm n ≤ 2 ∧ mNorm (n + n) ≤ 2 ∧ n ≠ 0 ∧ n + n ≠ 0 ∧ n ≠ n + n)
        (by intro β; fin_cases β <;> simp [mNorm])
      funext δ
      rw [TT.view0 adv cfg (g1 := n) (g2 := n + n) (o := 0) (c1 := β) (c2 := 1)
        (by rw [hpos, hpos, TT.posX1, TT.posX0]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX0]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 rfl (by simp only [GFrame.fwd_add]) δ
    rw [TT.rule, hE, TT.ev_A_s0 hN, ← hM, hvis _ (hT2 β), TT.out0, TT.posX0]
    by_cases h : TT.InG a b (p + TT.turn β n) <;> simp [h, TT.outA, TT.posA, TT.actOf]
  · -- s1
    have hE : (egoView a b 2 adv cfg 0).colours =
        TT.E1 0 ((adv 0).fwd n - TT.turn β ((adv 0).fwd n)) β := by
      obtain ⟨m1, m2, z1⟩ := TT.gf hn β
        (fun n T => mNorm (n - T) ≤ 2 ∧ ¬ mNorm (n + n - T) ≤ 2 ∧ n - T ≠ 0)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view0 adv cfg (g1 := n - TT.turn β n) (g2 := n + n - TT.turn β n) (o := 0)
        (c1 := β) (c2 := 1)
        (by rw [hpos, hpos, TT.posX1, TT.posX0]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX0]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E1_of m1 m2 z1 (by simp only [GFrame.fwd_sub, hM]) δ
    rw [TT.rule, hE, TT.ev_A_s1 hN]
    simp [TT.out0, TT.outA, TT.actOf]
  · -- s2
    have hE : (egoView a b 2 adv cfg 0).colours = TT.E1 0 ((adv 0).fwd n) β := by
      obtain ⟨m1, m2, z1⟩ := TT.gf hn β
        (fun n T => mNorm n ≤ 2 ∧ ¬ mNorm (n + n - T) ≤ 2 ∧ n ≠ 0)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view0 adv cfg (g1 := n) (g2 := n + n - TT.turn β n) (o := 0) (c1 := β) (c2 := 1)
        (by rw [hpos, hpos, TT.posX1, TT.posX0]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX0]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E1_of m1 m2 z1 rfl δ
    rw [TT.rule, hE, TT.ev_A_s2 hN]
    simp [TT.out0, TT.outA, TT.actOf]
  · -- w1
    have hE : (egoView a b 2 adv cfg 0).colours = TT.E1 0 ((adv 0).fwd n) β := by
      obtain ⟨m1, m2, z1⟩ := TT.gf hn β
        (fun n _ => mNorm n ≤ 2 ∧ ¬ mNorm (n + n + n) ≤ 2 ∧ n ≠ 0)
        (by intro β; fin_cases β <;> simp [mNorm])
      funext δ
      rw [TT.view0 adv cfg (g1 := n) (g2 := n + n + n) (o := 0) (c1 := β) (c2 := 1)
        (by rw [hpos, hpos, TT.posX1, TT.posX0]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX0]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E1_of m1 m2 z1 rfl δ
    rw [TT.rule, hE, TT.ev_A_s2 hN]
    simp [TT.out0, TT.outA, TT.actOf]
  · -- w2
    have hE : (egoView a b 2 adv cfg 0).colours =
        TT.E1 0 ((adv 0).fwd n + (adv 0).fwd n) (1 - β) := by
      obtain ⟨m1, m2, z1⟩ := TT.gf hn β
        (fun n _ => mNorm (n + n) ≤ 2 ∧ ¬ mNorm (n + n + n) ≤ 2 ∧ n + n ≠ 0)
        (by intro β; fin_cases β <;> simp [mNorm])
      funext δ
      rw [TT.view0 adv cfg (g1 := n + n) (g2 := n + n + n) (o := 0) (c1 := 1 - β) (c2 := 1)
        (by rw [hpos, hpos, TT.posX1, TT.posX0]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX0]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E1_of m1 m2 z1 (by simp only [GFrame.fwd_add]) δ
    rw [TT.rule, hE, TT.ev_A_w2 hN]
    simp [TT.out0, TT.outA, TT.actOf]
  · -- q0
    obtain rfl : β = 1 := hq (Or.inl rfl)
    have hE : (egoView a b 2 adv cfg 0).colours =
        TT.E2 0 (-TT.turn 1 ((adv 0).fwd n)) 1 ((adv 0).fwd n - TT.turn 1 ((adv 0).fwd n)) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn 1
        (fun n T => mNorm (-T) ≤ 2 ∧ mNorm (n - T) ≤ 2 ∧ -T ≠ 0 ∧ n - T ≠ 0 ∧ -T ≠ n - T)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view0 adv cfg (g1 := -TT.turn 1 n) (g2 := n - TT.turn 1 n) (o := 0) (c1 := 1)
        (c2 := 1)
        (by rw [hpos, hpos, TT.posX1, TT.posX0]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX0]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_neg, hM])
        (by simp only [GFrame.fwd_sub, hM]) δ
    rw [TT.rule, hE, TT.ev_A_q0 hN]
    simp [TT.out0, TT.outA, TT.actOf]
  · -- q1
    obtain rfl : β = 1 := hq (Or.inr rfl)
    have hE : (egoView a b 2 adv cfg 0).colours =
        TT.E2 0 (-TT.turn 1 ((adv 0).fwd n)) 1 ((adv 0).fwd n) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn 1
        (fun n T => mNorm (-T) ≤ 2 ∧ mNorm n ≤ 2 ∧ -T ≠ 0 ∧ n ≠ 0 ∧ -T ≠ n)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view0 adv cfg (g1 := -TT.turn 1 n) (g2 := n) (o := 0) (c1 := 1) (c2 := 1)
        (by rw [hpos, hpos, TT.posX1, TT.posX0]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX0]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_neg, hM]) rfl δ
    rw [TT.rule, hE, TT.ev_A_q1 hN]
    simp [TT.out0, TT.outA, TT.actOf]
  -- robot B
  · -- s0
    have hE : (egoView a b 2 adv cfg 1).colours = TT.E2 β (-(adv 1).fwd n) 0 ((adv 1).fwd n) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn β
        (fun n _ => mNorm (-n) ≤ 2 ∧ mNorm n ≤ 2 ∧ -n ≠ 0 ∧ n ≠ 0 ∧ -n ≠ n)
        (by intro β; fin_cases β <;> simp [mNorm])
      funext δ
      rw [TT.view1 adv cfg (g1 := -n) (g2 := n) (o := β) (c1 := 0) (c2 := 1)
        (by rw [hpos, hpos, TT.posX0, TT.posX1]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX1]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_neg]) rfl δ
    rw [TT.rule, hE, TT.ev_B_s0 hN]
    simp [TT.out1, TT.outB, TT.actOf]
  · -- s1
    have hE : (egoView a b 2 adv cfg 1).colours =
        TT.E2 β (TT.turn β ((adv 1).fwd n) - (adv 1).fwd n) 0 ((adv 1).fwd n) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn β
        (fun n T => mNorm (T - n) ≤ 2 ∧ mNorm n ≤ 2 ∧ T - n ≠ 0 ∧ n ≠ 0 ∧ T - n ≠ n)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view1 adv cfg (g1 := TT.turn β n - n) (g2 := n) (o := β) (c1 := 0) (c2 := 1)
        (by rw [hpos, hpos, TT.posX0, TT.posX1]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX1]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_sub, hM]) rfl δ
    rw [TT.rule, hE, TT.ev_B_s1 hN]
    simp [TT.out1, TT.outB, TT.actOf, hM]
  · -- s2
    have hE : (egoView a b 2 adv cfg 1).colours =
        TT.E2 β (-(adv 1).fwd n) 0 ((adv 1).fwd n - TT.turn β ((adv 1).fwd n)) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn β
        (fun n T => mNorm (-n) ≤ 2 ∧ mNorm (n - T) ≤ 2 ∧ -n ≠ 0 ∧ n - T ≠ 0 ∧ -n ≠ n - T)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view1 adv cfg (g1 := -n) (g2 := n - TT.turn β n) (o := β) (c1 := 0) (c2 := 1)
        (by rw [hpos, hpos, TT.posX0, TT.posX1]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX1]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_neg])
        (by simp only [GFrame.fwd_sub, hM]) δ
    rw [TT.rule, hE, TT.ev_B_s2 hN]
    simp [TT.out1, TT.outB, TT.actOf]
  · -- w1
    have hE : (egoView a b 2 adv cfg 1).colours =
        TT.E2 β (-(adv 1).fwd n) 0 ((adv 1).fwd n + (adv 1).fwd n) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn β
        (fun n _ => mNorm (-n) ≤ 2 ∧ mNorm (n + n) ≤ 2 ∧ -n ≠ 0 ∧ n + n ≠ 0 ∧ -n ≠ n + n)
        (by intro β; fin_cases β <;> simp [mNorm])
      funext δ
      rw [TT.view1 adv cfg (g1 := -n) (g2 := n + n) (o := β) (c1 := 0) (c2 := 1)
        (by rw [hpos, hpos, TT.posX0, TT.posX1]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX1]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_neg])
        (by simp only [GFrame.fwd_add]) δ
    rw [TT.rule, hE, TT.ev_B_w1 hN]
    simp [TT.out1, TT.outB, TT.actOf]
  · -- w2
    have hE : (egoView a b 2 adv cfg 1).colours =
        TT.E2 (1 - β) (-((adv 1).fwd n + (adv 1).fwd n)) 0 ((adv 1).fwd n) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn β
        (fun n _ => mNorm (-(n + n)) ≤ 2 ∧ mNorm n ≤ 2 ∧ -(n + n) ≠ 0 ∧ n ≠ 0 ∧ -(n + n) ≠ n)
        (by intro β; fin_cases β <;> simp [mNorm])
      funext δ
      rw [TT.view1 adv cfg (g1 := -(n + n)) (g2 := n) (o := 1 - β) (c1 := 0) (c2 := 1)
        (by rw [hpos, hpos, TT.posX0, TT.posX1]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX1]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_neg, GFrame.fwd_add]) rfl δ
    rw [TT.rule, hE, TT.ev_B_w2 hN]
    simp [TT.out1, TT.outB, TT.actOf]
  · -- q0
    obtain rfl : β = 1 := hq (Or.inl rfl)
    have hE : (egoView a b 2 adv cfg 1).colours =
        TT.E2 1 (TT.turn 1 ((adv 1).fwd n)) 0 ((adv 1).fwd n) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn 1
        (fun n T => mNorm T ≤ 2 ∧ mNorm n ≤ 2 ∧ T ≠ 0 ∧ n ≠ 0 ∧ T ≠ n)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view1 adv cfg (g1 := TT.turn 1 n) (g2 := n) (o := 1) (c1 := 0) (c2 := 1)
        (by rw [hpos, hpos, TT.posX0, TT.posX1]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX1]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (hM 1) rfl δ
    rw [TT.rule, hE, TT.ev_B_q0 hN]
    simp [TT.out1, TT.outB, TT.actOf]
  · -- q1
    obtain rfl : β = 1 := hq (Or.inr rfl)
    have hE : (egoView a b 2 adv cfg 1).colours =
        TT.E2 1 (TT.turn 1 ((adv 1).fwd n)) 0 ((adv 1).fwd n + TT.turn 1 ((adv 1).fwd n)) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn 1
        (fun n T => mNorm T ≤ 2 ∧ mNorm (n + T) ≤ 2 ∧ T ≠ 0 ∧ n + T ≠ 0 ∧ T ≠ n + T)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view1 adv cfg (g1 := TT.turn 1 n) (g2 := n + TT.turn 1 n) (o := 1) (c1 := 0)
        (c2 := 1)
        (by rw [hpos, hpos, TT.posX0, TT.posX1]; simp only [TT.posA, TT.posB]; abel)
        (by rw [hpos, hpos, TT.posX2, TT.posX1]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (hM 1) (by simp only [GFrame.fwd_add, hM]) δ
    rw [TT.rule, hE, TT.ev_B_q1 hN]
    simp [TT.out1, TT.outB, TT.actOf]
  -- robot C
  · -- s0
    have hE : (egoView a b 2 adv cfg 2).colours =
        TT.E2 1 (-((adv 2).fwd n + (adv 2).fwd n)) 0 (-(adv 2).fwd n) β := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn β
        (fun n _ => mNorm (-(n + n)) ≤ 2 ∧ mNorm (-n) ≤ 2 ∧ -(n + n) ≠ 0 ∧ -n ≠ 0 ∧ -(n + n) ≠ -n)
        (by intro β; fin_cases β <;> simp [mNorm])
      funext δ
      rw [TT.view2 adv cfg (g1 := -(n + n)) (g2 := -n) (o := 1) (c1 := 0) (c2 := β)
        (by rw [hpos, hpos, TT.posX0, TT.posX2]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hpos, hpos, TT.posX1, TT.posX2]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_neg, GFrame.fwd_add])
        (by simp only [GFrame.fwd_neg]) δ
    rw [TT.rule, hE, TT.ev_C_s0 hN, ← hM, hvis _ (hT2 β), hvis _ hn2, TT.out2, TT.posX2]
    by_cases h : ¬ TT.InG a b (TT.posC ⟨p, n, β, .s0⟩ + TT.turn β n) ∧
        TT.InG a b (TT.posC ⟨p, n, β, .s0⟩ + n)
    · rw [ite_eq_left h]; simp only [TT.outC, TT.posC] at h ⊢; rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; simp only [TT.outC, TT.posC] at h ⊢; rw [ite_eq_right h]; rfl
  · -- s1
    have hE : (egoView a b 2 adv cfg 2).colours = TT.E1 1 (-(adv 2).fwd n) β := by
      obtain ⟨m1, m2, z1⟩ := TT.gf hn β
        (fun n T => ¬ mNorm (T - (n + n)) ≤ 2 ∧ mNorm (-n) ≤ 2 ∧ -n ≠ 0)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view2 adv cfg (g1 := TT.turn β n - (n + n)) (g2 := -n) (o := 1) (c1 := 0) (c2 := β)
        (by rw [hpos, hpos, TT.posX0, TT.posX2]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hpos, hpos, TT.posX1, TT.posX2]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E1_of' m1 m2 z1 (by simp only [GFrame.fwd_neg]) δ
    rw [TT.rule, hE, TT.ev_C_s1 hN]
    simp [TT.out2, TT.outC, TT.actOf]
  · -- s2
    have hE : (egoView a b 2 adv cfg 2).colours =
        TT.E1 1 (TT.turn β ((adv 2).fwd n) - (adv 2).fwd n) β := by
      obtain ⟨m1, m2, z1⟩ := TT.gf hn β
        (fun n T => ¬ mNorm (T - (n + n)) ≤ 2 ∧ mNorm (T - n) ≤ 2 ∧ T - n ≠ 0)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view2 adv cfg (g1 := TT.turn β n - (n + n)) (g2 := TT.turn β n - n) (o := 1)
        (c1 := 0) (c2 := β)
        (by rw [hpos, hpos, TT.posX0, TT.posX2]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hpos, hpos, TT.posX1, TT.posX2]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E1_of' m1 m2 z1 (by simp only [GFrame.fwd_sub, hM]) δ
    rw [TT.rule, hE, TT.ev_C_s2 hN]
    simp [TT.out2, TT.outC, TT.actOf, hM]
  · -- w1
    have hE : (egoView a b 2 adv cfg 2).colours =
        TT.E1 1 (-((adv 2).fwd n + (adv 2).fwd n)) β := by
      obtain ⟨m1, m2, z1⟩ := TT.gf hn β
        (fun n _ => ¬ mNorm (-(n + n + n)) ≤ 2 ∧ mNorm (-(n + n)) ≤ 2 ∧ -(n + n) ≠ 0)
        (by intro β; fin_cases β <;> simp [mNorm])
      funext δ
      rw [TT.view2 adv cfg (g1 := -(n + n + n)) (g2 := -(n + n)) (o := 1) (c1 := 0) (c2 := β)
        (by rw [hpos, hpos, TT.posX0, TT.posX2]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hpos, hpos, TT.posX1, TT.posX2]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E1_of' m1 m2 z1 (by simp only [GFrame.fwd_neg, GFrame.fwd_add]) δ
    rw [TT.rule, hE, TT.ev_C_w1 hN]
    simp [TT.out2, TT.outC, TT.actOf]
  · -- w2
    have hE : (egoView a b 2 adv cfg 2).colours = TT.E1 1 (-(adv 2).fwd n) (1 - β) := by
      obtain ⟨m1, m2, z1⟩ := TT.gf hn β
        (fun n _ => ¬ mNorm (-(n + n + n)) ≤ 2 ∧ mNorm (-n) ≤ 2 ∧ -n ≠ 0)
        (by intro β; fin_cases β <;> simp [mNorm])
      funext δ
      rw [TT.view2 adv cfg (g1 := -(n + n + n)) (g2 := -n) (o := 1) (c1 := 0) (c2 := 1 - β)
        (by rw [hpos, hpos, TT.posX0, TT.posX2]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hpos, hpos, TT.posX1, TT.posX2]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E1_of' m1 m2 z1 (by simp only [GFrame.fwd_neg]) δ
    rw [TT.rule, hE, TT.ev_C_s1 hN]
    simp [TT.out2, TT.outC, TT.actOf]
  · -- q0
    obtain rfl : β = 1 := hq (Or.inl rfl)
    have hE : (egoView a b 2 adv cfg 2).colours =
        TT.E2 1 (TT.turn 1 ((adv 2).fwd n) - (adv 2).fwd n) 0 (-(adv 2).fwd n) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn 1
        (fun n T => mNorm (T - n) ≤ 2 ∧ mNorm (-n) ≤ 2 ∧ T - n ≠ 0 ∧ -n ≠ 0 ∧ T - n ≠ -n)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view2 adv cfg (g1 := TT.turn 1 n - n) (g2 := -n) (o := 1) (c1 := 0) (c2 := 1)
        (by rw [hpos, hpos, TT.posX0, TT.posX2]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hpos, hpos, TT.posX1, TT.posX2]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_sub, hM])
        (by simp only [GFrame.fwd_neg]) δ
    rw [TT.rule, hE, TT.ev_C_q0 hN]
    simp [TT.out2, TT.outC, TT.actOf, hM]
  · -- q1
    obtain rfl : β = 1 := hq (Or.inr rfl)
    have hE : (egoView a b 2 adv cfg 2).colours =
        TT.E2 1 (-(adv 2).fwd n) 0 (-(adv 2).fwd n - TT.turn 1 ((adv 2).fwd n)) 1 := by
      obtain ⟨m1, m2, z1, z2, d12⟩ := TT.gf hn 1
        (fun n T => mNorm (-n) ≤ 2 ∧ mNorm (-n - T) ≤ 2 ∧ -n ≠ 0 ∧ -n - T ≠ 0 ∧ -n ≠ -n - T)
        (by intro β; fin_cases β <;> simp [mNorm, TT.turn, qRot, qRotInv])
      funext δ
      rw [TT.view2 adv cfg (g1 := -n) (g2 := -n - TT.turn 1 n) (o := 1) (c1 := 0) (c2 := 1)
        (by rw [hpos, hpos, TT.posX0, TT.posX2]; simp only [TT.posA, TT.posC]; abel)
        (by rw [hpos, hpos, TT.posX1, TT.posX2]; simp only [TT.posB, TT.posC]; abel)
        (by rw [hcol]; rfl) (by rw [hcol]; rfl) (by rw [hcol]; rfl)]
      exact TT.E2_of m1 m2 z1 z2 d12 (by simp only [GFrame.fwd_neg])
        (by simp only [GFrame.fwd_sub, GFrame.fwd_neg, hM]) δ
    rw [TT.rule, hE, TT.ev_C_q1 hN]
    simp [TT.out2, TT.outC, TT.actOf]

/-! ### The abstract step -/

theorem TT.inv_nxt {a b : ℕ} {s : TT.St} (h : TT.Inv a b s) : TT.Inv a b (TT.nxt a b s) := by
  have hA := TT.inv_A h; have hB := TT.inv_B h; have hC := TT.inv_C h
  obtain ⟨p, n, β, ph⟩ := s
  obtain ⟨hn, -, hq, hq0⟩ := h
  have g := TT.geo (a := a) (b := b) (p := p) β hn
  cases ph with
  | s0 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    simp only [TT.nxt]
    split_ifs with h1 h2
    · refine TT.inv_of hn h1 ?_ ?_ (by simp) (by simp)
      · show TT.InG a b (p + TT.turn β n + n - TT.turn β n)
        rw [show p + TT.turn β n + n - TT.turn β n = p + n by abel]; exact hB
      · show TT.InG a b (p + TT.turn β n + n + n - TT.turn β n)
        rw [show p + TT.turn β n + n + n - TT.turn β n = p + n + n by abel]; exact hC
    · exact TT.inv_of hn hA hB h2 (by simp) (by simp)
    · exact TT.inv_of hn hA hB hC (by simp) (by simp)
  | s1 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    exact TT.inv_of hn hA (g.1 hA hB) hC (by simp [TT.nxt]) (by simp [TT.nxt])
  | s2 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    exact TT.inv_of hn hA hB (g.2.1 hA hC) (by simp [TT.nxt]) (by simp [TT.nxt])
  | w1 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    exact TT.inv_of hn hA (g.2.2.1 hB hC) hC (by simp [TT.nxt]) (by simp [TT.nxt])
  | w2 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    exact TT.inv_of hn (g.2.2.2.1 hA hB) hB hC (by simp [TT.nxt]) (by simp [TT.nxt])
  | q0 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    exact TT.inv_of hn hA hB (hq0 rfl) (fun _ => hq (Or.inl rfl)) (by simp [TT.nxt])
  | q1 => exact TT.inv_of hn hA hB hC hq hq0

theorem TT.out_en {a b : ℕ} {s : TT.St} (h : TT.Inv a b s) :
    TT.posX (TT.nxt a b s) (TT.en a b s) =
        TT.posX s (TT.en a b s) + ((TT.out a b s (TT.en a b s)).2.getD 0) ∧
      TT.colX (TT.nxt a b s) (TT.en a b s) = (TT.out a b s (TT.en a b s)).1 := by
  have hA := TT.inv_A h; have hC := TT.inv_C h
  obtain ⟨p, n, β, ph⟩ := s
  obtain ⟨hn, -, hq, hq0⟩ := h
  have g := TT.geo (a := a) (b := b) (p := p) β hn
  cases ph with
  | s0 =>
    simp only [TT.posA, TT.posC] at hA hC
    by_cases h1 : TT.InG a b (p + TT.turn β n)
    · simp [TT.en, TT.nxt, TT.out, TT.outA, TT.posX, TT.colX, TT.posA, h1]
    · have h1' : ¬ TT.InG a b (p + n + n + TT.turn β n) := fun h => h1 ((g.2.2.2.2 hA hC).2 h)
      by_cases h2 : TT.InG a b (p + n + n + n)
      · simp [TT.en, TT.nxt, TT.out, TT.outC, TT.posX, TT.colX, TT.posC, h1, h1', h2]
      · simp [TT.en, TT.nxt, TT.out, TT.outC, TT.posX, TT.colX, TT.posC, h1, h2]
  | s1 => simp [TT.en, TT.nxt, TT.out, TT.outB, TT.posX, TT.colX, TT.posB, TT.colB]
  | s2 => simp [TT.en, TT.nxt, TT.out, TT.outC, TT.posX, TT.colX, TT.posC]
  | w1 => simp [TT.en, TT.nxt, TT.out, TT.outB, TT.posX, TT.colX, TT.posB, TT.colB]
  | w2 => simp [TT.en, TT.nxt, TT.out, TT.outA, TT.posX, TT.colX, TT.posA]
  | q0 => simp [TT.en, TT.nxt, TT.out, TT.outC, TT.posX, TT.colX, TT.posC]
  | q1 => simp [TT.en, TT.nxt, TT.out, TT.outA, TT.posX, TT.colX, TT.posA]

theorem TT.out_other {a b : ℕ} {s : TT.St} (h : TT.Inv a b s) (i : Fin 3)
    (hi : i ≠ TT.en a b s) :
    TT.out a b s i = (TT.colX s i, none) ∧ TT.posX (TT.nxt a b s) i = TT.posX s i ∧
      TT.colX (TT.nxt a b s) i = TT.colX s i := by
  have hA := TT.inv_A h; have hC := TT.inv_C h
  obtain ⟨p, n, β, ph⟩ := s
  obtain ⟨hn, -, hq, hq0⟩ := h
  have g := TT.geo (a := a) (b := b) (p := p) β hn
  cases ph with
  | s0 =>
    simp only [TT.posA, TT.posC] at hA hC
    have g5 := g.2.2.2.2 hA hC
    rcases TT.fin3 i with rfl | rfl | rfl
    · have h1 : ¬ TT.InG a b (p + TT.turn β n) := fun h => hi (by simp [TT.en, h])
      by_cases h2 : TT.InG a b (p + n + n + n) <;>
        simp [TT.out, TT.outA, TT.nxt, TT.posX, TT.colX, TT.posA, h1, h2]
    · by_cases h1 : TT.InG a b (p + TT.turn β n)
      · refine ⟨by simp [TT.out, TT.outB, TT.colX, TT.colB], ?_,
          by simp [TT.nxt, TT.colX, TT.colB, h1]⟩
        simp only [TT.nxt, ite_eq_left h1, TT.posX1, TT.posB]; abel
      · by_cases h2 : TT.InG a b (p + n + n + n) <;>
          simp [TT.out, TT.outB, TT.nxt, TT.posX, TT.colX, TT.posB, TT.colB, h1, h2]
    · have h1 : TT.InG a b (p + TT.turn β n) := by
        by_contra h; exact hi (by simp [TT.en, h])
      have h1' : TT.InG a b (p + n + n + TT.turn β n) := g5.1 h1
      refine ⟨by simp [TT.out, TT.outC, TT.colX, h1'], ?_, by simp [TT.colX]⟩
      simp only [TT.nxt, ite_eq_left h1, TT.posX2, TT.posC]; abel
  | s1 => rcases TT.fin3 i with rfl | rfl | rfl <;> first | (simp [TT.en] at hi; done) |
      simp [TT.out, TT.outA, TT.outC, TT.nxt, TT.posX, TT.colX, TT.posA, 
        TT.posC]
  | s2 => rcases TT.fin3 i with rfl | rfl | rfl <;> first | (simp [TT.en] at hi; done) |
      simp [TT.out, TT.outA, TT.outB, TT.nxt, TT.posX, TT.colX, TT.posA, TT.posB,
        TT.colB]
  | w1 => rcases TT.fin3 i with rfl | rfl | rfl <;> first | (simp [TT.en] at hi; done) |
      simp [TT.out, TT.outA, TT.outC, TT.nxt, TT.posX, TT.colX, TT.posA, 
        TT.posC]
  | w2 => rcases TT.fin3 i with rfl | rfl | rfl <;> first | (simp [TT.en] at hi; done) |
      simp [TT.out, TT.outB, TT.outC, TT.nxt, TT.posX, TT.colX, TT.posB,
        TT.posC, TT.colB]
  | q0 => rcases TT.fin3 i with rfl | rfl | rfl <;> first | (simp [TT.en] at hi; done) |
      simp [TT.out, TT.outA, TT.outB, TT.nxt, TT.posX, TT.colX, TT.posA, TT.posB,
        TT.colB]
  | q1 => rcases TT.fin3 i with rfl | rfl | rfl <;> first | (simp [TT.en] at hi; done) |
      simp [TT.out, TT.outB, TT.outC, TT.nxt, TT.posX, TT.colX, TT.posB,
        TT.posC, TT.colB]

theorem TT.out_ok {a b : ℕ} {s : TT.St} (h : TT.Inv a b s) (i : Fin 3) (d : ℤ × ℤ)
    (hd : (TT.out a b s i).2 = some d) :
    MobilityMatters.Assemble.GridEgo.mNorm d = 1 ∧ TT.InG a b (TT.posX s i + d) := by
  have un := TT.unit_n h
  have hA := TT.inv_A h; have hB := TT.inv_B h; have hC := TT.inv_C h
  obtain ⟨p, n, β, ph⟩ := s
  obtain ⟨hn, -, hq, hq0⟩ := h
  simp only at un
  have g := TT.geo (a := a) (b := b) (p := p) β hn
  have ut := TT.mNorm_turn un β
  cases ph with
  | s0 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    rcases TT.fin3 i with rfl | rfl | rfl
    · simp only [TT.out0, TT.outA] at hd
      split_ifs at hd with h1
      cases hd; exact ⟨ut, h1⟩
    · simp [TT.out1, TT.outB] at hd
    · simp only [TT.out2, TT.outC] at hd
      split_ifs at hd with h1
      cases hd; exact ⟨un, h1.2⟩
  | s1 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    rcases TT.fin3 i with rfl | rfl | rfl
    · simp [TT.out0, TT.outA] at hd
    · simp only [TT.out1, TT.outB, Option.some.injEq] at hd; subst hd
      refine ⟨ut, ?_⟩
      show TT.InG a b (p + n - TT.turn β n + TT.turn β n)
      rw [sub_add_cancel]; exact g.1 hA hB
    · simp [TT.out2, TT.outC] at hd
  | s2 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    rcases TT.fin3 i with rfl | rfl | rfl
    · simp [TT.out0, TT.outA] at hd
    · simp [TT.out1, TT.outB] at hd
    · simp only [TT.out2, TT.outC, Option.some.injEq] at hd; subst hd
      refine ⟨ut, ?_⟩
      show TT.InG a b (p + n + n - TT.turn β n + TT.turn β n)
      rw [sub_add_cancel]; exact g.2.1 hA hC
  | w1 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    rcases TT.fin3 i with rfl | rfl | rfl
    · simp [TT.out0, TT.outA] at hd
    · simp only [TT.out1, TT.outB, Option.some.injEq] at hd; subst hd
      exact ⟨un, g.2.2.1 hB hC⟩
    · simp [TT.out2, TT.outC] at hd
  | w2 =>
    simp only [TT.posA, TT.posB, TT.posC] at hA hB hC
    rcases TT.fin3 i with rfl | rfl | rfl
    · simp only [TT.out0, TT.outA, Option.some.injEq] at hd; subst hd
      exact ⟨un, g.2.2.2.1 hA hB⟩
    · simp [TT.out1, TT.outB] at hd
    · simp [TT.out2, TT.outC] at hd
  | q0 =>
    rcases TT.fin3 i with rfl | rfl | rfl
    · simp [TT.out0, TT.outA] at hd
    · simp [TT.out1, TT.outB] at hd
    · simp only [TT.out2, TT.outC, Option.some.injEq] at hd; subst hd
      exact ⟨ut, hq0 rfl⟩
  | q1 =>
    rcases TT.fin3 i with rfl | rfl | rfl
    · simp [TT.out0, TT.outA] at hd
    · simp [TT.out1, TT.outB] at hd
    · simp [TT.out2, TT.outC] at hd

/-! ### Rounds -/

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- A configuration realises an abstract configuration. -/
def TT.Real (a b : ℕ) (s : TT.St) (c : Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1)) :
    Prop :=
  TT.Inv a b s ∧ ∀ j, gAx (c j).1.1 = TT.posX s j ∧ (c j).1.2 = TT.colX s j

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem TT.real_unique {a b : ℕ} {s : TT.St}
    {c c' : Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1)} (h : TT.Real a b s c)
    (h' : TT.Real a b s c') : c = c' := by
  funext j
  exact Prod.ext (Prod.ext (gAx_injective _ _ ((h.2 j).1.trans (h'.2 j).1.symm))
    ((h.2 j).2.trans (h'.2 j).2.symm)) (Subsingleton.elim _ _)

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo Classical in
/-- **One round**: the enabled robot, if activated, performs the abstract move; nothing else
changes. -/
theorem TT.round {a b : ℕ} {s : TT.St} (alg : Algorithm (egoSystem a b 2 (Fin 2) 3) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, TT.rule v))
    (c : Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1)) (hR : TT.Real a b s c)
    (act : Set (Fin 3)) (adv : Fin 3 → GFrame) (hor : ∀ i, (adv i).Oriented) :
    TT.Real a b (if TT.en a b s ∈ act then TT.nxt a b s else s)
      (step (egoSystem a b 2 (Fin 2) 3) alg act adv c) := by
  obtain ⟨hinv, hc⟩ := hR
  have key : ∀ j, TT.rule ((egoSystem a b 2 (Fin 2) 3).look adv (fun k => (c k).1) j) =
      ((TT.out a b s j).1, TT.actOf (adv j) (TT.out a b s j).2) := fun j =>
    TT.robot hinv adv (fun k => (c k).1) (fun k => (hc k).1) (fun k => (hc k).2) j (hor j)
  refine ⟨by split_ifs; exacts [TT.inv_nxt hinv, hinv], fun j => ?_⟩
  by_cases hj : j ∈ act
  · simp only [step, hj, ↓reduceIte, halg, key]
    by_cases hje : j = TT.en a b s
    · subst hje
      rw [ite_eq_left hj]
      obtain ⟨h1, h2⟩ := TT.out_en hinv
      refine ⟨?_, h2.symm⟩
      rw [h1]
      cases hd : (TT.out a b s (TT.en a b s)).2 with
      | none =>
        show gAx (c _).1.1 = _
        rw [Option.getD_none, add_zero]; exact (hc _).1
      | some d =>
        obtain ⟨hd1, hd2⟩ := TT.out_ok hinv _ d hd
        rw [← (hc _).1] at hd2
        simp only [TT.actOf, Option.getD_some]
        rw [TT.move_step adv (fun k => (c k).1) _ d hd1 hd2, (hc _).1]
    · obtain ⟨h1, h2, h3⟩ := TT.out_other hinv j hje
      rw [h1]
      have hs : TT.posX (if TT.en a b s ∈ act then TT.nxt a b s else s) j = TT.posX s j ∧
          TT.colX (if TT.en a b s ∈ act then TT.nxt a b s else s) j = TT.colX s j := by
        split_ifs <;> first | exact ⟨h2, h3⟩ | exact ⟨rfl, rfl⟩
      exact ⟨by rw [hs.1]; exact (hc j).1, hs.2.symm⟩
  · simp only [step, hj, ↓reduceIte]
    split_ifs with he
    · have hje : j ≠ TT.en a b s := fun h => hj (h ▸ he)
      obtain ⟨-, h2, h3⟩ := TT.out_other hinv j hje
      rw [h2, h3]; exact hc j
    · exact hc j

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo Classical in
/-- Fairness gives progress. -/
theorem TT.progress {a b : ℕ} (alg : Algorithm (egoSystem a b 2 (Fin 2) 3) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, TT.rule v))
    (conf : ℕ → Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1)) (sched : ℕ → Set (Fin 3))
    (adv : ℕ → Fin 3 → GFrame)
    (hstep : ∀ t, conf (t + 1) = step (egoSystem a b 2 (Fin 2) 3) alg (sched t) (adv t) (conf t))
    (hfair : ∀ r t, ∃ t' ≥ t, r ∈ sched t') (hor : ∀ t i, (adv t i).Oriented)
    (s : TT.St) (t : ℕ) (h : TT.Real a b s (conf t)) :
    ∃ t' > t, TT.Real a b (TT.nxt a b s) (conf t') := by
  obtain ⟨t1, ht1, hin⟩ := hfair (TT.en a b s) t
  have key : ∀ d u, t1 = u + d → TT.Real a b s (conf u) →
      ∃ t' > u, TT.Real a b (TT.nxt a b s) (conf t') := by
    intro d
    induction d with
    | zero =>
      intro u hu hR
      have hr := TT.round alg halg _ hR (sched u) (adv u) (hor u)
      rw [← hstep, ite_eq_left (by rw [show u = t1 by omega]; exact hin)] at hr
      exact ⟨u + 1, by omega, hr⟩
    | succ d ih =>
      intro u hu hR
      have hr := TT.round alg halg _ hR (sched u) (adv u) (hor u)
      rw [← hstep] at hr
      by_cases hm : TT.en a b s ∈ sched u
      · rw [ite_eq_left hm] at hr; exact ⟨u + 1, by omega, hr⟩
      · rw [ite_eq_right hm] at hr
        obtain ⟨t', ht', h'⟩ := ih (u + 1) (by omega) hr
        exact ⟨t', by omega, h'⟩
  exact key (t1 - t) t (by omega) h

/-- Some robot stands on `v` at some later abstract configuration. -/
def TT.Visits (a b : ℕ) (s : TT.St) (v : ℤ × ℤ) : Prop :=
  ∃ k i, TT.posX ((TT.nxt a b)^[k] s) i = v

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- An abstract tour that visits every node and reaches a fixed point gives the goal. -/
theorem TT.goal_of {a b : ℕ} (s0 : TT.St) (hvis : ∀ v, TT.InG a b v → TT.Visits a b s0 v)
    (hfix : ∃ K, TT.nxt a b ((TT.nxt a b)^[K] s0) = (TT.nxt a b)^[K] s0)
    (alg : Algorithm (egoSystem a b 2 (Fin 2) 3) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, TT.rule v))
    (conf : ℕ → Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1)) (sched : ℕ → Set (Fin 3))
    (adv : ℕ → Fin 3 → GFrame)
    (hstep : ∀ t, conf (t + 1) = step (egoSystem a b 2 (Fin 2) 3) alg (sched t) (adv t) (conf t))
    (hfair : ∀ r t, ∃ t' ≥ t, r ∈ sched t') (hor : ∀ t i, (adv t i).Oriented)
    (h0 : TT.Real a b s0 (conf 0)) :
    Survey.ObliviousExploration.TerminatingGoal conf := by
  obtain ⟨K, hK⟩ := hfix
  have iter : ∀ k, ∃ t, TT.Real a b ((TT.nxt a b)^[k] s0) (conf t) := by
    intro k
    induction k with
    | zero => exact ⟨0, h0⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', -, ht'⟩ := TT.progress alg halg conf sched adv hstep hfair hor _ t ht
      exact ⟨t', by rw [Function.iterate_succ_apply']; exact ht'⟩
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨k, i, hi⟩ := hvis (gAx v) (TT.InG_gAx v)
    obtain ⟨t, ht⟩ := iter k
    exact ⟨t, i, gAx_injective _ _ ((ht.2 i).1.trans hi)⟩
  · obtain ⟨t, ht⟩ := iter K
    set sF := (TT.nxt a b)^[K] s0
    have stay : ∀ m, TT.Real a b sF (conf (t + m)) := by
      intro m
      induction m with
      | zero => exact ht
      | succ m ih =>
        have hr := TT.round alg halg _ ih (sched (t + m)) (adv (t + m)) (hor _)
        rw [← hstep, hK, ite_self] at hr
        exact hr
    refine ⟨t, fun t' ht' => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
    exact TT.real_unique (stay m) ht

/-! ### The tour on the grids with a side of at least three -/

theorem TT.fin2 (β : Fin 2) : β = 0 ∨ β = 1 := by fin_cases β <;> simp

theorem TT.step3 {a b : ℕ} (p n : ℤ × ℤ) (β : Fin 2) (h : TT.InG a b (p + TT.turn β n)) :
    (TT.nxt a b)^[3] ⟨p, n, β, .s0⟩ = ⟨p + TT.turn β n, n, β, .s0⟩ := by
  show TT.nxt a b (TT.nxt a b (TT.nxt a b ⟨p, n, β, .s0⟩)) = _
  simp only [TT.nxt, ite_eq_left h]

theorem TT.wall3 {a b : ℕ} (p n : ℤ × ℤ) (β : Fin 2) (h1 : ¬ TT.InG a b (p + TT.turn β n))
    (h2 : TT.InG a b (p + n + n + n)) :
    (TT.nxt a b)^[3] ⟨p, n, β, .s0⟩ = ⟨p + n, n, 1 - β, .s0⟩ := by
  show TT.nxt a b (TT.nxt a b (TT.nxt a b ⟨p, n, β, .s0⟩)) = _
  simp only [TT.nxt, ite_eq_right h1, ite_eq_left h2]

theorem TT.stop1 {a b : ℕ} (p n : ℤ × ℤ) (β : Fin 2) (h1 : ¬ TT.InG a b (p + TT.turn β n))
    (h2 : ¬ TT.InG a b (p + n + n + n)) :
    TT.nxt a b ⟨p, n, β, .s0⟩ = ⟨p, n, β, .s0⟩ := by
  simp only [TT.nxt, ite_eq_right h1, ite_eq_right h2]

/-- The step along a line for the bit `β`. -/
def TT.dr (β : Fin 2) : ℤ := if β = 1 then 1 else -1

/-- A sweep frame of the `a × b` grid: the node `e k y` is the place `y` of the line `k`. -/
structure TT.Frame (a b : ℕ) where
  /-- the node of the line `k` at the place `y` -/
  e : ℤ → ℤ → ℤ × ℤ
  /-- the unit from a line to the next -/
  n : ℤ × ℤ
  /-- the unit along a line -/
  w : ℤ × ℤ
  /-- the number of lines -/
  L : ℤ
  /-- the length of a line -/
  W : ℤ
  hn : n = (1, 0) ∨ n = (0, 1)
  hT : ∀ β : Fin 2, TT.turn β n = if β = 1 then w else -w
  hen : ∀ k y, e k y + n = e (k + 1) y
  hew : ∀ k y, e k y + w = e k (y + 1)
  hin : ∀ k y, TT.InG a b (e k y) ↔ 0 ≤ k ∧ k < L ∧ 0 ≤ y ∧ y < W
  hsurj : ∀ v, TT.InG a b v → ∃ k y, 0 ≤ k ∧ k < L ∧ 0 ≤ y ∧ y < W ∧ e k y = v
  hL : 3 ≤ L
  hW : 1 ≤ W

theorem TT.Frame.e_turn {a b : ℕ} (F : TT.Frame a b) (k y : ℤ) (β : Fin 2) :
    F.e k y + TT.turn β F.n = F.e k (y + TT.dr β) := by
  rcases TT.fin2 β with rfl | rfl
  · have h1 : TT.turn 0 F.n = -F.w := by rw [F.hT]; simp
    have h2 : TT.dr 0 = -1 := by simp [TT.dr]
    rw [h1, h2]
    have := F.hew k (y + -1)
    rw [show y + -1 + 1 = y by ring] at this
    rw [← this]; abel
  · have h1 : TT.turn 1 F.n = F.w := by rw [F.hT]; simp
    have h2 : TT.dr 1 = 1 := by simp [TT.dr]
    rw [h1, h2, F.hew]

/-- The configuration at the place `y` of the pass along the line `k`. -/
def TT.P {a b : ℕ} (F : TT.Frame a b) (k y : ℤ) (β : Fin 2) : TT.St := ⟨F.e k y, F.n, β, .s0⟩

theorem TT.inv_P {a b : ℕ} (F : TT.Frame a b) {k y : ℤ} (β : Fin 2) (hk : 0 ≤ k ∧ k + 3 ≤ F.L)
    (hy : 0 ≤ y ∧ y < F.W) : TT.Inv a b (TT.P F k y β) := by
  refine TT.inv_of F.hn ?_ ?_ ?_ (by simp [TT.P]) (by simp [TT.P])
  · show TT.InG a b (F.e k y)
    exact (F.hin k y).2 ⟨hk.1, by omega, hy.1, hy.2⟩
  · show TT.InG a b (F.e k y + F.n)
    rw [F.hen]; exact (F.hin _ y).2 ⟨by omega, by omega, hy.1, hy.2⟩
  · show TT.InG a b (F.e k y + F.n + F.n)
    rw [F.hen, F.hen]; exact (F.hin _ y).2 ⟨by omega, by omega, hy.1, hy.2⟩

theorem TT.sweep {a b : ℕ} (F : TT.Frame a b) (β : Fin 2) (k : ℤ) (hk : 0 ≤ k ∧ k < F.L) :
    ∀ j : ℕ, ∀ y : ℤ, 0 ≤ y → y < F.W → 0 ≤ y + j * TT.dr β → y + j * TT.dr β < F.W →
      (TT.nxt a b)^[3 * j] (TT.P F k y β) = TT.P F k (y + j * TT.dr β) β := by
  intro j
  induction j with
  | zero => intro y _ _ _ _; simp
  | succ j ih =>
    intro y h1 h2 h3 h4
    have hd : TT.dr β = 1 ∨ TT.dr β = -1 := by unfold TT.dr; split_ifs <;> simp
    push_cast at h3 h4
    have hin : TT.InG a b (F.e k y + TT.turn β F.n) := by
      rw [F.e_turn, F.hin]; rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;> omega
    rw [show 3 * (j + 1) = 3 * j + 3 by ring, Function.iterate_add_apply, TT.P,
      TT.step3 _ _ _ hin, F.e_turn]
    have := ih (y + TT.dr β) (by rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;> omega)
      (by rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;> omega)
      (by rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;> omega)
      (by rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;> omega)
    rw [TT.P] at this
    rw [this, show y + TT.dr β + (j : ℤ) * TT.dr β = y + ((j + 1 : ℕ) : ℤ) * TT.dr β by
      push_cast; ring]

/-- The bit of the pass `k`. -/
def TT.bk (k : ℕ) : Fin 2 := if k % 2 = 0 then 1 else 0

/-- The place where the pass `k` starts. -/
def TT.ys (W : ℤ) (k : ℕ) : ℤ := if k % 2 = 0 then 0 else W - 1

/-- The place where the pass `k` ends. -/
def TT.ye (W : ℤ) (k : ℕ) : ℤ := if k % 2 = 0 then W - 1 else 0

theorem TT.pass_visit {a b : ℕ} (F : TT.Frame a b) (k : ℕ) (hk : (k : ℤ) < F.L) (vy : ℤ)
    (h0 : 0 ≤ vy) (h1 : vy < F.W) :
    ∃ m, (TT.nxt a b)^[m] (TT.P F k (TT.ys F.W k) (TT.bk k)) = TT.P F k vy (TT.bk k) := by
  have hW := F.hW
  by_cases hp : k % 2 = 0
  · have hc : TT.bk k = 1 := by simp [TT.bk, hp]
    have hd : TT.dr 1 = 1 := by simp [TT.dr]
    refine ⟨3 * vy.toNat, ?_⟩
    rw [show TT.ys F.W k = 0 by simp [TT.ys, hp], hc,
      TT.sweep F 1 k ⟨by omega, hk⟩ vy.toNat 0 le_rfl (by omega) (by rw [hd]; omega)
        (by rw [hd]; omega),
      show (0 : ℤ) + (vy.toNat : ℤ) * TT.dr 1 = vy by rw [hd]; omega]
  · have hc : TT.bk k = 0 := by simp [TT.bk, hp]
    have hd : TT.dr 0 = -1 := by simp [TT.dr]
    refine ⟨3 * (F.W - 1 - vy).toNat, ?_⟩
    rw [show TT.ys F.W k = F.W - 1 by simp [TT.ys, hp], hc,
      TT.sweep F 0 k ⟨by omega, hk⟩ _ _ (by omega) (by omega) (by rw [hd]; omega)
        (by rw [hd]; omega),
      show F.W - 1 + ((F.W - 1 - vy).toNat : ℤ) * TT.dr 0 = vy by rw [hd]; omega]

theorem TT.wall {a b : ℕ} (F : TT.Frame a b) (k : ℕ) :
    ¬ TT.InG a b (F.e k (TT.ye F.W k) + TT.turn (TT.bk k) F.n) := by
  rw [F.e_turn, F.hin]
  by_cases hp : k % 2 = 0 <;> simp [TT.ye, TT.bk, TT.dr, hp]

theorem TT.shift {a b : ℕ} (F : TT.Frame a b) (k : ℕ) (hk : (k : ℤ) + 3 < F.L) :
    (TT.nxt a b)^[3] (TT.P F k (TT.ye F.W k) (TT.bk k)) =
      TT.P F ((k + 1 : ℕ) : ℤ) (TT.ys F.W (k + 1)) (TT.bk (k + 1)) := by
  have hW := F.hW
  have hy : 0 ≤ TT.ye F.W k ∧ TT.ye F.W k < F.W := by unfold TT.ye; split_ifs <;> omega
  rw [TT.P, TT.wall3 _ _ _ (TT.wall F k) (by
    rw [F.hen, F.hen, F.hen, F.hin]; exact ⟨by omega, by omega, hy.1, hy.2⟩), F.hen, TT.P]
  by_cases hp : k % 2 = 0
  · have hp' : ¬ (k + 1) % 2 = 0 := by omega
    simp [TT.ye, TT.ys, TT.bk, hp, hp']
  · have hp' : (k + 1) % 2 = 0 := by omega
    simp [TT.ye, TT.ys, TT.bk, hp, hp']

theorem TT.reach {a b : ℕ} (F : TT.Frame a b) :
    ∀ k : ℕ, (k : ℤ) + 3 ≤ F.L →
      ∃ m, (TT.nxt a b)^[m] (TT.P F 0 0 1) = TT.P F k (TT.ys F.W k) (TT.bk k) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, by simp [TT.ys, TT.bk]⟩
  | succ k ih =>
    intro hk
    push_cast at hk
    obtain ⟨m, hm⟩ := ih (by omega)
    obtain ⟨m', hm'⟩ := TT.pass_visit F k (by omega) (TT.ye F.W k)
      (by have := F.hW; unfold TT.ye; split_ifs <;> omega)
      (by have := F.hW; unfold TT.ye; split_ifs <;> omega)
    refine ⟨3 + m' + m, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hm, hm', TT.shift F k (by omega)]

theorem TT.tour {a b : ℕ} (F : TT.Frame a b) :
    TT.Inv a b (TT.P F 0 0 1) ∧ (∀ v, TT.InG a b v → TT.Visits a b (TT.P F 0 0 1) v) ∧
      ∃ K, TT.nxt a b ((TT.nxt a b)^[K] (TT.P F 0 0 1)) = (TT.nxt a b)^[K] (TT.P F 0 0 1) := by
  have hL := F.hL; have hW := F.hW
  obtain ⟨Lk, hLk⟩ : ∃ Lk : ℕ, (Lk : ℤ) = F.L - 3 := ⟨(F.L - 3).toNat, by omega⟩
  refine ⟨TT.inv_P F 1 ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨k, y, hk0, hk1, hy0, hy1, rfl⟩ := F.hsurj v hv
    by_cases hk : k + 3 ≤ F.L
    · obtain ⟨m, hm⟩ := TT.reach F k.toNat (by omega)
      obtain ⟨m', hm'⟩ := TT.pass_visit F k.toNat (by omega) y hy0 hy1
      refine ⟨m' + m, 0, ?_⟩
      rw [Function.iterate_add_apply, hm, hm', TT.posX0]
      show F.e (k.toNat : ℤ) y = F.e k y
      rw [Int.toNat_of_nonneg hk0]
    · obtain ⟨m, hm⟩ := TT.reach F Lk (by omega)
      obtain ⟨m', hm'⟩ := TT.pass_visit F Lk (by omega) y hy0 hy1
      by_cases hk2 : k = F.L - 2
      · refine ⟨m' + m, 1, ?_⟩
        rw [Function.iterate_add_apply, hm, hm', TT.posX1]
        show F.e (Lk : ℤ) y + F.n = F.e k y
        rw [F.hen, show (Lk : ℤ) + 1 = k by omega]
      · refine ⟨m' + m, 2, ?_⟩
        rw [Function.iterate_add_apply, hm, hm', TT.posX2]
        show F.e (Lk : ℤ) y + F.n + F.n = F.e k y
        rw [F.hen, F.hen, show (Lk : ℤ) + 1 + 1 = k by omega]
  · have hy : 0 ≤ TT.ye F.W Lk ∧ TT.ye F.W Lk < F.W := by unfold TT.ye; split_ifs <;> omega
    obtain ⟨m, hm⟩ := TT.reach F Lk (by omega)
    obtain ⟨m', hm'⟩ := TT.pass_visit F Lk (by omega) (TT.ye F.W Lk) hy.1 hy.2
    refine ⟨m' + m, ?_⟩
    rw [Function.iterate_add_apply, hm, hm', TT.P, TT.stop1 _ _ _ (TT.wall F Lk) (by
      rw [F.hen, F.hen, F.hen, F.hin]; omega)]

open MobilityMatters.Assemble.GridEgo in
/-- The frame of the grids with `a ≥ 3`: lines `x = k`, travelled along the second axis. -/
def TT.F1 (a b : ℕ) (ha : 3 ≤ a) (hb : 1 ≤ b) : TT.Frame a b where
  e k y := (k, ((b - 1 : ℕ) : ℤ) - y)
  n := (1, 0)
  w := (0, -1)
  L := a
  W := b
  hn := Or.inl rfl
  hT β := by rcases TT.fin2 β with rfl | rfl <;> simp [TT.turn, qRot, qRotInv]
  hen k y := by ext <;> simp
  hew k y := by ext <;> simp; ring
  hin k y := by simp only [TT.InG]; constructor <;> intro h <;> omega
  hsurj v hv := ⟨v.1, ((b - 1 : ℕ) : ℤ) - v.2, by unfold TT.InG at hv; omega,
    by unfold TT.InG at hv; omega, by unfold TT.InG at hv; omega,
    by unfold TT.InG at hv; omega, by ext <;> simp⟩
  hL := by exact_mod_cast ha
  hW := by exact_mod_cast hb

open MobilityMatters.Assemble.GridEgo in
/-- The frame of the grids with `a ≤ 2`, `b ≥ 3`: lines `y = k`, travelled along the first
axis. -/
def TT.F2 (a b : ℕ) (ha : 1 ≤ a) (hb : 3 ≤ b) : TT.Frame a b where
  e k y := (y, k)
  n := (0, 1)
  w := (1, 0)
  L := b
  W := a
  hn := Or.inr rfl
  hT β := by rcases TT.fin2 β with rfl | rfl <;> simp [TT.turn, qRot, qRotInv]
  hen k y := by ext <;> simp
  hew k y := by ext <;> simp
  hin k y := by simp only [TT.InG]; constructor <;> intro h <;> omega
  hsurj v hv := ⟨v.2, v.1, by unfold TT.InG at hv; omega,
    by unfold TT.InG at hv; omega, by unfold TT.InG at hv; omega,
    by unfold TT.InG at hv; omega, rfl⟩
  hL := by exact_mod_cast hb
  hW := by exact_mod_cast ha

/-! ### The `2 × 2` grid -/

/-- The start on the `2 × 2` grid: `B` at `(0, 1)`, `A` at `(0, 0)`, `C` at `(1, 1)`. -/
def TT.sq : TT.St := ⟨(0, 1), (1, 0), 1, .q0⟩

open MobilityMatters.Assemble.GridEgo in
theorem TT.sq_tour {a b : ℕ} (ha : a = 2) (hb : b = 2) :
    TT.Inv a b TT.sq ∧ (∀ v, TT.InG a b v → TT.Visits a b TT.sq v) ∧
      ∃ K, TT.nxt a b ((TT.nxt a b)^[K] TT.sq) = (TT.nxt a b)^[K] TT.sq := by
  subst ha hb
  refine ⟨TT.inv_of (Or.inl rfl) ?_ ?_ ?_ (fun _ => rfl) (fun _ => ?_), ?_, 1, rfl⟩
  · simp [TT.sq, TT.posA, TT.turn, qRotInv, TT.InG]
  · simp [TT.sq, TT.posB, TT.InG]
  · simp [TT.sq, TT.posC, TT.InG]
  · simp [TT.sq, TT.turn, qRotInv, TT.InG]
  · rintro ⟨x, y⟩ hv
    unfold TT.InG at hv
    simp only at hv
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨0, 0, by simp [TT.sq, TT.posX, TT.posA, TT.turn, qRotInv]⟩
    · exact ⟨0, 1, by simp [TT.sq, TT.posX, TT.posB]⟩
    · exact ⟨1, 2, by simp [TT.sq, TT.nxt, TT.posX, TT.posC, TT.turn, qRotInv]⟩
    · exact ⟨0, 2, by simp [TT.sq, TT.posX, TT.posC]⟩

/-! ### The grids with at most two nodes -/

open MobilityMatters.Assemble.GridEgo in
theorem TT.static_view {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2)
    (i : Fin 3) (h12 : (cfg 1).1 = (cfg 2).1) (h0 : (cfg 0).2 = 0)
    (hd : ∀ j, mNorm (gAx (cfg j).1 - gAx (cfg i).1) ≤ 1) :
    TT.rule (egoView a b 2 adv cfg i) = (0, .stay) := by
  apply TT.ev_static
  · intro δ h
    rw [TT.view_cols, h12, h0] at h
    split_ifs at h <;> first
      | (have := congrArg Multiset.card h; simp at this; done)
      | simp at h
  · intro u hu
    have h2 : mNorm (u + u) = 2 := by rcases TT.unit_cases hu with rfl | rfl | rfl | rfl <;> rfl
    have hn : ∀ j, ¬ (mNorm (gAx (cfg j).1 - gAx (cfg i).1) ≤ 2 ∧
        (adv i).fwd (gAx (cfg j).1 - gAx (cfg i).1) = u + u) := by
      rintro j ⟨-, h⟩
      have h1 := congrArg mNorm h
      rw [GFrame.mNorm_fwd] at h1
      have := hd j
      omega
    rw [TT.view_cols, ite_eq_right (hn 0), ite_eq_right (hn 1), ite_eq_right (hn 2)]
    simp

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo MobilityMatters.Graphs in
/-- The grids with at most two nodes: nobody moves, the lights settle after each robot's first
activation. -/
theorem TT.goal_static {a b : ℕ} (hd : ∀ v w : Fin a × Fin b, mNorm (gAx v - gAx w) ≤ 1)
    (z0 z1 : Fin a × Fin b) (hz : ∀ v : Fin a × Fin b, v = z0 ∨ v = z1)
    (alg : Algorithm (egoSystem a b 2 (Fin 2) 3) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, TT.rule v))
    (conf : ℕ → Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1)) (sched : ℕ → Set (Fin 3))
    (adv : ℕ → Fin 3 → GFrame)
    (hstep : ∀ t, conf (t + 1) = step (egoSystem a b 2 (Fin 2) 3) alg (sched t) (adv t) (conf t))
    (hfair : ∀ r t, ∃ t' ≥ t, r ∈ sched t')
    (h0p : ∀ j, (conf 0 j).1.1 = if j = 0 then z0 else z1) (h0c : (conf 0 0).1.2 = (0 : Fin 2)) :
    Survey.ObliviousExploration.TerminatingGoal conf := by
  have hrule : ∀ (adv' : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2),
      (cfg 1).1 = (cfg 2).1 → (cfg 0).2 = 0 → ∀ i,
        TT.rule ((egoSystem a b 2 (Fin 2) 3).look adv' cfg i) = (0, .stay) :=
    fun adv' cfg h12 h0 i => TT.static_view adv' cfg i h12 h0 (fun j => hd _ _)
  have inv : ∀ t, (∀ j, (conf t j).1.1 = (conf 0 j).1.1) ∧ (conf t 0).1.2 = (0 : Fin 2) := by
    intro t
    induction t with
    | zero => exact ⟨fun _ => rfl, h0c⟩
    | succ t ih =>
      have h12 : (conf t 1).1.1 = (conf t 2).1.1 := by rw [ih.1, ih.1, h0p, h0p]; rfl
      have hr := hrule (adv t) (fun k => (conf t k).1) h12 ih.2
      refine ⟨fun j => ?_, ?_⟩
      · rw [hstep]
        by_cases hj : j ∈ sched t
        · simp only [step, hj, ↓reduceIte, halg, hr j]
          exact ih.1 j
        · simp only [step, hj, ↓reduceIte]; exact ih.1 j
      · rw [hstep]
        by_cases hj : (0 : Fin 3) ∈ sched t
        · simp only [step, hj, ↓reduceIte, halg, hr 0]; rfl
        · simp only [step, hj, ↓reduceIte]; exact ih.2
  have hlight : ∀ t j, (∃ t' < t, j ∈ sched t') → (conf t j).1.2 = (0 : Fin 2) := by
    intro t
    induction t with
    | zero => intro j ⟨t', ht', _⟩; omega
    | succ t ih =>
      intro j ⟨t', ht', hj'⟩
      have h12 : (conf t 1).1.1 = (conf t 2).1.1 := by
        rw [(inv t).1, (inv t).1, h0p, h0p]; rfl
      have hr := hrule (adv t) (fun k => (conf t k).1) h12 (inv t).2
      rw [hstep]
      by_cases hj : j ∈ sched t
      · simp only [step, hj, ↓reduceIte, halg, hr j]; rfl
      · simp only [step, hj, ↓reduceIte]
        have : t' ≠ t := fun h => hj (h ▸ hj')
        exact ih j ⟨t', by omega, hj'⟩
  obtain ⟨t0, -, h0'⟩ := hfair 0 0
  obtain ⟨t1, -, h1'⟩ := hfair 1 0
  obtain ⟨t2, -, h2'⟩ := hfair 2 0
  have hall : ∀ t, t0 + t1 + t2 + 1 ≤ t → ∀ j, (conf t j).1.2 = (0 : Fin 2) := by
    intro t ht j
    rcases TT.fin3 j with rfl | rfl | rfl
    · exact hlight t 0 ⟨t0, by omega, h0'⟩
    · exact hlight t 1 ⟨t1, by omega, h1'⟩
    · exact hlight t 2 ⟨t2, by omega, h2'⟩
  refine ⟨fun v => ?_, t0 + t1 + t2 + 1, fun t ht => funext fun j => ?_⟩
  · rcases hz v with rfl | rfl
    · exact ⟨0, 0, by show (conf 0 0).1.1 = _; rw [h0p]; rfl⟩
    · exact ⟨0, 1, by show (conf 0 1).1.1 = _; rw [h0p]; rfl⟩
  · exact Prod.ext (Prod.ext ((inv t).1 j |>.trans ((inv _).1 j).symm)
      ((hall t ht j).trans (hall _ le_rfl j).symm)) (Subsingleton.elim _ _)

open MobilityMatters.Assemble.GridEgo in
theorem TT.small_dist {a b : ℕ} (h3a : ¬ 3 ≤ a) (h3b : ¬ 3 ≤ b) (h22 : ¬ (a = 2 ∧ b = 2)) :
    ∀ v w : Fin a × Fin b, mNorm (gAx v - gAx w) ≤ 1 := by
  intro v u
  have := v.1.isLt; have := v.2.isLt; have := u.1.isLt; have := u.2.isLt
  simp only [mNorm, gAx, Prod.fst_sub, Prod.snd_sub]
  omega

theorem TT.small_cover {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h3a : ¬ 3 ≤ a) (h3b : ¬ 3 ≤ b)
    (h22 : ¬ (a = 2 ∧ b = 2)) :
    ∀ v : Fin a × Fin b, v = (⟨0, ha⟩, ⟨0, hb⟩) ∨ v = (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  by_cases h00 : x = 0 ∧ y = 0
  · left; obtain ⟨rfl, rfl⟩ := h00; rfl
  · right
    have hx' : x = a - 1 := by omega
    have hy' : y = b - 1 := by omega
    subst hx' hy'; rfl

/-! ### The program -/

/-- The designated placement: on a grid with a side of at least three, `A, B, C` on the first
three lines across that side, in a corner; on the `2 × 2` grid an L in three corners; on the grids
with at most two nodes, `A` on `(0, 0)` and the tower `B, C` on the far corner. -/
def TT.initPos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 3) : Fin a × Fin b :=
  if h : 3 ≤ a then (⟨i.val, by have := i.isLt; omega⟩, ⟨b - 1, by omega⟩)
  else if h' : 3 ≤ b then (⟨0, ha⟩, ⟨i.val, by have := i.isLt; omega⟩)
  else if h'' : a = 2 ∧ b = 2 then
    (⟨if i = 2 then 1 else 0, by split_ifs <;> omega⟩, ⟨if i = 0 then 0 else 1, by split_ifs <;> omega⟩)
  else if i = 0 then (⟨0, ha⟩, ⟨0, hb⟩) else (⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩)

/-- The designated lights: `A` shows `0`, `B` and `C` show `1`. -/
def TT.light (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1

open MobilityMatters.Assemble.GridEgo in
/-- **The program**: three robots, two colours, no other memory. -/
noncomputable def TT.prog : EgoProgram 2 1 where
  robots := 3
  initPos := TT.initPos
  init := 0
  initLight := 0
  startLights := TT.light
  compute := fun _ v => (0, TT.rule v)
  stopped := fun _ => False
  staysWhenStopped := fun _ _ h => h.elim

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem TT.real_start1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h3 : 3 ≤ a) :
    TT.Real a b (TT.P (TT.F1 a b h3 hb) 0 0 1)
      (fun i => ((TT.initPos a b ha hb i, TT.light i), (0 : Fin 1))) := by
  refine ⟨(TT.tour _).1, fun j => ?_⟩
  rcases TT.fin3 j with rfl | rfl | rfl <;>
    simp [TT.initPos, h3, gAx, TT.posX, TT.P, TT.F1, TT.posA, TT.posB, TT.posC, TT.light,
      TT.colX, TT.colB] <;> rfl

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem TT.real_start2 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h3 : ¬ 3 ≤ a) (h3' : 3 ≤ b) :
    TT.Real a b (TT.P (TT.F2 a b ha h3') 0 0 1)
      (fun i => ((TT.initPos a b ha hb i, TT.light i), (0 : Fin 1))) := by
  refine ⟨(TT.tour _).1, fun j => ?_⟩
  rcases TT.fin3 j with rfl | rfl | rfl <;>
    simp [TT.initPos, h3, h3', gAx, TT.posX, TT.P, TT.F2, TT.posA, TT.posB, TT.posC, TT.light,
      TT.colX, TT.colB] <;> rfl

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem TT.real_sq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h22 : a = 2 ∧ b = 2) :
    TT.Real a b TT.sq (fun i => ((TT.initPos a b ha hb i, TT.light i), (0 : Fin 1))) := by
  obtain ⟨rfl, rfl⟩ := h22
  refine ⟨(TT.sq_tour rfl rfl).1, fun j => ?_⟩
  rcases TT.fin3 j with rfl | rfl | rfl <;>
    simp [TT.initPos, gAx, TT.posX, TT.sq, TT.posA, TT.posB, TT.posC, TT.light, TT.colX,
      TT.colB, TT.turn, qRotInv] <;> rfl

/-- Three robots with at most two colours (no other memory) explore every admitted grid and stop, in the generated model of `grid_async_stop_chirality_phi2` ([Nagahama2022Grid] §4.3.3, Algorithm 8; the thin grids of GR4 included). -/
theorem threeRobotsTwoColours :
    ∃ alg : model_grid_async_stop_chirality_phi2.Algo, alg.1.team ≤ 3 ∧ alg.1.colours ≤ 2 ∧
      ∀ w, model_grid_async_stop_chirality_phi2.Solves alg w := by
  refine ⟨⟨⟨2, 1, TT.prog⟩, ⟨⟨by norm_num, rfl⟩, fun h => by cases h⟩⟩, le_rfl, le_rfl, ?_⟩
  intro w e h0 henv hs
  have hor : ∀ t i, (e.adv t i).Oriented := fun t i => henv.1 t i trivial
  have hnf : MobilityMatters.Common.NoFaults e := henv.2.2.1
  have hstep : ∀ t, e.conf (t + 1) = MobilityMatters.Common.step _
      (TT.prog.toAlgorithm w.a w.b 2) (e.sched t) (e.adv t) (e.conf t) := fun t => funext (hnf t)
  have hfair : ∀ r t, ∃ t' ≥ t, r ∈ e.sched t' := hs.1
  show Survey.ObliviousExploration.TerminatingGoal e.conf
  have ha := w.ha
  have hb := w.hb
  by_cases h3a : 3 ≤ w.a
  · obtain ⟨-, hv, hK⟩ := TT.tour (TT.F1 w.a w.b h3a hb)
    refine TT.goal_of _ hv hK _ (fun _ _ => rfl) e.conf e.sched e.adv hstep hfair hor ?_
    rw [h0]
    exact TT.real_start1 w.a w.b ha hb h3a
  · by_cases h3b : 3 ≤ w.b
    · obtain ⟨-, hv, hK⟩ := TT.tour (TT.F2 w.a w.b ha h3b)
      refine TT.goal_of _ hv hK _ (fun _ _ => rfl) e.conf e.sched e.adv hstep hfair hor ?_
      rw [h0]
      exact TT.real_start2 w.a w.b ha hb h3a h3b
    · by_cases h22 : w.a = 2 ∧ w.b = 2
      · obtain ⟨-, hv, hK⟩ := TT.sq_tour h22.1 h22.2
        refine TT.goal_of _ hv hK _ (fun _ _ => rfl) e.conf e.sched e.adv hstep hfair hor ?_
        rw [h0]
        exact TT.real_sq w.a w.b ha hb h22
      · refine TT.goal_static (a := w.a) (b := w.b) (TT.small_dist h3a h3b h22) (⟨0, ha⟩, ⟨0, hb⟩)
          (⟨w.a - 1, by omega⟩, ⟨w.b - 1, by omega⟩) (TT.small_cover ha hb h3a h3b h22) _
          (fun _ _ => rfl) e.conf e.sched e.adv hstep hfair ?_ ?_
        · intro j
          rw [h0]
          show TT.initPos w.a w.b w.ha w.hb j = _
          rcases TT.fin3 j with rfl | rfl | rfl <;> simp [TT.initPos, h3a, h3b, h22]
        · rw [h0]; rfl

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopChiralityPhi2
