module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopChiralityPhi2

@[expose] public section

/-!
# exploration-luminous/grid_async_stop_chirality_phi2: Nagahama2022Grid Algorithm 6 (two robots, three colours) explores every grid and stops under fair SSYNC

Subtask of hub task 769 (row `obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_0 (and the upper half of obligation_optimal_agents_grid_async_stop_chirality_phi2)` of the variant `grid_async_stop_chirality_phi2`).
Source: [Nagahama2022Grid] §4.3.1 (PDF p. 16), Algorithm 6, Fig. 12: two robots, three colours, φ = 2, common chirality, ASYNC (hence fair SSYNC).  Statement fixed by the stub; only the proof is open.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopChiralityPhi2

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models

/-!
## Status

| source | Lean name | status |
|---|---|---|
| [Nagahama2022Grid] §4.3.1 (PDF p. 16): two robots, three colours, `φ = 2`, common chirality, terminating exploration of every grid (upper bound of row `obligation_Nagahama2022Grid_grid_async_stop_chirality_phi2_0`, upper half of `obligation_optimal_agents_grid_async_stop_chirality_phi2`) | `twoRobotsThreeColours` | PROVED in the generated model (all grids `a, b ≥ 1`, GR4), witness not the paper's Algorithm 6 (see below) |
| the rule (lights only, local names, rotation frames) | `TR.rule`, `TR.ruleA`, `TR.ruleB`, `TR.prog` | definitions |
| what a robot computes through any rotation frame; at most one robot enabled | `TR.robot`, `TR.out_en`, `TR.out_other` | PROVED |
| one round under any activated set (inactive or disabled robots keep node and light) | `TR.round` | PROVED |
| fairness activates the enabled robot | `TR.progress` | PROVED |
| the sweep covers every node and ends in a configuration with no enabled robot | `TR.tour` | PROVED |
| the 1 × 1 grid (a tower; the lights settle after each robot's first activation) | `TR.goal_one` | PROVED |
| [Nagahama2022Grid] Algorithm 6 itself (its rule set and Fig. 12) | — | NOT FORMALISED (not needed for the existential statement) |

**The witness is not the paper's Algorithm 6.**  The statement is an existence statement over
the model's algorithms; the source is an independent witness.  The Lean witness is our own
sequential algorithm with the same resources (two robots, three colours, `φ = 2`, common
chirality, lights the only memory): robot `A` shows `0` or `2`, robot `B` shows `1`; they stand on
neighbouring lines and sweep two lines at a time, one robot moving per step (described below).
Its proof does not depend on Algorithm 6, whose correctness the source argues by figures only.

Deviations of the model used (audit #243, engine findings cited, not re-reported):
* GR-async: `scheduler = async` is fair SSYNC with atomic Look-Compute-Move rounds; the proof
  covers every fair round schedule and every choice of rotation frames per robot and round, not
  the paper's ASYNC with interleaved phases.
* GR3 (fixed, hub task #1513): the compute does not read the sides; the designated start
  (`TR.initPos`) depends on them (on a grid of one row the pair stands along the row).
* GR4: every grid with `a, b ≥ 1` is covered, wider than the source's `m ≥ 2, n ≥ 3`; on the
  `1 × 1` grid the two robots form a tower from the start.
* G1: the goal is "every node visited and the configuration eventually constant"; the run ends
  in a configuration in which no robot is enabled (a fixed point of the abstract move).
* Towers: they occur only on the `1 × 1` grid; elsewhere the two robots never share a node, and a
  robot reads its own light as the single colour on its node (GR-self does not arise).
-/

/-! ### The algorithm: a pair of robots sweeping two lines at a time

Robot `A` (light `0` or `2`) and robot `B` (light `1`) stand on two neighbouring lines.  With
`n` the unit from `A` to `B`, the pair travels along `t = turn c n` (a left quarter turn of `n`
when `A` shows `0`, a right one when it shows `2`; the common chirality makes this well
defined).  `A` steps forward (`adj → diag`), then `B` follows (`diag → adj`).  When `A` sees the
wall ahead, `B` steps away to the next line (`adj → str`) and `A` follows it, switching its light
`0 ↔ 2` (`str → adj`), so the pair runs back along the next two lines.  When `B` is on the last
line and `A` sees the wall ahead, no robot is enabled.  In every reachable configuration at most
one robot is enabled. -/

/-- The phases of the pair. -/
inductive TR.Ph
  | adj | diag | str

/-- An abstract state: the node `p` of `A`, the unit `n` from `A`'s line to `B`'s line, the
light `c` of `A`, the phase. -/
structure TR.St where
  p : ℤ × ℤ
  n : ℤ × ℤ
  c : Fin 3
  ph : TR.Ph

open MobilityMatters.Assemble.GridEgo in
/-- The direction of travel: a left quarter turn for light `0`, a right one otherwise. -/
def TR.turn (c : Fin 3) (u : ℤ × ℤ) : ℤ × ℤ := if c = 0 then qRot u else qRotInv u

/-- The light switch of `A` at a change of line. -/
def TR.swp (c : Fin 3) : Fin 3 := if c = 0 then 2 else 0

/-- The axial coordinates of the nodes of the `a × b` grid. -/
def TR.InG (a b : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < a ∧ 0 ≤ z.2 ∧ z.2 < b

/-- The node of `B`. -/
def TR.posB (s : TR.St) : ℤ × ℤ :=
  match s.ph with
  | .adj => s.p + s.n
  | .diag => s.p + s.n - TR.turn s.c s.n
  | .str => s.p + s.n + s.n

/-- The node of robot `i` (`0 = A`, `1 = B`). -/
def TR.posX (s : TR.St) (i : Fin 2) : ℤ × ℤ := if i = 0 then s.p else TR.posB s

/-- The light of robot `i`. -/
def TR.colX (s : TR.St) (i : Fin 2) : Fin 3 := if i = 0 then s.c else 1

open Classical in
/-- The enabled robot. -/
noncomputable def TR.en (a b : ℕ) (s : TR.St) : Fin 2 :=
  match s.ph with
  | .adj => if TR.InG a b (s.p + TR.turn s.c s.n) then 0 else 1
  | .diag => 1
  | .str => 0

open Classical in
/-- The abstract move (a terminal state is a fixed point). -/
noncomputable def TR.nxt (a b : ℕ) (s : TR.St) : TR.St :=
  match s.ph with
  | .adj => if TR.InG a b (s.p + TR.turn s.c s.n) then ⟨s.p + TR.turn s.c s.n, s.n, s.c, .diag⟩
      else if TR.InG a b (s.p + s.n + s.n) then ⟨s.p, s.n, s.c, .str⟩ else s
  | .diag => ⟨s.p, s.n, s.c, .adj⟩
  | .str => ⟨s.p + s.n, s.n, TR.swp s.c, .adj⟩

open Classical in
/-- The output of robot `i` in global terms: new light and global displacement. -/
noncomputable def TR.out (a b : ℕ) (s : TR.St) (i : Fin 2) : Fin 3 × Option (ℤ × ℤ) :=
  if i = 0 then
    match s.ph with
    | .adj => if TR.InG a b (s.p + TR.turn s.c s.n) then (s.c, some (TR.turn s.c s.n))
        else (s.c, none)
    | .diag => (s.c, none)
    | .str => (TR.swp s.c, some s.n)
  else
    match s.ph with
    | .adj => if ¬ TR.InG a b (s.p + s.n + TR.turn s.c s.n) ∧ TR.InG a b (s.p + s.n + s.n)
        then (1, some s.n) else (1, none)
    | .diag => (1, some (TR.turn s.c s.n))
    | .str => (1, none)

open Classical in
theorem TR.nxt_adj (a b : ℕ) (p n : ℤ × ℤ) (c : Fin 3) :
    TR.nxt a b ⟨p, n, c, .adj⟩ = if TR.InG a b (p + TR.turn c n) then ⟨p + TR.turn c n, n, c, .diag⟩
      else if TR.InG a b (p + n + n) then ⟨p, n, c, .str⟩ else ⟨p, n, c, .adj⟩ := rfl

/-- The invariant of the reachable states. -/
def TR.Inv (a b : ℕ) (s : TR.St) : Prop :=
  (s.n = (1, 0) ∨ s.n = (0, 1)) ∧ (s.c = 0 ∨ s.c = 2) ∧ TR.InG a b s.p ∧ TR.InG a b (TR.posB s)

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
/-- The rule of `A` (own light `c`). -/
noncomputable def TR.ruleA (c : Fin 3) (v : HopView (ℤ × ℤ) (Fin 3)) : Fin 3 × RobotAct (ℤ × ℤ) :=
  if h : ∃ u : ℤ × ℤ, mNorm u = 1 ∧ v.colours u = {1} then
    if TR.turn c h.choose ∈ v.visible then (c, .step (TR.turn c h.choose)) else (c, .stay)
  else if h2 : ∃ u : ℤ × ℤ, mNorm u = 1 ∧ v.colours (u + u) = {1} then
    (TR.swp c, .step h2.choose)
  else (c, .stay)

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
/-- The rule of `B`. -/
noncomputable def TR.ruleB (v : HopView (ℤ × ℤ) (Fin 3)) : Fin 3 × RobotAct (ℤ × ℤ) :=
  if h : ∃ q : (ℤ × ℤ) × Fin 3, mNorm q.1 = 1 ∧ q.2 ≠ 1 ∧ v.colours q.1 = {q.2} then
    if TR.turn h.choose.2 (-h.choose.1) ∉ v.visible ∧ -h.choose.1 ∈ v.visible
    then (1, .step (-h.choose.1)) else (1, .stay)
  else if h2 : ∃ q : (ℤ × ℤ) × Fin 3, mNorm q.1 = 1 ∧ q.2 ≠ 1 ∧
      v.colours (TR.turn q.2 q.1 - q.1) = {q.2} then
    (1, .step (TR.turn h2.choose.2 h2.choose.1))
  else (1, .stay)

open MobilityMatters.Graphs in
/-- **The rule** (the light is the only memory). -/
noncomputable def TR.rule (v : HopView (ℤ × ℤ) (Fin 3)) : Fin 3 × RobotAct (ℤ × ℤ) :=
  if v.colours 0 = {1} then TR.ruleB v
  else if v.colours 0 = {0} then TR.ruleA 0 v
  else if v.colours 0 = {2} then TR.ruleA 2 v
  else (0, .stay)

/-! ### Unit vectors -/

open MobilityMatters.Assemble.GridEgo in
theorem TR.unit_cases {u : ℤ × ℤ} (h : mNorm u = 1) :
    u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) := by
  obtain ⟨x, y⟩ := u
  simp only [mNorm] at h
  simp only [Prod.mk.injEq]
  omega

open MobilityMatters.Assemble.GridEgo in
theorem TR.facts {u m : ℤ × ℤ} (hu : mNorm u = 1) (hm : mNorm m = 1) (c : Fin 3) :
    u ≠ 0 ∧ m + m ≠ u ∧ m + m ≠ 0 ∧ TR.turn c m - m ≠ u ∧ TR.turn c m - m ≠ u + u ∧
      TR.turn c m - m ≠ 0 ∧ m - TR.turn c m ≠ u ∧ m - TR.turn c m ≠ u + u := by
  rcases TR.unit_cases hu with rfl | rfl | rfl | rfl <;>
    rcases TR.unit_cases hm with rfl | rfl | rfl | rfl <;>
    by_cases hc : c = 0 <;> simp [TR.turn, hc, qRot, qRotInv]

open MobilityMatters.Assemble.GridEgo in
theorem TR.mNorm_turn {u : ℤ × ℤ} (hu : mNorm u = 1) (c : Fin 3) : mNorm (TR.turn c u) = 1 := by
  rcases TR.unit_cases hu with rfl | rfl | rfl | rfl <;>
    by_cases hc : c = 0 <;> simp [TR.turn, hc, qRot, qRotInv, mNorm]

open MobilityMatters.Assemble.GridEgo in
theorem TR.mNorm_neg (u : ℤ × ℤ) : mNorm (-u) = mNorm u := by
  obtain ⟨x, y⟩ := u; simp [mNorm]

theorem TR.turn_sub_inj (c : Fin 3) {m m' : ℤ × ℤ}
    (h : TR.turn c m' - m' = TR.turn c m - m) : m' = m := by
  obtain ⟨x, y⟩ := m; obtain ⟨x', y'⟩ := m'
  by_cases hc : c = 0 <;>
    simp [TR.turn, hc, MobilityMatters.Assemble.GridEgo.qRot,
      MobilityMatters.Assemble.GridEgo.qRotInv, Prod.ext_iff] at h ⊢ <;> omega

theorem TR.double_inj {u w : ℤ × ℤ} (h : w + w = u + u) : w = u := by
  obtain ⟨x, y⟩ := u; obtain ⟨x', y'⟩ := w
  simp [Prod.ext_iff] at h ⊢; omega

open MobilityMatters.Assemble.GridEgo in
theorem TR.fwd_turn {f : GFrame} (hf : f.Oriented) (c : Fin 3) (u : ℤ × ℤ) :
    f.fwd (TR.turn c u) = TR.turn c (f.fwd u) := by
  have hm : f.mirror = false := hf
  have hinv : ∀ k : ℕ, ∀ v, qRot^[k] (qRotInv v) = qRotInv (qRot^[k] v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', ih, GFrame.qRot_qRotInv, Function.iterate_succ_apply',
        GFrame.qRotInv_qRot]
  simp only [GFrame.fwd, hm, Bool.false_eq_true, ↓reduceIte, TR.turn]
  split_ifs
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  · exact hinv _ _

/-! ### Local evaluation of the rule -/

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TR.rule_A {v : HopView (ℤ × ℤ) (Fin 3)} {c : Fin 3} (hc : c = 0 ∨ c = 2) {G : ℤ × ℤ}
    (hv : ∀ δ, v.colours δ = if δ = 0 then {c} else if δ = G then {1} else 0) :
    TR.rule v = TR.ruleA c v := by
  have h0 : v.colours 0 = {c} := by rw [hv, ite_eq_left rfl]
  unfold TR.rule
  rw [h0]
  rcases hc with rfl | rfl <;> simp

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TR.rule_B {v : HopView (ℤ × ℤ) (Fin 3)} {c : Fin 3} {G : ℤ × ℤ}
    (hv : ∀ δ, v.colours δ = if δ = 0 then {1} else if δ = G then {c} else 0) :
    TR.rule v = TR.ruleB v := by
  have h0 : v.colours 0 = {1} := by rw [hv, ite_eq_left rfl]
  unfold TR.rule
  rw [h0, ite_eq_left rfl]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TR.ruleA_unit {v : HopView (ℤ × ℤ) (Fin 3)} {c : Fin 3} (hc : c ≠ 1) {G : ℤ × ℤ}
    (hG : mNorm G = 1)
    (hv : ∀ δ, v.colours δ = if δ = 0 then {c} else if δ = G then {1} else 0) :
    TR.ruleA c v = if TR.turn c G ∈ v.visible then (c, .step (TR.turn c G)) else (c, .stay) := by
  have hex : ∃ u : ℤ × ℤ, mNorm u = 1 ∧ v.colours u = {1} :=
    ⟨G, hG, by rw [hv, ite_eq_right (TR.facts hG hG 0).1, ite_eq_left rfl]⟩
  have hch : hex.choose = G := by
    obtain ⟨h1, h2⟩ := hex.choose_spec
    rw [hv] at h2
    split_ifs at h2 with ha hb
    · exact absurd (Multiset.singleton_inj.mp h2) hc
    · exact hb
    · exact absurd h2.symm (Multiset.singleton_ne_zero _)
  unfold TR.ruleA
  rw [dite_eq_left hex, hch]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TR.ruleA_two {v : HopView (ℤ × ℤ) (Fin 3)} {c : Fin 3} {u : ℤ × ℤ}
    (hu : mNorm u = 1)
    (hv : ∀ δ, v.colours δ = if δ = 0 then {c} else if δ = u + u then {1} else 0) :
    TR.ruleA c v = (TR.swp c, .step u) := by
  have hn : ¬ ∃ w : ℤ × ℤ, mNorm w = 1 ∧ v.colours w = {1} := by
    rintro ⟨w, hw, h⟩
    rw [hv, ite_eq_right (TR.facts hw hw 0).1, ite_eq_right (TR.facts hw hu 0).2.1.symm] at h
    exact Multiset.singleton_ne_zero _ h.symm
  have hex : ∃ w : ℤ × ℤ, mNorm w = 1 ∧ v.colours (w + w) = {1} :=
    ⟨u, hu, by rw [hv, ite_eq_right (TR.facts hu hu 0).2.2.1, ite_eq_left rfl]⟩
  have hch : hex.choose = u := by
    obtain ⟨h1, h2⟩ := hex.choose_spec
    rw [hv] at h2
    split_ifs at h2 with ha hb
    · exact absurd ha (TR.facts h1 h1 0).2.2.1
    · exact TR.double_inj hb
    · exact absurd h2.symm (Multiset.singleton_ne_zero _)
  unfold TR.ruleA
  rw [dite_eq_right hn, dite_eq_left hex, hch]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TR.ruleA_diag {v : HopView (ℤ × ℤ) (Fin 3)} {c c' : Fin 3} {m : ℤ × ℤ}
    (hm : mNorm m = 1)
    (hv : ∀ δ, v.colours δ = if δ = 0 then {c} else if δ = m - TR.turn c' m then {1} else 0) :
    TR.ruleA c v = (c, .stay) := by
  have hn : ¬ ∃ w : ℤ × ℤ, mNorm w = 1 ∧ v.colours w = {1} := by
    rintro ⟨w, hw, h⟩
    rw [hv, ite_eq_right (TR.facts hw hw 0).1, ite_eq_right (TR.facts hw hm c').2.2.2.2.2.2.1.symm] at h
    exact Multiset.singleton_ne_zero _ h.symm
  have hn2 : ¬ ∃ w : ℤ × ℤ, mNorm w = 1 ∧ v.colours (w + w) = {1} := by
    rintro ⟨w, hw, h⟩
    rw [hv, ite_eq_right (TR.facts hw hw 0).2.2.1, ite_eq_right (TR.facts hw hm c').2.2.2.2.2.2.2.symm] at h
    exact Multiset.singleton_ne_zero _ h.symm
  unfold TR.ruleA
  rw [dite_eq_right hn, dite_eq_right hn2]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TR.ruleB_unit {v : HopView (ℤ × ℤ) (Fin 3)} {c : Fin 3} (hc : c ≠ 1) {G : ℤ × ℤ}
    (hG : mNorm G = 1)
    (hv : ∀ δ, v.colours δ = if δ = 0 then {1} else if δ = G then {c} else 0) :
    TR.ruleB v = if TR.turn c (-G) ∉ v.visible ∧ -G ∈ v.visible then (1, .step (-G))
      else (1, .stay) := by
  have hex : ∃ q : (ℤ × ℤ) × Fin 3, mNorm q.1 = 1 ∧ q.2 ≠ 1 ∧ v.colours q.1 = {q.2} :=
    ⟨(G, c), hG, hc, by rw [hv, ite_eq_right (TR.facts hG hG 0).1, ite_eq_left rfl]⟩
  have hch : hex.choose = (G, c) := by
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    rw [hv] at h3
    split_ifs at h3 with ha hb
    · exact absurd ha (TR.facts h1 h1 0).1
    · exact Prod.ext hb (Multiset.singleton_inj.mp h3).symm
    · exact absurd h3.symm (Multiset.singleton_ne_zero _)
  unfold TR.ruleB
  rw [dite_eq_left hex, hch]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TR.ruleB_diag {v : HopView (ℤ × ℤ) (Fin 3)} {c : Fin 3} (hc : c ≠ 1) {m : ℤ × ℤ}
    (hm : mNorm m = 1)
    (hv : ∀ δ, v.colours δ = if δ = 0 then {1} else if δ = TR.turn c m - m then {c} else 0) :
    TR.ruleB v = (1, .step (TR.turn c m)) := by
  have hn : ¬ ∃ q : (ℤ × ℤ) × Fin 3, mNorm q.1 = 1 ∧ q.2 ≠ 1 ∧ v.colours q.1 = {q.2} := by
    rintro ⟨q, h1, h2, h3⟩
    rw [hv, ite_eq_right (TR.facts h1 h1 0).1, ite_eq_right (TR.facts h1 hm c).2.2.2.1.symm] at h3
    exact Multiset.singleton_ne_zero _ h3.symm
  have hex : ∃ q : (ℤ × ℤ) × Fin 3, mNorm q.1 = 1 ∧ q.2 ≠ 1 ∧
      v.colours (TR.turn q.2 q.1 - q.1) = {q.2} :=
    ⟨(m, c), hm, hc, by rw [hv, ite_eq_right (TR.facts hm hm c).2.2.2.2.2.1, ite_eq_left rfl]⟩
  have hch : hex.choose = (m, c) := by
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    rw [hv] at h3
    split_ifs at h3 with ha hb
    · exact absurd ha (TR.facts h1 h1 hex.choose.2).2.2.2.2.2.1
    · have hcc : hex.choose.2 = c := (Multiset.singleton_inj.mp h3).symm
      rw [hcc] at hb
      exact Prod.ext (TR.turn_sub_inj c hb) hcc
    · exact absurd h3.symm (Multiset.singleton_ne_zero _)
  unfold TR.ruleB
  rw [dite_eq_right hn, dite_eq_left hex, hch]

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo Classical in
theorem TR.ruleB_two {v : HopView (ℤ × ℤ) (Fin 3)} {c : Fin 3} {u : ℤ × ℤ}
    (hu : mNorm u = 1)
    (hv : ∀ δ, v.colours δ = if δ = 0 then {1} else if δ = u + u then {c} else 0) :
    TR.ruleB v = (1, .stay) := by
  have hn : ¬ ∃ q : (ℤ × ℤ) × Fin 3, mNorm q.1 = 1 ∧ q.2 ≠ 1 ∧ v.colours q.1 = {q.2} := by
    rintro ⟨q, h1, h2, h3⟩
    rw [hv, ite_eq_right (TR.facts h1 h1 0).1, ite_eq_right (TR.facts h1 hu 0).2.1.symm] at h3
    exact Multiset.singleton_ne_zero _ h3.symm
  have hn2 : ¬ ∃ q : (ℤ × ℤ) × Fin 3, mNorm q.1 = 1 ∧ q.2 ≠ 1 ∧
      v.colours (TR.turn q.2 q.1 - q.1) = {q.2} := by
    rintro ⟨q, h1, h2, h3⟩
    rw [hv, ite_eq_right (TR.facts h1 h1 q.2).2.2.2.2.2.1,
      ite_eq_right (TR.facts hu h1 q.2).2.2.2.2.1] at h3
    exact Multiset.singleton_ne_zero _ h3.symm
  unfold TR.ruleB
  rw [dite_eq_right hn, dite_eq_right hn2]

/-! ### The egocentric view of two robots -/

theorem TR.fin2_map {α : Type*} (P : Fin 2 → Prop) [DecidablePred P] (g : Fin 2 → α) :
    (Finset.univ.filter P).val.map g = (if P 0 then {g 0} else 0) + (if P 1 then {g 1} else 0) := by
  have : (Finset.univ : Finset (Fin 2)).val = {0, 1} := rfl
  rw [Finset.filter_val, this]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> simp [h0, h1, Multiset.filter_singleton]

open MobilityMatters.Assemble.GridEgo in
theorem TR.view_cols {a b : ℕ} (adv : Fin 2 → GFrame) (cfg : Fin 2 → (Fin a × Fin b) × Fin 3)
    (i : Fin 2) (δ : ℤ × ℤ) :
    (egoView a b 2 adv cfg i).colours δ =
      (if mNorm (gAx (cfg 0).1 - gAx (cfg i).1) ≤ 2 ∧
          (adv i).fwd (gAx (cfg 0).1 - gAx (cfg i).1) = δ then {(cfg 0).2} else 0) +
      (if mNorm (gAx (cfg 1).1 - gAx (cfg i).1) ≤ 2 ∧
          (adv i).fwd (gAx (cfg 1).1 - gAx (cfg i).1) = δ then {(cfg 1).2} else 0) :=
  TR.fin2_map _ _

open MobilityMatters.Assemble.GridEgo in
theorem TR.cols0 {a b : ℕ} (adv : Fin 2 → GFrame) (cfg : Fin 2 → (Fin a × Fin b) × Fin 3)
    {g : ℤ × ℤ} (hg : gAx (cfg 1).1 - gAx (cfg 0).1 = g) (hg0 : g ≠ 0) (hg2 : mNorm g ≤ 2) (δ : ℤ × ℤ) :
    (egoView a b 2 adv cfg 0).colours δ =
      if δ = 0 then {(cfg 0).2} else if δ = (adv 0).fwd g then {(cfg 1).2} else 0 := by
  rw [TR.view_cols, hg, sub_self, GFrame.fwd_zero]
  have hf : (adv 0).fwd g ≠ 0 := fun h =>
    hg0 (GFrame.fwd_injective _ (h.trans (GFrame.fwd_zero _).symm))
  by_cases h : δ = 0
  · subst h; simp [mNorm, hf]
  · by_cases h' : δ = (adv 0).fwd g
    · subst h'; simp [hg2, hf, Ne.symm hf]
    · simp [h, h', Ne.symm h, Ne.symm h']

open MobilityMatters.Assemble.GridEgo in
theorem TR.cols1 {a b : ℕ} (adv : Fin 2 → GFrame) (cfg : Fin 2 → (Fin a × Fin b) × Fin 3)
    {g : ℤ × ℤ} (hg : gAx (cfg 0).1 - gAx (cfg 1).1 = g) (hg0 : g ≠ 0) (hg2 : mNorm g ≤ 2) (δ : ℤ × ℤ) :
    (egoView a b 2 adv cfg 1).colours δ =
      if δ = 0 then {(cfg 1).2} else if δ = (adv 1).fwd g then {(cfg 0).2} else 0 := by
  rw [TR.view_cols, hg, sub_self, GFrame.fwd_zero]
  have hf : (adv 1).fwd g ≠ 0 := fun h =>
    hg0 (GFrame.fwd_injective _ (h.trans (GFrame.fwd_zero _).symm))
  by_cases h : δ = 0
  · subst h; simp [mNorm, hf]
  · by_cases h' : δ = (adv 1).fwd g
    · subst h'; simp [hg2, hf, Ne.symm hf]
    · simp [h, h', Ne.symm h, Ne.symm h']

/-- The node at axial coordinates inside the grid. -/
def TR.nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : TR.InG a b z) : Fin a × Fin b :=
  (⟨z.1.toNat, by unfold TR.InG at h; omega⟩, ⟨z.2.toNat, by unfold TR.InG at h; omega⟩)

open MobilityMatters.Assemble.GridEgo in
theorem TR.gAx_nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : TR.InG a b z) : gAx (TR.nodeAt z h) = z := by
  obtain ⟨x, y⟩ := z
  unfold TR.InG at h
  simp only [gAx, TR.nodeAt, Prod.mk.injEq]
  constructor <;> simp <;> omega

open MobilityMatters.Assemble.GridEgo in
theorem TR.InG_gAx {a b : ℕ} (w : Fin a × Fin b) : TR.InG a b (gAx w) := by
  have h1 := w.1.isLt; have h2 := w.2.isLt
  simp only [gAx, TR.InG]; omega

open MobilityMatters.Assemble.GridEgo in
theorem TR.vis {a b : ℕ} (adv : Fin 2 → GFrame) (cfg : Fin 2 → (Fin a × Fin b) × Fin 3)
    (i : Fin 2) (s : ℤ × ℤ) (hs : mNorm s ≤ 2) :
    (adv i).fwd s ∈ (egoView a b 2 adv cfg i).visible ↔ TR.InG a b (gAx (cfg i).1 + s) := by
  constructor
  · rintro ⟨w, -, hw⟩
    have h := GFrame.fwd_injective _ hw
    rw [show gAx (cfg i).1 + s = gAx w by rw [← h]; abel]
    exact TR.InG_gAx w
  · intro h
    refine ⟨TR.nodeAt _ h, ?_, ?_⟩ <;> rw [TR.gAx_nodeAt, add_sub_cancel_left]
    exact hs

open MobilityMatters.Assemble.GridEgo MobilityMatters.Graphs in
theorem TR.move_step {a b : ℕ} (adv : Fin 2 → GFrame) (cfg : Fin 2 → (Fin a × Fin b) × Fin 3)
    (i : Fin 2) (d : ℤ × ℤ) (hd : mNorm d = 1) (hin : TR.InG a b (gAx (cfg i).1 + d)) :
    gAx ((egoSystem a b 2 (Fin 3) 2).move adv cfg i (.step ((adv i).fwd d))) = gAx (cfg i).1 + d := by
  have hw0 : gAx (TR.nodeAt _ hin) - gAx (cfg i).1 = d := by rw [TR.gAx_nodeAt, add_sub_cancel_left]
  have hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (cfg i).1) = 1 ∧
      (adv i).fwd (gAx w - gAx (cfg i).1) = (adv i).fwd d :=
    ⟨_, by rw [hw0]; exact hd, by rw [hw0]⟩
  show gAx (dite _ _ _) = _
  rw [dite_eq_left hex]
  have hs := (Classical.choose_spec hex).2
  have h' : gAx (Classical.choose hex) - gAx (cfg i).1 = d := GFrame.fwd_injective _ hs
  exact sub_eq_iff_eq_add'.mp h'

/-! ### One robot, one round -/

open MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo in
/-- The action in a frame. -/
def TR.actOf (f : GFrame) : Option (ℤ × ℤ) → RobotAct (ℤ × ℤ)
  | none => .stay
  | some d => .step (f.fwd d)

theorem TR.geo {a b : ℕ} {p n : ℤ × ℤ} {c : Fin 3} (hn : n = (1, 0) ∨ n = (0, 1))
    (hc : c = 0 ∨ c = 2) (hp : TR.InG a b p) :
    (TR.InG a b (p + n) → (TR.InG a b (p + TR.turn c n) ↔ TR.InG a b (p + n + TR.turn c n))) ∧
    (TR.InG a b (p + n - TR.turn c n) → TR.InG a b (p + n)) ∧
    (TR.InG a b (p + n + n) → TR.InG a b (p + n)) := by
  obtain ⟨x, y⟩ := p
  rcases hn with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [TR.turn, MobilityMatters.Assemble.GridEgo.qRot,
      MobilityMatters.Assemble.GridEgo.qRotInv, TR.InG] at hp ⊢ <;> omega

open MobilityMatters.Assemble.GridEgo in
theorem TR.unit_n {s : TR.St} {a b : ℕ} (h : TR.Inv a b s) : mNorm s.n = 1 := by
  rcases h.1 with h | h <;> rw [h] <;> rfl

theorem TR.c_ne {s : TR.St} {a b : ℕ} (h : TR.Inv a b s) : s.c ≠ 1 := by
  rcases h.2.1 with h | h <;> rw [h] <;> decide

open MobilityMatters.Assemble.GridEgo in
/-- **The bridge**: what each robot computes, through any rotation frame. -/
theorem TR.robot {a b : ℕ} {s : TR.St} (hinv : TR.Inv a b s) (adv : Fin 2 → GFrame)
    (cfg : Fin 2 → (Fin a × Fin b) × Fin 3) (hpos : ∀ j, gAx (cfg j).1 = TR.posX s j)
    (hcol : ∀ j, (cfg j).2 = TR.colX s j) (i : Fin 2) (hor : (adv i).Oriented) :
    TR.rule (egoView a b 2 adv cfg i) = ((TR.out a b s i).1, TR.actOf (adv i) (TR.out a b s i).2) := by
  have un := TR.unit_n hinv
  have hc1 := TR.c_ne hinv
  have hc02 := hinv.2.1
  have hp0 : gAx (cfg 0).1 = s.p := by rw [hpos]; rfl
  have hp1 : gAx (cfg 1).1 = TR.posB s := by rw [hpos]; rfl
  have hc0 : (cfg 0).2 = s.c := by rw [hcol]; rfl
  have hc1' : (cfg 1).2 = 1 := by rw [hcol]; rfl
  have ufn : mNorm ((adv i).fwd s.n) = 1 := by rw [GFrame.mNorm_fwd]; exact un
  have ut : mNorm (TR.turn s.c s.n) = 1 := TR.mNorm_turn un _
  obtain ⟨p, n, c, ph⟩ := s
  simp only at un hc1 hc02 hp0 hc0 ufn ut
  fin_cases i
  · -- robot A
    simp only [Fin.zero_eta, Fin.isValue] at hor ufn ⊢
    cases ph with
    | adj =>
      have hg : gAx (cfg 1).1 - gAx (cfg 0).1 = n := by rw [hp1, hp0]; simp [TR.posB]
      have hv := TR.cols0 adv cfg hg (TR.facts un un 0).1 (by omega)
      rw [hc0, hc1'] at hv
      rw [TR.rule_A hc02 hv, TR.ruleA_unit hc1 ufn hv, ← TR.fwd_turn hor,
        TR.vis adv cfg 0 _ (by omega), hp0]
      simp only [TR.out]
      split_ifs <;> rfl
    | diag =>
      have hg : gAx (cfg 1).1 - gAx (cfg 0).1 = n - TR.turn c n := by
        rw [hp1, hp0]; simp only [TR.posB]; abel
      have hg0 := (TR.facts un un c).2.2.2.2.2.2.2
      have hv := TR.cols0 adv cfg hg (fun h => (TR.facts un un c).2.2.2.2.2.1 (by
        rw [show TR.turn c n - n = -(n - TR.turn c n) by abel, h, neg_zero])) (by
        rcases TR.unit_cases un with rfl | rfl | rfl | rfl <;> by_cases hc : c = 0 <;>
          simp [TR.turn, hc, qRot, qRotInv, mNorm])
      rw [hc0, hc1', GFrame.fwd_sub, TR.fwd_turn hor] at hv
      rw [TR.rule_A hc02 hv, TR.ruleA_diag ufn hv]
      simp [TR.out, TR.actOf]
    | str =>
      have hg : gAx (cfg 1).1 - gAx (cfg 0).1 = n + n := by
        rw [hp1, hp0]; simp only [TR.posB]; abel
      have hv := TR.cols0 adv cfg hg (TR.facts un un 0).2.2.1 (by
        rcases TR.unit_cases un with rfl | rfl | rfl | rfl <;> simp [mNorm])
      rw [hc0, hc1', GFrame.fwd_add] at hv
      rw [TR.rule_A hc02 hv, TR.ruleA_two ufn hv]
      simp [TR.out, TR.actOf]
  · -- robot B
    simp only [Fin.mk_one, Fin.isValue] at hor ufn ⊢
    have hfn : mNorm (-(adv 1).fwd n) = 1 := by rw [TR.mNorm_neg]; exact ufn
    cases ph with
    | adj =>
      have hg : gAx (cfg 0).1 - gAx (cfg 1).1 = -n := by rw [hp1, hp0]; simp [TR.posB]
      have hv := TR.cols1 adv cfg hg (by rw [neg_ne_zero]; exact (TR.facts un un 0).1)
        (by rw [TR.mNorm_neg]; omega)
      rw [hc0, hc1', GFrame.fwd_neg] at hv
      rw [TR.rule_B hv, TR.ruleB_unit hc1 hfn hv, neg_neg, ← TR.fwd_turn hor,
        TR.vis adv cfg 1 _ (by omega), TR.vis adv cfg 1 _ (by omega), hp1]
      simp only [TR.out, TR.posB, Fin.isValue, one_ne_zero, ite_false]
      by_cases hq : ¬ TR.InG a b (p + n + TR.turn c n) ∧ TR.InG a b (p + n + n)
      · simp [hq, TR.actOf]
      · simp only [hq, ite_false]
        simp only [TR.actOf]
    | diag =>
      have hg : gAx (cfg 0).1 - gAx (cfg 1).1 = TR.turn c n - n := by
        rw [hp1, hp0]; simp only [TR.posB]; abel
      have hv := TR.cols1 adv cfg hg (TR.facts un un c).2.2.2.2.2.1 (by
        rcases TR.unit_cases un with rfl | rfl | rfl | rfl <;> by_cases hc : c = 0 <;>
          simp [TR.turn, hc, qRot, qRotInv, mNorm])
      rw [hc0, hc1', GFrame.fwd_sub, TR.fwd_turn hor] at hv
      rw [TR.rule_B hv, TR.ruleB_diag hc1 ufn hv]
      simp [TR.out, TR.actOf, TR.fwd_turn hor]
    | str =>
      have hg : gAx (cfg 0).1 - gAx (cfg 1).1 = -n + -n := by
        rw [hp1, hp0]; simp only [TR.posB]; abel
      have hv := TR.cols1 adv cfg hg (by
        rw [← neg_add, neg_ne_zero]; exact (TR.facts un un 0).2.2.1) (by
        rcases TR.unit_cases un with rfl | rfl | rfl | rfl <;> simp [mNorm])
      rw [hc0, hc1', GFrame.fwd_add, GFrame.fwd_neg] at hv
      rw [TR.rule_B hv, TR.ruleB_two hfn hv]
      simp [TR.out, TR.actOf]

/-! ### The abstract step -/

theorem TR.inv_nxt {a b : ℕ} {s : TR.St} (h : TR.Inv a b s) : TR.Inv a b (TR.nxt a b s) := by
  obtain ⟨hn, hc, hA, hB⟩ := h
  obtain ⟨p, n, c, ph⟩ := s
  simp only at hn hc hA hB
  have g := TR.geo (a := a) (b := b) hn hc hA
  cases ph with
  | adj =>
    simp only [TR.posB] at hB
    simp only [TR.nxt]
    split_ifs with h1 h2
    · refine ⟨hn, hc, h1, ?_⟩; simp only [TR.posB]
      rw [show p + TR.turn c n + n - TR.turn c n = p + n by abel]; exact hB
    · exact ⟨hn, hc, hA, h2⟩
    · exact ⟨hn, hc, hA, hB⟩
  | diag =>
    simp only [TR.posB] at hB
    exact ⟨hn, hc, hA, g.2.1 hB⟩
  | str =>
    simp only [TR.posB] at hB
    refine ⟨hn, ?_, g.2.2 hB, ?_⟩
    · rcases hc with rfl | rfl <;> simp [TR.nxt, TR.swp]
    · exact hB

theorem TR.out_en {a b : ℕ} {s : TR.St} (h : TR.Inv a b s) :
    TR.posX (TR.nxt a b s) (TR.en a b s) =
        TR.posX s (TR.en a b s) + ((TR.out a b s (TR.en a b s)).2.getD 0) ∧
      TR.colX (TR.nxt a b s) (TR.en a b s) = (TR.out a b s (TR.en a b s)).1 := by
  obtain ⟨hn, hc, hA, hB⟩ := h
  obtain ⟨p, n, c, ph⟩ := s
  simp only at hn hc hA hB
  have g := TR.geo (a := a) (b := b) hn hc hA
  cases ph with
  | adj =>
    simp only [TR.posB] at hB
    by_cases h1 : TR.InG a b (p + TR.turn c n)
    · simp [TR.en, TR.nxt, TR.out, TR.posX, TR.colX, h1]
    · have h1' : ¬ TR.InG a b (p + n + TR.turn c n) := fun h => h1 ((g.1 hB).2 h)
      by_cases h2 : TR.InG a b (p + n + n)
      · simp [TR.en, TR.nxt, TR.out, TR.posX, TR.colX, TR.posB, h1, h1', h2]
      · simp [TR.en, TR.nxt, TR.out, TR.posX, TR.colX, TR.posB, h1, h2]
  | diag => simp [TR.en, TR.nxt, TR.out, TR.posX, TR.colX, TR.posB]
  | str => simp [TR.en, TR.nxt, TR.out, TR.posX, TR.colX]

theorem TR.out_other {a b : ℕ} {s : TR.St} (h : TR.Inv a b s) (i : Fin 2) (hi : i ≠ TR.en a b s) :
    TR.out a b s i = (TR.colX s i, none) ∧ TR.posX (TR.nxt a b s) i = TR.posX s i ∧
      TR.colX (TR.nxt a b s) i = TR.colX s i := by
  obtain ⟨hn, hc, hA, hB⟩ := h
  obtain ⟨p, n, c, ph⟩ := s
  simp only at hn hc hA hB
  have g := TR.geo (a := a) (b := b) hn hc hA
  fin_cases i
  · cases ph with
    | adj =>
      by_cases h1 : TR.InG a b (p + TR.turn c n)
      · simp [TR.en, h1] at hi
      · by_cases h2 : TR.InG a b (p + n + n)
        · simp [TR.nxt, TR.out, TR.posX, TR.colX, h1, h2]
        · simp [TR.nxt, TR.out, TR.posX, TR.colX, h1, h2]
    | diag => simp [TR.nxt, TR.out, TR.posX, TR.colX]
    | str => simp [TR.en] at hi
  · cases ph with
    | adj =>
      simp only [TR.posB] at hB
      by_cases h1 : TR.InG a b (p + TR.turn c n)
      · have h1' : TR.InG a b (p + n + TR.turn c n) := (g.1 hB).1 h1
        refine ⟨by simp [TR.out, TR.colX, h1'], ?_, by rw [TR.nxt_adj, ite_eq_left h1]; rfl⟩
        simp only [TR.nxt, ite_eq_left h1, TR.posX, TR.posB, Fin.isValue]
        simp only [Fin.mk_one, one_ne_zero, ite_false]
        abel
      · simp [TR.en, h1] at hi
    | diag => simp [TR.en] at hi
    | str => simp [TR.nxt, TR.out, TR.posX, TR.colX, TR.posB]

theorem TR.out_ok {a b : ℕ} {s : TR.St} (h : TR.Inv a b s) (i : Fin 2) (d : ℤ × ℤ)
    (hd : (TR.out a b s i).2 = some d) :
    MobilityMatters.Assemble.GridEgo.mNorm d = 1 ∧ TR.InG a b (TR.posX s i + d) := by
  have un := TR.unit_n h
  obtain ⟨hn, hc, hA, hB⟩ := h
  obtain ⟨p, n, c, ph⟩ := s
  simp only at hn hc hA hB un
  have g := TR.geo (a := a) (b := b) hn hc hA
  fin_cases i
  · cases ph with
    | adj =>
      by_cases h1 : TR.InG a b (p + TR.turn c n)
      · simp [TR.out, h1] at hd; subst hd
        exact ⟨TR.mNorm_turn un c, by simpa [TR.posX] using h1⟩
      · simp [TR.out, h1] at hd
    | diag => simp [TR.out] at hd
    | str =>
      simp [TR.out] at hd; subst hd
      simp only [TR.posB] at hB
      exact ⟨un, by simpa [TR.posX] using g.2.2 hB⟩
  · cases ph with
    | adj =>
      by_cases h1 : ¬ TR.InG a b (p + n + TR.turn c n) ∧ TR.InG a b (p + n + n)
      · simp only [TR.out, Fin.isValue, Fin.mk_one, one_ne_zero, ite_false, ite_eq_left h1] at hd
        cases hd
        exact ⟨un, by simpa [TR.posX, TR.posB] using h1.2⟩
      · simp only [TR.out, Fin.isValue, Fin.mk_one, one_ne_zero, ite_false, ite_eq_right h1] at hd
        cases hd
    | diag =>
      simp [TR.out] at hd; subst hd
      simp only [TR.posB] at hB
      refine ⟨TR.mNorm_turn un c, ?_⟩
      simp only [TR.posX, TR.posB, Fin.isValue, Fin.mk_one, one_ne_zero, ite_false]
      rw [show p + n - TR.turn c n + TR.turn c n = p + n by abel]
      exact g.2.1 hB
    | str => simp [TR.out] at hd

/-! ### Rounds -/

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- A configuration realises an abstract state. -/
def TR.Real (a b : ℕ) (s : TR.St) (c : Configuration (egoSystem a b 2 (Fin 3) 2) (Fin 1)) : Prop :=
  TR.Inv a b s ∧ ∀ j, gAx (c j).1.1 = TR.posX s j ∧ (c j).1.2 = TR.colX s j

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem TR.real_unique {a b : ℕ} {s : TR.St}
    {c c' : Configuration (egoSystem a b 2 (Fin 3) 2) (Fin 1)} (h : TR.Real a b s c)
    (h' : TR.Real a b s c') : c = c' := by
  funext j
  exact Prod.ext (Prod.ext (gAx_injective _ _ ((h.2 j).1.trans (h'.2 j).1.symm))
    ((h.2 j).2.trans (h'.2 j).2.symm)) (Subsingleton.elim _ _)

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo Classical in
/-- **One round**: the enabled robot, if activated, performs the abstract move; nothing else
changes. -/
theorem TR.round {a b : ℕ} {s : TR.St} (alg : Algorithm (egoSystem a b 2 (Fin 3) 2) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, TR.rule v))
    (c : Configuration (egoSystem a b 2 (Fin 3) 2) (Fin 1)) (hR : TR.Real a b s c)
    (act : Set (Fin 2)) (adv : Fin 2 → GFrame) (hor : ∀ i, (adv i).Oriented) :
    TR.Real a b (if TR.en a b s ∈ act then TR.nxt a b s else s)
      (step (egoSystem a b 2 (Fin 3) 2) alg act adv c) := by
  obtain ⟨hinv, hc⟩ := hR
  have key : ∀ j, TR.rule ((egoSystem a b 2 (Fin 3) 2).look adv (fun k => (c k).1) j) =
      ((TR.out a b s j).1, TR.actOf (adv j) (TR.out a b s j).2) := fun j =>
    TR.robot hinv adv (fun k => (c k).1) (fun k => (hc k).1) (fun k => (hc k).2) j (hor j)
  refine ⟨by split_ifs; exacts [TR.inv_nxt hinv, hinv], fun j => ?_⟩
  by_cases hj : j ∈ act
  · simp only [step, hj, ↓reduceIte, halg, key]
    by_cases hje : j = TR.en a b s
    · subst hje
      rw [ite_eq_left hj]
      obtain ⟨h1, h2⟩ := TR.out_en hinv
      refine ⟨?_, h2.symm⟩
      rw [h1]
      cases hd : (TR.out a b s (TR.en a b s)).2 with
      | none =>
        show gAx (c _).1.1 = _
        rw [Option.getD_none, add_zero]; exact (hc _).1
      | some d =>
        obtain ⟨hd1, hd2⟩ := TR.out_ok hinv _ d hd
        rw [← (hc _).1] at hd2
        simp only [TR.actOf, Option.getD_some]
        rw [TR.move_step adv (fun k => (c k).1) _ d hd1 hd2, (hc _).1]
    · obtain ⟨h1, h2, h3⟩ := TR.out_other hinv j hje
      rw [h1]
      have hs : TR.posX (if TR.en a b s ∈ act then TR.nxt a b s else s) j = TR.posX s j ∧
          TR.colX (if TR.en a b s ∈ act then TR.nxt a b s else s) j = TR.colX s j := by
        split_ifs <;> first | exact ⟨h2, h3⟩ | exact ⟨rfl, rfl⟩
      exact ⟨by rw [hs.1]; exact (hc j).1, hs.2.symm⟩
  · simp only [step, hj, ↓reduceIte]
    split_ifs with he
    · have hje : j ≠ TR.en a b s := fun h => hj (h ▸ he)
      obtain ⟨-, h2, h3⟩ := TR.out_other hinv j hje
      rw [h2, h3]; exact hc j
    · exact hc j

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo Classical in
/-- Fairness gives progress. -/
theorem TR.progress {a b : ℕ} (alg : Algorithm (egoSystem a b 2 (Fin 3) 2) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, TR.rule v))
    (conf : ℕ → Configuration (egoSystem a b 2 (Fin 3) 2) (Fin 1)) (sched : ℕ → Set (Fin 2))
    (adv : ℕ → Fin 2 → GFrame)
    (hstep : ∀ t, conf (t + 1) = step (egoSystem a b 2 (Fin 3) 2) alg (sched t) (adv t) (conf t))
    (hfair : ∀ r t, ∃ t' ≥ t, r ∈ sched t') (hor : ∀ t i, (adv t i).Oriented)
    (s : TR.St) (t : ℕ) (h : TR.Real a b s (conf t)) :
    ∃ t' > t, TR.Real a b (TR.nxt a b s) (conf t') := by
  obtain ⟨t1, ht1, hin⟩ := hfair (TR.en a b s) t
  have key : ∀ d u, t1 = u + d → TR.Real a b s (conf u) →
      ∃ t' > u, TR.Real a b (TR.nxt a b s) (conf t') := by
    intro d
    induction d with
    | zero =>
      intro u hu hR
      have hr := TR.round alg halg _ hR (sched u) (adv u) (hor u)
      rw [← hstep, ite_eq_left (by rw [show u = t1 by omega]; exact hin)] at hr
      exact ⟨u + 1, by omega, hr⟩
    | succ d ih =>
      intro u hu hR
      have hr := TR.round alg halg _ hR (sched u) (adv u) (hor u)
      rw [← hstep] at hr
      by_cases hm : TR.en a b s ∈ sched u
      · rw [ite_eq_left hm] at hr; exact ⟨u + 1, by omega, hr⟩
      · rw [ite_eq_right hm] at hr
        obtain ⟨t', ht', h'⟩ := ih (u + 1) (by omega) hr
        exact ⟨t', by omega, h'⟩
  exact key (t1 - t) t (by omega) h

/-! ### The tour -/

theorem TR.adj2 {a b : ℕ} (p n : ℤ × ℤ) (c : Fin 3) (h : TR.InG a b (p + TR.turn c n)) :
    (TR.nxt a b)^[2] ⟨p, n, c, .adj⟩ = ⟨p + TR.turn c n, n, c, .adj⟩ := by
  rw [Function.iterate_succ_apply, Function.iterate_one, TR.nxt_adj, ite_eq_left h]; rfl

theorem TR.shift2 {a b : ℕ} (p n : ℤ × ℤ) (c : Fin 3) (h : ¬ TR.InG a b (p + TR.turn c n))
    (h2 : TR.InG a b (p + n + n)) :
    (TR.nxt a b)^[2] ⟨p, n, c, .adj⟩ = ⟨p + n, n, TR.swp c, .adj⟩ := by
  rw [Function.iterate_succ_apply, Function.iterate_one, TR.nxt_adj, ite_eq_right h, ite_eq_left h2]; rfl

theorem TR.stop1 {a b : ℕ} (p n : ℤ × ℤ) (c : Fin 3) (h : ¬ TR.InG a b (p + TR.turn c n))
    (h2 : ¬ TR.InG a b (p + n + n)) :
    TR.nxt a b ⟨p, n, c, .adj⟩ = ⟨p, n, c, .adj⟩ := by
  rw [TR.nxt_adj, ite_eq_right h, ite_eq_right h2]

/-- The direction of travel along the second axis on the wide grids. -/
def TR.dir (c : Fin 3) : ℤ := if c = 0 then 1 else -1

theorem TR.turn_x (c : Fin 3) (hc : c = 0 ∨ c = 2) (x y : ℤ) :
    (x, y) + TR.turn c (1, 0) = (x, y + TR.dir c) := by
  rcases hc with rfl | rfl <;>
    simp [TR.turn, TR.dir, MobilityMatters.Assemble.GridEgo.qRot,
      MobilityMatters.Assemble.GridEgo.qRotInv]

theorem TR.sweep {a b : ℕ} (c : Fin 3) (hc : c = 0 ∨ c = 2) (x : ℤ) (hx : 0 ≤ x ∧ x < a) :
    ∀ k : ℕ, ∀ y : ℤ, 0 ≤ y → y < b → 0 ≤ y + k * TR.dir c → y + k * TR.dir c < b →
      (TR.nxt a b)^[2 * k] ⟨(x, y), (1, 0), c, .adj⟩ = ⟨(x, y + k * TR.dir c), (1, 0), c, .adj⟩ := by
  intro k
  induction k with
  | zero => intro y _ _ _ _; simp
  | succ k ih =>
    intro y h1 h2 h3 h4
    have hd : TR.dir c = 1 ∨ TR.dir c = -1 := by rcases hc with rfl | rfl <;> simp [TR.dir]
    push_cast at h3 h4
    have hin : TR.InG a b ((x, y) + TR.turn c (1, 0)) := by
      rw [TR.turn_x c hc]; rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;>
        simp only [TR.InG] <;> omega
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply, TR.adj2 _ _ _ hin,
      TR.turn_x c hc]
    rw [ih (y + TR.dir c) (by rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;> omega)
      (by rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;> omega)
      (by rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;> omega)
      (by rcases hd with hd | hd <;> rw [hd] at h3 h4 ⊢ <;> omega)]
    congr 2; push_cast; ring

/-- The light of `A` on the line pair `x`. -/
def TR.cx (x : ℕ) : Fin 3 := if x % 2 = 0 then 0 else 2

theorem TR.cx_mem (x : ℕ) : TR.cx x = 0 ∨ TR.cx x = 2 := by
  unfold TR.cx; split_ifs <;> simp

/-- The start of the pass `x` along the second axis. -/
def TR.yS (b x : ℕ) : ℤ := if x % 2 = 0 then 0 else (b : ℤ) - 1

/-- The end of the pass `x`. -/
def TR.yE (b x : ℕ) : ℤ := if x % 2 = 0 then (b : ℤ) - 1 else 0

/-- The state at the start of the pass `x` (wide grids). -/
def TR.P (b x : ℕ) : TR.St := ⟨((x : ℤ), TR.yS b x), (1, 0), TR.cx x, .adj⟩

theorem TR.pass_visit {a b : ℕ} (x : ℕ) (hx : x < a) (vy : ℤ) (h0 : 0 ≤ vy) (h1 : vy < b) :
    ∃ k, (TR.nxt a b)^[k] (TR.P b x) = ⟨((x : ℤ), vy), (1, 0), TR.cx x, .adj⟩ := by
  by_cases hp : x % 2 = 0
  · have hc : TR.cx x = 0 := by simp [TR.cx, hp]
    refine ⟨2 * vy.toNat, ?_⟩
    rw [TR.P, show TR.yS b x = 0 by simp [TR.yS, hp], hc,
      TR.sweep 0 (Or.inl rfl) x ⟨by omega, by omega⟩ vy.toNat 0 le_rfl (by omega)
        (by simp [TR.dir]) (by simp [TR.dir]; omega)]
    congr 2; simp [TR.dir]; omega
  · have hc : TR.cx x = 2 := by simp [TR.cx, hp]
    refine ⟨2 * ((b : ℤ) - 1 - vy).toNat, ?_⟩
    rw [TR.P, show TR.yS b x = (b : ℤ) - 1 by simp [TR.yS, hp], hc,
      TR.sweep 2 (Or.inr rfl) x ⟨by omega, by omega⟩ _ _ (by omega) (by omega)
        (by simp [TR.dir]; omega) (by simp [TR.dir])]
    congr 2; simp [TR.dir]; omega

theorem TR.wall_x {a b : ℕ} (x : ℕ) :
    ¬ TR.InG a b (((x : ℤ), TR.yE b x) + TR.turn (TR.cx x) (1, 0)) := by
  rw [TR.turn_x _ (TR.cx_mem x)]
  by_cases hp : x % 2 = 0 <;> simp [TR.yE, TR.cx, TR.dir, hp, TR.InG]

theorem TR.shift_x {a b : ℕ} (hb : 1 ≤ b) (x : ℕ) (hx : x + 2 < a) :
    (TR.nxt a b)^[2] ⟨((x : ℤ), TR.yE b x), (1, 0), TR.cx x, .adj⟩ = TR.P b (x + 1) := by
  rw [TR.shift2 _ _ _ (TR.wall_x x) (by
    simp only [TR.InG, Prod.fst_add, Prod.snd_add]
    by_cases hp : x % 2 = 0 <;> simp [TR.yE, hp] <;> omega)]
  by_cases hp : x % 2 = 0
  · have hp' : ¬ (x + 1) % 2 = 0 := by omega
    simp [TR.P, TR.yE, TR.yS, TR.cx, TR.swp, hp, hp']
  · have hp' : (x + 1) % 2 = 0 := by omega
    simp [TR.P, TR.yE, TR.yS, TR.cx, TR.swp, hp, hp']

theorem TR.reach_x {a b : ℕ} (hb : 1 ≤ b) :
    ∀ x : ℕ, x + 2 ≤ a → ∃ k, (TR.nxt a b)^[k] (TR.P b 0) = TR.P b x := by
  intro x
  induction x with
  | zero => intro _; exact ⟨0, rfl⟩
  | succ x ih =>
    intro hx
    obtain ⟨k, hk⟩ := ih (by omega)
    obtain ⟨k', hk'⟩ := TR.pass_visit (a := a) (b := b) x (by omega) (TR.yE b x)
      (by unfold TR.yE; split_ifs <;> omega) (by unfold TR.yE; split_ifs <;> omega)
    refine ⟨2 + k' + k, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hk, hk', TR.shift_x hb x (by omega)]

/-- The state at the start of the step `y` (grids of one row). -/
def TR.Q (y : ℕ) : TR.St := ⟨(0, (y : ℤ)), (0, 1), TR.cx y, .adj⟩

theorem TR.wall_y {a b : ℕ} (ha : a = 1) (y : ℕ) :
    ¬ TR.InG a b ((0, (y : ℤ)) + TR.turn (TR.cx y) (0, 1)) := by
  subst ha
  by_cases hp : y % 2 = 0 <;>
    simp [TR.cx, TR.turn, hp, MobilityMatters.Assemble.GridEgo.qRot,
      MobilityMatters.Assemble.GridEgo.qRotInv, TR.InG]

theorem TR.reach_y {a b : ℕ} (ha : a = 1) :
    ∀ y : ℕ, y + 2 ≤ b → ∃ k, (TR.nxt a b)^[k] (TR.Q 0) = TR.Q y := by
  intro y
  induction y with
  | zero => intro _; exact ⟨0, rfl⟩
  | succ y ih =>
    intro hy
    obtain ⟨k, hk⟩ := ih (by omega)
    refine ⟨2 + k, ?_⟩
    rw [Function.iterate_add_apply, hk, TR.Q, TR.shift2 _ _ _ (TR.wall_y ha y) (by
      simp only [TR.InG, Prod.fst_add, Prod.snd_add]; subst ha; simp; omega)]
    by_cases hp : y % 2 = 0
    · have hp' : ¬ (y + 1) % 2 = 0 := by omega
      simp [TR.Q, TR.cx, TR.swp, hp, hp']
    · have hp' : (y + 1) % 2 = 0 := by omega
      simp [TR.Q, TR.cx, TR.swp, hp, hp']

/-- The designated start state. -/
def TR.s0 (a : ℕ) : TR.St :=
  if 2 ≤ a then ⟨(0, 0), (1, 0), 0, .adj⟩ else ⟨(0, 0), (0, 1), 0, .adj⟩

/-- Some robot stands on `v` at some later state. -/
def TR.Visits (a b : ℕ) (s : TR.St) (v : ℤ × ℤ) : Prop :=
  ∃ k i, TR.posX ((TR.nxt a b)^[k] s) i = v

theorem TR.tour {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 2 ≤ a ∨ 2 ≤ b) :
    TR.Inv a b (TR.s0 a) ∧ (∀ v, TR.InG a b v → TR.Visits a b (TR.s0 a) v) ∧
      ∃ K, TR.nxt a b ((TR.nxt a b)^[K] (TR.s0 a)) = (TR.nxt a b)^[K] (TR.s0 a) := by
  by_cases h2 : 2 ≤ a
  · have hs : TR.s0 a = TR.P b 0 := by simp [TR.s0, h2, TR.P, TR.yS, TR.cx]
    rw [hs]
    refine ⟨⟨Or.inl rfl, Or.inl (by simp [TR.P, TR.cx]), by simp [TR.P, TR.yS, TR.InG]; omega, ?_⟩, ?_, ?_⟩
    · simp [TR.P, TR.yS, TR.posB, TR.InG]; omega
    · rintro ⟨vx, vy⟩ hv'
      obtain ⟨h1, h2', h3, h4⟩ := hv'
      by_cases hv : vx + 2 ≤ a
      · obtain ⟨k, hk⟩ := TR.reach_x (a := a) hb vx.toNat (by omega)
        obtain ⟨k', hk'⟩ := TR.pass_visit (a := a) (b := b) vx.toNat (by omega) vy h3 h4
        refine ⟨k' + k, 0, ?_⟩
        rw [Function.iterate_add_apply, hk, hk']
        simp [TR.posX]; omega
      · obtain ⟨k, hk⟩ := TR.reach_x (a := a) hb (a - 2) (by omega)
        obtain ⟨k', hk'⟩ := TR.pass_visit (a := a) (b := b) (a - 2) (by omega) vy h3 h4
        refine ⟨k' + k, 1, ?_⟩
        rw [Function.iterate_add_apply, hk, hk']
        simp [TR.posX, TR.posB]; omega
    · obtain ⟨k, hk⟩ := TR.reach_x (a := a) hb (a - 2) (by omega)
      obtain ⟨k', hk'⟩ := TR.pass_visit (a := a) (b := b) (a - 2) (by omega) (TR.yE b (a - 2))
        (by unfold TR.yE; split_ifs <;> omega) (by unfold TR.yE; split_ifs <;> omega)
      refine ⟨k' + k, ?_⟩
      rw [Function.iterate_add_apply, hk, hk', TR.stop1 _ _ _ (TR.wall_x _) (by
        simp only [TR.InG, Prod.fst_add, Prod.snd_add]; simp; omega)]
  · have ha1 : a = 1 := by omega
    have hb2 : 2 ≤ b := by omega
    have hs : TR.s0 a = TR.Q 0 := by simp [TR.s0, h2, TR.Q, TR.cx]
    rw [hs]
    refine ⟨⟨Or.inr rfl, Or.inl (by simp [TR.Q, TR.cx]), by simp [TR.Q, TR.InG]; omega, ?_⟩, ?_, ?_⟩
    · simp [TR.Q, TR.posB, TR.InG]; omega
    · rintro ⟨vx, vy⟩ hv'
      obtain ⟨h1, h2', h3, h4⟩ := hv'
      have hvx : vx = 0 := by omega
      subst hvx
      by_cases hv : vy + 2 ≤ b
      · obtain ⟨k, hk⟩ := TR.reach_y (b := b) ha1 vy.toNat (by omega)
        refine ⟨k, 0, ?_⟩
        rw [hk]; simp [TR.posX, TR.Q]; omega
      · obtain ⟨k, hk⟩ := TR.reach_y (b := b) ha1 (b - 2) (by omega)
        refine ⟨k, 1, ?_⟩
        rw [hk]; simp [TR.posX, TR.posB, TR.Q]; omega
    · obtain ⟨k, hk⟩ := TR.reach_y (b := b) ha1 (b - 2) (by omega)
      refine ⟨k, ?_⟩
      rw [hk, TR.Q, TR.stop1 _ _ _ (TR.wall_y ha1 _) (by
        simp only [TR.InG, Prod.fst_add, Prod.snd_add]; simp; omega)]

/-! ### The goal on one grid -/

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem TR.goal_grid {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 2 ≤ a ∨ 2 ≤ b)
    (alg : Algorithm (egoSystem a b 2 (Fin 3) 2) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, TR.rule v))
    (conf : ℕ → Configuration (egoSystem a b 2 (Fin 3) 2) (Fin 1)) (sched : ℕ → Set (Fin 2))
    (adv : ℕ → Fin 2 → GFrame)
    (hstep : ∀ t, conf (t + 1) = step (egoSystem a b 2 (Fin 3) 2) alg (sched t) (adv t) (conf t))
    (hfair : ∀ r t, ∃ t' ≥ t, r ∈ sched t') (hor : ∀ t i, (adv t i).Oriented)
    (h0 : TR.Real a b (TR.s0 a) (conf 0)) :
    Survey.ObliviousExploration.TerminatingGoal conf := by
  obtain ⟨-, hvis, K, hK⟩ := TR.tour ha hb hab
  have iter : ∀ k, ∃ t, TR.Real a b ((TR.nxt a b)^[k] (TR.s0 a)) (conf t) := by
    intro k
    induction k with
    | zero => exact ⟨0, h0⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', -, ht'⟩ := TR.progress alg halg conf sched adv hstep hfair hor _ t ht
      exact ⟨t', by rw [Function.iterate_succ_apply']; exact ht'⟩
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨k, i, hi⟩ := hvis (gAx v) (TR.InG_gAx v)
    obtain ⟨t, ht⟩ := iter k
    exact ⟨t, i, gAx_injective _ _ ((ht.2 i).1.trans hi)⟩
  · obtain ⟨t, ht⟩ := iter K
    set sF := (TR.nxt a b)^[K] (TR.s0 a)
    have stay : ∀ m, TR.Real a b sF (conf (t + m)) := by
      intro m
      induction m with
      | zero => exact ht
      | succ m ih =>
        have hr := TR.round alg halg _ ih (sched (t + m)) (adv (t + m)) (hor _)
        rw [← hstep, hK, ite_self] at hr
        exact hr
    refine ⟨t, fun t' ht' => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
    exact TR.real_unique (stay m) ht

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo MobilityMatters.Graphs in
/-- The grid of one node: the two robots form a tower and only their lights change, once. -/
theorem TR.goal_one {a b : ℕ} (ha : a = 1) (hb : b = 1)
    (alg : Algorithm (egoSystem a b 2 (Fin 3) 2) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, TR.rule v))
    (conf : ℕ → Configuration (egoSystem a b 2 (Fin 3) 2) (Fin 1)) (sched : ℕ → Set (Fin 2))
    (adv : ℕ → Fin 2 → GFrame)
    (hstep : ∀ t, conf (t + 1) = step (egoSystem a b 2 (Fin 3) 2) alg (sched t) (adv t) (conf t))
    (hfair : ∀ r t, ∃ t' ≥ t, r ∈ sched t') :
    Survey.ObliviousExploration.TerminatingGoal conf := by
  have hsub : ∀ p q : Fin a × Fin b, p = q := by
    intro p q
    have := p.1.isLt; have := q.1.isLt; have := p.2.isLt; have := q.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hrule : ∀ (adv' : Fin 2 → GFrame) (cfg : Fin 2 → (Fin a × Fin b) × Fin 3) (i : Fin 2),
      TR.rule (egoView a b 2 adv' cfg i) = (0, .stay) := by
    intro adv' cfg i
    have h0 : (egoView a b 2 adv' cfg i).colours 0 = {(cfg 0).2} + {(cfg 1).2} := by
      rw [TR.view_cols, hsub (cfg 0).1 (cfg i).1, hsub (cfg 1).1 (cfg i).1, sub_self,
        GFrame.fwd_zero]
      simp [mNorm]
    have hne : ∀ z : Fin 3, ({(cfg 0).2} + {(cfg 1).2} : Multiset (Fin 3)) ≠ {z} := by
      intro z h
      have := congrArg Multiset.card h
      simp at this
    unfold TR.rule
    rw [h0, ite_eq_right (hne 1), ite_eq_right (hne 0), ite_eq_right (hne 2)]
  have hlight : ∀ t j, (∃ t' < t, j ∈ sched t') → (conf t j).1.2 = (0 : Fin 3) := by
    intro t
    induction t with
    | zero => intro j ⟨t', ht', _⟩; omega
    | succ t ih =>
      intro j ⟨t', ht', hj'⟩
      rw [hstep]
      by_cases hj : j ∈ sched t
      · simp only [step, hj, ↓reduceIte, halg]
        exact congrArg Prod.fst (hrule _ _ j)
      · simp only [step, hj, ↓reduceIte]
        have : t' ≠ t := fun h => hj (h ▸ hj')
        exact ih j ⟨t', by omega, hj'⟩
  obtain ⟨t0, -, h0'⟩ := hfair 0 0
  obtain ⟨t1, -, h1'⟩ := hfair 1 0
  have hall : ∀ t, t0 + t1 + 1 ≤ t → ∀ j, (conf t j).1.2 = (0 : Fin 3) := by
    intro t ht j
    fin_cases j
    · exact hlight t 0 ⟨t0, by omega, h0'⟩
    · exact hlight t 1 ⟨t1, by omega, h1'⟩
  refine ⟨fun v => ⟨0, 0, hsub _ _⟩, t0 + t1 + 1, fun t ht => funext fun j => ?_⟩
  exact Prod.ext (Prod.ext (hsub _ _) ((hall t ht j).trans (hall _ le_rfl j).symm))
    (Subsingleton.elim _ _)

/-! ### The program -/

/-- The designated placement: `A` in a corner, `B` next to it along the first axis (along the
second on a grid of one row). -/
def TR.initPos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 2) : Fin a × Fin b :=
  if h : 2 ≤ a then (⟨i.val, by have := i.isLt; omega⟩, ⟨0, hb⟩)
  else if h' : 2 ≤ b then (⟨0, ha⟩, ⟨i.val, by have := i.isLt; omega⟩) else (⟨0, ha⟩, ⟨0, hb⟩)

/-- The designated lights: `A` shows `0`, `B` shows `1`. -/
def TR.light (i : Fin 2) : Fin 3 := if i = 0 then 0 else 1

open MobilityMatters.Assemble.GridEgo in
/-- **The program**: two robots, three colours, no other memory. -/
noncomputable def TR.prog : EgoProgram 3 1 where
  robots := 2
  initPos := TR.initPos
  init := 0
  initLight := 0
  startLights := TR.light
  compute := fun _ v => (0, TR.rule v)
  stopped := fun _ => False
  staysWhenStopped := fun _ _ h => h.elim

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
theorem TR.real_start (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 2 ≤ a ∨ 2 ≤ b) :
    TR.Real a b (TR.s0 a) (fun i => ((TR.initPos a b ha hb i, TR.light i), (0 : Fin 1))) := by
  refine ⟨(TR.tour ha hb hab).1, fun j => ?_⟩
  by_cases h2 : 2 ≤ a
  · fin_cases j <;> simp [TR.initPos, h2, gAx, TR.posX, TR.posB, TR.s0, TR.light, TR.colX] <;> rfl
  · have hb2 : 2 ≤ b := by omega
    fin_cases j <;> simp [TR.initPos, h2, hb2, gAx, TR.posX, TR.posB, TR.s0, TR.light, TR.colX] <;> rfl

/-- Two robots with at most three colours (no other memory) explore every admitted grid and stop, in the generated model of `grid_async_stop_chirality_phi2` ([Nagahama2022Grid] §4.3.1, Algorithm 6; the thin grids of GR4 included). -/
theorem twoRobotsThreeColours :
    ∃ alg : model_grid_async_stop_chirality_phi2.Algo, alg.1.team ≤ 2 ∧ alg.1.colours ≤ 3 ∧
      ∀ w, model_grid_async_stop_chirality_phi2.Solves alg w := by
  refine ⟨⟨⟨3, 1, TR.prog⟩, ⟨⟨by norm_num, rfl⟩, fun h => by cases h⟩⟩, le_rfl, le_rfl, ?_⟩
  intro w e h0 henv hs
  have hor : ∀ t i, (e.adv t i).Oriented := fun t i => henv.1 t i trivial
  have hnf : MobilityMatters.Common.NoFaults e := henv.2.2.1
  have hstep : ∀ t, e.conf (t + 1) = MobilityMatters.Common.step _
      (TR.prog.toAlgorithm w.a w.b 2) (e.sched t) (e.adv t) (e.conf t) := fun t => funext (hnf t)
  have hfair : ∀ r t, ∃ t' ≥ t, r ∈ e.sched t' := hs.1
  show Survey.ObliviousExploration.TerminatingGoal e.conf
  by_cases h11 : w.a = 1 ∧ w.b = 1
  · exact TR.goal_one h11.1 h11.2 _ (fun _ _ => rfl) e.conf e.sched e.adv hstep hfair
  · have hab : 2 ≤ w.a ∨ 2 ≤ w.b := by have := w.ha; have := w.hb; omega
    refine TR.goal_grid w.ha w.hb hab _ (fun _ _ => rfl) e.conf e.sched e.adv hstep hfair hor ?_
    rw [h0]
    exact TR.real_start w.a w.b w.ha w.hb hab

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopChiralityPhi2
