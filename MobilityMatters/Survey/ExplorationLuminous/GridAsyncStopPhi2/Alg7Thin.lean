module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopPhi2
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2.Alg7Wide

@[expose] public section

/-!
# Three robots, three colours, thin grids (outside [Nagahama2022Grid])

Subtask of hub task #770 (variant `grid_async_stop_phi2` of `exploration-luminous`, audit #243).
As `alg7Wide`, on the grids the source excludes (a side 1, or `2 × 2`; GR4, task 375). Any rule
works; it may depend on the sides (GR3); towers are allowed at the start and later.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-!
## Status

| source | Lean name | status |
|---|---|---|
| thin grids outside [Nagahama2022Grid] §4.3.2 (a side 1, or `2 × 2`; GR4, task 375): three robots, colours G, W, B (robot `i` shows `i`), `φ = 2`, no chirality, terminating exploration under every fair round schedule and every frame (reflections included) | `alg7Thin` | PROVED |
| grids of at most two nodes: the robots cover every node, the rule is "stay, show 0" | `A7T.static` | PROVED |
| the `2 × 2` grid: G, W, B on three corners, B steps once to the fourth | `A7T.square` | PROVED |
| lines of `L ≥ 3` nodes: a caterpillar G, W, B, one robot enabled at a time | `A7T.line` | PROVED |
| what each robot computes through any of the eight frames | `A7T.lineCore_eval`, `A7T.sqCore_eval` (`decide` on the colour table), `A7T.lineRobot`, `A7T.sqRobot` | PROVED |
| one round, fairness gives progress, the goal from a finite tour | `A7T.lineRound`, `A7T.sqRound`, `A7W.goalG` | PROVED |
| [Nagahama2022Grid] Algorithm 7 itself | — | NOT FORMALISED (the source excludes these grids; the statement is existential) |

**The witness is our own rule, not Algorithm 7** (the source needs `m ≥ 2, n ≥ 3`, §4.3.2 p. 18;
these grids are outside it).  On a line of `L ≥ 3` nodes the robots stand at `k, k+1, k+2`
(G, W, B).  B steps away from W when W is adjacent and G is two behind; then W steps toward B when
G is adjacent behind it and B two ahead; then G steps toward W when W is two ahead and the node
between is empty.  The colours give the direction, so no chirality is needed, and in every
reachable configuration at most one robot is enabled.  B stops when it sees the wall.  On the
`2 × 2` grid G, W, B start on three corners and B steps once to the free corner.  On grids of one or
two nodes the robots start on every node (towers) and never move; each robot shows `0` after its
first activation (GR-self: in a tower no robot can read its own colour, and this rule needs none).

Deviations of the model (audit #243, engine findings cited, not re-reported): GR-async (fair
atomic rounds), GR3 (the rule depends on the sides), GR4 (these grids are outside the source),
G1 (the goal is "every node visited and the configuration eventually constant").

Import closure: the stub's import and `Alg7Wide.lean` (task #1116), whose grid helpers this file
uses (hub task #1150, 3 Dec 2026: the copies under the prefix `A7T` were equal to them up to the
prefix and were removed): `A7W.InG`, `A7W.nodeAt`, `A7W.gAx_nodeAt`, `A7W.InG_gAx`,
`A7W.fin3_map`, `A7W.cols3`, `A7W.cols'`, `A7W.vis`, `A7W.move_step`, `A7W.Real`,
`A7W.real_unique`, `A7W.goalG`, `A7W.units`, `A7W.diags`. The rules (`A7T.lineCore`,
`A7T.sqCore`), the enabled robot `A7T.en`, the step `A7T.nxt` and the invariant `A7T.Inv` differ
from `Alg7Wide`'s and stay here.
-/

/-! ### Grids of at most two nodes -/

/-- The start on a grid of at most two nodes: robot `i` on node `min i (side - 1)`. -/
def A7T.stNode (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 3) : Fin a × Fin b :=
  (⟨min i.val (a - 1), by omega⟩, ⟨min i.val (b - 1), by omega⟩)

theorem A7T.static (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 2) :
    ∃ (start : Fin 3 → Fin a × Fin b)
      (rule : HopView (ℤ × ℤ) (Fin 3) → Fin 3 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem a b 2 (Fin 3) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 3), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (i : Fin 3)), 0)) →
        e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf := by
  have ha2 : a ≤ 2 := by nlinarith
  have hb2 : b ≤ 2 := by nlinarith
  have h1 : a = 1 ∨ b = 1 := by
    by_contra h
    push_neg at h
    nlinarith [show 2 ≤ a by omega, show 2 ≤ b by omega]
  refine ⟨A7T.stNode a b ha hb, fun _ => (0, .stay), ?_⟩
  intro e h0 hfair
  have hst : ∀ i, (e.conf 0 i).1.1 = A7T.stNode a b ha hb i := fun i =>
    congrArg (fun c => (c i).1.1) h0
  have hkey : ∀ v : Fin a × Fin b, ∃ i, A7T.stNode a b ha hb i = v := by
    intro v
    have := v.1.isLt
    have := v.2.isLt
    refine ⟨⟨v.1.val + v.2.val, by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
      simp only [A7T.stNode, Fin.val_mk] <;> omega
  have hpos : ∀ t j, (e.conf t j).1.1 = (e.conf 0 j).1.1 := by
    intro t
    induction t with
    | zero => intro j; rfl
    | succ t ih =>
      intro j
      rw [e.step_eq]
      by_cases hj : j ∈ e.sched t
      · rw [step_active_position _ _ _ _ _ hj]; exact ih j
      · rw [step_inactive _ _ _ _ _ hj]; exact ih j
  have hlight : ∀ t j, (∃ t' < t, j ∈ e.sched t') → (e.conf t j).1.2 = (0 : Fin 3) := by
    intro t
    induction t with
    | zero => intro j ⟨t', ht', _⟩; omega
    | succ t ih =>
      intro j ⟨t', ht', hj'⟩
      rw [e.step_eq]
      by_cases hj : j ∈ e.sched t
      · rw [step_active_light _ _ _ _ _ hj] <;> rfl
      · rw [step_inactive _ _ _ _ _ hj]
        have : t' ≠ t := fun h => hj (h ▸ hj')
        exact ih j ⟨t', by omega, hj'⟩
  obtain ⟨t0, -, h0'⟩ := hfair 0 0
  obtain ⟨t1, -, h1'⟩ := hfair 1 0
  obtain ⟨t2, -, h2'⟩ := hfair 2 0
  have hall : ∀ t, t0 + t1 + t2 + 1 ≤ t → ∀ j, (e.conf t j).1.2 = (0 : Fin 3) := by
    intro t ht j
    fin_cases j
    · exact hlight t 0 ⟨t0, by omega, h0'⟩
    · exact hlight t 1 ⟨t1, by omega, h1'⟩
    · exact hlight t 2 ⟨t2, by omega, h2'⟩
  refine ⟨fun v => ?_, t0 + t1 + t2 + 1, fun t ht => funext fun j => ?_⟩
  · obtain ⟨i, hi⟩ := hkey v
    exact ⟨0, i, (hst i).trans hi⟩
  · exact Prod.ext (Prod.ext ((hpos t j).trans (hpos _ j).symm)
      ((hall t ht j).trans (hall _ le_rfl j).symm)) (Subsingleton.elim _ _)

/-! ### Lines of at least three nodes: the caterpillar -/

/-- The two directions of a line. -/
def A7T.dirs : List (ℤ × ℤ) := [(1, 0), (0, 1)]

/-- **The caterpillar rule** on the colours of the view: the new light and the candidate step
(B = 2 steps away from W when G is behind W; W = 1 steps toward B when G is adjacent behind and
B two ahead; G = 0 steps toward W when W is two ahead with the node between empty). -/
def A7T.lineCore (C : ℤ × ℤ → Multiset (Fin 3)) : Fin 3 × Option (ℤ × ℤ) :=
  if C 0 = {2} then
    (2, (A7W.units.find? fun u => decide (C u = {1} ∧ C (u + u) = {0})).map (fun u => -u))
  else if C 0 = {1} then
    (1, (A7W.units.find? fun u => decide (C u = {0} ∧ C (-u - u) = {2})).map (fun u => -u))
  else if C 0 = {0} then
    (0, A7W.units.find? fun u => decide (C u = 0 ∧ C (u + u) = {1}))
  else (0, none)

open Classical in
/-- The rule on lines: the caterpillar step, taken only toward a visible node. -/
noncomputable def A7T.lineRule (v : HopView (ℤ × ℤ) (Fin 3)) : Fin 3 × RobotAct (ℤ × ℤ) :=
  ((A7T.lineCore v.colours).1, match (A7T.lineCore v.colours).2 with
    | none => .stay
    | some δ => if δ ∈ v.visible then .step δ else .stay)

/-- An abstract state of the caterpillar: G at `k`; phase `0` = G, W, B at `k, k+1, k+2`;
`1` = B moved to `k+3`; `2` = W moved to `k+2`. -/
structure A7T.LS where
  k : ℕ
  ph : Fin 3

/-- The offset of robot `j` from `k` in phase `ph`. -/
def A7T.base (ph j : Fin 3) : ℤ :=
  if j = 0 then 0 else if j = 1 then (if ph = 2 then 2 else 1) else (if ph = 0 then 2 else 3)

/-- The enabled robot of a phase. -/
def A7T.en (ph : Fin 3) : Fin 3 := if ph = 0 then 2 else if ph = 1 then 1 else 0

/-- The position of robot `j` along the line. -/
def A7T.posL (s : A7T.LS) (j : Fin 3) : ℤ := (s.k : ℤ) + A7T.base s.ph j

/-- The abstract move (the final state is a fixed point). -/
def A7T.nxt (L : ℕ) (s : A7T.LS) : A7T.LS :=
  if s.ph = 0 then (if s.k + 3 < L then ⟨s.k, 1⟩ else s)
  else if s.ph = 1 then ⟨s.k, 2⟩ else ⟨s.k + 1, 0⟩

/-- The invariant: every robot is on the line. -/
def A7T.Inv (L : ℕ) (s : A7T.LS) : Prop := if s.ph = 0 then s.k + 2 < L else s.k + 3 < L

/-- The nodes of the line. -/
def A7T.InL (L : ℕ) (x : ℤ) : Prop := 0 ≤ x ∧ x < L

/-- The node `x` of the line of direction `d`. -/
def A7T.sc (x : ℤ) (d : ℤ × ℤ) : ℤ × ℤ := (x * d.1, x * d.2)

/-- The positions of the robots in axial coordinates. -/
def A7T.lpos (d : ℤ × ℤ) (s : A7T.LS) (j : Fin 3) : ℤ × ℤ := A7T.sc (A7T.posL s j) d

/-- The offsets seen by robot `i` in phase `ph`. -/
def A7T.loff (d : ℤ × ℤ) (ph i j : Fin 3) : ℤ × ℤ := A7T.sc (A7T.base ph j - A7T.base ph i) d

/-- The line: `a = 1` along the second axis, or `b = 1` along the first. -/
def A7T.LineGeom (a b L : ℕ) (d : ℤ × ℤ) : Prop :=
  (a = 1 ∧ d = (0, 1) ∧ L = b) ∨ (b = 1 ∧ d = (1, 0) ∧ L = a)

/-- **The caterpillar through every frame**: the enabled robot proposes the step forward, the
others stay; every robot keeps its light. -/
theorem A7T.lineCore_eval (ph i : Fin 3) (d : ℤ × ℤ) (hd : d ∈ A7T.dirs) (f : GFrame) :
    A7T.lineCore (A7W.cols3 f (A7T.loff d ph i) id) =
      (i, if i = A7T.en ph then some (f.fwd d) else none) := by
  obtain ⟨t, mi⟩ := f
  simp [A7T.dirs] at hd
  revert ph i t mi
  rcases hd with rfl | rfl <;> decide

theorem A7T.sc_sub (x y : ℤ) (d : ℤ × ℤ) : A7T.sc x d - A7T.sc y d = A7T.sc (x - y) d := by
  simp only [A7T.sc, Prod.mk_sub_mk, sub_mul]

theorem A7T.sc_add1 (x : ℤ) (d : ℤ × ℤ) : A7T.sc x d + d = A7T.sc (x + 1) d := by
  obtain ⟨d1, d2⟩ := d
  simp only [A7T.sc, Prod.mk_add_mk, add_mul, one_mul]

theorem A7T.d_unit {a b L : ℕ} {d : ℤ × ℤ} (hd : A7T.LineGeom a b L d) : mNorm d = 1 := by
  rcases hd with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide

theorem A7T.d_mem {a b L : ℕ} {d : ℤ × ℤ} (hd : A7T.LineGeom a b L d) : d ∈ A7T.dirs := by
  rcases hd with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [A7T.dirs]

theorem A7T.inG_sc {a b L : ℕ} {d : ℤ × ℤ} (hd : A7T.LineGeom a b L d) (x : ℤ) :
    A7W.InG a b (A7T.sc x d) ↔ A7T.InL L x := by
  rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [A7W.InG, A7T.InL, A7T.sc, mul_zero, mul_one] <;>
    constructor <;> intro h <;> omega

theorem A7T.node_sc {a b L : ℕ} {d : ℤ × ℤ} (hd : A7T.LineGeom a b L d) (w : Fin a × Fin b) :
    ∃ x, A7T.InL L x ∧ gAx w = A7T.sc x d := by
  have h1 := w.1.isLt
  have h2 := w.2.isLt
  rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hw : (w.1 : ℕ) = 0 := by omega
    refine ⟨w.2.val, ⟨by omega, by omega⟩, ?_⟩
    simp [gAx, A7T.sc, hw]
  · have hw : (w.2 : ℕ) = 0 := by omega
    refine ⟨w.1.val, ⟨by omega, by omega⟩, ?_⟩
    simp [gAx, A7T.sc, hw]

open Classical in
/-- **The bridge** on lines: what each robot computes, through any frame. -/
theorem A7T.lineRobot {a b L : ℕ} {d : ℤ × ℤ} (hd : A7T.LineGeom a b L d) {s : A7T.LS}
    (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 3)
    (hpos : ∀ j, gAx (cfg j).1 = A7T.sc (A7T.posL s j) d) (hcol : ∀ j, (cfg j).2 = j)
    (i : Fin 3) :
    A7T.lineRule (egoView a b 2 adv cfg i) =
      (i, if i = A7T.en s.ph ∧ A7T.InL L (A7T.posL s i + 1) then .step ((adv i).fwd d)
        else .stay) := by
  have hC := A7W.cols' adv cfg i (A7T.loff d s.ph i) (fun j => by
    rw [hpos, hpos, A7T.sc_sub]; unfold A7T.loff A7T.posL; congr 1; ring) id hcol
  have hev := A7T.lineCore_eval s.ph i d (A7T.d_mem hd) (adv i)
  have hvis : (adv i).fwd d ∈ (egoView a b 2 adv cfg i).visible ↔
      A7T.InL L (A7T.posL s i + 1) := by
    rw [A7W.vis adv cfg i d (by have := A7T.d_unit hd; omega), hpos, A7T.sc_add1,
      A7T.inG_sc hd]
  unfold A7T.lineRule
  rw [hC, hev]
  by_cases hi : i = A7T.en s.ph
  · rw [if_pos hi]
    dsimp only
    by_cases hin : A7T.InL L (A7T.posL s i + 1)
    · have hc1 : i = A7T.en s.ph ∧ A7T.InL L (A7T.posL s i + 1) := ⟨hi, hin⟩
      rw [if_pos (hvis.2 hin), if_pos hc1]
    · have hc1 : ¬ (i = A7T.en s.ph ∧ A7T.InL L (A7T.posL s i + 1)) := fun h => hin h.2
      have hnv : (adv i).fwd d ∉ (egoView a b 2 adv cfg i).visible := fun h => hin (hvis.1 h)
      rw [if_neg hnv, if_neg hc1]
  · have hc1 : ¬ (i = A7T.en s.ph ∧ A7T.InL L (A7T.posL s i + 1)) := fun h => hi h.1
    rw [if_neg hi, if_neg hc1] <;> rfl

/-! #### The abstract caterpillar -/

theorem A7T.inv_nxt {L : ℕ} {s : A7T.LS} (h : A7T.Inv L s) : A7T.Inv L (A7T.nxt L s) := by
  obtain ⟨k, ph⟩ := s
  by_cases hk : k + 3 < L <;> fin_cases ph <;> simp [A7T.Inv, A7T.nxt, hk] at h ⊢ <;> omega

theorem A7T.posL_nxt_other {L : ℕ} {s : A7T.LS} {j : Fin 3} (hj : j ≠ A7T.en s.ph) :
    A7T.posL (A7T.nxt L s) j = A7T.posL s j := by
  obtain ⟨k, ph⟩ := s
  by_cases hk : k + 3 < L <;> fin_cases ph <;> fin_cases j <;>
    simp [A7T.en, A7T.nxt, A7T.posL, A7T.base, hk] at hj ⊢ <;> omega

theorem A7T.posL_nxt_in {L : ℕ} {s : A7T.LS} (h : A7T.Inv L s)
    (hin : A7T.InL L (A7T.posL s (A7T.en s.ph) + 1)) :
    A7T.posL (A7T.nxt L s) (A7T.en s.ph) = A7T.posL s (A7T.en s.ph) + 1 := by
  obtain ⟨k, ph⟩ := s
  unfold A7T.InL at hin
  fin_cases ph
  · have hk : k + 3 < L := by simp [A7T.posL, A7T.base, A7T.en] at hin; omega
    simp [A7T.nxt, hk, A7T.posL, A7T.base, A7T.en] <;> omega
  · simp [A7T.nxt, A7T.posL, A7T.base, A7T.en] <;> omega
  · simp [A7T.nxt, A7T.posL, A7T.base, A7T.en] <;> omega

theorem A7T.nxt_out {L : ℕ} {s : A7T.LS} (h : A7T.Inv L s)
    (hin : ¬ A7T.InL L (A7T.posL s (A7T.en s.ph) + 1)) : A7T.nxt L s = s := by
  obtain ⟨k, ph⟩ := s
  unfold A7T.InL at hin
  fin_cases ph
  · have hk : ¬ k + 3 < L := by
      intro hk; apply hin; simp [A7T.posL, A7T.base, A7T.en]; omega
    simp [A7T.nxt, hk]
  · exfalso; apply hin; simp [A7T.Inv] at h; simp [A7T.posL, A7T.base, A7T.en]; omega
  · exfalso; apply hin; simp [A7T.Inv] at h; simp [A7T.posL, A7T.base, A7T.en]; omega

theorem A7T.step3 {L k : ℕ} (hk : k + 3 < L) : (A7T.nxt L)^[3] ⟨k, 0⟩ = ⟨k + 1, 0⟩ := by
  show A7T.nxt L (A7T.nxt L (A7T.nxt L ⟨k, 0⟩)) = ⟨k + 1, 0⟩
  simp [A7T.nxt, hk]

theorem A7T.iter3 {L : ℕ} : ∀ k : ℕ, k + 2 < L → (A7T.nxt L)^[3 * k] ⟨0, 0⟩ = ⟨k, 0⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [show 3 * (k + 1) = 3 + 3 * k by ring, Function.iterate_add_apply, ih (by omega),
      A7T.step3 (by omega)]

theorem A7T.nxt_last {L : ℕ} (hL : 3 ≤ L) : A7T.nxt L ⟨L - 3, 0⟩ = ⟨L - 3, 0⟩ := by
  have h : ¬ (L - 3 + 3 < L) := by omega
  simp [A7T.nxt, h]

theorem A7T.line_visit {L : ℕ} {d : ℤ × ℤ} (hL : 3 ≤ L) (x : ℤ) (hx : A7T.InL L x) :
    ∃ k j, A7T.lpos d ((A7T.nxt L)^[k] ⟨0, 0⟩) j = A7T.sc x d := by
  obtain ⟨h0, h1⟩ := hx
  by_cases hx2 : x + 2 < L
  · refine ⟨3 * x.toNat, 0, ?_⟩
    rw [A7T.iter3 _ (by omega)]
    unfold A7T.lpos A7T.posL
    congr 1
    simp [A7T.base] <;> omega
  · by_cases hx1 : x + 1 < L
    · refine ⟨3 * (L - 3), 1, ?_⟩
      rw [A7T.iter3 _ (by omega)]
      unfold A7T.lpos A7T.posL
      congr 1
      simp [A7T.base] <;> omega
    · refine ⟨3 * (L - 3), 2, ?_⟩
      rw [A7T.iter3 _ (by omega)]
      unfold A7T.lpos A7T.posL
      congr 1
      simp [A7T.base] <;> omega

open Classical in
/-- **One round on a line**: the enabled robot, if activated, performs the abstract move;
nothing else changes. -/
theorem A7T.lineRound {a b L : ℕ} {d : ℤ × ℤ} (hd : A7T.LineGeom a b L d)
    (alg : Algorithm (egoSystem a b 2 (Fin 3) 3) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, A7T.lineRule v)) {s : A7T.LS}
    (c : Configuration (egoSystem a b 2 (Fin 3) 3) (Fin 1))
    (hR : A7W.Real (A7T.Inv L) (A7T.lpos d) s c) (act : Set (Fin 3)) (adv : Fin 3 → GFrame) :
    A7W.Real (A7T.Inv L) (A7T.lpos d) (if A7T.en s.ph ∈ act then A7T.nxt L s else s)
      (step (egoSystem a b 2 (Fin 3) 3) alg act adv c) := by
  obtain ⟨hinv, hc⟩ := hR
  simp only [A7T.lpos] at hc
  have key : ∀ j, A7T.lineRule ((egoSystem a b 2 (Fin 3) 3).look adv (fun k => (c k).1) j) =
      (j, if j = A7T.en s.ph ∧ A7T.InL L (A7T.posL s j + 1) then .step ((adv j).fwd d)
        else .stay) :=
    fun j => A7T.lineRobot hd adv (fun k => (c k).1) (fun k => (hc k).1) (fun k => (hc k).2) j
  have hother : ∀ j, j ≠ A7T.en s.ph →
      A7T.posL (if A7T.en s.ph ∈ act then A7T.nxt L s else s) j = A7T.posL s j := by
    intro j hj
    split_ifs
    · exact A7T.posL_nxt_other hj
    · rfl
  refine ⟨by split_ifs; exacts [A7T.inv_nxt hinv, hinv], fun j => ?_⟩
  simp only [A7T.lpos]
  by_cases hj : j ∈ act
  · refine ⟨?_, by simp only [step, hj, ↓reduceIte, halg, key] <;> rfl⟩
    simp only [step, hj, ↓reduceIte, halg, key]
    by_cases hje : j = A7T.en s.ph
    · subst hje
      rw [if_pos hj]
      by_cases hin : A7T.InL L (A7T.posL s (A7T.en s.ph) + 1)
      · have hc1 : A7T.en s.ph = A7T.en s.ph ∧ A7T.InL L (A7T.posL s (A7T.en s.ph) + 1) :=
          ⟨rfl, hin⟩
        have hin' : A7W.InG a b (gAx (c (A7T.en s.ph)).1.1 + d) := by
          rw [(hc _).1, A7T.sc_add1, A7T.inG_sc hd]; exact hin
        rw [if_pos hc1, A7W.move_step adv c _ d (A7T.d_unit hd) hin', (hc _).1, A7T.sc_add1,
          A7T.posL_nxt_in hinv hin]
      · have hc1 : ¬ (A7T.en s.ph = A7T.en s.ph ∧
            A7T.InL L (A7T.posL s (A7T.en s.ph) + 1)) := fun h => hin h.2
        rw [if_neg hc1, A7T.nxt_out hinv hin]
        exact (hc _).1
    · have hc1 : ¬ (j = A7T.en s.ph ∧ A7T.InL L (A7T.posL s j + 1)) := fun h => hje h.1
      rw [if_neg hc1, hother j hje]
      exact (hc j).1
  · simp only [step, hj, ↓reduceIte]
    by_cases hje : j = A7T.en s.ph
    · subst hje
      rw [if_neg hj]
      exact hc _
    · rw [hother j hje]
      exact hc j

open Classical in
theorem A7T.line (a b L : ℕ) (d : ℤ × ℤ) (hd : A7T.LineGeom a b L d) (hL : 3 ≤ L) :
    ∃ (start : Fin 3 → Fin a × Fin b)
      (rule : HopView (ℤ × ℤ) (Fin 3) → Fin 3 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem a b 2 (Fin 3) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 3), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (i : Fin 3)), 0)) →
        e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf := by
  refine ⟨fun i => A7W.nodeAt (A7T.sc ((i : ℕ) : ℤ) d)
    ((A7T.inG_sc hd _).2 ⟨by omega, by have := i.isLt; omega⟩), A7T.lineRule, ?_⟩
  intro e h0 hfair
  have hround : ∀ (s : A7T.LS) t, A7W.Real (A7T.Inv L) (A7T.lpos d) s (e.conf t) →
      A7W.Real (A7T.Inv L) (A7T.lpos d) (if A7T.en s.ph ∈ e.sched t then A7T.nxt L s else s)
        (e.conf (t + 1)) := by
    intro s t h
    rw [e.step_eq]
    exact A7T.lineRound hd _ (fun _ _ => rfl) _ h _ _
  have hs0 : A7W.Real (A7T.Inv L) (A7T.lpos d) ⟨0, 0⟩ (e.conf 0) := by
    rw [h0]
    refine ⟨by simp [A7T.Inv]; omega, fun j => ⟨?_, rfl⟩⟩
    dsimp only
    rw [A7W.gAx_nodeAt]
    unfold A7T.lpos A7T.posL
    congr 1
    fin_cases j <;> decide
  have hK : A7T.nxt L ((A7T.nxt L)^[3 * (L - 3)] ⟨0, 0⟩) =
      (A7T.nxt L)^[3 * (L - 3)] ⟨0, 0⟩ := by
    rw [A7T.iter3 _ (by omega)]
    exact A7T.nxt_last hL
  refine A7W.goalG (A7T.Inv L) (A7T.lpos d) (fun s => A7T.en s.ph) (A7T.nxt L) e.conf e.sched
    hround hfair ⟨0, 0⟩ hs0 (fun v => ?_) _ hK
  obtain ⟨x, hx, hv⟩ := A7T.node_sc hd v
  rw [hv]
  exact A7T.line_visit hL x hx

/-! ### The `2 × 2` grid -/

/-- The `2 × 2` rule: B steps from beside G to the corner beside W; G and W stay. -/
def A7T.sqCore (C : ℤ × ℤ → Multiset (Fin 3)) : Fin 3 × Option (ℤ × ℤ) :=
  if C 0 = {2} then
    (2, match A7W.units.find? (fun u => decide (C u = {0})),
        A7W.diags.find? (fun w => decide (C w = {1})) with
      | some u, some w => some (w - u)
      | _, _ => none)
  else if C 0 = {1} then (1, none) else (0, none)

/-- The rule on the `2 × 2` grid. -/
def A7T.sqRule (v : HopView (ℤ × ℤ) (Fin 3)) : Fin 3 × RobotAct (ℤ × ℤ) :=
  ((A7T.sqCore v.colours).1, match (A7T.sqCore v.colours).2 with
    | none => .stay
    | some δ => .step δ)

/-- The positions on the `2 × 2` grid, before (`false`) and after (`true`) B's step. -/
def A7T.sqPos (s : Bool) (j : Fin 3) : ℤ × ℤ :=
  if j = 0 then (0, 0) else if j = 1 then (0, 1) else if s then (1, 1) else (1, 0)

/-- The offsets seen by robot `i`. -/
def A7T.sqOff (s : Bool) (i j : Fin 3) : ℤ × ℤ := A7T.sqPos s j - A7T.sqPos s i

/-- The start on the `2 × 2` grid. -/
def A7T.sqNode (i : Fin 3) : Fin 2 × Fin 2 :=
  if i = 0 then (0, 0) else if i = 1 then (0, 1) else (1, 0)

theorem A7T.sqCore_eval (s : Bool) (i : Fin 3) (f : GFrame) :
    A7T.sqCore (A7W.cols3 f (A7T.sqOff s i) id) =
      (i, if s = false ∧ i = 2 then some (f.fwd (0, 1)) else none) := by
  obtain ⟨t, mi⟩ := f
  revert s i t mi
  decide

theorem A7T.sqPos_ne2 {s s' : Bool} {j : Fin 3} (hj : j ≠ 2) : A7T.sqPos s j = A7T.sqPos s' j := by
  fin_cases j <;> simp [A7T.sqPos] at hj ⊢

theorem A7T.sqRobot {s : Bool} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin 2 × Fin 2) × Fin 3)
    (hpos : ∀ j, gAx (cfg j).1 = A7T.sqPos s j) (hcol : ∀ j, (cfg j).2 = j) (i : Fin 3) :
    A7T.sqRule (egoView 2 2 2 adv cfg i) =
      (i, if s = false ∧ i = 2 then .step ((adv i).fwd (0, 1)) else .stay) := by
  have hC := A7W.cols' adv cfg i (A7T.sqOff s i) (fun j => by
    unfold A7T.sqOff; rw [hpos, hpos]) id hcol
  unfold A7T.sqRule
  rw [hC, A7T.sqCore_eval]
  by_cases h : s = false ∧ i = 2
  · rw [if_pos h, if_pos h] <;> rfl
  · rw [if_neg h, if_neg h] <;> rfl

open Classical in
theorem A7T.sqRound (alg : Algorithm (egoSystem 2 2 2 (Fin 3) 3) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, A7T.sqRule v)) {s : Bool}
    (c : Configuration (egoSystem 2 2 2 (Fin 3) 3) (Fin 1))
    (hR : A7W.Real (fun _ => True) A7T.sqPos s c) (act : Set (Fin 3)) (adv : Fin 3 → GFrame) :
    A7W.Real (fun _ => True) A7T.sqPos (if (2 : Fin 3) ∈ act then true else s)
      (step (egoSystem 2 2 2 (Fin 3) 3) alg act adv c) := by
  obtain ⟨-, hc⟩ := hR
  have key : ∀ j, A7T.sqRule ((egoSystem 2 2 2 (Fin 3) 3).look adv (fun k => (c k).1) j) =
      (j, if s = false ∧ j = 2 then .step ((adv j).fwd (0, 1)) else .stay) :=
    fun j => A7T.sqRobot adv (fun k => (c k).1) (fun k => (hc k).1) (fun k => (hc k).2) j
  refine ⟨trivial, fun j => ?_⟩
  by_cases hj : j ∈ act
  · refine ⟨?_, by simp only [step, hj, ↓reduceIte, halg, key] <;> rfl⟩
    simp only [step, hj, ↓reduceIte, halg, key]
    by_cases h2 : s = false ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := h2
      have hin : A7W.InG 2 2 (gAx (c 2).1.1 + (0, 1)) := by
        rw [(hc 2).1]; simp [A7W.InG, A7T.sqPos]
      have hc1 : (false = false ∧ (2 : Fin 3) = 2) := ⟨rfl, rfl⟩
      rw [if_pos hc1, if_pos hj, A7W.move_step adv c 2 (0, 1) (by decide) hin, (hc 2).1] <;>
        decide
    · rw [if_neg h2]
      refine ((hc j).1).trans ?_
      by_cases hj2 : j = 2
      · subst hj2
        have hs : s = true := by cases s <;> simp_all
        subst hs
        simp
      · exact A7T.sqPos_ne2 hj2
  · simp only [step, hj, ↓reduceIte]
    by_cases hj2 : j = 2
    · subst hj2
      rw [if_neg hj]
      exact hc 2
    · exact ⟨((hc j).1).trans (A7T.sqPos_ne2 hj2), (hc j).2⟩

open Classical in
theorem A7T.square :
    ∃ (start : Fin 3 → Fin 2 × Fin 2)
      (rule : HopView (ℤ × ℤ) (Fin 3) → Fin 3 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem 2 2 2 (Fin 3) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 3), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (i : Fin 3)), 0)) →
        e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf := by
  refine ⟨A7T.sqNode, A7T.sqRule, ?_⟩
  intro e h0 hfair
  have hround : ∀ (s : Bool) t, A7W.Real (fun _ => True) A7T.sqPos s (e.conf t) →
      A7W.Real (fun _ => True) A7T.sqPos (if (2 : Fin 3) ∈ e.sched t then true else s)
        (e.conf (t + 1)) := by
    intro s t h
    rw [e.step_eq]
    exact A7T.sqRound _ (fun _ _ => rfl) _ h _ _
  have hs0 : A7W.Real (fun _ => True) A7T.sqPos false (e.conf 0) := by
    rw [h0]
    exact ⟨trivial, fun j => ⟨by fin_cases j <;> decide, rfl⟩⟩
  refine A7W.goalG (fun _ => True) A7T.sqPos (fun _ => 2) (fun _ => true) e.conf e.sched
    hround hfair false hs0 ?_ 1 rfl
  intro v
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := v
  interval_cases x <;> interval_cases y
  · exact ⟨0, 0, by simp [A7T.sqPos, gAx]⟩
  · exact ⟨0, 1, by simp [A7T.sqPos, gAx]⟩
  · exact ⟨0, 2, by simp [A7T.sqPos, gAx]⟩
  · exact ⟨1, 2, by simp [A7T.sqPos, gAx]⟩

theorem alg7Thin (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsize : a = 1 ∨ b = 1 ∨ (a = 2 ∧ b = 2)) :
    ∃ (start : Fin 3 → Fin a × Fin b)
      (rule : HopView (ℤ × ℤ) (Fin 3) → Fin 3 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem a b 2 (Fin 3) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 3), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (i : Fin 3)), 0)) →
        e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf := by
  rcases hsize with rfl | rfl | ⟨rfl, rfl⟩
  · by_cases hb3 : 3 ≤ b
    · exact A7T.line 1 b b (0, 1) (Or.inl ⟨rfl, rfl, rfl⟩) hb3
    · exact A7T.static 1 b ha hb (by omega)
  · by_cases ha3 : 3 ≤ a
    · exact A7T.line a 1 a (1, 0) (Or.inr ⟨rfl, rfl, rfl⟩) ha3
    · exact A7T.static a 1 ha hb (by omega)
  · exact A7T.square

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2
