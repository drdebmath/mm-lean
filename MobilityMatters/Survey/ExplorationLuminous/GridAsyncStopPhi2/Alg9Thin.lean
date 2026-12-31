module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopPhi2

@[expose] public section

/-!
# Four robots, two colours, thin grids (outside [Nagahama2022Grid])

Subtask of hub task #770 (variant `grid_async_stop_phi2` of `exploration-luminous`, audit #243).
As `alg9Wide`, on the grids the source excludes (a side 1, or `2 × 2`; GR4, task 375). Any rule
works; it may depend on the sides (GR3); towers are allowed.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-!
## Status

| source | Lean name | status |
|---|---|---|
| thin grids outside [Nagahama2022Grid] §4.3.4 (a side 1, or `2 × 2`; GR4, task 375): four robots, colours G = `0` (robot 0), W = `1` (robots 1, 2, 3), `φ = 2`, no chirality, terminating exploration under every fair round schedule and every frame (reflections included) | `alg9Thin` | PROVED |
| grids with both sides at most two (`1 × 1`, `1 × 2`, `2 × 1`, `2 × 2`): the robots start on every node (towers where needed), the rule is "stay, show 0" | `A9T.static` | PROVED |
| lines of `L ≥ 3` nodes: a W tower (robots 2, 3) on node 0, a caterpillar G, W from nodes 1, 2, one robot enabled at a time | `A9T.line` | PROVED |
| what each robot computes through any of the eight frames | `A9T.lineCore_eval` (`decide` on the colour table, G's distance to the tower capped at 3 by `A9T.off_cap`, `A9T.cols4_congr`), `A9T.lineRobot` | PROVED |
| one round, fairness gives progress, the goal from a finite tour | `A9T.lineRound`, `A9T.goalG` | PROVED |
| [Nagahama2022Grid] Algorithm 9 itself | — | NOT FORMALISED (the source excludes these grids; the statement is existential) |

**The witness is our own rule, not Algorithm 9** (the source needs `m ≥ 2, n ≥ 3`, §4.3.4 p. 21;
these grids are outside it).  On a line of `L ≥ 3` nodes robots 2 and 3 (W) form a tower on node 0
and never move (a robot whose node holds anything but a single robot stays and shows W); G
(robot 0) starts on node 1 and W (robot 1) on node 2.  A lone W steps away from an adjacent lone G;
a lone G steps toward a lone W two nodes ahead across an empty node.  The colours give the
direction, so no chirality is needed, and in every reachable configuration at most one robot is
enabled.  W stops when it sees the wall; the tower covers node 0, the caterpillar every other
node.  On grids with both sides at most two the four robots start on every node (towers on
`1 × 1`, `1 × 2`, `2 × 1`) and never move; each robot shows `0` after its first activation
(GR-self: in a tower no robot can read its own colour, and this rule needs none), so the
configuration is constant once every robot has been activated.

Deviations of the model (audit #243, engine findings cited, not re-reported): GR-async (fair
atomic rounds), GR3 (the rule depends on the sides), GR4 (these grids are outside the source),
G1 (the goal is "every node visited and the configuration eventually constant").

Import closure: the stub's single import only.  The grid and fair-round helpers are copies of
those of `Alg7Thin.lean` (task #1117) for four robots and two colours, under the prefix `A9T`
(no import of a sibling proof file).
-/

/-! ### Grid helpers -/

/-- The axial coordinates of the nodes of the `a × b` grid. -/
def A9T.InG (a b : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < a ∧ 0 ≤ z.2 ∧ z.2 < b

/-- The node at axial coordinates inside the grid. -/
def A9T.nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : A9T.InG a b z) : Fin a × Fin b :=
  (⟨z.1.toNat, by unfold A9T.InG at h; omega⟩, ⟨z.2.toNat, by unfold A9T.InG at h; omega⟩)

theorem A9T.gAx_nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : A9T.InG a b z) : gAx (A9T.nodeAt z h) = z := by
  obtain ⟨x, y⟩ := z
  unfold A9T.InG at h
  simp only [gAx, A9T.nodeAt, Prod.mk.injEq]
  constructor <;> simp <;> omega

theorem A9T.InG_gAx {a b : ℕ} (w : Fin a × Fin b) : A9T.InG a b (gAx w) := by
  have h1 := w.1.isLt; have h2 := w.2.isLt
  simp only [gAx, A9T.InG]; omega

/-- The start colours: robot `0` is G (`0`), robots `1, 2, 3` are W (`1`). -/
def A9T.col (i : Fin 4) : Fin 2 := if i = 0 then 0 else 1

/-- The view of four robots as an explicit sum. -/
theorem A9T.fin4_map {α : Type*} (P : Fin 4 → Prop) [DecidablePred P] (g : Fin 4 → α) :
    (Finset.univ.filter P).val.map g =
      (if P 0 then {g 0} else 0) + ((if P 1 then {g 1} else 0) +
        ((if P 2 then {g 2} else 0) + (if P 3 then {g 3} else 0))) := by
  have : (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} := rfl
  rw [Finset.filter_val, this]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
    simp [h0, h1, h2, h3, Multiset.filter_singleton] <;>
    simp only [← Multiset.singleton_add] <;> abel

/-- One robot's contribution to the colours seen through `f`. -/
def A9T.term (f : GFrame) (o : ℤ × ℤ) (c : Fin 2) (δ : ℤ × ℤ) : Multiset (Fin 2) :=
  if mNorm o ≤ 2 ∧ f.fwd o = δ then {c} else 0

/-- The colours seen through the frame `f`, the offsets `o` of the four robots and their
lights `col`. -/
def A9T.cols4 (f : GFrame) (o : Fin 4 → ℤ × ℤ) (col : Fin 4 → Fin 2) (δ : ℤ × ℤ) :
    Multiset (Fin 2) :=
  A9T.term f (o 0) (col 0) δ + (A9T.term f (o 1) (col 1) δ +
    (A9T.term f (o 2) (col 2) δ + A9T.term f (o 3) (col 3) δ))

theorem A9T.cols' {a b : ℕ} (adv : Fin 4 → GFrame) (cfg : Fin 4 → (Fin a × Fin b) × Fin 2)
    (i : Fin 4) (o : Fin 4 → ℤ × ℤ) (ho : ∀ j, gAx (cfg j).1 - gAx (cfg i).1 = o j)
    (col : Fin 4 → Fin 2) (hc : ∀ j, (cfg j).2 = col j) :
    (egoView a b 2 adv cfg i).colours = A9T.cols4 (adv i) o col := by
  funext δ
  have h1 : o = fun j => gAx (cfg j).1 - gAx (cfg i).1 := funext fun j => (ho j).symm
  have h2 : col = fun j => (cfg j).2 := funext fun j => (hc j).symm
  subst h1
  subst h2
  unfold A9T.cols4 A9T.term
  exact A9T.fin4_map _ _

/-- Far robots are invisible: two offset families that agree or are both far give the same
colours. -/
theorem A9T.cols4_congr (f : GFrame) (o o' : Fin 4 → ℤ × ℤ) (col : Fin 4 → Fin 2)
    (H : ∀ j, o j = o' j ∨ (2 < mNorm (o j) ∧ 2 < mNorm (o' j))) :
    A9T.cols4 f o col = A9T.cols4 f o' col := by
  funext δ
  have h : ∀ j, A9T.term f (o j) (col j) δ = A9T.term f (o' j) (col j) δ := by
    intro j
    rcases H j with h | ⟨h1, h2⟩
    · rw [h]
    · unfold A9T.term
      rw [if_neg (by omega), if_neg (by omega)]
  unfold A9T.cols4
  rw [h 0, h 1, h 2, h 3]

theorem A9T.vis {a b : ℕ} (adv : Fin 4 → GFrame) (cfg : Fin 4 → (Fin a × Fin b) × Fin 2)
    (i : Fin 4) (s : ℤ × ℤ) (hs : mNorm s ≤ 2) :
    (adv i).fwd s ∈ (egoView a b 2 adv cfg i).visible ↔ A9T.InG a b (gAx (cfg i).1 + s) := by
  constructor
  · rintro ⟨w, -, hw⟩
    have h := GFrame.fwd_injective _ hw
    rw [show gAx (cfg i).1 + s = gAx w by rw [← h]; abel]
    exact A9T.InG_gAx w
  · intro h
    refine ⟨A9T.nodeAt _ h, ?_, ?_⟩ <;> rw [A9T.gAx_nodeAt, add_sub_cancel_left]
    exact hs

theorem A9T.move_step {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1)) (i : Fin 4) (d : ℤ × ℤ)
    (hd : mNorm d = 1) (hin : A9T.InG a b (gAx (c i).1.1 + d)) :
    gAx ((egoSystem a b 2 (Fin 2) 4).move adv (fun j => (c j).1) i (.step ((adv i).fwd d))) =
      gAx (c i).1.1 + d := by
  have hw0 : gAx (A9T.nodeAt _ hin) - gAx (c i).1.1 = d := by
    rw [A9T.gAx_nodeAt, add_sub_cancel_left]
  have hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1.1) = 1 ∧
      (adv i).fwd (gAx w - gAx (c i).1.1) = (adv i).fwd d :=
    ⟨_, by rw [hw0]; exact hd, by rw [hw0]⟩
  show gAx (dite _ _ _) = _
  rw [dite_eq_left hex]
  have hs := (Classical.choose_spec hex).2
  have h' : gAx (Classical.choose hex) - gAx (c i).1.1 = d := GFrame.fwd_injective _ hs
  exact sub_eq_iff_eq_add'.mp h'

/-! ### Fair rounds: an abstract run with one enabled robot -/

/-- A configuration realises the abstract state `s`: robot `j` stands at `pos s j` and shows
its start colour. -/
def A9T.Real {a b : ℕ} {σ : Type} (I : σ → Prop) (pos : σ → Fin 4 → ℤ × ℤ) (s : σ)
    (c : Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1)) : Prop :=
  I s ∧ ∀ j, gAx (c j).1.1 = pos s j ∧ (c j).1.2 = A9T.col j

theorem A9T.real_unique {a b : ℕ} {σ : Type} {I : σ → Prop} {pos : σ → Fin 4 → ℤ × ℤ} {s : σ}
    {c c' : Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1)} (h : A9T.Real I pos s c)
    (h' : A9T.Real I pos s c') : c = c' := by
  funext j
  exact Prod.ext (Prod.ext (gAx_injective _ _ ((h.2 j).1.trans (h'.2 j).1.symm))
    ((h.2 j).2.trans (h'.2 j).2.symm)) (Subsingleton.elim _ _)

open Classical in
/-- **The goal from an abstract tour**: if a round moves the abstract state exactly when its
enabled robot is activated, fairness drives the run through the tour; a tour that visits every
node and ends in a fixed point gives the terminating goal. -/
theorem A9T.goalG {a b : ℕ} {σ : Type} (I : σ → Prop) (pos : σ → Fin 4 → ℤ × ℤ)
    (en : σ → Fin 4) (nx : σ → σ) (conf : ℕ → Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1))
    (sched : ℕ → Set (Fin 4))
    (hround : ∀ s t, A9T.Real I pos s (conf t) →
      A9T.Real I pos (if en s ∈ sched t then nx s else s) (conf (t + 1)))
    (hfair : ∀ r t, ∃ t' ≥ t, r ∈ sched t') (s0 : σ) (h0 : A9T.Real I pos s0 (conf 0))
    (hvis : ∀ v : Fin a × Fin b, ∃ k j, pos (nx^[k] s0) j = gAx v)
    (K : ℕ) (hK : nx (nx^[K] s0) = nx^[K] s0) :
    Survey.ObliviousExploration.TerminatingGoal conf := by
  have prog : ∀ s t, A9T.Real I pos s (conf t) → ∃ t', A9T.Real I pos (nx s) (conf t') := by
    intro s t h
    obtain ⟨t1, ht1, hin⟩ := hfair (en s) t
    have key : ∀ d u, t1 = u + d → A9T.Real I pos s (conf u) →
        ∃ t', A9T.Real I pos (nx s) (conf t') := by
      intro d
      induction d with
      | zero =>
        intro u hu hR
        have hr := hround s u hR
        have hin' : en s ∈ sched u := by rw [show u = t1 by omega]; exact hin
        rw [if_pos hin'] at hr
        exact ⟨u + 1, hr⟩
      | succ d ih =>
        intro u hu hR
        have hr := hround s u hR
        by_cases hm : en s ∈ sched u
        · rw [if_pos hm] at hr; exact ⟨u + 1, hr⟩
        · rw [if_neg hm] at hr; exact ih (u + 1) (by omega) hr
    exact key (t1 - t) t (by omega) h
  have iter : ∀ k, ∃ t, A9T.Real I pos (nx^[k] s0) (conf t) := by
    intro k
    induction k with
    | zero => exact ⟨0, h0⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht'⟩ := prog _ t ht
      exact ⟨t', by rw [Function.iterate_succ_apply']; exact ht'⟩
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨k, i, hi⟩ := hvis v
    obtain ⟨t, ht⟩ := iter k
    exact ⟨t, i, gAx_injective _ _ ((ht.2 i).1.trans hi)⟩
  · obtain ⟨t, ht⟩ := iter K
    have stay : ∀ m, A9T.Real I pos (nx^[K] s0) (conf (t + m)) := by
      intro m
      induction m with
      | zero => exact ht
      | succ m ih =>
        have hr := hround _ _ ih
        rw [hK, ite_self] at hr
        exact hr
    refine ⟨t, fun t' ht' => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
    exact A9T.real_unique (stay m) ht

/-! ### Grids with both sides at most two -/

/-- The start on a grid with both sides at most two: robot `i` on node
`(min (i / 2) (a - 1), min (i % 2) (b - 1))`. -/
def A9T.stNode (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (i : Fin 4) : Fin a × Fin b :=
  (⟨min (i.val / 2) (a - 1), by omega⟩, ⟨min (i.val % 2) (b - 1), by omega⟩)

theorem A9T.static (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ha2 : a ≤ 2) (hb2 : b ≤ 2) :
    ∃ (start : Fin 4 → Fin a × Fin b)
      (rule : HopView (ℤ × ℤ) (Fin 2) → Fin 2 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem a b 2 (Fin 2) 4)
          { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (if i = 0 then 0 else 1 : Fin 2)), 0)) →
        e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf := by
  refine ⟨A9T.stNode a b ha hb, fun _ => (0, .stay), ?_⟩
  intro e h0 hfair
  have hst : ∀ i, (e.conf 0 i).1.1 = A9T.stNode a b ha hb i := fun i =>
    congrArg (fun c => (c i).1.1) h0
  have hkey : ∀ v : Fin a × Fin b, ∃ i, A9T.stNode a b ha hb i = v := by
    intro v
    have := v.1.isLt
    have := v.2.isLt
    refine ⟨⟨2 * v.1.val + v.2.val, by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
      simp only [A9T.stNode, Fin.val_mk] <;> omega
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
  have hlight : ∀ t j, (∃ t' < t, j ∈ e.sched t') → (e.conf t j).1.2 = (0 : Fin 2) := by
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
  obtain ⟨t3, -, h3'⟩ := hfair 3 0
  have hall : ∀ t, t0 + t1 + t2 + t3 + 1 ≤ t → ∀ j, (e.conf t j).1.2 = (0 : Fin 2) := by
    intro t ht j
    fin_cases j
    · exact hlight t 0 ⟨t0, by omega, h0'⟩
    · exact hlight t 1 ⟨t1, by omega, h1'⟩
    · exact hlight t 2 ⟨t2, by omega, h2'⟩
    · exact hlight t 3 ⟨t3, by omega, h3'⟩
  refine ⟨fun v => ?_, t0 + t1 + t2 + t3 + 1, fun t ht => funext fun j => ?_⟩
  · obtain ⟨i, hi⟩ := hkey v
    exact ⟨0, i, (hst i).trans hi⟩
  · exact Prod.ext (Prod.ext ((hpos t j).trans (hpos _ j).symm)
      ((hall t ht j).trans (hall _ le_rfl j).symm)) (Subsingleton.elim _ _)

/-! ### Lines of at least three nodes: a G, W caterpillar beside a W tower -/

/-- The four unit displacements, in a fixed order. -/
def A9T.units : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- The two directions of a line. -/
def A9T.dirs : List (ℤ × ℤ) := [(1, 0), (0, 1)]

/-- **The caterpillar rule** on the colours of the view: the new light and the candidate step.
A lone W (`1`) steps away from an adjacent lone G (`0`); a lone G steps toward a lone W two
nodes ahead when the node between is empty; every other robot (the tower) stays and shows W. -/
def A9T.lineCore (C : ℤ × ℤ → Multiset (Fin 2)) : Fin 2 × Option (ℤ × ℤ) :=
  if C 0 = {1} then
    (1, (A9T.units.find? fun u => decide (C u = {0})).map (fun u => -u))
  else if C 0 = {0} then
    (0, A9T.units.find? fun u => decide (C u = 0 ∧ C (u + u) = {1}))
  else (1, none)

open Classical in
/-- The rule on lines: the caterpillar step, taken only toward a visible node. -/
noncomputable def A9T.lineRule (v : HopView (ℤ × ℤ) (Fin 2)) : Fin 2 × RobotAct (ℤ × ℤ) :=
  ((A9T.lineCore v.colours).1, match (A9T.lineCore v.colours).2 with
    | none => .stay
    | some δ => if δ ∈ v.visible then .step δ else .stay)

/-- An abstract state of the caterpillar: G at `k + 1`; phase `0` = W at `k + 2`; phase `1` =
W at `k + 3`. The W tower (robots `2, 3`) stays on node `0`. -/
structure A9T.LS where
  k : ℕ
  ph : Fin 2

/-- The position of robot `j` for G at `k + 1` in phase `ph`. -/
def A9T.posC (k : ℕ) (ph : Fin 2) (j : Fin 4) : ℤ :=
  if j = 0 then (k : ℤ) + 1 else if j = 1 then (k : ℤ) + 2 + ((ph : ℕ) : ℤ) else 0

/-- The position of robot `j` along the line. -/
def A9T.posL (s : A9T.LS) (j : Fin 4) : ℤ := A9T.posC s.k s.ph j

/-- The enabled robot of a phase. -/
def A9T.en (ph : Fin 2) : Fin 4 := if ph = 0 then 1 else 0

/-- The abstract move (the final state is a fixed point). -/
def A9T.nxt (L : ℕ) (s : A9T.LS) : A9T.LS :=
  if s.ph = 0 then (if s.k + 3 < L then ⟨s.k, 1⟩ else s) else ⟨s.k + 1, 0⟩

/-- The invariant: every robot is on the line. -/
def A9T.Inv (L : ℕ) (s : A9T.LS) : Prop := if s.ph = 0 then s.k + 2 < L else s.k + 3 < L

/-- The nodes of the line. -/
def A9T.InL (L : ℕ) (x : ℤ) : Prop := 0 ≤ x ∧ x < L

/-- The node `x` of the line of direction `d`. -/
def A9T.sc (x : ℤ) (d : ℤ × ℤ) : ℤ × ℤ := (x * d.1, x * d.2)

/-- The positions of the robots in axial coordinates. -/
def A9T.lpos (d : ℤ × ℤ) (s : A9T.LS) (j : Fin 4) : ℤ × ℤ := A9T.sc (A9T.posL s j) d

/-- The line: `a = 1` along the second axis, or `b = 1` along the first. -/
def A9T.LineGeom (a b L : ℕ) (d : ℤ × ℤ) : Prop :=
  (a = 1 ∧ d = (0, 1) ∧ L = b) ∨ (b = 1 ∧ d = (1, 0) ∧ L = a)

/-- **The caterpillar through every frame** (G at `1, 2` or `≥ 3`, the last standing for every
position where the tower is out of sight): the enabled robot proposes the step forward, the
others stay; every robot keeps its light. -/
theorem A9T.lineCore_eval (kc : Fin 3) (ph : Fin 2) (i : Fin 4) (d : ℤ × ℤ)
    (hd : d ∈ A9T.dirs) (f : GFrame) :
    A9T.lineCore (A9T.cols4 f (fun j => A9T.sc (A9T.posC kc ph j - A9T.posC kc ph i) d)
        A9T.col) =
      (A9T.col i, if i = A9T.en ph then some (f.fwd d) else none) := by
  obtain ⟨t, mi⟩ := f
  simp [A9T.dirs] at hd
  revert kc ph i t mi
  rcases hd with rfl | rfl <;> decide

/-- The state with G's distance to the tower capped at `3`. -/
def A9T.cap (s : A9T.LS) : Fin 3 := ⟨min s.k 2, by omega⟩

theorem A9T.off_cap (s : A9T.LS) (i j : Fin 4) :
    A9T.posL s j - A9T.posL s i = A9T.posC (A9T.cap s) s.ph j - A9T.posC (A9T.cap s) s.ph i ∨
      (2 < (A9T.posL s j - A9T.posL s i).natAbs ∧
        2 < (A9T.posC (A9T.cap s) s.ph j - A9T.posC (A9T.cap s) s.ph i).natAbs) := by
  obtain ⟨k, ph⟩ := s
  simp only [A9T.posL, A9T.cap]
  fin_cases i <;> fin_cases j <;> fin_cases ph <;> simp [A9T.posC] <;> omega

theorem A9T.mNorm_sc {d : ℤ × ℤ} (hd : d ∈ A9T.dirs) (x : ℤ) : mNorm (A9T.sc x d) = x.natAbs := by
  simp [A9T.dirs] at hd
  rcases hd with rfl | rfl <;> simp [mNorm, A9T.sc]

theorem A9T.sc_sub (x y : ℤ) (d : ℤ × ℤ) : A9T.sc x d - A9T.sc y d = A9T.sc (x - y) d := by
  simp only [A9T.sc, Prod.mk_sub_mk, sub_mul]

theorem A9T.sc_add1 (x : ℤ) (d : ℤ × ℤ) : A9T.sc x d + d = A9T.sc (x + 1) d := by
  obtain ⟨d1, d2⟩ := d
  simp only [A9T.sc, Prod.mk_add_mk, add_mul, one_mul]

theorem A9T.d_unit {a b L : ℕ} {d : ℤ × ℤ} (hd : A9T.LineGeom a b L d) : mNorm d = 1 := by
  rcases hd with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide

theorem A9T.d_mem {a b L : ℕ} {d : ℤ × ℤ} (hd : A9T.LineGeom a b L d) : d ∈ A9T.dirs := by
  rcases hd with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [A9T.dirs]

theorem A9T.inG_sc {a b L : ℕ} {d : ℤ × ℤ} (hd : A9T.LineGeom a b L d) (x : ℤ) :
    A9T.InG a b (A9T.sc x d) ↔ A9T.InL L x := by
  rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [A9T.InG, A9T.InL, A9T.sc, mul_zero, mul_one] <;>
    constructor <;> intro h <;> omega

theorem A9T.node_sc {a b L : ℕ} {d : ℤ × ℤ} (hd : A9T.LineGeom a b L d) (w : Fin a × Fin b) :
    ∃ x, A9T.InL L x ∧ gAx w = A9T.sc x d := by
  have h1 := w.1.isLt
  have h2 := w.2.isLt
  rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hw : (w.1 : ℕ) = 0 := by omega
    refine ⟨w.2.val, ⟨by omega, by omega⟩, ?_⟩
    simp [gAx, A9T.sc, hw]
  · have hw : (w.2 : ℕ) = 0 := by omega
    refine ⟨w.1.val, ⟨by omega, by omega⟩, ?_⟩
    simp [gAx, A9T.sc, hw]

open Classical in
/-- **The bridge** on lines: what each robot computes, through any frame. -/
theorem A9T.lineRobot {a b L : ℕ} {d : ℤ × ℤ} (hd : A9T.LineGeom a b L d) {s : A9T.LS}
    (adv : Fin 4 → GFrame) (cfg : Fin 4 → (Fin a × Fin b) × Fin 2)
    (hpos : ∀ j, gAx (cfg j).1 = A9T.sc (A9T.posL s j) d) (hcol : ∀ j, (cfg j).2 = A9T.col j)
    (i : Fin 4) :
    A9T.lineRule (egoView a b 2 adv cfg i) =
      (A9T.col i, if i = A9T.en s.ph ∧ A9T.InL L (A9T.posL s i + 1) then .step ((adv i).fwd d)
        else .stay) := by
  have hC := A9T.cols' adv cfg i (fun j => A9T.sc (A9T.posL s j - A9T.posL s i) d)
    (fun j => by rw [hpos, hpos, A9T.sc_sub]) A9T.col hcol
  have hC' := A9T.cols4_congr (adv i) (fun j => A9T.sc (A9T.posL s j - A9T.posL s i) d)
    (fun j => A9T.sc (A9T.posC (A9T.cap s) s.ph j - A9T.posC (A9T.cap s) s.ph i) d) A9T.col
    (fun j => by
      rcases A9T.off_cap s i j with h | ⟨h1, h2⟩
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨by rw [A9T.mNorm_sc (A9T.d_mem hd)]; exact h1,
          by rw [A9T.mNorm_sc (A9T.d_mem hd)]; exact h2⟩)
  have hev := A9T.lineCore_eval (A9T.cap s) s.ph i d (A9T.d_mem hd) (adv i)
  have hvis : (adv i).fwd d ∈ (egoView a b 2 adv cfg i).visible ↔
      A9T.InL L (A9T.posL s i + 1) := by
    rw [A9T.vis adv cfg i d (by have := A9T.d_unit hd; omega), hpos, A9T.sc_add1,
      A9T.inG_sc hd]
  unfold A9T.lineRule
  rw [hC, hC', hev]
  by_cases hi : i = A9T.en s.ph
  · rw [if_pos hi]
    dsimp only
    by_cases hin : A9T.InL L (A9T.posL s i + 1)
    · have hc1 : i = A9T.en s.ph ∧ A9T.InL L (A9T.posL s i + 1) := ⟨hi, hin⟩
      rw [if_pos (hvis.2 hin), if_pos hc1]
    · have hc1 : ¬ (i = A9T.en s.ph ∧ A9T.InL L (A9T.posL s i + 1)) := fun h => hin h.2
      have hnv : (adv i).fwd d ∉ (egoView a b 2 adv cfg i).visible := fun h => hin (hvis.1 h)
      rw [if_neg hnv, if_neg hc1]
  · have hc1 : ¬ (i = A9T.en s.ph ∧ A9T.InL L (A9T.posL s i + 1)) := fun h => hi h.1
    rw [if_neg hi, if_neg hc1] <;> rfl

/-! #### The abstract caterpillar -/

theorem A9T.inv_nxt {L : ℕ} {s : A9T.LS} (h : A9T.Inv L s) : A9T.Inv L (A9T.nxt L s) := by
  obtain ⟨k, ph⟩ := s
  by_cases hk : k + 3 < L <;> fin_cases ph <;> simp [A9T.Inv, A9T.nxt, hk] at h ⊢ <;> omega

theorem A9T.posL_nxt_other {L : ℕ} {s : A9T.LS} {j : Fin 4} (hj : j ≠ A9T.en s.ph) :
    A9T.posL (A9T.nxt L s) j = A9T.posL s j := by
  obtain ⟨k, ph⟩ := s
  by_cases hk : k + 3 < L <;> fin_cases ph <;> fin_cases j <;>
    simp [A9T.en, A9T.nxt, A9T.posL, A9T.posC, hk] at hj ⊢ <;> omega

theorem A9T.posL_nxt_in {L : ℕ} {s : A9T.LS} (h : A9T.Inv L s)
    (hin : A9T.InL L (A9T.posL s (A9T.en s.ph) + 1)) :
    A9T.posL (A9T.nxt L s) (A9T.en s.ph) = A9T.posL s (A9T.en s.ph) + 1 := by
  obtain ⟨k, ph⟩ := s
  unfold A9T.InL at hin
  fin_cases ph
  · have hk : k + 3 < L := by simp [A9T.posL, A9T.posC, A9T.en] at hin; omega
    simp [A9T.nxt, hk, A9T.posL, A9T.posC, A9T.en] <;> omega
  · simp [A9T.nxt, A9T.posL, A9T.posC, A9T.en] <;> omega

theorem A9T.nxt_out {L : ℕ} {s : A9T.LS} (h : A9T.Inv L s)
    (hin : ¬ A9T.InL L (A9T.posL s (A9T.en s.ph) + 1)) : A9T.nxt L s = s := by
  obtain ⟨k, ph⟩ := s
  unfold A9T.InL at hin
  fin_cases ph
  · have hk : ¬ k + 3 < L := by
      intro hk; apply hin; simp [A9T.posL, A9T.posC, A9T.en]; omega
    simp [A9T.nxt, hk]
  · exfalso; apply hin; simp [A9T.Inv] at h; simp [A9T.posL, A9T.posC, A9T.en]; omega

theorem A9T.step2 {L k : ℕ} (hk : k + 3 < L) : (A9T.nxt L)^[2] ⟨k, 0⟩ = ⟨k + 1, 0⟩ := by
  show A9T.nxt L (A9T.nxt L ⟨k, 0⟩) = ⟨k + 1, 0⟩
  simp [A9T.nxt, hk]

theorem A9T.iter2 {L : ℕ} : ∀ k : ℕ, k + 2 < L → (A9T.nxt L)^[2 * k] ⟨0, 0⟩ = ⟨k, 0⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, Function.iterate_add_apply, ih (by omega),
      A9T.step2 (by omega)]

theorem A9T.nxt_last {L : ℕ} (hL : 3 ≤ L) : A9T.nxt L ⟨L - 3, 0⟩ = ⟨L - 3, 0⟩ := by
  have h : ¬ (L - 3 + 3 < L) := by omega
  simp [A9T.nxt, h]

theorem A9T.line_visit {L : ℕ} {d : ℤ × ℤ} (hL : 3 ≤ L) (x : ℤ) (hx : A9T.InL L x) :
    ∃ k j, A9T.lpos d ((A9T.nxt L)^[k] ⟨0, 0⟩) j = A9T.sc x d := by
  obtain ⟨h0, h1⟩ := hx
  by_cases hx0 : x = 0
  · refine ⟨0, 2, ?_⟩
    unfold A9T.lpos A9T.posL
    congr 1
    simp [A9T.posC, hx0]
  · by_cases hx2 : x + 1 < L
    · refine ⟨2 * (x.toNat - 1), 0, ?_⟩
      rw [A9T.iter2 _ (by omega)]
      unfold A9T.lpos A9T.posL
      congr 1
      simp [A9T.posC] <;> omega
    · refine ⟨2 * (L - 3), 1, ?_⟩
      rw [A9T.iter2 _ (by omega)]
      unfold A9T.lpos A9T.posL
      congr 1
      simp [A9T.posC] <;> omega

open Classical in
/-- **One round on a line**: the enabled robot, if activated, performs the abstract move;
nothing else changes. -/
theorem A9T.lineRound {a b L : ℕ} {d : ℤ × ℤ} (hd : A9T.LineGeom a b L d)
    (alg : Algorithm (egoSystem a b 2 (Fin 2) 4) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, A9T.lineRule v)) {s : A9T.LS}
    (c : Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1))
    (hR : A9T.Real (A9T.Inv L) (A9T.lpos d) s c) (act : Set (Fin 4)) (adv : Fin 4 → GFrame) :
    A9T.Real (A9T.Inv L) (A9T.lpos d) (if A9T.en s.ph ∈ act then A9T.nxt L s else s)
      (step (egoSystem a b 2 (Fin 2) 4) alg act adv c) := by
  obtain ⟨hinv, hc⟩ := hR
  simp only [A9T.lpos] at hc
  have key : ∀ j, A9T.lineRule ((egoSystem a b 2 (Fin 2) 4).look adv (fun k => (c k).1) j) =
      (A9T.col j, if j = A9T.en s.ph ∧ A9T.InL L (A9T.posL s j + 1) then .step ((adv j).fwd d)
        else .stay) :=
    fun j => A9T.lineRobot hd adv (fun k => (c k).1) (fun k => (hc k).1) (fun k => (hc k).2) j
  have hother : ∀ j, j ≠ A9T.en s.ph →
      A9T.posL (if A9T.en s.ph ∈ act then A9T.nxt L s else s) j = A9T.posL s j := by
    intro j hj
    split_ifs
    · exact A9T.posL_nxt_other hj
    · rfl
  refine ⟨by split_ifs; exacts [A9T.inv_nxt hinv, hinv], fun j => ?_⟩
  simp only [A9T.lpos]
  by_cases hj : j ∈ act
  · refine ⟨?_, by simp only [step, hj, ↓reduceIte, halg, key] <;> rfl⟩
    simp only [step, hj, ↓reduceIte, halg, key]
    by_cases hje : j = A9T.en s.ph
    · subst hje
      rw [if_pos hj]
      by_cases hin : A9T.InL L (A9T.posL s (A9T.en s.ph) + 1)
      · have hc1 : A9T.en s.ph = A9T.en s.ph ∧ A9T.InL L (A9T.posL s (A9T.en s.ph) + 1) :=
          ⟨rfl, hin⟩
        have hin' : A9T.InG a b (gAx (c (A9T.en s.ph)).1.1 + d) := by
          rw [(hc _).1, A9T.sc_add1, A9T.inG_sc hd]; exact hin
        rw [if_pos hc1, A9T.move_step adv c _ d (A9T.d_unit hd) hin', (hc _).1, A9T.sc_add1,
          A9T.posL_nxt_in hinv hin]
      · have hc1 : ¬ (A9T.en s.ph = A9T.en s.ph ∧
            A9T.InL L (A9T.posL s (A9T.en s.ph) + 1)) := fun h => hin h.2
        rw [if_neg hc1, A9T.nxt_out hinv hin]
        exact (hc _).1
    · have hc1 : ¬ (j = A9T.en s.ph ∧ A9T.InL L (A9T.posL s j + 1)) := fun h => hje h.1
      rw [if_neg hc1, hother j hje]
      exact (hc j).1
  · simp only [step, hj, ↓reduceIte]
    by_cases hje : j = A9T.en s.ph
    · subst hje
      rw [if_neg hj]
      exact hc _
    · rw [hother j hje]
      exact hc j

theorem A9T.start_in {L : ℕ} (hL : 3 ≤ L) (i : Fin 4) : A9T.InL L (A9T.posL ⟨0, 0⟩ i) := by
  fin_cases i <;> simp [A9T.InL, A9T.posL, A9T.posC] <;> omega

open Classical in
theorem A9T.line (a b L : ℕ) (d : ℤ × ℤ) (hd : A9T.LineGeom a b L d) (hL : 3 ≤ L) :
    ∃ (start : Fin 4 → Fin a × Fin b)
      (rule : HopView (ℤ × ℤ) (Fin 2) → Fin 2 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem a b 2 (Fin 2) 4)
          { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (if i = 0 then 0 else 1 : Fin 2)), 0)) →
        e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf := by
  refine ⟨fun i => A9T.nodeAt (A9T.sc (A9T.posL ⟨0, 0⟩ i) d)
    ((A9T.inG_sc hd _).2 (A9T.start_in hL i)), A9T.lineRule, ?_⟩
  intro e h0 hfair
  have hround : ∀ (s : A9T.LS) t, A9T.Real (A9T.Inv L) (A9T.lpos d) s (e.conf t) →
      A9T.Real (A9T.Inv L) (A9T.lpos d) (if A9T.en s.ph ∈ e.sched t then A9T.nxt L s else s)
        (e.conf (t + 1)) := by
    intro s t h
    rw [e.step_eq]
    exact A9T.lineRound hd _ (fun _ _ => rfl) _ h _ _
  have hs0 : A9T.Real (A9T.Inv L) (A9T.lpos d) ⟨0, 0⟩ (e.conf 0) := by
    rw [h0]
    refine ⟨by simp [A9T.Inv]; omega, fun j => ⟨?_, rfl⟩⟩
    dsimp only
    rw [A9T.gAx_nodeAt]
    rfl
  have hK : A9T.nxt L ((A9T.nxt L)^[2 * (L - 3)] ⟨0, 0⟩) =
      (A9T.nxt L)^[2 * (L - 3)] ⟨0, 0⟩ := by
    rw [A9T.iter2 _ (by omega)]
    exact A9T.nxt_last hL
  refine A9T.goalG (A9T.Inv L) (A9T.lpos d) (fun s => A9T.en s.ph) (A9T.nxt L) e.conf e.sched
    hround hfair ⟨0, 0⟩ hs0 (fun v => ?_) _ hK
  obtain ⟨x, hx, hv⟩ := A9T.node_sc hd v
  rw [hv]
  exact A9T.line_visit hL x hx

theorem alg9Thin (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsize : a = 1 ∨ b = 1 ∨ (a = 2 ∧ b = 2)) :
    ∃ (start : Fin 4 → Fin a × Fin b)
      (rule : HopView (ℤ × ℤ) (Fin 2) → Fin 2 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem a b 2 (Fin 2) 4)
          { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (if i = 0 then 0 else 1 : Fin 2)), 0)) →
        e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf := by
  rcases hsize with rfl | rfl | ⟨rfl, rfl⟩
  · by_cases hb3 : 3 ≤ b
    · exact A9T.line 1 b b (0, 1) (Or.inl ⟨rfl, rfl, rfl⟩) hb3
    · exact A9T.static 1 b ha hb (by omega) (by omega)
  · by_cases ha3 : 3 ≤ a
    · exact A9T.line a 1 a (1, 0) (Or.inr ⟨rfl, rfl, rfl⟩) ha3
    · exact A9T.static a 1 ha hb (by omega) (by omega)
  · exact A9T.static 2 2 ha hb le_rfl le_rfl

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2
