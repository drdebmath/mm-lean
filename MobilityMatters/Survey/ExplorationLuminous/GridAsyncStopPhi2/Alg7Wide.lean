module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopPhi2

@[expose] public section

/-!
# [Nagahama2022Grid] §4.3.2, Algorithm 7: three robots, three colours, wide grids

Subtask of hub task #770 (variant `grid_async_stop_phi2` of `exploration-luminous`, audit #243).
Three robots `G = 0`, `W = 1`, `B = 2` (robot `i` starts with colour `i`, Algorithm 7's initial
configuration `{(v0,0,{G}), (v0,1,{W}), (v1,0,{B})}`), `φ = 2`, no common chirality (every frame,
reflections included), fair atomic rounds (GR-async), on the source's grids (`m ≥ 2, n ≥ 3`, either
orientation). The rule may depend on the sides (GR3).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-!
## Status

| source | Lean name | status |
|---|---|---|
| [Nagahama2022Grid] §4.3.2 (PDF p. 18, Algorithm 7 p. 89 IJNC): three robots, colours G, W, B (robot `i` shows `i`), `φ = 2`, no chirality, terminating exploration of the grids `m ≥ 2, n ≥ 3` (either orientation) under every fair round schedule and every frame (reflections included) | `alg7Wide` | PROVED (on every grid `a, b ≥ 2`) |
| the rule (lights only, local names, decision list on the colours; the first candidate step that is a visible node) | `A7W.core`, `A7W.egoRule` | definitions |
| what each robot computes through any of the eight frames, in all seven phases and both travel directions | `A7W.core_eval` (`decide`), `A7W.robot` | PROVED |
| one round under any activated set; at most one robot enabled | `A7W.round`, `A7W.nxt_pos`, `A7W.inv_nxt` | PROVED |
| the sweep visits every node and ends in a fixed point | `A7W.passes`, `A7W.visit`, `A7W.final`, `A7W.goalG` | PROVED |
| [Nagahama2022Grid] Algorithm 7 itself (its rules and Figs. 13-14) | — | NOT FORMALISED (the statement is existential) |

**The witness is our own rule with Algorithm 7's resources, not Algorithm 7.** The start colours
are the stub's (G = 0, W = 1, B = 2). The three robots form an L over two neighbouring lines: G and
W on the upper line (W ahead), B on the lower line under W. One step of the formation: W steps
forward (it sees G behind it and B below it), G steps forward (W two ahead), B steps forward (G
above it, W diagonal ahead). At the wall W cannot step forward; it steps up instead (its second
candidate, away from B), and a five-move turn (W back, G forward, G up, B up) leaves the formation
one line higher travelling the other way. When W can step neither forward nor up, no robot is
enabled. Every direction is read off the positions of the others (G, W, B are told apart by their
lights), so the eight frames, reflections included, give the same moves; in every reachable
configuration exactly one robot proposes a step. A Python consistency search over all views (every
robot, every frame) was run before the proof. The source's correctness argument is by figures
only; this proof does not depend on it.

Deviations of the model used (audit #243, engine findings cited, not re-reported): GR-async (fair
atomic rounds, not interleaved ASYNC phases), GR3 (the rule does not read the sides; the start
does not either), G1 (the goal is "every node visited and the configuration eventually constant";
the run ends in a configuration with no enabled robot). No towers ever form, so each robot reads its
own light as the single colour on its node (GR-self does not arise). The proof covers every grid
with `a, b ≥ 2` (the `2 × 2` grid included); the stub asks for the source's grids only.

Import closure: the stub's single import only. The grid helpers (`A7W.InG` .. `A7W.goalG`) and
`A7W.units`, `A7W.diags` are shared: `Alg7Thin.lean` (task #1117) imports this file and uses them
(hub task #1150, 3 Dec 2026, which removed its copies under the prefix `A7T`).
-/

/-! ### Grid helpers -/

/-- The axial coordinates of the nodes of the `a × b` grid. -/
abbrev A7W.InG (a b : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < a ∧ 0 ≤ z.2 ∧ z.2 < b

/-- The node at axial coordinates inside the grid. -/
def A7W.nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : A7W.InG a b z) : Fin a × Fin b :=
  (⟨z.1.toNat, by unfold A7W.InG at h; omega⟩, ⟨z.2.toNat, by unfold A7W.InG at h; omega⟩)

theorem A7W.gAx_nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : A7W.InG a b z) : gAx (A7W.nodeAt z h) = z := by
  obtain ⟨x, y⟩ := z
  unfold A7W.InG at h
  simp only [gAx, A7W.nodeAt, Prod.mk.injEq]
  constructor <;> simp <;> omega

theorem A7W.InG_gAx {a b : ℕ} (w : Fin a × Fin b) : A7W.InG a b (gAx w) := by
  have h1 := w.1.isLt; have h2 := w.2.isLt
  simp only [gAx, A7W.InG]; omega

/-- The view of three robots as an explicit sum. -/
theorem A7W.fin3_map {α : Type*} (P : Fin 3 → Prop) [DecidablePred P] (g : Fin 3 → α) :
    (Finset.univ.filter P).val.map g =
      (if P 0 then {g 0} else 0) + ((if P 1 then {g 1} else 0) + (if P 2 then {g 2} else 0)) := by
  have : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := rfl
  rw [Finset.filter_val, this]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;>
    (simp [h0, h1, h2, Multiset.filter_singleton]; try exact Multiset.cons_swap _ _ _)

/-- The colours seen through the frame `f`, the offsets `o` of the three robots and their
lights `col`. -/
def A7W.cols3 (f : GFrame) (o : Fin 3 → ℤ × ℤ) (col : Fin 3 → Fin 3) (δ : ℤ × ℤ) :
    Multiset (Fin 3) :=
  (if mNorm (o 0) ≤ 2 ∧ f.fwd (o 0) = δ then {col 0} else 0) +
    ((if mNorm (o 1) ≤ 2 ∧ f.fwd (o 1) = δ then {col 1} else 0) +
      (if mNorm (o 2) ≤ 2 ∧ f.fwd (o 2) = δ then {col 2} else 0))

theorem A7W.cols' {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 3)
    (i : Fin 3) (o : Fin 3 → ℤ × ℤ) (ho : ∀ j, gAx (cfg j).1 - gAx (cfg i).1 = o j)
    (col : Fin 3 → Fin 3) (hc : ∀ j, (cfg j).2 = col j) :
    (egoView a b 2 adv cfg i).colours = A7W.cols3 (adv i) o col := by
  funext δ
  have h1 : o = fun j => gAx (cfg j).1 - gAx (cfg i).1 := funext fun j => (ho j).symm
  have h2 : col = fun j => (cfg j).2 := funext fun j => (hc j).symm
  subst h1
  subst h2
  unfold A7W.cols3
  exact A7W.fin3_map _ _

theorem A7W.vis {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 3)
    (i : Fin 3) (s : ℤ × ℤ) (hs : mNorm s ≤ 2) :
    (adv i).fwd s ∈ (egoView a b 2 adv cfg i).visible ↔ A7W.InG a b (gAx (cfg i).1 + s) := by
  constructor
  · rintro ⟨w, -, hw⟩
    have h := GFrame.fwd_injective _ hw
    rw [show gAx (cfg i).1 + s = gAx w by rw [← h]; abel]
    exact A7W.InG_gAx w
  · intro h
    refine ⟨A7W.nodeAt _ h, ?_, ?_⟩ <;> rw [A7W.gAx_nodeAt, add_sub_cancel_left]
    exact hs

theorem A7W.move_step {a b : ℕ} (adv : Fin 3 → GFrame)
    (c : Configuration (egoSystem a b 2 (Fin 3) 3) (Fin 1)) (i : Fin 3) (d : ℤ × ℤ)
    (hd : mNorm d = 1) (hin : A7W.InG a b (gAx (c i).1.1 + d)) :
    gAx ((egoSystem a b 2 (Fin 3) 3).move adv (fun j => (c j).1) i (.step ((adv i).fwd d))) =
      gAx (c i).1.1 + d := by
  have hw0 : gAx (A7W.nodeAt _ hin) - gAx (c i).1.1 = d := by
    rw [A7W.gAx_nodeAt, add_sub_cancel_left]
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
`j`. -/
def A7W.Real {a b : ℕ} {σ : Type} (I : σ → Prop) (pos : σ → Fin 3 → ℤ × ℤ) (s : σ)
    (c : Configuration (egoSystem a b 2 (Fin 3) 3) (Fin 1)) : Prop :=
  I s ∧ ∀ j, gAx (c j).1.1 = pos s j ∧ (c j).1.2 = j

theorem A7W.real_unique {a b : ℕ} {σ : Type} {I : σ → Prop} {pos : σ → Fin 3 → ℤ × ℤ} {s : σ}
    {c c' : Configuration (egoSystem a b 2 (Fin 3) 3) (Fin 1)} (h : A7W.Real I pos s c)
    (h' : A7W.Real I pos s c') : c = c' := by
  funext j
  exact Prod.ext (Prod.ext (gAx_injective _ _ ((h.2 j).1.trans (h'.2 j).1.symm))
    ((h.2 j).2.trans (h'.2 j).2.symm)) (Subsingleton.elim _ _)

open Classical in
/-- **The goal from an abstract tour**: if a round moves the abstract state exactly when its
enabled robot is activated, fairness drives the run through the tour; a tour that visits every
node and ends in a fixed point gives the terminating goal. -/
theorem A7W.goalG {a b : ℕ} {σ : Type} (I : σ → Prop) (pos : σ → Fin 3 → ℤ × ℤ)
    (en : σ → Fin 3) (nx : σ → σ) (conf : ℕ → Configuration (egoSystem a b 2 (Fin 3) 3) (Fin 1))
    (sched : ℕ → Set (Fin 3))
    (hround : ∀ s t, A7W.Real I pos s (conf t) →
      A7W.Real I pos (if en s ∈ sched t then nx s else s) (conf (t + 1)))
    (hfair : ∀ r t, ∃ t' ≥ t, r ∈ sched t') (s0 : σ) (h0 : A7W.Real I pos s0 (conf 0))
    (hvis : ∀ v : Fin a × Fin b, ∃ k j, pos (nx^[k] s0) j = gAx v)
    (K : ℕ) (hK : nx (nx^[K] s0) = nx^[K] s0) :
    Survey.ObliviousExploration.TerminatingGoal conf := by
  have prog : ∀ s t, A7W.Real I pos s (conf t) → ∃ t', A7W.Real I pos (nx s) (conf t') := by
    intro s t h
    obtain ⟨t1, ht1, hin⟩ := hfair (en s) t
    have key : ∀ d u, t1 = u + d → A7W.Real I pos s (conf u) →
        ∃ t', A7W.Real I pos (nx s) (conf t') := by
      intro d
      induction d with
      | zero =>
        intro u hu hR
        have hr := hround s u hR
        have hin' : en s ∈ sched u := by rw [show u = t1 by omega]; exact hin
        rw [ite_eq_left hin'] at hr
        exact ⟨u + 1, hr⟩
      | succ d ih =>
        intro u hu hR
        have hr := hround s u hR
        by_cases hm : en s ∈ sched u
        · rw [ite_eq_left hm] at hr; exact ⟨u + 1, hr⟩
        · rw [ite_eq_right hm] at hr; exact ih (u + 1) (by omega) hr
    exact key (t1 - t) t (by omega) h
  have iter : ∀ k, ∃ t, A7W.Real I pos (nx^[k] s0) (conf t) := by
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
    have stay : ∀ m, A7W.Real I pos (nx^[K] s0) (conf (t + m)) := by
      intro m
      induction m with
      | zero => exact ht
      | succ m ih =>
        have hr := hround _ _ ih
        rw [hK, ite_self] at hr
        exact hr
    refine ⟨t, fun t' ht' => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
    exact A7W.real_unique (stay m) ht

/-! ### The rule -/

/-- The four unit displacements. -/
def A7W.units : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- The four diagonal displacements. -/
def A7W.diags : List (ℤ × ℤ) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- **The rule on the colours of the view**: the robot's light and its candidate steps, in order
(the robot takes the first candidate inside the grid). G = 0, W = 1, B = 2 are told apart by
their lights; every direction is read off the positions of the others, so no chirality is used. -/
def A7W.core (C : ℤ × ℤ → Multiset (Fin 3)) : Fin 3 × List (ℤ × ℤ) :=
  let adj := fun c : Fin 3 => A7W.units.find? fun u => decide (C u = {c})
  let dg := fun c : Fin 3 => A7W.diags.find? fun g => decide (C g = {c})
  let st := fun c : Fin 3 => A7W.units.find? fun u => decide (C (u + u) = {c})
  if C 0 = {1} then
    (1, match adj 0, adj 2, dg 0, st 2 with
      | some u, some w, _, _ => [-u, -w]
      | _, _, some g, some w => [g - w]
      | _, _, _, _ => [])
  else if C 0 = {0} then
    (0, match st 1, adj 1, dg 2, dg 1, adj 2 with
      | some w, _, _, _, _ => [w]
      | none, some u, some g, _, _ => if mNorm (g + u) = 1 then [g + u] else []
      | none, _, _, some _, some w => [-w]
      | _, _, _, _, _ => [])
  else if C 0 = {2} then
    (2, match adj 0, dg 1, st 0 with
      | some u, some g, _ => [g - u]
      | _, _, some w => [w]
      | _, _, _ => [])
  else (0, [])

/-- The action of a chosen step. -/
def A7W.actOf : Option (ℤ × ℤ) → RobotAct (ℤ × ℤ)
  | some δ => .step δ
  | none => .stay

open Classical in
/-- **The rule**: the light of `A7W.core`, and its first candidate that is a visible node. -/
noncomputable def A7W.egoRule (v : HopView (ℤ × ℤ) (Fin 3)) : Fin 3 × RobotAct (ℤ × ℤ) :=
  ((A7W.core v.colours).1,
    A7W.actOf ((A7W.core v.colours).2.find? fun δ => decide (δ ∈ v.visible)))

/-! ### The abstract sweep

Pass coordinates `(u, v)`: `u` along the travel (the first axis, reversed on odd passes), `v`
across (the second axis). Phases: `0` = P0 (W leads on the upper line), `1`, `2` the rest of a
step of the formation, `3`-`6` the turn at the wall. -/

/-- The pass abscissa of robot `j` in phase `ph`. -/
def A7W.U : Fin 7 → Fin 3 → ℤ :=
  ![![0, 1, 1], ![0, 2, 1], ![1, 2, 1], ![0, 1, 1], ![0, 0, 1], ![1, 0, 1], ![1, 0, 1]]

/-- The pass ordinate of robot `j` in phase `ph`. -/
def A7W.V : Fin 7 → Fin 3 → ℤ :=
  ![![1, 1, 0], ![1, 1, 0], ![1, 1, 0], ![1, 2, 0], ![1, 2, 0], ![1, 2, 0], ![2, 2, 0]]

/-- The robot enabled in phase `ph`. -/
def A7W.en : Fin 7 → Fin 3 := ![1, 0, 2, 1, 0, 0, 2]

/-- The candidate steps of the enabled robot, in pass coordinates. -/
def A7W.cand : Fin 7 → List (ℤ × ℤ) :=
  ![[(1, 0), (0, 1)], [(1, 0)], [(1, 0)], [(-1, 0)], [(1, 0)], [(0, 1)], [(0, 1)]]

/-- Pass coordinates to axial displacements. -/
def A7W.glob (dir : Bool) (p : ℤ × ℤ) : ℤ × ℤ := (if dir then p.1 else -p.1, p.2)

/-- The offset of robot `j` seen from robot `i`. -/
def A7W.off (dir : Bool) (ph : Fin 7) (i j : Fin 3) : ℤ × ℤ :=
  A7W.glob dir (A7W.U ph j - A7W.U ph i, A7W.V ph j - A7W.V ph i)

/-- **The rule through every frame** (the eight symmetries): the enabled robot proposes its
candidates, the others stay; every robot keeps its light. -/
theorem A7W.core_eval (dir : Bool) (ph : Fin 7) (i : Fin 3) (f : GFrame) :
    A7W.core (A7W.cols3 f (A7W.off dir ph i) id) =
      (i, if i = A7W.en ph then (A7W.cand ph).map (fun δ => f.fwd (A7W.glob dir δ)) else []) := by
  obtain ⟨t, mi⟩ := f
  revert dir ph i t mi
  decide

theorem A7W.cand_unit (dir : Bool) (ph : Fin 7) :
    ∀ δ ∈ (A7W.cand ph).map (A7W.glob dir), mNorm δ = 1 := by
  revert dir ph
  decide

/-- An abstract state: pass `y` (lines `y`, `y + 1`), position `k` along the travel, direction
`dir`, phase `ph`. -/
structure A7W.St where
  y : ℕ
  k : ℤ
  dir : Bool
  ph : Fin 7

/-- The axial abscissa of the pass abscissa `u`. -/
def A7W.col (a : ℕ) (s : A7W.St) (u : ℤ) : ℤ := if s.dir then s.k + u else (a : ℤ) - 1 - (s.k + u)

/-- The position of robot `j`. -/
def A7W.pos (a : ℕ) (s : A7W.St) (j : Fin 3) : ℤ × ℤ :=
  (A7W.col a s (A7W.U s.ph j), (s.y : ℤ) + A7W.V s.ph j)

theorem A7W.pos_sub {a : ℕ} (s : A7W.St) (i j : Fin 3) :
    A7W.pos a s j - A7W.pos a s i = A7W.off s.dir s.ph i j := by
  obtain ⟨y, k, dir, ph⟩ := s
  cases dir <;> simp only [A7W.pos, A7W.col, A7W.off, A7W.glob, Prod.mk_sub_mk] <;> simp

/-- The step the enabled robot takes: its first candidate inside the grid. -/
def A7W.target (a b : ℕ) (s : A7W.St) : Option (ℤ × ℤ) :=
  ((A7W.cand s.ph).map (A7W.glob s.dir)).find?
    fun δ => decide (A7W.InG a b (A7W.pos a s (A7W.en s.ph) + δ))

/-- The abstract move. -/
def A7W.nxt (a b : ℕ) (s : A7W.St) : A7W.St :=
  if s.ph = 0 then
    (if s.k + 2 < a then { s with ph := 1 } else if s.y + 2 < b then { s with ph := 3 } else s)
  else if s.ph = 1 then { s with ph := 2 }
  else if s.ph = 2 then { s with k := s.k + 1, ph := 0 }
  else if s.ph = 3 then { s with ph := 4 }
  else if s.ph = 4 then { s with ph := 5 }
  else if s.ph = 5 then { s with ph := 6 }
  else ⟨s.y + 1, -1, !s.dir, 2⟩

/-- The invariant: the formation is inside the grid; the turn happens at the wall. -/
def A7W.Inv (a b : ℕ) (s : A7W.St) : Prop :=
  2 ≤ a ∧ s.y + 2 ≤ b ∧ (s.ph = 0 → 0 ≤ s.k ∧ s.k + 2 ≤ a) ∧
    (s.ph = 1 → 0 ≤ s.k ∧ s.k + 3 ≤ a) ∧ (s.ph = 2 → -1 ≤ s.k ∧ s.k + 3 ≤ a) ∧
    (3 ≤ s.ph.val → s.k + 2 = a ∧ s.y + 3 ≤ b)

theorem A7W.inv_nxt {a b : ℕ} {s : A7W.St} (h : A7W.Inv a b s) : A7W.Inv a b (A7W.nxt a b s) := by
  obtain ⟨y, k, dir, ph⟩ := s
  simp only [A7W.Inv] at h
  obtain ⟨ha, hb, h0, h1, h2, h3⟩ := h
  fin_cases ph <;> simp at h0 h1 h2 h3 <;> simp only [A7W.nxt] <;> simp <;>
    (try split_ifs) <;> simp [A7W.Inv] <;> omega

theorem A7W.find_cons (x : ℤ × ℤ) (r : List (ℤ × ℤ)) (q : ℤ × ℤ → Bool) :
    (x :: r).find? q = if q x then some x else r.find? q := by
  simp only [List.find?_cons]; cases q x <;> rfl

theorem A7W.nxt_pos {a b : ℕ} {s : A7W.St} (h : A7W.Inv a b s) (j : Fin 3) :
    A7W.pos a (A7W.nxt a b s) j =
      if j = A7W.en s.ph then
        (match A7W.target a b s with
          | some δ => A7W.pos a s j + δ
          | none => A7W.pos a s j)
      else A7W.pos a s j := by
  obtain ⟨y, k, dir, ph⟩ := s
  simp only [A7W.Inv] at h
  obtain ⟨ha, hb, h0, h1, h2, h3⟩ := h
  fin_cases ph <;> simp at h0 h1 h2 h3 <;> cases dir <;> fin_cases j <;>
    simp [A7W.nxt, A7W.target, A7W.pos, A7W.col, A7W.en, A7W.U, A7W.V, A7W.cand, A7W.glob,
      A7W.InG, A7W.find_cons] <;> (try split_ifs) <;> simp_all [A7W.glob, Prod.ext_iff] <;> omega

theorem A7W.target_spec {a b : ℕ} {s : A7W.St} {δ : ℤ × ℤ} (h : A7W.target a b s = some δ) :
    mNorm δ = 1 ∧ A7W.InG a b (A7W.pos a s (A7W.en s.ph) + δ) := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  exact ⟨A7W.cand_unit s.dir s.ph δ hm, of_decide_eq_true hp⟩

theorem A7W.find_map (L : List (ℤ × ℤ)) (p q : ℤ × ℤ → Bool) (g : ℤ × ℤ → ℤ × ℤ)
    (h : ∀ δ ∈ L, p (g δ) = q δ) : (L.map g).find? p = (L.find? q).map g := by
  induction L with
  | nil => rfl
  | cons x r ih =>
    simp only [List.map_cons, List.find?_cons, h x (by simp)]
    cases q x
    · exact ih (fun δ hδ => h δ (by simp [hδ]))
    · rfl

/-- **The bridge**: what each robot computes, through any frame. -/
theorem A7W.robot {a b : ℕ} (s : A7W.St) (adv : Fin 3 → GFrame)
    (cfg : Fin 3 → (Fin a × Fin b) × Fin 3)
    (hpos : ∀ j, gAx (cfg j).1 = A7W.pos a s j) (hcol : ∀ j, (cfg j).2 = j) (i : Fin 3) :
    A7W.egoRule (egoView a b 2 adv cfg i) =
      (i, if i = A7W.en s.ph then A7W.actOf ((A7W.target a b s).map (adv i).fwd)
        else RobotAct.stay) := by
  have hC := A7W.cols' adv cfg i (A7W.off s.dir s.ph i) (fun j => by
    rw [hpos, hpos]; exact A7W.pos_sub s i j) id hcol
  unfold A7W.egoRule
  rw [hC, A7W.core_eval]
  by_cases hi : i = A7W.en s.ph
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hm : ((A7W.cand s.ph).map fun δ => (adv (A7W.en s.ph)).fwd (A7W.glob s.dir δ)) =
        ((A7W.cand s.ph).map (A7W.glob s.dir)).map (adv (A7W.en s.ph)).fwd := by
      rw [List.map_map]; rfl
    rw [hm, A7W.find_map _ _
      (fun δ => decide (A7W.InG a b (A7W.pos a s (A7W.en s.ph) + δ)))]
    · rfl
    · intro δ hδ
      have h1 := A7W.cand_unit s.dir s.ph δ hδ
      rw [decide_eq_decide, A7W.vis adv cfg _ δ (by omega), hpos]
  · rw [ite_eq_right hi, ite_eq_right hi]
    rfl

open Classical in
/-- **One round**: the enabled robot, if activated, performs the abstract move. -/
theorem A7W.round {a b : ℕ} (alg : Algorithm (egoSystem a b 2 (Fin 3) 3) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, A7W.egoRule v)) {s : A7W.St}
    (c : Configuration (egoSystem a b 2 (Fin 3) 3) (Fin 1))
    (hR : A7W.Real (A7W.Inv a b) (A7W.pos a) s c) (act : Set (Fin 3)) (adv : Fin 3 → GFrame) :
    A7W.Real (A7W.Inv a b) (A7W.pos a) (if A7W.en s.ph ∈ act then A7W.nxt a b s else s)
      (step (egoSystem a b 2 (Fin 3) 3) alg act adv c) := by
  obtain ⟨hinv, hc⟩ := hR
  have key : ∀ j, A7W.egoRule ((egoSystem a b 2 (Fin 3) 3).look adv (fun k => (c k).1) j) =
      (j, if j = A7W.en s.ph then A7W.actOf ((A7W.target a b s).map (adv j).fwd)
        else RobotAct.stay) :=
    fun j => A7W.robot s adv (fun k => (c k).1) (fun k => (hc k).1) (fun k => (hc k).2) j
  refine ⟨by split_ifs; exacts [A7W.inv_nxt hinv, hinv], fun j => ?_⟩
  by_cases hj : j ∈ act
  · refine ⟨?_, by simp only [step, hj, ↓reduceIte, halg, key]; rfl⟩
    simp only [step, hj, ↓reduceIte, halg, key]
    by_cases hje : j = A7W.en s.ph
    · subst hje
      rw [ite_eq_left hj, ite_eq_left rfl, A7W.nxt_pos hinv, ite_eq_left rfl]
      rcases ht : A7W.target a b s with _ | δ
      · exact (hc _).1
      · obtain ⟨hd, hin⟩ := A7W.target_spec ht
        rw [← (hc _).1] at hin ⊢
        exact A7W.move_step adv c _ δ hd hin
    · rw [ite_eq_right hje]
      have : A7W.pos a (if A7W.en s.ph ∈ act then A7W.nxt a b s else s) j = A7W.pos a s j := by
        split_ifs
        · rw [A7W.nxt_pos hinv, ite_eq_right hje]
        · rfl
      rw [this]
      exact (hc j).1
  · simp only [step, hj, ↓reduceIte]
    by_cases hje : j = A7W.en s.ph
    · subst hje
      rw [ite_eq_right hj]
      exact hc _
    · have : A7W.pos a (if A7W.en s.ph ∈ act then A7W.nxt a b s else s) j = A7W.pos a s j := by
        split_ifs
        · rw [A7W.nxt_pos hinv, ite_eq_right hje]
        · rfl
      rw [this]
      exact hc j
/-! ### The tour -/

/-- The start: pass `0`, G at `(0, 1)`, W at `(1, 1)`, B at `(0, 0)`. -/
def A7W.s0 : A7W.St := ⟨0, -1, true, 2⟩

theorem A7W.step3 {a b y : ℕ} {k : ℤ} {d : Bool} (hk : k + 3 < a) :
    (A7W.nxt a b)^[3] ⟨y, k, d, 2⟩ = ⟨y, k + 1, d, 2⟩ := by
  have h : k + 1 + 2 < (a : ℤ) := by omega
  show A7W.nxt a b (A7W.nxt a b (A7W.nxt a b _)) = _
  simp [A7W.nxt, h]

theorem A7W.iter {a b y : ℕ} {d : Bool} :
    ∀ m : ℕ, (m : ℤ) + 2 ≤ a → (A7W.nxt a b)^[3 * m] ⟨y, -1, d, 2⟩ = ⟨y, (m : ℤ) - 1, d, 2⟩ := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [show 3 * (m + 1) = 3 + 3 * m by ring, Function.iterate_add_apply, ih (by push_cast at hm; omega),
      A7W.step3 (by push_cast at hm; omega)]
    congr 1
    push_cast
    ring

theorem A7W.reachP0 {a b y : ℕ} {d : Bool} (m : ℕ) (hm : m + 2 ≤ a) :
    (A7W.nxt a b)^[1 + 3 * m] ⟨y, -1, d, 2⟩ = ⟨y, m, d, 0⟩ := by
  rw [Function.iterate_add_apply, A7W.iter m (by omega), Function.iterate_one]
  simp [A7W.nxt]

theorem A7W.turn {a b y : ℕ} {d : Bool} (hy : y + 2 < b) :
    (A7W.nxt a b)^[5] ⟨y, (a : ℤ) - 2, d, 0⟩ = ⟨y + 1, -1, !d, 2⟩ := by
  show A7W.nxt a b (A7W.nxt a b (A7W.nxt a b (A7W.nxt a b (A7W.nxt a b _)))) = _
  simp [A7W.nxt, hy]

theorem A7W.pass {a b y : ℕ} {d : Bool} (ha : 2 ≤ a) (hy : y + 2 < b) :
    (A7W.nxt a b)^[3 * a] ⟨y, -1, d, 2⟩ = ⟨y + 1, -1, !d, 2⟩ := by
  rw [show 3 * a = 5 + (1 + 3 * (a - 2)) by omega, Function.iterate_add_apply,
    A7W.reachP0 _ (by omega), show (((a - 2 : ℕ)) : ℤ) = (a : ℤ) - 2 by omega, A7W.turn hy]

theorem A7W.passes {a b : ℕ} (ha : 2 ≤ a) :
    ∀ y : ℕ, y + 2 ≤ b → ∃ d, (A7W.nxt a b)^[3 * a * y] A7W.s0 = ⟨y, -1, d, 2⟩ := by
  intro y
  induction y with
  | zero => intro _; exact ⟨true, rfl⟩
  | succ y ih =>
    intro hy
    obtain ⟨d, hd⟩ := ih (by omega)
    refine ⟨!d, ?_⟩
    rw [show 3 * a * (y + 1) = 3 * a + 3 * a * y by ring, Function.iterate_add_apply, hd,
      A7W.pass ha (by omega)]

theorem A7W.final {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    A7W.nxt a b ((A7W.nxt a b)^[(1 + 3 * (a - 2)) + 3 * a * (b - 2)] A7W.s0) =
      (A7W.nxt a b)^[(1 + 3 * (a - 2)) + 3 * a * (b - 2)] A7W.s0 := by
  obtain ⟨d, hd⟩ := A7W.passes (b := b) ha (b - 2) (by omega)
  rw [Function.iterate_add_apply, hd, A7W.reachP0 _ (by omega)]
  have h1 : ¬ (((a - 2 : ℕ) : ℤ) + 2 < a) := by omega
  have h2 : ¬ (b - 2 + 2 < b) := by omega
  simp [A7W.nxt, h1, h2]

theorem A7W.visit {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (x r : ℕ) (hx : x < a) (hr : r < b) :
    ∃ k j, A7W.pos a ((A7W.nxt a b)^[k] A7W.s0) j = ((x : ℤ), (r : ℤ)) := by
  obtain ⟨d, hd⟩ := A7W.passes (b := b) ha (min r (b - 2)) (by omega)
  have hm : ∀ m : ℕ, m + 2 ≤ a → (A7W.nxt a b)^[(1 + 3 * m) + 3 * a * (min r (b - 2))] A7W.s0 =
      ⟨min r (b - 2), m, d, 0⟩ := fun m hm => by
    rw [Function.iterate_add_apply, hd, A7W.reachP0 _ hm]
  by_cases hrow : r + 2 ≤ b
  · have hy : min r (b - 2) = r := by omega
    cases d
    · by_cases hx0 : x + 1 = a
      · refine ⟨3 * a * (min r (b - 2)), 2, ?_⟩
        rw [hd]
        simp [A7W.pos, A7W.col, A7W.U, A7W.V, Prod.ext_iff]
        omega
      · refine ⟨_, 2, by
          rw [hm (a - 2 - x) (by omega)]
          simp [A7W.pos, A7W.col, A7W.U, A7W.V, Prod.ext_iff]
          omega⟩
    · by_cases hx0 : x = 0
      · refine ⟨3 * a * (min r (b - 2)), 2, ?_⟩
        rw [hd]
        simp [A7W.pos, A7W.col, A7W.U, A7W.V, Prod.ext_iff]
        omega
      · refine ⟨_, 2, by
          rw [hm (x - 1) (by omega)]
          simp [A7W.pos, A7W.col, A7W.U, A7W.V, Prod.ext_iff]
          omega⟩
  · have hy : min r (b - 2) = b - 2 := by omega
    cases d
    · by_cases hx0 : x = 0
      · refine ⟨_, 1, by
          rw [hm (a - 2) (by omega)]
          simp [A7W.pos, A7W.col, A7W.U, A7W.V, Prod.ext_iff]
          omega⟩
      · refine ⟨_, 0, by
          rw [hm (a - 1 - x) (by omega)]
          simp [A7W.pos, A7W.col, A7W.U, A7W.V, Prod.ext_iff]
          omega⟩
    · by_cases hx0 : x + 1 = a
      · refine ⟨_, 1, by
          rw [hm (a - 2) (by omega)]
          simp [A7W.pos, A7W.col, A7W.U, A7W.V, Prod.ext_iff]
          omega⟩
      · refine ⟨_, 0, by
          rw [hm x (by omega)]
          simp [A7W.pos, A7W.col, A7W.U, A7W.V, Prod.ext_iff]
          omega⟩

theorem A7W.start_in {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (i : Fin 3) :
    A7W.InG a b (A7W.pos a A7W.s0 i) := by
  fin_cases i <;> simp [A7W.InG, A7W.pos, A7W.col, A7W.s0, A7W.U, A7W.V] <;> omega

theorem alg7Wide (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsize : (2 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 2 ≤ b)) :
    ∃ (start : Fin 3 → Fin a × Fin b)
      (rule : HopView (ℤ × ℤ) (Fin 3) → Fin 3 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem a b 2 (Fin 3) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 3), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (i : Fin 3)), 0)) →
        e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf := by
  classical
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  refine ⟨fun i => A7W.nodeAt (A7W.pos a A7W.s0 i) (A7W.start_in ha2 hb2 i), A7W.egoRule, ?_⟩
  intro e h0 hfair
  have hround : ∀ (s : A7W.St) t, A7W.Real (A7W.Inv a b) (A7W.pos a) s (e.conf t) →
      A7W.Real (A7W.Inv a b) (A7W.pos a)
        (if A7W.en s.ph ∈ e.sched t then A7W.nxt a b s else s) (e.conf (t + 1)) := by
    intro s t h
    rw [e.step_eq]
    exact A7W.round _ (fun _ _ => rfl) _ h _ _
  have hs0 : A7W.Real (A7W.Inv a b) (A7W.pos a) A7W.s0 (e.conf 0) := by
    rw [h0]
    refine ⟨?_, fun j => ⟨?_, rfl⟩⟩
    · simp [A7W.Inv, A7W.s0]; omega
    · exact A7W.gAx_nodeAt _ (A7W.start_in ha2 hb2 j)
  refine A7W.goalG (A7W.Inv a b) (A7W.pos a) (fun s => A7W.en s.ph) (A7W.nxt a b) e.conf
    e.sched hround hfair A7W.s0 hs0 (fun v => ?_) _ (A7W.final ha2 hb2)
  obtain ⟨k, j, hk⟩ := A7W.visit ha2 hb2 v.1.val v.2.val v.1.isLt v.2.isLt
  exact ⟨k, j, hk⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2
