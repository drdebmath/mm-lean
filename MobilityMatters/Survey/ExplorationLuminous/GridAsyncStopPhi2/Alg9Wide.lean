module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridAsyncStopPhi2

@[expose] public section

/-!
# [Nagahama2022Grid] §4.3.4, Algorithm 9: four robots, two colours, wide grids

Subtask of hub task #770 (variant `grid_async_stop_phi2` of `exploration-luminous`, audit #243).
Four robots, colours `G = 0`, `W = 1`; robot `0` starts `G`, robots `1, 2, 3` start `W` (Algorithm 9's
initial configuration `{(v0,0,{G}), (v0,1,{W}), (v0,2,{W}), (v1,0,{W})}`), `φ = 2`, no common
chirality, fair atomic rounds (GR-async), on the source's grids (`m ≥ 2, n ≥ 3`, either orientation).
The rule may depend on the sides (GR3).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-!
## Status

| source | Lean name | status |
|---|---|---|
| [Nagahama2022Grid] §4.3.4 (Algorithm 9's setting): four robots, colours G, W (robot `0` G, robots `1-3` W, start `{(v0,0,G),(v0,1,W),(v0,2,W),(v1,0,W)}`), `φ = 2`, no chirality, terminating exploration of every `m × n` grid with `m ≥ 2, n ≥ 3` (either orientation) under every fair round schedule and every frame (reflections included) | `alg9Wide` | PROVED |
| what each robot computes through any of the eight frames (`decide +kernel` on the colour table) | `A9W.core_eval`, `A9W.own_eval` | PROVED |
| the view through a frame as a signed permutation of the strip's offsets | `A9W.frame_sym`, `A9W.colours_eq`, `A9W.robot_step` | PROVED |
| one round, fairness gives progress, the goal from a finite tour | `A9W.round`, `A9W.goalG` | PROVED |
| the tour visits every node and ends in a fixed point | `A9W.cover`, `A9W.final` | PROVED |
| [Nagahama2022Grid] Algorithm 9's own rules R1-R10 | — | NOT FORMALISED (the statement is existential; the source gives correctness by figures only) |

**The witness is our own rule, with Algorithm 9's start and colours, not R1-R10 verbatim.**  The
robots form G, M, F on one row of a two-row strip and L under G (roles; robot `j` has role
`j + k mod 4` on strip `k`).  Proceeding: L, F, M, G step forward in turn, one robot enabled at a
time, so a fair round schedule runs the abstract tour (`A9W.nx`).  At the wall F steps to the other
row (its candidates are "forward, else across"), then across again (blocked on the last strip:
the final configuration), M turns G and steps forward, G turns W and steps across, M steps across:
the formation is mirrored one row further, the roles rotate.  The rule reads the colours only
(first match of eight patterns under the eight symmetries); the walls enter only through the
visibility of the candidate step.  On `m × 2` grids (`m ≥ 3`) the tour runs along the long side
(the start is the transposed one).  The rule does not depend on the sides (GR3 not used).  No
towers occur, so the robots never need their own colour inside a tower (GR-self).

Deviations of the model (audit #243, engine findings cited, not re-reported): GR-async (fair
atomic rounds), G1 (the goal is "every node visited and the configuration eventually constant").

Import closure: the stub's single import only.
-/

structure A9W.Sym where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def A9W.Sym.ap (M : A9W.Sym) (v : ℤ × ℤ) : ℤ × ℤ := (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

def A9W.syms : List A9W.Sym := [⟨1, 0, 0, 1⟩, ⟨0, -1, 1, 0⟩, ⟨-1, 0, 0, -1⟩, ⟨0, 1, -1, 0⟩,
  ⟨1, 0, 0, -1⟩, ⟨0, 1, 1, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨0, -1, -1, 0⟩]

theorem A9W.mNorm_ap {M : A9W.Sym} (hM : M ∈ A9W.syms) (v : ℤ × ℤ) : mNorm (M.ap v) = mNorm v := by
  obtain ⟨x, y⟩ := v
  simp only [A9W.syms, List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [A9W.Sym.ap, mNorm, Int.natAbs_neg] <;> omega

theorem A9W.frame_sym (f : GFrame) : ∃ M ∈ A9W.syms, ∀ v, f.fwd v = M.ap v := by
  obtain ⟨t, m⟩ := f
  fin_cases t <;> cases m
  · exact ⟨⟨1, 0, 0, 1⟩, by decide, fun v => by
      obtain ⟨x, y⟩ := v; simp [GFrame.fwd, qRot, qMirror, A9W.Sym.ap]⟩
  · exact ⟨⟨1, 0, 0, -1⟩, by decide, fun v => by
      obtain ⟨x, y⟩ := v; simp [GFrame.fwd, qRot, qMirror, A9W.Sym.ap]⟩
  · exact ⟨⟨0, -1, 1, 0⟩, by decide, fun v => by
      obtain ⟨x, y⟩ := v; simp [GFrame.fwd, qRot, qMirror, A9W.Sym.ap]⟩
  · exact ⟨⟨0, 1, 1, 0⟩, by decide, fun v => by
      obtain ⟨x, y⟩ := v; simp [GFrame.fwd, qRot, qMirror, A9W.Sym.ap]⟩
  · exact ⟨⟨-1, 0, 0, -1⟩, by decide, fun v => by
      obtain ⟨x, y⟩ := v; simp [GFrame.fwd, qRot, qMirror, A9W.Sym.ap]⟩
  · exact ⟨⟨-1, 0, 0, 1⟩, by decide, fun v => by
      obtain ⟨x, y⟩ := v; simp [GFrame.fwd, qRot, qMirror, A9W.Sym.ap]⟩
  · exact ⟨⟨0, 1, -1, 0⟩, by decide, fun v => by
      obtain ⟨x, y⟩ := v; simp [GFrame.fwd, qRot, qMirror, A9W.Sym.ap]⟩
  · exact ⟨⟨0, -1, -1, 0⟩, by decide, fun v => by
      obtain ⟨x, y⟩ := v; simp [GFrame.fwd, qRot, qMirror, A9W.Sym.ap]⟩

theorem A9W.filter_map (P : Fin 4 → Prop) [DecidablePred P] (g : Fin 4 → Fin 2) :
    (Finset.univ.filter P).val.map g = ∑ i, if P i then ({g i} : Multiset (Fin 2)) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_eq_multiset_sum,
    show (fun i => ({g i} : Multiset (Fin 2))) = (fun x => {x}) ∘ g from rfl, ← Multiset.map_map,
    Multiset.sum_map_singleton]


theorem A9W.Sym.ap_mul_eq (M N : A9W.Sym) (v : ℤ × ℤ) :
    (⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d, M.c * N.a + M.d * N.c,
      M.c * N.b + M.d * N.d⟩ : A9W.Sym).ap v = M.ap (N.ap v) := by
  obtain ⟨x, y⟩ := v
  simp only [A9W.Sym.ap, Prod.mk.injEq]
  constructor <;> ring

/-- The product of two symmetries. -/
def A9W.Sym.mul (M N : A9W.Sym) : A9W.Sym :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d, M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

theorem A9W.Sym.ap_mul (M N : A9W.Sym) (v : ℤ × ℤ) : (M.mul N).ap v = M.ap (N.ap v) :=
  A9W.Sym.ap_mul_eq M N v

theorem A9W.Sym.ap_add (M : A9W.Sym) (u v : ℤ × ℤ) : M.ap (u + v) = M.ap u + M.ap v := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  simp only [A9W.Sym.ap, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem A9W.Sym.ap_sub (M : A9W.Sym) (u v : ℤ × ℤ) : M.ap (u - v) = M.ap u - M.ap v := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  simp only [A9W.Sym.ap, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor <;> ring

theorem A9W.mul_mem : ∀ M ∈ A9W.syms, ∀ N ∈ A9W.syms, M.mul N ∈ A9W.syms := by decide

/-! ### The formation: roles, phases, the rule -/

/-- The window of a robot with visibility `2`. -/
def A9W.win : List (ℤ × ℤ) := [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0), (0, 2),
  (0, -2), (1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- The offsets of the roles (`0` = G, `1` = F, `2` = L, `3` = M) in the local frame of the
strip (first coordinate: rows toward the unexplored side; second: the direction of travel),
relative to `(0, g)`.  Phases `0-3`: proceeding (L, F, M, G step forward in turn); phases
`4-7`: the turn at the wall. -/
def A9W.off : Fin 8 → Fin 4 → ℤ × ℤ
  | 0 => ![(0, 0), (0, 2), (1, 0), (0, 1)]
  | 1 => ![(0, 0), (0, 2), (1, 1), (0, 1)]
  | 2 => ![(0, 0), (0, 3), (1, 1), (0, 1)]
  | 3 => ![(0, 0), (0, 3), (1, 1), (0, 2)]
  | 4 => ![(0, 0), (1, 2), (1, 1), (0, 1)]
  | 5 => ![(0, 0), (2, 2), (1, 1), (0, 1)]
  | 6 => ![(0, 0), (2, 2), (1, 1), (0, 2)]
  | 7 => ![(1, 0), (2, 2), (1, 1), (0, 2)]

/-- The colours of the roles (`0` = G, `1` = W). -/
def A9W.colr : Fin 8 → Fin 4 → Fin 2
  | 6 => ![0, 1, 1, 0]
  | 7 => ![1, 1, 1, 0]
  | _ => ![0, 1, 1, 1]

/-- The enabled role of a phase. -/
def A9W.en : Fin 8 → Fin 4 := ![2, 1, 3, 0, 1, 3, 0, 3]

/-- The colour the enabled robot shows after its step. -/
def A9W.newc : Fin 8 → Fin 2 := ![1, 1, 1, 0, 1, 0, 1, 0]

/-- The candidate steps of the enabled robot, in order (the first one inside the grid). -/
def A9W.cands : Fin 8 → List (ℤ × ℤ)
  | 1 => [(0, 1), (1, 0)]
  | 4 => [(1, 0)]
  | 6 => [(1, 0)]
  | 7 => [(1, 0)]
  | _ => [(0, 1)]

/-- The colours seen through the symmetry `M`, the offsets `o` and the lights `col`. -/
def A9W.cols (M : A9W.Sym) (o : Fin 4 → ℤ × ℤ) (col : Fin 4 → Fin 2) (δ : ℤ × ℤ) :
    Multiset (Fin 2) :=
  (if mNorm (o 0) ≤ 2 ∧ M.ap (o 0) = δ then {col 0} else 0) +
    ((if mNorm (o 1) ≤ 2 ∧ M.ap (o 1) = δ then {col 1} else 0) +
      ((if mNorm (o 2) ≤ 2 ∧ M.ap (o 2) = δ then {col 2} else 0) +
        (if mNorm (o 3) ≤ 2 ∧ M.ap (o 3) = δ then {col 3} else 0)))

/-- The pattern of a phase: the view of its enabled robot in the frame of the strip. -/
def A9W.pcol (ph : Fin 8) : ℤ × ℤ → Multiset (Fin 2) :=
  A9W.cols ⟨1, 0, 0, 1⟩ (fun r => A9W.off ph r - A9W.off ph (A9W.en ph)) (A9W.colr ph)

/-- The patterns under the eight symmetries. -/
def A9W.pairs : List (Fin 8 × A9W.Sym) :=
  (List.finRange 8).flatMap fun ph => A9W.syms.map fun M => (ph, M)

/-- **The core of the rule**, on the colours only: the first pattern that matches the view
under some symmetry gives the new light and the candidate steps. -/
def A9W.core (C : ℤ × ℤ → Multiset (Fin 2)) : Option (Fin 2 × List (ℤ × ℤ)) :=
  A9W.pairs.findSome? fun p =>
    if A9W.win.all (fun w => decide (C (p.2.ap w) = A9W.pcol p.1 w)) then
      some (A9W.newc p.1, (A9W.cands p.1).map p.2.ap) else none

/-- **The core through every symmetry**: the enabled robot recognises its pattern, the others
match none. -/
theorem A9W.core_eval : ∀ M ∈ A9W.syms, ∀ ph : Fin 8, ∀ i : Fin 4,
    A9W.core (A9W.cols M (fun r => A9W.off ph r - A9W.off ph i) (A9W.colr ph)) =
      if i = A9W.en ph then some (A9W.newc ph, (A9W.cands ph).map M.ap) else none := by
  decide +kernel

theorem A9W.own_eval : ∀ M ∈ A9W.syms, ∀ ph : Fin 8, ∀ i : Fin 4,
    A9W.cols M (fun r => A9W.off ph r - A9W.off ph i) (A9W.colr ph) 0 = {A9W.colr ph i} := by
  decide +kernel

theorem A9W.cands_norm : ∀ ph : Fin 8, ∀ d ∈ A9W.cands ph, mNorm d = 1 := by decide

open Classical in
/-- **The rule**: the core on the colours; the robot steps to the first candidate inside the
grid; a robot that matches no pattern stays and keeps the colour it sees on its own node. -/
noncomputable def A9W.prog (v : HopView (ℤ × ℤ) (Fin 2)) : Fin 2 × RobotAct (ℤ × ℤ) :=
  match A9W.core v.colours with
  | none => (if v.colours 0 = {0} then 0 else 1, .stay)
  | some p => (p.1, match p.2.find? (fun d => decide (d ∈ v.visible)) with
      | some d => .step d
      | none => .stay)

/-! ### Grid helpers -/

/-- The axial coordinates of the nodes of an `a × b` grid. -/
abbrev A9W.InG (a b : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < a ∧ 0 ≤ z.2 ∧ z.2 < b

/-- The node at axial coordinates inside the grid. -/
def A9W.nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : A9W.InG a b z) : Fin a × Fin b :=
  (⟨z.1.toNat, by omega⟩, ⟨z.2.toNat, by omega⟩)

theorem A9W.gAx_nodeAt {a b : ℕ} (z : ℤ × ℤ) (h : A9W.InG a b z) :
    gAx (A9W.nodeAt z h) = z := by
  obtain ⟨x, y⟩ := z
  simp only [gAx, A9W.nodeAt, Prod.mk.injEq]
  constructor <;> simp <;> omega

theorem A9W.InG_gAx {a b : ℕ} (w : Fin a × Fin b) : A9W.InG a b (gAx w) := by
  have h1 := w.1.isLt
  have h2 := w.2.isLt
  simp only [gAx, A9W.InG]
  omega

theorem A9W.vis {a b : ℕ} (adv : Fin 4 → GFrame) (cfg : Fin 4 → (Fin a × Fin b) × Fin 2)
    (i : Fin 4) (s : ℤ × ℤ) (hs : mNorm s ≤ 2) :
    (adv i).fwd s ∈ (egoView a b 2 adv cfg i).visible ↔ A9W.InG a b (gAx (cfg i).1 + s) := by
  constructor
  · rintro ⟨w, -, hw⟩
    have h := GFrame.fwd_injective _ hw
    rw [show gAx (cfg i).1 + s = gAx w by rw [← h]; abel]
    exact A9W.InG_gAx w
  · intro h
    refine ⟨A9W.nodeAt _ h, ?_, ?_⟩ <;> rw [A9W.gAx_nodeAt, add_sub_cancel_left]
    exact hs

theorem A9W.move_step {a b : ℕ} (adv : Fin 4 → GFrame)
    (c : Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1)) (i : Fin 4) (d : ℤ × ℤ)
    (hd : mNorm d = 1) (hin : A9W.InG a b (gAx (c i).1.1 + d)) :
    gAx ((egoSystem a b 2 (Fin 2) 4).move adv (fun j => (c j).1) i (.step ((adv i).fwd d))) =
      gAx (c i).1.1 + d := by
  have hw0 : gAx (A9W.nodeAt _ hin) - gAx (c i).1.1 = d := by
    rw [A9W.gAx_nodeAt, add_sub_cancel_left]
  have hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1.1) = 1 ∧
      (adv i).fwd (gAx w - gAx (c i).1.1) = (adv i).fwd d :=
    ⟨_, by rw [hw0]; exact hd, by rw [hw0]⟩
  show gAx (dite _ _ _) = _
  rw [dite_eq_left hex]
  have hs := (Classical.choose_spec hex).2
  have h' : gAx (Classical.choose hex) - gAx (c i).1.1 = d := GFrame.fwd_injective _ hs
  exact sub_eq_iff_eq_add'.mp h'

theorem A9W.find_congr {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.find?_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- The view's colours through a symmetry, the robots read by role. -/
theorem A9W.colours_eq {a b : ℕ} (adv : Fin 4 → GFrame) (cfg : Fin 4 → (Fin a × Fin b) × Fin 2)
    (j κ : Fin 4) (o : Fin 4 → ℤ × ℤ) (col : Fin 4 → Fin 2) (T M : A9W.Sym)
    (hpos : ∀ i, gAx (cfg i).1 - gAx (cfg j).1 = T.ap (o (i + κ) - o (j + κ)))
    (hcol : ∀ i, (cfg i).2 = col (i + κ))
    (hT : ∀ v, mNorm (T.ap v) = mNorm v) (hM : ∀ v, (adv j).fwd (T.ap v) = M.ap v) :
    (egoView a b 2 adv cfg j).colours = A9W.cols M (fun r => o r - o (j + κ)) col := by
  funext δ
  let F : Fin 4 → Multiset (Fin 2) := fun r =>
    if mNorm (o r - o (j + κ)) ≤ 2 ∧ M.ap (o r - o (j + κ)) = δ then {col r} else 0
  have e1 : (egoView a b 2 adv cfg j).colours δ = ∑ i : Fin 4, F (Equiv.addRight κ i) := by
    rw [show (egoView a b 2 adv cfg j).colours δ = (Finset.univ.filter (fun i =>
        mNorm (gAx (cfg i).1 - gAx (cfg j).1) ≤ 2 ∧
          (adv j).fwd (gAx (cfg i).1 - gAx (cfg j).1) = δ)).val.map (fun i => (cfg i).2) from rfl,
      A9W.filter_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F, Equiv.coe_addRight, hpos, hT, hM, hcol]
  rw [e1, Equiv.sum_comp (Equiv.addRight κ) F, Fin.sum_univ_four]
  simp only [F, A9W.cols, add_assoc]

/-! ### The abstract tour -/

/-- An abstract state: strip `k` (upper row `k` of the `A × B` grid), phase, column `g` of
G in the strip's own direction. -/
structure A9W.St where
  k : ℕ
  ph : Fin 8
  g : ℕ

/-- The orientation of strip `k`: east on even strips, west on odd ones. -/
def A9W.strp (k : ℕ) : A9W.Sym := if k % 2 = 0 then ⟨1, 0, 0, 1⟩ else ⟨1, 0, 0, -1⟩

theorem A9W.strp_mem (k : ℕ) : A9W.strp k ∈ A9W.syms := by
  unfold A9W.strp; split_ifs <;> decide

/-- Local strip coordinates to grid coordinates. -/
def A9W.toA (B k : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  if k % 2 = 0 then ((k : ℤ) + v.1, v.2) else ((k : ℤ) + v.1, (B : ℤ) - 1 - v.2)

theorem A9W.toA_sub (B k : ℕ) (u v : ℤ × ℤ) :
    A9W.toA B k u - A9W.toA B k v = (A9W.strp k).ap (u - v) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold A9W.toA A9W.strp
  split_ifs <;> simp only [A9W.Sym.ap, Prod.mk_sub_mk, Prod.mk.injEq] <;> constructor <;> ring

theorem A9W.toA_add (B k : ℕ) (u d : ℤ × ℤ) :
    A9W.toA B k u + (A9W.strp k).ap d = A9W.toA B k (u + d) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := d
  unfold A9W.toA A9W.strp
  split_ifs <;> simp only [A9W.Sym.ap, Prod.mk_add_mk, Prod.mk.injEq] <;> constructor <;> ring

theorem A9W.inG_toA (A B k : ℕ) (v : ℤ × ℤ) :
    A9W.InG A B (A9W.toA B k v) ↔
      0 ≤ (k : ℤ) + v.1 ∧ (k : ℤ) + v.1 < A ∧ 0 ≤ v.2 ∧ v.2 < B := by
  unfold A9W.toA
  split_ifs <;> simp only [A9W.InG] <;> omega

/-- The local position of a role. -/
def A9W.lpos (s : A9W.St) (r : Fin 4) : ℤ × ℤ := A9W.off s.ph r + (0, (s.g : ℤ))

/-- The grid position of a role. -/
def A9W.apos (B : ℕ) (s : A9W.St) (r : Fin 4) : ℤ × ℤ := A9W.toA B s.k (A9W.lpos s r)

/-- `k` modulo `4`. -/
def A9W.kf (k : ℕ) : Fin 4 := ⟨k % 4, by omega⟩

/-- The role of robot `j` on strip `k`: the roles rotate by one at every turn. -/
def A9W.role (k : ℕ) (j : Fin 4) : Fin 4 := j + A9W.kf k

/-- The enabled robot. -/
def A9W.enR (s : A9W.St) : Fin 4 := A9W.en s.ph - A9W.kf s.k

theorem A9W.role_enR (s : A9W.St) : A9W.role s.k (A9W.enR s) = A9W.en s.ph := by
  simp [A9W.role, A9W.enR]

theorem A9W.role_eq_iff (s : A9W.St) (j : Fin 4) :
    A9W.role s.k j = A9W.en s.ph ↔ j = A9W.enR s := by
  simp only [A9W.role, A9W.enR]
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

theorem A9W.role_succ (k : ℕ) (j : Fin 4) : A9W.role (k + 1) j = A9W.role k j + 1 := by
  have : A9W.kf (k + 1) = A9W.kf k + 1 := by
    apply Fin.ext
    simp only [A9W.kf, Fin.val_add]
    omega
  simp only [A9W.role, this, add_assoc]

/-- The invariant: the formation is inside the grid. -/
def A9W.Inv (A B : ℕ) (s : A9W.St) : Prop :=
  s.k + 2 ≤ A ∧ 3 ≤ B ∧ (s.ph.val ≤ 1 → s.g + 3 ≤ B) ∧
    (s.ph.val = 2 ∨ s.ph.val = 3 → s.g + 4 ≤ B) ∧ (4 ≤ s.ph.val → s.g + 3 = B) ∧
    (5 ≤ s.ph.val → s.k + 3 ≤ A)

/-- The abstract move. -/
def A9W.nx (A B : ℕ) (s : A9W.St) : A9W.St :=
  match s.ph with
  | 0 => ⟨s.k, 1, s.g⟩
  | 1 => if s.g + 4 ≤ B then ⟨s.k, 2, s.g⟩ else ⟨s.k, 4, s.g⟩
  | 2 => ⟨s.k, 3, s.g⟩
  | 3 => ⟨s.k, 0, s.g + 1⟩
  | 4 => if s.k + 3 ≤ A then ⟨s.k, 5, s.g⟩ else s
  | 5 => ⟨s.k, 6, s.g⟩
  | 6 => ⟨s.k, 7, s.g⟩
  | 7 => ⟨s.k + 1, 0, 0⟩

/-- The local step of the enabled robot (`none`: blocked, the final configuration). -/
def A9W.mv (A B : ℕ) (s : A9W.St) : Option (ℤ × ℤ) :=
  match s.ph with
  | 1 => if s.g + 4 ≤ B then some (0, 1) else some (1, 0)
  | 4 => if s.k + 3 ≤ A then some (1, 0) else none
  | 6 => some (1, 0)
  | 7 => some (1, 0)
  | _ => some (0, 1)

theorem A9W.inv_nx {A B : ℕ} {s : A9W.St} (h : A9W.Inv A B s) : A9W.Inv A B (A9W.nx A B s) := by
  obtain ⟨k, ph, g⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  fin_cases ph <;> simp [A9W.nx, A9W.Inv] at h3 h4 h5 h6 ⊢ <;> (try split_ifs) <;>
    (try simp [A9W.Inv]) <;> omega

theorem A9W.mv_norm {A B : ℕ} {s : A9W.St} {d : ℤ × ℤ} (hd : A9W.mv A B s = some d) :
    mNorm d = 1 := by
  have : d = (0, 1) ∨ d = (1, 0) := by
    obtain ⟨k, ph, g⟩ := s
    fin_cases ph <;> simp [A9W.mv] at hd <;> (try split_ifs at hd) <;> simp_all
  rcases this with rfl | rfl <;> rfl

theorem A9W.mv_none {A B : ℕ} {s : A9W.St} (hd : A9W.mv A B s = none) :
    A9W.nx A B s = s ∧ A9W.newc s.ph = A9W.colr s.ph (A9W.en s.ph) := by
  obtain ⟨k, ph, g⟩ := s
  fin_cases ph <;> simp [A9W.mv] at hd
  · split_ifs at hd
  · dsimp only
    exact ⟨by simp [A9W.nx, show ¬ (k + 3 ≤ A) by omega], rfl⟩

theorem A9W.find_eq {A B : ℕ} {s : A9W.St} (h : A9W.Inv A B s) :
    (A9W.cands s.ph).find? (fun d => decide (A9W.InG A B (A9W.apos B s (A9W.en s.ph) +
      (A9W.strp s.k).ap d))) = A9W.mv A B s := by
  obtain ⟨k, ph, g⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [A9W.apos, A9W.toA_add, A9W.inG_toA] at h1 h2 h3 h4 h5 h6 ⊢
  fin_cases ph <;> simp [A9W.cands, A9W.mv, A9W.lpos, A9W.off, A9W.en, List.find?_cons] at h3 h4 h5 h6 ⊢ <;>
    (try split_ifs) <;> (repeat' split) <;> (try simp_all) <;> omega

theorem A9W.find_some {A B : ℕ} {s : A9W.St} (h : A9W.Inv A B s) {d : ℤ × ℤ}
    (hd : A9W.mv A B s = some d) :
    A9W.InG A B (A9W.apos B s (A9W.en s.ph) + (A9W.strp s.k).ap d) := by
  have := A9W.find_eq h
  rw [hd] at this
  have h2 := List.find?_some this
  simp only [decide_eq_true_eq] at h2
  exact h2

theorem A9W.role_nx {A B : ℕ} (s : A9W.St) (j : Fin 4) :
    A9W.role (A9W.nx A B s).k j = if s.ph = 7 then A9W.role s.k j + 1 else A9W.role s.k j := by
  obtain ⟨k, ph, g⟩ := s
  fin_cases ph <;> simp [A9W.nx, A9W.role_succ] <;> split_ifs <;> rfl

theorem A9W.step_pos {A B : ℕ} {s : A9W.St} (h : A9W.Inv A B s) {d : ℤ × ℤ}
    (hd : A9W.mv A B s = some d) (j : Fin 4) :
    A9W.apos B (A9W.nx A B s) (A9W.role (A9W.nx A B s).k j) =
      A9W.toA B s.k (A9W.lpos s (A9W.role s.k j) +
        if A9W.role s.k j = A9W.en s.ph then d else 0) := by
  rw [A9W.role_nx]
  generalize A9W.role s.k j = r
  obtain ⟨k, ph, g⟩ := s
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 ⊢
  fin_cases ph <;> simp [A9W.mv] at hd h3 h4 h5 h6 <;> (try split_ifs at hd) <;>
    (try simp only [Option.some.injEq, reduceCtorEq] at hd) <;> (try subst hd) <;>
    fin_cases r <;> simp [A9W.apos, A9W.nx, A9W.lpos, A9W.off, A9W.en, A9W.toA] <;>
    (try split_ifs) <;> simp_all [Prod.ext_iff] <;> omega

/-- The phases that can follow a phase. -/
def A9W.nphs : Fin 8 → List (Fin 8) := ![[1], [2, 4], [3], [0], [5, 4], [6], [7], [0]]

theorem A9W.colr_fact : ∀ ph : Fin 8, ∀ p ∈ A9W.nphs ph, ∀ r : Fin 4,
    A9W.colr p (if ph = 7 then r + 1 else r) =
      if r = A9W.en ph then A9W.newc ph else A9W.colr ph r := by decide

theorem A9W.nx_ph_mem {A B : ℕ} (s : A9W.St) : (A9W.nx A B s).ph ∈ A9W.nphs s.ph := by
  obtain ⟨k, ph, g⟩ := s
  fin_cases ph <;> simp [A9W.nx] <;> (try split_ifs) <;> (try dsimp only) <;> decide

theorem A9W.step_col {A B : ℕ} {s : A9W.St} {d : ℤ × ℤ} (_hd : A9W.mv A B s = some d)
    (j : Fin 4) :
    A9W.colr (A9W.nx A B s).ph (A9W.role (A9W.nx A B s).k j) =
      if A9W.role s.k j = A9W.en s.ph then A9W.newc s.ph else A9W.colr s.ph (A9W.role s.k j) := by
  rw [A9W.role_nx]
  exact A9W.colr_fact s.ph _ (A9W.nx_ph_mem s) _

theorem A9W.other_same {A B : ℕ} {s : A9W.St} (h : A9W.Inv A B s) {j : Fin 4}
    (hr : A9W.role s.k j ≠ A9W.en s.ph) :
    A9W.apos B (A9W.nx A B s) (A9W.role (A9W.nx A B s).k j) = A9W.apos B s (A9W.role s.k j) ∧
      A9W.colr (A9W.nx A B s).ph (A9W.role (A9W.nx A B s).k j) =
        A9W.colr s.ph (A9W.role s.k j) := by
  cases hm : A9W.mv A B s with
  | none => rw [(A9W.mv_none hm).1]; exact ⟨rfl, rfl⟩
  | some d =>
    rw [A9W.step_pos h hm, A9W.step_col hm, if_neg hr, if_neg hr, add_zero]
    exact ⟨rfl, rfl⟩

/-- A configuration realises the abstract state `s` through the orientation `geo` of the grid. -/
def A9W.Real {a b : ℕ} (geo : A9W.Sym) (A B : ℕ) (s : A9W.St)
    (c : Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1)) : Prop :=
  A9W.Inv A B s ∧ ∀ j, gAx (c j).1.1 = geo.ap (A9W.apos B s (A9W.role s.k j)) ∧
    (c j).1.2 = A9W.colr s.ph (A9W.role s.k j)

theorem A9W.real_unique {a b A B : ℕ} {geo : A9W.Sym} {s : A9W.St}
    {c c' : Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1)} (h : A9W.Real geo A B s c)
    (h' : A9W.Real geo A B s c') : c = c' := by
  funext j
  exact Prod.ext (Prod.ext (gAx_injective _ _ ((h.2 j).1.trans (h'.2 j).1.symm))
    ((h.2 j).2.trans (h'.2 j).2.symm)) (Subsingleton.elim _ _)

/-- **One robot in one round**: what an activated robot shows and where it goes. -/
theorem A9W.robot_step {a b A B : ℕ} (geo : A9W.Sym) (hgeo : geo ∈ A9W.syms)
    (hin : ∀ z, A9W.InG a b (geo.ap z) ↔ A9W.InG A B z)
    (alg : Algorithm (egoSystem a b 2 (Fin 2) 4) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, A9W.prog v)) {s : A9W.St} (hinv : A9W.Inv A B s)
    (c : Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1))
    (hc : ∀ j, gAx (c j).1.1 = geo.ap (A9W.apos B s (A9W.role s.k j)) ∧
      (c j).1.2 = A9W.colr s.ph (A9W.role s.k j))
    (act : Set (Fin 4)) (adv : Fin 4 → GFrame) (j : Fin 4) (hj : j ∈ act) :
    (step (egoSystem a b 2 (Fin 2) 4) alg act adv c j).1.2 =
        (if A9W.role s.k j = A9W.en s.ph then A9W.newc s.ph else A9W.colr s.ph (A9W.role s.k j)) ∧
      gAx (step (egoSystem a b 2 (Fin 2) 4) alg act adv c j).1.1 =
        geo.ap (A9W.toA B s.k (A9W.lpos s (A9W.role s.k j) +
          if A9W.role s.k j = A9W.en s.ph then
            (match A9W.mv A B s with | some d => d | none => 0) else 0)) := by
  classical
  obtain ⟨M0, hM0, hf⟩ := A9W.frame_sym (adv j)
  have hTm : geo.mul (A9W.strp s.k) ∈ A9W.syms := A9W.mul_mem _ hgeo _ (A9W.strp_mem _)
  have hMm : M0.mul (geo.mul (A9W.strp s.k)) ∈ A9W.syms := A9W.mul_mem _ hM0 _ hTm
  have hTv : ∀ v, (geo.mul (A9W.strp s.k)).ap v = geo.ap ((A9W.strp s.k).ap v) :=
    fun v => A9W.Sym.ap_mul _ _ _
  have hMv : ∀ v, (adv j).fwd ((geo.mul (A9W.strp s.k)).ap v) =
      (M0.mul (geo.mul (A9W.strp s.k))).ap v := fun v => by simp only [hf, A9W.Sym.ap_mul]
  have hpos : ∀ i, gAx (c i).1.1 - gAx (c j).1.1 = (geo.mul (A9W.strp s.k)).ap
      (A9W.off s.ph (i + A9W.kf s.k) - A9W.off s.ph (j + A9W.kf s.k)) := by
    intro i
    rw [(hc i).1, (hc j).1, ← A9W.Sym.ap_sub, hTv]
    congr 1
    simp only [A9W.apos, A9W.toA_sub, A9W.lpos, A9W.role, add_sub_add_right_eq_sub]
  have hC := A9W.colours_eq adv (fun i => (c i).1) j (A9W.kf s.k) (A9W.off s.ph) (A9W.colr s.ph)
    _ _ hpos (fun i => (hc i).2) (A9W.mNorm_ap hTm) hMv
  have hcore := A9W.core_eval _ hMm s.ph (j + A9W.kf s.k)
  have hown := A9W.own_eval _ hMm s.ph (j + A9W.kf s.k)
  have hlook : (egoSystem a b 2 (Fin 2) 4).look adv (fun i => (c i).1) j =
      egoView a b 2 adv (fun i => (c i).1) j := rfl
  have hrole : A9W.role s.k j = j + A9W.kf s.k := rfl
  have hrule : A9W.prog (egoView a b 2 adv (fun i => (c i).1) j) =
      (if A9W.role s.k j = A9W.en s.ph then A9W.newc s.ph else A9W.colr s.ph (A9W.role s.k j),
        if A9W.role s.k j = A9W.en s.ph then
          (match A9W.mv A B s with
            | some d => .step (M0.mul (geo.mul (A9W.strp s.k)) |>.ap d)
            | none => .stay) else .stay) := by
    simp only [A9W.prog, hC]
    rw [hrole]
    by_cases hr : j + A9W.kf s.k = A9W.en s.ph
    · rw [if_pos hr] at hcore
      rw [hcore, if_pos hr, if_pos hr]
      have hcong : ∀ x ∈ A9W.cands s.ph,
          ((fun d => decide (d ∈ (egoView a b 2 adv (fun i => (c i).1) j).visible)) ∘
            (M0.mul (geo.mul (A9W.strp s.k))).ap) x =
          decide (A9W.InG A B (A9W.apos B s (A9W.en s.ph) + (A9W.strp s.k).ap x)) := by
        intro x hx
        simp only [Function.comp_apply]
        apply decide_eq_decide.mpr
        rw [← hMv]
        refine (A9W.vis adv _ j _ (by rw [A9W.mNorm_ap hTm, A9W.cands_norm _ x hx]; omega)).trans ?_
        try dsimp only
        rw [(hc j).1, hTv, ← A9W.Sym.ap_add, hin, hrole, hr]
      have hfind : (List.map (M0.mul (geo.mul (A9W.strp s.k))).ap (A9W.cands s.ph)).find?
          (fun d => decide (d ∈ (egoView a b 2 adv (fun i => (c i).1) j).visible)) =
          (A9W.mv A B s).map (M0.mul (geo.mul (A9W.strp s.k))).ap := by
        rw [List.find?_map, A9W.find_congr _ _ _ hcong, A9W.find_eq hinv]
      refine (congrArg (fun o : Option (ℤ × ℤ) => (A9W.newc s.ph, match o with
        | some d => (RobotAct.step d : RobotAct (ℤ × ℤ))
        | none => .stay)) hfind).trans ?_
      cases A9W.mv A B s <;> rfl
    · rw [if_neg hr] at hcore
      rw [hcore, if_neg hr, if_neg hr, hown]
      generalize A9W.colr s.ph (j + A9W.kf s.k) = x
      fin_cases x <;> simp
  have hrule' : A9W.prog ((egoSystem a b 2 (Fin 2) 4).look adv (fun i => (c i).1) j) = _ := hrule
  simp only [step, hj, ↓reduceIte, halg, hrule']
  refine ⟨rfl, ?_⟩
  by_cases hr : A9W.role s.k j = A9W.en s.ph
  · rw [if_pos hr, if_pos hr]
    cases hm : A9W.mv A B s with
    | none =>
      show gAx (c j).1.1 = _
      rw [(hc j).1, add_zero]
      rfl
    | some d =>
      have hin' := A9W.find_some hinv hm
      show gAx ((egoSystem a b 2 (Fin 2) 4).move adv (fun i => (c i).1) j
        (.step ((M0.mul (geo.mul (A9W.strp s.k))).ap d))) = _
      rw [← hMv, A9W.move_step adv c j _ (by rw [A9W.mNorm_ap hTm, A9W.mv_norm hm])
        (by rw [(hc j).1, hTv, ← A9W.Sym.ap_add, hin, hr]; exact hin'),
        (hc j).1, hTv, ← A9W.Sym.ap_add, A9W.apos, A9W.toA_add]
  · rw [if_neg hr, if_neg hr]
    show gAx (c j).1.1 = _
    rw [(hc j).1, add_zero]
    rfl

open Classical in
/-- **One round**: the enabled robot, if activated, performs the abstract move; nothing else
changes. -/
theorem A9W.round {a b A B : ℕ} (geo : A9W.Sym) (hgeo : geo ∈ A9W.syms)
    (hin : ∀ z, A9W.InG a b (geo.ap z) ↔ A9W.InG A B z)
    (alg : Algorithm (egoSystem a b 2 (Fin 2) 4) (Fin 1))
    (halg : ∀ st v, alg.compute st v = (0, A9W.prog v)) {s : A9W.St}
    {c : Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1)} (hR : A9W.Real geo A B s c)
    (act : Set (Fin 4)) (adv : Fin 4 → GFrame) :
    A9W.Real geo A B (if A9W.enR s ∈ act then A9W.nx A B s else s)
      (step (egoSystem a b 2 (Fin 2) 4) alg act adv c) := by
  obtain ⟨hinv, hc⟩ := hR
  refine ⟨by split_ifs; exacts [A9W.inv_nx hinv, hinv], fun j => ?_⟩
  by_cases hj : j ∈ act
  · obtain ⟨hl, hp⟩ := A9W.robot_step geo hgeo hin alg halg hinv c hc act adv j hj
    rw [hl, hp]
    by_cases hr : A9W.role s.k j = A9W.en s.ph
    · have hje : j = A9W.enR s := (A9W.role_eq_iff s j).1 hr
      have hact : A9W.enR s ∈ act := hje ▸ hj
      rw [if_pos hact, if_pos hr, if_pos hr]
      cases hm : A9W.mv A B s with
      | none =>
        obtain ⟨hn, hcol⟩ := A9W.mv_none hm
        rw [hn, add_zero, hcol, hr]
        exact ⟨rfl, rfl⟩
      | some d =>
        refine ⟨?_, ?_⟩
        · rw [A9W.step_pos hinv hm j, if_pos hr]
        · rw [A9W.step_col hm j, if_pos hr]
    · rw [if_neg hr, if_neg hr, add_zero]
      split_ifs
      · rw [(A9W.other_same hinv hr).1, (A9W.other_same hinv hr).2]
        exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · simp only [step, hj, ↓reduceIte]
    by_cases hje : j = A9W.enR s
    · have hact : A9W.enR s ∉ act := hje ▸ hj
      rw [if_neg hact]
      exact hc j
    · have hr : A9W.role s.k j ≠ A9W.en s.ph := fun h => hje ((A9W.role_eq_iff s j).1 h)
      split_ifs
      · rw [(A9W.other_same hinv hr).1, (A9W.other_same hinv hr).2]
        exact hc j
      · exact hc j

open Classical in
/-- **The goal from an abstract tour** (as `A7T.goalG` of `Alg7Thin.lean`, for four robots). -/
theorem A9W.goalG {a b : ℕ} {σ : Type}
    (R : σ → Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1) → Prop) (pos : σ → Fin 4 → ℤ × ℤ)
    (hp : ∀ s c, R s c → ∀ j, gAx (c j).1.1 = pos s j)
    (hu : ∀ s c c', R s c → R s c' → c = c')
    (en : σ → Fin 4) (nx : σ → σ) (conf : ℕ → Configuration (egoSystem a b 2 (Fin 2) 4) (Fin 1))
    (sched : ℕ → Set (Fin 4))
    (hround : ∀ s t, R s (conf t) → R (if en s ∈ sched t then nx s else s) (conf (t + 1)))
    (hfair : ∀ r t, ∃ t' ≥ t, r ∈ sched t') (s0 : σ) (h0 : R s0 (conf 0))
    (hvis : ∀ v : Fin a × Fin b, ∃ k j, pos (nx^[k] s0) j = gAx v)
    (K : ℕ) (hK : nx (nx^[K] s0) = nx^[K] s0) :
    Survey.ObliviousExploration.TerminatingGoal conf := by
  have prog : ∀ s t, R s (conf t) → ∃ t', R (nx s) (conf t') := by
    intro s t h
    obtain ⟨t1, ht1, hin⟩ := hfair (en s) t
    have key : ∀ d u, t1 = u + d → R s (conf u) → ∃ t', R (nx s) (conf t') := by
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
  have iter : ∀ k, ∃ t, R (nx^[k] s0) (conf t) := by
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
    exact ⟨t, i, gAx_injective _ _ ((hp _ _ ht i).trans hi)⟩
  · obtain ⟨t, ht⟩ := iter K
    have stay : ∀ m, R (nx^[K] s0) (conf (t + m)) := by
      intro m
      induction m with
      | zero => exact ht
      | succ m ih =>
        have hr := hround _ _ ih
        rw [hK, ite_self] at hr
        exact hr
    refine ⟨t, fun t' ht' => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'
    exact hu _ _ _ (stay m) ht

/-! ### The tour: iterates and coverage -/

theorem A9W.it_g {A B k : ℕ} : ∀ g, g + 3 ≤ B → (A9W.nx A B)^[4 * g] ⟨k, 0, 0⟩ = ⟨k, 0, g⟩
  | 0 => fun _ => rfl
  | g + 1 => fun h => by
    rw [show 4 * (g + 1) = 4 + 4 * g by ring, Function.iterate_add_apply, A9W.it_g g (by omega)]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    simp [A9W.nx, show g + 4 ≤ B by omega]

theorem A9W.it_strip {A B k : ℕ} (hk : k + 3 ≤ A) (hB : 3 ≤ B) :
    (A9W.nx A B)^[6] ⟨k, 0, B - 3⟩ = ⟨k + 1, 0, 0⟩ := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  simp [A9W.nx, hk, show ¬ (B - 3 + 4 ≤ B) by omega]

theorem A9W.it_k {A B : ℕ} (hB : 3 ≤ B) :
    ∀ k, k + 2 ≤ A → (A9W.nx A B)^[(4 * (B - 3) + 6) * k] ⟨0, 0, 0⟩ = ⟨k, 0, 0⟩
  | 0 => fun _ => rfl
  | k + 1 => fun h => by
    rw [show (4 * (B - 3) + 6) * (k + 1) = 6 + (4 * (B - 3) + (4 * (B - 3) + 6) * k) by ring,
      Function.iterate_add_apply, Function.iterate_add_apply, A9W.it_k hB k (by omega),
      A9W.it_g (B - 3) (by omega), A9W.it_strip (by omega) hB]

theorem A9W.it_pos {A B : ℕ} (hB : 3 ≤ B) {k g : ℕ} (hk : k + 2 ≤ A) (hg : g + 3 ≤ B) :
    (A9W.nx A B)^[4 * g + (4 * (B - 3) + 6) * k] ⟨0, 0, 0⟩ = ⟨k, 0, g⟩ := by
  rw [Function.iterate_add_apply, A9W.it_k hB k hk, A9W.it_g g hg]

theorem A9W.final {A B : ℕ} (hA : 2 ≤ A) (hB : 3 ≤ B) :
    A9W.nx A B ((A9W.nx A B)^[2 + (4 * (B - 3) + (4 * (B - 3) + 6) * (A - 2))] ⟨0, 0, 0⟩) =
      (A9W.nx A B)^[2 + (4 * (B - 3) + (4 * (B - 3) + 6) * (A - 2))] ⟨0, 0, 0⟩ := by
  rw [Function.iterate_add_apply, A9W.it_pos hB (by omega) (by omega)]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  simp [A9W.nx, show ¬ (B - 3 + 4 ≤ B) by omega, show ¬ (A - 2 + 3 ≤ A) by omega]

theorem A9W.toA_hit (B k : ℕ) (v : ℤ × ℤ) (ρ c : ℤ) (hρ : ρ = k + v.1)
    (hx : (k % 2 = 0 → v.2 = c) ∧ (k % 2 ≠ 0 → v.2 = (B : ℤ) - 1 - c)) :
    A9W.toA B k v = (ρ, c) := by
  unfold A9W.toA
  split_ifs with h <;> simp only [Prod.mk.injEq] <;> omega

/-- **Every node is visited** on the tour. -/
theorem A9W.cover {A B : ℕ} (hA : 2 ≤ A) (hB : 3 ≤ B) (z : ℤ × ℤ) (hz : A9W.InG A B z) :
    ∃ n r, A9W.apos B ((A9W.nx A B)^[n] ⟨0, 0, 0⟩) r = z := by
  obtain ⟨ρ, c⟩ := z
  obtain ⟨h1, h2, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  have hxdef : ∀ k : ℕ, ∃ x : ℕ, ((k % 2 = 0 → (x : ℤ) = c) ∧
      (k % 2 ≠ 0 → (x : ℤ) = (B : ℤ) - 1 - c)) ∧ x < B := by
    intro k
    by_cases hk : k % 2 = 0
    · exact ⟨c.toNat, ⟨fun _ => by omega, fun h => absurd hk h⟩, by omega⟩
    · exact ⟨B - 1 - c.toNat, ⟨fun h => absurd h hk, fun _ => by omega⟩, by omega⟩
  by_cases hρ : ρ + 2 ≤ A
  · obtain ⟨x, hx, hxB⟩ := hxdef ρ.toNat
    have hk : ρ.toNat + 2 ≤ A := by omega
    by_cases hx3 : x + 3 ≤ B
    · refine ⟨4 * x + (4 * (B - 3) + 6) * ρ.toNat, 0, ?_⟩
      rw [A9W.it_pos hB hk hx3]
      refine A9W.toA_hit B _ _ ρ c ?_ ?_ <;> simp [A9W.lpos, A9W.off] <;> omega
    · refine ⟨4 * (B - 3) + (4 * (B - 3) + 6) * ρ.toNat, if x + 2 = B then 3 else 1, ?_⟩
      rw [A9W.it_pos hB hk (by omega)]
      split_ifs with hx2 <;>
        refine A9W.toA_hit B _ _ ρ c ?_ ?_ <;> simp [A9W.lpos, A9W.off] <;> omega
  · obtain ⟨x, hx, hxB⟩ := hxdef (A - 2)
    have hk : A - 2 + 2 ≤ A := by omega
    by_cases hx3 : x + 3 ≤ B
    · refine ⟨4 * x + (4 * (B - 3) + 6) * (A - 2), 2, ?_⟩
      rw [A9W.it_pos hB hk hx3]
      refine A9W.toA_hit B _ _ ρ c ?_ ?_ <;> simp [A9W.lpos, A9W.off] <;> omega
    · by_cases hx2 : x + 2 = B
      · refine ⟨1 + (4 * (B - 3) + (4 * (B - 3) + 6) * (A - 2)), 2, ?_⟩
        rw [Function.iterate_add_apply, A9W.it_pos hB hk (by omega)]
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
        simp only [A9W.nx, A9W.apos]
        refine A9W.toA_hit B _ _ ρ c ?_ ?_ <;> simp [A9W.lpos, A9W.off] <;> omega
      · refine ⟨2 + (4 * (B - 3) + (4 * (B - 3) + 6) * (A - 2)), 1, ?_⟩
        rw [Function.iterate_add_apply, A9W.it_pos hB hk (by omega)]
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
        simp only [A9W.nx, show ¬ (B - 3 + 4 ≤ B) by omega, if_false, A9W.apos]
        refine A9W.toA_hit B _ _ ρ c ?_ ?_ <;> simp [A9W.lpos, A9W.off] <;> omega

theorem A9W.role_zero (j : Fin 4) : A9W.role 0 j = j := by
  unfold A9W.role A9W.kf
  ext
  simp [Fin.val_add]


theorem alg9Wide (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsize : (2 ≤ a ∧ 3 ≤ b) ∨ (3 ≤ a ∧ 2 ≤ b)) :
    ∃ (start : Fin 4 → Fin a × Fin b)
      (rule : HopView (ℤ × ℤ) (Fin 2) → Fin 2 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem a b 2 (Fin 2) 4)
          { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (if i = 0 then 0 else 1 : Fin 2)), 0)) →
        e.sched.Fair → Survey.ObliviousExploration.TerminatingGoal e.conf := by
  classical
  obtain ⟨geo, A, B, hgeo, hin, hinv2, hA, hB⟩ : ∃ (geo : A9W.Sym) (A B : ℕ), geo ∈ A9W.syms ∧
      (∀ z, A9W.InG a b (geo.ap z) ↔ A9W.InG A B z) ∧ (∀ z, geo.ap (geo.ap z) = z) ∧
      2 ≤ A ∧ 3 ≤ B := by
    by_cases hb3 : 3 ≤ b
    · refine ⟨⟨1, 0, 0, 1⟩, a, b, by decide, fun z => ?_, fun z => ?_, by omega, hb3⟩ <;>
        obtain ⟨x, y⟩ := z <;> simp [A9W.Sym.ap]
    · refine ⟨⟨0, 1, 1, 0⟩, b, a, by decide, fun z => ?_, fun z => ?_, by omega, by omega⟩ <;>
        obtain ⟨x, y⟩ := z <;> simp [A9W.Sym.ap] <;> tauto
  have hst : ∀ j : Fin 4, A9W.InG a b (geo.ap (A9W.apos B ⟨0, 0, 0⟩ j)) := fun j =>
    (hin _).2 (by fin_cases j <;> simp [A9W.apos, A9W.toA, A9W.lpos, A9W.off] <;> omega)
  refine ⟨fun j => A9W.nodeAt _ (hst j), A9W.prog, ?_⟩
  intro e h0 hfair
  have hround : ∀ (s : A9W.St) t, A9W.Real geo A B s (e.conf t) →
      A9W.Real geo A B (if A9W.enR s ∈ e.sched t then A9W.nx A B s else s) (e.conf (t + 1)) := by
    intro s t h
    rw [e.step_eq]
    exact A9W.round geo hgeo hin
      { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, A9W.prog v) }
      (fun _ _ => rfl) h (e.sched t) (e.adv t)
  have hs0 : A9W.Real geo A B ⟨0, 0, 0⟩ (e.conf 0) := by
    rw [h0]
    refine ⟨⟨by omega, hB, fun _ => by omega, by simp, by simp, by simp⟩, fun j => ⟨?_, ?_⟩⟩
    · simp only [A9W.role_zero]
      exact A9W.gAx_nodeAt _ _
    · simp only [A9W.role_zero]
      fin_cases j <;> rfl
  refine A9W.goalG (A9W.Real geo A B) (fun s j => geo.ap (A9W.apos B s (A9W.role s.k j)))
    (fun s c h j => (h.2 j).1) (fun s c c' h h' => A9W.real_unique h h') A9W.enR (A9W.nx A B)
    e.conf e.sched hround hfair ⟨0, 0, 0⟩ hs0 ?_ _ (A9W.final hA hB)
  intro v
  obtain ⟨n, r, hr⟩ := A9W.cover hA hB (geo.ap (gAx v))
    ((hin _).1 (by rw [hinv2]; exact A9W.InG_gAx v))
  refine ⟨n, r - A9W.kf ((A9W.nx A B)^[n] ⟨0, 0, 0⟩).k, ?_⟩
  simp only [A9W.role, sub_add_cancel, hr, hinv2]

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncStopPhi2
