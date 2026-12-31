module

public import MobilityMatters.Survey.ExplorationLuminous.Models.TriangularFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.TriangularFsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TriangularFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TriangularFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# One robot cannot explore a triangular grid perpetually

[Das2025Triangular] Theorem 3.1: one robot, with any number of colours and any finite `φ`,
cannot explore a triangular grid perpetually: "a robot far from the border sees nothing, and
the adversary sets its local orientation so that it moves between two nodes".

Here the argument is made in the generated model (`Topology/Triangular.lean`, the task composed
from the meanings of the variant's assumptions),
for `φ ≤ 2` and with the adversary using **rotations only**, so that it holds with and without
common chirality.  The generated robots are stronger than the paper's (they have `K` internal
states, `M-mem`, and the program reads the sides of the grid, `M-n`); the argument does not
care.

* **Complete nodes** (`Complete`): every lattice point within hexagonal norm `φ` of the node
  is a node of the grid.  At a complete node the grid distance up to `φ` is the hexagonal norm
  (`dist_le_iff`), so the view of a lone robot is the same in every frame (`look_frozen`).
* **The bouncing run** (`bounceRun`): when the lone robot stands on a complete node and steps,
  the adversary picks the rotation that sends it back to the node it came from (at the start,
  to its neighbour in the direction `(1, 0)`).  A *deep* node (complete, with complete
  neighbours) can then be entered only from a complete node, hence only by going back: the
  robot visits at most two deep nodes, and the grid `11 × 11` has three.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot

open MobilityMatters.Graphs MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots

/-! ## A. Geometry of the grid in axial coordinates -/

/-- The hexagonal norm is subadditive. -/
theorem hexNorm_add_le (u v : ℤ × ℤ) : hexNorm (u + v) ≤ hexNorm u + hexNorm v := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  simp only [hexNorm, Prod.mk_add_mk]
  omega

theorem hexNorm_zero_iff (v : ℤ × ℤ) : hexNorm v = 0 ↔ v = 0 := by
  obtain ⟨x, y⟩ := v
  simp only [hexNorm, Prod.mk_eq_zero]
  omega

/-- Along a walk of the grid the axial coordinates change by at most one unit per edge. -/
theorem hexNorm_le_length {a b : ℕ} {u w : Fin a × Fin b} (W : (triGraph a b).Walk u w) :
    hexNorm (triAxial w - triAxial u) ≤ W.length := by
  induction W with
  | nil => simp [hexNorm]
  | @cons u x w h W ih =>
    have hux : hexNorm (triAxial x - triAxial u) = 1 := h
    have : triAxial w - triAxial u = (triAxial w - triAxial x) + (triAxial x - triAxial u) := by
      abel
    rw [this, SimpleGraph.Walk.length_cons]
    have := hexNorm_add_le (triAxial w - triAxial x) (triAxial x - triAxial u)
    omega

/-- The grid distance bounds the hexagonal norm. -/
theorem hexNorm_le_dist {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (u w : Fin a × Fin b) :
    hexNorm (triAxial w - triAxial u) ≤ (triGraph a b).dist u w := by
  obtain ⟨W, hW⟩ := (triGraph_connected ha hb).exists_walk_length_eq_dist u w
  rw [← hW]
  exact hexNorm_le_length W

/-- A node is **complete** for the range `φ` when every lattice point within hexagonal norm
`φ` of it is a node of the grid. -/
def Complete (a b φ : ℕ) (p : Fin a × Fin b) : Prop :=
  ∀ v : ℤ × ℤ, hexNorm v ≤ φ → ∃ w : Fin a × Fin b, triAxial w = triAxial p + v

/-- Every vector of norm two is the sum of two unit vectors. -/
theorem split_two (v : ℤ × ℤ) (hv : hexNorm v = 2) :
    ∃ u : ℤ × ℤ, hexNorm u = 1 ∧ hexNorm (v - u) = 1 := by
  obtain ⟨x, y⟩ := v
  have hx : -2 ≤ x ∧ x ≤ 2 := by simp only [hexNorm] at hv; omega
  have hy : -2 ≤ y ∧ y ≤ 2 := by simp only [hexNorm] at hv; omega
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  interval_cases x <;> interval_cases y <;> simp only [hexNorm] at hv <;>
    first
    | omega
    | exact ⟨(1, 0), by decide, by decide⟩
    | exact ⟨(-1, 0), by decide, by decide⟩
    | exact ⟨(0, 1), by decide, by decide⟩
    | exact ⟨(0, -1), by decide, by decide⟩
    | exact ⟨(1, -1), by decide, by decide⟩
    | exact ⟨(-1, 1), by decide, by decide⟩

/-- **At a complete node the grid distance up to `φ ≤ 2` is the hexagonal norm.** -/
theorem dist_le_iff {a b φ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hφ : φ ≤ 2)
    {p : Fin a × Fin b} (hp : Complete a b φ p) (w : Fin a × Fin b) :
    (triGraph a b).dist p w ≤ φ ↔ hexNorm (triAxial w - triAxial p) ≤ φ := by
  constructor
  · intro h
    exact (hexNorm_le_dist ha hb p w).trans h
  · intro h
    have hcases : hexNorm (triAxial w - triAxial p) = 0 ∨
        hexNorm (triAxial w - triAxial p) = 1 ∨ hexNorm (triAxial w - triAxial p) = 2 := by
      omega
    rcases hcases with h0 | h1 | h2
    · have : triAxial w = triAxial p := by
        have := (hexNorm_zero_iff _).1 h0
        exact sub_eq_zero.1 this
      have hwp : w = p := triAxial_injective a b this
      subst hwp
      simp
    · have hadj : (triGraph a b).Adj p w := h1
      have := SimpleGraph.dist_le (hadj.toWalk)
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
      omega
    · obtain ⟨u, hu1, hu2⟩ := split_two _ h2
      obtain ⟨x, hx⟩ := hp u (by omega)
      have hpx : (triGraph a b).Adj p x := by
        show hexNorm (triAxial x - triAxial p) = 1
        rw [hx]; simpa using hu1
      have hxw : (triGraph a b).Adj x w := by
        show hexNorm (triAxial w - triAxial x) = 1
        rw [hx]
        have : triAxial w - (triAxial p + u) = triAxial w - triAxial p - u := by abel
        rw [this]; exact hu2
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hpx hxw.toWalk)
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
      omega

/-- A node at least three columns and rows from every side is complete for `φ ≤ 2`. -/
theorem complete_of_bounds {a b φ : ℕ} (hφ : φ ≤ 2) (p : Fin a × Fin b)
    (hc1 : 3 ≤ p.1.val) (hc2 : p.1.val + 4 ≤ a) (hr1 : 3 ≤ p.2.val) (hr2 : p.2.val + 4 ≤ b) :
    Complete a b φ p := by
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ := p
  change 3 ≤ c at hc1
  change c + 4 ≤ a at hc2
  change 3 ≤ r at hr1
  change r + 4 ≤ b at hr2
  intro v hv
  obtain ⟨x, y⟩ := v
  have hb : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by simp only [hexNorm] at hv; omega
  set c' : ℕ := ((c : ℤ) + x).toNat with hc'
  have hc'v : (c' : ℤ) = (c : ℤ) + x := by rw [hc']; omega
  set r' : ℕ := ((r : ℤ) - ((c / 2 : ℕ) : ℤ) + y + ((c' / 2 : ℕ) : ℤ)).toNat with hr'
  have hr'v : (r' : ℤ) = (r : ℤ) - ((c / 2 : ℕ) : ℤ) + y + ((c' / 2 : ℕ) : ℤ) := by
    rw [hr']; omega
  refine ⟨(⟨c', by omega⟩, ⟨r', by omega⟩), ?_⟩
  simp only [triAxial, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · exact hc'v
  · rw [hr'v]; ring

/-! ## B. Rotations -/

/-- The six unit vectors are the images of `(1, 0)` under the six rotations. -/
theorem unit_eq_rot (v : ℤ × ℤ) (hv : hexNorm v = 1) :
    ∃ k : Fin 6, triRot^[k.val] (1, 0) = v := by
  rcases (hexNorm_eq_one_iff v).1 hv with h | h | h | h | h | h <;> subst h
  · exact ⟨0, rfl⟩
  · exact ⟨3, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨2, by decide⟩

theorem triRot_six (v : ℤ × ℤ) : triRot^[6] v = v := by
  obtain ⟨x, y⟩ := v
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, triRot, Prod.mk.injEq]
  constructor <;> ring

/-- **The rotations act transitively on the unit vectors**: for two unit vectors `v, δ`
some rotation names `v` by `δ`. -/
theorem exists_rot (v δ : ℤ × ℤ) (hv : hexNorm v = 1) (hδ : hexNorm δ = 1) :
    ∃ f : TriFrame, f.mirror = false ∧ f.fwd v = δ := by
  obtain ⟨i, hi⟩ := unit_eq_rot v hv
  obtain ⟨j, hj⟩ := unit_eq_rot δ hδ
  refine ⟨⟨⟨(j.val + 6 - i.val) % 6, Nat.mod_lt _ (by norm_num)⟩, false⟩, rfl, ?_⟩
  simp only [TriFrame.fwd, Bool.false_eq_true, ite_false]
  rw [← hi, ← hj, ← Function.iterate_add_apply]
  have hper : ∀ n : ℕ, triRot^[n] (1, 0) = triRot^[n % 6] ((1, 0) : ℤ × ℤ) := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n 6]
    rw [Function.iterate_add_apply]
    congr 1
    induction n / 6 with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, triRot_six, ih]
  rw [hper, hper j.val]
  congr 1
  omega

theorem fwd_injective (f : TriFrame) : Function.Injective f.fwd := by
  intro u v h
  rw [← f.bwd_fwd u, h, f.bwd_fwd]

/-! ## C. The frozen view of a lone robot on a complete node -/

/-- At a complete node the names a robot sees are the vectors of norm at most `φ`, in every
frame. -/
theorem visible_eq {a b φ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hφ : φ ≤ 2)
    {p : Fin a × Fin b} (hp : Complete a b φ p) (f : TriFrame) :
    {δ | ∃ w : Fin a × Fin b, (triGraph a b).dist p w ≤ φ ∧ f.fwd (triAxial w - triAxial p) = δ}
      = {δ | hexNorm δ ≤ φ} := by
  ext δ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [TriFrame.hexNorm_fwd]
    exact (dist_le_iff ha hb hφ hp w).1 hw
  · intro hδ
    have hv : hexNorm (f.bwd δ) ≤ φ := by
      have := TriFrame.hexNorm_fwd f (f.bwd δ)
      rw [TriFrame.fwd_bwd] at this
      omega
    obtain ⟨w, hw⟩ := hp _ hv
    have hd : triAxial w - triAxial p = f.bwd δ := by rw [hw]; abel
    refine ⟨w, (dist_le_iff ha hb hφ hp w).2 (by rw [hd]; exact hv), ?_⟩
    rw [hd, TriFrame.fwd_bwd]

/-- **The view of a lone robot on a complete node does not depend on its frame.** -/
theorem look_frozen {a b φ : ℕ} {C : Type*} (ha : 1 ≤ a) (hb : 1 ≤ b) (hφ : φ ≤ 2) {k : ℕ}
    (hk : k ≤ 1) (adv adv' : Fin k → TriFrame) (cfg : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (hp : Complete a b φ (cfg i).1) :
    triView a b φ adv cfg i = triView a b φ adv' cfg i := by
  have hji : ∀ j : Fin k, j = i := fun j => Fin.ext (by have := j.isLt; have := i.isLt; omega)
  unfold triView
  congr 1
  · rw [visible_eq ha hb hφ hp, visible_eq ha hb hφ hp]
  · funext δ
    congr 2
    apply Finset.filter_congr
    intro j _
    rw [hji j, sub_self, TriFrame.fwd_zero, TriFrame.fwd_zero]

/-! ## D. The move of the engine -/

section move

variable {a b φ : ℕ} {C : Type*} {k : ℕ}

/-- A robot stays or moves to a neighbour. -/
theorem move_cases (adv : Fin k → TriFrame) (cfg : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (act : RobotAct (ℤ × ℤ)) :
    (Graphs.triSystem a b φ C k).move adv cfg i act = (cfg i).1 ∨
      (triGraph a b).Adj (cfg i).1 ((Graphs.triSystem a b φ C k).move adv cfg i act) := by
  cases act with
  | stay => left; rfl
  | step δ =>
    show (if h : ∃ w : Fin a × Fin b, (triGraph a b).Adj (cfg i).1 w ∧
        (adv i).fwd (triAxial w - triAxial (cfg i).1) = δ then Classical.choose h else (cfg i).1)
      = (cfg i).1 ∨ (triGraph a b).Adj (cfg i).1
        (if h : ∃ w : Fin a × Fin b, (triGraph a b).Adj (cfg i).1 w ∧
          (adv i).fwd (triAxial w - triAxial (cfg i).1) = δ then Classical.choose h else (cfg i).1)
    split
    · next h => right; exact (Classical.choose_spec h).1
    · left; rfl

/-- A robot that moves named a unit vector. -/
theorem move_unit (adv : Fin k → TriFrame) (cfg : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (act : RobotAct (ℤ × ℤ))
    (h : (Graphs.triSystem a b φ C k).move adv cfg i act ≠ (cfg i).1) :
    ∃ δ, act = .step δ ∧ hexNorm δ = 1 := by
  cases act with
  | stay => exact absurd rfl h
  | step δ =>
    refine ⟨δ, rfl, ?_⟩
    change (if h : ∃ w : Fin a × Fin b, (triGraph a b).Adj (cfg i).1 w ∧
        (adv i).fwd (triAxial w - triAxial (cfg i).1) = δ then Classical.choose h else (cfg i).1)
      ≠ (cfg i).1 at h
    split at h
    · next hw =>
      obtain ⟨hadj, hf⟩ := Classical.choose_spec hw
      rw [← hf, TriFrame.hexNorm_fwd]
      exact hadj
    · exact absurd rfl h

/-- A robot whose frame names the displacement to a neighbour `q` by `δ`, and which steps to
`δ`, arrives at `q`. -/
theorem move_target (adv : Fin k → TriFrame) (cfg : Fin k → (Fin a × Fin b) × C) (i : Fin k)
    (δ : ℤ × ℤ) (q : Fin a × Fin b) (hadj : (triGraph a b).Adj (cfg i).1 q)
    (hf : (adv i).fwd (triAxial q - triAxial (cfg i).1) = δ) :
    (Graphs.triSystem a b φ C k).move adv cfg i (.step δ) = q := by
  have hex : ∃ w : Fin a × Fin b, (triGraph a b).Adj (cfg i).1 w ∧
      (adv i).fwd (triAxial w - triAxial (cfg i).1) = δ := ⟨q, hadj, hf⟩
  change (if h : ∃ w : Fin a × Fin b, (triGraph a b).Adj (cfg i).1 w ∧
      (adv i).fwd (triAxial w - triAxial (cfg i).1) = δ then Classical.choose h else (cfg i).1) = q
  simp only [hex, ↓reduceDIte]
  obtain ⟨-, hc⟩ := Classical.choose_spec hex
  have := fwd_injective _ (hc.trans hf.symm)
  exact triAxial_injective a b (sub_left_injective this)

end move

/-! ## E. The bouncing run -/

/-- A node is **deep** when it and all its neighbours are complete. -/
def Deep (a b φ : ℕ) (p : Fin a × Fin b) : Prop :=
  Complete a b φ p ∧ ∀ w, (triGraph a b).Adj p w → Complete a b φ w

/-- The neighbour of a node in the direction `(1, 0)`, when it exists (the node itself
otherwise). -/
noncomputable def east {a b : ℕ} (q : Fin a × Fin b) : Fin a × Fin b :=
  open Classical in
  if h : ∃ w : Fin a × Fin b, triAxial w = triAxial q + (1, 0) then Classical.choose h else q

theorem east_adj {a b φ : ℕ} (hφ : 1 ≤ φ) {q : Fin a × Fin b} (hq : Complete a b φ q) :
    (triGraph a b).Adj q (east q) := by
  have hex : ∃ w : Fin a × Fin b, triAxial w = triAxial q + (1, 0) := hq (1, 0) (by
    simp [hexNorm]; omega)
  show hexNorm (triAxial (east q) - triAxial q) = 1
  unfold east
  simp only [hex, ↓reduceDIte]
  rw [Classical.choose_spec hex]
  simp [hexNorm]

/-- The frame that names the displacement `v` by `δ` with a rotation, when there is one. -/
noncomputable def frameFor (v δ : ℤ × ℤ) : TriFrame :=
  open Classical in
  if h : ∃ f : TriFrame, f.mirror = false ∧ f.fwd v = δ then Classical.choose h
  else TriFrame.identity

theorem frameFor_oriented (v δ : ℤ × ℤ) : (frameFor v δ).mirror = false := by
  unfold frameFor
  split
  · next h => exact (Classical.choose_spec h).1
  · rfl

theorem frameFor_fwd (v δ : ℤ × ℤ) (hv : hexNorm v = 1) (hδ : hexNorm δ = 1) :
    (frameFor v δ).fwd v = δ := by
  have hex := exists_rot v δ hv hδ
  unfold frameFor
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2

/-- The **start configuration under the designated start**: the composed task's start
configuration (`Topology.Triangular.startConfig`) at the meaning of the start policy
`designated` (`Engine/Start/Designated.lean`); it replaces the old engine's
`p.startConfig .designated w φ`. -/
noncomputable abbrev startDesignated {c K : ℕ} (p : TriRobotProgram c K) (w : TriRobotInstance)
    (φ : ℕ) :
    Configuration (Assemble.GraphRobots.triSystem w.a w.b φ (Fin c) p.robots) (Fin K) :=
  Assumptions.Model.Topology.Triangular.startConfig Assumptions.Engine.Start.Designated.meaning
    p w φ

section bounce

variable {c K : ℕ} (p : TriRobotProgram c K) (w : TriRobotInstance) (φ : ℕ)

/-- The system and the algorithm of the program on the grid of the instance. -/
local notation "Sys" => Assemble.GraphRobots.triSystem w.a w.b φ (Fin c) p.robots
local notation "Alg" => p.toAlgorithm w.a w.b φ

/-- The action the program takes in the identity frame. -/
noncomputable def idAct (cfg : Configuration Sys (Fin K)) (i : Fin p.robots) :
    RobotAct (ℤ × ℤ) :=
  ((Alg).compute (cfg i).2 ((Sys).look (fun _ => TriFrame.identity) (fun j => (cfg j).1) i)).2.2

/-- Where the adversary sends a robot that steps from a complete node: back to the node it
came from, or, at the start, to its neighbour in the direction `(1, 0)`. -/
noncomputable def target (pos : Fin w.a × Fin w.b) (prev : Option (Fin w.a × Fin w.b)) :
    Fin w.a × Fin w.b :=
  match prev with
  | some q => q
  | none => east pos

/-- **The adversary's frames**: a rotation naming the displacement to the target by the
robot's step, when it steps. -/
noncomputable def chosen (cfg : Configuration Sys (Fin K)) (prev : Option (Fin w.a × Fin w.b))
    (i : Fin p.robots) : TriFrame :=
  match idAct p w φ cfg i with
  | .stay => TriFrame.identity
  | .step δ => frameFor (triAxial (target w (cfg i).1.1 prev) - triAxial (cfg i).1.1) δ

variable (hk : p.robots = 1)

/-- The robot. -/
def i0 : Fin p.robots := ⟨0, by omega⟩

open Classical in
/-- **The bouncing run**, with the node the robot came from. -/
noncomputable def bounce : ℕ → Configuration Sys (Fin K) × Option (Fin w.a × Fin w.b)
  | 0 => (startDesignated p w φ, none)
  | t + 1 =>
    let st := bounce t
    let cfg' := step Sys Alg Set.univ (chosen p w φ st.1 st.2) st.1
    (cfg', if (cfg' (i0 p hk)).1.1 = (st.1 (i0 p hk)).1.1 then st.2 else some (st.1 (i0 p hk)).1.1)

/-- The start node of the robot. -/
noncomputable def p0 : Fin w.a × Fin w.b := ((bounce p w φ hk 0).1 (i0 p hk)).1.1

open Classical in
/-- **The invariant of the bouncing run**: the node the robot came from is a neighbour; a
deep node it stands on, or came from, is its start or the start's eastern neighbour. -/
theorem bounce_inv (hφ1 : 1 ≤ φ) (hφ : φ ≤ 2) (t : ℕ) :
    (∀ q, (bounce p w φ hk t).2 = some q →
        (triGraph w.a w.b).Adj ((bounce p w φ hk t).1 (i0 p hk)).1.1 q) ∧
      ((bounce p w φ hk t).2 = none → ((bounce p w φ hk t).1 (i0 p hk)).1.1 = p0 p w φ hk) ∧
      (Deep w.a w.b φ ((bounce p w φ hk t).1 (i0 p hk)).1.1 →
        ((bounce p w φ hk t).1 (i0 p hk)).1.1 = p0 p w φ hk ∨
          ((bounce p w φ hk t).1 (i0 p hk)).1.1 = east (p0 p w φ hk)) ∧
      (∀ q, (bounce p w φ hk t).2 = some q → Deep w.a w.b φ q →
        q = p0 p w φ hk ∨ q = east (p0 p w φ hk)) := by
  have ha : 1 ≤ w.a := le_trans (by norm_num) w.ha
  have hb : 1 ≤ w.b := le_trans (by norm_num) w.hb
  have hk1 : p.robots ≤ 1 := hk.le
  induction t with
  | zero =>
    refine ⟨fun q h => absurd h (by simp [bounce]), fun _ => rfl, fun _ => Or.inl rfl,
      fun q h => absurd h (by simp [bounce])⟩
  | succ t ih =>
    obtain ⟨I1, I2, I3, I4⟩ := ih
    -- the data of round `t`
    obtain ⟨st, hst⟩ : ∃ st, st = bounce p w φ hk t := ⟨_, rfl⟩
    rw [← hst] at I1 I2 I3 I4
    set i := i0 p hk with hi
    set cfg := st.1 with hcfg
    set prev := st.2 with hprev
    set pos := (cfg i).1.1 with hpos
    set adv := chosen p w φ cfg prev with hadv
    set cfg' := step Sys Alg Set.univ adv cfg with hcfg'
    have hb1 : (bounce p w φ hk (t + 1)).1 = cfg' := by
      show (step Sys Alg Set.univ (chosen p w φ (bounce p w φ hk t).1 (bounce p w φ hk t).2)
        (bounce p w φ hk t).1) = _
      rw [← hst]
    have hb2 : (bounce p w φ hk (t + 1)).2 =
        if (cfg' i).1.1 = pos then prev else some pos := by
      show (if _ = _ then (bounce p w φ hk t).2 else some _) = _
      rw [← hst]
    -- the new position
    have hnew : (cfg' i).1.1 = (Sys).move adv (fun j => (cfg j).1) i
        ((Alg).compute (cfg i).2 ((Sys).look adv (fun j => (cfg j).1) i)).2.2 :=
      step_active_position _ _ _ _ _ (Set.mem_univ i)
    -- in a complete node the program acts as in the identity frame
    have hfroz : Complete w.a w.b φ pos →
        ((Alg).compute (cfg i).2 ((Sys).look adv (fun j => (cfg j).1) i)).2.2 = idAct p w φ cfg i := by
      intro hc
      have hl : (Sys).look adv (fun j => (cfg j).1) i =
          (Sys).look (fun _ => TriFrame.identity) (fun j => (cfg j).1) i := by
        show triView w.a w.b φ adv (fun j => (cfg j).1) i =
          triView w.a w.b φ (fun _ => TriFrame.identity) (fun j => (cfg j).1) i
        exact look_frozen ha hb hφ hk1 adv _ (fun j => (cfg j).1) i hc
      unfold idAct
      rw [hl]
    rw [hb1, hb2]
    by_cases hA : Complete w.a w.b φ pos ∧ ∃ δ, idAct p w φ cfg i = .step δ ∧ hexNorm δ = 1
    · -- the adversary sends the robot to the target
      obtain ⟨hc, δ, hact, hδ⟩ := hA
      have htadj : (triGraph w.a w.b).Adj pos (target w pos prev) := by
        cases hpv : prev with
        | some q => exact I1 q hpv
        | none => exact east_adj hφ1 hc
      have hframe : adv i = frameFor (triAxial (target w pos prev) - triAxial pos) δ := by
        show chosen p w φ cfg prev i = _
        unfold chosen
        rw [hact]
      have hmove : (cfg' i).1.1 = target w pos prev := by
        rw [hnew, hfroz hc, hact]
        apply move_target
        · exact htadj
        · rw [hframe]
          exact frameFor_fwd _ _ htadj hδ
      have hne : (cfg' i).1.1 ≠ pos := by
        rw [hmove]; exact fun h => (triGraph w.a w.b).loopless.irrefl _ (h ▸ htadj)
      simp only [hne, ↓reduceIte]
      refine ⟨?_, fun h => absurd h (by simp), ?_, ?_⟩
      · intro q hq
        cases hq
        exact hmove ▸ htadj.symm
      · intro hd
        rw [hmove] at hd ⊢
        cases hpv : prev with
        | some q =>
          simp only [hpv] at hd
          exact I4 q hpv hd
        | none =>
          have : target w pos none = east pos := rfl
          rw [this, I2 hpv]
          exact Or.inr rfl
      · intro q hq hd
        cases hq
        exact I3 hd
    · -- otherwise the robot stays, or leaves a node it may leave
      by_cases hstay : (cfg' i).1.1 = pos
      · simp only [hstay, ↓reduceIte]
        exact ⟨I1, I2, I3, I4⟩
      · simp only [hstay, ↓reduceIte]
        have hadj : (triGraph w.a w.b).Adj pos (cfg' i).1.1 := by
          rcases move_cases (φ := φ) (C := Fin c) adv (fun j => (cfg j).1) i
            ((Alg).compute (cfg i).2 ((Sys).look adv (fun j => (cfg j).1) i)).2.2 with h | h
          · exact absurd (hnew.trans h) hstay
          · exact hnew ▸ h
        refine ⟨?_, fun h => absurd h (by simp), ?_, ?_⟩
        · intro q hq
          cases hq
          exact hadj.symm
        · intro hd
          exfalso
          have hc : Complete w.a w.b φ pos := hd.2 pos hadj.symm
          obtain ⟨δ, hδact, hδ⟩ := move_unit (φ := φ) (C := Fin c) adv (fun j => (cfg j).1) i
            ((Alg).compute (cfg i).2 ((Sys).look adv (fun j => (cfg j).1) i)).2.2
            (fun h => hstay (hnew.trans h))
          exact hA ⟨hc, δ, (hfroz hc).symm.trans hδact, hδ⟩
        · intro q hq hd
          cases hq
          exact I3 hd

/-- **The robot never stands on a deep node other than its start and the start's eastern
neighbour.** -/
theorem bounce_avoids (hφ1 : 1 ≤ φ) (hφ : φ ≤ 2) (t : ℕ) (D : Fin w.a × Fin w.b)
    (hD : Deep w.a w.b φ D) (h0 : D ≠ p0 p w φ hk) (h1 : D ≠ east (p0 p w φ hk)) :
    ((bounce p w φ hk t).1 (i0 p hk)).1.1 ≠ D := by
  intro h
  rcases (bounce_inv p w φ hk hφ1 hφ t).2.2.1 (h ▸ hD) with h' | h'
  · exact h0 (h ▸ h')
  · exact h1 (h ▸ h')

end bounce

/-! ## F. The grid `11 × 11` and its deep nodes -/

/-- A node at least four columns and rows from every side is deep for `φ ≤ 2`. -/
theorem deep_of_bounds {a b φ : ℕ} (hφ : φ ≤ 2) (p : Fin a × Fin b)
    (hc1 : 4 ≤ p.1.val) (hc2 : p.1.val + 5 ≤ a) (hr1 : 4 ≤ p.2.val) (hr2 : p.2.val + 5 ≤ b) :
    Deep a b φ p := by
  refine ⟨complete_of_bounds hφ p (by omega) (by omega) (by omega) (by omega), fun q hq => ?_⟩
  have h : hexNorm (triAxial q - triAxial p) = 1 := hq
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ := p
  obtain ⟨⟨c', hc'⟩, ⟨r', hr'⟩⟩ := q
  change 4 ≤ c at hc1
  change c + 5 ≤ a at hc2
  change 4 ≤ r at hr1
  change r + 5 ≤ b at hr2
  simp only [triAxial, hexNorm, Prod.fst_sub, Prod.snd_sub] at h
  apply complete_of_bounds hφ <;> simp only <;> omega

/-- The **grid of `11` columns of `11` nodes** (the adversary's placement is not read: the
start is designated). -/
def grid11 : TriRobotInstance := ⟨11, 11, by norm_num, by norm_num, fun _ _ => (0, 0)⟩

/-- Three deep nodes of the grid `11 × 11`. -/
def deepA : Fin 11 × Fin 11 := (4, 4)
def deepB : Fin 11 × Fin 11 := (4, 5)
def deepC : Fin 11 × Fin 11 := (4, 6)

/-- **Among three deep nodes one avoids any two nodes.** -/
theorem exists_deep_avoiding {φ : ℕ} (hφ : φ ≤ 2) (x y : Fin 11 × Fin 11) :
    ∃ D : Fin 11 × Fin 11, Deep 11 11 φ D ∧ D ≠ x ∧ D ≠ y := by
  have hA : Deep 11 11 φ deepA := deep_of_bounds hφ _ (by decide) (by decide) (by decide) (by decide)
  have hB : Deep 11 11 φ deepB := deep_of_bounds hφ _ (by decide) (by decide) (by decide) (by decide)
  have hC : Deep 11 11 φ deepC := deep_of_bounds hφ _ (by decide) (by decide) (by decide) (by decide)
  have hAB : deepA ≠ deepB := by decide
  have hAC : deepA ≠ deepC := by decide
  have hBC : deepB ≠ deepC := by decide
  by_cases h1 : deepA ≠ x ∧ deepA ≠ y
  · exact ⟨deepA, hA, h1⟩
  by_cases h2 : deepB ≠ x ∧ deepB ≠ y
  · exact ⟨deepB, hB, h2⟩
  push Not at h1 h2
  refine ⟨deepC, hC, ?_, ?_⟩
  · rintro rfl
    exact hAB ((h1 hAC).trans (h2 hBC).symm)
  · rintro rfl
    have hx1 : deepA = x := by
      by_contra h; exact hAC (h1 h)
    have hx2 : deepB = x := by
      by_contra h; exact hBC (h2 h)
    exact hAB (hx1.trans hx2.symm)

/-! ## G. One robot cannot explore perpetually -/

/-- **No program of at most one robot explores the triangular grid `11 × 11` perpetually**,
in any variant with a designated start, FSYNC, no faults, the perpetual goal and a range
`1 ≤ φ ≤ 2` (the adversary uses rotations only, so the chirality and the frame consistency do not
matter), and an exclusivity that allows the runs of a single robot (`AdmitsSolo`: towers and
exclusivity both do, so the exclusivity does not matter either).  Stated over the meanings of the
assumptions (`Topology.Triangular.Parts`); the old statement over the old engine's axes is
derived in `Assemble/GraphRobots/SplitCheckProofs.lean` (`old_not_task_one`). -/
theorem not_task_one (P : Assumptions.Model.Topology.Triangular.Parts)
    (hst : P.start = Assumptions.Engine.Start.Designated.meaning)
    (hf : P.faults = Assumptions.Model.Faults.None.meaning)
    (hs : P.scheduler = Assumptions.Family.Scheduler.FSync.meaning)
    (hex : P.exclusivity.AdmitsSolo)
    (hgl : P.goal = Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning)
    (hφ1 : 1 ≤ P.visibility.range) (hφ : P.visibility.range ≤ 2)
    (alg : TriRobotAlgorithm) (hk : alg.team ≤ 1) :
    ¬ Assumptions.Model.Topology.Triangular.task P alg grid11 := by
  intro hT
  set φ := P.visibility.range with hφdef
  set p := alg.program with hp
  have hk' : p.robots ≤ 1 := hk
  rcases Nat.lt_or_ge p.robots 1 with h0 | h1
  · -- no robot: no node is visited
    have hz : p.robots = 0 := by omega
    let e : TriRobotProgram.Run p grid11.a grid11.b grid11.ha grid11.hb φ :=
      { conf := fun _ => Assumptions.Model.Topology.Triangular.startConfig P.start p grid11 φ
        sched := fun _ => Set.univ
        adv := fun _ _ => TriFrame.identity }
    have hfol : ∀ t i, e.FollowsStep t i := fun _ i => absurd i.isLt (by omega)
    have henv : Assumptions.Model.Topology.Triangular.env P e := by
      refine ⟨fun _ i => absurd i.isLt (by omega), ?_, ?_, ?_, ?_, ?_,
        fun _ _ i => absurd i.isLt (by omega)⟩
      · haveI : Subsingleton (Fin p.robots) := Fin.subsingleton_iff_le_one.mpr hk'
        exact hex e
      all_goals rw [hf]
      · exact hfol
      all_goals trivial
    have hrun : P.scheduler.run e := by
      rw [hs]; exact fun _ => rfl
    have hg : Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning.run P.crashes e :=
      hgl ▸ hT e rfl henv hrun
    let d : CrashData e := ⟨∅, fun _ => 0, fun t i _ => hfol t i, fun i hi => absurd hi (by simp)⟩
    obtain ⟨_, _, r, _, _⟩ := hg d (AtMostFaulty.empty _) (deepA : Fin 11 × Fin 11) 0
    have hr0 : alg.program.robots = 0 := hz
    exact absurd (lt_of_lt_of_eq r.isLt hr0) (Nat.not_lt_zero _)
  · -- one robot: the bouncing run
    have hk1 : p.robots = 1 := by omega
    let e : TriRobotProgram.Run p grid11.a grid11.b grid11.ha grid11.hb φ :=
      { conf := fun t => (bounce p grid11 φ hk1 t).1
        sched := fun _ => Set.univ
        adv := fun t => chosen p grid11 φ (bounce p grid11 φ hk1 t).1 (bounce p grid11 φ hk1 t).2 }
    have hfol : ∀ t i, e.FollowsStep t i := fun _ _ => rfl
    have hji : ∀ j : Fin p.robots, j = i0 p hk1 :=
      fun j => Fin.ext (by
        have h1 := j.isLt
        have h2 : alg.program.robots = 1 := hk1
        show j.val = 0
        omega)
    have hor : ∀ t i, (e.adv t i).mirror = false := by
      intro t i
      show (chosen p grid11 φ _ _ i).mirror = false
      unfold chosen
      split
      · rfl
      · exact frameFor_oriented _ _
    have henv : Assumptions.Model.Topology.Triangular.env P e := by
      refine ⟨fun t i _ => hor t i, ?_, ?_, ?_, ?_, ?_,
        fun _ t i => (hor t i).trans (hor 0 i).symm⟩
      · haveI : Subsingleton (Fin p.robots) := Fin.subsingleton_iff_le_one.mpr hk'
        exact hex e
      all_goals rw [hf]
      · exact hfol
      all_goals trivial
    have hrun : P.scheduler.run e := by
      rw [hs]; exact fun _ => rfl
    have h0 : e.conf 0 =
        Assumptions.Model.Topology.Triangular.startConfig P.start p grid11 φ := by
      show startDesignated p grid11 φ = _
      rw [hst]
    have hg : Assumptions.Family.Goal.ExplorationLuminous.Perpetual.meaning.run P.crashes e :=
      hgl ▸ hT e h0 henv hrun
    let d : CrashData e := ⟨∅, fun _ => 0, fun t i _ => hfol t i, fun i hi => absurd hi (by simp)⟩
    obtain ⟨D, hD, hD0, hD1⟩ := exists_deep_avoiding hφ (p0 p grid11 φ hk1) (east (p0 p grid11 φ hk1))
    obtain ⟨t', -, r, -, hr⟩ := hg d (AtMostFaulty.empty _) D 0
    rw [hji r] at hr
    exact bounce_avoids p grid11 φ hk1 hφ1 hφ t' D hD hD0 hD1 hr

/-! ## H. The rows

Both are `QuestionOn` with the class of all instances; the class is inhabited (every program
of one robot admits every grid: the start is designated).  The model with chirality and
`φ = 2` has a solver, the two-robot sweep `TriangularPair.pairAlg`
(`TriangularPair.pair_solves`), so its row counts.  No algorithm of the model without
chirality is known to meet the goal (its solver is the survey's open question), so by the
rule of the library that row is named `_vacuous` and booked PROVED (VACUOUS). -/

open MobilityMatters.Formalization in
/-- **[Das2025Triangular] Theorem 3.1, chirality and `φ = 2`**: no algorithm of one robot
explores every triangular grid perpetually.  Non-vacuity: `TriangularLights.light_solves`, a
two-robot, two-colour, one-state solver in the same model (`TriangularLights.lightAlg`). -/
theorem lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0 :
    Claims.exploration_luminous.obligation_lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0
      Models.model_triangular_fsync_perpetual_chirality_phi2
      Models.model_triangular_fsync_perpetual_chirality_phi2_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : alg.1.team ≤ 1 := ha grid11
  exact not_task_one Models.parts_triangular_fsync_perpetual_chirality_phi2 rfl rfl rfl
    Assumptions.Engine.Exclusivity.Towers.admitsSolo rfl (by decide) (by decide) alg.1 hk (hall grid11 trivial trivial)

open MobilityMatters.Formalization in
/-- **[Das2025Triangular] Theorem 3.1, no chirality and `φ = 1`**: no algorithm of one robot
explores every triangular grid perpetually. -/
theorem lb_Das2025Triangular_triangular_fsync_perpetual_0_vacuous :
    Claims.exploration_luminous.obligation_lb_Das2025Triangular_triangular_fsync_perpetual_0
      Models.model_triangular_fsync_perpetual
      Models.model_triangular_fsync_perpetual_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : alg.1.team ≤ 1 := ha grid11
  exact not_task_one Models.parts_triangular_fsync_perpetual rfl rfl rfl
    Assumptions.Engine.Exclusivity.Towers.admitsSolo rfl (by decide) (by decide) alg.1 hk (hall grid11 trivial trivial)

end MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot

#print axioms MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot.lb_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0
#print axioms MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot.lb_Das2025Triangular_triangular_fsync_perpetual_0_vacuous
