module

public import MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot

@[expose] public section

/-!
# Two robots explore every triangular grid perpetually (chirality, `φ = 2`)

The upper half of [Das2025Triangular]'s agent optimality in the generated model
`model_triangular_fsync_perpetual_chirality_phi2` (the task of `Topology/Triangular.lean`):
a program of **two robots** and **one colour** that explores every triangular grid
perpetually, against every choice of rotations by the adversary.

The program is ours, not the paper's: it uses **nine internal states**, which the generated
robots had until 12 Nov 2026 (`M-mem`, defect queue item 28); it is no longer an algorithm of the
model, and the rows are proved by the light-only program of `TriangularLights.lean`.
It does not read the sides of the grid (`M-n`).

* **Round 0.**  The robots stand on `(0,0)` and `(0,1)`; a robot is the *upper* one iff the
  node opposite its partner is visible.
* **Afterwards** each robot recovers its frame from its partner (the partner's global
  direction is `(0,−1)` for the upper robot, `(0,1)` for the lower; a rotation is determined by
  the image of one unit vector), reads the existence of eight nodes around the pair (all within
  distance two, through the partner), and both compute the same `plan`: the pair moves up or
  down its column, shifts to the next column at the end, and reverses its horizontal direction
  at the last column.
* **The abstract run** `nextG`: every pass (one column) takes `b − 1` rounds; after `2a`
  passes the run is back at its start (`period`), and every node is visited in the first
  period (`covers`).

The simulation `search/triangular/sweep.py` checked the program on every grid with
`3 ≤ a, b ≤ 16`, against random rotations, before this proof.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularPair

open MobilityMatters.Graphs MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot

/-! ## F1. The abstract run -/

/-- **A node exists** at the axial coordinates `(X, Y)` of the grid with `a` columns of `b`
nodes. -/
def Ex (a b : ℕ) (X Y : ℤ) : Prop := 0 ≤ X ∧ X < a ∧ 0 ≤ Y + X / 2 ∧ Y + X / 2 < b

instance (a b : ℕ) (X Y : ℤ) : Decidable (Ex a b X Y) := by
  unfold Ex; infer_instance

theorem exists_node_iff (a b : ℕ) (X Y : ℤ) :
    (∃ w : Fin a × Fin b, triAxial w = (X, Y)) ↔ Ex a b X Y := by
  constructor
  · rintro ⟨⟨⟨c, hc⟩, ⟨r, hr⟩⟩, h⟩
    simp only [triAxial, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    unfold Ex
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(⟨X.toNat, by omega⟩, ⟨(Y + X / 2).toNat, by omega⟩), ?_⟩
    simp only [triAxial, Prod.mk.injEq]
    constructor <;> omega

/-- **The plan of the pair**, from the existence of the nodes around the upper robot `U`
(`E q`: the node `U + q` exists; the lower robot is `U + (0,−1)`): the move of the pair (the
zero vector: no move) and the new mode (`up`, `right`). -/
def plan (up right : Bool) (E : ℤ × ℤ → Bool) : (ℤ × ℤ) × Bool × Bool :=
  if up then
    if E (0, 1) then ((0, 1), true, right)
    else if right then
      if E (1, 0) then ((1, 0), false, true)
      else if E (1, -1) then ((1, -1), false, true)
      else ((0, 0), false, false)
    else
      if E (-1, 1) then ((-1, 1), false, false)
      else if E (-1, 0) then ((-1, 0), false, false)
      else ((0, 0), false, true)
  else
    if E (0, -2) then ((0, -1), false, right)
    else if right then
      if E (1, -2) then ((1, -1), true, true)
      else if E (1, -1) then ((1, 0), true, true)
      else ((0, 0), true, false)
    else
      if E (-1, -1) then ((-1, 0), true, false)
      else if E (-1, 0) then ((-1, 1), true, false)
      else ((0, 0), true, true)

/-- The eight vectors the plan reads. -/
def queries : List (ℤ × ℤ) := [(0, 1), (1, 0), (1, -1), (-1, 1), (-1, 0), (0, -2), (1, -2), (-1, -1)]

/-- The plan reads only the eight queried vectors. -/
theorem plan_congr (up right : Bool) (E E' : ℤ × ℤ → Bool)
    (h : ∀ q ∈ queries, E q = E' q) : plan up right E = plan up right E' := by
  have h1 := h (0, 1) (by simp [queries])
  have h2 := h (1, 0) (by simp [queries])
  have h3 := h (1, -1) (by simp [queries])
  have h4 := h (-1, 1) (by simp [queries])
  have h5 := h (-1, 0) (by simp [queries])
  have h6 := h (0, -2) (by simp [queries])
  have h7 := h (1, -2) (by simp [queries])
  have h8 := h (-1, -1) (by simp [queries])
  unfold plan
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

/-- The moves of the plan are the zero vector or unit vectors. -/
theorem plan_move (up right : Bool) (E : ℤ × ℤ → Bool) :
    (plan up right E).1 = 0 ∨ hexNorm (plan up right E).1 = 1 := by
  unfold plan
  split_ifs <;> first | (left; rfl) | (right; simp [hexNorm])

/-- **The abstract state**: the lower robot at the axial coordinates `(x, y)`, the upper one at
`(x, y + 1)`, the vertical and the horizontal direction. -/
structure GS where
  x : ℤ
  y : ℤ
  up : Bool
  right : Bool
  deriving DecidableEq

/-- **One round of the abstract run.** -/
def nextG (a b : ℕ) (G : GS) : GS :=
  let r := plan G.up G.right (fun q => decide (Ex a b (G.x + q.1) (G.y + 1 + q.2)))
  ⟨G.x + r.1.1, G.y + r.1.2, r.2.1, r.2.2⟩

/-- Both robots stand on nodes. -/
def Valid (a b : ℕ) (G : GS) : Prop := Ex a b G.x G.y ∧ Ex a b G.x (G.y + 1)

/-- **The abstract run keeps the robots on the grid.** -/
theorem valid_next {a b : ℕ} (hb : 3 ≤ b) {G : GS} (hG : Valid a b G) :
    Valid a b (nextG a b G) := by
  obtain ⟨x, y, up, right⟩ := G
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩ := hG
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  unfold nextG plan Valid
  cases up <;> cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> simp only [decide_eq_true_eq, Ex] at * <;> omega

/-- The start of a pass: the pair at the bottom of column `x` going up, or at its top going
down. -/
def S (b : ℕ) (x : ℤ) (up h : Bool) : GS :=
  if up then ⟨x, -(x / 2), true, h⟩ else ⟨x, b - 2 - x / 2, false, h⟩

/-- The next column, and the horizontal direction after it. -/
def turnX (a : ℕ) (x : ℤ) (h : Bool) : ℤ × Bool :=
  if h then (if x + 1 < a then (x + 1, true) else (x, false))
  else (if 1 ≤ x then (x - 1, false) else (x, true))

theorem nextG_up {a b : ℕ} (x y : ℤ) (h : Bool) (hE : Ex a b x (y + 2)) :
    nextG a b ⟨x, y, true, h⟩ = ⟨x, y + 1, true, h⟩ := by
  have hE' : Ex a b (x + (0, 1).1) (y + 1 + (0, 1).2) := by
    unfold Ex at hE ⊢; simp only; omega
  unfold nextG plan
  simp only [↓reduceIte, decide_eq_true hE']
  simp

theorem nextG_down {a b : ℕ} (x y : ℤ) (h : Bool) (hE : Ex a b x (y - 1)) :
    nextG a b ⟨x, y, false, h⟩ = ⟨x, y - 1, false, h⟩ := by
  have hE' : Ex a b (x + (0, -2).1) (y + 1 + (0, -2).2) := by
    unfold Ex at hE ⊢; simp only; omega
  unfold nextG plan
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true hE']
  simp only [GS.mk.injEq, add_zero, true_and]
  constructor
  · ring
  · trivial

/-- **Up a column**: `k ≤ b − 2` rounds from the bottom. -/
theorem run_up {a b : ℕ} (hb : 3 ≤ b) {x : ℤ} (hx0 : 0 ≤ x) (hxa : x < a) (h : Bool) :
    ∀ k : ℕ, k ≤ b - 2 → (nextG a b)^[k] ⟨x, -(x / 2), true, h⟩ = ⟨x, -(x / 2) + k, true, h⟩ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), nextG_up]
    · simp only [GS.mk.injEq, true_and, and_true]; push_cast; ring
    · unfold Ex; omega

/-- **Down a column**: `k ≤ b − 2` rounds from the top. -/
theorem run_down {a b : ℕ} (hb : 3 ≤ b) {x : ℤ} (hx0 : 0 ≤ x) (hxa : x < a) (h : Bool) :
    ∀ k : ℕ, k ≤ b - 2 →
      (nextG a b)^[k] ⟨x, b - 2 - x / 2, false, h⟩ = ⟨x, b - 2 - x / 2 - k, false, h⟩ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), nextG_down]
    · simp only [GS.mk.injEq, true_and, and_true]; push_cast; ring
    · unfold Ex; omega

/-- **The end of a pass up**: the pair shifts to the next column, or reverses. -/
theorem turn_up {a b : ℕ} (hb : 3 ≤ b) {x : ℤ} (hx0 : 0 ≤ x) (hxa : x < a) (h : Bool) :
    nextG a b ⟨x, -(x / 2) + ((b - 2 : ℕ) : ℤ), true, h⟩ =
      S b (turnX a x h).1 false (turnX a x h).2 := by
  have hb2 : ((b - 2 : ℕ) : ℤ) = (b : ℤ) - 2 := by omega
  rw [hb2]
  unfold nextG plan S turnX
  cases h <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> simp only [decide_eq_true_eq, Ex, GS.mk.injEq, and_true, true_and] at * <;>
    omega

/-- **The end of a pass down**: the pair shifts to the next column, or reverses. -/
theorem turn_down {a b : ℕ} (hb : 3 ≤ b) {x : ℤ} (hx0 : 0 ≤ x) (hxa : x < a) (h : Bool) :
    nextG a b ⟨x, b - 2 - x / 2 - ((b - 2 : ℕ) : ℤ), false, h⟩ =
      S b (turnX a x h).1 true (turnX a x h).2 := by
  have hb2 : ((b - 2 : ℕ) : ℤ) = (b : ℤ) - 2 := by omega
  rw [hb2]
  unfold nextG plan S turnX
  cases h <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> simp only [decide_eq_true_eq, Ex, GS.mk.injEq, and_true, true_and] at * <;>
    omega

/-- **A pass**: `b − 1` rounds take the start of a pass to the start of the next one. -/
theorem pass {a b : ℕ} (hb : 3 ≤ b) {x : ℤ} (hx0 : 0 ≤ x) (hxa : x < a) (up h : Bool) :
    (nextG a b)^[b - 1] (S b x up h) = S b (turnX a x h).1 (!up) (turnX a x h).2 := by
  have hb1 : b - 1 = (b - 2) + 1 := by omega
  rw [hb1, Function.iterate_succ_apply']
  cases up
  · have hS : S b x false h = ⟨x, b - 2 - x / 2, false, h⟩ := rfl
    rw [hS, run_down hb hx0 hxa h (b - 2) le_rfl]
    exact turn_down hb hx0 hxa h
  · have hS : S b x true h = ⟨x, -(x / 2), true, h⟩ := rfl
    rw [hS, run_up hb hx0 hxa h (b - 2) le_rfl]
    exact turn_up hb hx0 hxa h

/-- The column of the `m`-th pass: `0, 1, …, a − 1`, then `a − 1, …, 0`. -/
def macX (a m : ℕ) : ℤ := if m < a then m else 2 * a - 1 - m

/-- The horizontal direction of the `m`-th pass. -/
def macH (a m : ℕ) : Bool := decide (m < a)

/-- The vertical direction of the `m`-th pass: it flips at every pass. -/
def macU (m : ℕ) : Bool := decide (m % 2 = 0)

theorem macX_bounds {a m : ℕ} (hm : m < 2 * a) : 0 ≤ macX a m ∧ macX a m < a := by
  unfold macX; split_ifs <;> omega

theorem turn_mac {a m : ℕ} (hm : m + 1 < 2 * a) :
    turnX a (macX a m) (macH a m) = (macX a (m + 1), macH a (m + 1)) := by
  unfold turnX macX macH
  by_cases h1 : m + 1 < a
  · have h0 : m < a := by omega
    have h2 : (m : ℤ) + 1 < a := by omega
    simp only [h0, h1, h2, decide_true, ↓reduceIte, Prod.mk.injEq, and_true]
    omega
  · by_cases h0 : m < a
    · have h2 : ¬ ((m : ℤ) + 1 < a) := by omega
      simp only [h0, h1, decide_true, decide_false, ↓reduceIte, h2, Prod.mk.injEq, and_true]
      omega
    · have h2 : (1 : ℤ) ≤ 2 * a - 1 - m := by omega
      simp only [h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte, h2, Prod.mk.injEq, and_true]
      omega

theorem turn_mac_last {a : ℕ} (ha : 1 ≤ a) :
    turnX a (macX a (2 * a - 1)) (macH a (2 * a - 1)) = (0, true) := by
  unfold turnX macX macH
  have h0 : ¬ (2 * a - 1 < a) := by omega
  have h2 : ¬ ((1 : ℤ) ≤ 2 * a - 1 - ((2 * a - 1 : ℕ) : ℤ)) := by omega
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, h2, Prod.mk.injEq, and_true]
  omega

/-- The start of the run: the pair at the bottom of the first column, going up and right. -/
def G0 (b : ℕ) : GS := S b 0 true true

/-- **The run at the start of the `m`-th pass.** -/
theorem run_mac {a b : ℕ} (hb : 3 ≤ b) :
    ∀ m : ℕ, m < 2 * a → (nextG a b)^[m * (b - 1)] (G0 b) = S b (macX a m) (macU m) (macH a m) := by
  intro m
  induction m with
  | zero =>
    intro h
    have : macX a 0 = 0 := by unfold macX; simp; omega
    simp only [Nat.zero_mul, Function.iterate_zero, id_eq, G0, this, macU, macH]
    simp only [decide_true]
    congr
    simp; omega
  | succ m ih =>
    intro hm
    have hb' : (m + 1) * (b - 1) = (b - 1) + m * (b - 1) := by ring
    obtain ⟨hx0, hxa⟩ := macX_bounds (a := a) (m := m) (by omega)
    rw [hb', Function.iterate_add_apply, ih (by omega), pass hb hx0 hxa, turn_mac hm]
    congr 1
    unfold macU
    simp only [Bool.not_eq_eq_eq_not]
    by_cases h : m % 2 = 0
    · simp only [h, decide_true]; symm; simp; omega
    · simp only [h, decide_false]; symm; simp; omega

/-- **The period**: `2a` passes of `b − 1` rounds. -/
def period (a b : ℕ) : ℕ := 2 * a * (b - 1)

theorem run_period {a b : ℕ} (ha : 1 ≤ a) (hb : 3 ≤ b) :
    (nextG a b)^[period a b] (G0 b) = G0 b := by
  have hP : period a b = (b - 1) + (2 * a - 1) * (b - 1) := by
    unfold period
    have : 2 * a = (2 * a - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  obtain ⟨hx0, hxa⟩ := macX_bounds (a := a) (m := 2 * a - 1) (by omega)
  rw [hP, Function.iterate_add_apply, run_mac hb _ (by omega), pass hb hx0 hxa,
    turn_mac_last ha]
  have hu : macU (2 * a - 1) = false := by unfold macU; simp; omega
  rw [hu]
  rfl

theorem run_periodic {a b : ℕ} (ha : 1 ≤ a) (hb : 3 ≤ b) (n k : ℕ) :
    (nextG a b)^[n + k * period a b] (G0 b) = (nextG a b)^[n] (G0 b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * period a b = (n + k * period a b) + period a b by ring,
      Function.iterate_add_apply, run_period ha hb, ih]

/-- The pair covers the node `(X, Y)`. -/
def Covered (G : GS) (X Y : ℤ) : Prop := G.x = X ∧ (G.y = Y ∨ G.y + 1 = Y)

/-- **A pass visits its whole column.** -/
theorem pass_covers {a b : ℕ} (hb : 3 ≤ b) {X Y : ℤ} (hE : Ex a b X Y) (up h : Bool) :
    ∃ k : ℕ, k ≤ b - 2 ∧ Covered ((nextG a b)^[k] (S b X up h)) X Y := by
  obtain ⟨h1, h2, h3, h4⟩ := hE
  cases up
  · have hS : S b X false h = ⟨X, b - 2 - X / 2, false, h⟩ := rfl
    rw [hS]
    by_cases hy : Y + X / 2 ≤ b - 2
    · refine ⟨(b - 2 - (Y + X / 2)).toNat, by omega, ?_⟩
      rw [run_down hb h1 h2 h _ (by omega)]
      refine ⟨rfl, Or.inl ?_⟩
      simp only; omega
    · refine ⟨0, by omega, ?_⟩
      rw [run_down hb h1 h2 h 0 (by omega)]
      refine ⟨rfl, Or.inr ?_⟩
      simp only; omega
  · have hS : S b X true h = ⟨X, -(X / 2), true, h⟩ := rfl
    rw [hS]
    by_cases hy : Y + X / 2 ≤ b - 2
    · refine ⟨(Y + X / 2).toNat, by omega, ?_⟩
      rw [run_up hb h1 h2 h _ (by omega)]
      refine ⟨rfl, Or.inl ?_⟩
      simp only; omega
    · refine ⟨b - 2, le_rfl, ?_⟩
      rw [run_up hb h1 h2 h _ le_rfl]
      refine ⟨rfl, Or.inr ?_⟩
      simp only; omega

/-- **Every node is visited in the first period.** -/
theorem covers {a b : ℕ} (hb : 3 ≤ b) {X Y : ℤ} (hE : Ex a b X Y) :
    ∃ n : ℕ, n < period a b ∧ Covered ((nextG a b)^[n] (G0 b)) X Y := by
  obtain ⟨h1, h2, h3, h4⟩ := hE
  set m := X.toNat with hm
  have hmX : macX a m = X := by
    have hma : m < a := by omega
    unfold macX; simp only [hma, ↓reduceIte]; omega
  obtain ⟨k, hk, hc⟩ := pass_covers hb ⟨h1, h2, h3, h4⟩ (macU m) (macH a m)
  refine ⟨k + m * (b - 1), ?_, ?_⟩
  · have e1 : (m + 1) * (b - 1) ≤ a * (b - 1) := Nat.mul_le_mul_right _ (by omega)
    have e2 : (m + 1) * (b - 1) = m * (b - 1) + (b - 1) := by ring
    have e3 : period a b = a * (b - 1) + a * (b - 1) := by unfold period; ring
    omega
  · rw [Function.iterate_add_apply, run_mac hb m (by omega), hmX]
    exact hc

/-! ## F2. Frames and views -/

theorem triRot_neg (v : ℤ × ℤ) : triRot (-v) = -triRot v := by
  obtain ⟨x, y⟩ := v
  show (-(-y), -x + -y) = (-(-y), -(x + y))
  congr 1
  ring

theorem iterate_triRot_neg (n : ℕ) (v : ℤ × ℤ) : triRot^[n] (-v) = -triRot^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, triRot_neg]

/-- A frame is linear: it names the opposite vector by the opposite name. -/
theorem fwd_neg (f : TriFrame) (v : ℤ × ℤ) : f.fwd (-v) = -f.fwd v := by
  unfold TriFrame.fwd
  split
  · have : triMirror (-v) = -triMirror v := by obtain ⟨x, y⟩ := v; rfl
    rw [this, iterate_triRot_neg]
  · rw [iterate_triRot_neg]

theorem iterate_unit_inj :
    ∀ t t' k : Fin 6, triRot^[t.val] (triRot^[k.val] ((1, 0) : ℤ × ℤ)) =
      triRot^[t'.val] (triRot^[k.val] ((1, 0) : ℤ × ℤ)) → t = t' := by
  decide

/-- **A rotation is determined by the name of one unit vector.** -/
theorem rot_unique (f f' : TriFrame) (hf : f.mirror = false) (hf' : f'.mirror = false)
    (g : ℤ × ℤ) (hg : hexNorm g = 1) (h : f.fwd g = f'.fwd g) : f = f' := by
  obtain ⟨t, m⟩ := f
  obtain ⟨t', m'⟩ := f'
  simp only at hf hf'
  subst hf hf'
  obtain ⟨k, rfl⟩ := unit_eq_rot g hg
  simp only [TriFrame.fwd, Bool.false_eq_true, ↓reduceIte] at h
  rw [iterate_unit_inj t t' k h]

section views

variable {a b φ : ℕ} {C : Type*} (adv : Fin 2 → TriFrame) (cfg : Fin 2 → (Fin a × Fin b) × C)

/-- The other robot. -/
def other (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩

theorem other_ne (i : Fin 2) : other i ≠ i := by
  intro h; have := congrArg Fin.val h; simp [other] at this; omega

theorem eq_or_other (i r : Fin 2) : r = i ∨ r = other i := by
  rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with h | h <;>
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h' | h' <;> subst h h' <;> decide

/-- **The partner is the only robot a robot sees at distance one.** -/
theorem colours_ne_zero_iff (hφ : 1 ≤ φ) (i : Fin 2)
    (hadj : (triGraph a b).Adj (cfg i).1 (cfg (other i)).1) (δ : ℤ × ℤ) (hδ : hexNorm δ = 1) :
    (triView a b φ adv cfg i).colours δ ≠ 0 ↔
      δ = (adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1) := by
  simp only [triView, ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_forall, not_not]
  constructor
  · rintro ⟨r, -, hr⟩
    rcases eq_or_other i r with rfl | rfl
    · rw [sub_self, TriFrame.fwd_zero] at hr
      rw [← hr] at hδ; simp [hexNorm] at hδ
    · exact hr.symm
  · intro h
    refine ⟨other i, ?_, h.symm⟩
    have := SimpleGraph.dist_le hadj.toWalk
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
    omega

open Classical in
/-- The **name of the partner**: a unit name with a robot. -/
noncomputable def partnerDir {C : Type*} (v : HopView (ℤ × ℤ) C) : ℤ × ℤ :=
  if h : ∃ δ : ℤ × ℤ, hexNorm δ = 1 ∧ v.colours δ ≠ 0 then Classical.choose h else (0, 1)

theorem partnerDir_eq (hφ : 1 ≤ φ) (i : Fin 2)
    (hadj : (triGraph a b).Adj (cfg i).1 (cfg (other i)).1) :
    partnerDir (triView a b φ adv cfg i) =
      (adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1) := by
  have hn : hexNorm ((adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1)) = 1 := by
    rw [TriFrame.hexNorm_fwd]; exact hadj
  have hex : ∃ δ : ℤ × ℤ, hexNorm δ = 1 ∧ (triView a b φ adv cfg i).colours δ ≠ 0 :=
    ⟨_, hn, (colours_ne_zero_iff adv cfg hφ i hadj _ hn).2 rfl⟩
  unfold partnerDir
  simp only [hex, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  exact (colours_ne_zero_iff adv cfg hφ i hadj _ h1).1 h2

/-- **A queried node is seen iff it exists**, when it is next to the robot or to its
partner. -/
theorem visible_query (hφ : 2 ≤ φ) (i : Fin 2)
    (hadj : (triGraph a b).Adj (cfg i).1 (cfg (other i)).1) (Q : ℤ × ℤ)
    (hQ : hexNorm Q = 1 ∨ hexNorm (triAxial (cfg i).1 + Q - triAxial (cfg (other i)).1) = 1) :
    (adv i).fwd Q ∈ (triView a b φ adv cfg i).visible ↔
      ∃ w : Fin a × Fin b, triAxial w = triAxial (cfg i).1 + Q := by
  constructor
  · rintro ⟨w, -, hw⟩
    refine ⟨w, ?_⟩
    have := fwd_injective _ hw
    rw [← this]; abel
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_, ?_⟩
    · rcases hQ with hQ | hQ
      · have hA : (triGraph a b).Adj (cfg i).1 w := by
          show hexNorm (triAxial w - triAxial (cfg i).1) = 1
          rw [hw]; simpa using hQ
        have := SimpleGraph.dist_le hA.toWalk
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
        omega
      · have hA : (triGraph a b).Adj (cfg (other i)).1 w := by
          show hexNorm (triAxial w - triAxial (cfg (other i)).1) = 1
          rw [hw]; exact hQ
        have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj hA.toWalk)
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
        omega
    · rw [hw]; congr 1; abel

/-- A robot that names the zero vector stays. -/
theorem move_zero (i : Fin 2) :
    (Graphs.triSystem a b φ C 2).move adv cfg i (.step ((adv i).fwd 0)) = (cfg i).1 := by
  rcases move_cases (φ := φ) adv cfg i (.step ((adv i).fwd 0)) with h | h
  · exact h
  · exfalso
    change (triGraph a b).Adj (cfg i).1
      (if h : ∃ w : Fin a × Fin b, (triGraph a b).Adj (cfg i).1 w ∧
        (adv i).fwd (triAxial w - triAxial (cfg i).1) = (adv i).fwd 0
      then Classical.choose h else (cfg i).1) at h
    split at h
    · next hw =>
      obtain ⟨-, hc⟩ := Classical.choose_spec hw
      have h0 := fwd_injective _ hc
      have : Classical.choose hw = (cfg i).1 :=
        triAxial_injective a b (sub_eq_zero.1 h0)
      rw [this] at h
      exact (triGraph a b).loopless.irrefl _ h
    · exact (triGraph a b).loopless.irrefl _ h

end views

/-! ## F3. The program, and one round of it -/

/-- The internal states: `none` before the first round; afterwards the role (`true`: the upper
robot), the vertical and the horizontal direction. -/
abbrev PS := Option (Bool × Bool × Bool)

/-- The nine states, numbered. -/
noncomputable def code : PS ≃ Fin 9 := Fintype.equivFinOfCardEq (by simp)

/-- The global direction of the partner. -/
def gOf (upper : Bool) : ℤ × ℤ := if upper then (0, -1) else (0, 1)

/-- The displacement from the robot to the upper robot. -/
def offOf (upper : Bool) : ℤ × ℤ := if upper then 0 else (0, 1)

open Classical in
/-- **The Compute phase**, in the robot's local names.  In the first round the robot is the
upper one iff the node opposite its partner is seen.  Afterwards it recovers its frame from
its partner's name (`frameFor`), reads the queried nodes, and follows the plan. -/
noncomputable def logic (s : PS) (v : HopView (ℤ × ℤ) (Fin 1)) : PS × RobotAct (ℤ × ℤ) :=
  match s with
  | none => (some (decide (-partnerDir v ∈ v.visible), true, true), .stay)
  | some (upper, up, right) =>
    let f := frameFor (gOf upper) (partnerDir v)
    let r := plan up right (fun q => decide (f.fwd (q + offOf upper) ∈ v.visible))
    (some (upper, r.2.1, r.2.2), .step (f.fwd r.1))

/-- **The program of the two robots**: on `(0,0)` and `(0,1)`, one colour, nine states.  It
does not read the sides of the grid. -/
noncomputable def pairProgram : TriRobotProgram 1 9 where
  robots := 2
  initPos _ _ _ hb i := (⟨0, by omega⟩, ⟨i.val, by have := i.isLt; omega⟩)
  init := code none
  initLight := 0
  compute _ _ s v := (code (logic (code.symm s) v).1, 0, (logic (code.symm s) v).2)
  stopped _ := False
  staysWhenStopped _ _ _ _ h := h.elim

/-- **The algorithm**: one colour, nine states, two robots. -/
noncomputable def pairAlg : TriRobotAlgorithm := ⟨1, 9, pairProgram⟩

/-- The role of a robot: robot `1` is the upper one. -/
def upperOf (i : Fin 2) : Bool := decide (i.val = 1)

/-- **The configuration encodes the abstract state**: robot `i` on `(x, y + i)`, with its role
and the mode. -/
def Corr {a b : ℕ} (cfg : Fin 2 → ((Fin a × Fin b) × Fin 1) × Fin 9) (G : GS) : Prop :=
  ∀ i : Fin 2, triAxial (cfg i).1.1 = (G.x, G.y + i.val) ∧
    (cfg i).2 = code (some (upperOf i, G.up, G.right))

theorem diff_other {a b : ℕ} (cfg : Fin 2 → ((Fin a × Fin b) × Fin 1) × Fin 9) (x y : ℤ)
    (hax : ∀ j : Fin 2, triAxial (cfg j).1.1 = (x, y + j.val)) (i : Fin 2) :
    triAxial (cfg (other i)).1.1 - triAxial (cfg i).1.1 = gOf (upperOf i) := by
  rw [hax, hax]
  fin_cases i <;> simp [other, gOf, upperOf]

theorem adj_other {a b : ℕ} (cfg : Fin 2 → ((Fin a × Fin b) × Fin 1) × Fin 9) (x y : ℤ)
    (hax : ∀ j : Fin 2, triAxial (cfg j).1.1 = (x, y + j.val)) (i : Fin 2) :
    (triGraph a b).Adj (cfg i).1.1 (cfg (other i)).1.1 := by
  show hexNorm (triAxial (cfg (other i)).1.1 - triAxial (cfg i).1.1) = 1
  rw [diff_other cfg x y hax i]
  fin_cases i <;> decide

theorem gOf_unit (u : Bool) : hexNorm (gOf u) = 1 := by cases u <;> decide

/-- The queried nodes are next to the upper or to the lower robot. -/
theorem queries_near (q : ℤ × ℤ) (hq : q ∈ queries) :
    hexNorm q = 1 ∨ hexNorm (q + (0, 1)) = 1 := by
  simp only [queries, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

local notation "TSys" w => Assemble.GraphRobots.triSystem (TriRobotInstance.a w)
  (TriRobotInstance.b w) 2 (Fin 1) pairProgram.robots
local notation "TAlg" w => pairProgram.toAlgorithm (TriRobotInstance.a w) (TriRobotInstance.b w) 2

open Classical in
/-- The Compute phase after the first round, once the frame and the queries are known. -/
theorem logic_some (upper up right : Bool) (v : HopView (ℤ × ℤ) (Fin 1)) (f : TriFrame)
    (hf : frameFor (gOf upper) (partnerDir v) = f) (E : ℤ × ℤ → Bool)
    (hE : ∀ q ∈ queries, decide (f.fwd (q + offOf upper) ∈ v.visible) = E q) :
    logic (some (upper, up, right)) v =
      (some (upper, (plan up right E).2.1, (plan up right E).2.2), .step (f.fwd (plan up right E).1)) := by
  unfold logic
  simp only
  rw [hf, plan_congr up right _ E hE]

open Classical in
/-- **One round of the program is one step of the abstract run**, whatever rotations the
adversary chooses. -/
theorem step_corr (w : TriRobotInstance) (adv : Fin 2 → TriFrame)
    (hor : ∀ i, (adv i).mirror = false) (cfg : Fin 2 → ((Fin w.a × Fin w.b) × Fin 1) × Fin 9)
    (G : GS)
    (hv : Valid w.a w.b G) (hc : Corr cfg G) :
    Corr (step (TSys w) (TAlg w) Set.univ adv cfg) (nextG w.a w.b G) := by
  have hax : ∀ j : Fin 2, triAxial (cfg j).1.1 = (G.x, G.y + j.val) := fun j => (hc j).1
  intro i
  set v : HopView (ℤ × ℤ) (Fin 1) := triView w.a w.b 2 adv (fun j => (cfg j).1) i with hv'
  have hlook : (TSys w).look adv (fun j => (cfg j).1) i = v := rfl
  have hadj := adj_other cfg G.x G.y hax i
  have hdiff := diff_other cfg G.x G.y hax i
  have hi01 : (i.val : ℤ) = 0 ∨ (i.val : ℤ) = 1 := by have := i.isLt; omega
  -- the partner's name, and the frame
  have hpd : partnerDir v = (adv i).fwd (gOf (upperOf i)) := by
    rw [hv', partnerDir_eq (φ := 2) adv (fun j => (cfg j).1) (by norm_num) i hadj]
    exact congrArg _ hdiff
  have hf : frameFor (gOf (upperOf i)) (partnerDir v) = adv i := by
    apply rot_unique _ _ (frameFor_oriented _ _) (hor i) (gOf (upperOf i)) (gOf_unit _)
    rw [frameFor_fwd _ _ (gOf_unit _) (by rw [hpd, TriFrame.hexNorm_fwd]; exact gOf_unit _), hpd]
  -- the queries
  have hE : ∀ q ∈ queries, decide ((adv i).fwd (q + offOf (upperOf i)) ∈ v.visible) =
      decide (Ex w.a w.b (G.x + q.1) (G.y + 1 + q.2)) := by
    intro q hq
    have hpos : triAxial (cfg i).1.1 + (q + offOf (upperOf i)) = (G.x + q.1, G.y + 1 + q.2) := by
      rw [hax]
      fin_cases i <;> ext <;> simp [upperOf, offOf]
      all_goals ring
    have hnear : hexNorm (q + offOf (upperOf i)) = 1 ∨
        hexNorm (triAxial (cfg i).1.1 + (q + offOf (upperOf i)) - triAxial (cfg (other i)).1.1)
          = 1 := by
      have e : triAxial (cfg i).1.1 + (q + offOf (upperOf i)) - triAxial (cfg (other i)).1.1 =
          q + offOf (upperOf i) - gOf (upperOf i) := by rw [← hdiff]; abel
      rw [e]
      have h := queries_near q hq
      cases upperOf i
      · have e2 : q + offOf false - gOf false = q := by ext <;> simp [offOf, gOf]
        have e1 : q + offOf false = q + (0, 1) := by simp [offOf]
        rw [e2, e1]; exact h.symm
      · have e2 : q + offOf true - gOf true = q + (0, 1) := by ext <;> simp [offOf, gOf]
        have e1 : q + offOf true = q := by simp [offOf]
        rw [e2, e1]; exact h
    rw [decide_eq_decide, hv', visible_query (φ := 2) adv (fun j => (cfg j).1) (le_refl 2) i hadj _ hnear,
      hpos]
    exact exists_node_iff _ _ _ _
  -- the output of Compute
  have hout : (TAlg w).compute (cfg i).2 ((TSys w).look adv (fun j => (cfg j).1) i) =
      (code (some (upperOf i, (nextG w.a w.b G).up, (nextG w.a w.b G).right)), (0 : Fin 1),
        .step ((adv i).fwd (plan G.up G.right
          (fun q => decide (Ex w.a w.b (G.x + q.1) (G.y + 1 + q.2)))).1)) := by
    rw [hlook, (hc i).2]
    show (code (logic (code.symm (code _)) v).1, (0 : Fin 1), (logic (code.symm (code _)) v).2) = _
    rw [Equiv.symm_apply_apply, logic_some _ _ _ v (adv i) hf _ hE]
    rfl
  constructor
  · -- the position
    have hpos := step_active_position (TSys w) (TAlg w) Set.univ adv cfg (Set.mem_univ i)
    rw [hpos, hout]
    set m := (plan G.up G.right (fun q => decide (Ex w.a w.b (G.x + q.1) (G.y + 1 + q.2)))).1
      with hm
    have hnx : (nextG w.a w.b G).x = G.x + m.1 := rfl
    have hny : (nextG w.a w.b G).y = G.y + m.2 := rfl
    rcases plan_move G.up G.right (fun q => decide (Ex w.a w.b (G.x + q.1) (G.y + 1 + q.2)))
      with h0 | h1
    · rw [← hm] at h0
      rw [h0]
      have := move_zero (φ := 2) adv (fun j => (cfg j).1) i
      refine (congrArg triAxial this).trans ?_
      rw [hax, hnx, hny, h0]
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero]
    · rw [← hm] at h1
      have hval := valid_next w.hb hv
      simp only [Valid, Ex, hnx, hny] at hval
      obtain ⟨T, hT⟩ := (exists_node_iff w.a w.b (G.x + m.1) (G.y + m.2 + i.val)).2 (by
        unfold Ex; rcases hi01 with h | h <;> rw [h] <;> omega)
      have hTm : triAxial T - triAxial (cfg i).1.1 = m := by
        rw [hT, hax]; ext <;> simp
      have hadjT : (triGraph w.a w.b).Adj (cfg i).1.1 T := by
        show hexNorm (triAxial T - triAxial (cfg i).1.1) = 1
        rw [hTm]; exact h1
      have := move_target (φ := 2) adv (fun j => (cfg j).1) i ((adv i).fwd m) T hadjT
        (by rw [hTm])
      refine (congrArg triAxial this).trans ?_
      rw [hT, hnx, hny]
  · -- the state
    have hs := step_active (TSys w) (TAlg w) Set.univ adv cfg (Set.mem_univ i)
    rw [hs, hout]

open Classical in
/-- **The first round**: the robots take their roles and do not move. -/
theorem round0_corr (w : TriRobotInstance) (adv : Fin 2 → TriFrame) :
    Corr (step (TSys w) (TAlg w) Set.univ adv (startDesignated pairProgram w 2))
      (G0 w.b) := by
  set cfg : Fin 2 → ((Fin w.a × Fin w.b) × Fin 1) × Fin 9 :=
    startDesignated pairProgram w 2 with hcfg
  have hax : ∀ j : Fin 2, triAxial (cfg j).1.1 = ((0 : ℤ), (0 : ℤ) + (j.val : ℤ)) := by
    intro j
    show triAxial ((⟨0, _⟩, ⟨j.val, _⟩) : Fin w.a × Fin w.b) = _
    simp [triAxial]
  have hst : ∀ j : Fin 2, (cfg j).2 = code none := fun _ => rfl
  intro i
  set v : HopView (ℤ × ℤ) (Fin 1) := triView w.a w.b 2 adv (fun j => (cfg j).1) i with hv'
  have hlook : (TSys w).look adv (fun j => (cfg j).1) i = v := rfl
  have hadj := adj_other cfg 0 0 hax i
  have hdiff := diff_other cfg 0 0 hax i
  have hpd : partnerDir v = (adv i).fwd (gOf (upperOf i)) := by
    rw [hv', partnerDir_eq (φ := 2) adv (fun j => (cfg j).1) (by norm_num) i hadj]
    exact congrArg _ hdiff
  have hrole : decide (-partnerDir v ∈ v.visible) = upperOf i := by
    rw [hpd, ← fwd_neg, hv', visible_query (φ := 2) adv (fun j => (cfg j).1) (le_refl 2) i hadj _
      (Or.inl (by rw [hexNorm_neg]; exact gOf_unit _)), hax,
      exists_node_iff]
    have hb := w.hb
    have ha := w.ha
    fin_cases i <;> simp [upperOf, gOf, Ex]
    all_goals omega
  have hout : (TAlg w).compute (cfg i).2 ((TSys w).look adv (fun j => (cfg j).1) i) =
      (code (some (upperOf i, true, true)), (0 : Fin 1), .stay) := by
    rw [hlook, hst]
    show (code (logic (code.symm (code none)) v).1, 0, (logic (code.symm (code none)) v).2) = _
    rw [Equiv.symm_apply_apply]
    simp only [logic, hrole]
    rfl
  constructor
  · have hpos := step_active_position (TSys w) (TAlg w) Set.univ adv cfg (Set.mem_univ i)
    rw [hpos, hout]
    show triAxial (cfg i).1.1 = _
    rw [hax]
    simp [G0, S]
  · have hs := step_active (TSys w) (TAlg w) Set.univ adv cfg (Set.mem_univ i)
    rw [hs, hout]
    rfl

/-! ## G. The program explores every triangular grid perpetually -/

theorem G0_valid {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) : Valid a b (G0 b) := by
  simp only [Valid, G0, S, Ex, ↓reduceIte]
  omega

/-- **The two robots explore every triangular grid perpetually**, in the variant with common
chirality and `φ = 2`: in every run the environment allows (any rotations, FSYNC, no fault),
every node is visited in infinitely many rounds. -/
theorem pair_solves (w : TriRobotInstance) :
    Assumptions.Model.Topology.Triangular.task
      Models.parts_triangular_fsync_perpetual_chirality_phi2
      pairAlg w := by
  intro e h0 henv hrun
  have hfs : ∀ t, e.sched t = Set.univ := hrun
  have hnf : NoFaults e := henv.2.2.1
  have hor : ∀ t i, (e.adv t i).mirror = false := fun t i => henv.1 t i trivial
  have hstep : ∀ t, e.conf (t + 1) = step (TSys w) (TAlg w) Set.univ (e.adv t) (e.conf t) := by
    intro t; funext i
    have := hnf t i
    rw [RelaxedExecution.FollowsStep, hfs t] at this
    exact this
  have hrun' : ∀ n, Corr (e.conf (n + 1)) ((nextG w.a w.b)^[n] (G0 w.b)) ∧
      Valid w.a w.b ((nextG w.a w.b)^[n] (G0 w.b)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, G0_valid w.ha w.hb⟩
      rw [hstep 0, h0]
      exact round0_corr w (e.adv 0)
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [hstep (n + 1), Function.iterate_succ_apply']
        exact step_corr w (e.adv (n + 1)) (hor (n + 1)) (e.conf (n + 1)) _ ih.2 ih.1
      · rw [Function.iterate_succ_apply']
        exact valid_next w.hb ih.2
  intro d hd v t
  have hempty : d.crashed = ∅ := by
    obtain ⟨hfin, hcard⟩ := hd
    have hc0 : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (by omega)
  have hE : Ex w.a w.b (triAxial v).1 (triAxial v).2 := (exists_node_iff _ _ _ _).1 ⟨v, rfl⟩
  obtain ⟨n0, -, hx, hy⟩ := covers w.hb hE
  have hP : 1 ≤ period w.a w.b := by
    unfold period
    have h1 : 1 ≤ 2 * w.a := by have := w.ha; omega
    have h2 : 1 ≤ w.b - 1 := by have := w.hb; omega
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hn := run_periodic (a := w.a) (b := w.b) (by have := w.ha; omega) w.hb n0 t
  have htn : t ≤ n0 + t * period w.a w.b := by
    have := Nat.le_mul_of_pos_right t hP
    omega
  have hcor := (hrun' (n0 + t * period w.a w.b)).1
  rw [hn] at hcor
  refine ⟨n0 + t * period w.a w.b + 1, by omega, ?_⟩
  rcases hy with hy | hy
  · refine ⟨⟨0, by decide⟩, Or.inl (by simp [hempty]), ?_⟩
    apply triAxial_injective
    have := (hcor ⟨0, by decide⟩).1
    refine this.trans ?_
    ext
    · exact hx
    · simpa using hy
  · refine ⟨⟨1, by decide⟩, Or.inl (by simp [hempty]), ?_⟩
    apply triAxial_injective
    have := (hcor ⟨1, by decide⟩).1
    refine this.trans ?_
    ext
    · exact hx
    · simpa using hy

/-! ## H. The rows (retired 12 Nov 2026)

The two rows of the variant were first proved here with `pairAlg` (one colour, nine internal
states), booked PROVED (WEAKENED).  Since defect queue item 28 the generic luminous engine allows
one state only (the light is the only memory), so `pairAlg` is not an algorithm of the model any
more; the rows are proved by the light-only AV222RL in `TriangularLights.lean`.  `pair_solves`
stays as a fact about the engine's runs. -/

end MobilityMatters.Survey.ExplorationLuminous.TriangularPair
