module

public import MobilityMatters.Survey.ExplorationLuminous.TriangularPair

@[expose] public section

/-!
# Two robots with two colours and no other memory explore every triangular grid (chirality, `φ = 2`)

[Das2025Triangular] §5, algorithm AV222RL, as we reconstruct it (the paper gives the idea only:
the leader shows `L`, the follower `F`, and the distance between them, two hops or one, stands
for the leader's colour `L` or `R` of AV123RL; `search/triangular/AV222.md`).  The light is the
robot's only memory: the program has **one state** and **two colours**.

* **The rule** `ruleRel` is written relative to the partner's direction `u` and distance `d`,
  so it is the same in every rotated frame (`ruleRel_fwd`).
* **The abstract run** `nextL` applies the same rule with global vectors.  The pair is always in
  one column, one or two rows apart.
* Simulated first in the engine model (`search/triangular/av222.py`) on every grid
  `3 ≤ a, b ≤ 16`: every node visited in each period of `2a(b − 1) + (a − 1)` rounds.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularLights

open MobilityMatters.Graphs MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot
open MobilityMatters.Survey.ExplorationLuminous.TriangularPair

/-! ## A. The rule, relative to the partner -/

/-- The colours: `0` is `L` (the leader), `1` is `F` (the follower). -/
abbrev Col := Fin 2

/-- The leader's colour. -/
def cL : Col := 0
/-- The follower's colour. -/
def cF : Col := 1

/-- The rotation by `−60°` (to the right, with the common chirality). -/
abbrev rr (v : ℤ × ℤ) : ℤ × ℤ := triRotInv v
/-- The rotation by `+60°` (to the left). -/
abbrev rl (v : ℤ × ℤ) : ℤ × ℤ := triRot v

/-- **The rule of AV222RL, relative to the partner**: own colour `c`, the partner's colour
`cp`, the distance `d` to the partner, the partner's unit direction `u`, and the existence of
the nodes around (`E z`: the node at the displacement `z` exists).  The answer: the new colour
and the displacement (`0`: stay).

* `L` with an `F` partner: the travel direction is `v = −u` (the leader is in front).  It steps
  on; at the end of the column it turns `F` (distance `2`: the signal), or steps into the column
  on the right of `v` (distance `1`), or turns `F` where there is none (the colours swap).
* `F` with an `L` partner (`v = u`): at distance `2` it steps blindly; at distance `1` it steps
  on, or follows the leader into the column on the right, turning `L`, or turns `L` in place.
* Two robots of the same colour, adjacent, one at the end of the column (`front`: its node has
  no neighbour away from the partner): `FF` turns into the column on the left of the travel
  direction (the back robot turns `L`) or the back robot steps back and turns `L`; `LL`
  stretches (the end robot turns `F`, the other steps away). -/
def ruleRel (c cp : Col) (d : ℕ) (u : ℤ × ℤ) (E : ℤ × ℤ → Bool) : Col × (ℤ × ℤ) :=
  if c = cL ∧ cp = cF then
    if E (-u) then (cL, -u)
    else if d = 2 then (cF, 0)
    else if E (rr (-u)) then (cL, rr (-u))
    else if E (rr (rr (-u))) then (cL, rr (rr (-u)))
    else (cF, 0)
  else if c = cF ∧ cp = cL then
    if d = 2 then (cF, u)
    else if E (u + u) then (cF, u)
    else if E (u + rr u) then (cL, rr u)
    else if E (u + rr (rr u)) then (cL, rr (rr u))
    else (cL, 0)
  else if d = 1 then
    if c = cF then
      if E (-u) then
        -- back robot: the front one is the partner, `v = u`
        if E (u + rl u) then (cL, rl u)
        else if E (u + rl (rl u)) then (cL, rl (rl u))
        else (cL, -u)
      else
        -- front robot: `v = −u`
        if E (rl (-u)) then (cF, rl (-u))
        else if E (rl (rl (-u))) then (cF, rl (rl (-u)))
        else (cF, 0)
    else
      if E (-u) then (cL, -u) else (cF, 0)
  else (c, 0)

/-! ### Frames commute with the rule -/

theorem triRot_add (u v : ℤ × ℤ) : triRot (u + v) = triRot u + triRot v := by
  obtain ⟨x, y⟩ := u; obtain ⟨x', y'⟩ := v
  show (-(y + y'), x + x' + (y + y')) = (-y + -y', x + y + (x' + y'))
  congr 1 <;> ring

theorem iterate_triRot_add (n : ℕ) (u v : ℤ × ℤ) :
    triRot^[n] (u + v) = triRot^[n] u + triRot^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, triRot_add]

theorem fwd_add (f : TriFrame) (hf : f.mirror = false) (u v : ℤ × ℤ) :
    f.fwd (u + v) = f.fwd u + f.fwd v := by
  unfold TriFrame.fwd; simp only [hf, Bool.false_eq_true, ↓reduceIte]
  exact iterate_triRot_add _ _ _

theorem fwd_rl (f : TriFrame) (hf : f.mirror = false) (u : ℤ × ℤ) :
    f.fwd (rl u) = rl (f.fwd u) := by
  unfold TriFrame.fwd; simp only [hf, Bool.false_eq_true, ↓reduceIte, rl]
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem fwd_rr (f : TriFrame) (hf : f.mirror = false) (u : ℤ × ℤ) :
    f.fwd (rr u) = rr (f.fwd u) := by
  have h : rl (f.fwd (rr u)) = rl (rr (f.fwd u)) := by
    rw [← fwd_rl f hf]; simp only [rl, rr, TriFrame.triRot_triRotInv]
  have hinj : Function.Injective rl := fun x y hxy => by
    have := congrArg triRotInv hxy; simpa [rl, TriFrame.triRotInv_triRot] using this
  exact hinj h

/-- **The rule is the same in every rotated frame**: read through an oriented frame `f`, the
partner's direction and the nodes are renamed by `f`, and so is the answer. -/
theorem ruleRel_fwd (f : TriFrame) (hf : f.mirror = false) (c cp : Col) (d : ℕ) (u : ℤ × ℤ)
    (E : ℤ × ℤ → Bool) :
    ruleRel c cp d (f.fwd u) (fun z => E (f.bwd z)) =
      ((ruleRel c cp d u E).1, f.fwd (ruleRel c cp d u E).2) := by
  have hn : ∀ z, f.fwd (-z) = -f.fwd z := fwd_neg f
  have ha := fwd_add f hf
  have hl := fwd_rl f hf
  have hr := fwd_rr f hf
  unfold ruleRel
  simp only [← hn, ← ha, ← hl, ← hr, TriFrame.bwd_fwd]
  split_ifs <;> simp [TriFrame.fwd_zero]

/-! ## B. The abstract run -/

/-- The unit direction of a displacement of norm one or two along a line. -/
def unitOf (w : ℤ × ℤ) : ℤ × ℤ := if hexNorm w = 2 then (w.1 / 2, w.2 / 2) else w

/-- **An abstract state**: the axial coordinates and the colours of robots `0` and `1`. -/
structure LS where
  p0 : ℤ × ℤ
  p1 : ℤ × ℤ
  c0 : Col
  c1 : Col
  deriving DecidableEq

/-- The node at `p` exists, as a Boolean. -/
def ExP (a b : ℕ) (p : ℤ × ℤ) : Bool := decide (Ex a b p.1 p.2)

/-- The answer of the robot at `p` with colour `c`, its partner at `q` with colour `cq`. -/
def ans (a b : ℕ) (p q : ℤ × ℤ) (c cq : Col) : Col × (ℤ × ℤ) :=
  ruleRel c cq (hexNorm (q - p)) (unitOf (q - p)) (fun z => ExP a b (p + z))

/-- **One round of the abstract run**: both robots apply the rule with global vectors. -/
def nextL (a b : ℕ) (s : LS) : LS :=
  ⟨s.p0 + (ans a b s.p0 s.p1 s.c0 s.c1).2, s.p1 + (ans a b s.p1 s.p0 s.c1 s.c0).2,
    (ans a b s.p0 s.p1 s.c0 s.c1).1, (ans a b s.p1 s.p0 s.c1 s.c0).1⟩

/-- The two robots exchanged. -/
def swapL (s : LS) : LS := ⟨s.p1, s.p0, s.c1, s.c0⟩

theorem nextL_swap (a b : ℕ) (s : LS) : nextL a b (swapL s) = swapL (nextL a b s) := rfl

theorem iterate_swap (a b n : ℕ) (s : LS) :
    (nextL a b)^[n] (swapL s) = swapL ((nextL a b)^[n] s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, nextL_swap, ih]

/-- The same configuration, up to the names of the robots. -/
def Sim (s t : LS) : Prop := s = t ∨ s = swapL t

theorem Sim.iterate {a b n : ℕ} {s t : LS} (h : Sim s t) :
    Sim ((nextL a b)^[n] s) ((nextL a b)^[n] t) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (iterate_swap a b n t)

theorem Sim.trans {s t u : LS} (h1 : Sim s t) (h2 : Sim t u) : Sim s u := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · left; cases u; rfl

theorem Sim.refl (s : LS) : Sim s s := Or.inl rfl

/-- Unfold one round of the abstract run on a concrete configuration and decide every query by
arithmetic. -/
macro "lsolve" : tactic => `(tactic| (
  simp only [nextL, ans, ruleRel, unitOf, ExP, Ex, cL, cF, rr, rl, triRot, triRotInv, hexNorm,
    decide_eq_true_eq, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.neg_mk, sub_self, add_sub_cancel_left,
    LS.mk.injEq, Prod.mk.injEq] at *
  norm_num at *
  split_ifs at * <;> simp_all <;> omega))

/-! ### One round, case by case

`s = ±1` is the direction of travel along the column (`(0, s)` in axial coordinates). -/

theorem next_travel {a b : ℕ} {x y s : ℤ} {d : ℤ} (hs : s = 1 ∨ s = -1) (hd : d = 1 ∨ d = 2)
    (hn : Ex a b x (y + d * s + s)) :
    nextL a b ⟨(x, y), (x, y + d * s), cF, cL⟩ = ⟨(x, y + s), (x, y + d * s + s), cF, cL⟩ := by
  rcases hs with rfl | rfl <;> rcases hd with rfl | rfl <;> lsolve

/-- The end of column `x` in the direction `s` (`1`: the top, `−1`: the bottom), in axial
coordinates. -/
def endc (b : ℕ) (x s : ℤ) : ℤ := if s = 1 then (b : ℤ) - 1 - x / 2 else -(x / 2)

/-- **The signal**: at distance `2`, the leader at the end turns `F` and waits; the follower
steps. -/
theorem next_signal {a b : ℕ} {x y s : ℤ} (hs : s = 1 ∨ s = -1)
    (hn : ¬ Ex a b x (y + 2 * s + s)) :
    nextL a b ⟨(x, y), (x, y + 2 * s), cF, cL⟩ = ⟨(x, y + s), (x, y + 2 * s), cF, cF⟩ := by
  rcases hs with rfl | rfl <;> lsolve

/-- **A turn at distance `1`**: the leader at the end of the column, a column on the right of
the direction of travel: the pair steps into it, the front robot to its end, both `L`. -/
theorem next_turn1 {a b : ℕ} {x y s : ℤ} (hs : s = 1 ∨ s = -1) (hb : 3 ≤ b)
    (hx : 0 ≤ x ∧ x < a) (hx' : 0 ≤ x + s ∧ x + s < a) (hy : y + s = endc b x s) :
    nextL a b ⟨(x, y), (x, y + s), cF, cL⟩ =
      ⟨(x + s, endc b (x + s) s - s), (x + s, endc b (x + s) s), cL, cL⟩ := by
  rcases hs with rfl | rfl <;> simp only [endc] at * <;> lsolve

/-- **The colours swap**: the leader at the end of the last column (distance `1`). -/
theorem next_swap1 {a b : ℕ} {x y s : ℤ} (hs : s = 1 ∨ s = -1) (hb : 3 ≤ b)
    (hx : 0 ≤ x ∧ x < a) (hx' : ¬ (0 ≤ x + s ∧ x + s < a)) (hy : y + s = endc b x s) :
    nextL a b ⟨(x, y), (x, y + s), cF, cL⟩ = ⟨(x, y), (x, y + s), cL, cF⟩ := by
  rcases hs with rfl | rfl <;> simp only [endc] at * <;> lsolve

set_option maxHeartbeats 2000000 in
/-- **The turn of `FF`**: the front robot at the end of the column, a column on the left of the
direction of travel: the front robot steps to its end, the back robot next to it and turns `L`. -/
theorem next_turnFF {a b : ℕ} {x y s : ℤ} (hs : s = 1 ∨ s = -1) (hb : 3 ≤ b)
    (hx : 0 ≤ x ∧ x < a) (hx' : 0 ≤ x - s ∧ x - s < a) (hy : y + s = endc b x s) :
    nextL a b ⟨(x, y), (x, y + s), cF, cF⟩ =
      ⟨(x - s, endc b (x - s) s - s), (x - s, endc b (x - s) s), cL, cF⟩ := by
  rcases hs with rfl | rfl <;> simp only [endc] at * <;> lsolve

set_option maxHeartbeats 2000000 in
/-- **`FF` turns in place**: no column on the left; the back robot steps back and turns `L`. -/
theorem next_revFF {a b : ℕ} {x y s : ℤ} (hs : s = 1 ∨ s = -1) (hb : 3 ≤ b)
    (hx : 0 ≤ x ∧ x < a) (hx' : ¬ (0 ≤ x - s ∧ x - s < a)) (hy : y + s = endc b x s) :
    nextL a b ⟨(x, y), (x, y + s), cF, cF⟩ = ⟨(x, y - s), (x, y + s), cL, cF⟩ := by
  rcases hs with rfl | rfl <;> simp only [endc] at * <;> lsolve

/-- **`LL` stretches**: the robot at the end turns `F`, the other steps away. -/
theorem next_stretch {a b : ℕ} {x y s : ℤ} (hs : s = 1 ∨ s = -1) (hb : 3 ≤ b)
    (hx : 0 ≤ x ∧ x < a) (hy : y = endc b x (-s)) :
    nextL a b ⟨(x, y), (x, y + s), cL, cL⟩ = ⟨(x, y), (x, y + 2 * s), cF, cL⟩ := by
  rcases hs with rfl | rfl <;> simp only [endc] at * <;> lsolve

/-! ### Passes along a column -/

theorem iter_travel {a b : ℕ} {x y z s d : ℤ} (hs : s = 1 ∨ s = -1) (hd : d = 1 ∨ d = 2)
    (hz : z = y + d * s) (k : ℕ) (hk : ∀ j : ℕ, j < k → Ex a b x (z + j * s + s)) :
    (nextL a b)^[k] ⟨(x, y), (x, z), cF, cL⟩ = ⟨(x, y + k * s), (x, z + k * s), cF, cL⟩ := by
  subst hz
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj => hk j (by omega))]
    have := next_travel (a := a) (b := b) (x := x) (y := y + k * s) hs hd
      (by have h := hk k (by omega); convert h using 2; ring)
    convert this using 3 <;> push_cast <;> ring

/-- The start of a visit at distance `1`: `F` at the end of column `x` behind, `L` next to it. -/
def st1 (b : ℕ) (x s : ℤ) : LS := ⟨(x, endc b x (-s)), (x, endc b x (-s) + s), cF, cL⟩
/-- The start of a visit by stretching: `LL` at the end behind. -/
def stLL (b : ℕ) (x s : ℤ) : LS := ⟨(x, endc b x (-s)), (x, endc b x (-s) + s), cL, cL⟩
/-- The start of a visit at distance `2` (after `FF` turned in place). -/
def st2 (b : ℕ) (x s : ℤ) : LS := ⟨(x, endc b x (-s)), (x, endc b x (-s) + 2 * s), cF, cL⟩
/-- `FF` at the end ahead. -/
def ffEnd (b : ℕ) (x s : ℤ) : LS := ⟨(x, endc b x s - s), (x, endc b x s), cF, cF⟩
/-- `F` then `L` at the end ahead (distance `1`). -/
def e1End (b : ℕ) (x s : ℤ) : LS := ⟨(x, endc b x s - s), (x, endc b x s), cF, cL⟩

theorem pass1 {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a) :
    (nextL a b)^[b - 2] (st1 b x s) = e1End b x s := by
  have hb2 : ((b - 2 : ℕ) : ℤ) = (b : ℤ) - 2 := by push_cast [Nat.cast_sub (by omega : 2 ≤ b)]; ring
  rw [st1, iter_travel (x := x) (y := endc b x (-s)) (z := endc b x (-s) + s) (s := s) (d := 1)
    hs (Or.inl rfl) (by ring) (b - 2) (fun j hj => by
      have : (j : ℤ) < (b : ℤ) - 2 := by omega
      unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega)]
  unfold e1End endc; rw [hb2]
  rcases hs with rfl | rfl <;> simp only [LS.mk.injEq, Prod.mk.injEq] <;> norm_num <;> omega

theorem pass2 {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a) :
    (nextL a b)^[b - 2] (st2 b x s) = ffEnd b x s := by
  have hb3 : ((b - 3 : ℕ) : ℤ) = (b : ℤ) - 3 := by push_cast [Nat.cast_sub (by omega : 3 ≤ b)]; ring
  have hk : b - 2 = (b - 3) + 1 := by omega
  rw [hk, Function.iterate_succ_apply', st2, iter_travel (x := x) (y := endc b x (-s))
    (z := endc b x (-s) + 2 * s) (s := s) (d := 2) hs (Or.inr rfl) (by ring) (b - 3) (fun j hj => by
      have : (j : ℤ) < (b : ℤ) - 3 := by omega
      unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega)]
  have hsig := next_signal (a := a) (b := b) (x := x) (y := endc b x (-s) + ((b - 3 : ℕ) : ℤ) * s)
    hs (by unfold Ex endc; rw [hb3]; rcases hs with rfl | rfl <;> norm_num <;> omega)
  have e1 : endc b x (-s) + 2 * s + ((b - 3 : ℕ) : ℤ) * s =
      endc b x (-s) + ((b - 3 : ℕ) : ℤ) * s + 2 * s := by ring
  rw [e1, hsig]
  unfold ffEnd endc; rw [hb3]
  rcases hs with rfl | rfl <;> simp only [LS.mk.injEq, Prod.mk.injEq] <;> norm_num <;> omega

theorem passLL {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a) :
    (nextL a b)^[b - 1] (stLL b x s) = ffEnd b x s := by
  have hk : b - 1 = (b - 2) + 1 := by omega
  rw [hk, Function.iterate_succ_apply, stLL, next_stretch hs hb hx rfl]
  exact pass2 hb hs hx

/-! ### From one visit to the next -/

/-- `B` is reached from `A` in `n` rounds, up to the names of the robots. -/
def Reach (a b n : ℕ) (A B : LS) : Prop := Sim ((nextL a b)^[n] A) B

theorem Reach.trans {a b n m : ℕ} {A B C : LS} (h1 : Reach a b n A B) (h2 : Reach a b m B C) :
    Reach a b (n + m) A C := by
  unfold Reach at *
  rw [add_comm, Function.iterate_add_apply]
  exact (Sim.iterate h1).trans h2

theorem Reach.of_eq {a b n : ℕ} {A B : LS} (h : (nextL a b)^[n] A = B) : Reach a b n A B :=
  Or.inl h

theorem Reach.of_swap {a b n : ℕ} {A B : LS} (h : (nextL a b)^[n] A = swapL B) : Reach a b n A B :=
  Or.inr h

theorem neg_neg_endc (b : ℕ) (x s : ℤ) : endc b x (-(-s)) = endc b x s := by rw [neg_neg]

theorem tr_turn1 {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a)
    (hx' : 0 ≤ x + s ∧ x + s < a) : Reach a b 1 (e1End b x s) (stLL b (x + s) (-s)) := by
  apply Reach.of_swap
  have h := next_turn1 (a := a) (y := endc b x s - s) hs hb hx hx' (by ring)
  rw [sub_add_cancel] at h
  rw [Function.iterate_one, e1End, h]
  unfold stLL swapL
  congr 1 <;> ext <;> simp only [neg_neg] <;> ring

theorem tr_swap1 {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a)
    (hx' : ¬ (0 ≤ x + s ∧ x + s < a)) : Reach a b 1 (e1End b x s) (st1 b x (-s)) := by
  apply Reach.of_swap
  have h := next_swap1 (a := a) (y := endc b x s - s) hs hb hx hx' (by ring)
  rw [sub_add_cancel] at h
  rw [Function.iterate_one, e1End, h]
  unfold st1 swapL
  congr 1 <;> ext <;> simp only [neg_neg] <;> ring

theorem tr_turnFF {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a)
    (hx' : 0 ≤ x - s ∧ x - s < a) : Reach a b 1 (ffEnd b x s) (st1 b (x - s) (-s)) := by
  apply Reach.of_swap
  have h := next_turnFF (a := a) (y := endc b x s - s) hs hb hx hx' (by ring)
  rw [sub_add_cancel] at h
  rw [Function.iterate_one, ffEnd, h]
  unfold st1 swapL
  congr 1 <;> ext <;> simp only [neg_neg] <;> ring

theorem tr_revFF {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a)
    (hx' : ¬ (0 ≤ x - s ∧ x - s < a)) : Reach a b 1 (ffEnd b x s) (st2 b x (-s)) := by
  apply Reach.of_swap
  have h := next_revFF (a := a) (y := endc b x s - s) hs hb hx hx' (by ring)
  rw [sub_add_cancel] at h
  rw [Function.iterate_one, ffEnd, h]
  unfold st2 swapL
  congr 1 <;> ext <;> simp only [neg_neg] <;> ring

theorem visit1_next {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a)
    (hx' : 0 ≤ x + s ∧ x + s < a) : Reach a b (b - 1) (st1 b x s) (stLL b (x + s) (-s)) := by
  have h := (Reach.of_eq (pass1 (a := a) hb hs hx)).trans (tr_turn1 hb hs hx hx')
  rwa [show b - 2 + 1 = b - 1 by omega] at h

theorem visit1_last {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a)
    (hx' : ¬ (0 ≤ x + s ∧ x + s < a)) : Reach a b (b - 1) (st1 b x s) (st1 b x (-s)) := by
  have h := (Reach.of_eq (pass1 (a := a) hb hs hx)).trans (tr_swap1 hb hs hx hx')
  rwa [show b - 2 + 1 = b - 1 by omega] at h

theorem visitLL_next {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a)
    (hx' : 0 ≤ x - s ∧ x - s < a) : Reach a b b (stLL b x s) (st1 b (x - s) (-s)) := by
  have h := (Reach.of_eq (passLL (a := a) hb hs hx)).trans (tr_turnFF hb hs hx hx')
  rwa [show b - 1 + 1 = b by omega] at h

theorem visitLL_last {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a)
    (hx' : ¬ (0 ≤ x - s ∧ x - s < a)) : Reach a b b (stLL b x s) (st2 b x (-s)) := by
  have h := (Reach.of_eq (passLL (a := a) hb hs hx)).trans (tr_revFF hb hs hx hx')
  rwa [show b - 1 + 1 = b by omega] at h

theorem visit2_next {a b : ℕ} (hb : 3 ≤ b) {x s : ℤ} (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a)
    (hx' : 0 ≤ x - s ∧ x - s < a) : Reach a b (b - 1) (st2 b x s) (st1 b (x - s) (-s)) := by
  have h := (Reach.of_eq (pass2 (a := a) hb hs hx)).trans (tr_turnFF hb hs hx hx')
  rwa [show b - 2 + 1 = b - 1 by omega] at h

/-! ### The two sweeps -/

/-- The visit to column `x` on the way right: up at distance `1` in the odd columns, down after
a stretch in the even ones. -/
def VR (b : ℕ) (x : ℕ) : LS := if x % 2 = 1 then st1 b x 1 else stLL b x (-1)

/-- The visit to column `x` on the way left. -/
def VL (b : ℕ) (x : ℕ) : LS := if x % 2 = 1 then st1 b x (-1) else stLL b x 1

/-- The length of a visit: `b − 1` rounds at distance `1`, `b` after a stretch. -/
def vlen (b x : ℕ) : ℕ := if x % 2 = 1 then b - 1 else b

/-- The rounds from the visit to column `1` to the visit to column `x + 1`, on the way right. -/
def TR (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => TR b n + vlen b (n + 1)

theorem sweep_right {a b : ℕ} (hb : 3 ≤ b) (x : ℕ) (hx : x + 1 < a) :
    Reach a b (TR b x) (VR b 1) (VR b (x + 1)) := by
  induction x with
  | zero => exact Or.inl rfl
  | succ n ih =>
    refine (ih (by omega)).trans ?_
    unfold VR vlen
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h
    · have h2 : (n + 1 + 1) % 2 = 1 := by omega
      simp only [h, h2, zero_ne_one, ↓reduceIte]
      have := visitLL_next (a := a) hb (x := ((n + 1 : ℕ) : ℤ)) (s := -1) (Or.inr rfl)
        (by omega) (by omega)
      simpa [show ((n + 1 : ℕ) : ℤ) - -1 = ((n + 1 + 1 : ℕ) : ℤ) by push_cast; ring] using this
    · have h2 : (n + 1 + 1) % 2 = 0 := by omega
      simp only [h, h2, one_ne_zero, ↓reduceIte]
      have := visit1_next (a := a) hb (x := ((n + 1 : ℕ) : ℤ)) (s := 1) (Or.inl rfl)
        (by omega) (by omega)
      simpa [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 1 + 1 : ℕ) : ℤ) by push_cast; ring] using this

/-- The rounds from the visit to column `x + 1` to the visit to column `0`, on the way left. -/
def TL (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => vlen b (n + 1) + TL b n

theorem sweep_left {a b : ℕ} (hb : 3 ≤ b) (x : ℕ) (hx : x < a) :
    Reach a b (TL b x) (VL b x) (VL b 0) := by
  induction x with
  | zero => exact Or.inl rfl
  | succ n ih =>
    refine Reach.trans ?_ (ih (by omega))
    unfold VL vlen
    rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h
    · have h2 : n % 2 = 1 := by omega
      simp only [h, h2, zero_ne_one, ↓reduceIte]
      have := visitLL_next (a := a) hb (x := ((n + 1 : ℕ) : ℤ)) (s := 1) (Or.inl rfl)
        (by omega) (by omega)
      simpa using this
    · have h2 : n % 2 = 0 := by omega
      simp only [h, h2, one_ne_zero, ↓reduceIte]
      have := visit1_next (a := a) hb (x := ((n + 1 : ℕ) : ℤ)) (s := -1) (Or.inr rfl)
        (by omega) (by omega)
      simpa using this

/-! ### The cycle -/

/-- The start: `LL` on the two lowest nodes of column `0`. -/
def L0 (b : ℕ) : LS := stLL b 0 1

/-- The rounds of the turnaround at the last column and of the way back. -/
def turnLen (a b : ℕ) : ℕ :=
  if (a - 1) % 2 = 1 then (b - 1) + TL b (a - 1) else b + (b - 1) + TL b (a - 2)

/-- **The period** of the run. -/
def per (a b : ℕ) : ℕ := b + (b - 1) + TR b (a - 2) + turnLen a b

/-- The first visit to column `1`, after column `0` up and down. -/
theorem start_to_one {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Reach a b (b + (b - 1)) (L0 b) (VR b 1) := by
  have h1 := visitLL_last (a := a) hb (x := 0) (s := 1) (Or.inl rfl) (by omega) (by omega)
  have h2 := visit2_next (a := a) hb (x := 0) (s := -1) (Or.inr rfl) (by omega) (by omega)
  have := h1.trans h2
  simpa [L0, VR] using this

/-- **The run is periodic**: after `per a b` rounds the start comes back, up to the names. -/
theorem cycle {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) : Reach a b (per a b) (L0 b) (L0 b) := by
  have hR := sweep_right (a := a) hb (a - 2) (by omega)
  rw [show a - 2 + 1 = a - 1 by omega] at hR
  have h01 := (start_to_one ha hb).trans hR
  unfold per turnLen
  rcases Nat.mod_two_eq_zero_or_one (a - 1) with h | h
  · simp only [h, zero_ne_one, ↓reduceIte]
    have hv : VR b (a - 1) = stLL b ((a - 1 : ℕ) : ℤ) (-1) := by simp [VR, h]
    rw [hv] at h01
    have h3 := visitLL_last (a := a) hb (x := ((a - 1 : ℕ) : ℤ)) (s := -1) (Or.inr rfl)
      (by omega) (by omega)
    have h4 := visit2_next (a := a) hb (x := ((a - 1 : ℕ) : ℤ)) (s := 1) (Or.inl rfl)
      (by omega) (by omega)
    rw [neg_neg] at h3
    have hL := sweep_left (a := a) hb (a - 2) (by omega)
    have hv2 : VL b (a - 2) = st1 b (((a - 1 : ℕ) : ℤ) - 1) (-1) := by
      simp only [VL, show (a - 2) % 2 = 1 by omega, ↓reduceIte]
      congr 1; push_cast [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_sub (by omega : 1 ≤ a)]; ring
    rw [hv2] at hL
    have := ((h01.trans h3).trans h4).trans hL
    simpa [L0, VL, add_assoc] using this
  · simp only [h, ↓reduceIte]
    have hv : VR b (a - 1) = st1 b ((a - 1 : ℕ) : ℤ) 1 := by simp [VR, h]
    rw [hv] at h01
    have h3 := visit1_last (a := a) hb (x := ((a - 1 : ℕ) : ℤ)) (s := 1) (Or.inl rfl)
      (by omega) (by omega)
    have hL := sweep_left (a := a) hb (a - 1) (by omega)
    have hv2 : VL b (a - 1) = st1 b ((a - 1 : ℕ) : ℤ) (-1) := by simp [VL, h]
    rw [hv2] at hL
    have := (h01.trans h3).trans hL
    simpa [L0, VL, add_assoc] using this

/-! ### Every node is visited in every period -/

/-- Some robot stands on `p`. -/
def Occ (s : LS) (p : ℤ × ℤ) : Prop := s.p0 = p ∨ s.p1 = p

theorem Sim.occ {s t : LS} {p : ℤ × ℤ} (h : Sim s t) (ht : Occ t p) : Occ s p := by
  rcases h with rfl | rfl
  · exact ht
  · exact ht.symm

/-- A node of column `x`, counted from the end behind (`m` steps in the direction `s`). -/
theorem col_index {a b : ℕ} {x Y s : ℤ} (hs : s = 1 ∨ s = -1) (hE : Ex a b x Y) :
    ∃ m : ℕ, m ≤ b - 1 ∧ Y = endc b x (-s) + m * s := by
  unfold Ex at hE
  rcases hs with rfl | rfl
  · refine ⟨(Y + x / 2).toNat, by omega, ?_⟩
    simp only [endc]; norm_num; omega
  · refine ⟨(b - 1 - x / 2 - Y).toNat, by omega, ?_⟩
    simp only [endc]; norm_num; omega

theorem cover_st1 {a b : ℕ} (hb : 3 ≤ b) {x Y s : ℤ} (hs : s = 1 ∨ s = -1)
    (hx : 0 ≤ x ∧ x < a) (hE : Ex a b x Y) : ∃ j, Occ ((nextL a b)^[j] (st1 b x s)) (x, Y) := by
  obtain ⟨m, hm, rfl⟩ := col_index hs hE
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact ⟨0, Or.inl (by simp [st1])⟩
  · refine ⟨m - 1, Or.inr ?_⟩
    rw [st1, iter_travel (x := x) (y := endc b x (-s)) (z := endc b x (-s) + s) (s := s) (d := 1)
      hs (Or.inl rfl) (by ring) (m - 1) (fun j hj => by
        have : (j : ℤ) < (b : ℤ) - 2 := by omega
        unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega)]
    simp only [Prod.mk.injEq, true_and]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring

theorem cover_stLL {a b : ℕ} (hb : 3 ≤ b) {x Y s : ℤ} (hs : s = 1 ∨ s = -1)
    (hx : 0 ≤ x ∧ x < a) (hE : Ex a b x Y) : ∃ j, Occ ((nextL a b)^[j] (stLL b x s)) (x, Y) := by
  obtain ⟨m, hm, rfl⟩ := col_index hs hE
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
  · exact ⟨0, Or.inl (by simp [stLL])⟩
  · exact ⟨0, Or.inr (by simp [stLL])⟩
  · refine ⟨(m - 2) + 1, Or.inr ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_one, stLL, next_stretch hs hb hx rfl,
      iter_travel (x := x) (y := endc b x (-s)) (z := endc b x (-s) + 2 * s) (s := s) (d := 2)
      hs (Or.inr rfl) (by ring) (m - 2) (fun j hj => by
        have : (j : ℤ) < (b : ℤ) - 3 := by omega
        unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega)]
    simp only [Prod.mk.injEq, true_and]
    push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; ring

/-- **Every node is visited**, starting from the start. -/
theorem cover {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {X Y : ℤ} (hE : Ex a b X Y) :
    ∃ n, Occ ((nextL a b)^[n] (L0 b)) (X, Y) := by
  have hX : 0 ≤ X ∧ X < a := ⟨hE.1, hE.2.1⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, X = k := ⟨X.toNat, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact cover_stLL hb (Or.inl rfl) hX hE
  · have hR := sweep_right (a := a) hb (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hR
    have hV := (start_to_one ha hb).trans hR
    obtain ⟨j, hj⟩ : ∃ j, Occ ((nextL a b)^[j] (VR b k)) ((k : ℤ), Y) := by
      unfold VR; split_ifs
      · exact cover_st1 hb (Or.inl rfl) hX hE
      · exact cover_stLL hb (Or.inr rfl) hX hE
    refine ⟨j + (b + (b - 1) + TR b (k - 1)), ?_⟩
    rw [Function.iterate_add_apply]
    exact (Sim.iterate hV).occ hj

theorem iterate_period {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (n k : ℕ) :
    Sim ((nextL a b)^[n + k * per a b] (L0 b)) ((nextL a b)^[n] (L0 b)) := by
  induction k with
  | zero => simpa using Sim.refl _
  | succ k ih =>
    have e : n + (k + 1) * per a b = (n + k * per a b) + per a b := by ring
    rw [e, Function.iterate_add_apply]
    exact (Sim.iterate (cycle ha hb)).trans ih

/-! ### The shapes of the run -/

/-- **The shapes a state of the run takes** (before the names of the robots): a travelling
pair (`F` behind, `L` ahead, distance `d`), `FF` with the front robot at the end, `LL` with one
robot at the end behind. -/
inductive Form (a b : ℕ) : LS → Prop
  | travel (x y s d : ℤ) (hs : s = 1 ∨ s = -1) (hd : d = 1 ∨ d = 2) (hx : 0 ≤ x ∧ x < a)
      (h0 : Ex a b x y) (h1 : Ex a b x (y + d * s)) : Form a b ⟨(x, y), (x, y + d * s), cF, cL⟩
  | ff (x y s : ℤ) (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a) (hy : y + s = endc b x s) :
      Form a b ⟨(x, y), (x, y + s), cF, cF⟩
  | ll (x y s : ℤ) (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x ∧ x < a) (hy : y = endc b x (-s)) :
      Form a b ⟨(x, y), (x, y + s), cL, cL⟩

/-- A state of the run: a shape, up to the names of the robots. -/
def Inv (a b : ℕ) (s : LS) : Prop := ∃ t, Sim s t ∧ Form a b t

theorem Inv.of_swap {a b : ℕ} {s t : LS} (h : s = swapL t) (ht : Form a b t) : Inv a b s :=
  ⟨t, Or.inr h, ht⟩

theorem Inv.of_eq {a b : ℕ} {s t : LS} (h : s = t) (ht : Form a b t) : Inv a b s :=
  ⟨t, Or.inl h, ht⟩

theorem form_next_travel {a b : ℕ} (hb : 3 ≤ b) (x y s d : ℤ) (hs : s = 1 ∨ s = -1)
    (hd : d = 1 ∨ d = 2) (hx : 0 ≤ x ∧ x < a) (h0 : Ex a b x y) (h1 : Ex a b x (y + d * s))
    (hn : Ex a b x (y + d * s + s)) : Inv a b (nextL a b ⟨(x, y), (x, y + d * s), cF, cL⟩) := by
  rw [next_travel hs hd hn]
  refine Inv.of_eq ?_ (Form.travel x (y + s) s d hs hd hx (by
    unfold Ex at *; rcases hs with rfl | rfl <;> rcases hd with rfl | rfl <;> omega)
    (by convert hn using 1; ring))
  congr 2; ring

theorem form_next_end1 {a b : ℕ} (hb : 3 ≤ b) (x y s : ℤ) (hs : s = 1 ∨ s = -1)
    (hx : 0 ≤ x ∧ x < a) (h0 : Ex a b x y) (h1 : Ex a b x (y + s)) (hy : y + s = endc b x s) :
    Inv a b (nextL a b ⟨(x, y), (x, y + s), cF, cL⟩) := by
  by_cases hc : 0 ≤ x + s ∧ x + s < a
  · rw [next_turn1 hs hb hx hc hy]
    refine Inv.of_swap ?_ (Form.ll (x + s) (endc b (x + s) s) (-s)
      (by rcases hs with rfl | rfl <;> simp) hc (by rw [neg_neg]))
    simp only [swapL, LS.mk.injEq, Prod.mk.injEq, true_and, and_true]; ring
  · rw [next_swap1 hs hb hx hc hy]
    refine Inv.of_swap ?_ (Form.travel x (y + s) (-s) 1
      (by rcases hs with rfl | rfl <;> simp) (Or.inl rfl) hx h1 (by convert h0 using 1; ring))
    simp only [swapL, LS.mk.injEq, Prod.mk.injEq, true_and, and_true]; ring

theorem form_next {a b : ℕ} (hb : 3 ≤ b) {t : LS} (h : Form a b t) : Inv a b (nextL a b t) := by
  cases h with
  | travel x y s d hs hd hx h0 h1 =>
    by_cases hn : Ex a b x (y + d * s + s)
    · exact form_next_travel hb x y s d hs hd hx h0 h1 hn
    · have hend : y + d * s = endc b x s := by
        unfold Ex endc at *; rcases hs with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num <;>
          omega
      rcases hd with rfl | rfl
      · have e : y + 1 * s = y + s := by ring
        rw [e] at h1 hend ⊢
        exact form_next_end1 hb x y s hs hx h0 h1 hend
      · rw [next_signal hs hn]
        refine Inv.of_eq ?_ (Form.ff x (y + s) s hs hx (by rw [← hend]; ring))
        congr 2; ring
  | ff x y s hs hx hy =>
    by_cases hc : 0 ≤ x - s ∧ x - s < a
    · rw [next_turnFF hs hb hx hc hy]
      refine Inv.of_swap ?_ (Form.travel (x - s) (endc b (x - s) s) (-s) 1
        (by rcases hs with rfl | rfl <;> simp) (Or.inl rfl) hc
        (by unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega)
        (by unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega))
      simp only [swapL, LS.mk.injEq, Prod.mk.injEq, true_and, and_true]; ring
    · rw [next_revFF hs hb hx hc hy]
      refine Inv.of_swap ?_ (Form.travel x (y + s) (-s) 2
        (by rcases hs with rfl | rfl <;> simp) (Or.inr rfl) hx
        (by rw [hy]; unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega)
        (by
          have e : y + s + 2 * -s = endc b x s - 2 * s := by rw [← hy]; ring
          rw [e]; unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega))
      simp only [swapL, LS.mk.injEq, Prod.mk.injEq, true_and, and_true]; ring
  | ll x y s hs hx hy =>
    rw [next_stretch hs hb hx hy]
    exact Form.travel x y s 2 hs (Or.inr rfl) hx
      (by rw [hy]; unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega)
      (by rw [hy]; unfold Ex endc; rcases hs with rfl | rfl <;> norm_num <;> omega) |> Inv.of_eq rfl

theorem Inv.next {a b : ℕ} (hb : 3 ≤ b) {s : LS} (h : Inv a b s) : Inv a b (nextL a b s) := by
  obtain ⟨t, hst, ht⟩ := h
  obtain ⟨u, hu, hf⟩ := form_next hb ht
  exact ⟨u, (Sim.iterate (n := 1) hst).trans hu, hf⟩

theorem inv_run {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (n : ℕ) : Inv a b ((nextL a b)^[n] (L0 b)) := by
  induction n with
  | zero =>
    refine Inv.of_eq rfl ?_
    exact Form.ll 0 _ 1 (Or.inl rfl) (by omega) rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next hb

/-! ## D. The program in the engine -/

/-- The colour on a node with one robot: `L` if an `L` is there, else `F`. -/
def colAt (m : Multiset Col) : Col := if cL ∈ m then cL else cF

theorem colAt_single (c : Col) : colAt {c} = c := by
  fin_cases c <;> simp [colAt, cL, cF]

open Classical in
/-- The name of the partner: a nonzero name with a robot. -/
noncomputable def partnerW (v : HopView (ℤ × ℤ) Col) : ℤ × ℤ :=
  if h : ∃ δ : ℤ × ℤ, δ ≠ 0 ∧ v.colours δ ≠ 0 then Classical.choose h else 0

open Classical in
/-- **The Compute phase**: the robot's own colour, its partner's name and colour, and the rule. -/
noncomputable def logicL (v : HopView (ℤ × ℤ) Col) : Col × (ℤ × ℤ) :=
  ruleRel (colAt (v.colours 0)) (colAt (v.colours (partnerW v))) (hexNorm (partnerW v))
    (unitOf (partnerW v)) (fun z => decide (z ∈ v.visible))

/-- **The program**: two robots on `(0, 0)` and `(0, 1)`, two colours, **one state** (the light
is the only memory).  It does not read the sides of the grid. -/
noncomputable def lightProgram : TriRobotProgram 2 1 where
  robots := 2
  initPos _ _ _ hb i := (⟨0, by omega⟩, ⟨i.val, by have := i.isLt; omega⟩)
  init := 0
  initLight := cL
  compute _ _ st v := (st, (logicL v).1, .step (logicL v).2)
  stopped _ := False
  staysWhenStopped _ _ _ _ h := h.elim

/-- **The algorithm**: two robots, two colours, one state. -/
noncomputable def lightAlg : TriRobotAlgorithm := ⟨2, 1, lightProgram⟩

/-- The nodes the rule may ask about. -/
def qs (u : ℤ × ℤ) : List (ℤ × ℤ) :=
  [-u, rr (-u), rr (rr (-u)), u + u, u + rr u, u + rr (rr u), u + rl u, u + rl (rl u), rl (-u),
    rl (rl (-u))]

theorem ruleRel_congr (c cp : Col) (d : ℕ) (u : ℤ × ℤ) (E E' : ℤ × ℤ → Bool)
    (h : ∀ q ∈ qs u, E q = E' q) : ruleRel c cp d u E = ruleRel c cp d u E' := by
  have h1 := h (-u) (by simp [qs])
  have h2 := h (rr (-u)) (by simp [qs])
  have h3 := h (rr (rr (-u))) (by simp [qs])
  have h4 := h (u + u) (by simp [qs])
  have h5 := h (u + rr u) (by simp [qs])
  have h6 := h (u + rr (rr u)) (by simp [qs])
  have h7 := h (u + rl u) (by simp [qs])
  have h8 := h (u + rl (rl u)) (by simp [qs])
  have h9 := h (rl (-u)) (by simp [qs])
  have h10 := h (rl (rl (-u))) (by simp [qs])
  unfold ruleRel
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Every node the rule asks about is next to the robot or to the node `u` ahead. -/
theorem qs_near (u : ℤ × ℤ) (hu : hexNorm u = 1) :
    ∀ q ∈ qs u, hexNorm q ≤ 1 ∨ hexNorm (q - u) ≤ 1 := by
  rcases (hexNorm_eq_one_iff u).1 hu with h | h | h | h | h | h <;> subst h <;> decide

theorem qs_fwd (f : TriFrame) (hf : f.mirror = false) (u : ℤ × ℤ) :
    qs (f.fwd u) = (qs u).map f.fwd := by
  simp only [qs, List.map_cons, List.map_nil, fwd_neg, fwd_add f hf, fwd_rl f hf, fwd_rr f hf]

theorem unitOf_unit (u : ℤ × ℤ) (hu : hexNorm u = 1) : unitOf u = u := by
  simp [unitOf, hu]

theorem unitOf_two (u : ℤ × ℤ) (hu : hexNorm u = 1) : unitOf (u + u) = u := by
  rcases (hexNorm_eq_one_iff u).1 hu with h | h | h | h | h | h <;> subst h <;> decide

theorem hexNorm_two (u : ℤ × ℤ) (hu : hexNorm u = 1) : hexNorm (u + u) = 2 := by
  rcases (hexNorm_eq_one_iff u).1 hu with h | h | h | h | h | h <;> subst h <;> decide

/-- The moves of the rule are the zero vector or unit vectors. -/
theorem ruleRel_move (c cp : Col) (d : ℕ) (u : ℤ × ℤ) (E : ℤ × ℤ → Bool) (hu : hexNorm u = 1) :
    (ruleRel c cp d u E).2 = 0 ∨ hexNorm (ruleRel c cp d u E).2 = 1 := by
  rcases (hexNorm_eq_one_iff u).1 hu with h | h | h | h | h | h <;> subst h <;>
    unfold ruleRel <;> split_ifs <;> first | (left; rfl) | (right; decide)

/-! ### A pair of the run, robot by robot -/

/-- The position of robot `i`. -/
def posOf (s : LS) (i : Fin 2) : ℤ × ℤ := if i.val = 0 then s.p0 else s.p1
/-- The colour of robot `i`. -/
def colOf (s : LS) (i : Fin 2) : Col := if i.val = 0 then s.c0 else s.c1

theorem posOf_swap (s : LS) (i : Fin 2) : posOf (swapL s) i = posOf s (other i) := by
  fin_cases i <;> rfl

theorem colOf_swap (s : LS) (i : Fin 2) : colOf (swapL s) i = colOf s (other i) := by
  fin_cases i <;> rfl

theorem other_other (i : Fin 2) : other (other i) = i := by fin_cases i <;> rfl

theorem nextL_robot (a b : ℕ) (s : LS) (i : Fin 2) :
    posOf (nextL a b s) i = posOf s i +
        (ans a b (posOf s i) (posOf s (other i)) (colOf s i) (colOf s (other i))).2 ∧
      colOf (nextL a b s) i =
        (ans a b (posOf s i) (posOf s (other i)) (colOf s i) (colOf s (other i))).1 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

/-- The node at `p` exists. -/
def ExN (a b : ℕ) (p : ℤ × ℤ) : Prop := Ex a b p.1 p.2

/-- **A robot of the run**: its partner is one or two steps away along a unit vector `u`, and
the robot's node and the node `u` ahead exist. -/
def PairOK (a b : ℕ) (s : LS) (i : Fin 2) : Prop :=
  ∃ u : ℤ × ℤ, hexNorm u = 1 ∧
    (posOf s (other i) = posOf s i + u ∨ posOf s (other i) = posOf s i + u + u) ∧
    ExN a b (posOf s i) ∧ ExN a b (posOf s i + u)

theorem form_pairOK {a b : ℕ} (hb : 3 ≤ b) {t : LS} (h : Form a b t) (i : Fin 2) :
    PairOK a b t i := by
  cases h with
  | travel x y s d hs hd hx h0 h1 =>
    fin_cases i
    · refine ⟨(0, s), by rcases hs with rfl | rfl <;> decide, ?_, h0, ?_⟩
      · rcases hd with rfl | rfl
        · left; simp [posOf, other]
        · right; simp [posOf, other]; ring
      · unfold ExN Ex at *; simp only [posOf, Fin.isValue, Fin.val_zero, ↓reduceIte,
          Prod.mk_add_mk, add_zero]
        rcases hs with rfl | rfl <;> rcases hd with rfl | rfl <;> omega
    · refine ⟨(0, -s), by rcases hs with rfl | rfl <;> decide, ?_, h1, ?_⟩
      · rcases hd with rfl | rfl
        · left; simp [posOf, other]
        · right; simp [posOf, other]; ring
      · unfold ExN Ex at *; simp only [posOf, Prod.mk_add_mk, add_zero]
        rcases hs with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num at * <;> omega
  | ff x y s hs hx hy =>
    fin_cases i
    · refine ⟨(0, s), by rcases hs with rfl | rfl <;> decide, Or.inl (by simp [posOf, other]),
        ?_, ?_⟩ <;>
      · unfold ExN Ex endc at *; simp only [posOf, Prod.mk_add_mk, add_zero]
        rcases hs with rfl | rfl <;> norm_num at * <;> omega
    · refine ⟨(0, -s), by rcases hs with rfl | rfl <;> decide, Or.inl (by simp [posOf, other]),
        ?_, ?_⟩ <;>
      · unfold ExN Ex endc at *; simp only [posOf, Prod.mk_add_mk, add_zero]
        rcases hs with rfl | rfl <;> norm_num at * <;> omega
  | ll x y s hs hx hy =>
    fin_cases i
    · refine ⟨(0, s), by rcases hs with rfl | rfl <;> decide, Or.inl (by simp [posOf, other]),
        ?_, ?_⟩ <;>
      · unfold ExN Ex endc at *; simp only [posOf, Prod.mk_add_mk, add_zero]
        rcases hs with rfl | rfl <;> norm_num at * <;> omega
    · refine ⟨(0, -s), by rcases hs with rfl | rfl <;> decide, Or.inl (by simp [posOf, other]),
        ?_, ?_⟩ <;>
      · unfold ExN Ex endc at *; simp only [posOf, Prod.mk_add_mk, add_zero]
        rcases hs with rfl | rfl <;> norm_num at * <;> omega

theorem inv_pairOK {a b : ℕ} (hb : 3 ≤ b) {s : LS} (h : Inv a b s) (i : Fin 2) :
    PairOK a b s i := by
  obtain ⟨t, hst, ht⟩ := h
  rcases hst with rfl | rfl
  · exact form_pairOK hb ht i
  · obtain ⟨u, hu, hq, h0, h1⟩ := form_pairOK hb ht (other i)
    refine ⟨u, hu, ?_, ?_, ?_⟩
    · simpa [posOf_swap, other_other] using hq
    · rw [posOf_swap]; exact h0
    · rw [posOf_swap]; exact h1

/-! ### What a robot of the run sees -/

section view

variable {a b : ℕ} (adv : Fin 2 → TriFrame) (cfg : Fin 2 → (Fin a × Fin b) × Col) (i : Fin 2)

theorem dist_partner {u : ℤ × ℤ} (hu : hexNorm u = 1) (m : Fin a × Fin b)
    (hm : triAxial m = triAxial (cfg i).1 + u)
    (hq : triAxial (cfg (other i)).1 = triAxial (cfg i).1 + u ∨
      triAxial (cfg (other i)).1 = triAxial (cfg i).1 + u + u) :
    (triGraph a b).dist (cfg i).1 (cfg (other i)).1 ≤ 2 := by
  have hA : (triGraph a b).Adj (cfg i).1 m := by
    show hexNorm (triAxial m - triAxial (cfg i).1) = 1
    rw [hm]; simpa using hu
  rcases hq with hq | hq
  · have : (cfg (other i)).1 = m := triAxial_injective a b (by rw [hq, hm])
    rw [this]
    have := SimpleGraph.dist_le hA.toWalk
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this; omega
  · have hB : (triGraph a b).Adj m (cfg (other i)).1 := by
      show hexNorm (triAxial (cfg (other i)).1 - triAxial m) = 1
      rw [hq, hm]; simpa using hu
    have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hA hB.toWalk)
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this; omega

theorem view_colours (δ : ℤ × ℤ) (S : Finset (Fin 2))
    (hS : ∀ r, r ∈ S ↔ (triGraph a b).dist (cfg i).1 (cfg r).1 ≤ 2 ∧
      (adv i).fwd (triAxial (cfg r).1 - triAxial (cfg i).1) = δ) :
    (triView a b 2 adv cfg i).colours δ = S.val.map (fun r => (cfg r).2) := by
  simp only [triView]
  congr 2
  ext r; simp [hS r]

variable {adv cfg i}

theorem colours_zero (hne : (cfg (other i)).1 ≠ (cfg i).1) :
    (triView a b 2 adv cfg i).colours 0 = {(cfg i).2} := by
  rw [view_colours adv cfg i 0 {i} (fun r => by
    rcases eq_or_other i r with rfl | rfl
    · simp [TriFrame.fwd_zero]
    · simp only [Finset.mem_singleton, (other_ne i), false_iff, not_and]
      intro _ h
      have := fwd_injective _ (h.trans (TriFrame.fwd_zero _).symm)
      exact hne (triAxial_injective a b (sub_eq_zero.1 this)))]
  simp

theorem colours_partner (hd : (triGraph a b).dist (cfg i).1 (cfg (other i)).1 ≤ 2)
    (hne : (cfg (other i)).1 ≠ (cfg i).1) :
    (triView a b 2 adv cfg i).colours
        ((adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1)) = {(cfg (other i)).2} := by
  rw [view_colours adv cfg i _ {other i} (fun r => by
    rcases eq_or_other i r with rfl | rfl
    · simp only [Finset.mem_singleton, sub_self, TriFrame.fwd_zero, (other_ne r).symm, false_iff,
        not_and]
      intro _ h
      have := fwd_injective _ (h.symm.trans (TriFrame.fwd_zero _).symm)
      exact hne (triAxial_injective a b (sub_eq_zero.1 this))
    · simp [hd])]
  simp

theorem colours_other (δ : ℤ × ℤ) (h0 : δ ≠ 0)
    (h1 : δ ≠ (adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1)) :
    (triView a b 2 adv cfg i).colours δ = 0 := by
  rw [view_colours adv cfg i δ ∅ (fun r => by
    rcases eq_or_other i r with rfl | rfl
    · simp only [Finset.notMem_empty, sub_self, TriFrame.fwd_zero, false_iff, not_and]
      exact fun _ h => h0 h.symm
    · simp only [Finset.notMem_empty, false_iff, not_and]
      exact fun _ h => h1 h.symm)]
  simp

theorem partnerW_eq (hd : (triGraph a b).dist (cfg i).1 (cfg (other i)).1 ≤ 2)
    (hne : (cfg (other i)).1 ≠ (cfg i).1) :
    partnerW (triView a b 2 adv cfg i) =
      (adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1) := by
  have hnz : (adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1) ≠ 0 := by
    intro h
    have := fwd_injective _ (h.trans (TriFrame.fwd_zero _).symm)
    exact hne (triAxial_injective a b (sub_eq_zero.1 this))
  have hex : ∃ δ : ℤ × ℤ, δ ≠ 0 ∧ (triView a b 2 adv cfg i).colours δ ≠ 0 :=
    ⟨_, hnz, by rw [colours_partner hd hne]; simp⟩
  unfold partnerW
  simp only [hex, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  by_contra hc
  exact h2 (colours_other _ h1 hc)

theorem visible_near {u : ℤ × ℤ} (hu : hexNorm u = 1) (m : Fin a × Fin b)
    (hm : triAxial m = triAxial (cfg i).1 + u) (Z : ℤ × ℤ)
    (hZ : hexNorm Z ≤ 1 ∨ hexNorm (Z - u) ≤ 1) :
    (adv i).fwd Z ∈ (triView a b 2 adv cfg i).visible ↔ ExN a b (triAxial (cfg i).1 + Z) := by
  unfold ExN
  rw [← exists_node_iff]
  constructor
  · rintro ⟨w, -, hw⟩
    refine ⟨w, ?_⟩
    have := fwd_injective _ hw
    rw [Prod.mk.eta, ← this]; abel
  · rintro ⟨w, hw⟩
    simp only [Prod.mk.eta] at hw
    refine ⟨w, ?_, by rw [hw]; congr 1; abel⟩
    have hA : (triGraph a b).Adj (cfg i).1 m := by
      show hexNorm (triAxial m - triAxial (cfg i).1) = 1
      rw [hm]; simpa using hu
    have hAd := SimpleGraph.dist_le hA.toWalk
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hAd
    rcases hZ with hZ | hZ
    · rcases Nat.lt_or_ge (hexNorm Z) 1 with h | h
      · have hZ0 : Z = 0 := (hexNorm_zero_iff _).1 (by omega)
        have : w = (cfg i).1 := triAxial_injective a b (by rw [hw, hZ0, add_zero])
        rw [this]; simp
      · have hA' : (triGraph a b).Adj (cfg i).1 w := by
          show hexNorm _ = 1; rw [hw]; simp only [add_sub_cancel_left]; omega
        have := SimpleGraph.dist_le hA'.toWalk
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this; omega
    · have hd : triAxial w - triAxial m = Z - u := by rw [hw, hm]; abel
      rcases Nat.lt_or_ge (hexNorm (Z - u)) 1 with h | h
      · have : w = m := triAxial_injective a b (sub_eq_zero.1 (by
          rw [hd]; exact (hexNorm_zero_iff _).1 (by omega)))
        rw [this]; omega
      · have hB : (triGraph a b).Adj m w := by show hexNorm _ = 1; rw [hd]; omega
        have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hA hB.toWalk)
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this; omega

end view

/-! ### One round of the program is one step of the abstract run -/

theorem logicL_eq {a b : ℕ} (adv : Fin 2 → TriFrame) (cfg : Fin 2 → (Fin a × Fin b) × Col)
    (i : Fin 2) (hor : (adv i).mirror = false) {u : ℤ × ℤ} (hu : hexNorm u = 1)
    (m : Fin a × Fin b) (hm : triAxial m = triAxial (cfg i).1 + u)
    (hq : triAxial (cfg (other i)).1 = triAxial (cfg i).1 + u ∨
      triAxial (cfg (other i)).1 = triAxial (cfg i).1 + u + u) :
    logicL (triView a b 2 adv cfg i) =
      ((ans a b (triAxial (cfg i).1) (triAxial (cfg (other i)).1) (cfg i).2 (cfg (other i)).2).1,
        (adv i).fwd
          (ans a b (triAxial (cfg i).1) (triAxial (cfg (other i)).1) (cfg i).2 (cfg (other i)).2).2) := by
  have hd := dist_partner cfg i hu m hm hq
  have hdiff : triAxial (cfg (other i)).1 - triAxial (cfg i).1 = u ∨
      triAxial (cfg (other i)).1 - triAxial (cfg i).1 = u + u := by
    rcases hq with h | h
    · left; rw [h]; abel
    · right; rw [h]; abel
  have hne : (cfg (other i)).1 ≠ (cfg i).1 := by
    intro h
    have h0 : triAxial (cfg (other i)).1 - triAxial (cfg i).1 = 0 := by rw [h, sub_self]
    rcases hdiff with h' | h' <;> rw [h'] at h0
    · rw [h0] at hu; simp [hexNorm] at hu
    · have := hexNorm_two u hu; rw [h0] at this; simp [hexNorm] at this
  have hunit : unitOf (triAxial (cfg (other i)).1 - triAxial (cfg i).1) = u := by
    rcases hdiff with h' | h' <;> rw [h']
    · exact unitOf_unit u hu
    · exact unitOf_two u hu
  have hunitf : unitOf ((adv i).fwd (triAxial (cfg (other i)).1 - triAxial (cfg i).1)) =
      (adv i).fwd u := by
    have hfu : hexNorm ((adv i).fwd u) = 1 := by rw [TriFrame.hexNorm_fwd]; exact hu
    rcases hdiff with h' | h' <;> rw [h']
    · exact unitOf_unit _ hfu
    · rw [fwd_add _ hor]; exact unitOf_two _ hfu
  unfold logicL
  rw [partnerW_eq hd hne, colours_zero hne, colours_partner hd hne, colAt_single, colAt_single,
    TriFrame.hexNorm_fwd, hunitf]
  rw [ruleRel_congr _ _ _ _ _ (fun z => ExP a b (triAxial (cfg i).1 + (adv i).bwd z)) (by
    intro q hq'
    rw [qs_fwd _ hor] at hq'
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq'
    rw [TriFrame.bwd_fwd, ExP, decide_eq_decide]
    exact visible_near hu m hm q0 (qs_near u hu q0 hq0))]
  refine (ruleRel_fwd (adv i) hor _ _ _ u
    (fun y => ExP a b (triAxial (cfg i).1 + y))).trans ?_
  simp only [ans, hunit]

/-- The abstract run and the configuration agree, robot by robot. -/
def CorrL {a b : ℕ} (cfg : Fin 2 → ((Fin a × Fin b) × Col) × Fin 1) (s : LS) : Prop :=
  ∀ i, triAxial (cfg i).1.1 = posOf s i ∧ (cfg i).1.2 = colOf s i

local notation "LSys" w => Assemble.GraphRobots.triSystem (TriRobotInstance.a w)
  (TriRobotInstance.b w) 2 Col lightProgram.robots
local notation "LAlg" w => lightProgram.toAlgorithm (TriRobotInstance.a w) (TriRobotInstance.b w) 2

open Classical in
theorem step_corrL (w : TriRobotInstance) (adv : Fin 2 → TriFrame)
    (hor : ∀ i, (adv i).mirror = false)
    (cfg : Fin 2 → ((Fin w.a × Fin w.b) × Col) × Fin 1) (s : LS)
    (hs : Inv w.a w.b s) (hs' : Inv w.a w.b (nextL w.a w.b s)) (hc : CorrL cfg s) :
    CorrL (step (LSys w) (LAlg w) Set.univ adv cfg) (nextL w.a w.b s) := by
  intro i
  obtain ⟨u, hu, hq, h0, h1⟩ := inv_pairOK w.hb hs i
  obtain ⟨m, hm⟩ := (exists_node_iff w.a w.b (posOf s i + u).1 (posOf s i + u).2).2 h1
  rw [Prod.mk.eta] at hm
  have hP : triAxial (cfg i).1.1 = posOf s i := (hc i).1
  have hQ : triAxial (cfg (other i)).1.1 = posOf s (other i) := (hc (other i)).1
  have hlog := logicL_eq adv (fun j => (cfg j).1) i (hor i) hu m (by rw [hm, hP])
    (by rw [hP, hQ]; exact hq)
  rw [hP, hQ, (hc i).2, (hc (other i)).2] at hlog
  obtain ⟨hpos', hcol'⟩ := nextL_robot w.a w.b s i
  set r := ans w.a w.b (posOf s i) (posOf s (other i)) (colOf s i) (colOf s (other i)) with hr
  have hout : (LAlg w).compute (cfg i).2 ((LSys w).look adv (fun j => (cfg j).1) i) =
      ((cfg i).2, r.1, .step ((adv i).fwd r.2)) := by
    show ((cfg i).2, (logicL (triView w.a w.b 2 adv (fun j => (cfg j).1) i)).1,
      RobotAct.step (logicL (triView w.a w.b 2 adv (fun j => (cfg j).1) i)).2) = _
    rw [hlog]; rfl
  constructor
  · rw [step_active_position (LSys w) (LAlg w) Set.univ adv cfg (Set.mem_univ i), hout, hpos']
    have hunit : unitOf (posOf s (other i) - posOf s i) = u := by
      rcases hq with h | h <;> rw [h]
      · simp only [add_sub_cancel_left]; exact unitOf_unit u hu
      · rw [show posOf s i + u + u - posOf s i = u + u by abel]; exact unitOf_two u hu
    rcases ruleRel_move (colOf s i) (colOf s (other i)) (hexNorm (posOf s (other i) - posOf s i)) u
      (fun z => ExP w.a w.b (posOf s i + z)) hu with h0' | h1'
    · have hr0 : r.2 = 0 := by rw [hr, ans, hunit]; exact h0'
      rw [hr0]
      have := move_zero (φ := 2) adv (fun j => (cfg j).1) i
      refine (congrArg triAxial this).trans ?_
      rw [hP, add_zero]
    · have hr1 : hexNorm r.2 = 1 := by rw [hr, ans, hunit]; exact h1'
      obtain ⟨u', -, -, hex', -⟩ := inv_pairOK w.hb hs' i
      rw [hpos'] at hex'
      obtain ⟨T, hT⟩ := (exists_node_iff w.a w.b (posOf s i + r.2).1 (posOf s i + r.2).2).2 hex'
      rw [Prod.mk.eta] at hT
      have hTm : triAxial T - triAxial (cfg i).1.1 = r.2 := by rw [hT, hP]; abel
      have hadjT : (triGraph w.a w.b).Adj (cfg i).1.1 T := by
        show hexNorm (triAxial T - triAxial (cfg i).1.1) = 1
        rw [hTm]; exact hr1
      have := move_target (φ := 2) adv (fun j => (cfg j).1) i ((adv i).fwd r.2) T hadjT
        (by rw [hTm])
      refine (congrArg triAxial this).trans ?_
      rw [hT]
  · rw [step_active_light (LSys w) (LAlg w) Set.univ adv cfg (Set.mem_univ i), hout, hcol']

/-! ## E. The program explores every triangular grid perpetually -/

theorem per_pos (a b : ℕ) (hb : 3 ≤ b) : 1 ≤ per a b := by unfold per; omega

open Classical in
theorem start_corr (w : TriRobotInstance) :
    CorrL (startDesignated lightProgram w 2) (L0 w.b) := by
  intro i
  fin_cases i <;>
    simp [startDesignated, Assumptions.Model.Topology.Triangular.startConfig,
      initialConfiguration, Assumptions.Engine.Start.Designated.meaning, lightProgram,
      TriRobotProgram.toAlgorithm, triAxial, L0, stLL, endc, posOf, colOf]

/-- **Two robots with two colours and no other memory explore every triangular grid
perpetually**, in the variant with common chirality and `φ = 2`: in every run the environment
allows (any rotations, FSYNC, no fault), every node is visited in infinitely many rounds. -/
theorem light_solves (w : TriRobotInstance) :
    Assumptions.Model.Topology.Triangular.task
      Models.parts_triangular_fsync_perpetual_chirality_phi2
      lightAlg w := by
  intro e h0 henv hrun
  have hfs : ∀ t, e.sched t = Set.univ := hrun
  have hnf : NoFaults e := henv.2.2.1
  have hor : ∀ t i, (e.adv t i).mirror = false := fun t i => henv.1 t i trivial
  have hstep : ∀ t, e.conf (t + 1) = step (LSys w) (LAlg w) Set.univ (e.adv t) (e.conf t) := by
    intro t; funext i
    have := hnf t i
    rw [RelaxedExecution.FollowsStep, hfs t] at this
    exact this
  have hrun' : ∀ n, CorrL (e.conf n) ((nextL w.a w.b)^[n] (L0 w.b)) := by
    intro n
    induction n with
    | zero => rw [h0]; exact start_corr w
    | succ n ih =>
      rw [hstep n, Function.iterate_succ_apply']
      exact step_corrL w (e.adv n) (hor n) (e.conf n) _ (inv_run w.ha w.hb n)
        (by have := inv_run w.ha w.hb (n + 1); rwa [Function.iterate_succ_apply'] at this) ih
  intro d hd v t
  have hempty : d.crashed = ∅ := by
    obtain ⟨hfin, hcard⟩ := hd
    have hc0 : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (by omega)
  have hE : Ex w.a w.b (triAxial v).1 (triAxial v).2 := (exists_node_iff _ _ _ _).1 ⟨v, rfl⟩
  obtain ⟨n0, hocc⟩ := cover w.ha w.hb hE
  have hP := per_pos w.a w.b w.hb
  have hocc' := (iterate_period w.ha w.hb n0 t).occ hocc
  have htn : t ≤ n0 + t * per w.a w.b := by
    have := Nat.le_mul_of_pos_right t hP
    omega
  have hcor := hrun' (n0 + t * per w.a w.b)
  refine ⟨n0 + t * per w.a w.b, htn, ?_⟩
  rcases hocc' with h | h
  · refine ⟨⟨0, by decide⟩, Or.inl (by simp [hempty]), ?_⟩
    apply triAxial_injective
    exact (hcor ⟨0, by decide⟩).1.trans (by simpa [posOf] using h)
  · refine ⟨⟨1, by decide⟩, Or.inl (by simp [hempty]), ?_⟩
    apply triAxial_injective
    exact (hcor ⟨1, by decide⟩).1.trans (by simpa [posOf] using h)

/-! ## F. The rows -/

theorem lightAlg_admissible :
    Models.parts_triangular_fsync_perpetual_chirality_phi2.memory.admissible lightAlg.colours
      lightAlg.states := by
  exact ⟨by decide, rfl⟩

open MobilityMatters.Formalization in
/-- **[Das2025Triangular], the result of the variant with chirality and `φ = 2`, as
generated**: an algorithm of at most two robots and at most two colours explores every
triangular grid perpetually.  The witness is AV222RL as reconstructed: two robots, two colours,
one state (the light is the only memory). -/
theorem Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0 :
    Claims.exploration_luminous.obligation_Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0
      Models.model_triangular_fsync_perpetual_chirality_phi2
      Models.model_triangular_fsync_perpetual_chirality_phi2_assumptions :=
  ⟨⟨lightAlg, lightAlg_admissible⟩, fun _ => le_rfl, fun _ => le_rfl,
    trivial, trivial,
    ⟨grid11, trivial⟩, fun w _ => light_solves w⟩

open MobilityMatters.Formalization in
/-- **[Das2025Triangular], the agent optimality of the variant with chirality and `φ = 2`, as
generated**: two robots with two colours and no other memory explore every triangular grid
perpetually (`light_solves`), and no algorithm of one robot does
(`TriangularOneRobot.not_task_one`). -/
theorem optimal_agents_triangular_fsync_perpetual_chirality_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_triangular_fsync_perpetual_chirality_phi2
      Models.model_triangular_fsync_perpetual_chirality_phi2
      Models.model_triangular_fsync_perpetual_chirality_phi2_assumptions := by
  refine ⟨⟨⟨lightAlg, lightAlg_admissible⟩, le_rfl, ⟨grid11, trivial⟩, fun w _ => light_solves w⟩, ?_⟩
  intro alg hall
  by_contra hlt
  have hk : alg.1.team ≤ 1 := by
    have : Models.model_triangular_fsync_perpetual_chirality_phi2.agents alg < 2 := by omega
    exact Nat.lt_succ_iff.mp this
  exact not_task_one Models.parts_triangular_fsync_perpetual_chirality_phi2 rfl rfl rfl
    Assumptions.Engine.Exclusivity.Towers.admitsSolo rfl (by decide) (by decide) alg.1 hk
    (hall grid11 trivial)

end MobilityMatters.Survey.ExplorationLuminous.TriangularLights

#print axioms MobilityMatters.Survey.ExplorationLuminous.TriangularLights.Das2025Triangular_triangular_fsync_perpetual_chirality_phi2_0
#print axioms MobilityMatters.Survey.ExplorationLuminous.TriangularLights.optimal_agents_triangular_fsync_perpetual_chirality_phi2
