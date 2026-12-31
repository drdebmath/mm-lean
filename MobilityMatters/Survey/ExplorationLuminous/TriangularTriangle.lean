module

public import MobilityMatters.Survey.ExplorationLuminous.TriangularLights

@[expose] public section

/-!
# Three robots with lights explore every triangular grid, with no chirality (`φ = 1`)

The non-vacuity witness of the one-robot lower bound of the variant `triangular-fsync-perpetual`
([Das2025Triangular] Theorem 3.1): the variant has no chirality, so the adversary gives every
robot, in every round, any of the twelve symmetries of the hexagon (mirrors included).  The
witness is ours (`search/triangular/TRI3.md`, `tri3.py`): three robots form a unit triangle —
`A` (back) and `B` (front) on a column, `C` (a marker) in the next column on the sweep side — whose
colours tell the roles; every move is a combination of `t = B − A` and `c = C − A`, so the rule is
the same in every frame.  The light is the only memory (one state).  Simulated first on every
grid `3 ≤ a, b ≤ 16` (period `4(a − 1)(b − 1)`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularTriangle

open MobilityMatters.Graphs MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot
open MobilityMatters.Survey.ExplorationLuminous.TriangularPair
open MobilityMatters.Survey.ExplorationLuminous.TriangularLights (fwd_add)

/-! ## A. Colours, roles and the rule -/

/-- The eight colours. -/
abbrev Col := Fin 8

/-- The colour before the first round. -/
def cIni : Col := 0
/-- The back robot `A`. -/
def cA : Col := 1
/-- The front robot `B`: check, go, end with `B + c` present, end with `B + c` missing. -/
def cB0 : Col := 2
def cB1 : Col := 3
def cBE1 : Col := 4
def cBE2 : Col := 5
/-- The marker `C`: the column beyond it exists, or not. -/
def cCF : Col := 6
def cCN : Col := 7

/-- The roles. -/
inductive Role | rA | rB | rC
  deriving DecidableEq

instance : Fintype Role := ⟨{.rA, .rB, .rC}, by intro x; cases x <;> simp⟩

/-- The role a colour stands for. -/
def roleOf (k : Col) : Role :=
  if k = cA then .rA else if k = cCF ∨ k = cCN then .rC else .rB

/-- The flag of the marker at its node: the column beyond it exists (one of its two nodes next to
the marker). -/
def flagC (E : ℤ × ℤ → Bool) (t c : ℤ × ℤ) : Col :=
  if E c || E (c - t) then cCF else cCN

/-- **The rule, by role**, from the travel vector `t = B − A`, the marker vector `c = C − A`, the
colours of `B` and `C`, and the existence of the nodes around the robot (`E z`: the node at the
displacement `z` from the robot exists).  The answer: the new colour and the displacement. -/
def rule3 (r : Role) (kB kC : Col) (t c : ℤ × ℤ) (E : ℤ × ℤ → Bool) : Col × (ℤ × ℤ) :=
  if kB = cB0 then
    match r with
    | .rA => (cA, 0)
    | .rB => if E t then (cB1, 0) else if E c then (cBE1, 0) else (cBE2, 0)
    | .rC => (flagC E t c, 0)
  else if kB = cB1 then
    match r with
    | .rA => (cA, t)
    | .rB => (cB0, t)
    | .rC => (flagC E t c, t)
  else if kB = cBE1 then
    if kC = cCF then
      match r with
      | .rA => (cB0, c)
      | .rB => (cA, c)
      | .rC => (cCN, c)
    else
      match r with
      | .rA => (cCN, t)
      | .rB => (cA, c)
      | .rC => (cB0, 0)
  else
    if kC = cCF then
      match r with
      | .rA => (cB0, c - t)
      | .rB => (cA, c - t)
      | .rC => (cCN, c - t)
    else
      match r with
      | .rA => (cCN, 0)
      | .rB => (cA, c - t)
      | .rC => (cB0, -t)

/-- Every frame is linear, mirrors included. -/
theorem fwd_add_any (f : TriFrame) (u v : ℤ × ℤ) : f.fwd (u + v) = f.fwd u + f.fwd v := by
  obtain ⟨n, m⟩ := f
  cases m
  · exact fwd_add ⟨n, false⟩ rfl u v
  · unfold TriFrame.fwd
    simp only [↓reduceIte]
    have : triMirror (u + v) = triMirror u + triMirror v := by
      obtain ⟨x, y⟩ := u; obtain ⟨x', y'⟩ := v; rfl
    rw [this, TriangularLights.iterate_triRot_add]

theorem fwd_sub (f : TriFrame) (u v : ℤ × ℤ) : f.fwd (u - v) = f.fwd u - f.fwd v := by
  rw [sub_eq_add_neg, fwd_add_any, fwd_neg, ← sub_eq_add_neg]

/-- **The rule is the same in every frame**, mirrors included: the vectors are renamed by the
frame, and so is the answer. -/
theorem rule3_fwd (f : TriFrame) (r : Role) (kB kC : Col) (t c : ℤ × ℤ) (E : ℤ × ℤ → Bool) :
    rule3 r kB kC (f.fwd t) (f.fwd c) (fun z => E (f.bwd z)) =
      ((rule3 r kB kC t c E).1, f.fwd (rule3 r kB kC t c E).2) := by
  have hs : ∀ u v, f.fwd (u - v) = f.fwd u - f.fwd v := fwd_sub f
  have hn : ∀ z, f.fwd (-z) = -f.fwd z := fwd_neg f
  unfold rule3 flagC
  simp only [← hs, ← hn, TriFrame.bwd_fwd]
  split_ifs <;> cases r <;> simp [TriFrame.fwd_zero]

/-! ## B. The abstract run, by role -/

/-- **An abstract state**: the nodes of `A`, `B`, `C` (axial coordinates) and the colours of `B`
and `C` (`A` is always `cA`). -/
structure RS where
  pA : ℤ × ℤ
  pB : ℤ × ℤ
  pC : ℤ × ℤ
  kB : Col
  kC : Col
  deriving DecidableEq

/-- The output of one robot: its new colour and its new node. -/
abbrev Out := Col × (ℤ × ℤ)

/-- The output whose colour stands for the role `r` (the first one, among `A`'s, `B`'s, `C`'s). -/
def pick (r : Role) (oA oB oC : Out) : Out :=
  if roleOf oA.1 = r then oA else if roleOf oB.1 = r then oB else oC

/-- **One round of the abstract run**: each role applies the rule with global vectors; the new
roles are read off the new colours. -/
def nextR (a b : ℕ) (s : RS) : RS :=
  let t := s.pB - s.pA
  let c := s.pC - s.pA
  let rA := rule3 .rA s.kB s.kC t c (fun z => TriangularLights.ExP a b (s.pA + z))
  let rB := rule3 .rB s.kB s.kC t c (fun z => TriangularLights.ExP a b (s.pB + z))
  let rC := rule3 .rC s.kB s.kC t c (fun z => TriangularLights.ExP a b (s.pC + z))
  let oA : Out := (rA.1, s.pA + rA.2)
  let oB : Out := (rB.1, s.pB + rB.2)
  let oC : Out := (rC.1, s.pC + rC.2)
  ⟨(pick .rA oA oB oC).2, (pick .rB oA oB oC).2, (pick .rC oA oB oC).2,
    (pick .rB oA oB oC).1, (pick .rC oA oB oC).1⟩

/-- The marker's vector: towards the column `x + σ`, next to `A` and to `B = A + (0, s)`. -/
def cvec (s σ : ℤ) : ℤ × ℤ := (σ, (s - σ) / 2)

/-- The marker's flag in column `x` with sweep side `σ`: the column `x + 2σ` exists. -/
def far (a : ℕ) (x σ : ℤ) : Col := if 0 ≤ x + 2 * σ ∧ x + 2 * σ < a then cCF else cCN

/-- **A travelling triangle**: `A` on `(x, y)`, `B` above or below it (`s`), `C` beside them on the
side `σ`. -/
def tri (x y s σ : ℤ) (kB kC : Col) : RS := ⟨(x, y), (x, y + s), (x, y) + cvec s σ, kB, kC⟩

/-- Unfold one round of the abstract run on a concrete triangle and decide every query. -/
macro "rsolve" : tactic => `(tactic| (
  simp only [nextR, tri, cvec, rule3, flagC, pick, roleOf, TriangularLights.ExP, Ex, cIni, cA, cB0,
    cB1, cBE1, cBE2, cCF, cCN, far, decide_eq_true_eq, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.neg_mk,
    sub_self, add_sub_cancel_left, RS.mk.injEq, Prod.mk.injEq, Bool.or_eq_true] at *
  all_goals (try norm_num at *)
  all_goals (try split_ifs at *)
  all_goals (try simp_all)
  all_goals omega))

/-- The hypotheses of a triangle on the grid: `A` and `B` on nodes, the marker's column exists. -/
def OnGrid (a b : ℕ) (x y s σ : ℤ) : Prop :=
  3 ≤ b ∧ (s = 1 ∨ s = -1) ∧ (σ = 1 ∨ σ = -1) ∧ Ex a b x y ∧ Ex a b x (y + s) ∧
    0 ≤ x + σ ∧ x + σ < a

theorem next_check {a b : ℕ} {x y s σ : ℤ} (h : OnGrid a b x y s σ)
    (kC : Col) (hn : Ex a b x (y + s + s)) :
    nextR a b (tri x y s σ cB0 kC) = tri x y s σ cB1 (far a x σ) := by
  obtain ⟨hb, hs, hσ, h0, h1, hx⟩ := h
  rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;> rsolve

theorem next_go {a b : ℕ} {x y s σ : ℤ} (h : OnGrid a b x y s σ)
    (kC : Col) (hn : Ex a b x (y + s + s)) :
    nextR a b (tri x y s σ cB1 kC) = tri x (y + s) s σ cB0 (far a x σ) := by
  obtain ⟨hb, hs, hσ, h0, h1, hx⟩ := h
  rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;> rsolve

/-- The end flag of `B`: whether `B + c` (the node next to `B` in the marker's column) exists. -/
def bflag (a b : ℕ) (x y s σ : ℤ) : Col :=
  if Ex a b (x + σ) (y + s + (s - σ) / 2) then cBE1 else cBE2

set_option maxHeartbeats 2000000 in
theorem next_end {a b : ℕ} {x y s σ : ℤ} (h : OnGrid a b x y s σ)
    (kC : Col) (hn : ¬ Ex a b x (y + s + s)) :
    nextR a b (tri x y s σ cB0 kC) = tri x y s σ (bflag a b x y s σ) (far a x σ) := by
  obtain ⟨hb, hs, hσ, h0, h1, hx⟩ := h
  unfold bflag
  rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;> rsolve

theorem turn_e1_far {a b : ℕ} {x y s σ : ℤ} (h : OnGrid a b x y s σ)
    (hc : Ex a b (x + σ) (y + s + (s - σ) / 2)) (hf : 0 ≤ x + 2 * σ ∧ x + 2 * σ < a) :
    nextR a b (tri x y s σ cBE1 cCF) =
      tri (x + σ) (y + s + (s - σ) / 2) (-s) σ cB0 cCN := by
  obtain ⟨hb, hs, hσ, h0, h1, hx⟩ := h
  rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;> rsolve

theorem turn_e1_near {a b : ℕ} {x y s σ : ℤ} (h : OnGrid a b x y s σ)
    (hc : Ex a b (x + σ) (y + s + (s - σ) / 2)) :
    nextR a b (tri x y s σ cBE1 cCN) =
      tri (x + σ) (y + s + (s - σ) / 2) (-s) (-σ) cB0 cCN := by
  obtain ⟨hb, hs, hσ, h0, h1, hx⟩ := h
  rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;> rsolve

theorem turn_e2_far {a b : ℕ} {x y s σ : ℤ} (h : OnGrid a b x y s σ)
    (hf : 0 ≤ x + 2 * σ ∧ x + 2 * σ < a) :
    nextR a b (tri x y s σ cBE2 cCF) = tri (x + σ) (y + (s - σ) / 2) (-s) σ cB0 cCN := by
  obtain ⟨hb, hs, hσ, h0, h1, hx⟩ := h
  rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;> rsolve

theorem turn_e2_near {a b : ℕ} {x y s σ : ℤ} (h : OnGrid a b x y s σ) :
    nextR a b (tri x y s σ cBE2 cCN) = tri (x + σ) (y + (s - σ) / 2) (-s) (-σ) cB0 cCN := by
  obtain ⟨hb, hs, hσ, h0, h1, hx⟩ := h
  rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;> rsolve

/-! ### Passes -/

open TriangularLights (endc)

theorem onGrid_of {a b : ℕ} {x y s σ : ℤ} (hb : 3 ≤ b) (hs : s = 1 ∨ s = -1)
    (hσ : σ = 1 ∨ σ = -1) (hx : 0 ≤ x ∧ x < a) (hx' : 0 ≤ x + σ ∧ x + σ < a)
    (h1 : s * (y - endc b x (-s)) ≥ 0) (h2 : s * (endc b x s - (y + s)) ≥ 0) :
    OnGrid a b x y s σ := by
  refine ⟨hb, hs, hσ, ?_, ?_, hx'.1, hx'.2⟩ <;>
  · unfold Ex; rcases hs with rfl | rfl <;> simp only [endc] at * <;> norm_num at * <;> omega

/-- Two rounds (check, go) move the triangle one node along the column. -/
theorem step2 {a b : ℕ} {x y s σ : ℤ} (h : OnGrid a b x y s σ) (kC : Col)
    (hn : Ex a b x (y + s + s)) :
    (nextR a b)^[2] (tri x y s σ cB0 kC) = tri x (y + s) s σ cB0 (far a x σ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one,
    next_check h kC hn, next_go h _ hn]

theorem iter_step2 {a b : ℕ} (hb : 3 ≤ b) {x y s σ : ℤ} (hs : s = 1 ∨ s = -1)
    (hσ : σ = 1 ∨ σ = -1) (hx : 0 ≤ x ∧ x < a) (hx' : 0 ≤ x + σ ∧ x + σ < a)
    (hy : s * (y - endc b x (-s)) ≥ 0) (k : ℕ)
    (hk : s * (endc b x s - (y + s + k * s)) ≥ 0) :
    (nextR a b)^[2 * k] (tri x y s σ cB0 (far a x σ)) =
      tri x (y + k * s) s σ cB0 (far a x σ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, Function.iterate_add_apply,
      ih (by push_cast at hk; rcases hs with rfl | rfl <;> nlinarith)]
    have hog : OnGrid a b x (y + k * s) s σ := onGrid_of hb hs hσ hx hx'
      (by rcases hs with rfl | rfl <;> nlinarith) (by push_cast at hk; rcases hs with rfl | rfl <;> nlinarith)
    rw [step2 hog _ (by
      unfold Ex; push_cast at hk
      rcases hs with rfl | rfl <;> simp only [endc] at * <;> norm_num at * <;> omega)]
    congr 1; push_cast; ring

/-- The start of a pass: `A` at the end of column `x` behind, `B` next to it, checking. -/
def P (b : ℕ) (x s σ : ℤ) (kC : Col) : RS := tri x (endc b x (-s)) s σ cB0 kC

/-- The side after a pass: the same if the column beyond the marker exists, else the other. -/
def nextσ (a : ℕ) (x σ : ℤ) : ℤ := if 0 ≤ x + 2 * σ ∧ x + 2 * σ < a then σ else -σ

set_option maxHeartbeats 2000000 in
/-- **A pass**: from the start of a pass in column `x`, `2(b − 1)` rounds later the triangle starts
the next pass in the marker's column, going back. -/
theorem pass {a b : ℕ} (hb : 3 ≤ b) {x s σ : ℤ} (hs : s = 1 ∨ s = -1) (hσ : σ = 1 ∨ σ = -1)
    (hx : 0 ≤ x ∧ x < a) (hx' : 0 ≤ x + σ ∧ x + σ < a) (kC : Col) :
    (nextR a b)^[2 * (b - 1)] (P b x s σ kC) = P b (x + σ) (-s) (nextσ a x σ) cCN := by
  have hk : 2 * (b - 1) = 1 + 1 + (2 * (b - 3) + 1 + 1) := by omega
  have hb3 : ((b - 3 : ℕ) : ℤ) = (b : ℤ) - 3 := by push_cast [Nat.cast_sub (by omega : 3 ≤ b)]; ring
  rw [hk, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply]
  -- the first check and go
  have hog0 : OnGrid a b x (endc b x (-s)) s σ := onGrid_of hb hs hσ hx hx' (by simp)
    (by rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega)
  have hn0 : Ex a b x (endc b x (-s) + s + s) := by
    unfold Ex; rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega
  simp only [Function.iterate_one]
  rw [P, next_check hog0 kC hn0, next_go hog0 _ hn0]
  -- the travel
  rw [iter_step2 hb hs hσ hx hx' (by rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;>
    omega) (b - 3) (by rw [hb3]; rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega)]
  -- the end
  set y := endc b x (-s) + s + ((b - 3 : ℕ) : ℤ) * s with hydef
  have hogE : OnGrid a b x y s σ := onGrid_of hb hs hσ hx hx'
    (by rw [hydef, hb3]; rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega)
    (by rw [hydef, hb3]; rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega)
  have hnE : ¬ Ex a b x (y + s + s) := by
    rw [hydef, hb3]; unfold Ex; rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega
  rw [next_end hogE _ hnE]
  -- the turn
  unfold bflag far nextσ P
  by_cases hc : Ex a b (x + σ) (y + s + (s - σ) / 2) <;>
    by_cases hf : 0 ≤ x + 2 * σ ∧ x + 2 * σ < a <;>
    simp only [hc, hf, ↓reduceIte, and_self]
  · rw [turn_e1_far hogE hc hf]; congr 1
    rw [hydef, hb3] at *; unfold Ex at hc; rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [endc] at * <;> norm_num at * <;> omega
  · rw [turn_e1_near hogE hc]; congr 1
    rw [hydef, hb3] at *; unfold Ex at hc; rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [endc] at * <;> norm_num at * <;> omega
  · rw [turn_e2_far hogE hf]; congr 1
    rw [hydef, hb3] at *; unfold Ex at hc; rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [endc] at * <;> norm_num at * <;> omega
  · rw [turn_e2_near hogE]; congr 1
    rw [hydef, hb3] at *; unfold Ex at hc; rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [endc] at * <;> norm_num at * <;> omega

/-! ### The sweeps, the cycle, the coverage -/

/-- The direction of travel in column `x`: up in the even columns. -/
def sR (x : ℕ) : ℤ := if x % 2 = 0 then 1 else -1

theorem sR_unit (x : ℕ) : sR x = 1 ∨ sR x = -1 := by unfold sR; split_ifs <;> simp

theorem sR_succ (x : ℕ) : sR (x + 1) = -sR x := by
  unfold sR; rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have : (x + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (x + 1) % 2 = 0 := by omega
    simp [h, this]

/-- The length of a pass. -/
def plen (b : ℕ) : ℕ := 2 * (b - 1)

theorem sweep_right {a b : ℕ} (hb : 3 ≤ b) (x : ℕ) (hx : x + 2 ≤ a) :
    (nextR a b)^[x * plen b] (P b 0 1 1 cCN) = P b x (sR x) 1 cCN := by
  induction x with
  | zero => simp [sR]
  | succ x ih =>
    rw [show (x + 1) * plen b = plen b + x * plen b by ring, Function.iterate_add_apply,
      ih (by omega), plen, pass hb (sR_unit x) (Or.inl rfl) (by omega) (by omega)]
    have : nextσ a (x : ℤ) 1 = 1 := by unfold nextσ; rw [if_pos (by omega)]
    rw [this, ← sR_succ]; push_cast; rfl

theorem turnaround {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (nextR a b)^[plen b] (P b ((a - 2 : ℕ) : ℤ) (sR (a - 2)) 1 cCN) =
      P b ((a - 1 : ℕ) : ℤ) (sR (a - 1)) (-1) cCN := by
  rw [plen, pass hb (sR_unit _) (Or.inl rfl) (by omega) (by omega)]
  have h1 : nextσ a ((a - 2 : ℕ) : ℤ) 1 = -1 := by unfold nextσ; rw [if_neg (by omega)]
  have h2 : sR (a - 1) = -sR (a - 2) := by rw [show a - 1 = (a - 2) + 1 by omega, sR_succ]
  rw [h1, h2]; congr 1; push_cast [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_sub (by omega : 1 ≤ a)]
  ring

theorem sweep_left {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (k : ℕ) (hk : k + 2 ≤ a) :
    (nextR a b)^[k * plen b] (P b ((a - 1 : ℕ) : ℤ) (sR (a - 1)) (-1) cCN) =
      P b ((a - 1 - k : ℕ) : ℤ) (sR (a - 1 - k)) (-1) cCN := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * plen b = plen b + k * plen b by ring, Function.iterate_add_apply,
      ih (by omega), plen, pass hb (sR_unit _) (Or.inr rfl) (by omega) (by omega)]
    have h1 : nextσ a ((a - 1 - k : ℕ) : ℤ) (-1) = -1 := by unfold nextσ; rw [if_pos (by omega)]
    have h2 : sR (a - 1 - (k + 1)) = -sR (a - 1 - k) := by
      rw [show a - 1 - k = (a - 1 - (k + 1)) + 1 by omega, sR_succ, neg_neg]
    rw [h1, h2]; congr 1; push_cast [Nat.cast_sub (by omega : k + 1 ≤ a - 1),
      Nat.cast_sub (by omega : k ≤ a - 1), Nat.cast_sub (by omega : 1 ≤ a)]; ring

/-- **The period**: `2(a − 1)` passes of `2(b − 1)` rounds. -/
def per (a b : ℕ) : ℕ := (a - 2) * plen b + plen b + (a - 2) * plen b + plen b

/-- **The run is periodic**: the start of the first pass comes back after `per a b` rounds. -/
theorem cycle {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (nextR a b)^[per a b] (P b 0 1 1 cCN) = P b 0 1 1 cCN := by
  rw [show per a b = plen b + ((a - 2) * plen b + (plen b + (a - 2) * plen b)) by unfold per; ring,
    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    sweep_right hb (a - 2) (by omega), turnaround ha hb, sweep_left ha hb (a - 2) (by omega),
    plen, pass hb (sR_unit _) (Or.inr rfl) (by omega) (by omega)]
  have h0 : a - 1 - (a - 2) = 1 := by omega
  rw [h0]
  have h1 : nextσ a ((1 : ℕ) : ℤ) (-1) = 1 := by unfold nextσ; rw [if_neg (by omega)]; simp
  rw [h1]; simp [sR]

/-- Some robot stands on `p`. -/
def Occ3 (s : RS) (p : ℤ × ℤ) : Prop := s.pA = p ∨ s.pB = p ∨ s.pC = p

theorem cover_pass {a b : ℕ} (hb : 3 ≤ b) {x s σ : ℤ} (hs : s = 1 ∨ s = -1)
    (hσ : σ = 1 ∨ σ = -1) (hx : 0 ≤ x ∧ x < a) (hx' : 0 ≤ x + σ ∧ x + σ < a) (kC : Col)
    {Y : ℤ} (hE : Ex a b x Y) : ∃ j, Occ3 ((nextR a b)^[j] (P b x s σ kC)) (x, Y) := by
  obtain ⟨m, hm, rfl⟩ := TriangularLights.col_index hs hE
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
  · exact ⟨0, Or.inl (by simp [P, tri])⟩
  · exact ⟨0, Or.inr (Or.inl (by simp [P, tri]))⟩
  · refine ⟨2 * (m - 2) + 2, Or.inr (Or.inl ?_)⟩
    have hog0 : OnGrid a b x (endc b x (-s)) s σ := onGrid_of hb hs hσ hx hx' (by simp)
      (by rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega)
    have hn0 : Ex a b x (endc b x (-s) + s + s) := by
      unfold Ex; rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega
    rw [Function.iterate_add_apply, show P b x s σ kC = tri x (endc b x (-s)) s σ cB0 kC from rfl,
      step2 hog0 kC hn0,
      iter_step2 hb hs hσ hx hx' (by rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;>
        omega) (m - 2) (by
          push_cast [Nat.cast_sub (by omega : 2 ≤ m)]
          rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega)]
    simp only [tri, Prod.mk.injEq, true_and]
    push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; ring

/-- **Every node is visited** in the first period. -/
theorem cover {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) {X Y : ℤ} (hE : Ex a b X Y) :
    ∃ n, Occ3 ((nextR a b)^[n] (P b 0 1 1 cCN)) (X, Y) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, X = k := ⟨X.toNat, by have := hE.1; omega⟩
  have hk : k < a := by have := hE.2.1; omega
  rcases Nat.lt_or_ge (k + 1) a with h | h
  · rcases Nat.lt_or_ge (k + 2) a with h2 | h2
    · obtain ⟨j, hj⟩ := cover_pass (a := a) hb (sR_unit k) (Or.inl rfl) (by omega) (by omega) cCN hE
      refine ⟨j + k * plen b, ?_⟩
      rw [Function.iterate_add_apply, sweep_right hb k (by omega)]; exact hj
    · have hk2 : k = a - 2 := by omega
      subst hk2
      obtain ⟨j, hj⟩ := cover_pass (a := a) hb (sR_unit (a - 2)) (Or.inl rfl) (by omega)
        (by omega) cCN hE
      refine ⟨j + (a - 2) * plen b, ?_⟩
      rw [Function.iterate_add_apply, sweep_right hb (a - 2) (by omega)]; exact hj
  · have hk1 : k = a - 1 := by omega
    subst hk1
    obtain ⟨j, hj⟩ := cover_pass (a := a) hb (sR_unit (a - 1)) (Or.inr rfl) (by omega)
      (by omega) cCN hE
    refine ⟨j + (plen b + (a - 2) * plen b), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, sweep_right hb (a - 2) (by omega),
      turnaround ha hb]
    exact hj

theorem iterate_period {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (n k : ℕ) :
    (nextR a b)^[n + k * per a b] (P b 0 1 1 cCN) = (nextR a b)^[n] (P b 0 1 1 cCN) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * per a b = (n + k * per a b) + per a b by ring,
      Function.iterate_add_apply, cycle ha hb, ih]

/-! ### The shapes of the run -/

set_option maxHeartbeats 2000000 in
/-- **The turn**: the triangle at the end of its column starts the next pass. -/
theorem turn_P {a b : ℕ} {x y s σ : ℤ} (h : OnGrid a b x y s σ) (hy : y + s = endc b x s) :
    nextR a b (tri x y s σ (bflag a b x y s σ) (far a x σ)) =
      P b (x + σ) (-s) (nextσ a x σ) cCN := by
  have hs := h.2.1; have hσ := h.2.2.1
  have h' := h
  obtain ⟨hb, -, -, h0, h1, hx⟩ := h'
  unfold bflag far nextσ P
  by_cases hc : Ex a b (x + σ) (y + s + (s - σ) / 2) <;>
    by_cases hf : 0 ≤ x + 2 * σ ∧ x + 2 * σ < a <;>
    simp only [hc, hf, ↓reduceIte, and_self]
  · rw [turn_e1_far h hc hf]; congr 1
    unfold Ex at hc h0 h1; rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [endc] at * <;> norm_num at * <;> omega
  · rw [turn_e1_near h hc]; congr 1
    unfold Ex at hc h0 h1; rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [endc] at * <;> norm_num at * <;> omega
  · rw [turn_e2_far h hf]; congr 1
    unfold Ex at hc h0 h1; rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [endc] at * <;> norm_num at * <;> omega
  · rw [turn_e2_near h]; congr 1
    unfold Ex at hc h0 h1; rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp only [endc] at * <;> norm_num at * <;> omega

/-- **The states of the run**: a triangle on the grid, checking, going, or at the end of its
column with the right flags. -/
inductive Good3 (a b : ℕ) : RS → Prop
  | check (x y s σ : ℤ) (kC : Col) (h : OnGrid a b x y s σ) (hk : kC = cCF ∨ kC = cCN) :
      Good3 a b (tri x y s σ cB0 kC)
  | go (x y s σ : ℤ) (h : OnGrid a b x y s σ) (hn : Ex a b x (y + s + s)) :
      Good3 a b (tri x y s σ cB1 (far a x σ))
  | fin (x y s σ : ℤ) (h : OnGrid a b x y s σ) (hn : ¬ Ex a b x (y + s + s)) :
      Good3 a b (tri x y s σ (bflag a b x y s σ) (far a x σ))

theorem far_cases (a : ℕ) (x σ : ℤ) : far a x σ = cCF ∨ far a x σ = cCN := by
  unfold far; split_ifs <;> simp

theorem good_P {a b : ℕ} (hb : 3 ≤ b) {x s σ : ℤ} (hs : s = 1 ∨ s = -1) (hσ : σ = 1 ∨ σ = -1)
    (hx : 0 ≤ x ∧ x < a) (hx' : 0 ≤ x + σ ∧ x + σ < a) (kC : Col) (hk : kC = cCF ∨ kC = cCN) :
    Good3 a b (P b x s σ kC) :=
  Good3.check _ _ _ _ _ (onGrid_of hb hs hσ hx hx' (by simp)
    (by rcases hs with rfl | rfl <;> simp only [endc] <;> norm_num <;> omega)) hk

theorem Good3.next {a b : ℕ} {r : RS} (h : Good3 a b r) : Good3 a b (nextR a b r) := by
  cases h with
  | check x y s σ kC h hk =>
    by_cases hn : Ex a b x (y + s + s)
    · rw [next_check h kC hn]; exact Good3.go _ _ _ _ h hn
    · rw [next_end h kC hn]; exact Good3.fin _ _ _ _ h hn
  | go x y s σ h hn =>
    rw [next_go h _ hn]
    obtain ⟨hb, hs, hσ, h0, h1, hx⟩ := h
    exact Good3.check _ _ _ _ _ ⟨hb, hs, hσ, h1, hn, hx⟩ (far_cases a x σ)
  | fin x y s σ h hn =>
    obtain ⟨hb, hs, hσ, h0, h1, hx⟩ := h
    have hy : y + s = endc b x s := by
      unfold Ex endc at *; rcases hs with rfl | rfl <;> norm_num at * <;> omega
    rw [turn_P ⟨hb, hs, hσ, h0, h1, hx⟩ hy]
    have hx0 : 0 ≤ x ∧ x < a := ⟨h0.1, h0.2.1⟩
    refine good_P hb (by rcases hs with rfl | rfl <;> simp) ?_ ⟨hx.1, hx.2⟩ ?_ cCN (Or.inr rfl)
    · unfold nextσ; split_ifs <;> rcases hσ with rfl | rfl <;> simp
    · unfold nextσ; split_ifs with hf
      · omega
      · omega

theorem good_run {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (n : ℕ) :
    Good3 a b ((nextR a b)^[n] (P b 0 1 1 cCN)) := by
  induction n with
  | zero => exact good_P hb (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) cCN (Or.inr rfl)
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next

/-! ## C. The program in the engine -/

/-- The six unit vectors. -/
def units : List (ℤ × ℤ) := [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

open Classical in
/-- The colour on a node with one robot (`cIni` if there is none or several). -/
noncomputable def colAt3 (m : Multiset Col) : Col :=
  if h : ∃ k, m = {k} then Classical.choose h else cIni

theorem colAt3_single (k : Col) : colAt3 {k} = k := by
  have h : ∃ k', ({k} : Multiset Col) = {k'} := ⟨k, rfl⟩
  unfold colAt3; rw [dif_pos h]
  exact (Multiset.singleton_inj.1 (Classical.choose_spec h)).symm

/-- The colours of the three roles. -/
def IsA (k : Col) : Prop := k = cA
def IsB (k : Col) : Prop := k = cB0 ∨ k = cB1 ∨ k = cBE1 ∨ k = cBE2
def IsC (k : Col) : Prop := k = cCF ∨ k = cCN

open Classical in
/-- The name of the robot whose colour is in the class `S`, seen beside me (`0` if none). -/
noncomputable def findCol (v : HopView (ℤ × ℤ) Col) (S : Col → Prop) : ℤ × ℤ :=
  if h : ∃ δ : ℤ × ℤ, δ ≠ 0 ∧ ∃ k ∈ v.colours δ, S k then Classical.choose h else 0

open Classical in
/-- **The Compute phase.**  In the first round (`cIni`) the robot takes its role from the number
of other robots whose opposite node is missing (`2`: `A`, `1`: `B`, `0`: `C`).  Afterwards it
finds the three roles by their colours and applies `rule3`. -/
noncomputable def logic3 (v : HopView (ℤ × ℤ) Col) : Col × (ℤ × ℤ) :=
  let own := colAt3 (v.colours 0)
  if own = cIni then
    let cnt := (units.filter (fun δ => decide (v.colours δ ≠ 0) && decide (-δ ∉ v.visible))).length
    (if cnt = 2 then cA else if cnt = 1 then cB0 else cCF, 0)
  else
    let vA := if IsA own then 0 else findCol v IsA
    let vB := if IsB own then 0 else findCol v IsB
    let vC := if IsC own then 0 else findCol v IsC
    rule3 (roleOf own) (colAt3 (v.colours vB)) (colAt3 (v.colours vC)) (vB - vA) (vC - vA)
      (fun z => decide (z ∈ v.visible))

/-- **The program**: three robots on `(0, 0)`, `(0, 1)`, `(1, 0)`, eight colours, **one state**. -/
noncomputable def triProgram : TriRobotProgram 8 1 where
  robots := 3
  initPos _ _ _ _ i := if i.val = 0 then (⟨0, by omega⟩, ⟨0, by omega⟩)
    else if i.val = 1 then (⟨0, by omega⟩, ⟨1, by omega⟩) else (⟨1, by omega⟩, ⟨0, by omega⟩)
  init := 0
  initLight := cIni
  compute _ _ st v := (st, (logic3 v).1, .step (logic3 v).2)
  stopped _ := False
  staysWhenStopped _ _ _ _ h := h.elim

/-- **The algorithm**: three robots, eight colours, one state. -/
noncomputable def triAlg : TriRobotAlgorithm := ⟨8, 1, triProgram⟩

/-- `rule3` reads the nodes `t`, `c` and `c − t` only. -/
theorem rule3_congr (r : Role) (kB kC : Col) (t c : ℤ × ℤ) (E E' : ℤ × ℤ → Bool)
    (h1 : E t = E' t) (h2 : E c = E' c) (h3 : E (c - t) = E' (c - t)) :
    rule3 r kB kC t c E = rule3 r kB kC t c E' := by
  unfold rule3 flagC; simp only [h1, h2, h3]

/-- The three outputs of a round take three different roles. -/
theorem roles_distinct (kB kC : Col) (t c : ℤ × ℤ) (EA EB EC : ℤ × ℤ → Bool) :
    roleOf (rule3 .rA kB kC t c EA).1 = .rA ∧ roleOf (rule3 .rB kB kC t c EB).1 = .rB ∧
      roleOf (rule3 .rC kB kC t c EC).1 = .rC ∨
    roleOf (rule3 .rA kB kC t c EA).1 = .rB ∧ roleOf (rule3 .rB kB kC t c EB).1 = .rA ∧
      roleOf (rule3 .rC kB kC t c EC).1 = .rC ∨
    roleOf (rule3 .rA kB kC t c EA).1 = .rC ∧ roleOf (rule3 .rB kB kC t c EB).1 = .rA ∧
      roleOf (rule3 .rC kB kC t c EC).1 = .rB := by
  unfold rule3 flagC
  split_ifs <;> simp [roleOf, cA, cB0, cB1, cBE1, cBE2, cCF, cCN]

/-! ### What a robot sees -/

section view3

variable {a b : ℕ} (adv : Fin 3 → TriFrame) (cfg : Fin 3 → (Fin a × Fin b) × Col) (i : Fin 3)

theorem dist_le_one_of {p q : Fin a × Fin b} (h : hexNorm (triAxial q - triAxial p) ≤ 1) :
    (triGraph a b).dist p q ≤ 1 := by
  rcases Nat.lt_or_ge (hexNorm (triAxial q - triAxial p)) 1 with h0 | h0
  · have : triAxial q - triAxial p = 0 := (hexNorm_zero_iff _).1 (by omega)
    rw [triAxial_injective a b (sub_eq_zero.1 this)]; simp
  · have hA : (triGraph a b).Adj p q := by show hexNorm _ = 1; omega
    have := SimpleGraph.dist_le hA.toWalk
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this; omega

/-- With every robot within distance one, the colours at a name are those of the robots with
that name. -/
theorem view3_colours (hnear : ∀ j, hexNorm (triAxial (cfg j).1 - triAxial (cfg i).1) ≤ 1)
    (δ : ℤ × ℤ) :
    (triView a b 1 adv cfg i).colours δ =
      ((Finset.univ.filter (fun j => (adv i).fwd (triAxial (cfg j).1 - triAxial (cfg i).1) = δ)).val).map
        (fun j => (cfg j).2) := by
  simp only [triView]
  congr 2
  ext j; simp [dist_le_one_of (hnear j)]

theorem view3_single (hnear : ∀ j, hexNorm (triAxial (cfg j).1 - triAxial (cfg i).1) ≤ 1)
    (hinj : Function.Injective (fun j => (cfg j).1)) (j : Fin 3) :
    (triView a b 1 adv cfg i).colours ((adv i).fwd (triAxial (cfg j).1 - triAxial (cfg i).1)) =
      {(cfg j).2} := by
  rw [view3_colours adv cfg i hnear]
  have : Finset.univ.filter (fun k => (adv i).fwd (triAxial (cfg k).1 - triAxial (cfg i).1) =
      (adv i).fwd (triAxial (cfg j).1 - triAxial (cfg i).1)) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have := fwd_injective _ h
      exact hinj (triAxial_injective a b (by simpa using this))
    · rintro rfl; rfl
  rw [this]; simp

theorem view3_zero (hnear : ∀ j, hexNorm (triAxial (cfg j).1 - triAxial (cfg i).1) ≤ 1)
    (δ : ℤ × ℤ) (h : ∀ j, (adv i).fwd (triAxial (cfg j).1 - triAxial (cfg i).1) ≠ δ) :
    (triView a b 1 adv cfg i).colours δ = 0 := by
  rw [view3_colours adv cfg i hnear]
  have : Finset.univ.filter (fun k => (adv i).fwd (triAxial (cfg k).1 - triAxial (cfg i).1) = δ) = ∅ := by
    ext k; simp [h k]
  rw [this]; simp

theorem own_colour3 (hnear : ∀ j, hexNorm (triAxial (cfg j).1 - triAxial (cfg i).1) ≤ 1)
    (hinj : Function.Injective (fun j => (cfg j).1)) :
    colAt3 ((triView a b 1 adv cfg i).colours 0) = (cfg i).2 := by
  have := view3_single adv cfg i hnear hinj i
  rw [sub_self, TriFrame.fwd_zero] at this
  rw [this, colAt3_single]

/-- The robot of a colour class is found at its name. -/
theorem findCol_eq (hnear : ∀ j, hexNorm (triAxial (cfg j).1 - triAxial (cfg i).1) ≤ 1)
    (hinj : Function.Injective (fun j => (cfg j).1)) (S : Col → Prop) (j : Fin 3) (hji : j ≠ i)
    (hS : S (cfg j).2) (huniq : ∀ k, S (cfg k).2 → k = j) :
    findCol (triView a b 1 adv cfg i) S = (adv i).fwd (triAxial (cfg j).1 - triAxial (cfg i).1) := by
  have hnz : (adv i).fwd (triAxial (cfg j).1 - triAxial (cfg i).1) ≠ 0 := by
    intro h
    have := fwd_injective _ (h.trans (TriFrame.fwd_zero _).symm)
    exact hji (hinj (triAxial_injective a b (sub_eq_zero.1 this)))
  have hex : ∃ δ : ℤ × ℤ, δ ≠ 0 ∧ ∃ k ∈ (triView a b 1 adv cfg i).colours δ, S k :=
    ⟨_, hnz, (cfg j).2, by rw [view3_single adv cfg i hnear hinj j]; simp, hS⟩
  unfold findCol; rw [dif_pos hex]
  obtain ⟨h1, k, hk, hSk⟩ := Classical.choose_spec hex
  by_contra hne
  by_cases hall : ∀ m, (adv i).fwd (triAxial (cfg m).1 - triAxial (cfg i).1) ≠ Classical.choose hex
  · rw [view3_zero adv cfg i hnear _ hall] at hk; simp at hk
  · push_neg at hall
    obtain ⟨m, hm⟩ := hall
    rw [← hm, view3_single adv cfg i hnear hinj m, Multiset.mem_singleton] at hk
    subst hk
    have := huniq m hSk
    subst this
    exact hne hm.symm

theorem visible_unit3 (Q : ℤ × ℤ) (hQ : hexNorm Q = 1) :
    (adv i).fwd Q ∈ (triView a b 1 adv cfg i).visible ↔
      TriangularLights.ExN a b (triAxial (cfg i).1 + Q) := by
  unfold TriangularLights.ExN
  rw [← exists_node_iff]
  constructor
  · rintro ⟨w, -, hw⟩
    refine ⟨w, ?_⟩
    have := fwd_injective _ hw
    rw [Prod.mk.eta, ← this]; abel
  · rintro ⟨w, hw⟩
    rw [Prod.mk.eta] at hw
    exact ⟨w, dist_le_one_of (by rw [hw]; simp [hQ]), by rw [hw]; congr 1; abel⟩

end view3

/-! ### One round of the program is one step of the abstract run -/

/-- The node of a role. -/
def posR (r : RS) : Role → ℤ × ℤ
  | .rA => r.pA
  | .rB => r.pB
  | .rC => r.pC

/-- The colour of a role. -/
def colR (r : RS) : Role → Col
  | .rA => cA
  | .rB => r.kB
  | .rC => r.kC

/-- **The configuration and the abstract state agree**: every robot stands on the node of the role
its colour tells and shows that role's colour, and every role is taken. -/
def Corr3 {a b : ℕ} (cfg : Fin 3 → ((Fin a × Fin b) × Col) × Fin 1) (r : RS) : Prop :=
  (∀ i, triAxial (cfg i).1.1 = posR r (roleOf (cfg i).1.2) ∧
    (cfg i).1.2 = colR r (roleOf (cfg i).1.2)) ∧ ∀ R, ∃ i, roleOf (cfg i).1.2 = R

theorem good_facts {a b : ℕ} {r : RS} (h : Good3 a b r) :
    IsB r.kB ∧ IsC r.kC ∧ hexNorm (r.pB - r.pA) = 1 ∧ hexNorm (r.pC - r.pA) = 1 ∧
      hexNorm (r.pC - r.pB) = 1 ∧ TriangularLights.ExN a b r.pA ∧ TriangularLights.ExN a b r.pB ∧
      TriangularLights.ExN a b r.pC := by
  have geo : ∀ x y s σ : ℤ, OnGrid a b x y s σ →
      hexNorm ((x, y + s) - (x, y)) = 1 ∧ hexNorm ((x, y) + cvec s σ - (x, y)) = 1 ∧
      hexNorm ((x, y) + cvec s σ - (x, y + s)) = 1 ∧ TriangularLights.ExN a b (x, y) ∧
      TriangularLights.ExN a b (x, y + s) ∧ TriangularLights.ExN a b ((x, y) + cvec s σ) := by
    intro x y s σ ⟨hb, hs, hσ, h0, h1, hx⟩
    unfold TriangularLights.ExN Ex at *
    rcases hs with rfl | rfl <;> rcases hσ with rfl | rfl <;>
      simp [cvec, hexNorm] at * <;> omega
  cases h with
  | check x y s σ kC h hk =>
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo x y s σ h
    exact ⟨Or.inl rfl, hk, g1, g2, g3, g4, g5, g6⟩
  | go x y s σ h hn =>
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo x y s σ h
    exact ⟨Or.inr (Or.inl rfl), far_cases a x σ, g1, g2, g3, g4, g5, g6⟩
  | fin x y s σ h hn =>
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo x y s σ h
    refine ⟨?_, far_cases a x σ, g1, g2, g3, g4, g5, g6⟩
    unfold bflag; split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem roleOf_A (k : Col) : roleOf k = .rA ↔ k = cA := by
  unfold roleOf; split_ifs with h1 h2 <;> simp_all

theorem isA_iff (k : Col) : IsA k ↔ roleOf k = .rA := by rw [roleOf_A]; rfl

theorem isB_iff (k : Col) (hk : k ≠ cIni) : IsB k ↔ roleOf k = .rB := by
  unfold IsB roleOf; fin_cases k <;> simp_all [cA, cB0, cB1, cBE1, cBE2, cCF, cCN, cIni]

theorem isC_iff (k : Col) : IsC k ↔ roleOf k = .rC := by
  unfold IsC roleOf; fin_cases k <;> simp [cA, cB0, cB1, cBE1, cBE2, cCF, cCN]

theorem colR_ne_ini {a b : ℕ} {r : RS} (h : Good3 a b r) (R : Role) : colR r R ≠ cIni := by
  obtain ⟨hB, hC, -⟩ := good_facts h
  cases R <;> simp only [colR]
  · decide
  · rcases hB with h | h | h | h <;> rw [h] <;> decide
  · rcases hC with h | h <;> rw [h] <;> decide

theorem roleOf_colR {a b : ℕ} {r : RS} (h : Good3 a b r) (R : Role) : roleOf (colR r R) = R := by
  obtain ⟨hB, hC, -⟩ := good_facts h
  cases R <;> simp only [colR]
  · decide
  · rcases hB with h | h | h | h <;> rw [h] <;> decide
  · rcases hC with h | h <;> rw [h] <;> decide

/-- The move of a rule is zero or a unit vector. -/
theorem rule3_move (R : Role) (kB kC : Col) (t c : ℤ × ℤ) (E : ℤ × ℤ → Bool) (ht : hexNorm t = 1)
    (hc : hexNorm c = 1) (hct : hexNorm (c - t) = 1) :
    (rule3 R kB kC t c E).2 = 0 ∨ hexNorm (rule3 R kB kC t c E).2 = 1 := by
  unfold rule3
  split_ifs <;> cases R <;> simp [hexNorm_neg, ht, hc, hct]

theorem pick_self (oA oB oC : Out)
    (h : roleOf oA.1 = .rA ∧ roleOf oB.1 = .rB ∧ roleOf oC.1 = .rC ∨
      roleOf oA.1 = .rB ∧ roleOf oB.1 = .rA ∧ roleOf oC.1 = .rC ∨
      roleOf oA.1 = .rC ∧ roleOf oB.1 = .rA ∧ roleOf oC.1 = .rB) :
    pick (roleOf oA.1) oA oB oC = oA ∧ pick (roleOf oB.1) oA oB oC = oB ∧
      pick (roleOf oC.1) oA oB oC = oC := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [pick, h1, h2, h3]

theorem pick_roles (oA oB oC : Out)
    (h : roleOf oA.1 = .rA ∧ roleOf oB.1 = .rB ∧ roleOf oC.1 = .rC ∨
      roleOf oA.1 = .rB ∧ roleOf oB.1 = .rA ∧ roleOf oC.1 = .rC ∨
      roleOf oA.1 = .rC ∧ roleOf oB.1 = .rA ∧ roleOf oC.1 = .rB) (R : Role) :
    roleOf (pick R oA oB oC).1 = R := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> cases R <;> simp [pick, h1, h2, h3]

/-- A robot that names the zero vector stays. -/
theorem move_zero3 {a b φ : ℕ} {C : Type*} (adv : Fin 3 → TriFrame)
    (cfg : Fin 3 → (Fin a × Fin b) × C) (i : Fin 3) :
    (Graphs.triSystem a b φ C 3).move adv cfg i (.step ((adv i).fwd 0)) = (cfg i).1 := by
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
      have : Classical.choose hw = (cfg i).1 := triAxial_injective a b (sub_eq_zero.1 h0)
      rw [this] at h
      exact (triGraph a b).loopless.irrefl _ h
    · exact (triGraph a b).loopless.irrefl _ h

local notation "TSys3" w => Assemble.GraphRobots.triSystem (TriRobotInstance.a w)
  (TriRobotInstance.b w) 1 Col triProgram.robots
local notation "TAlg3" w => triProgram.toAlgorithm (TriRobotInstance.a w) (TriRobotInstance.b w) 1

open Classical in
theorem step_corr3 (w : TriRobotInstance) (adv : Fin 3 → TriFrame)
    (cfg : Fin 3 → ((Fin w.a × Fin w.b) × Col) × Fin 1) (r : RS)
    (hg : Good3 w.a w.b r) (hg' : Good3 w.a w.b (nextR w.a w.b r)) (hc : Corr3 cfg r) :
    Corr3 (step (TSys3 w) (TAlg3 w) Set.univ adv cfg) (nextR w.a w.b r) := by
  obtain ⟨hB, hC, htn, hcn, hctn, hEA, hEB, hEC⟩ := good_facts hg
  obtain ⟨hpos, hsurj⟩ := hc
  set rol : Fin 3 → Role := fun i => roleOf (cfg i).1.2 with hrol
  have hcard : Fintype.card (Fin 3) = Fintype.card Role := rfl
  have hbij : Function.Bijective rol :=
    (Fintype.bijective_iff_surjective_and_card rol).2 ⟨hsurj, hcard⟩
  -- the roles' nodes are distinct
  have hne : ∀ R R' : Role, R ≠ R' → posR r R ≠ posR r R' := by
    have h1 : r.pA ≠ r.pB := fun h => by rw [h, sub_self] at htn; simp [hexNorm] at htn
    have h2 : r.pA ≠ r.pC := fun h => by rw [h, sub_self] at hcn; simp [hexNorm] at hcn
    have h3 : r.pB ≠ r.pC := fun h => by rw [h, sub_self] at hctn; simp [hexNorm] at hctn
    intro R R' hRR'
    cases R <;> cases R' <;> simp only [posR] <;>
      first | exact (hRR' rfl).elim | assumption | exact Ne.symm ‹_›
  have hinj : Function.Injective (fun j => (cfg j).1.1) := by
    intro j k hjk
    apply hbij.1
    by_contra hd
    apply hne _ _ hd
    rw [← (hpos j).1, ← (hpos k).1]
    exact congrArg triAxial hjk
  have hsym : ∀ u v : ℤ × ℤ, hexNorm (u - v) = hexNorm (v - u) := fun u v => by
    rw [← hexNorm_neg, neg_sub]
  have h00 : hexNorm (0 : ℤ × ℤ) ≤ 1 := by decide
  have hrr : ∀ R R' : Role, hexNorm (posR r R' - posR r R) ≤ 1 := by
    intro R R'
    cases R <;> cases R' <;> simp only [posR, sub_self] <;>
      first | exact h00 | omega | (rw [hsym]; omega)
  have hnear : ∀ i j, hexNorm (triAxial (cfg j).1.1 - triAxial (cfg i).1.1) ≤ 1 := by
    intro i j
    rw [(hpos i).1, (hpos j).1]; exact hrr _ _
  -- the outputs of the abstract round
  set t := r.pB - r.pA with ht
  set c := r.pC - r.pA with hcdef
  have hct : c - t = r.pC - r.pB := by rw [ht, hcdef]; abel
  set ER : Role → ℤ × ℤ → Bool := fun R z => TriangularLights.ExP w.a w.b (posR r R + z) with hER
  set oR : Role → Out := fun R => ((rule3 R r.kB r.kC t c (ER R)).1,
    posR r R + (rule3 R r.kB r.kC t c (ER R)).2) with hoR
  have hdist := roles_distinct r.kB r.kC t c (ER .rA) (ER .rB) (ER .rC)
  have hself := pick_self (oR .rA) (oR .rB) (oR .rC) hdist
  have hroles := pick_roles (oR .rA) (oR .rB) (oR .rC) hdist
  have hnext : nextR w.a w.b r = ⟨(pick .rA (oR .rA) (oR .rB) (oR .rC)).2,
      (pick .rB (oR .rA) (oR .rB) (oR .rC)).2, (pick .rC (oR .rA) (oR .rB) (oR .rC)).2,
      (pick .rB (oR .rA) (oR .rB) (oR .rC)).1, (pick .rC (oR .rA) (oR .rB) (oR .rC)).1⟩ := rfl
  -- what each robot computes
  have hlogic : ∀ i, logic3 (triView w.a w.b 1 adv (fun j => (cfg j).1) i) =
      ((oR (rol i)).1, (adv i).fwd (rule3 (rol i) r.kB r.kC t c (ER (rol i))).2) := by
    intro i
    have hn := hnear i
    have hown : colAt3 ((triView w.a w.b 1 adv (fun j => (cfg j).1) i).colours 0) = colR r (rol i) :=
      (own_colour3 adv (fun j => (cfg j).1) i hn hinj).trans (hpos i).2
    have hnini : colR r (rol i) ≠ cIni := colR_ne_ini hg _
    -- the names of the three roles
    have hfind : ∀ R : Role, ∀ S : Col → Prop, (∀ k, k ≠ cIni → (S k ↔ roleOf k = R)) →
        (if S (colR r (rol i)) then (0 : ℤ × ℤ) else findCol (triView w.a w.b 1 adv
          (fun j => (cfg j).1) i) S) = (adv i).fwd (posR r R - posR r (rol i)) := by
      intro R S hS
      obtain ⟨j, hj⟩ := hsurj R
      by_cases hR : rol i = R
      · rw [if_pos ((hS _ hnini).2 (by rw [roleOf_colR hg]; exact hR)), hR, sub_self,
          TriFrame.fwd_zero]
      · rw [if_neg (fun h => hR (by rw [← roleOf_colR hg (rol i)]; exact (hS _ hnini).1 h))]
        have hji : j ≠ i := fun h => hR (by rw [← hj, ← h])
        rw [findCol_eq adv (fun j => (cfg j).1) i hn hinj S j hji
          ((hS _ (by rw [(hpos j).2]; exact colR_ne_ini hg _)).2 hj) (fun k hk => by
            apply hbij.1
            show rol k = rol j
            rw [show rol j = R from hj]
            exact (hS _ (by rw [(hpos k).2]; exact colR_ne_ini hg _)).1 hk)]
        show (adv i).fwd (triAxial (cfg j).1.1 - triAxial (cfg i).1.1) = _
        rw [(hpos i).1, (hpos j).1, show roleOf (cfg j).1.2 = R from hj]
    have hvA := hfind .rA IsA (fun k _ => isA_iff k)
    have hvB := hfind .rB IsB (fun k hk => isB_iff k hk)
    have hvC := hfind .rC IsC (fun k _ => isC_iff k)
    -- the colours seen at the names of B and C
    have hcolat : ∀ R, colAt3 ((triView w.a w.b 1 adv (fun j => (cfg j).1) i).colours
        ((adv i).fwd (posR r R - posR r (rol i)))) = colR r R := by
      intro R
      obtain ⟨j, hj⟩ := hsurj R
      have := view3_single adv (fun j => (cfg j).1) i hn hinj j
      rw [(hpos i).1, (hpos j).1, show roleOf (cfg j).1.2 = R from hj] at this
      rw [this, colAt3_single, (hpos j).2, show roleOf (cfg j).1.2 = R from hj]
    unfold logic3
    rw [hown, if_neg hnini, roleOf_colR hg, hvA, hvB, hvC]
    dsimp only
    rw [hcolat .rB, hcolat .rC]
    simp only [colR]
    rw [← fwd_sub, ← fwd_sub, show posR r .rB - posR r (rol i) - (posR r .rA - posR r (rol i)) = t by
      simp only [posR, ht]; abel, show posR r .rC - posR r (rol i) - (posR r .rA - posR r (rol i)) = c by
      simp only [posR, hcdef]; abel]
    rw [rule3_congr _ _ _ _ _ _ (fun z => ER (rol i) ((adv i).bwd z))
      (by
        have hv := visible_unit3 adv (fun j => (cfg j).1) i t htn
        have hp : TriangularLights.ExN w.a w.b (triAxial (cfg i).1.1 + t) ↔
            Ex w.a w.b (posR r (rol i) + t).1 (posR r (rol i) + t).2 := by
          rw [(hpos i).1]; exact Iff.rfl
        simp only [hER, TriangularLights.ExP, TriFrame.bwd_fwd, decide_eq_decide]
        exact hv.trans hp)
      (by
        have hv := visible_unit3 adv (fun j => (cfg j).1) i c hcn
        have hp : TriangularLights.ExN w.a w.b (triAxial (cfg i).1.1 + c) ↔
            Ex w.a w.b (posR r (rol i) + c).1 (posR r (rol i) + c).2 := by
          rw [(hpos i).1]; exact Iff.rfl
        simp only [hER, TriangularLights.ExP, TriFrame.bwd_fwd, decide_eq_decide]
        exact hv.trans hp)
      (by
        have hv := visible_unit3 adv (fun j => (cfg j).1) i (c - t) (by rw [hct]; exact hctn)
        have hp : TriangularLights.ExN w.a w.b (triAxial (cfg i).1.1 + (c - t)) ↔
            Ex w.a w.b (posR r (rol i) + (c - t)).1 (posR r (rol i) + (c - t)).2 := by
          rw [(hpos i).1]; exact Iff.rfl
        simp only [hER, TriangularLights.ExP, ← fwd_sub, TriFrame.bwd_fwd, decide_eq_decide]
        exact hv.trans hp)]
    rw [rule3_fwd]
  -- the new state, role by role
  have hposN : ∀ R', posR (nextR w.a w.b r) R' = (pick R' (oR .rA) (oR .rB) (oR .rC)).2 := by
    intro R'; cases R' <;> rfl
  have hcolN : ∀ R', colR (nextR w.a w.b r) R' = (pick R' (oR .rA) (oR .rB) (oR .rC)).1 := by
    intro R'; cases R'
    · show cA = _
      exact ((roleOf_A _).1 (hroles .rA)).symm
    · rfl
    · rfl
  have hpickself : ∀ R, pick (roleOf (oR R).1) (oR .rA) (oR .rB) (oR .rC) = oR R := by
    intro R; cases R
    · exact hself.1
    · exact hself.2.1
    · exact hself.2.2
  obtain ⟨-, -, -, -, -, hEA', hEB', hEC'⟩ := good_facts hg'
  have hexN : ∀ R', TriangularLights.ExN w.a w.b (posR (nextR w.a w.b r) R') := by
    intro R'; cases R'
    · exact hEA'
    · exact hEB'
    · exact hEC'
  refine ⟨fun i => ?_, fun R' => ?_⟩
  · set R := rol i with hRdef
    have hout : (TAlg3 w).compute (cfg i).2 ((TSys3 w).look adv (fun j => (cfg j).1) i) =
        ((cfg i).2, (oR R).1, .step ((adv i).fwd (rule3 R r.kB r.kC t c (ER R)).2)) := by
      show ((cfg i).2, (logic3 (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).1,
        RobotAct.step (logic3 (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).2) = _
      rw [hlogic i]; rfl
    have hcol : (step (TSys3 w) (TAlg3 w) Set.univ adv cfg i).1.2 = (oR R).1 := by
      rw [step_active_light (TSys3 w) (TAlg3 w) Set.univ adv cfg (Set.mem_univ i), hout]
    rw [hcol]
    have hpk := hpickself R
    refine ⟨?_, by rw [hcolN, hpk]⟩
    rw [hposN, hpk, step_active_position (TSys3 w) (TAlg3 w) Set.univ adv cfg (Set.mem_univ i), hout]
    set m := (rule3 R r.kB r.kC t c (ER R)).2 with hm
    rcases rule3_move R r.kB r.kC t c (ER R) htn hcn (by rw [hct]; exact hctn) with h0 | h1
    · rw [← hm] at h0
      rw [h0]
      have := move_zero3 (φ := 1) adv (fun j => (cfg j).1) i
      refine (congrArg triAxial this).trans ?_
      show triAxial (cfg i).1.1 = posR r R + m
      rw [h0, add_zero, (hpos i).1]
    · rw [← hm] at h1
      have hex := hexN (roleOf (oR R).1)
      rw [hposN, hpk] at hex
      obtain ⟨T, hT⟩ := (exists_node_iff w.a w.b (posR r R + m).1 (posR r R + m).2).2 hex
      rw [Prod.mk.eta] at hT
      have hTm : triAxial T - triAxial (cfg i).1.1 = m := by rw [hT, (hpos i).1]; abel
      have hadjT : (triGraph w.a w.b).Adj (cfg i).1.1 T := by
        show hexNorm (triAxial T - triAxial (cfg i).1.1) = 1
        rw [hTm]; exact h1
      have := move_target (φ := 1) adv (fun j => (cfg j).1) i ((adv i).fwd m) T hadjT (by rw [hTm])
      refine (congrArg triAxial this).trans ?_
      rw [hT]
  · -- every role is taken
    have : ∃ R0, roleOf (oR R0).1 = R' := by
      rcases hdist with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> cases R' <;>
        first | exact ⟨.rA, h1⟩ | exact ⟨.rB, h2⟩ | exact ⟨.rC, h3⟩
    obtain ⟨R0, hR0⟩ := this
    obtain ⟨i, hi⟩ := hsurj R0
    refine ⟨i, ?_⟩
    have hout : (TAlg3 w).compute (cfg i).2 ((TSys3 w).look adv (fun j => (cfg j).1) i) =
        ((cfg i).2, (oR (rol i)).1, .step ((adv i).fwd (rule3 (rol i) r.kB r.kC t c (ER (rol i))).2)) := by
      show ((cfg i).2, (logic3 (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).1,
        RobotAct.step (logic3 (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).2) = _
      rw [hlogic i]; rfl
    rw [step_active_light (TSys3 w) (TAlg3 w) Set.univ adv cfg (Set.mem_univ i), hout]
    show roleOf (oR (rol i)).1 = R'
    rw [show rol i = R0 from hi, hR0]

/-! ### The first round -/

/-- Every frame permutes the six unit vectors (read backwards). -/
theorem units_perm_bwd (f : TriFrame) : (units.map f.bwd).Perm units := by
  obtain ⟨n, m⟩ := f
  fin_cases n <;> cases m <;> decide

/-- A count over the unit vectors is the same in every frame. -/
theorem count_frame (f : TriFrame) (P : ℤ × ℤ → Bool) :
    (units.filter (fun δ => P (f.bwd δ))).length = (units.filter P).length := by
  have h1 := (units_perm_bwd f).filter P
  rw [← h1.length_eq, List.filter_map, List.length_map]
  rfl

theorem units_unit (δ : ℤ × ℤ) (h : δ ∈ units) : hexNorm δ = 1 := by
  simp only [units, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

open Classical in
/-- The count of the first round, read globally: the robots at a unit displacement whose opposite
node is missing. -/
theorem ini_count {a b : ℕ} (adv : Fin 3 → TriFrame) (cfg : Fin 3 → (Fin a × Fin b) × Col)
    (i : Fin 3) (hnear : ∀ j, hexNorm (triAxial (cfg j).1 - triAxial (cfg i).1) ≤ 1) :
    (units.filter (fun δ => decide ((triView a b 1 adv cfg i).colours δ ≠ 0) &&
        decide (-δ ∉ (triView a b 1 adv cfg i).visible))).length =
      (units.filter (fun δ => decide (∃ j, triAxial (cfg j).1 - triAxial (cfg i).1 = δ) &&
        decide (¬ TriangularLights.ExN a b (triAxial (cfg i).1 - δ)))).length := by
  rw [← count_frame (adv i) (fun δ => decide (∃ j, triAxial (cfg j).1 - triAxial (cfg i).1 = δ) &&
    decide (¬ TriangularLights.ExN a b (triAxial (cfg i).1 - δ)))]
  congr 1
  apply List.filter_congr
  intro δ hδ
  have hu := units_unit δ hδ
  have hu' : hexNorm ((adv i).bwd δ) = 1 := by
    rw [← TriFrame.hexNorm_fwd (adv i), TriFrame.fwd_bwd]; exact hu
  congr 1
  · rw [decide_eq_decide]
    rw [view3_colours adv cfg i hnear]
    simp only [ne_eq, Multiset.map_eq_zero, Finset.val_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies, not_forall, not_not]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by rw [← hj, TriFrame.bwd_fwd]⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by rw [hj, TriFrame.fwd_bwd]⟩
  · rw [decide_eq_decide]
    have := visible_unit3 adv cfg i (-(adv i).bwd δ) (by rw [hexNorm_neg]; exact hu')
    rw [fwd_neg, TriFrame.fwd_bwd, ← sub_eq_add_neg] at this
    exact not_congr this

open Classical in
/-- **The first round**: the three robots take their roles (`A`, `B`, `C` by the counts `2`, `1`,
`0`) and do not move. -/
theorem round0_corr3 (w : TriRobotInstance) (adv : Fin 3 → TriFrame) :
    Corr3 (step (TSys3 w) (TAlg3 w) Set.univ adv (startDesignated triProgram w 1))
      (P w.b 0 1 1 cCF) := by
  set cfg := startDesignated triProgram w 1 with hcfg
  have ha := w.ha
  have hb := w.hb
  have hax : ∀ j : Fin 3, triAxial (cfg j).1.1 =
      if j.val = 0 then (0, 0) else if j.val = 1 then (0, 1) else (1, 0) := by
    intro j
    fin_cases j <;> simp [hcfg, startDesignated, Assumptions.Model.Topology.Triangular.startConfig,
      initialConfiguration, Assumptions.Engine.Start.Designated.meaning,
      triProgram, triAxial]
  have hcol : ∀ j : Fin 3, (cfg j).1.2 = cIni := fun j => rfl
  have hinj : Function.Injective (fun j => (cfg j).1.1) := by
    intro j k hjk
    have := congrArg triAxial hjk
    simp only at this
    rw [hax j, hax k] at this
    fin_cases j <;> fin_cases k <;> simp_all
  have hnear : ∀ i j, hexNorm (triAxial (cfg j).1.1 - triAxial (cfg i).1.1) ≤ 1 := by
    intro i j; rw [hax i, hax j]; fin_cases i <;> fin_cases j <;> decide
  have e1 : ¬ Ex w.a w.b (-1) 0 := by unfold Ex; omega
  have e2 : ¬ Ex w.a w.b 0 (-1) := by unfold Ex; omega
  have e3 : Ex w.a w.b 0 2 := by unfold Ex; omega
  have e4 : ¬ Ex w.a w.b (-1) 2 := by unfold Ex; omega
  have e5 : Ex w.a w.b 2 0 := by unfold Ex; norm_num; omega
  have e6 : Ex w.a w.b 2 (-1) := by unfold Ex; norm_num; omega
  -- the output of the first round, robot by robot
  have hout : ∀ i : Fin 3, logic3 (triView w.a w.b 1 adv (fun j => (cfg j).1) i) =
      (if i.val = 0 then cA else if i.val = 1 then cB0 else cCF, 0) := by
    intro i
    unfold logic3
    rw [own_colour3 adv (fun j => (cfg j).1) i (hnear i) hinj, hcol, if_pos rfl,
      ini_count adv (fun j => (cfg j).1) i (hnear i)]
    have p0 : triAxial (cfg (0 : Fin 3)).1.1 = (0, 0) := hax 0
    have p1 : triAxial (cfg (1 : Fin 3)).1.1 = (0, 1) := hax 1
    have p2 : triAxial (cfg (2 : Fin 3)).1.1 = (1, 0) := hax 2
    fin_cases i <;>
      simp only [units, List.filter_cons, List.filter_nil, TriangularLights.ExN, Fin.exists_fin_succ,
        Fin.exists_fin_zero, Fin.isValue] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
      norm_num [p0, p1, p2, e1, e2, e3, e4, e5, e6, Prod.ext_iff]
  refine ⟨fun i => ?_, fun R => ?_⟩
  · have hl := step_active_light (TSys3 w) (TAlg3 w) Set.univ adv cfg (Set.mem_univ i)
    have hp := step_active_position (TSys3 w) (TAlg3 w) Set.univ adv cfg (Set.mem_univ i)
    have hc : (TAlg3 w).compute (cfg i).2 ((TSys3 w).look adv (fun j => (cfg j).1) i) =
        ((cfg i).2, (if i.val = 0 then cA else if i.val = 1 then cB0 else cCF),
          .step ((adv i).fwd 0)) := by
      show ((cfg i).2, (logic3 (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).1,
        RobotAct.step (logic3 (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).2) = _
      rw [hout i, TriFrame.fwd_zero]; rfl
    rw [hc] at hl hp
    rw [hl, hp]
    refine ⟨(congrArg triAxial (move_zero3 (φ := 1) adv (fun j => (cfg j).1) i)).trans ?_, ?_⟩
    · show triAxial (cfg i).1.1 = _
      rw [hax i]
      fin_cases i <;> simp [roleOf, posR, P, tri, cvec, TriangularLights.endc, cA, cB0, cCF, cCN]
    · fin_cases i <;> simp [roleOf, colR, P, tri, cA, cB0, cCF, cCN]
  · have hl : ∀ i, (step (TSys3 w) (TAlg3 w) Set.univ adv cfg i).1.2 =
        (if i.val = 0 then cA else if i.val = 1 then cB0 else cCF) := by
      intro i
      rw [step_active_light (TSys3 w) (TAlg3 w) Set.univ adv cfg (Set.mem_univ i)]
      show (logic3 (triView w.a w.b 1 adv (fun j => (cfg j).1) i)).1 = _
      rw [hout i]
    cases R
    · exact ⟨0, by erw [hl ⟨0, by show 0 < 3; omega⟩]; rfl⟩
    · exact ⟨1, by erw [hl ⟨1, by show 1 < 3; omega⟩]; rfl⟩
    · exact ⟨2, by erw [hl ⟨2, by show 2 < 3; omega⟩]; rfl⟩

/-! ## D. The program explores every triangular grid perpetually, in every frame -/

theorem good_runF {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (n : ℕ) :
    Good3 a b ((nextR a b)^[n] (P b 0 1 1 cCF)) := by
  induction n with
  | zero => exact good_P hb (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) cCF (Or.inl rfl)
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next

theorem first_round_same {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    nextR a b (P b 0 1 1 cCF) = nextR a b (P b 0 1 1 cCN) := by
  have hog : OnGrid a b 0 (endc b 0 (-1)) 1 1 :=
    onGrid_of hb (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) (by simp)
      (by simp only [endc]; norm_num; omega)
  have hn : Ex a b 0 (endc b 0 (-1) + 1 + 1) := by unfold Ex endc; norm_num; omega
  unfold P
  rw [next_check hog cCF hn, next_check hog cCN hn]

theorem per_pos3 (a b : ℕ) (hb : 3 ≤ b) : 1 ≤ per a b := by unfold per plen; omega

/-- **Three robots with lights explore every triangular grid perpetually**, in the variant with no
chirality and `φ = 1`: in every run the environment allows (any of the twelve frames for every
robot in every round, FSYNC, no fault), every node is visited in infinitely many rounds. -/
theorem tri_solves (w : TriRobotInstance) :
    Assumptions.Model.Topology.Triangular.task
      Models.parts_triangular_fsync_perpetual triAlg w := by
  intro e h0 henv hrun
  have hfs : ∀ t, e.sched t = Set.univ := hrun
  have hnf : NoFaults e := henv.2.2.1
  have hstep : ∀ t, e.conf (t + 1) = step (TSys3 w) (TAlg3 w) Set.univ (e.adv t) (e.conf t) := by
    intro t; funext i
    have := hnf t i
    rw [RelaxedExecution.FollowsStep, hfs t] at this
    exact this
  have hrun' : ∀ n, Corr3 (e.conf (n + 1)) ((nextR w.a w.b)^[n] (P w.b 0 1 1 cCF)) := by
    intro n
    induction n with
    | zero => rw [hstep 0, h0]; exact round0_corr3 w (e.adv 0)
    | succ n ih =>
      rw [hstep (n + 1), Function.iterate_succ_apply']
      exact step_corr3 w (e.adv (n + 1)) (e.conf (n + 1)) _ (good_runF w.ha w.hb n)
        (by have := good_runF w.ha w.hb (n + 1); rwa [Function.iterate_succ_apply'] at this) ih
  intro d hd v t
  have hempty : d.crashed = ∅ := by
    obtain ⟨hfin, hcard⟩ := hd
    have hc0 : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (by omega)
  have hE : Ex w.a w.b (triAxial v).1 (triAxial v).2 := (exists_node_iff _ _ _ _).1 ⟨v, rfl⟩
  obtain ⟨n0, hocc⟩ := cover w.ha w.hb hE
  have hP := per_pos3 w.a w.b w.hb
  set N := n0 + (t + 1) * per w.a w.b with hN
  have hocc' : Occ3 ((nextR w.a w.b)^[N] (P w.b 0 1 1 cCF)) (triAxial v) := by
    have h1 : (nextR w.a w.b)^[N] (P w.b 0 1 1 cCN) = (nextR w.a w.b)^[n0] (P w.b 0 1 1 cCN) :=
      iterate_period w.ha w.hb n0 (t + 1)
    have hN1 : N = (N - 1) + 1 := by have := Nat.le_mul_of_pos_right (t + 1) hP; omega
    have h2 : (nextR w.a w.b)^[N] (P w.b 0 1 1 cCF) = (nextR w.a w.b)^[N] (P w.b 0 1 1 cCN) := by
      rw [hN1, Function.iterate_succ_apply, Function.iterate_succ_apply,
        first_round_same w.ha w.hb]
    rw [h2, h1]
    simpa using hocc
  have htN : t ≤ N + 1 := by have := Nat.le_mul_of_pos_right (t + 1) hP; omega
  obtain ⟨hcorr, hsurj⟩ := hrun' N
  have hpick : ∃ R, posR ((nextR w.a w.b)^[N] (P w.b 0 1 1 cCF)) R = triAxial v := by
    rcases hocc' with h | h | h
    · exact ⟨.rA, h⟩
    · exact ⟨.rB, h⟩
    · exact ⟨.rC, h⟩
  obtain ⟨R, hR⟩ := hpick
  obtain ⟨i, hi⟩ := hsurj R
  refine ⟨N + 1, htN, i, Or.inl (by rw [hempty]; exact fun h => h), ?_⟩
  apply triAxial_injective
  rw [← hR, ← hi]
  exact (hcorr i).1

/-! ## E. The row -/

theorem triAlg_admissible :
    Models.parts_triangular_fsync_perpetual.memory.admissible triAlg.colours triAlg.states := by
  exact ⟨by decide, rfl⟩

/-- **The non-vacuity witness**: an algorithm of the model (three robots, eight colours, one
state) solves every instance of the variant. -/
theorem lb_Das2025Triangular_triangular_fsync_perpetual_0_solver :
    ∃ alg : Models.model_triangular_fsync_perpetual.Algo,
      (∃ w, Models.model_triangular_fsync_perpetual.admits alg w) ∧
        ∀ w, Models.model_triangular_fsync_perpetual.admits alg w →
          Models.model_triangular_fsync_perpetual.Solves alg w :=
  ⟨⟨triAlg, triAlg_admissible⟩, ⟨grid11, trivial⟩, fun w _ => tri_solves w⟩

open MobilityMatters.Formalization in
/-- **[Das2025Triangular] Theorem 3.1, no chirality, `φ = 1`**: no algorithm of one robot explores
every triangular grid perpetually (`TriangularOneRobot`: the adversary's frames send a robot with a
complete view back where it came from).  Not vacuous: `tri_solves` (three robots) solves every
instance in the same model. -/
theorem lb_Das2025Triangular_triangular_fsync_perpetual_0 :
    Claims.exploration_luminous.obligation_lb_Das2025Triangular_triangular_fsync_perpetual_0
      Models.model_triangular_fsync_perpetual
      Models.model_triangular_fsync_perpetual_assumptions :=
  TriangularOneRobot.lb_Das2025Triangular_triangular_fsync_perpetual_0_vacuous

end MobilityMatters.Survey.ExplorationLuminous.TriangularTriangle

#print axioms MobilityMatters.Survey.ExplorationLuminous.TriangularTriangle.lb_Das2025Triangular_triangular_fsync_perpetual_0
#print axioms MobilityMatters.Survey.ExplorationLuminous.TriangularTriangle.lb_Das2025Triangular_triangular_fsync_perpetual_0_solver
