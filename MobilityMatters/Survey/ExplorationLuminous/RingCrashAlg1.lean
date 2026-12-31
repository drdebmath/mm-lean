module

public import MobilityMatters.Assemble.LuminousRingCrash
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingFsyncPerpetualCrash
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingFsyncPerpetualCrash

@[expose] public section

/-!
# [Ooshita2024Crash] Algorithm 1 with one crash, on the paper's model (12 Nov 2026)

The variant `ring-fsync-perpetual-crash` (`Assemble/LuminousRingCrash.lean`): FSYNC, `φ = 1`, no
chirality, robots whose only memory is their light, a designated start, at most one crash (also
between *Compute* and *Move*), and the goal that every node is visited infinitely often by a
robot that has not crashed.

**The program** (`rule`): Algorithm 1 of [Ooshita2024Crash] at `f = 1` (three robots, the five
colours `F0 F1 B0 B1 S1`; `alg1R`), except on the views that show all of `S1`, `F1`, `B1`, where a
rule of ours applies (`triR`): the three colours `F1 → B1 → S1 → F1` give an orientation, and a
robot moves toward the next colour, otherwise away from the previous one.  Such views occur only
on the ring of three nodes, which the source excludes (`n ≥ 4`) and the model admits; there the
start is `F1, B1, S1` on the three nodes.  Elsewhere the start is the source's (`F0` and `S1` on a
node, `B0` on its neighbour).

**Simulated first** (`search/crash-perpetual-f1/final.py`): every crash (any robot, any round,
before or after *Compute*) and every choice of the scheduler, on every ring `3 ≤ n ≤ 20`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RingCrashAlg1

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Assemble.LuminousRing MobilityMatters.Assemble.LuminousRingCrash

/-! ## A. The rule table -/

/-- The five colours. -/
abbrev C5 := Fin 5
def cF0 : C5 := 0
def cF1 : C5 := 1
def cB0 : C5 := 2
def cB1 : C5 := 3
def cS1 : C5 := 4

/-- Move toward the side that holds `x` (either way when both do). -/
def toward (v : View C5) (x : C5) : Move :=
  if x ∈ v.left then (if x ∈ v.right then .either else .left)
  else if x ∈ v.right then .right else .stay

/-- `x` is in the view. -/
abbrev seen (v : View C5) (x : C5) : Prop := x ∈ v.left ∨ x ∈ v.own ∨ x ∈ v.right

/-- `x` is on a neighbour. -/
abbrev onSide (v : View C5) (x : C5) : Prop := x ∈ v.left ∨ x ∈ v.right

/-- The orientation of the three-node ring: `F1 → B1 → S1 → F1`. -/
def nxt (c : C5) : C5 := if c = cF1 then cB1 else if c = cB1 then cS1 else if c = cS1 then cF1 else c
def prv (c : C5) : C5 := if c = cF1 then cS1 else if c = cB1 then cF1 else if c = cS1 then cB1 else c

/-- A movement named by the view's content: stay, either way, toward or away from a colour. -/
inductive MS where
  | stay
  | either
  | tw (x : C5)
  | aw (x : C5)

/-- The movement a spec names in the robot's orientation. -/
def interp (v : View C5) : MS → Move
  | .stay => .stay
  | .either => .either
  | .tw x => toward v x
  | .aw x => (toward v x).mirror

/-- `B` is on a side where `F` is not. -/
abbrev s2cond (v : View C5) (F B : C5) : Prop :=
  (B ∈ v.left ∧ F ∉ v.left) ∨ (B ∈ v.right ∧ F ∉ v.right)

/-- **The rule of the three-node ring** (ours): toward the next colour, otherwise away from the
previous one; the colour is kept. -/
def triS (v : View C5) : C5 × MS :=
  if onSide v (nxt v.colour) then (v.colour, .tw (nxt v.colour)) else (v.colour, .aw (prv v.colour))

/-- **Algorithm 1 of [Ooshita2024Crash] at `f = 1`**: `m = 1` when `F1` or `B1` is in the view
(the largest index), `Fm`, `Bm` the forward and backward colours of index `m`; rules S1–S3 for
the spare robot, F1–F2 for the forward robot, B1–B2 for the backward robot. -/
def alg1S (v : View C5) : C5 × MS :=
  let Fm := if seen v cF1 ∨ seen v cB1 then cF1 else cF0
  let Bm := if seen v cF1 ∨ seen v cB1 then cB1 else cB0
  if v.colour = cS1 then
    if Fm ∈ v.own ∧ onSide v Bm then (cS1, .aw Bm)
    else if s2cond v Fm Bm then (Fm, .stay)
    else (cF1, .stay)
  else if v.colour = Fm then
    if onSide v Bm then (Fm, .aw Bm) else (cB1, .either)
  else if v.colour = Bm then
    if onSide v Fm then (Bm, .tw Fm)
    else if Fm ∈ v.own then (cB1, .stay) else (Bm, .stay)
  else (v.colour, .stay)

/-- The views of the three-node ring: all of `S1`, `F1`, `B1` are seen. -/
abbrev triDom (v : View C5) : Prop := seen v cS1 ∧ seen v cF1 ∧ seen v cB1

/-- The spec of a robot with view `v`. -/
def spec (v : View C5) : C5 × MS := if triDom v then triS v else alg1S v

/-- The action of a robot with view `v`. -/
def ruleF (v : View C5) : C5 × Move := ((spec v).1, interp v (spec v).2)

/-- **The rule table** (every view has a rule; "no rule" is staying with the same colour). -/
def rule : Algo C5 := fun v => some (ruleF v)

theorem toward_rev (v : View C5) (x : C5) : toward v.rev x = (toward v x).mirror := by
  unfold toward View.rev
  by_cases h1 : x ∈ v.left <;> by_cases h2 : x ∈ v.right <;> simp [h1, h2, Move.mirror]

theorem interp_rev (v : View C5) (m : MS) : interp v.rev m = (interp v m).mirror := by
  cases m <;> simp [interp, toward_rev, Move.mirror]

theorem seen_rev (v : View C5) (x : C5) : seen v.rev x ↔ seen v x := by
  unfold seen View.rev; simp only; tauto

theorem onSide_rev (v : View C5) (x : C5) : onSide v.rev x ↔ onSide v x := by
  unfold onSide View.rev; simp only; tauto

theorem s2_rev (v : View C5) (F B : C5) : s2cond v.rev F B ↔ s2cond v F B := by
  unfold s2cond View.rev; simp only; tauto

theorem triDom_rev (v : View C5) : triDom v.rev ↔ triDom v := by
  unfold triDom; simp only [seen_rev]

/-- The spec does not depend on the orientation. -/
theorem spec_rev (v : View C5) : spec v.rev = spec v := by
  have hc : v.rev.colour = v.colour := rfl
  have ho : v.rev.own = v.own := rfl
  unfold spec triS alg1S
  simp only [triDom_rev, seen_rev, onSide_rev, s2_rev, hc, ho]

/-- **The rule table is well defined**: a robot cannot tell its two views apart. -/
theorem rule_well : WellDefined rule := by
  intro v
  simp only [rule, Option.map_some, mirrorAct, ruleF, spec_rev, interp_rev]

/-! ## B. Views on the ring -/

section ring

variable {n : ℕ}

theorem mem_occ {k : ℕ} (c : Config (ZMod n) C5 k) (p : ZMod n) (x : C5) :
    x ∈ occ c p ↔ ∃ i, (c i).1 = p ∧ (c i).2 = x := by
  unfold occ
  rw [Multiset.mem_sum]
  constructor
  · rintro ⟨i, -, hi⟩
    split_ifs at hi with h
    · exact ⟨i, h, (Multiset.mem_singleton.1 hi).symm⟩
    · simp at hi
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, Finset.mem_univ _, by rw [if_pos h1, h2]; exact Multiset.mem_singleton_self _⟩

theorem mem_occ3 (c : Config (ZMod n) C5 3) (p : ZMod n) (x : C5) :
    x ∈ occ c p ↔ ((c 0).1 = p ∧ (c 0).2 = x) ∨ ((c 1).1 = p ∧ (c 1).2 = x) ∨
      ((c 2).1 = p ∧ (c 2).2 = x) := by
  rw [mem_occ]
  constructor
  · rintro ⟨i, h⟩; fin_cases i <;> simp_all
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- Every robot acts in its forward orientation (the rule table is total). -/
theorem newPos_eq (c : Config (ZMod n) C5 3) (i : Fin 3) (s : ℤ) :
    newPos rule c i s = (target (c i).1 .fwd s (ruleF (view c i .fwd)).2,
      (ruleF (view c i .fwd)).1) := rfl

end ring


/-! ## C. Positions as offsets -/

section offsets

variable {n : ℕ}

/-- The node at offset `k` from `y`. -/
def at' (y : ZMod n) (k : ℤ) : ZMod n := y + (k : ZMod n)

theorem at_sub_one (y : ZMod n) (k : ℤ) : at' y k - 1 = at' y (k - 1) := by
  unfold at'; push_cast; ring

theorem at_add_one (y : ZMod n) (k : ℤ) : at' y k + 1 = at' y (k + 1) := by
  unfold at'; push_cast; ring

theorem at_eq_at {y : ZMod n} {a b : ℤ} (h : (a - b).natAbs < n) : at' y a = at' y b ↔ a = b := by
  unfold at'
  rw [add_right_inj, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro hd
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      have : (b - a).natAbs = (a - b).natAbs := by omega
      rw [this, Int.natAbs_natCast]; exact h)
    omega
  · rintro rfl; simp

theorem at_at (y : ZMod n) (a b : ℤ) : at' (at' y a) b = at' y (a + b) := by
  unfold at'; push_cast; ring

end offsets

/-! ## D. The rounds -/

section rounds

variable {n : ℕ}

/-- The formation of the source: `F0` and `S1` on `x`, `B0` on `x + 1`. -/
def P (x : ZMod n) : Config (ZMod n) C5 3 := ![(at' x 0, cF0), (at' x 0, cS1), (at' x 1, cB0)]

/-- **Evaluate one robot's round**: its view, its rule, its target. -/
macro "evalR" : tactic => `(tactic| (
  rw [newPos_eq]
  simp only [view, leftNode, rightNode, at_sub_one, at_add_one, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  simp (config := {decide := true}) (disch := omega) [ruleF, spec, alg1S, triS, triDom, seen,
    onSide, s2cond, interp, toward, mem_occ3, at_eq_at, target, nxt, prv, Move.mirror,
    cF0, cF1, cB0, cB1, cS1, at_sub_one, at_add_one, leftNode, rightNode, at_at]))

/-- **The formation moves**: without a crash, `P x` becomes `P (x - 1)`. -/
theorem P_step (hn : 3 ≤ n) (x : ZMod n) (s : ℤ) (i : Fin 3) :
    newPos rule (P x) i s = P (at' x (-1)) i := by
  fin_cases i <;> (simp only [P]; evalR)

/-- **The pair after a crash of `S1`**: `F0` on `y`, `B0` on `y + 1`, the crashed `S1` on `z`. -/
def SPa (y z : ZMod n) : Config (ZMod n) C5 3 := ![(at' y 0, cF0), (z, cS1), (at' y 1, cB0)]

theorem SPa_step0 (hn : 3 ≤ n) (y z : ZMod n) (s : ℤ) :
    newPos rule (SPa y z) 0 s = SPa (at' y (-1)) z 0 := by
  simp only [SPa]; evalR

theorem SPa_step2 (hn : 3 ≤ n) (y z : ZMod n) (s : ℤ) :
    newPos rule (SPa y z) 2 s = SPa (at' y (-1)) z 2 := by
  simp only [SPa]; evalR

/-- **The pair after a crash of `F0`**: `F1` on `y`, `B1` on `y + 1`, the crashed `F0` on `z`. -/
def SPb (y z : ZMod n) : Config (ZMod n) C5 3 := ![(z, cF0), (at' y 0, cF1), (at' y 1, cB1)]

theorem SPb_step1 (hn : 3 ≤ n) (y z : ZMod n) (s : ℤ) :
    newPos rule (SPb y z) 1 s = SPb (at' y (-1)) z 1 := by
  simp only [SPb]; evalR

theorem SPb_step2 (hn : 3 ≤ n) (y z : ZMod n) (s : ℤ) :
    newPos rule (SPb y z) 2 s = SPb (at' y (-1)) z 2 := by
  simp only [SPb]; evalR

/-- **The pair after a crash of `B0`**: `F1` on `y`, `B1` on `y - d`, the crashed `B0` on `z`. -/
def SPc (y z : ZMod n) (d : ℤ) : Config (ZMod n) C5 3 :=
  ![(at' y (-d), cB1), (at' y 0, cF1), (z, cB0)]

theorem SPc_step (hn : 3 ≤ n) (y z : ZMod n) (d : ℤ) (hd : d = 1 ∨ d = -1) (s : ℤ)
    (i : Fin 3) (hi : i ≠ 2) : newPos rule (SPc y z d) i s = SPc (at' y d) z d i := by
  rcases hd with rfl | rfl <;> fin_cases i <;> (try exact absurd rfl hi) <;>
    (simp only [SPc]; evalR)

/-- After a crash of `F0` on `x`: `S1` on `x - 1`, `B0` on `x`. -/
def Tb (x : ZMod n) : Config (ZMod n) C5 3 :=
  ![(at' x 0, cF0), (at' x (-1), cS1), (at' x 0, cB0)]

theorem Tb_step (hn : 3 ≤ n) (x : ZMod n) (s : ℤ) (i : Fin 3) (hi : i ≠ 0) :
    newPos rule (Tb x) i s = SPb (at' x (-1)) (at' x 0) i := by
  fin_cases i <;> (try exact absurd rfl hi) <;> (simp only [Tb, SPb]; evalR)

/-- After a crash of `B0` on `x + 1`: `F0` and `S1` on `x - 1`. -/
def Tc (x : ZMod n) : Config (ZMod n) C5 3 :=
  ![(at' x (-1), cF0), (at' x (-1), cS1), (at' x 1, cB0)]

theorem Tc_step (hn : 4 ≤ n) (x : ZMod n) (s : ℤ) (hs : s = 1 ∨ s = -1) (i : Fin 3) (hi : i ≠ 2) :
    newPos rule (Tc x) i s = SPc (at' x (-1)) (at' x 1) (-s) i := by
  rcases hs with rfl | rfl <;> fin_cases i <;> (try exact absurd rfl hi) <;>
    (simp only [Tc, SPc]; evalR)

end rounds


/-! ## E. The ring of three nodes -/

section three

theorem at3_m1 (p : ZMod 3) : at' p (-1) = at' p 2 := by unfold at'; congr 1
theorem at3_3 (p : ZMod 3) : at' p 3 = at' p 0 := by unfold at'; congr 1
theorem at3_m2 (p : ZMod 3) : at' p (-2) = at' p 1 := by unfold at'; congr 1
theorem at3_4 (p : ZMod 3) : at' p 4 = at' p 1 := by unfold at'; congr 1

/-- **Evaluate one robot's round on the ring of three nodes**. -/
macro "evalR3" : tactic => `(tactic| (
  rw [newPos_eq]
  simp only [view, leftNode, rightNode, at_sub_one, at_add_one, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  norm_num only [at3_m1, at3_3, at3_m2, at3_4]
  simp (config := {decide := true}) (disch := omega) [ruleF, spec, alg1S, triS, triDom, seen,
    onSide, s2cond, interp, toward, mem_occ3, at_eq_at, target, nxt, prv, Move.mirror,
    cF0, cF1, cB0, cB1, cS1, at_sub_one, at_add_one, leftNode, rightNode, at_at, at3_m1, at3_3,
    at3_m2, at3_4]))

/-- The start of the ring of three nodes, rotated: `F1`, `B1`, `S1` on `p`, `p + 1`, `p + 2`. -/
def R3 (p : ZMod 3) : Config (ZMod 3) C5 3 := ![(at' p 0, cF1), (at' p 1, cB1), (at' p 2, cS1)]

theorem R3_step (p : ZMod 3) (s : ℤ) (i : Fin 3) : newPos rule (R3 p) i s = R3 (at' p 1) i := by
  fin_cases i <;> (simp only [R3]; evalR3)

/-- The offsets of the four configurations of the cycle after a crash of robot `i`. -/
def offs : Fin 3 → Fin 4 → ℤ × ℤ × ℤ
  | 0 => ![(0, 2, 0), (0, 0, 1), (0, 1, 0), (0, 0, 2)]
  | 1 => ![(1, 1, 0), (2, 1, 1), (1, 1, 2), (0, 1, 1)]
  | 2 => ![(1, 2, 2), (2, 0, 2), (0, 2, 2), (2, 1, 2)]

/-- **The cycle after a crash** of robot `i` in `R3 p`. -/
def Cyc (i : Fin 3) (p : ZMod 3) (j : Fin 4) : Config (ZMod 3) C5 3 :=
  ![(at' p (offs i j).1, cF1), (at' p (offs i j).2.1, cB1), (at' p (offs i j).2.2, cS1)]

theorem Cyc_step (i : Fin 3) (p : ZMod 3) (j : Fin 4) (s : ℤ) (k : Fin 3) (hk : k ≠ i) :
    newPos rule (Cyc i p j) k s = Cyc i p (j + 1) k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try exact absurd rfl hk) <;>
    (simp only [Cyc, offs]; evalR3)

end three


/-! ## F. The algorithm and its executions -/

/-- **The algorithm**: three robots, five colours, the rule table above, the source's start on
every ring but the ring of three nodes, where `F1`, `B1`, `S1` stand on the three nodes. -/
abbrev alg : RingAlgo where
  colours := 5
  robots := 3
  robots_pos := by norm_num
  rule := rule
  well := rule_well
  start n := if n = 3 then ![(at' (0 : ZMod n) 0, cF1), (at' 0 1, cB1), (at' 0 2, cS1)] else P 0

section exec

variable {n : ℕ} (e : CrashExec (G := ZMod n) alg.rule (alg.start n) 1)

theorem step_live {t : ℕ} {i : Fin 3} (h : i ∉ e.crashed ∨ t < e.crashAt i) :
    e.conf (t + 1) i = newPos rule (e.conf t) i (e.dir t i) := by
  have h1 : ¬ (i ∈ e.crashed ∧ e.crashAt i < t) := by
    rintro ⟨hm, hlt⟩; rcases h with h | h; exacts [h hm, by omega]
  have h2 : ¬ (i ∈ e.crashed ∧ e.crashAt i = t) := by
    rintro ⟨hm, heq⟩; rcases h with h | h; exacts [h hm, by omega]
  rw [e.step, if_neg h1, if_neg h2]

theorem step_dead {t : ℕ} {i : Fin 3} (hm : i ∈ e.crashed) (h : e.crashAt i < t) :
    e.conf (t + 1) i = e.conf t i := by
  rw [e.step, if_pos ⟨hm, h⟩]

theorem step_crash {t : ℕ} {i : Fin 3} (hm : i ∈ e.crashed) (h : e.crashAt i = t) :
    e.conf (t + 1) i = e.conf t i ∨
      e.conf (t + 1) i = ((e.conf t i).1, (newPos rule (e.conf t) i (e.dir t i)).2) := by
  rw [e.step, if_neg (fun h' => by omega), if_pos ⟨hm, h⟩]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- At most one robot crashes. -/
theorem crashed_cases : e.crashed = ∅ ∨ ∃ c, e.crashed = {c} := by
  rcases Finset.eq_empty_or_nonempty e.crashed with h | ⟨c, hc⟩
  · exact Or.inl h
  · right; refine ⟨c, ?_⟩
    have := e.budget
    exact Finset.eq_singleton_iff_unique_mem.2 ⟨hc, fun b hb =>
      Finset.card_le_one.1 this b hb c hc⟩

theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- A robot that never crashes. -/
theorem alive_of {t : ℕ} {i : Fin 3} (h : i ∉ e.crashed) : e.Alive t i := Or.inl h

end exec

/-- **A robot that walks one node per round in a fixed direction meets every node again.** -/
theorem exists_hit {n : ℕ} [NeZero n] (y x : ZMod n) (d : ℤ) (hd : d = 1 ∨ d = -1) (t : ℕ) :
    ∃ k : ℕ, t ≤ k ∧ at' y (d * k) = x := by
  refine ⟨n * t + ((x - y) * (d : ZMod n)).val, ?_, ?_⟩
  · have : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    nlinarith
  · unfold at'
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
    have hd2 : (d : ZMod n) * d = 1 := by rcases hd with rfl | rfl <;> simp
    linear_combination (x - y) * hd2

section ge4

variable {n : ℕ} (hn : 4 ≤ n) (e : CrashExec (G := ZMod n) alg.rule (alg.start n) 1)
include hn

theorem start_ge4 : alg.start n = P (at' 0 (-((0 : ℕ) : ℤ))) := by
  show (if n = 3 then _ else P 0) = _
  rw [if_neg (by omega)]
  simp [at']

/-- **Before the crash**, the formation walks. -/
theorem phaseP (t : ℕ) (hpre : ∀ i ∈ e.crashed, t ≤ e.crashAt i) :
    e.conf t = P (at' 0 (-(t : ℤ))) := by
  induction t with
  | zero => rw [e.start, start_ge4 hn]
  | succ t ih =>
    funext i
    rw [step_live e (by
      by_cases hm : i ∈ e.crashed
      · exact Or.inr (by have := hpre i hm; omega)
      · exact Or.inl hm),
      ih (fun i hi => by have := hpre i hi; omega), P_step (by omega), at_at]
    congr 3; push_cast; ring

/-- The configuration after the crash round of robot `c` crashing in `P x`. -/
theorem crash_round {c : Fin 3} (hc : e.crashed = {c}) :
    ∀ i, e.conf (e.crashAt c + 1) i =
      if i = c then P (at' 0 (-(e.crashAt c : ℤ))) i
      else P (at' (at' 0 (-(e.crashAt c : ℤ))) (-1)) i := by
  have hP := phaseP hn e (e.crashAt c) (by intro i hi; rw [hc, Finset.mem_singleton] at hi; subst hi; rfl)
  intro i
  split_ifs with hic
  · subst hic
    rcases step_crash e (by rw [hc]; exact Finset.mem_singleton_self _) rfl with h | h
    · rw [h, hP]
    · rw [h, hP, P_step (by omega)]
      rcases fin3 i with rfl | rfl | rfl <;> rfl
  · rw [step_live e (Or.inl (by rw [hc, Finset.mem_singleton]; exact hic)), hP, P_step (by omega)]

/-- After the crash, robot `c` stays where it is. -/
theorem dead_stays {c : Fin 3} (hc : e.crashed = {c}) (k : ℕ) :
    e.conf (e.crashAt c + 1 + k) c = e.conf (e.crashAt c + 1) c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, step_dead e (by rw [hc]; exact Finset.mem_singleton_self _) (by omega), ih]

theorem live_of {c i : Fin 3} (hc : e.crashed = {c}) (h : i ≠ c) : i ∉ e.crashed := by
  rw [hc, Finset.mem_singleton]; exact h

/-- **The exploration on every ring of at least four nodes.** -/
theorem explores_ge4 : ExploresPerpetuallyLive e := by
  have : NeZero n := ⟨by omega⟩
  intro x t
  rcases crashed_cases e with h0 | ⟨c, hc⟩
  · -- no crash: `F0` walks
    obtain ⟨k, hk, hx⟩ := exists_hit (0 : ZMod n) x (-1) (Or.inr rfl) t
    refine ⟨k, hk, 0, alive_of e (by rw [h0]; simp), ?_⟩
    rw [phaseP hn e k (by rw [h0]; simp)]
    simp only [P, Matrix.cons_val_zero, at_at]
    rw [← hx]; congr 1; ring
  · set T := e.crashAt c with hT
    set x0 : ZMod n := at' 0 (-(T : ℤ)) with hx0
    have hcr := crash_round hn e hc
    rcases fin3 c with rfl | rfl | rfl
    · -- `F0` crashed: two rounds, then the pair `F1 B1`
      have h1 : e.conf (T + 1) = Tb x0 := by
        funext i; rw [hcr i]; rcases fin3 i with rfl | rfl | rfl <;> simp [Tb, P, at_at, hx0, hT]
      have h2 : e.conf (T + 2) = SPb (at' x0 (-1)) (at' x0 0) := by
        funext i
        rcases fin3 i with rfl | rfl | rfl
        · rw [show T + 2 = (T + 1) + 1 by omega, step_dead e (by rw [hc]; simp) (by omega), h1]; try rfl
        · rw [show T + 2 = (T + 1) + 1 by omega, step_live e (Or.inl (live_of hn e hc (by decide))),
            h1, Tb_step (by omega) _ _ _ (by decide)]
        · rw [show T + 2 = (T + 1) + 1 by omega, step_live e (Or.inl (live_of hn e hc (by decide))),
            h1, Tb_step (by omega) _ _ _ (by decide)]
      have hst : ∀ k : ℕ, e.conf (T + 2 + k) = SPb (at' x0 (-1 - k)) (at' x0 0) := by
        intro k
        induction k with
        | zero => rw [add_zero, h2]; congr 2; try simp
        | succ k ih =>
          have hy : at' (at' x0 (-1 - (k : ℤ))) (-1) = at' x0 (-1 - ((k + 1 : ℕ) : ℤ)) := by
            rw [at_at]; congr 1; push_cast; ring
          funext i
          rcases fin3 i with rfl | rfl | rfl
          · rw [← add_assoc, step_dead e (by rw [hc]; simp) (by omega), ih]; try rfl
          · rw [← add_assoc, step_live e (Or.inl (live_of hn e hc (by decide))), ih,
              SPb_step1 (by omega), hy]
          · rw [← add_assoc, step_live e (Or.inl (live_of hn e hc (by decide))), ih,
              SPb_step2 (by omega), hy]
      obtain ⟨k, hk, hx⟩ := exists_hit (at' x0 (-1)) x (-1) (Or.inr rfl) t
      refine ⟨T + 2 + k, by omega, 1, alive_of e (live_of hn e hc (by decide)), ?_⟩
      rw [hst k, ← hx]
      clear_value x0
      show at' (at' x0 (-1 - (k : ℤ))) 0 = _
      rw [at_at, at_at]; congr 1; ring
    · -- `S1` crashed: the pair `F0 B0` at once
      have hst : ∀ k : ℕ, e.conf (T + 1 + k) = SPa (at' x0 (-1 - k)) (at' x0 0) := by
        intro k
        induction k with
        | zero => funext i; rw [add_zero, hcr i]; rcases fin3 i with rfl | rfl | rfl <;> simp [SPa, P, at_at, hx0, hT]
        | succ k ih =>
          have hy : at' (at' x0 (-1 - (k : ℤ))) (-1) = at' x0 (-1 - ((k + 1 : ℕ) : ℤ)) := by
            rw [at_at]; congr 1; push_cast; ring
          funext i
          rcases fin3 i with rfl | rfl | rfl
          · rw [← add_assoc, step_live e (Or.inl (live_of hn e hc (by decide))), ih,
              SPa_step0 (by omega), hy]
          · rw [← add_assoc, step_dead e (by rw [hc]; simp) (by omega), ih]; try rfl
          · rw [← add_assoc, step_live e (Or.inl (live_of hn e hc (by decide))), ih,
              SPa_step2 (by omega), hy]
      obtain ⟨k, hk, hx⟩ := exists_hit (at' x0 (-1)) x (-1) (Or.inr rfl) t
      refine ⟨T + 1 + k, by omega, 0, alive_of e (live_of hn e hc (by decide)), ?_⟩
      rw [hst k, ← hx]
      clear_value x0
      show at' (at' x0 (-1 - (k : ℤ))) 0 = _
      rw [at_at, at_at]; congr 1; ring
    · -- `B0` crashed: two rounds, then the pair `F1 B1` in the scheduler's direction
      have h1 : e.conf (T + 1) = Tc x0 := by
        funext i; rw [hcr i]; rcases fin3 i with rfl | rfl | rfl <;> simp [Tc, P, at_at, hx0, hT]
      set s := e.dir (T + 1) 0 with hs
      have hsr : s = 1 ∨ s = -1 := e.dir_range _ _
      have h2 : e.conf (T + 2) = SPc (at' x0 (-1)) (at' x0 1) (-s) := by
        funext i
        rcases fin3 i with rfl | rfl | rfl
        · rw [show T + 2 = (T + 1) + 1 by omega, step_live e (Or.inl (live_of hn e hc (by decide))),
            h1, Tc_step hn _ _ hsr _ (by decide)]
        · rw [show T + 2 = (T + 1) + 1 by omega, step_live e (Or.inl (live_of hn e hc (by decide))),
            h1, Tc_step hn _ _ (e.dir_range _ _) _ (by decide)]; try rfl
        · rw [show T + 2 = (T + 1) + 1 by omega, step_dead e (by rw [hc]; simp) (by omega), h1]; try rfl
      have hd : -s = 1 ∨ -s = -1 := by rcases hsr with h | h <;> simp [h]
      have hst : ∀ k : ℕ, e.conf (T + 2 + k) = SPc (at' x0 (-1 + -s * k)) (at' x0 1) (-s) := by
        intro k
        induction k with
        | zero => rw [add_zero, h2]; congr 2; try simp
        | succ k ih =>
          have hy : at' (at' x0 (-1 + -s * (k : ℤ))) (-s) = at' x0 (-1 + -s * ((k + 1 : ℕ) : ℤ)) := by
            rw [at_at]; congr 1; push_cast; ring
          funext i
          rcases fin3 i with rfl | rfl | rfl
          · rw [← add_assoc, step_live e (Or.inl (live_of hn e hc (by decide))), ih,
              SPc_step (by omega) _ _ _ hd _ _ (by decide), hy]
          · rw [← add_assoc, step_live e (Or.inl (live_of hn e hc (by decide))), ih,
              SPc_step (by omega) _ _ _ hd _ _ (by decide), hy]
          · rw [← add_assoc, step_dead e (by rw [hc]; simp) (by omega), ih]; try rfl
      obtain ⟨k, hk, hx⟩ := exists_hit (at' x0 (-1)) x (-s) hd t
      refine ⟨T + 2 + k, by omega, 1, alive_of e (live_of hn e hc (by decide)), ?_⟩
      rw [hst k, ← hx]
      clear_value x0
      show at' (at' x0 (-1 + -s * (k : ℤ))) 0 = _
      rw [at_at, at_at]; congr 1; ring

end ge4


/-! ## G. The ring of three nodes, executions -/

/-- On the cycle after a crash every node holds a live robot at some point. -/
theorem cover3 : ∀ c : Fin 3, ∀ p x : ZMod 3, ∃ j : Fin 4, ∃ r : Fin 3, r ≠ c ∧
    (Cyc c p j r).1 = x := by
  decide

/-- The crashed robot keeps its node along the cycle. -/
theorem dead3 : ∀ c : Fin 3, ∀ p : ZMod 3, ∀ j : Fin 4, Cyc c p (j + 1) c = Cyc c p j c := by
  decide

/-- The phase of the cycle at round `k`. -/
def cidx (k : ℕ) : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩

theorem cidx_succ (k : ℕ) : cidx (k + 1) = cidx k + 1 := by
  ext; simp only [cidx, Fin.val_add]; omega

section three_exec

variable (e : CrashExec (G := ZMod 3) alg.rule (alg.start 3) 1)

theorem phaseR (t : ℕ) (hpre : ∀ i ∈ e.crashed, t ≤ e.crashAt i) : e.conf t = R3 (at' 0 t) := by
  induction t with
  | zero =>
    rw [e.start]
    show (if (3 : ℕ) = 3 then _ else P 0) = _
    rw [if_pos rfl]; try simp [R3, at']
  | succ t ih =>
    funext i
    rw [step_live e (by
      by_cases hm : i ∈ e.crashed
      · exact Or.inr (by have := hpre i hm; omega)
      · exact Or.inl hm),
      ih (fun i hi => by have := hpre i hi; omega), R3_step, at_at]
    congr 3; try (push_cast; ring)

theorem explores3 : ExploresPerpetuallyLive e := by
  intro x t
  rcases crashed_cases e with h0 | ⟨c, hc⟩
  · obtain ⟨k, hk, hx⟩ := exists_hit (0 : ZMod 3) x 1 (Or.inl rfl) t
    refine ⟨k, hk, 0, alive_of e (by rw [h0]; simp), ?_⟩
    rw [phaseR e k (by rw [h0]; simp)]
    show at' (at' 0 (k : ℤ)) 0 = x
    rw [at_at, ← hx]; congr 1; ring
  · set T := e.crashAt c with hT
    have hR := phaseR e T (by intro i hi; rw [hc, Finset.mem_singleton] at hi; subst hi; rfl)
    have hlive : ∀ i, i ≠ c → i ∉ e.crashed := fun i h => by rw [hc, Finset.mem_singleton]; exact h
    have h1 : e.conf (T + 1) = Cyc c (at' 0 T) 0 := by
      funext i
      by_cases hic : i = c
      · subst hic
        rcases step_crash e (by rw [hc]; exact Finset.mem_singleton_self _) rfl with h | h
        · rw [h, hR]; rcases fin3 i with rfl | rfl | rfl <;> rfl
        · rw [h, hR, R3_step]; rcases fin3 i with rfl | rfl | rfl <;> rfl
      · rw [step_live e (Or.inl (hlive i hic)), hR, R3_step]
        clear hR
        generalize at' (0 : ZMod 3) (T : ℤ) = p
        rcases fin3 c with rfl | rfl | rfl <;> rcases fin3 i with rfl | rfl | rfl <;>
          (try exact absurd rfl hic) <;> revert p <;> decide
    have hcyc : ∀ k : ℕ, e.conf (T + 1 + k) = Cyc c (at' 0 T) (cidx k) := by
      intro k
      induction k with
      | zero => rw [add_zero, h1]; rfl
      | succ k ih =>
        funext i
        by_cases hic : i = c
        · subst hic
          rw [← add_assoc, step_dead e (by rw [hc]; exact Finset.mem_singleton_self _) (by omega),
            ih, cidx_succ, dead3]
        · rw [← add_assoc, step_live e (Or.inl (hlive i hic)), ih, Cyc_step _ _ _ _ _ hic,
            cidx_succ]
    obtain ⟨j, r, hr, hx⟩ := cover3 c (at' 0 T) x
    refine ⟨T + 1 + (4 * t + j.val), by omega, r, alive_of e (hlive r hr), ?_⟩
    rw [hcyc]
    have : cidx (4 * t + j.val) = j := by
      ext; simp only [cidx]; omega
    rw [this, hx]

end three_exec

/-- **The algorithm explores every ring of the model perpetually, when at most one robot
crashes** (also between *Compute* and *Move*). -/
theorem alg_solves {n : ℕ} (hn : 3 ≤ n) : SolvesPerpCrash 1 alg n := by
  intro e
  by_cases h3 : n = 3
  · subst h3; exact explores3 e
  · exact explores_ge4 (by omega) e

/-! ## H. The rows -/

open MobilityMatters.Formalization

/-- A ring of six nodes, as an instance. -/
def ring6 : {n : ℕ // 3 ≤ n} := ⟨6, by norm_num⟩

/-- **[Ooshita2024Crash] Algorithm 1, `f = 1`, as generated**: at most three robots and five
colours explore every ring perpetually when at most one robot crashes. -/
theorem Ooshita2024Crash_ring_fsync_perpetual_crash_0 :
    Claims.exploration_luminous.obligation_Ooshita2024Crash_ring_fsync_perpetual_crash_0
      Models.model_ring_fsync_perpetual_crash
      Models.model_ring_fsync_perpetual_crash_assumptions :=
  ⟨alg, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial, ⟨ring6, trivial⟩,
    fun w _ => alg_solves w.2⟩

/-- **[Ooshita2025Colors], the row `_3` (`2f + 2` robots, `O(log f)` colours), at `f = 1`, as
generated**: at most four robots and `O(1)` colours; the witness is the same algorithm (three
robots, five colours). -/
theorem Ooshita2025Colors_ring_fsync_perpetual_crash_3 :
    Claims.exploration_luminous.obligation_Ooshita2025Colors_ring_fsync_perpetual_crash_3
      Models.model_ring_fsync_perpetual_crash
      Models.model_ring_fsync_perpetual_crash_assumptions :=
  ⟨alg, fun _ => (by decide : (3 : ℕ) ≤ 4), ⟨5, fun _ => by show 5 ≤ 5 * Nat.log2 1 + 5; simp⟩,
    trivial, trivial, ⟨ring6, trivial⟩,
    fun w _ => alg_solves w.2⟩

end MobilityMatters.Survey.ExplorationLuminous.RingCrashAlg1
#print axioms MobilityMatters.Survey.ExplorationLuminous.RingCrashAlg1.Ooshita2024Crash_ring_fsync_perpetual_crash_0
#print axioms MobilityMatters.Survey.ExplorationLuminous.RingCrashAlg1.Ooshita2025Colors_ring_fsync_perpetual_crash_3
