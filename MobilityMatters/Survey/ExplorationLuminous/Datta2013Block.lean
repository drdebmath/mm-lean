module

public import MobilityMatters.Survey.ExplorationLuminous.Datta2013BlockCast
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingObliviousFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingObliviousFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingObliviousFsyncStop

@[expose] public section

/-!
# Five oblivious robots from one block explore every ring and terminate (FSYNC, `φ = 1`)

The survey's result [Datta2013Local] on the variant "Rings, oblivious, FSYNC, terminating,
`φ = 1`" (`obligation_Datta2013Local_ring_oblivious_fsync_stop_0`: five robots, no light), over
the generated model `model_ring_oblivious_fsync_stop` (the paper model of [Ooshita2022Ring] on
every ring `C_n`, `n ≥ 3`, one colour), proved with **the source's algorithm and the source's
start**: Algorithm 1 of [Datta2013Local] (§3.2, "Fully-Synchronous Exploration for `k = 5` and
`n ≥ 7`"), from a single 1.block of five robots on consecutive nodes.

## The algorithm (Algorithm 1 of [Datta2013Local], `rule5`)

A robot sees the numbers of robots `l`, `o`, `r` on its left neighbour, its own node and its
right neighbour (the paper's guard `l(o)r`); the rules, read in both orientations:

* `1A1`  `0(1)1 :: →`      (move towards the occupied neighbour);
* `1A2`  `2(1)2 :: ← ∨ →`  (the scheduler chooses the direction);
* `1A3`  `0(2)1 :: ←`      (a tower moves to the empty neighbour);
* `2A4`  `2(1)0 :: ←`      (a lone robot moves to the tower).

## The execution (`n ≥ 6`)

The start is the block `0, 1, 2, 3, 4`.  Round 1: the two ends move in (`1A1`): towers on `1`
and `3`, a lone robot on `2`.  Round 2: the towers move out (`1A3`) to `0` and `4`, the lone
robot moves to `3` or to `1` (`1A2`; the scheduler's choice, `e.dir 1 2`).  From there one
tower is the landmark and the other tower walks away from it with the lone robot behind it
(`1A3`, `2A4`), one node per round; when the walking tower reaches the neighbour of the landmark
it stops, the robot joins it (`2A4`), and the configuration (a tower of three next to a tower of
two) has no enabled robot.  The two choices of round 2 are mirror images (`trajP`, `trajM`).

On the rings `C_3`, `C_4` (which cannot hold five robots without a tower) and `C_5` (where the
block covers the ring) the designated start covers every node and no robot is enabled.  The
paper uses Algorithm 1 for `n ≥ 7` only (a different team for `n ≤ 6`); the same rules work from
the block for `n = 5, 6` as well.

## The rows

* `datta5_solves`: the algorithm solves terminating exploration of every ring `C_n`, `n ≥ 3`,
  in every FSYNC execution (both choices of the scheduler at `1A2`).
* `datta5_block`, `datta5_towerless`: for `n ≥ 5` the start is the 1.block `i ↦ i`, towerless.
* `obligation_Datta2013Local_ring_oblivious_fsync_stop_0_block`: **the generated row**, with
  this algorithm.
* `programsMet_towerless`: the class `TowerlessStart` of the row's lower bound has a solver.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Datta2013Block

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.Datta2013BlockCast

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The rule table -/

/-- **Algorithm 1 of [Datta2013Local]**, on the numbers of robots on the left neighbour, the
own node and the right neighbour. -/
def rule5 (l o r : ℕ) : Option (Fin 1 × Move) :=
  if o = 1 ∧ l = 0 ∧ r = 1 then some (0, .right)        -- 1A1
  else if o = 1 ∧ l = 1 ∧ r = 0 then some (0, .left)    -- 1A1, mirrored
  else if o = 1 ∧ l = 2 ∧ r = 2 then some (0, .either)  -- 1A2
  else if o = 2 ∧ l = 0 ∧ r = 1 then some (0, .left)    -- 1A3
  else if o = 2 ∧ l = 1 ∧ r = 0 then some (0, .right)   -- 1A3, mirrored
  else if o = 1 ∧ l = 2 ∧ r = 0 then some (0, .left)    -- 2A4
  else if o = 1 ∧ l = 0 ∧ r = 2 then some (0, .right)   -- 2A4, mirrored
  else none

/-- The rule table on the views: one colour, the rule `rule5` on the numbers of robots. -/
def walker : Algo (Fin 1) := fun v =>
  rule5 (Multiset.card v.left) (Multiset.card v.own) (Multiset.card v.right)

lemma rule5_rev (l o r : ℕ) : rule5 r o l = (rule5 l o r).map mirrorAct := by
  unfold rule5
  split_ifs <;> simp_all [mirrorAct, Move.mirror]

/-- The rule table is well-defined: it reads the same in both orientations. -/
theorem walker_wd : WellDefined walker := by
  intro v
  exact rule5_rev _ _ _

/-! ## Five robots -/

/-- Five robots on the line, at `a`, `b`, `c`, `d`, `e`. -/
def mk5 (a b c d e : ℤ) : Config ℤ (Fin 1) 5 := ![(a, 0), (b, 0), (c, 0), (d, 0), (e, 0)]

lemma mk5_0 (a b c d e : ℤ) : mk5 a b c d e 0 = (a, 0) := rfl
lemma mk5_1 (a b c d e : ℤ) : mk5 a b c d e 1 = (b, 0) := rfl
lemma mk5_2 (a b c d e : ℤ) : mk5 a b c d e 2 = (c, 0) := rfl
lemma mk5_3 (a b c d e : ℤ) : mk5 a b c d e 3 = (d, 0) := rfl
lemma mk5_4 (a b c d e : ℤ) : mk5 a b c d e 4 = (e, 0) := rfl

lemma card_occ5 {G : Type} [CommRing G] [DecidableEq G] (c : Config G (Fin 1) 5) (y : G) :
    Multiset.card (occ c y) = (if (c 0).1 = y then 1 else 0) + (if (c 1).1 = y then 1 else 0) +
      (if (c 2).1 = y then 1 else 0) + (if (c 3).1 = y then 1 else 0) +
      (if (c 4).1 = y then 1 else 0) := by
  unfold occ
  rw [Fin.sum_univ_five]
  simp only [Multiset.card_add]
  split_ifs <;> rfl

lemma card_occ_mk5 (a b c d e y : ℤ) : Multiset.card (occ (mk5 a b c d e) y) =
    (if a = y then 1 else 0) + (if b = y then 1 else 0) + (if c = y then 1 else 0) +
      (if d = y then 1 else 0) + (if e = y then 1 else 0) := by
  rw [card_occ5]; rfl

/-! ## On the line -/

/-- Round 1: the ends of the block move in (`1A1`). -/
lemma step0_line (s : Fin 5 → ℤ) :
    stepS walker (mk5 0 1 2 3 4) (fun _ => true) s = mk5 1 1 2 3 3 := by
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, card_occ_mk5, leftNode, rightNode] <;>
    simp (disch := omega) only [rule5, target, leftNode, rightNode, ifT, ifF, ite_true,
      Option.map_none, Option.map_some, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4] <;>
    (try split_ifs) <;> (try simp_all)

/-- Round 2, the lone robot sent to `+1`: the towers move out (`1A3`), the robot to `3`. -/
lemma step1_line_pos (s : Fin 5 → ℤ) (hs : s 2 = 1) :
    stepS walker (mk5 1 1 2 3 3) (fun _ => true) s = mk5 0 0 3 4 4 := by
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, card_occ_mk5, leftNode, rightNode] <;>
    simp (disch := omega) only [rule5, target, leftNode, rightNode, ifT, ifF, ite_true,
      Option.map_none, Option.map_some, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, hs] <;>
    (try split_ifs) <;> (try simp_all)

/-- Round 2, the lone robot sent to `-1`: the towers move out (`1A3`), the robot to `1`. -/
lemma step1_line_neg (s : Fin 5 → ℤ) (hs : s 2 ≠ 1) :
    stepS walker (mk5 1 1 2 3 3) (fun _ => true) s = mk5 0 0 1 4 4 := by
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, card_occ_mk5, leftNode, rightNode] <;>
    simp (disch := omega) only [rule5, target, leftNode, rightNode, ifT, ifF, ite_true,
      Option.map_none, Option.map_some, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, hs] <;>
    (try split_ifs) <;> (try simp_all)

/-- A walking round, towards `+`: the landmark on `0`, the robot on `t + 1`, the tower on
`t + 2` (`1A3`, `2A4`). -/
lemma walkP_line (t : ℕ) (ht : 2 ≤ t) (s : Fin 5 → ℤ) :
    stepS walker (mk5 0 0 ((t : ℤ) + 1) ((t : ℤ) + 2) ((t : ℤ) + 2)) (fun _ => true) s =
      mk5 0 0 ((t : ℤ) + 2) ((t : ℤ) + 3) ((t : ℤ) + 3) := by
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, card_occ_mk5, leftNode, rightNode] <;>
    simp (disch := omega) only [rule5, target, leftNode, rightNode, ifT, ifF, ite_true,
      Option.map_none, Option.map_some, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4] <;>
    (try split_ifs) <;> (try simp_all) <;> omega

/-- A walking round, towards `-`: the landmark on `0`, the robot on `-(t + 1)`, the tower on
`-(t + 2)`. -/
lemma walkM_line (t : ℕ) (ht : 2 ≤ t) (s : Fin 5 → ℤ) :
    stepS walker (mk5 (-((t : ℤ) + 2)) (-((t : ℤ) + 2)) (-((t : ℤ) + 1)) 0 0) (fun _ => true) s =
      mk5 (-((t : ℤ) + 3)) (-((t : ℤ) + 3)) (-((t : ℤ) + 2)) 0 0 := by
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, card_occ_mk5, leftNode, rightNode] <;>
    simp (disch := omega) only [rule5, target, leftNode, rightNode, ifT, ifF, ite_true,
      Option.map_none, Option.map_some, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4] <;>
    (try split_ifs) <;> (try simp_all) <;> omega

/-- The arrival, towards `+`: the walking tower on `0`, the robot on `-1`, the landmark on
`1`; the robot joins the tower (`2A4`). -/
lemma arriveP_line (s : Fin 5 → ℤ) :
    stepS walker (mk5 1 1 (-1) 0 0) (fun _ => true) s = mk5 1 1 0 0 0 := by
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, card_occ_mk5, leftNode, rightNode] <;>
    simp (disch := omega) only [rule5, target, leftNode, rightNode, ifT, ifF, ite_true,
      Option.map_none, Option.map_some, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4] <;>
    simp_all

/-- The arrival, towards `-`. -/
lemma arriveM_line (s : Fin 5 → ℤ) :
    stepS walker (mk5 0 0 1 (-1) (-1)) (fun _ => true) s = mk5 0 0 0 (-1) (-1) := by
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, card_occ_mk5, leftNode, rightNode] <;>
    simp (disch := omega) only [rule5, target, leftNode, rightNode, ifT, ifF, ite_true,
      Option.map_none, Option.map_some, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4] <;>
    simp_all

/-- The final configuration (a tower of three next to a tower of two) is terminal. -/
lemma finalP_line : NoEnabled walker (mk5 1 1 0 0 0) := by
  intro i
  fin_cases i <;>
    simp only [act, view, walker, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mk5_0, mk5_1,
      mk5_2, mk5_3, mk5_4, card_occ_mk5, leftNode, rightNode] <;>
    simp (disch := omega) only [rule5, ifT, ifF, Option.map_none]

lemma finalM_line : NoEnabled walker (mk5 0 0 0 (-1) (-1)) := by
  intro i
  fin_cases i <;>
    simp only [act, view, walker, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mk5_0, mk5_1,
      mk5_2, mk5_3, mk5_4, card_occ_mk5, leftNode, rightNode] <;>
    simp (disch := omega) only [rule5, ifT, ifF, Option.map_none]

/-! ## Spans -/

lemma span_block : SpanLe 4 (mk5 0 1 2 3 4) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [mk5]

lemma span_one : SpanLe 2 (mk5 1 1 2 3 3) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [mk5]

lemma span_walkP {t : ℕ} :
    SpanLe (t + 2) (mk5 0 0 ((t : ℤ) + 1) ((t : ℤ) + 2) ((t : ℤ) + 2)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mk5] <;> omega

lemma span_walkM {t : ℕ} :
    SpanLe (t + 2) (mk5 (-((t : ℤ) + 2)) (-((t : ℤ) + 2)) (-((t : ℤ) + 1)) 0 0) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mk5] <;> omega

lemma span_arriveP : SpanLe 2 (mk5 1 1 (-1) 0 0) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [mk5]

lemma span_arriveM : SpanLe 2 (mk5 0 0 1 (-1) (-1)) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [mk5]

lemma span_finalP : SpanLe 1 (mk5 1 1 0 0 0) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [mk5]

lemma span_finalM : SpanLe 1 (mk5 0 0 0 (-1) (-1)) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [mk5]

/-! ## On the ring -/

section Ring

variable {n : ℕ}

/-- **The start** on the ring of `n` nodes: the 1.block `0, 1, 2, 3, 4` when `n ≥ 5`; on `C_3`
and `C_4`, which cannot hold five robots without a tower, a terminal configuration covering the
ring. -/
def start5 (n : ℕ) : Config (ZMod n) (Fin 1) 5 :=
  if n = 3 then castU n 0 (mk5 0 0 0 1 2)
  else if n = 4 then castU n 0 (mk5 0 0 1 2 3)
  else castU n 0 (mk5 0 1 2 3 4)

lemma start5_big (hn : 5 ≤ n) : start5 n = castU n 0 (mk5 0 1 2 3 4) := by
  unfold start5; rw [ifF (by omega), ifF (by omega)]

/-- The walk towards `+` (the lone robot went to `3` in round 2), from time `2`. -/
def trajP (n : ℕ) (t : ℕ) : Config (ZMod n) (Fin 1) 5 :=
  if t + 3 ≤ n then castU n 0 (mk5 0 0 ((t : ℤ) + 1) ((t : ℤ) + 2) ((t : ℤ) + 2))
  else castU n (-1) (mk5 1 1 0 0 0)

/-- The walk towards `-` (the lone robot went to `1` in round 2), from time `2`. -/
def trajM (n : ℕ) (t : ℕ) : Config (ZMod n) (Fin 1) 5 :=
  if t + 3 ≤ n then castU n 4 (mk5 (-((t : ℤ) + 2)) (-((t : ℤ) + 2)) (-((t : ℤ) + 1)) 0 0)
  else castU n 5 (mk5 0 0 0 (-1) (-1))

lemma arriveP_eq (m : ℕ) :
    castU (m + 3) 0 (mk5 0 0 ((m : ℤ) + 1) ((m : ℤ) + 2) ((m : ℤ) + 2)) =
      castU (m + 3) (-1) (mk5 1 1 (-1) 0 0) := by
  have h0 : ((m + 3 : ℕ) : ZMod (m + 3)) = 0 := ZMod.natCast_self _
  push_cast at h0
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;> simp only [castU, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> push_cast <;>
    first | ring1 | linear_combination h0

lemma arriveM_eq (m : ℕ) :
    castU (m + 3) 4 (mk5 (-((m : ℤ) + 2)) (-((m : ℤ) + 2)) (-((m : ℤ) + 1)) 0 0) =
      castU (m + 3) 5 (mk5 0 0 1 (-1) (-1)) := by
  have h0 : ((m + 3 : ℕ) : ZMod (m + 3)) = 0 := ZMod.natCast_self _
  push_cast at h0
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;> simp only [castU, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> push_cast <;>
    first | ring1 | linear_combination h0 | linear_combination -h0

lemma stepP (hn : 6 ≤ n) (t : ℕ) (ht : 2 ≤ t) (s : Fin 5 → ℤ) :
    stepS walker (trajP n t) (fun _ => true) s = trajP n (t + 1) := by
  rcases Nat.lt_or_ge (t + 3) n with h | h
  · unfold trajP
    rw [ifT (by omega), ifT (by omega), stepS_castU (S := t + 2) (by omega) span_walkP,
      walkP_line t ht]
    have e1 : ((t + 1 : ℕ) : ℤ) + 1 = (t : ℤ) + 2 := by push_cast; ring
    have e2 : ((t + 1 : ℕ) : ℤ) + 2 = (t : ℤ) + 3 := by push_cast; ring
    rw [e1, e2]
  · rcases Nat.eq_or_lt_of_le h with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      obtain rfl : m = t := by omega
      unfold trajP
      rw [ifT (by omega), ifF (by omega), arriveP_eq,
        stepS_castU (S := 2) (by omega) span_arriveP, arriveP_line]
    · unfold trajP
      rw [ifF (by omega), ifF (by omega)]
      exact stepS_noEnabled ((noEnabled_castU (S := 1) (by omega) span_finalP _).mpr
        finalP_line) _ _

lemma stepM (hn : 6 ≤ n) (t : ℕ) (ht : 2 ≤ t) (s : Fin 5 → ℤ) :
    stepS walker (trajM n t) (fun _ => true) s = trajM n (t + 1) := by
  rcases Nat.lt_or_ge (t + 3) n with h | h
  · unfold trajM
    rw [ifT (by omega), ifT (by omega), stepS_castU (S := t + 2) (by omega) span_walkM,
      walkM_line t ht]
    have e1 : ((t + 1 : ℕ) : ℤ) + 1 = (t : ℤ) + 2 := by push_cast; ring
    have e2 : ((t + 1 : ℕ) : ℤ) + 2 = (t : ℤ) + 3 := by push_cast; ring
    rw [e1, e2]
  · rcases Nat.eq_or_lt_of_le h with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      obtain rfl : m = t := by omega
      unfold trajM
      rw [ifT (by omega), ifF (by omega), arriveM_eq,
        stepS_castU (S := 2) (by omega) span_arriveM, arriveM_line]
    · unfold trajM
      rw [ifF (by omega), ifF (by omega)]
      exact stepS_noEnabled ((noEnabled_castU (S := 1) (by omega) span_finalM _).mpr
        finalM_line) _ _

lemma trajP_two (hn : 6 ≤ n) : trajP n 2 = castU n 0 (mk5 0 0 3 4 4) := by
  unfold trajP; rw [ifT (by omega)]; norm_num

lemma trajM_two (hn : 6 ≤ n) : trajM n 2 = castU n 0 (mk5 0 0 1 4 4) := by
  unfold trajM; rw [ifT (by omega)]
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;> simp only [castU, mk5_0, mk5_1, mk5_2, mk5_3, mk5_4, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> push_cast <;> ring

/-- From time `2` the execution follows a trajectory that is a run of the rule table. -/
lemma conf_follow {c₀ : Config (ZMod n) (Fin 1) 5} {e : Execution walker c₀} (he : e.IsFSYNC)
    (T : ℕ → Config (ZMod n) (Fin 1) 5)
    (hT : ∀ t, 2 ≤ t → ∀ s, stepS walker (T t) (fun _ => true) s = T (t + 1))
    (h2 : e.conf 2 = T 2) : ∀ t, 2 ≤ t → e.conf t = T t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h2
  | succ t ht ih =>
    have ha : e.active t = fun _ => true := funext (he t)
    rw [e.step t, ha, ih, hT t ht]

/-- The ring cast of the line block covers the nodes `0, …, 4`. -/
lemma block_visits (hn : 5 ≤ n) (x : ZMod n) (hx : x.val ≤ 4) :
    ∃ i, (castU n 0 (mk5 0 1 2 3 4) i).1 = x := by
  have : NeZero n := ⟨by omega⟩
  have hxv : ((x.val : ℕ) : ZMod n) = x := ZMod.natCast_zmod_val x
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4) with
    h | h | h | h | h
  · exact ⟨0, by rw [← hxv, h]; simp [castU, mk5]⟩
  · exact ⟨1, by rw [← hxv, h]; simp [castU, mk5]⟩
  · exact ⟨2, by rw [← hxv, h]; simp [castU, mk5]⟩
  · exact ⟨3, by rw [← hxv, h]; simp [castU, mk5]⟩
  · exact ⟨4, by rw [← hxv, h]; simp [castU, mk5]⟩

/-- **The main case, `n ≥ 6`.** -/
lemma solves_big (hn : 6 ≤ n) : SolvesFSYNC walker (start5 n) ExploresTerminating := by
  have : NeZero n := ⟨by omega⟩
  intro e he
  have ha : ∀ t, e.active t = fun _ => true := fun t => funext (he t)
  have h0 : e.conf 0 = castU n 0 (mk5 0 1 2 3 4) := by rw [e.start, start5_big (by omega)]
  have h1 : e.conf 1 = castU n 0 (mk5 1 1 2 3 3) := by
    rw [e.step 0, ha, h0, stepS_castU (S := 4) (by omega) span_block, step0_line]
  have hfin : ∀ x : ZMod n, 5 ≤ x.val → (∀ t, 2 ≤ t → e.conf t = trajP n t) ∨
      (∀ t, 2 ≤ t → e.conf t = trajM n t) → ∃ t i, (e.conf t i).1 = x := by
    intro x hx5 hcase
    have hxv : ((x.val : ℕ) : ZMod n) = x := ZMod.natCast_zmod_val x
    have hlt := ZMod.val_lt x
    have hN : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
    rcases hcase with hc | hc
    · refine ⟨x.val - 2, 3, ?_⟩
      rw [hc _ (by omega)]
      unfold trajP
      rw [ifT (by omega)]
      simp only [castU, mk5_3, zero_add]
      have : ((x.val - 2 : ℕ) : ℤ) + 2 = (x.val : ℤ) := by omega
      rw [this, Int.cast_natCast, hxv]
    · refine ⟨n + 2 - x.val, 0, ?_⟩
      rw [hc _ (by omega)]
      unfold trajM
      rw [ifT (by omega)]
      simp only [castU, mk5_0]
      have : (((n + 2 - x.val : ℕ) : ℤ) + 2) = (n : ℤ) + 4 - (x.val : ℤ) := by omega
      rw [this]
      push_cast
      linear_combination hxv - hN
  have hterm : (∀ t, 2 ≤ t → e.conf t = trajP n t) ∨ (∀ t, 2 ≤ t → e.conf t = trajM n t) →
      ∃ t₀, ∀ t ≥ t₀, NoEnabled walker (e.conf t) := by
    intro hcase
    refine ⟨n, fun t ht => ?_⟩
    rcases hcase with hc | hc
    · rw [hc t (by omega)]
      unfold trajP
      rw [ifF (by omega)]
      exact (noEnabled_castU (S := 1) (by omega) span_finalP _).mpr finalP_line
    · rw [hc t (by omega)]
      unfold trajM
      rw [ifF (by omega)]
      exact (noEnabled_castU (S := 1) (by omega) span_finalM _).mpr finalM_line
  have hcase : (∀ t, 2 ≤ t → e.conf t = trajP n t) ∨ (∀ t, 2 ≤ t → e.conf t = trajM n t) := by
    by_cases hs : e.dir 1 2 = 1
    · refine Or.inl (conf_follow he _ (fun t ht s => stepP hn t ht s) ?_)
      rw [e.step 1, ha, h1, stepS_castU (S := 2) (by omega) span_one, step1_line_pos _ hs,
        trajP_two hn]
    · refine Or.inr (conf_follow he _ (fun t ht s => stepM hn t ht s) ?_)
      rw [e.step 1, ha, h1, stepS_castU (S := 2) (by omega) span_one, step1_line_neg _ hs,
        trajM_two hn]
  refine ⟨fun x => ?_, hterm hcase⟩
  rcases Nat.lt_or_ge x.val 5 with hx | hx
  · obtain ⟨i, hi⟩ := block_visits (by omega) x (by omega)
    exact ⟨0, i, by rw [h0]; exact hi⟩
  · exact hfin x hx hcase

/-- A start with no enabled robot that covers the ring is a terminating exploration. -/
lemma solves_static {c₀ : Config (ZMod n) (Fin 1) 5} (hst : NoEnabled walker c₀)
    (hcov : ∀ x : ZMod n, ∃ i, (c₀ i).1 = x) : SolvesFSYNC walker c₀ ExploresTerminating := by
  intro e _
  have hc : ∀ t, e.conf t = c₀ := by
    intro t
    induction t with
    | zero => exact e.start
    | succ t ih => rw [e.step t, ih, stepS_noEnabled hst]
  refine ⟨fun x => ?_, 0, fun t _ => ?_⟩
  · obtain ⟨i, hi⟩ := hcov x
    exact ⟨0, i, by rw [hc]; exact hi⟩
  · rw [hc]; exact hst

end Ring

/-! ## The small rings -/

/-- Five robots on a ring of `m` nodes, given by their nodes. -/
def cfgZ (m : ℕ) (a b c d e : ZMod m) : Config (ZMod m) (Fin 1) 5 :=
  ![(a, 0), (b, 0), (c, 0), (d, 0), (e, 0)]

lemma cfgZ_0 (m : ℕ) (a b c d e : ZMod m) : cfgZ m a b c d e 0 = (a, 0) := rfl
lemma cfgZ_1 (m : ℕ) (a b c d e : ZMod m) : cfgZ m a b c d e 1 = (b, 0) := rfl
lemma cfgZ_2 (m : ℕ) (a b c d e : ZMod m) : cfgZ m a b c d e 2 = (c, 0) := rfl
lemma cfgZ_3 (m : ℕ) (a b c d e : ZMod m) : cfgZ m a b c d e 3 = (d, 0) := rfl
lemma cfgZ_4 (m : ℕ) (a b c d e : ZMod m) : cfgZ m a b c d e 4 = (e, 0) := rfl

lemma card_occ_cfgZ (m : ℕ) (a b c d e y : ZMod m) : Multiset.card (occ (cfgZ m a b c d e) y) =
    (if a = y then 1 else 0) + (if b = y then 1 else 0) + (if c = y then 1 else 0) +
      (if d = y then 1 else 0) + (if e = y then 1 else 0) := by
  rw [card_occ5]; rfl

lemma start3_eq : start5 3 = cfgZ 3 0 0 0 1 2 := by
  funext i; refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;> decide

lemma start4_eq : start5 4 = cfgZ 4 0 0 1 2 3 := by
  funext i; refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;> decide

lemma start5_eq : start5 5 = cfgZ 5 0 1 2 3 4 := by
  funext i; refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;> decide

lemma static3 : NoEnabled walker (cfgZ 3 0 0 0 1 2) := by
  intro i
  fin_cases i <;>
    simp only [act, view, walker, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cfgZ_0, cfgZ_1,
      cfgZ_2, cfgZ_3, cfgZ_4, card_occ_cfgZ, leftNode, rightNode] <;>
    simp (config := { decide := true }) only [rule5, ite_true, ite_false, Option.map_none]

lemma static4 : NoEnabled walker (cfgZ 4 0 0 1 2 3) := by
  intro i
  fin_cases i <;>
    simp only [act, view, walker, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cfgZ_0, cfgZ_1,
      cfgZ_2, cfgZ_3, cfgZ_4, card_occ_cfgZ, leftNode, rightNode] <;>
    simp (config := { decide := true }) only [rule5, ite_true, ite_false, Option.map_none]

lemma static5 : NoEnabled walker (cfgZ 5 0 1 2 3 4) := by
  intro i
  fin_cases i <;>
    simp only [act, view, walker, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cfgZ_0, cfgZ_1,
      cfgZ_2, cfgZ_3, cfgZ_4, card_occ_cfgZ, leftNode, rightNode] <;>
    simp (config := { decide := true }) only [rule5, ite_true, ite_false, Option.map_none]

/-! ## The algorithm and the rows -/

/-- **Algorithm 1 of [Datta2013Local] as an algorithm of the paper model**: five robots, one
colour, the 1.block start. -/
def datta5 : RingAlgo where
  colours := 1
  robots := 5
  robots_pos := by norm_num
  rule := walker
  well := walker_wd
  start := start5

/-- **Five oblivious robots from one block explore every ring `C_n`, `n ≥ 3`, and terminate**,
in every FSYNC execution. -/
theorem datta5_solves {n : ℕ} (hn : 3 ≤ n) : SolvesTerm datta5 n := by
  change SolvesFSYNC walker (start5 n) ExploresTerminating
  rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | rfl | h
  · rw [start3_eq]
    exact solves_static static3 (by decide)
  · rw [start4_eq]
    exact solves_static static4 (by decide)
  · rw [start5_eq]
    exact solves_static static5 (by decide)
  · exact solves_big h

/-- **The start is the source's**: on every ring that can hold the team without a tower
(`n ≥ 5`), robot `i` stands on node `i`: a single 1.block of five robots. -/
theorem datta5_block {n : ℕ} (hn : 5 ≤ n) (i : Fin 5) :
    (datta5.start n i).1 = ((i : ℕ) : ZMod n) := by
  change (start5 n i).1 = _
  rw [start5_big hn]
  fin_cases i <;> simp [castU, mk5]

/-- The start is towerless (`TowerlessStart`, the class of the row's lower bound). -/
theorem datta5_towerless : TowerlessStart datta5 := by
  intro n _ hk i j hij
  change 5 ≤ n at hk
  have key : (((i : Fin 5) : ℕ) : ZMod n) = (((j : Fin 5) : ℕ) : ZMod n) :=
    (datta5_block hk i).symm.trans (hij.trans (datta5_block hk j))
  have hi : ((i : Fin 5) : ℕ) < 5 := (i : Fin 5).isLt
  have hj : ((j : Fin 5) : ℕ) < 5 := (j : Fin 5).isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at key
  exact Fin.ext key

/-- **The survey's result [Datta2013Local] on `ring-oblivious-fsync-stop`, as generated**:
five robots and one colour suffice, with Algorithm 1 of the source from the source's block
start. -/
theorem obligation_Datta2013Local_ring_oblivious_fsync_stop_0_block :
    Claims.exploration_luminous.obligation_Datta2013Local_ring_oblivious_fsync_stop_0
      model_ring_oblivious_fsync_stop model_ring_oblivious_fsync_stop_assumptions
      (fun a => TowerlessStart a.1) := by
  refine ⟨⟨⟨datta5, rfl⟩, datta5_towerless⟩, fun _ => ?_, fun _ => le_rfl, trivial, trivial,
    ⟨⟨6, by decide⟩, trivial⟩, ?_⟩
  · change 5 ≤ 5
    decide
  · intro w _
    exact datta5_solves w.2

/-- The generated row over the class `TowerlessStart` (hub task 702: the result row is stated over
the source's towerless starts, [Datta2013Local] Definition 2.1 p. 5), under the name the acceptance
script reads; the proof is `obligation_Datta2013Local_ring_oblivious_fsync_stop_0_block`. -/
theorem obligation_Datta2013Local_ring_oblivious_fsync_stop_0_proved :
    Claims.exploration_luminous.obligation_Datta2013Local_ring_oblivious_fsync_stop_0
      model_ring_oblivious_fsync_stop model_ring_oblivious_fsync_stop_assumptions
      (fun a => TowerlessStart a.1) :=
  obligation_Datta2013Local_ring_oblivious_fsync_stop_0_block

/-- The program class `TowerlessStart` of the row's lower bound
(`obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0`) has a solver in the model: the
lower bound is not vacuous for want of a solver. -/
theorem programsMet_towerless :
    model_ring_oblivious_fsync_stop.ProgramsMet (fun a => TowerlessStart a.1) :=
  ⟨⟨datta5, rfl⟩, datta5_towerless, ⟨⟨6, by decide⟩, trivial⟩, fun w _ => datta5_solves w.2⟩

#print axioms datta5_solves
#print axioms obligation_Datta2013Local_ring_oblivious_fsync_stop_0_block
#print axioms programsMet_towerless

end MobilityMatters.Survey.ExplorationLuminous.Datta2013Block
