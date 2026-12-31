module

public import MobilityMatters.Survey.ExplorationLuminous.RingStopOneColour
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingObliviousFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingObliviousFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingObliviousFsyncStop

@[expose] public section

/-!
# Four robots with one colour explore every ring and terminate (FSYNC, `φ = 1`)

Over the generated model `model_ring_fsync_stop` (the paper's model of [Ooshita2022Ring] on every
ring `C_n`, `n ≥ 3`, with a designated start in which towers are allowed), **four robots with a
single colour explore every ring and terminate** (`walker4Ring_solves`).  So the survey's lower
bound attributed to [Datta2013Local] on this variant ("at least two colours" for three or four
oblivious robots, `obligation_lb_Datta2013Local_ring_fsync_stop_1` as generated until 22 Nov 2026,
over every designated start) is **refuted in this model**
(`not_lb_Datta2013Local_ring_fsync_stop_1`; the source assumes towerless starts and is not
contradicted, hub task 250), and the one-colour agent number of the model is
exactly four (`one_colour_agents_four`, with `RingStopOneColour.three_robots_one_colour_not_term`
and `GeneratedRing.fewer_than_three_fail`).

## The algorithm (`walker`)

A robot sees the numbers of robots `l`, `o`, `r` on its left neighbour, its own node and its right
neighbour.  The rules (read in both orientations, so the table is well-defined):

* `o = 1`, a tower of two on one side, at most one robot on the other: move to the tower;
* `o = 2` (a robot of a tower of two), one robot on one side, none on the other: move to the
  empty side.

The start on the ring of `n` nodes: a landmark robot on node `0`, a robot on node `1` and a tower
of two on node `2`.  The robot and the tower walk together, the tower first, one node per round:
at time `t ≤ n - 3` the robot is on `t + 1` and the tower on `t + 2`, and the landmark (alone, or
with the walker on one side only) is not enabled.  At time `n - 3` the tower is on `n - 1`, next
to the landmark: the tower (one robot on each side) stays, and the robot and the landmark (a
tower of two on one side, at most one robot on the other) both move to it.  At time `n - 2` the
four robots form a tower on `n - 1`, and no robot is enabled.  No rule uses `← ∨ →`, so every
FSYNC execution is this one.

## Why this does not contradict [Datta2013Local]

Definition 2.1 of [Datta2013Local] asks a protocol to work from **every towerless** start, and
the case `k = 4` of Theorem 3.2 treats the start that is a single 1.block of four robots.  The
start here has a tower (as do the starts of the model of the variant, [Ooshita2022Ring] §2.1),
and it is designated.  The walker is the walker of Algorithm 1 of [Datta2013Local] (a tower and
a robot, rules `1A3`, `2A4`), with a single robot as the landmark instead of a tower; the fifth
robot of that algorithm only serves to build the tower from a towerless 1.block.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RingStopFourOblivious

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GeneratedRing
open MobilityMatters.Survey.ExplorationLuminous.RingStopOneColour
  (castU SpanLe stepS_castU noEnabled_castU stepS_noEnabled ifT ifF
    three_robots_one_colour_not_term)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The rule table -/

/-- The rule, on the numbers of robots on the left neighbour, the own node and the right
neighbour. -/
def rule4 (l o r : ℕ) : Option (Fin 1 × Move) :=
  if o = 1 ∧ r = 2 ∧ l ≤ 1 then some (0, .right)
  else if o = 1 ∧ l = 2 ∧ r ≤ 1 then some (0, .left)
  else if o = 2 ∧ l = 1 ∧ r = 0 then some (0, .right)
  else if o = 2 ∧ r = 1 ∧ l = 0 then some (0, .left)
  else none

/-- **The walker**: one colour, the rule `rule4` on the numbers of robots. -/
def walker : Algo (Fin 1) := fun v =>
  rule4 (Multiset.card v.left) (Multiset.card v.own) (Multiset.card v.right)

lemma rule4_rev (l o r : ℕ) : rule4 r o l = (rule4 l o r).map mirrorAct := by
  unfold rule4
  split_ifs <;> simp_all [mirrorAct, Move.mirror]

/-- The rule table is well-defined: it reads the same in both orientations. -/
theorem walker_wd : WellDefined walker := by
  intro v
  exact rule4_rev _ _ _

/-! ## On the line -/

/-- Four robots on the line, at `a`, `b`, `c`, `d`. -/
def mk4 (a b c d : ℤ) : Config ℤ (Fin 1) 4 := ![(a, 0), (b, 0), (c, 0), (d, 0)]

lemma mk4_0 (a b c d : ℤ) : mk4 a b c d 0 = (a, 0) := rfl
lemma mk4_1 (a b c d : ℤ) : mk4 a b c d 1 = (b, 0) := rfl
lemma mk4_2 (a b c d : ℤ) : mk4 a b c d 2 = (c, 0) := rfl
lemma mk4_3 (a b c d : ℤ) : mk4 a b c d 3 = (d, 0) := rfl

lemma card_occ4 {G : Type} [CommRing G] [DecidableEq G] (c : Config G (Fin 1) 4) (y : G) :
    Multiset.card (occ c y) = (if (c 0).1 = y then 1 else 0) + (if (c 1).1 = y then 1 else 0) +
      (if (c 2).1 = y then 1 else 0) + (if (c 3).1 = y then 1 else 0) := by
  unfold occ
  rw [Fin.sum_univ_four]
  simp only [Multiset.card_add]
  split_ifs <;> rfl

lemma card_occ_mk4 (a b c d y : ℤ) : Multiset.card (occ (mk4 a b c d) y) =
    (if a = y then 1 else 0) + (if b = y then 1 else 0) + (if c = y then 1 else 0) +
      (if d = y then 1 else 0) := by
  rw [card_occ4]; rfl

/-- A walking round on the line: the landmark on `0`, the robot on `t + 1`, the tower on
`t + 2`. -/
lemma walk_line (t : ℕ) (s : Fin 4 → ℤ) :
    stepS walker (mk4 0 ((t : ℤ) + 1) ((t : ℤ) + 2) ((t : ℤ) + 2)) (fun _ => true) s =
      mk4 0 ((t : ℤ) + 2) ((t : ℤ) + 3) ((t : ℤ) + 3) := by
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mk4_0, mk4_1, mk4_2, mk4_3, card_occ_mk4, leftNode, rightNode] <;>
    simp (disch := omega) only [rule4, target, leftNode, rightNode, ifT, ifF, ite_true,
      Option.map_none, Option.map_some, mk4_0, mk4_1, mk4_2, mk4_3] <;>
    (try split_ifs) <;> (try simp_all) <;> omega

/-- The arrival on the line: the tower on `0`, the robot on `-1`, the landmark on `1`. -/
lemma arrive_line (s : Fin 4 → ℤ) :
    stepS walker (mk4 1 (-1) 0 0) (fun _ => true) s = mk4 0 0 0 0 := by
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, mk4_0, mk4_1, mk4_2, mk4_3, card_occ_mk4, leftNode, rightNode] <;>
    simp (disch := omega) only [rule4, target, leftNode, rightNode, ifT, ifF, ite_true,
      Option.map_none, Option.map_some, mk4_0, mk4_1, mk4_2, mk4_3] <;>
    simp_all

/-- The final tower of four is not enabled. -/
lemma final_line : NoEnabled walker (mk4 0 0 0 0) := by
  intro i
  fin_cases i <;>
    simp only [act, view, walker, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mk4_0, mk4_1,
      mk4_2, mk4_3, card_occ_mk4, leftNode, rightNode] <;>
    simp (disch := omega) only [rule4, ifT, ifF, Option.map_none]

/-! ## On the ring -/

section Ring

variable {n : ℕ}

lemma span_walk {t : ℕ} (ht : t + 4 ≤ n) :
    SpanLe (n - 2) (mk4 0 ((t : ℤ) + 1) ((t : ℤ) + 2) ((t : ℤ) + 2)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mk4] <;> omega

lemma span_arrive : SpanLe 2 (mk4 1 (-1) 0 0) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mk4]

lemma span_final : SpanLe 0 (mk4 0 0 0 0) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mk4]

/-- The configuration at time `t` on the ring of `n` nodes. -/
def traj (n : ℕ) (t : ℕ) : Config (ZMod n) (Fin 1) 4 :=
  if t + 3 ≤ n then castU n 0 (mk4 0 ((t : ℤ) + 1) ((t : ℤ) + 2) ((t : ℤ) + 2))
  else castU n (-1) (mk4 0 0 0 0)

/-- **The start**: the landmark on `0`, a robot on `1`, a tower of two on `2`. -/
def start4 (n : ℕ) : Config (ZMod n) (Fin 1) 4 := castU n 0 (mk4 0 1 2 2)

lemma traj_zero (hn : 3 ≤ n) : traj n 0 = start4 n := by
  unfold traj start4
  rw [ifT (by omega)]
  norm_num

/-- At time `n - 3` the configuration is the arrival, seen from the node `-1`. -/
lemma traj_arrive (m : ℕ) :
    castU (m + 3) 0 (mk4 0 ((m : ℤ) + 1) ((m : ℤ) + 2) ((m : ℤ) + 2)) =
      castU (m + 3) (-1) (mk4 1 (-1) 0 0) := by
  have h0 : ((m + 3 : ℕ) : ZMod (m + 3)) = 0 := ZMod.natCast_self _
  push_cast at h0
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;> simp only [castU, mk4_0, mk4_1, mk4_2, mk4_3, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> push_cast <;>
    first | ring1 | linear_combination h0

/-- Four robots on the ring of three nodes. -/
def cfg3 (a b c d : ZMod 3) : Config (ZMod 3) (Fin 1) 4 := ![(a, 0), (b, 0), (c, 0), (d, 0)]

lemma cfg3_0 (a b c d : ZMod 3) : cfg3 a b c d 0 = (a, 0) := rfl
lemma cfg3_1 (a b c d : ZMod 3) : cfg3 a b c d 1 = (b, 0) := rfl
lemma cfg3_2 (a b c d : ZMod 3) : cfg3 a b c d 2 = (c, 0) := rfl
lemma cfg3_3 (a b c d : ZMod 3) : cfg3 a b c d 3 = (d, 0) := rfl

lemma card_occ_cfg3 (a b c d y : ZMod 3) : Multiset.card (occ (cfg3 a b c d) y) =
    (if a = y then 1 else 0) + (if b = y then 1 else 0) + (if c = y then 1 else 0) +
      (if d = y then 1 else 0) := by
  rw [card_occ4]; rfl

/-- The arrival on the ring of three nodes, where the robot and the landmark are neighbours. -/
lemma arrive_three (s : Fin 4 → ℤ) :
    stepS walker (castU 3 (-1) (mk4 1 (-1) 0 0)) (fun _ => true) s =
      castU 3 (-1) (mk4 0 0 0 0) := by
  have hc : castU 3 (-1) (mk4 1 (-1) 0 0) = cfg3 0 1 2 2 := by
    funext i; refine Prod.ext ?_ (Subsingleton.elim _ _)
    fin_cases i <;> decide
  have hf : castU 3 (-1) (mk4 0 0 0 0) = cfg3 2 2 2 2 := by
    funext i; refine Prod.ext ?_ (Subsingleton.elim _ _)
    fin_cases i <;> decide
  rw [hc, hf]
  funext i
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  fin_cases i <;>
    simp only [stepS, newPos, act, view, walker, ite_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, cfg3_0, cfg3_1, cfg3_2, cfg3_3, card_occ_cfg3, leftNode, rightNode] <;>
    simp (config := { decide := true }) only [rule4, target, leftNode, rightNode, ite_true,
      ite_false, Option.map_none, Option.map_some, cfg3_0, cfg3_1, cfg3_2, cfg3_3]

/-- **One round** of the walker on the ring of `n ≥ 3` nodes. -/
lemma step_traj (hn : 3 ≤ n) (t : ℕ) (s : Fin 4 → ℤ) :
    stepS walker (traj n t) (fun _ => true) s = traj n (t + 1) := by
  rcases Nat.lt_or_ge (t + 3) n with h | h
  · -- walking
    unfold traj
    rw [ifT (by omega), ifT (by omega), stepS_castU (S := n - 2) (by omega) (span_walk h),
      walk_line]
    have e1 : ((t + 1 : ℕ) : ℤ) + 1 = (t : ℤ) + 2 := by push_cast; ring
    have e2 : ((t + 1 : ℕ) : ℤ) + 2 = (t : ℤ) + 3 := by push_cast; ring
    rw [e1, e2]
  · rcases Nat.eq_or_lt_of_le h with h | h
    · -- the arrival
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      obtain rfl : m = t := by omega
      unfold traj
      rw [ifT (by omega), ifF (by omega), traj_arrive]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; exact arrive_three s
      · rw [stepS_castU (S := 2) (by omega) span_arrive, arrive_line]
    · -- the final tower
      unfold traj
      rw [ifF (by omega), ifF (by omega)]
      exact stepS_noEnabled ((noEnabled_castU (S := 0) (by omega) span_final _).mpr final_line)
        _ _

/-- Every FSYNC execution of the walker is `traj`. -/
lemma conf_eq_traj (hn : 3 ≤ n) {e : Execution walker (start4 n)} (he : e.IsFSYNC) :
    ∀ t, e.conf t = traj n t := by
  intro t
  induction t with
  | zero => rw [e.start, traj_zero hn]
  | succ t ih =>
    have ha : e.active t = fun _ => true := funext (he t)
    rw [e.step t, ha, ih, step_traj hn]

/-- **The walker explores the ring of `n ≥ 3` nodes and terminates**, in every FSYNC execution. -/
theorem walker_solves (hn : 3 ≤ n) : SolvesFSYNC walker (start4 n) ExploresTerminating := by
  have : NeZero n := ⟨by omega⟩
  intro e he
  have hc := conf_eq_traj hn he
  refine ⟨fun x => ?_, n, fun t ht => ?_⟩
  · have hx : ((x.val : ℕ) : ZMod n) = x := ZMod.natCast_zmod_val x
    have hlt := ZMod.val_lt x
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ 2 ≤ x.val) with h | h | h
    · refine ⟨0, 0, ?_⟩
      rw [hc, traj_zero hn]
      conv_rhs => rw [← hx, h]
      simp [start4, castU, mk4]
    · refine ⟨0, 1, ?_⟩
      rw [hc, traj_zero hn]
      conv_rhs => rw [← hx, h]
      simp [start4, castU, mk4]
    · refine ⟨x.val - 2, 2, ?_⟩
      rw [hc]
      unfold traj
      rw [ifT (by omega)]
      simp only [castU, mk4_2, zero_add]
      have : ((x.val - 2 : ℕ) : ℤ) + 2 = (x.val : ℤ) := by omega
      rw [this, Int.cast_natCast, hx]
  · rw [hc]
    unfold traj
    rw [ifF (by omega)]
    exact (noEnabled_castU (S := 0) (by omega) span_final _).mpr final_line

end Ring

/-! ## The algorithm of the paper's model, and the rows -/

/-- **The walker as an algorithm of the paper's model**: four robots, one colour. -/
def walker4Ring : RingAlgo where
  colours := 1
  robots := 4
  robots_pos := by norm_num
  rule := walker
  well := walker_wd
  start := start4

/-- **Four robots with one colour explore every ring `C_n`, `n ≥ 3`, and terminate.** -/
theorem walker4Ring_solves {n : ℕ} (hn : 3 ≤ n) : SolvesTerm walker4Ring n :=
  walker_solves hn

/-- The four-robot walker meets the survey's upper bound in the oblivious ring model, over all
programs (a towered designated start). The generated result row is stated over the source's
towerless starts since hub task 702, so this is its former class-free statement written out. -/
theorem oblivious_fsync_result :
    MobilityMatters.Formalization.Claim model_ring_oblivious_fsync_stop
      (MobilityMatters.Formalization.Bound.atMost (fun _ => 5))
      (MobilityMatters.Formalization.Bound.atMost (fun _ => 1))
      MobilityMatters.Formalization.Bound.finite MobilityMatters.Formalization.Bound.finite := by
  refine ⟨⟨walker4Ring, rfl⟩, fun _ => ?_, fun _ => le_rfl, trivial, trivial,
    ⟨⟨6, by decide⟩, trivial⟩, ?_⟩
  · change 4 ≤ 5
    decide
  · intro w _
    exact walker4Ring_solves w.2

/-- One colour is sufficient, and every program of this oblivious model has one colour. -/
theorem oblivious_fsync_colours :
    Claims.exploration_luminous.obligation_optimal_colours_ring_oblivious_fsync_stop
      model_ring_oblivious_fsync_stop model_ring_oblivious_fsync_stop_assumptions := by
  refine ⟨⟨⟨walker4Ring, rfl⟩, le_rfl, ⟨⟨6, by decide⟩, trivial⟩,
    fun w _ => walker4Ring_solves w.2⟩, ?_⟩
  intro alg _
  exact le_of_eq alg.2.symm

/-- **The survey's colour lower bound for at most four robots, read over every designated start,
is refuted in the Lean model of `ring-fsync-stop`**: the walker (four robots, one colour, a
towered start) explores every ring and terminates.  The statement is the row
`obligation_lb_Datta2013Local_ring_fsync_stop_1` as it was generated until 22 Nov 2026, written
out.  The source is not contradicted: its bound assumes towerless starts ([Datta2013Local]
Definition 2.1, p. 5) and rings of more than seven nodes (Theorem 3.2, p. 12); the row is now
stated over that class (hub task 250) and proved there
(`RingFsyncStopTowerless.obligation_lb_Datta2013Local_ring_fsync_stop_1_proved`). -/
theorem not_lb_Datta2013Local_ring_fsync_stop_1 :
    ¬ QuestionOn model_ring_fsync_stop (fun _ => True) (Bound.atMost (fun _ => 4))
      (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite := by
  intro h
  exact h ⟨walker4Ring, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial,
    ⟨ring6, trivial, trivial⟩, fun w _ _ => walker4Ring_solves w.2⟩

/-- **With one colour, four robots are necessary and sufficient** for terminating exploration
of every ring (FSYNC, `φ = 1`, designated starts, towers allowed): the walker, and no algorithm
with at most three robots and at most one colour. -/
theorem one_colour_agents_four :
    (∃ alg : RingAlgo, alg.robots = 4 ∧ alg.colours = 1 ∧ ∀ n, 3 ≤ n → SolvesTerm alg n) ∧
      ∀ alg : RingAlgo, alg.colours ≤ 1 → alg.robots ≤ 3 → ∃ n, 3 ≤ n ∧ ¬ SolvesTerm alg n := by
  refine ⟨⟨walker4Ring, rfl, rfl, fun n hn => walker4Ring_solves hn⟩, fun alg hc hk => ?_⟩
  rcases Nat.lt_or_ge alg.robots 3 with h | h
  · by_contra hall
    push Not at hall
    exact fewer_than_three_fail alg h hall
  · exact three_robots_one_colour_not_term alg (by omega) hc

#print axioms walker_solves
#print axioms not_lb_Datta2013Local_ring_fsync_stop_1
#print axioms one_colour_agents_four

end MobilityMatters.Survey.ExplorationLuminous.RingStopFourOblivious
