module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.Abstract
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingObliviousAsyncStop

@[expose] public section

/-!
# The abstract robots of [Datta2013Local] and the generated model `ring-oblivious-async-stop`

The bridge between `DattaLower/Abstract.lean` and `model_ring_oblivious_async_stop`
(`Survey/ExplorationLuminous/DattaLower.lean` uses it).

* **The rule of an algorithm** (`ruleOf`): the action the program computes on the **canonical
  view** (`canonView`: origin `0`, the numbers of robots `a`, `m`, `b` on the local nodes `n - 1`,
  `0`, `1`, every robot showing the initial light), read as stay / step back / step ahead.  An
  oblivious algorithm has one colour and one state, so this is all it can compute from.
* **The transfer** (`bridge`): an abstract run of `ruleOf alg n` from a towerless start is a run of
  the model on the ring of `n` nodes whose start is that placement — the frame of a robot activated
  with the orientation `o` on the node `u` is `x ↦ x - u` or `x ↦ u - x`, under which the robot reads
  exactly the canonical view —; the instance is admitted (the start is injective), and if the
  abstract run does not explore and stop, the algorithm does not solve the instance.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.Bridge

open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.DattaLower.Abstract

/-- The **canonical view** with `a`, `m`, `b` robots on the local nodes `n - 1`, `0`, `1`, every
robot showing the light `lt`. -/
def canonView {c : ℕ} (n : ℕ) (hn : 2 ≤ n) (lt : Fin c) (a m b : ℕ) :
    MobilityMatters.Graphs.HopView (Fin n) (Fin c) where
  visible := {x | x.val = 0 ∨ x.val = 1 ∨ x.val = n - 1}
  colours := fun x =>
    if x.val = 0 then Multiset.replicate m lt
    else if x.val = 1 then Multiset.replicate b lt
    else if x.val = n - 1 then Multiset.replicate a lt else 0
  origin := ⟨0, by omega⟩

/-- **The rule of an algorithm** on the ring of `n` nodes: the action computed on the canonical
view, read as stay (`none`), step back to the local node `n - 1` (`some false`) or step ahead to the
local node `1` (`some true`); a step elsewhere is ignored by the engine, so it is read as stay. -/
noncomputable def ruleOf (alg : model_ring_oblivious_async_stop.Algo) (n : ℕ) : Rule :=
  fun a m b =>
    if hn : 2 ≤ n then
      match (alg.1.program.compute n alg.1.program.init
          (canonView n hn alg.1.program.initLight a m b)).2.2 with
      | .stay => none
      | .step x => if x.val = 1 then some true else if x.val = n - 1 then some false else none
    else none

/-! ### The ring of `m + 2` nodes, read in `ZMod (m + 2)` -/

/-- The value of `1` on the ring of `m + 2` nodes. -/
theorem val_one_ring (m : ℕ) : (1 : ZMod (m + 2)).val = 1 :=
  ZMod.val_one'' (by omega)

/-- The step ahead in the orientation `true` is `1`. -/
theorem dir_true (n : ℕ) : dir n true = 1 := rfl

/-- The step ahead in the orientation `false` is `-1`. -/
theorem dir_false (n : ℕ) : dir n false = -1 := rfl

/-- Adjacency on the ring of `m + 2` nodes, read in `ZMod (m + 2)`. -/
theorem adjZ (m : ℕ) (a b : ZMod (m + 2)) :
    (MobilityMatters.Graphs.RingGraph (m + 2)).Adj a b ↔ (a - b).val = 1 ∨ (b - a).val = 1 :=
  SimpleGraph.cycleGraph_adj'

/-- A node of value `0` is `0`. -/
theorem eq_zero_of_val (m : ℕ) (x : ZMod (m + 2)) (h : x.val = 0) : x = 0 :=
  (ZMod.val_eq_zero x).mp h

/-- A node of value `1` is `1`. -/
theorem eq_one_of_val (m : ℕ) (x : ZMod (m + 2)) (h : x.val = 1) : x = 1 :=
  ZMod.val_injective (m + 2) (h.trans (val_one_ring m).symm)

/-- A node of value `m + 1` is `-1`. -/
theorem eq_neg_one_of_val (m : ℕ) (x : ZMod (m + 2)) (h : x.val = m + 2 - 1) : x = -1 := by
  have h1 : (x + 1).val = 0 := by
    rw [ZMod.val_add, h, val_one_ring, show m + 2 - 1 + 1 = m + 2 by omega, Nat.mod_self]
  exact eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).mp h1)

/-- The distance on the ring from `u` to `u + x` is the shorter of `x` and `m + 2 - x`. -/
theorem dist_add (m : ℕ) (u x : ZMod (m + 2)) :
    MobilityMatters.Graphs.ringDist (m + 2) u (u + x) = min x.val (m + 2 - x.val) := by
  have h1 : Fin.val (n := m + 2) (u + x) = (u.val + x.val) % (m + 2) := ZMod.val_add u x
  have h2 : Fin.val (n := m + 2) u = u.val := rfl
  have hu : u.val < m + 2 := ZMod.val_lt u
  have hx : x.val < m + 2 := ZMod.val_lt x
  unfold MobilityMatters.Graphs.ringDist MobilityMatters.Graphs.cycleDist
    MobilityMatters.Graphs.nodeDiff
  rw [h1, h2]
  rcases Nat.lt_or_ge (u.val + x.val) (m + 2) with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show u.val + x.val - (m + 2) < m + 2 by omega)]
    split_ifs <;> omega

/-! ### The frames of the robots -/

/-- The frame `x ↦ x - u` of a robot on the node `u` with the orientation `true`. -/
def frameT (m : ℕ) (u : ZMod (m + 2)) :
    MobilityMatters.Graphs.Frame (MobilityMatters.Graphs.RingGraph (m + 2)) where
  toFun := fun (x : ZMod (m + 2)) => x - u
  invFun := fun (x : ZMod (m + 2)) => u + x
  left_inv := fun (x : ZMod (m + 2)) => show u + (x - u) = x by ring
  right_inv := fun (x : ZMod (m + 2)) => show u + x - u = x by ring
  adj := fun (a b : ZMod (m + 2)) => by
    show (MobilityMatters.Graphs.RingGraph (m + 2)).Adj a b ↔
      (MobilityMatters.Graphs.RingGraph (m + 2)).Adj (a - u) (b - u)
    rw [adjZ, adjZ, show a - u - (b - u) = a - b by ring, show b - u - (a - u) = b - a by ring]

/-- The frame `x ↦ u - x` of a robot on the node `u` with the orientation `false`. -/
def frameF (m : ℕ) (u : ZMod (m + 2)) :
    MobilityMatters.Graphs.Frame (MobilityMatters.Graphs.RingGraph (m + 2)) where
  toFun := fun (x : ZMod (m + 2)) => u - x
  invFun := fun (x : ZMod (m + 2)) => u - x
  left_inv := fun (x : ZMod (m + 2)) => show u - (u - x) = x by ring
  right_inv := fun (x : ZMod (m + 2)) => show u - (u - x) = x by ring
  adj := fun (a b : ZMod (m + 2)) => by
    show (MobilityMatters.Graphs.RingGraph (m + 2)).Adj a b ↔
      (MobilityMatters.Graphs.RingGraph (m + 2)).Adj (u - a) (u - b)
    rw [adjZ, adjZ, show u - a - (u - b) = b - a by ring, show u - b - (u - a) = a - b by ring]
    exact Or.comm

/-- The frame of a robot on the node `u` activated with the orientation `o`: `x ↦ x - u` or
`x ↦ u - x`; its local node `1` is the node ahead, `u + dir o`. -/
def frameOf (m : ℕ) (u : ZMod (m + 2)) :
    Bool → MobilityMatters.Graphs.Frame (MobilityMatters.Graphs.RingGraph (m + 2))
  | true => frameT m u
  | false => frameF m u

/-- The local node `0` is the robot's own node. -/
theorem frameOf_inv_zero (m : ℕ) (u : ZMod (m + 2)) (o : Bool) :
    (frameOf m u o).invFun (0 : ZMod (m + 2)) = u := by
  cases o
  · show u - 0 = u
    ring
  · show u + 0 = u
    ring

/-- The local node `1` is the node ahead. -/
theorem frameOf_inv_one (m : ℕ) (u : ZMod (m + 2)) (o : Bool) :
    (frameOf m u o).invFun (1 : ZMod (m + 2)) = u + dir (m + 2) o := by
  cases o
  · show u - 1 = u + -1
    ring
  · show u + 1 = u + 1
    rfl

/-- The local node `-1` is the node behind. -/
theorem frameOf_inv_neg_one (m : ℕ) (u : ZMod (m + 2)) (o : Bool) :
    (frameOf m u o).invFun (-1 : ZMod (m + 2)) = u - dir (m + 2) o := by
  cases o
  · show u - -1 = u - -1
    rfl
  · show u + -1 = u - 1
    ring

/-- The robot's own node has the local name `0`. -/
theorem frameOf_origin (m : ℕ) (u : ZMod (m + 2)) (o : Bool) :
    (frameOf m u o).toFun u = (⟨0, by omega⟩ : Fin (m + 2)) := by
  have h : (frameOf m u o).toFun u = (0 : ZMod (m + 2)) := by
    cases o
    · show u - u = 0
      ring
    · show u - u = 0
      ring
  apply Fin.ext
  rw [h]
  exact ZMod.val_zero (n := m + 2)

/-- The distance from the robot's node to its local node `x`. -/
theorem dist_frame (m : ℕ) (u x : ZMod (m + 2)) (o : Bool) :
    MobilityMatters.Graphs.ringDist (m + 2) u ((frameOf m u o).invFun x) =
      min x.val (m + 2 - x.val) := by
  cases o
  · show MobilityMatters.Graphs.ringDist (m + 2) u (u - x) = _
    rw [MobilityMatters.Graphs.ringDist_comm (m + 2) u (u - x)]
    have h := dist_add m (u - x) x
    rw [sub_add_cancel] at h
    exact h
  · exact dist_add m u x

/-- The node ahead is adjacent. -/
theorem adj_add_dir (m : ℕ) (u : ZMod (m + 2)) (o : Bool) :
    (MobilityMatters.Graphs.RingGraph (m + 2)).Adj u (u + dir (m + 2) o) := by
  rw [adjZ]
  cases o
  · left
    rw [dir_false, show u - (u + -1) = 1 by ring]
    exact val_one_ring m
  · right
    rw [dir_true, show u + 1 - u = 1 by ring]
    exact val_one_ring m

/-- The node behind is adjacent. -/
theorem adj_sub_dir (m : ℕ) (u : ZMod (m + 2)) (o : Bool) :
    (MobilityMatters.Graphs.RingGraph (m + 2)).Adj u (u - dir (m + 2) o) := by
  rw [adjZ]
  cases o
  · right
    rw [dir_false, show u - -1 - u = 1 by ring]
    exact val_one_ring m
  · left
    rw [dir_true, show u - (u - 1) = 1 by ring]
    exact val_one_ring m

/-- The local node `x` is adjacent to the robot's node exactly when it is `1` or `-1`. -/
theorem adj_frame (m : ℕ) (u : ZMod (m + 2)) (o : Bool) (x : ZMod (m + 2)) :
    (MobilityMatters.Graphs.RingGraph (m + 2)).Adj u ((frameOf m u o).invFun x) ↔
      (x.val = 1 ∨ x.val = m + 2 - 1) := by
  constructor
  · intro h
    have h1 := MobilityMatters.Graphs.ringDist_adj (m + 2) (by omega) h
    rw [dist_frame] at h1
    have hx : x.val < m + 2 := ZMod.val_lt x
    omega
  · rintro (h | h)
    · rw [eq_one_of_val m x h, frameOf_inv_one]
      exact adj_add_dir m u o
    · rw [eq_neg_one_of_val m x h, frameOf_inv_neg_one]
      exact adj_sub_dir m u o

/-! ### The view of a robot is the canonical view -/

/-- The colours on a node, when every robot shows the light `lt`: `lt`, as many times as there
are robots on the node. -/
theorem coloursAt_eq {k c : ℕ} (m : ℕ) (pos : Fin k → ZMod (m + 2)) (lt : Fin c)
    (w : Fin (m + 2)) :
    MobilityMatters.Graphs.coloursAt (V := Fin (m + 2)) (fun j => (pos j, lt)) w =
      Multiset.replicate (count pos w) lt := by
  rw [Multiset.eq_replicate]
  constructor
  · simp only [MobilityMatters.Graphs.coloursAt, Multiset.card_map]
    rfl
  · intro b hb
    unfold MobilityMatters.Graphs.coloursAt at hb
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hb
    exact hj.symm

/-- **The view**: a robot on the node `pos i`, activated with the orientation `o i`, every robot
showing the light `lt`, reads the canonical view of the numbers of robots on the nodes behind it,
on its node and ahead of it. -/
theorem view_eq {k c : ℕ} (m : ℕ) (hn : 2 ≤ m + 2) (pos : Fin k → ZMod (m + 2)) (lt : Fin c)
    (o : Fin k → Bool) (i : Fin k) :
    MobilityMatters.Graphs.hopView (MobilityMatters.Graphs.RingGraph (m + 2))
        (MobilityMatters.Graphs.ringDist_isHopDistance (m + 2) hn) 1
        (fun j => frameOf m (pos j) (o j)) (fun j => (pos j, lt)) i =
      canonView (m + 2) hn lt (count pos (pos i - dir (m + 2) (o i))) (count pos (pos i))
        (count pos (pos i + dir (m + 2) (o i))) := by
  have hdist : ∀ x : ZMod (m + 2), MobilityMatters.Graphs.ringDist (m + 2) (pos i)
      ((frameOf m (pos i) (o i)).invFun x) ≤ 1 ↔
      (Fin.val (n := m + 2) x = 0 ∨ Fin.val (n := m + 2) x = 1 ∨
        Fin.val (n := m + 2) x = m + 2 - 1) := by
    intro x
    rw [dist_frame]
    have hx : x.val < m + 2 := ZMod.val_lt x
    show min x.val (m + 2 - x.val) ≤ 1 ↔ (x.val = 0 ∨ x.val = 1 ∨ x.val = m + 2 - 1)
    omega
  unfold MobilityMatters.Graphs.hopView canonView
  congr 1
  · ext x
    exact hdist x
  · funext x
    show (if MobilityMatters.Graphs.ringDist (m + 2) (pos i) ((frameOf m (pos i) (o i)).invFun x) ≤ 1
      then MobilityMatters.Graphs.coloursAt (V := Fin (m + 2)) (fun j => (pos j, lt))
        ((frameOf m (pos i) (o i)).invFun x) else 0) = _
    rw [coloursAt_eq m pos lt]
    by_cases h0 : Fin.val (n := m + 2) x = 0
    · rw [ite_eq_left h0, ite_eq_left ((hdist x).mpr (Or.inl h0)), eq_zero_of_val m x h0,
        frameOf_inv_zero]
    · by_cases h1 : Fin.val (n := m + 2) x = 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left ((hdist x).mpr (Or.inr (Or.inl h1))),
          eq_one_of_val m x h1, frameOf_inv_one]
      · by_cases h2 : Fin.val (n := m + 2) x = m + 2 - 1
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2,
            ite_eq_left ((hdist x).mpr (Or.inr (Or.inr h2))), eq_neg_one_of_val m x h2,
            frameOf_inv_neg_one]
        · have hnd : ¬ (MobilityMatters.Graphs.ringDist (m + 2) (pos i)
              ((frameOf m (pos i) (o i)).invFun x) ≤ 1) := fun h => by
            rcases (hdist x).mp h with h | h | h
            · exact h0 h
            · exact h1 h
            · exact h2 h
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hnd]
  · exact frameOf_origin m (pos i) (o i)

/-! ### The move of a robot is the move of the abstract rule -/

/-- How the rule reads an action computed on the canonical view (as in `ruleOf`). -/
def readAct (n : ℕ) : MobilityMatters.Graphs.RobotAct (Fin n) → Option Bool
  | .stay => none
  | .step x => if x.val = 1 then some true else if x.val = n - 1 then some false else none

/-- `readAct` on a step. -/
theorem readAct_step (n : ℕ) (x : Fin n) :
    readAct n (.step x) = if x.val = 1 then some true else if x.val = n - 1 then some false
      else none := rfl

/-- The rule of an algorithm, on the ring of `m + 2` nodes. -/
theorem ruleOf_eq (alg : model_ring_oblivious_async_stop.Algo) (m : ℕ) (hn : 2 ≤ m + 2)
    (a b c : ℕ) :
    ruleOf alg (m + 2) a b c = readAct (m + 2) (alg.1.program.compute (m + 2) alg.1.program.init
      (canonView (m + 2) hn alg.1.program.initLight a b c)).2.2 := by
  unfold ruleOf
  rw [dite_eq_left hn]
  generalize (alg.1.program.compute (m + 2) alg.1.program.init
    (canonView (m + 2) hn alg.1.program.initLight a b c)).2.2 = act
  cases act <;> rfl

/-- **The move**: the engine moves a robot of an oblivious algorithm, every robot showing the
initial light, under the frames `frameOf`, exactly as the abstract rule `ruleOf` moves it. -/
theorem move_eq (alg : model_ring_oblivious_async_stop.Algo) (m : ℕ) (hn : 2 ≤ m + 2)
    (pos : Fin alg.1.program.robots → ZMod (m + 2)) (o : Fin alg.1.program.robots → Bool)
    (i : Fin alg.1.program.robots) :
    (MobilityMatters.Assemble.GraphRobots.graphSystem (m + 2) hn 1 (Fin alg.1.colours)
        alg.1.program.robots).move (fun j => frameOf m (pos j) (o j))
        (fun j => (pos j, alg.1.program.initLight)) i
        (alg.1.program.compute (m + 2) alg.1.program.init
          ((MobilityMatters.Assemble.GraphRobots.graphSystem (m + 2) hn 1 (Fin alg.1.colours)
            alg.1.program.robots).look (fun j => frameOf m (pos j) (o j))
            (fun j => (pos j, alg.1.program.initLight)) i)).2.2 =
      dest (ruleOf alg (m + 2)) pos i (o i) := by
  rw [show (MobilityMatters.Assemble.GraphRobots.graphSystem (m + 2) hn 1 (Fin alg.1.colours)
      alg.1.program.robots).look (fun j => frameOf m (pos j) (o j))
      (fun j => (pos j, alg.1.program.initLight)) i = _ from
    view_eq m hn pos alg.1.program.initLight o i]
  unfold dest
  rw [ruleOf_eq alg m hn]
  generalize (alg.1.program.compute (m + 2) alg.1.program.init
    (canonView (m + 2) hn alg.1.program.initLight (count pos (pos i - dir (m + 2) (o i)))
      (count pos (pos i)) (count pos (pos i + dir (m + 2) (o i))))).2.2 = act
  cases act with
  | stay => rfl
  | step x =>
    refine (MobilityMatters.Graphs.robotSystem_move_step
      (G := MobilityMatters.Graphs.RingGraph (m + 2))
      (d := MobilityMatters.Graphs.ringDist_isHopDistance (m + 2) hn) (φ := 1)
      (fun j => frameOf m (pos j) (o j)) (fun j => (pos j, alg.1.program.initLight)) i x).trans ?_
    rw [readAct_step]
    by_cases h1 : Fin.val (n := m + 2) x = 1
    · rw [ite_eq_left h1]
      show _ = pos i + dir (m + 2) (o i)
      rw [ite_eq_left ((adj_frame m (pos i) (o i) x).mpr (Or.inl h1)), eq_one_of_val m x h1,
        frameOf_inv_one]
    · by_cases h2 : Fin.val (n := m + 2) x = m + 2 - 1
      · rw [ite_eq_right h1, ite_eq_left h2]
        show _ = pos i - dir (m + 2) (o i)
        rw [ite_eq_left ((adj_frame m (pos i) (o i) x).mpr (Or.inr h2)),
          eq_neg_one_of_val m x h2, frameOf_inv_neg_one]
      · rw [ite_eq_right h1, ite_eq_right h2]
        show _ = pos i
        have hna : ¬ (MobilityMatters.Graphs.RingGraph (m + 2)).Adj (pos i)
            ((frameOf m (pos i) (o i)).invFun x) := fun h => by
          rcases (adj_frame m (pos i) (o i) x).mp h with h | h
          · exact h1 h
          · exact h2 h
        exact ite_eq_right hna

/-! ### The instance and the run of the model -/

/-- The instance: the ring of `m + 2` nodes, the team of `k` robots placed by `pos₀` (the other
teams on the node `0`). -/
def worldOf (m k : ℕ) (pos₀ : Fin k → ZMod (m + 2)) :
    MobilityMatters.Assemble.GraphRobots.GraphRobotInstance where
  n := m + 2
  hn := by omega
  start := fun _ i => if h : i.val < k then pos₀ ⟨i.val, h⟩ else (0 : ZMod (m + 2))

/-- The run of the model given by an abstract run: the positions of the abstract run, every
robot with the initial light and the initial state; the activated robots of the abstract run;
the frame of a robot is `frameOf` of its node and of its orientation. -/
def runOf (alg : model_ring_oblivious_async_stop.Algo) (m : ℕ) (R : Rule)
    (r : Run R (m + 2) alg.1.program.robots) :
    MobilityMatters.Assemble.GraphRobots.GraphRobotProgram.Run alg.1.program (m + 2) (by omega) 1
    where
  conf := fun t i => ((r.pos t i, alg.1.program.initLight), alg.1.program.init)
  sched := fun t => {i | i ∈ r.act t}
  adv := fun t j => frameOf m (r.pos t j) (r.orient t j)

/-- **Every robot follows the algorithm** in the run of the model given by an abstract run of the
rule of the algorithm. -/
theorem follows (alg : model_ring_oblivious_async_stop.Algo) (m : ℕ)
    (r : Run (ruleOf alg (m + 2)) (m + 2) alg.1.program.robots) (t : ℕ)
    (i : Fin alg.1.program.robots) :
    MobilityMatters.Common.RelaxedExecution.FollowsStep (runOf alg m (ruleOf alg (m + 2)) r) t i := by
  have hadm : alg.1.colours = 1 ∧ alg.1.states = 1 := alg.2
  have hc : ∀ a b : Fin alg.1.colours, a = b := fun a b =>
    Fin.ext (by have := a.isLt; have := b.isLt; have := hadm.1; omega)
  have hs : ∀ a b : Fin alg.1.states, a = b := fun a b =>
    Fin.ext (by have := a.isLt; have := b.isLt; have := hadm.2; omega)
  unfold MobilityMatters.Common.RelaxedExecution.FollowsStep
  by_cases hi : i ∈ r.act t
  · have hmem : i ∈ (runOf alg m (ruleOf alg (m + 2)) r).sched t := hi
    refine Prod.ext (Prod.ext ?_ (hc _ _)) (hs _ _)
    rw [MobilityMatters.Common.step_active_position _ _ _ _ _ hmem]
    show r.pos (t + 1) i = _
    rw [r.step t i, ite_eq_left hi]
    exact (move_eq alg m (by omega) (r.pos t) (r.orient t) i).symm
  · have hmem : i ∉ (runOf alg m (ruleOf alg (m + 2)) r).sched t := hi
    rw [MobilityMatters.Common.step_inactive _ _ _ _ _ hmem]
    show ((r.pos (t + 1) i, alg.1.program.initLight), alg.1.program.init) =
      ((r.pos t i, alg.1.program.initLight), alg.1.program.init)
    rw [r.step t i, ite_eq_right hi]

/-- **The bridge**: an abstract run of the rule of the algorithm from a towerless start that does not
explore and stop gives an admitted instance with `n` nodes that the algorithm does not solve. -/
theorem bridge (n : ℕ) (hn : 2 ≤ n) (alg : model_ring_oblivious_async_stop.Algo)
    (pos₀ : Fin alg.1.program.robots → ZMod n) (hinj : Function.Injective pos₀)
    (r : Run (ruleOf alg n) n alg.1.program.robots) (h0 : r.pos 0 = pos₀)
    (hfail : ¬ r.ExploresStops) :
    ∃ w : model_ring_oblivious_async_stop.World, model_ring_oblivious_async_stop.admits alg w ∧
      model_ring_oblivious_async_stop.size w = n ∧ ¬ model_ring_oblivious_async_stop.Solves alg w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hstart : ∀ i : Fin alg.1.program.robots,
      (worldOf m alg.1.program.robots pos₀).start alg.1.program.robots i = pos₀ i := by
    intro i
    unfold worldOf
    exact dite_eq_left i.isLt
  refine ⟨worldOf m alg.1.program.robots pos₀, ?_, rfl, ?_⟩
  · show Function.Injective ((worldOf m alg.1.program.robots pos₀).start alg.1.program.robots)
    intro a b hab
    exact hinj ((hstart a).symm.trans (hab.trans (hstart b)))
  · intro hsol
    apply hfail
    have hnf : MobilityMatters.Common.NoFaults (runOf alg m (ruleOf alg (m + 2)) r) :=
      fun t i => follows alg m r t i
    have hfair : (runOf alg m (ruleOf alg (m + 2)) r).sched.Fair := fun a t => r.fair a t
    have hsol' : MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Ring.task
        parts_ring_oblivious_async_stop alg.1 (worldOf m alg.1.program.robots pos₀) := hsol
    have hg : MobilityMatters.Survey.ObliviousExploration.TerminatingGoal
        (runOf alg m (ruleOf alg (m + 2)) r).conf := by
      refine hsol' (runOf alg m (ruleOf alg (m + 2)) r) ?_ ?_ ?_
      · funext i
        show ((r.pos 0 i, alg.1.program.initLight), alg.1.program.init) =
          (((worldOf m alg.1.program.robots pos₀).start alg.1.program.robots i,
            alg.1.program.initLight), alg.1.program.init)
        rw [hstart i, h0]
        rfl
      · unfold MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Ring.env
        exact ⟨fun _ _ h => False.elim h, trivial, hnf, trivial, trivial, trivial⟩
      · show _ ∧ _
        refine ⟨hfair, fun hnf' => ?_⟩
        by_cases hk : 0 < alg.1.program.robots
        · have : Nonempty (Fin alg.1.program.robots) := ⟨⟨0, hk⟩⟩
          exact MobilityMatters.Assemble.GraphRobots.AsyncRun.of_fair
            ((runOf alg m (ruleOf alg (m + 2)) r).toExecution hnf') hfair
        · unfold MobilityMatters.Common.Async.IsFairTrace
          exact ⟨⟨(runOf alg m (ruleOf alg (m + 2)) r).conf 0, fun _ => .idle,
            (runOf alg m (ruleOf alg (m + 2)) r).adv⟩, fun j => absurd j.isLt (by omega),
            fun t => funext fun j => absurd j.isLt (by omega)⟩
    obtain ⟨hvis, T, hT⟩ := hg
    unfold Run.ExploresStops
    refine ⟨fun v => ?_, T, fun t ht => ?_⟩
    · obtain ⟨t, j, hj⟩ := hvis v
      exact ⟨t, j, hj⟩
    · funext j
      exact congrArg Prod.fst (congrArg Prod.fst (congrFun (hT t ht) j))

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.Bridge
