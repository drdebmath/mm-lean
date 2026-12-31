module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.Base

@[expose] public section

/-!
# Five robots on rings of size coprime with 5: the rules and the abstract dynamics

Part of hub task 1893 (part A of hub task 905): [Lamani2010Ring] (arXiv 0910.0832v1, abstract p.1,
main theorem p.11) states that five oblivious robots explore, with stop, every ring of `n > 5`
nodes with `gcd(n, 5) = 1`.  The row is existential in the program, so the library uses its own
five-robot program (rule set of worker-5, hub task 905 notes, 28 Nov 2026), not the paper's Block
Module.

**The reading.** A robot reads the whole ring with multiplicities (`RingView n`, strong
multiplicity) in the orientation the adversary chose.  `offsets n v` lists the robots by their
distance `0 ≤ x < n` in that orientation (a node with `c` robots contributes `c` copies), and
`reading n v = [t0, t1, t2, t3, t4]` are the distances between successive robots, `t4` closing the
ring (`t0 = 0` when the robot stands in a tower).

**The rule.** The robot steps forward (towards its first robot) when its reading is `enabled`,
else backward when its mirror reading is, else stays.  `enabled` is the disjunction of the eight
rules P, S, S3, F, A1, A2, T3, D of the hub task 905 notes.

**The abstract dynamics.** `view n c i b` is the view of robot `i` in the positions
`c : Fin 5 → ZMod n` under orientation `b`, exactly the engine's `obliviousRingSystem n 5 .strong`
look; `moveOf n c i b` is where robot `i` goes when activated with orientation `b`; `Step n c c'`
says that each robot either stays or makes its move for some orientation (one atomic round of
an arbitrary set of robots); `Terminal n c` says that no robot moves in any orientation.

Evidence (not a proof): a Python enumeration with exactly these semantics
(`ownscratch/lane1/five_bf.py`, every tower-free start, every set of movers, every orientation)
finds, for every `n ∈ {6,7,8,9,11,12,13,14,16,17}`, no cycle of non-trivial steps and every
terminal configuration reached with every node visited; for `n = 10` the start `0,2,4,6,8` fails.

| Item | Lean | Status |
|---|---|---|
| the program | `program` | DEFINITION |
| `program.robots = 5` | `program_robots` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots

open MobilityMatters.Assemble.GraphRobots

/-- The robots of the view `v`, by distance `0 ≤ x < n` in the view's orientation, a node with
`c` robots counted `c` times (ascending). -/
def offsets (n : ℕ) (v : RingView n) : List ℕ :=
  (List.range n).flatMap fun x : ℕ => List.replicate (v (x : ZMod n)) x

/-- The **reading** `[t0, t1, t2, t3, t4]`: the distances between successive robots of the view,
`t4` closing the ring. -/
def reading (n : ℕ) (v : RingView n) : List ℕ :=
  let x := fun i => (offsets n v).getD i 0
  [x 1 - x 0, x 2 - x 1, x 3 - x 2, x 4 - x 3, n - x 4]

/-- The **enabled readings**: the rules P, S, S3, F, A1, A2, T3, D (hub task 905 notes). -/
def enabled : List ℕ → Bool
  | [t0, t1, t2, t3, t4] =>
    decide (1 ≤ t0 ∧ 1 ≤ t1 ∧ 1 ≤ t2 ∧ 1 ≤ t3 ∧ 1 ≤ t4 ∧ t0 ≤ t4 ∧ 2 ≤ t0 ∧
        (t0 = 2 → t1 = 1 ∨ t1 < t4)) ||                                   -- P
      decide (t0 = 1 ∧ t1 = 1 ∧ 2 ≤ t2 ∧ t3 = 1 ∧ 1 ≤ t4) ||              -- S
      decide (t0 = 2 ∧ 2 ≤ t1 ∧ t2 = 1 ∧ t3 = 1 ∧ t4 = t1) ||             -- S3
      decide (2 ≤ t0 ∧ t1 = 1 ∧ t2 = 2 ∧ t3 = 0 ∧ 1 ≤ t4) ||              -- F
      decide (3 ≤ t0 ∧ t1 = 0 ∧ t2 = 1) ||                                -- A1
      decide (2 ≤ t0 ∧ 2 ≤ t1 ∧ t2 = 0 ∧ t3 = 1) ||                       -- A2
      decide (3 ≤ t0 ∧ t1 = 0 ∧ t2 = 0) ||                                -- T3
      decide (3 ≤ t0 ∧ t1 = 0 ∧ 2 ≤ t2 ∧ t2 + t3 = t0 + t4)                -- D
  | _ => false

/-- The **rule**: forward if the reading is enabled, else backward if the mirror reading is,
else stay. -/
def rule (n : ℕ) (v : RingView n) : RingStep :=
  if enabled (reading n v) then .forward
  else if enabled (reading n fun x => v (-x)) then .backward
  else .stay

/-- The **five-robot program** (the placement is never read: the start is the adversary's). -/
def program : ObliviousRingProgram where
  robots := 5
  initPos := fun n _ i => ((i : ℕ) : ZMod n)
  compute := rule

/-- The view of robot `i` in the positions `c` under the orientation `b`: the engine's look of
`obliviousRingSystem n 5 .strong`. -/
def view (n : ℕ) (c : Fin 5 → ZMod n) (i : Fin 5) (b : Bool) : RingView n :=
  fun x => ringCount c (c i + ringSign n b * x)

/-- Where robot `i` goes when it is activated with the orientation `b`. -/
def moveOf (n : ℕ) (c : Fin 5 → ZMod n) (i : Fin 5) (b : Bool) : ZMod n :=
  match rule n (view n c i b) with
  | .stay => c i
  | .forward => c i + ringSign n b
  | .backward => c i - ringSign n b

/-- One atomic round of an arbitrary set of robots, each with its own orientation. -/
def Step (n : ℕ) (c c' : Fin 5 → ZMod n) : Prop :=
  ∀ i, c' i = c i ∨ ∃ b, c' i = moveOf n c i b

/-- No robot moves, whatever its orientation. -/
def Terminal (n : ℕ) (c : Fin 5 → ZMod n) : Prop :=
  ∀ i b, moveOf n c i b = c i

/-- The program uses five robots. -/
theorem program_robots : program.robots = 5 := rfl

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FiveRobots
