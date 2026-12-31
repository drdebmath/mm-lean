module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Dynamics

@[expose] public section

/-!
# `k ≥ 17` robots on a ring with `gcd(n, k) = 1`: the rules of Algorithm Ring Exploration

Part of hub task 2384 (subtask of 1894, part B of hub task 905).  [Flocchini2013Ring]
Algorithmica 65(3) 2013, Section 3, pp.7-19: the Set-Up phase (configurations of types A, B1, B2,
C, D, pp.8-9), the Tower-Creation phase (no-towers-final, uncompleted-towers and towers-completed
configurations, pp.15-16) and the Exploration phase (pp.17-18), read in the abstract dynamics of
`Dynamics.lean` (atomic rounds, strong multiplicity, adversarial orientation per robot and round).

**Configurations.**  A robot reads its view `v : RingView n`; `cfgOfView n v x = v x` is the number
of robots on the node at distance `x` (in the view's orientation), the robot itself on node `0`.
All rules are stated on a configuration `g : ℕ → ℕ` read on the nodes `0, …, n - 1` (arithmetic
`mod n`), and say which nodes are *players* and where they go: `players`, a list of pairs
`(node, destination)`.  A robot steps forward when `(0, 1)` is a player pair of its configuration,
else backward when `(0, n - 1)` is, else it stays (`rule`).

**Set-Up** (tower-free configurations, `setupPlayers`, p.8-9): the robots `p 0 < … < p (k-1)` of
`g`, the distance `gap j` to the next robot, the interdistance `dmin`, the *blocks* (maximal runs of
robots at distance `dmin`), the *isolated* robots, the *view* of a robot (the larger of its two
occupancy sequences, lexicographic order, p.5-6), the *leaders* (largest view).  Type A (an
isolated robot), B1 / B2 (no isolated robot, a non-leading block, blocks of equal / different
sizes), C (interdistance `≥ 2`, every block leading) and D (interdistance `1`, every block leading:
*no-towers-final*).  The players of type D are those of Tower-Creation (`tcPlayers`, p.15).

**Tower-Creation and Exploration** (configurations with a tower): a configuration with a tower is
read through its origin, a no-towers-final configuration `D` (`IsFinal`): it is `D` after a
selection `done` of Tower-Creation moves (`Selection`, `applyMoves`), the remaining moves
`tcRest n D done` still to be made (*uncompleted-towers*); or, once no move remains
(*towers-completed*), it is that configuration after the walkers (`walkers`) of the Exploration
phase made some of their steps (p.17-18: the border robots of each transformed block walk to the
centre of the empty segment next to them; for odd `k` the one walker walks around the ring).

Evidence (not a proof): `ownscratch/lane3/paper_bf.py` implements exactly these players with the
semantics of `Dynamics.lean` (every tower-free start, every set of movers, every orientation) and
finds, for `(k, n)` = `(17, 18..23)`, `(18, 19)`, `(18, 23)`, `(19, 20..22)`, `(20, 21)`,
`(20, 23)`, `(20, 27)`, `(22, 23)`, `(22, 25)`, no cycle of non-trivial rounds, no configuration
with a tower outside the tables, no two origins disagreeing on the players, and every terminal
configuration reached with every node visited.  The Lean definitions agree with the Python on 542
configurations (`ownscratch/lane3/xcheck.py`: random tower-free and no-towers-final configurations
for eleven pairs `(n, k)`, `17 ≤ k ≤ 24`, `n ≤ 35`): same `kind`, same `setupPlayers`.

Readings of the paper fixed here: type A ties (two blocks of size `S` at the same distance) and the
odd-block centre with two equal views give both destinations (the paper: "arbitrary"); in type B1
with symmetric blocks of size 2 the players are the robots of minimal view among the robots of
blocks whose mirror block is at least three blocks away on each side; a robot that is a player
both ways steps forward (`rule`).

| Item | Lean | Status |
|---|---|---|
| Set-Up players (types A, B1, B2, C, D) | `setupPlayers` | DEFINITION |
| Tower-Creation players | `tcPlayers`, `tcRest`, `Selection` | DEFINITION |
| Exploration walkers | `walkers`, `walkerMoves`, `walkerPlayers` | DEFINITION |
| the rule, the program | `PlaysAt`, `Plays`, `rule`, `program` | DEFINITION |
| no-towers-final configurations | `IsFinal`, `cfgOf` | DEFINITION |
| `(program k).robots = k` | `program_robots` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- Lexicographic `≤` on lists of naturals (ascending order, p.5). -/
def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => decide (a < b) || (a == b && lexLe l m)

/-- The larger of two sequences. -/
def vmax (l m : List ℕ) : List ℕ := if lexLe l m then m else l

section Config

variable (n : ℕ) (g : ℕ → ℕ)

/-- The node `x + t` (mod `n`). -/
def fw (x t : ℕ) : ℕ := (x + t) % n

/-- The node `x - t` (mod `n`). -/
def bw (x t : ℕ) : ℕ := (x + n - t % n) % n

/-- The occupied nodes, ascending. -/
def occ : List ℕ := (List.range n).filter fun x => decide (0 < g x)

/-- The number of occupied nodes. -/
def kk : ℕ := (occ n g).length

/-- The `j`-th occupied node (indices mod `kk`). -/
def pj (j : ℕ) : ℕ := (occ n g).getD (j % kk n g) 0

/-- The distance from robot `j` to the next robot. -/
def gap (j : ℕ) : ℕ := (pj n g (j + 1) + n - pj n g j) % n

/-- The **interdistance**: the least distance between successive robots. -/
def dmin : ℕ := ((List.range (kk n g)).map (gap n g)).foldr min n

/-- Robots `j` and `j + 1` are in the same block. -/
def link (j : ℕ) : Bool := gap n g j == dmin n g

/-- The number of links `j, j+1, …` in a row. -/
def fwdRun (j : ℕ) : ℕ := ((List.range (kk n g)).takeWhile fun t => link n g (j + t)).length

/-- The number of links `j-1, j-2, …` in a row. -/
def bwdRun (j : ℕ) : ℕ :=
  ((List.range (kk n g)).takeWhile fun t => link n g (j + kk n g - 1 - t)).length

/-- Robot `j` is **isolated**: in no block. -/
def isolated (j : ℕ) : Bool := !link n g j && !link n g (j + kk n g - 1)

/-- The size of the block of robot `j` (`1` when isolated). -/
def bsize (j : ℕ) : ℕ := bwdRun n g j + fwdRun n g j + 1

/-- The first robot of the block of robot `j`. -/
def firstOf (j : ℕ) : ℕ := (j + kk n g - bwdRun n g j) % kk n g

/-- The last robot of the block of robot `j`. -/
def lastOf (j : ℕ) : ℕ := (j + fwdRun n g j) % kk n g

/-- The occupancy sequence from node `x` forward (`2` for a tower, p.5). -/
def seqF (x : ℕ) : List ℕ := (List.range n).map fun t => min (g (fw n x t)) 2

/-- The occupancy sequence from node `x` backward. -/
def seqB (x : ℕ) : List ℕ := (List.range n).map fun t => min (g (bw n x t)) 2

/-- The **view** of the node `x`: the larger of its two sequences (p.6). -/
def viewAt (x : ℕ) : List ℕ := vmax (seqF n g x) (seqB n g x)

/-- The view of robot `j`. -/
def rview (j : ℕ) : List ℕ := viewAt n g (pj n g j)

/-- Robot `j` is a **leader**: its view is maximal. -/
def leader (j : ℕ) : Bool := (List.range (kk n g)).all fun j' => lexLe (rview n g j') (rview n g j)

/-- The block of robot `j` contains a leader. -/
def leading (j : ℕ) : Bool :=
  (List.range (kk n g)).any fun j' =>
    firstOf n g j' == firstOf n g j && !isolated n g j' && leader n g j'

/-- The node outside its block next to the border robot `j`. -/
def outward (j : ℕ) : ℕ := if link n g j then bw n (pj n g j) 1 else fw n (pj n g j) 1

/-- The node inside its block next to the border robot `j`. -/
def inward (j : ℕ) : ℕ := if link n g j then fw n (pj n g j) 1 else bw n (pj n g j) 1

/-- The robots, as indices. -/
def robots : List ℕ := List.range (kk n g)

/-- The axis of a symmetric configuration: `a` with `g (a - x) = g x`. -/
def axis : ℕ :=
  ((List.range n).find? fun a => (List.range n).all fun x => g (bw n a x) == g x).getD 0

/-- The robot symmetric to robot `j`. -/
def mirror (j : ℕ) : ℕ := (occ n g).idxOf (bw n (axis n g) (pj n g j))

/-- The number of blocks strictly between the block of `j` and the block of `j'`, forward. -/
def blocksBetween (j j' : ℕ) : ℕ :=
  ((List.range (kk n g)).filter fun t =>
    decide (0 < t) && decide (t < (firstOf n g j' + kk n g - lastOf n g j) % kk n g) &&
      (firstOf n g (lastOf n g j + t) == (lastOf n g j + t) % kk n g)).length

/-- Type A: the neighbouring blocks of the isolated robot `j`: `(size, distance, destination)`. -/
def nbIso (j : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if !isolated n g (j + 1) then [(bsize n g (j + 1), gap n g j, fw n (pj n g j) 1)] else []) ++
    (if !isolated n g (j + kk n g - 1) then
      [(bsize n g (j + kk n g - 1), gap n g (j + kk n g - 1), bw n (pj n g j) 1)] else [])

/-- **Type A** players (p.9). -/
def playersA : List (ℕ × ℕ) :=
  let iso := (robots n g).filter (isolated n g)
  let all := iso.flatMap (nbIso n g)
  let S := (all.map (·.1)).foldr max 0
  let m := ((all.filter fun q => q.1 == S).map (·.2.1)).foldr min n
  iso.flatMap fun j =>
    ((nbIso n g j).filter fun q => q.1 == S && q.2.1 == m).map fun q => (pj n g j, q.2.2)

/-- **Type B1** players (p.9). -/
def playersB1 : List (ℕ × ℕ) :=
  let L := (robots n g).filter (leader n g)
  if L.length = 1 then L.map fun j => (pj n g j, outward n g j)
  else if bsize n g 0 = 2 then
    let Q := (robots n g).filter fun j =>
      firstOf n g (mirror n g j) != firstOf n g j &&
        decide (3 ≤ blocksBetween n g j (mirror n g j)) &&
          decide (3 ≤ blocksBetween n g (mirror n g j) j)
    (Q.filter fun j => Q.all fun j' => lexLe (rview n g j) (rview n g j')).map
      fun j => (pj n g j, outward n g j)
  else
    let dist := fun j => min ((pj n g (mirror n g j) + n - pj n g j) % n)
      ((pj n g j + n - pj n g (mirror n g j)) % n)
    let C := (robots n g).filter fun j =>
      (link n g j != link n g (j + kk n g - 1)) && (mirror n g j != j) &&
        ((mirror n g j + kk n g - j) % kk n g != 1) &&
          ((mirror n g j + kk n g - j) % kk n g != kk n g - 1)
    let dm := (C.map dist).foldr min n
    (C.filter fun j => dist j == dm).map fun j => (pj n g j, outward n g j)

/-- Type B2: the neighbouring blocks of a robot `j` at the border of its block:
`(size, distance, destination)`. -/
def nbBlk (j : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if lastOf n g j == j % kk n g then [(bsize n g (j + 1), gap n g j, fw n (pj n g j) 1)]
    else []) ++
    (if firstOf n g j == j % kk n g then
      [(bsize n g (j + kk n g - 1), gap n g (j + kk n g - 1), bw n (pj n g j) 1)] else [])

/-- **Type B2** players (p.9). -/
def playersB2 : List (ℕ × ℕ) :=
  let s := ((robots n g).map (bsize n g)).foldr min n
  let sl := (robots n g).filter fun j => bsize n g j == s
  let S := ((sl.flatMap (nbBlk n g)).map (·.1)).foldr max 0
  let T := sl.flatMap fun j => ((nbBlk n g j).filter fun q => q.1 == S).map fun q => (j, q.2)
  let dm := (T.map (·.2.1)).foldr min n
  let T' := T.filter fun q => q.2.1 == dm
  (T'.filter fun q => T'.all fun q' => lexLe (rview n g q'.1) (rview n g q.1)).map
    fun q => (pj n g q.1, q.2.2)

/-- **Type C** players (p.9): the leaders step into their block. -/
def playersC : List (ℕ × ℕ) :=
  ((robots n g).filter (leader n g)).map fun j => (pj n g j, inward n g j)

/-- The first robots of the blocks. -/
def firsts : List ℕ := (robots n g).filter fun j => firstOf n g j == j

/-- The nodes of the block starting at robot `f`. -/
def blockNodes (f : ℕ) : List ℕ := (List.range (bsize n g f)).map fun t => pj n g (f + t)

/-- **Tower-Creation** players of a no-towers-final configuration (p.15): the centre of an odd
block steps to the neighbour of larger view (either when equal); the two central robots of an even
block step outwards. -/
def tcPlayers : List (ℕ × ℕ) :=
  (firsts n g).flatMap fun f =>
    let b := blockNodes n g f
    let m := b.length
    if m % 2 = 1 then
      let c := b.getD (m / 2) 0
      let l := b.getD (m / 2 - 1) 0
      let r := b.getD (m / 2 + 1) 0
      (if lexLe (viewAt n g r) (viewAt n g l) then [(c, l)] else []) ++
        (if lexLe (viewAt n g l) (viewAt n g r) then [(c, r)] else [])
    else
      [(b.getD (m / 2 - 1) 0, b.getD (m / 2 - 2) 0), (b.getD (m / 2) 0, b.getD (m / 2 + 1) 0)]

/-- The Set-Up types. -/
inductive Kind where
  | A | B1 | B2 | C | D
  deriving DecidableEq, Repr

/-- The **type** of a tower-free configuration (p.8-9). -/
def kind : Kind :=
  if (robots n g).any (isolated n g) then .A
  else if (robots n g).any (fun j => !leading n g j) then
    (if (robots n g).all fun j => bsize n g j == bsize n g 0 then .B1 else .B2)
  else if 2 ≤ dmin n g then .C else .D

/-- The players of a tower-free configuration. -/
def setupPlayers : List (ℕ × ℕ) :=
  match kind n g with
  | .A => playersA n g
  | .B1 => playersB1 n g
  | .B2 => playersB2 n g
  | .C => playersC n g
  | .D => tcPlayers n g

/-- The configuration after the moves `mv` (pairs `(from, to)`). -/
def applyMoves (mv : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  g x + (mv.filter fun q => q.2 == x).length - (mv.filter fun q => q.1 == x).length

/-- The Tower-Creation moves of `g` not in `done`. -/
def tcRest (done : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (tcPlayers n g).filter fun q => !(done.map Prod.fst).contains q.1

/-- The **walkers** of the Exploration phase after the Tower-Creation moves `done` of the
no-towers-final `g`: `(start, length, forward?)` (p.17-18).  Odd `k` (one block of `2a + 1`, listed
from its first robot, so that the walker does not depend on where node `0` lies): the far end of the
segment of `a - 1` robots walks round to the segment of `a` robots.  Otherwise the
two border robots of each block walk to the centre of the empty segment next to them, between the
cores (the block minus its border robots). -/
def walkers (done : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) :=
  if kk n g % 2 = 1 then
    let b := blockNodes n g ((firsts n g).getD 0 0)
    let m := b.length
    let first := b.getD 0 0
    let last := b.getD (m - 1) 0
    if done.contains (b.getD (m / 2) 0, b.getD (m / 2 + 1) 0) then
      [(last, (first + 2 * n - 1 - last) % n, true)]
    else [(first, (first + 2 * n - last - 1) % n, false)]
  else
    let fs := firsts n g
    let nb := fs.length
    (List.range nb).flatMap fun i =>
      let A := blockNodes n g (fs.getD i 0)
      let B := blockNodes n g (fs.getD ((i + 1) % nb) 0)
      let lo := bw n (A.getD (A.length - 1) 0) 1
      let hi := fw n (B.getD 0 0) 1
      let L := (hi + n - lo) % n - 1
      [(A.getD (A.length - 1) 0, (L - 1) / 2, true), (B.getD 0 0, (L - 1) / 2, false)]

/-- The node `s` steps from `x` in the direction `d`. -/
def stepFrom (x s : ℕ) (d : Bool) : ℕ := if d then fw n x s else bw n x s

/-- The walker moves `(start, current)` after `steps`. -/
def walkerMoves (W : List (ℕ × ℕ × Bool)) (steps : List ℕ) : List (ℕ × ℕ) :=
  (W.zip steps).map fun q => (q.1.1, stepFrom n q.1.1 q.2 q.1.2.2)

/-- The walkers that have not reached their target, with their next node. -/
def walkerPlayers (W : List (ℕ × ℕ × Bool)) (steps : List ℕ) : List (ℕ × ℕ) :=
  ((W.zip steps).filter fun q => decide (q.2 < q.1.2.1)).map fun q =>
    (stepFrom n q.1.1 q.2 q.1.2.2, stepFrom n q.1.1 (q.2 + 1) q.1.2.2)

end Config

/-- `g` and `h` agree on the nodes `0, …, n - 1`. -/
def SameOn (n : ℕ) (g h : ℕ → ℕ) : Prop := ∀ x < n, g x = h x

/-- **No-towers-final** (type D, p.9): tower-free, interdistance `1`, every block leading. -/
def IsFinal (n : ℕ) (g : ℕ → ℕ) : Prop := (∀ x < n, g x ≤ 1) ∧ kind n g = .D

/-- `done` is a selection of Tower-Creation moves of `g`: at most one move per player. -/
def Selection (n : ℕ) (g : ℕ → ℕ) (done : List (ℕ × ℕ)) : Prop :=
  done.Sublist (tcPlayers n g) ∧ (done.map Prod.fst).Nodup

/-- `g` is the no-towers-final `D` after the Tower-Creation moves `done`. -/
def TCFrom (n : ℕ) (g D : ℕ → ℕ) (done : List (ℕ × ℕ)) : Prop :=
  IsFinal n D ∧ Selection n D done ∧ SameOn n g (applyMoves D done)

/-- `g` is the towers-completed configuration of `D` (moves `done`) after the walkers made `steps`. -/
def EXFrom (n : ℕ) (g D : ℕ → ℕ) (done : List (ℕ × ℕ)) (steps : List ℕ) : Prop :=
  IsFinal n D ∧ Selection n D done ∧ tcRest n D done = [] ∧
    steps.length = (walkers n D done).length ∧
    (∀ i, steps.getD i 0 ≤ ((walkers n D done).getD i (0, 0, true)).2.1) ∧
    SameOn n g (applyMoves (applyMoves D done) (walkerMoves n (walkers n D done) steps))

/-- **The rule as a predicate, globally**: in the configuration `g` the robot(s) on node `x` are
players with destination `y`. -/
def PlaysAt (n : ℕ) (g : ℕ → ℕ) (x y : ℕ) : Prop :=
  if ∀ z < n, g z ≤ 1 then (x, y) ∈ setupPlayers n g
  else (∃ D done, TCFrom n g D done ∧ (x, y) ∈ tcRest n D done) ∨
    ∃ D done steps, EXFrom n g D done steps ∧ (x, y) ∈ walkerPlayers n (walkers n D done) steps

/-- **The rule as a predicate**: in the configuration `g` (a view, the robot on node `0`) the
robot is a player with destination `y`. -/
def Plays (n : ℕ) (g : ℕ → ℕ) (y : ℕ) : Prop := PlaysAt n g 0 y

/-- The configuration seen in the view `v`: robots on the node at distance `x`. -/
def cfgOfView (n : ℕ) (v : RingView n) (x : ℕ) : ℕ := v (x : ZMod n)

open Classical in
/-- **The rule**: forward when the robot plays to node `1`, else backward when it plays to node
`n - 1`, else stay. -/
noncomputable def rule (n : ℕ) (v : RingView n) : RingStep :=
  if Plays n (cfgOfView n v) (1 % n) then .forward
  else if Plays n (cfgOfView n v) ((n - 1) % n) then .backward
  else .stay

/-- **Algorithm Ring Exploration** with `k` robots (the placement is never read). -/
noncomputable def program (k : ℕ) : ObliviousRingProgram where
  robots := k
  initPos := fun n _ i => ((i : ℕ) : ZMod n)
  compute := rule

/-- The program uses `k` robots. -/
theorem program_robots (k : ℕ) : (program k).robots = k := rfl

/-- The configuration of the positions `c`, read on the nodes `0, …, n - 1`. -/
def cfgOf {n k : ℕ} (c : Fin k → ZMod n) (x : ℕ) : ℕ := ringCount c (x : ZMod n)

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
