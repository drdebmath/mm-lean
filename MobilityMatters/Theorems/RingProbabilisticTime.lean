module

public import MobilityMatters.Common.Goals

@[expose] public section

/-!
# A trap for the four-robot probabilistic ring exploration algorithm

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own model and a
supporting file.  It bears on the records of [Devismes2013Probabilistic] (variants `ring`,
`ring-ssync`, `ring-randomized-ssync` of `oblivious-exploration`): the trap refutes the published
four-robot algorithm for `n = 4L + 3 ≥ 11`.  Users: `Survey/ObliviousExploration/ProbabilisticContract.lean`,
`ProbabilisticFairStreams.lean`, `ProbabilisticExpectedTime.lean` (the measure-theoretic contract
and its remaining gates; no generated row is discharged) and
`Variants/ObliviousExploration/RingRandomizedSsync.lean` (`trap`, REFUTED for the published
algorithm).  Reachable (root import).

This file formalises the trap of `proof/ring-probabilistic-time.md` (the report "Time of
probabilistic terminating ring exploration with four robots (SSYNC)"), which corrects the
algorithm of Devismes, Petit and Tixeuil [DPT] (INRIA report RR-6838, 2009; journal
version in *Theoretical Computer Science* 498 (2013) 1–15).

The report's Section 0 states:

> **The source algorithm has a gap.** The algorithm of INRIA report RR-6838 (Algorithm 1–4)
> does **not** terminate with probability 1 when `n ≡ 3 (mod 4)` (`n ≥ 11`). A fair
> *sequential* scheduler keeps the robots forever in configurations whose holes are
> `(L-1, L, L, L)`, where `n = 4L+3` (Section 4.1). For these `n` the expected time is
> infinite.

The trap itself is described in the report's Section 4.1:

> Take the holes `(g₀, g₁, g₂, g₃) = (L-1, L, L, L)`. Every robot is a neighbour of an
> `l_max = L` hole, so rule 4(c) applies and every robot tries to move.
>
> * **One move keeps the shape.** Activate only `r₀`, which lies between `g₃ = L` and the
>   short hole `g₀ = L-1`. Its only neighbouring `l_max`-hole is `g₃`. If its coin wins, it
>   moves into `g₃`, and the gaps become `(L, L, L, L-1)`. This is the same configuration
>   rotated: the short hole is now `g₃`, between `r₃` and `r₀`.
> * **The schedule.** Activate exactly the robot at the left end of the short hole, alone.
>   If its coin loses, activate it again.
> * **The schedule is fair and sequential.** The short hole moves one place per successful
>   move, so every robot is activated infinitely often.
> * **The robots never stop.** With probability 1 the configuration keeps the shape
>   `(L-1,L,L,L)` forever, never reaches a 4-segment, and never terminates. Every
>   activation has probability 1/2 of a move, so the number of moves is infinite.

## The model

The model is the one of the report's Section 1, which is the model of [DPT], Section 2.

* **The ring** has `n` nodes, `ZMod n`.  A configuration of the four robots is given by the
  four *holes* between them: `g i` is the number of free nodes between robot `i` and
  robot `i+1` (indices modulo `4`), so robot `i` lies between the hole `g (i-1)` (on its
  left, the negative direction) and the hole `g i` (on its right, the positive
  direction): `Gaps`, `prevIdx`, `leftHole`, `rightHole`.  A configuration *fits* on the
  ring of `n` nodes when the four robots and the four holes partition it
  (`Conf.Fits`); such a configuration is towerless, because the four robots are separated
  by the four holes.
* **The robots** are the four anonymous, oblivious robots of [DPT]: they have no memory and
  no light, and they see the whole ring, so the decision of the algorithm is a function
  of the holes alone.
* **The scheduler** is the paper's *sequential fair scheduler*: at each instant one robot
  is activated and executes its Look–Compute–Move cycle atomically.  The scheduler is
  adaptive, it sees the configuration (`Computation`, `Computation.Fair`).
* **The coins.** A robot that *tries* to move tosses a fair coin and moves when it wins
  (`Computation.coin`).  The scheduler may also choose the edge when the view of the
  robot is symmetric; the trap does not use that freedom, because the robot at the left
  end of the short hole has a unique longest hole next to it.
* **Rule 4(c)** of Algorithm 2 of [DPT] — the rule that governs the trap — is formalised
  in `Applies4c`, `rule4c`, `round` and `Conf.step`.  The other rules of Phase I and
  Phases II and III are *not* formalised; the trap never leaves the case of rule 4(c), so
  they are not needed.
* **Terminal configurations.** "Any configuration from which there is a probability 0 that
  a robot moves is said terminal" ([DPT], Section 2).  `Terminal` says that the algorithm
  enables no robot; on a configuration to which rule 4(c) applies this is exactly the
  paper's notion, since every robot then moves with probability `1/2`.
* **The goal** is *terminating exploration*: every node of the ring is visited and the
  computation reaches a terminal configuration (`TerminatingExploration`).

## The proof, in outline

1. **The trap configuration.**  `trapAt L m` is the gap vector with one hole of length
   `L - 1` (at index `m`) and three holes of length `L`.  `gapSum_trapAt`,
   `lmax_trapAt`, `Applies4c_trapAt` and `rule4c_trapAt` show that rule 4(c) applies to
   it and that the robot at the left end of the short hole — the one whose right hole is
   the short one — is told to move to its left, into the long hole next to it.
2. **One move keeps the shape.**  `moveLeft_trapAt` and `round_trapAt` show that a
   successful move by that robot turns the trap into the trap again, with the short hole
   one place to the left.
3. **The trap computation.**  `phase` (the index of the short hole), `trapConf` and
   `trapComputation` build the computation of the algorithm under the trap scheduler
   `TrapSched`: at every round the robot at the left end of the short hole is activated,
   alone (`trapComputation_sched`).  The start is a towerless configuration of the ring of
   `4L+3` nodes (`trapConf_fits`, `trapConf_towerless`).
4. **The configuration never changes shape.**  `trapConf_gap` says that the gaps of the
   trap computation are always `trapAt L (phase coin t)`; hence `Enabled_trapAt` shows
   that every robot is always enabled, so the configuration is never terminal
   (`not_terminal`) and the computation never terminates (`never_terminates`).
5. **Fairness.**  `wins`, `phase_eq_iter`, `wins_unbounded`, `wins_eq_of_unbounded` and
   `orbit_univ` show that a coin won infinitely often makes the phase run through the
   four robots, so the trap scheduler is fair on those computations
   (`trapComputation_fair`).  In particular the computation in which every coin is won is
   fair and never terminates (`trapComputation_fair_always`).
6. **The theorem.**  `trap` combines the two: under the trap scheduler *no* computation
   terminates — so the probability of termination is `0`, and the paper's claim that the
   four probabilistic robots terminate with probability `1` is false for
   `n = 4L+3 ≥ 11` — and there is a *fair* such computation.

## The correspondence table

| human proof (report `proof/ring-probabilistic-time.md`) | Lean declaration | status |
| --- | --- | --- |
| §1, the model: the ring, the four holes, the robots, the scheduler, the coins | `Gaps`, `prevIdx`, `leftHole`, `rightHole`, `Conf`, `Conf.Fits`, `Conf.Towerless`, `Conf.towerless_of_fits`, `Computation`, `Computation.Fair` | proved |
| §1, rule 4(c) of Algorithm 2 of [DPT] | `Applies4c`, `rule4c`, `round`, `Conf.step` | proved |
| §1, terminal configurations and the goal of terminating exploration | `Terminal`, `Visited`, `TerminatingExploration` | proved |
| §1, "every computation starts from a towerless configuration" | `trapConf_fits`, `trapConf_towerless` | proved |
| §4.1, "every robot is a neighbour of an `l_max` hole, so rule 4(c) applies" | `lmax_trapAt`, `Applies4c_trapAt`, `rule4c_trapAt`, `Enabled_trapAt` | proved |
| §4.1, "one move keeps the shape": the gaps become a rotation of `(L-1,L,L,L)` | `moveLeft_trapAt`, `round_trapAt` | proved |
| §4.1, "the schedule": activate exactly the robot at the left end of the short hole | `phase`, `TrapSched`, `trapComputation`, `trapComputation_sched` | proved |
| §4.1, "the schedule is fair and sequential" | `trapComputation_fair`, `trapComputation_fair_always` | proved |
| §4.1, "the robots never stop … the configuration keeps the shape forever" | `trapConf_gap`, `not_terminal`, `never_terminates` | proved |
| §0 and §4.1, the conclusion: the algorithm does not terminate with probability 1 for `n = 4L+3 ≥ 11` | `trap` | proved |
| §4.1, "the number of moves is infinite" (a statement about the number of coin wins) | — | not formalised (the statement of `trap` is stronger: *no* computation terminates) |
| §4.2, the repair of rule 4(c) | — | not formalised |
| §4.3, the `Θ(n)` bound on the expected time | — | not formalised |

## What is and is not formalised

The statement of `trap` is a *deterministic* one, and it is stronger than the report's
probabilistic claim: it says that **no** computation of the algorithm under the trap
scheduler terminates, whatever the coin outcomes are.  Since the coin outcomes are the only
source of randomness, the probability of termination under that scheduler is `0`, and the
paper's claim that "the overall probability of non-terminating computations is `0`"
([DPT], Section 2) is false for `n = 4L+3 ≥ 11`.

What is *not* formalised is the counting statement of the report's Section 4.1, "every
activation has probability `1/2` of a move, so the number of moves is infinite": that is a
statement about the measure of the set of coin sequences, and it needs a measure on
`{0,1}^ℕ`, which this file does not build.  The statement of `trap` does not need it.

Two further points of the model are worth recording:

* the robots of [DPT] have **no light**; the paper's model is the one of anonymous,
  oblivious, memoryless robots, and the report's Section 1 says so;
* only rule 4(c) of Phase I is formalised, together with the notions of terminal
  configuration and of terminating exploration.  The trap never leaves the case of rule
  4(c) (`trapConf_gap`), so the other rules are not needed; `Terminal` is therefore meant
  for configurations to which rule 4(c) applies, and there it agrees with the paper.

## References

* [DPT] Stéphane Devismes, Franck Petit, Sébastien Tixeuil. *Optimal Probabilistic Ring
  Exploration by Asynchronous Oblivious Robots.* INRIA Research Report RR-6838, 2009;
  journal version in *Theoretical Computer Science* 498 (2013) 1–15.
-/

namespace MobilityMatters.Theorems.RingProbabilisticTime

/-! ## The model -/

/-- The four holes of a configuration of four robots on a ring: `g i` is the number of
free nodes between robot `i` and robot `i+1`, with the indices read modulo `4`.  Robot `i`
sits between the hole `g (i-1)` (on its left, the negative direction) and the hole `g i`
(on its right, the positive direction); this is the convention of the report's Section 1
and of the simulator `search/ring-prob4/phase1.py`. -/
abbrev Gaps := Fin 4 → ℕ

/-- The index before `i`, read modulo `4`: the hole to the left of robot `i` is the hole
`g (prevIdx i)`. -/
def prevIdx (i : Fin 4) : Fin 4 := ⟨(i.val + 3) % 4, Nat.mod_lt _ (by omega)⟩

/-- `prevIdx 0 = 3`: the hole to the left of robot `0` is the fourth hole. -/
@[simp] lemma prevIdx_zero : prevIdx 0 = 3 := rfl

/-- `prevIdx 1 = 0`. -/
@[simp] lemma prevIdx_one : prevIdx 1 = 0 := rfl

/-- `prevIdx 2 = 1`. -/
@[simp] lemma prevIdx_two : prevIdx 2 = 1 := rfl

/-- `prevIdx 3 = 2`. -/
@[simp] lemma prevIdx_three : prevIdx 3 = 2 := rfl

/-- The hole to the left of robot `i`: the hole between robot `prevIdx i` and robot `i`. -/
def leftHole (g : Gaps) (i : Fin 4) : ℕ := g (prevIdx i)

/-- The hole to the right of robot `i`: the hole between robot `i` and robot `i+1`. -/
def rightHole (g : Gaps) (i : Fin 4) : ℕ := g i

/-- The length of the longest hole, `l_max` in the paper. -/
def lmax (g : Gaps) : ℕ := max (max (g 0) (g 1)) (max (g 2) (g 3))

/-- The sum of the lengths of the four holes. -/
def gapSum (g : Gaps) : ℕ := g 0 + g 1 + g 2 + g 3

/-- The direction of a move, in the frame of the robot: `left` is the negative direction,
towards the hole `g (prevIdx i)`, and `right` is the positive direction, towards the hole
`g i`. -/
inductive Dir
  | left
  | right

/-- The four robots are isolated: no hole is empty.  This is the case of Line 15 of
Algorithm 2 of [DPT], whose `else` branch reads "the four robots are isolated". -/
def Isolated (g : Gaps) : Prop := (0 < g 0) ∧ (0 < g 1) ∧ (0 < g 2) ∧ (0 < g 3)

/-- Every robot is a neighbour of a longest hole: the condition of Line 17 of Algorithm 2
of [DPT], "if every robot is neighbor of a `l_max`-hole". -/
def AllNeighbourLmax (g : Gaps) : Prop :=
  (leftHole g 0 = lmax g ∨ rightHole g 0 = lmax g) ∧
  (leftHole g 1 = lmax g ∨ rightHole g 1 = lmax g) ∧
  (leftHole g 2 = lmax g ∨ rightHole g 2 = lmax g) ∧
  (leftHole g 3 = lmax g ∨ rightHole g 3 = lmax g)

/-- **Rule 4(c) of Algorithm 2 of [DPT] applies** to the configuration `g` when the four
robots are isolated and every robot is a neighbour of a longest hole. -/
def Applies4c (g : Gaps) : Prop := Isolated g ∧ AllNeighbourLmax g

/-- Whether rule 4(c) applies to `g` is decidable, so that the algorithm is computable. -/
instance decidableApplies4c (g : Gaps) : Decidable (Applies4c g) := by
  unfold Applies4c Isolated AllNeighbourLmax
  infer_instance

/-- **The move prescribed by rule 4(c)** to robot `i`: `none` when the rule does not apply
or when `i` has no longest hole next to it, `some .left` when the only longest hole next to
`i` is on its left, and `some .right` when it is on its right.  Line 18 of Algorithm 2
reads "Try to move through a neighboring `l_max`-hole"; when both neighbouring holes are
longest the paper leaves the choice of the edge to the adversary (Section 2), and this
formalisation then takes the left one — the trap never needs that freedom, because the
robot at the left end of the short hole has a unique longest hole next to it. -/
def rule4c (g : Gaps) (i : Fin 4) : Option Dir :=
  if Applies4c g then
    if leftHole g i = lmax g then some Dir.left
    else if rightHole g i = lmax g then some Dir.right
    else none
  else none

/-- The robots that the algorithm enables in the configuration `g`: the robots that *try*
to move.  Only rule 4(c) of Algorithm 2 is formalised here; on a configuration to which
rule 4(c) applies this is exactly the set of robots that the paper's Phase I moves. -/
def Enabled (g : Gaps) (i : Fin 4) : Prop := (rule4c g i).isSome

/-- A configuration is **terminal** when the algorithm enables no robot: in the paper's
words, "any configuration from which there is a probability 0 that a robot moves"
([DPT], Section 2).  The final arrow of Phase III is the terminal configuration of the
algorithm.  Only rule 4(c) is formalised, so `Terminal` is meant for configurations to
which rule 4(c) applies, and there it agrees with the paper. -/
def Terminal (g : Gaps) : Prop := ∀ i, ¬ Enabled g i

/-- The gap vector obtained when robot `i` moves to its left, into the hole
`g (prevIdx i)`: that hole loses one node and the hole `g i` gains one. -/
def moveLeft (g : Gaps) (i : Fin 4) : Gaps :=
  fun j => if j = prevIdx i then g j - 1 else if j = i then g j + 1 else g j

/-- The gap vector obtained when robot `i` moves to its right, into the hole `g i`: that
hole loses one node and the hole `g (prevIdx i)` gains one. -/
def moveRight (g : Gaps) (i : Fin 4) : Gaps :=
  fun j => if j = prevIdx i then g j + 1 else if j = i then g j - 1 else g j

/-- One round of the algorithm in the case of rule 4(c): the activated robot `i` moves in
the direction prescribed by the rule when the coin `coin` is won, and stays otherwise. -/
def round (g : Gaps) (i : Fin 4) (coin : Bool) : Gaps :=
  match rule4c g i with
  | none => g
  | some Dir.left => if coin then moveLeft g i else g
  | some Dir.right => if coin then moveRight g i else g

/-- The distance from robot `0` to robot `i`, measured in the positive direction: the
length of the holes and of the robots in between. -/
def offset (g : Gaps) : Fin 4 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => g 0 + 1
  | ⟨2, _⟩ => g 0 + g 1 + 2
  | ⟨3, _⟩ => g 0 + g 1 + g 2 + 3

/-- A configuration of the four robots on the ring of `n` nodes: the position of robot `0`
on the line `ℤ` (read modulo `n`) and the four holes between consecutive robots. -/
structure Conf (n : ℕ) where
  /-- The position of robot `0`, on the line `ℤ`. -/
  base : ℤ
  /-- The four holes between consecutive robots. -/
  g : Gaps

/-- The configuration fits on the ring of `n` nodes: the four robots and the four holes
partition the ring. -/
def Conf.Fits {n : ℕ} (c : Conf n) : Prop := gapSum c.g + 4 = n

/-- The node occupied by robot `i`. -/
def Conf.pos {n : ℕ} (c : Conf n) (i : Fin 4) : ZMod n :=
  (c.base : ZMod n) + (offset c.g i : ZMod n)

/-- The configuration is **towerless**: no two robots stand on the same node.  Every
configuration that fits on the ring is towerless, because the four robots are separated by
the four holes. -/
def Conf.Towerless {n : ℕ} (c : Conf n) : Prop := ∀ i j, i ≠ j → c.pos i ≠ c.pos j

/-- Two natural numbers smaller than `n` that are equal modulo `n` are equal. -/
lemma natCast_inj {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

/-- The distance of a robot from robot `0` is smaller than the number of nodes. -/
lemma offset_lt {n : ℕ} {c : Conf n} (hf : c.Fits) (i : Fin 4) : offset c.g i < n := by
  fin_cases i <;> simp only [offset, gapSum, Conf.Fits] at * <;> omega

/-- The distances of the robots from robot `0` are strictly increasing. -/
lemma offset_lt' {n : ℕ} {c : Conf n} {i j : Fin 4} (h : i.val < j.val) :
    offset c.g i < offset c.g j := by
  fin_cases i <;> fin_cases j <;> simp only [offset] at * <;> omega

/-- Every configuration that fits on the ring is towerless. -/
lemma Conf.towerless_of_fits {n : ℕ} {c : Conf n} (hf : c.Fits) : c.Towerless := by
  intro i j hij hpos
  have hpos' : (offset c.g i : ZMod n) = (offset c.g j : ZMod n) := by
    have h : (c.base : ZMod n) + (offset c.g i : ZMod n) =
        (c.base : ZMod n) + (offset c.g j : ZMod n) := hpos
    exact add_left_cancel h
  have hoff : offset c.g i ≠ offset c.g j := by
    intro heq
    by_cases hij' : i.val < j.val
    · exact absurd (offset_lt' hij') (by rw [heq]; omega)
    · by_cases hj'i : j.val < i.val
      · exact absurd (offset_lt' hj'i) (by rw [heq]; omega)
      · have hval : i.val = j.val := by omega
        exact absurd (Fin.ext hval) hij
  exact absurd (natCast_inj (offset_lt hf i) (offset_lt hf j) hpos') hoff

/-- One round of the algorithm on the ring: the activated robot `i` moves in the
direction prescribed by rule 4(c) when the coin is won and the hole it moves into is not
empty; the holes are updated accordingly, and the base moves only when robot `0` moves. -/
def Conf.step {n : ℕ} (c : Conf n) (i : Fin 4) (coin : Bool) : Conf n :=
  match rule4c c.g i with
  | none => c
  | some Dir.left =>
      if coin ∧ 0 < c.g (prevIdx i) then
        { c with g := moveLeft c.g i, base := c.base - (if i = 0 then 1 else 0) }
      else c
  | some Dir.right =>
      if coin ∧ 0 < c.g i then
        { c with g := moveRight c.g i, base := c.base + (if i = 0 then 1 else 0) }
      else c

/-- Two configurations with the same base and the same holes are equal. -/
lemma Conf.ext_base_g {n : ℕ} {c c' : Conf n} (hb : c.base = c'.base) (hg : c.g = c'.g) :
    c = c' := by
  cases c
  cases c'
  simp_all

/-- A **computation** of the algorithm on the ring of `n` nodes: at each round exactly one
robot is activated (the sequential scheduler of [DPT]) and it tosses a coin, which
decides whether it moves. -/
structure Computation (n : ℕ) (c₀ : Conf n) where
  /-- The configuration at each round. -/
  conf : ℕ → Conf n
  /-- The robot activated at each round. -/
  robot : ℕ → Fin 4
  /-- The coin tossed by the activated robot at each round. -/
  coin : ℕ → Bool
  /-- The initial configuration. -/
  start : conf 0 = c₀
  /-- The step relation. -/
  step : ∀ t, conf (t + 1) = (conf t).step (robot t) (coin t)

/-- The computation is **fair**: every robot is activated in infinitely many rounds.  This
is the fairness of the sequential scheduler of [DPT], Section 2. -/
def Computation.Fair {n : ℕ} {c₀ : Conf n} (c : Computation n c₀) : Prop :=
  ∀ i t, ∃ t' ≥ t, c.robot t' = i

/-- The node `x` is visited by some robot during the computation. -/
def Visited {n : ℕ} {c₀ : Conf n} (c : Computation n c₀) (x : ZMod n) : Prop :=
  ∃ t i, (c.conf t).pos i = x

/-- **Terminating exploration**, the goal of [DPT]: every node of the ring is visited by
some robot during the computation, and the computation contains a terminal configuration
(the paper: "a computation terminates if it contains a terminal configuration"). -/
def TerminatingExploration {n : ℕ} {c₀ : Conf n} (c : Computation n c₀) : Prop :=
  (∀ x : ZMod n, Visited c x) ∧ (∃ t, Terminal (c.conf t).g)

/-! ## Elementary facts about the holes -/

lemma prevIdx_ne (i : Fin 4) : prevIdx i ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp [prevIdx] at this
  omega

/-- Four applications of `prevIdx` are the identity: the holes of the ring turn around
once in four steps. -/
lemma prevIdx_four (i : Fin 4) : prevIdx^[4] i = i := by
  fin_cases i <;> decide

/-- `prevIdx` is injective. -/
lemma prevIdx_inj : Function.Injective prevIdx := by
  intro a b h
  have := congrArg Fin.val h
  simp [prevIdx] at this
  omega

/-- The four elements `prevIdx^[r] x` (`r = 0, 1, 2, 3`) run through the whole of
`Fin 4`: they are pairwise distinct, and `Fin 4` has four elements. -/
lemma orbit_univ (x i : Fin 4) : ∃ j : Fin 4, prevIdx^[j] x = i := by
  obtain ⟨r, hr, hval⟩ : ∃ r ∈ Finset.range 4, prevIdx^[r] x = i := by
    fin_cases x <;> fin_cases i <;> decide
  have hr' : r < 4 := by simpa using hr
  exact ⟨⟨r, hr'⟩, by simpa using hval⟩

/-! ## The trap configuration -/

/-- The trap configuration: one hole of length `L - 1`, at index `m`, and three holes of
length `L`.  The hole at index `m` is between robot `m` and robot `m+1`, so robot `m` is
at its left end. -/
def trapAt (L : ℕ) (m : Fin 4) : Gaps := fun j => if j = m then L - 1 else L

/-- The four holes of the trap have total length `(L-1) + 3L = 4L-1`, so together with
the four robots they fill a ring of `4L+3` nodes. -/
lemma gapSum_trapAt (L : ℕ) (m : Fin 4) : gapSum (trapAt L m) = (L - 1) + 3 * L := by
  fin_cases m <;> simp [trapAt, gapSum] <;> omega

/-- The longest hole of the trap has length `L`. -/
lemma lmax_trapAt (L : ℕ) (m : Fin 4) : lmax (trapAt L m) = L := by
  fin_cases m <;> simp [lmax, trapAt]

/-- The hole to the left of the robot at the left end of the short hole is a longest
hole, of length `L`. -/
lemma leftHole_trapAt (L : ℕ) (m : Fin 4) : leftHole (trapAt L m) m = L := by
  simp [leftHole, trapAt, prevIdx_ne m]

/-- The hole to the right of the robot at the left end of the short hole is the short
hole, of length `L-1`. -/
lemma rightHole_trapAt (L : ℕ) (m : Fin 4) : rightHole (trapAt L m) m = L - 1 := by
  simp [rightHole, trapAt]

/-- Rule 4(c) applies to the trap: the four robots are isolated, and every robot is a
neighbour of a longest hole. -/
lemma Applies4c_trapAt (L : ℕ) (m : Fin 4) (hL : 2 ≤ L) : Applies4c (trapAt L m) := by
  fin_cases m <;>
    simp [Applies4c, Isolated, AllNeighbourLmax, trapAt, leftHole, rightHole, lmax] <;>
    omega

/-- The robot at the left end of the short hole is told by rule 4(c) to move to its left,
into the long hole next to it: that hole is its only longest hole. -/
lemma rule4c_trapAt (L : ℕ) (m : Fin 4) (hL : 2 ≤ L) :
    rule4c (trapAt L m) m = some Dir.left := by
  simp [rule4c, Applies4c_trapAt L m hL, leftHole_trapAt L m, lmax_trapAt L m]

/-- Every robot of the trap is enabled by rule 4(c): they all try to move, so the
probability that a robot moves is `1` and the configuration is never terminal. -/
lemma Enabled_trapAt (L : ℕ) (m : Fin 4) (hL : 2 ≤ L) (i : Fin 4) :
    Enabled (trapAt L m) i := by
  have ha : Applies4c (trapAt L m) := Applies4c_trapAt L m hL
  by_cases h : leftHole (trapAt L m) i = lmax (trapAt L m)
  · simp [Enabled, rule4c, ha, h]
  · have h2 : rightHole (trapAt L m) i = lmax (trapAt L m) := by
      have hne : i ≠ m := by
        intro hi
        subst hi
        exact h (by rw [leftHole_trapAt, lmax_trapAt])
      simp [rightHole, trapAt, hne, lmax_trapAt]
    simp [Enabled, rule4c, ha, h, h2]

/-- **One move keeps the shape.**  When the robot at the left end of the short hole moves
to its left, the short hole moves one place to the left: the gap vector becomes the trap
again, with the short hole at index `prevIdx m`. -/
lemma moveLeft_trapAt (L : ℕ) (m : Fin 4) (hL : 1 ≤ L) :
    moveLeft (trapAt L m) m = trapAt L (prevIdx m) := by
  funext j
  fin_cases m <;> fin_cases j <;> simp [moveLeft, trapAt, prevIdx] <;> omega

/-- **The round of the trap.**  A successful coin makes the short hole move one place to
the left, and the configuration stays of the trap's shape; a lost coin leaves everything
unchanged. -/
lemma round_trapAt (L : ℕ) (m : Fin 4) (hL : 2 ≤ L) (coin : Bool) :
    round (trapAt L m) m coin = if coin then trapAt L (prevIdx m) else trapAt L m := by
  rw [round, rule4c_trapAt L m hL]
  by_cases hc : coin
  · simp [hc, moveLeft_trapAt L m (by omega)]
  · simp [hc]

/-! ## The trap computation -/

/-- The phase of the trap: the index of the short hole.  It moves one place to the left
every time a coin is won. -/
def phase (coin : ℕ → Bool) : ℕ → Fin 4
  | 0 => 0
  | t + 1 => if coin t then prevIdx (phase coin t) else phase coin t

/-- The phase moves one place to the left in a round whose coin is won, and stays put
otherwise. -/
lemma phase_succ (coin : ℕ → Bool) (t : ℕ) :
    phase coin (t + 1) = if coin t then prevIdx (phase coin t) else phase coin t := rfl

/-- The number of coins won among the rounds `0, …, t-1`. -/
def wins (coin : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => wins coin t + (if coin t then 1 else 0)

/-- The number of wins grows by one in a round whose coin is won, and stays put
otherwise. -/
lemma wins_succ (coin : ℕ → Bool) (t : ℕ) :
    wins coin (t + 1) = wins coin t + (if coin t then 1 else 0) := rfl

/-- The number of wins never decreases from one round to the next. -/
lemma wins_mono (coin : ℕ → Bool) (t : ℕ) : wins coin t ≤ wins coin (t + 1) := by
  rw [wins_succ]
  split <;> omega

/-- The number of wins is monotone in time. -/
lemma wins_mono_le (coin : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : wins coin a ≤ wins coin b := by
  induction b, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => exact Nat.le_trans ih (wins_mono coin b)

/-- The phase is the `wins`-th iterate of `prevIdx` applied to the initial phase. -/
lemma phase_eq_iter (coin : ℕ → Bool) (t : ℕ) :
    phase coin t = prevIdx^[wins coin t] (phase coin 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [phase_succ, wins_succ, ih]
    by_cases hc : coin t = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hone : wins coin t + 1 = Nat.succ (wins coin t) := by omega
      rw [hone, Function.iterate_succ_apply']
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp only [Nat.add_zero]

/-- The configuration of the trap computation at round `t`: the gaps are those of the trap
with the short hole at index `phase coin t`, and the base follows the moves of robot `0`. -/
def trapConf (L : ℕ) (coin : ℕ → Bool) : ℕ → Conf (4 * L + 3)
  | 0 => { base := 0, g := trapAt L 0 }
  | t + 1 => (trapConf L coin t).step (phase coin t) (coin t)

/-- **The trap computation.**  At every round the robot at the left end of the short hole
is activated, alone: that is the robot whose right hole is the short one. -/
def trapComputation (L : ℕ) (coin : ℕ → Bool) : Computation (4 * L + 3) (trapConf L coin 0)
    where
  conf := trapConf L coin
  robot := phase coin
  coin := coin
  start := rfl
  step := fun _ => rfl

/-- The **trap scheduler**: at every round, the robot whose right hole is the short hole —
the hole of length `L - 1` — is activated, alone.  This is the schedule of the report's
Section 4.1, "activate exactly the robot at the left end of the short hole". -/
def TrapSched (L : ℕ) {n : ℕ} {c₀ : Conf n} (c : Computation n c₀) : Prop :=
  ∀ t, (c.conf t).g (c.robot t) = L - 1

/-- The gaps of the trap computation are always those of the trap: the configuration keeps
its shape forever. -/
lemma trapConf_gap (L : ℕ) (hL : 2 ≤ L) (coin : ℕ → Bool) (t : ℕ) :
    (trapConf L coin t).g = trapAt L (phase coin t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trapConf]
    have hr : rule4c (trapAt L (phase coin t)) (phase coin t) = some Dir.left :=
      rule4c_trapAt L (phase coin t) hL
    have hguard : 0 < (trapAt L (phase coin t)) (prevIdx (phase coin t)) := by
      simp [trapAt, prevIdx_ne (phase coin t)]
      omega
    by_cases hc : coin t = true
    · simp [Conf.step, hr, hguard, hc, phase_succ, ih,
        moveLeft_trapAt L (phase coin t) (by omega)]
    · have hc' : coin t = false := Bool.eq_false_of_not_eq_true hc
      simp [Conf.step, hr, hguard, hc', phase_succ, ih]

/-- The trap computation follows the trap scheduler. -/
lemma trapComputation_sched (L : ℕ) (hL : 2 ≤ L) (coin : ℕ → Bool) :
    TrapSched L (trapComputation L coin) := by
  intro t
  have hg : ((trapComputation L coin).conf t).g = trapAt L (phase coin t) :=
    trapConf_gap L hL coin t
  have hr : (trapComputation L coin).robot t = phase coin t := rfl
  rw [hg, hr]
  simp [trapAt]

/-- The configuration of the trap computation fits on the ring of `4L+3` nodes. -/
lemma trapConf_fits (L : ℕ) (hL : 2 ≤ L) (coin : ℕ → Bool) (t : ℕ) :
    (trapConf L coin t).Fits := by
  simp only [Conf.Fits]
  have hg : (trapConf L coin t).g = trapAt L (phase coin t) := trapConf_gap L hL coin t
  rw [hg]
  have h := gapSum_trapAt L (phase coin t)
  rw [h]
  omega

/-- The configuration of the trap computation is never terminal: every robot is always
enabled, so the probability that a robot moves is `1`. -/
lemma not_terminal (L : ℕ) (hL : 2 ≤ L) (coin : ℕ → Bool) (t : ℕ) :
    ¬ Terminal ((trapComputation L coin).conf t).g := by
  have hg : ((trapComputation L coin).conf t).g = trapAt L (phase coin t) :=
    trapConf_gap L hL coin t
  rw [hg]
  intro ht
  exact ht (phase coin t) (Enabled_trapAt L (phase coin t) hL (phase coin t))

/-- The start of the trap computation is a towerless configuration of the ring of `4L+3`
nodes, as the paper requires. -/
lemma trapConf_towerless (L : ℕ) (hL : 2 ≤ L) (coin : ℕ → Bool) (t : ℕ) :
    (trapConf L coin t).Towerless :=
  Conf.towerless_of_fits (trapConf_fits L hL coin t)

/-- **The trap computation never terminates.** -/
lemma never_terminates (L : ℕ) (hL : 2 ≤ L) (coin : ℕ → Bool) :
    ¬ TerminatingExploration (trapComputation L coin) := by
  rintro ⟨_, ⟨t, ht⟩⟩
  exact not_terminal L hL coin t ht

/-! ## Fairness of the trap scheduler -/

/-- If the coin is won infinitely often, the number of wins is unbounded. -/
lemma wins_unbounded (coin : ℕ → Bool) (hinf : ∀ T, ∃ t ≥ T, coin t = true) :
    ∀ M, ∃ t, M ≤ wins coin t := by
  intro M
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨t0, ht0⟩ := ih
    by_cases h : M + 1 ≤ wins coin t0
    · exact ⟨t0, h⟩
    · have hw : wins coin t0 = M := by omega
      obtain ⟨t1, ht1, hc1⟩ := hinf (t0 + 1)
      refine ⟨t1 + 1, ?_⟩
      have hmono : wins coin t0 ≤ wins coin t1 := wins_mono_le coin (by omega)
      rw [wins_succ]
      simp [hc1]
      omega

/-- In one round the number of wins grows by at most one. -/
lemma wins_step (coin : ℕ → Bool) (t : ℕ) : wins coin (t + 1) ≤ wins coin t + 1 := by
  rw [wins_succ]
  split <;> omega

/-- If the number of wins is unbounded, then the number of wins takes every value that is
at least the number of wins already reached. -/
lemma wins_eq_of_unbounded {coin : ℕ → Bool} (hunb : ∀ M, ∃ t, M ≤ wins coin t)
    (T : ℕ) (v : ℕ) (hv : wins coin T ≤ v) : ∃ t ≥ T, wins coin t = v := by
  have hex : ∃ t, T ≤ t ∧ v ≤ wins coin t := by
    obtain ⟨t, ht⟩ := hunb v
    by_cases h : T ≤ t
    · exact ⟨t, h, ht⟩
    · refine ⟨T, le_rfl, ?_⟩
      have hlt : t ≤ T := by omega
      have hmono : wins coin t ≤ wins coin T := wins_mono_le coin hlt
      omega
  have hspec : T ≤ Nat.find hex ∧ v ≤ wins coin (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ t, T ≤ t → t < Nat.find hex → v ≤ wins coin t → False := by
    intro t ht1 ht2 ht3
    have hnot : ¬ (Nat.find hex ≤ t) := by omega
    exact absurd (Nat.find_min' hex ⟨ht1, ht3⟩) hnot
  by_cases hs0 : Nat.find hex = T
  · refine ⟨Nat.find hex, hspec.1, ?_⟩
    have h2 : v ≤ wins coin T := by
      have h3 := hspec.2
      rw [hs0] at h3
      exact h3
    rw [hs0]
    omega
  · have hsn : T < Nat.find hex := by omega
    have hsm : wins coin (Nat.find hex - 1) < v := by
      by_cases h1 : Nat.find hex - 1 < Nat.find hex
      · by_contra h2
        push Not at h2
        exact hmin (Nat.find hex - 1) (by omega) h1 h2
      · omega
    refine ⟨Nat.find hex, hspec.1, ?_⟩
    have hle : wins coin (Nat.find hex) ≤ wins coin (Nat.find hex - 1) + 1 := by
      have hsucc : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
      rw [hsucc]
      exact wins_step coin (Nat.find hex - 1)
    omega

/-- **Fairness of the trap scheduler.**  When the coin is won infinitely often, the trap
scheduler activates every robot infinitely often: the short hole moves one place to the
left at every successful move, so the phase runs through the four robots. -/
lemma trapComputation_fair (L : ℕ) (_hL : 2 ≤ L) (coin : ℕ → Bool)
    (hinf : ∀ T, ∃ t ≥ T, coin t = true) : (trapComputation L coin).Fair := by
  have hunb : ∀ M, ∃ t, M ≤ wins coin t := wins_unbounded coin hinf
  intro i T
  obtain ⟨t1, ht1, h1⟩ := wins_eq_of_unbounded hunb T (wins coin T) le_rfl
  obtain ⟨t2, ht2, h2⟩ := wins_eq_of_unbounded hunb t1 (wins coin t1 + 1) (by omega)
  obtain ⟨t3, ht3, h3⟩ := wins_eq_of_unbounded hunb t2 (wins coin t2 + 1) (by omega)
  obtain ⟨t4, ht4, h4⟩ := wins_eq_of_unbounded hunb t3 (wins coin t3 + 1) (by omega)
  let ts : Fin 4 → ℕ := fun
    | ⟨0, _⟩ => t1
    | ⟨1, _⟩ => t2
    | ⟨2, _⟩ => t3
    | ⟨3, _⟩ => t4
  have hwins : ∀ r : Fin 4, wins coin (ts r) = wins coin t1 + r.val := by
    intro r
    fin_cases r <;> simp [ts, h1, h2, h3, h4]
  have hphase : ∀ r : Fin 4,
      phase coin (ts r) = prevIdx^[r.val] (prevIdx^[wins coin t1] 0) := by
    intro r
    rw [phase_eq_iter, hwins, Nat.add_comm, Function.iterate_add]
    show (prevIdx^[r.val] ∘ prevIdx^[wins coin t1]) 0 = prevIdx^[r.val] (prevIdx^[wins coin t1] 0)
    rfl
  obtain ⟨j, hj⟩ := orbit_univ (prevIdx^[wins coin t1] 0) i
  have hr : (trapComputation L coin).robot (ts j) = phase coin (ts j) := rfl
  have hts : T ≤ ts j := by
    have h1' : t1 ≤ ts j := by
      fin_cases j <;> simp [ts] <;> omega
    omega
  refine ⟨ts j, hts, ?_⟩
  · rw [hr, hphase j, hj]

/-- **A fair trap computation.**  In the computation in which every coin is won, the trap
scheduler is fair and the computation never terminates. -/
lemma trapComputation_fair_always (L : ℕ) (hL : 2 ≤ L) :
    (trapComputation L (fun _ => true)).Fair ∧
      ¬ TerminatingExploration (trapComputation L (fun _ => true)) := by
  constructor
  · apply trapComputation_fair L hL (fun _ => true)
    intro T
    exact ⟨T, le_rfl, rfl⟩
  · exact never_terminates L hL (fun _ => true)

/-! ## The theorem -/

/-- **The trap.**  Let `L ≥ 2` and `n = 4L + 3 ≥ 11`.  The algorithm of Devismes, Petit and
Tixeuil ([DPT], Algorithms 1–4) does **not** solve the exploration problem on the ring of
`n` nodes.  Indeed, from the towerless start whose holes are `(L-1, L, L, L)`:

* the trap scheduler — which activates, at every round, the robot at the left end of the
  short hole, alone — admits **no** terminating computation at all, so the probability of
  termination is `0`, and the paper's claim that the four probabilistic robots terminate
  with probability `1` is false for `n = 4L+3 ≥ 11`;
* on the computations in which the coin is won infinitely often the trap scheduler is
  fair, and in particular there is a **fair** computation which never terminates. -/
theorem trap (L : ℕ) (hL : 2 ≤ L) :
    (∀ coin : ℕ → Bool,
        ((trapComputation L coin).conf 0).Towerless ∧
        TrapSched L (trapComputation L coin) ∧
        ¬ (∃ t, Terminal ((trapComputation L coin).conf t).g)) ∧
    (∃ coin : ℕ → Bool, (trapComputation L coin).Fair ∧
      ¬ TerminatingExploration (trapComputation L coin)) := by
  constructor
  · intro coin
    refine ⟨trapConf_towerless L hL coin 0, trapComputation_sched L hL coin, ?_⟩
    rintro ⟨t, ht⟩
    exact not_terminal L hL coin t ht
  · exact ⟨fun _ => true, trapComputation_fair_always L hL⟩

end MobilityMatters.Theorems.RingProbabilisticTime

#print axioms MobilityMatters.Theorems.RingProbabilisticTime.trap
