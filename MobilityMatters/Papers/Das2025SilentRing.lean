module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Optimal dispersion of silent robots in a ring

Bibhuti Das, Barun Gorain, Kaushik Mondal, Krishnendu Mukhopadhyaya, and Supantha Pandit,
*Optimal Dispersion of Silent Robots in a Ring*, arXiv:2408.05491v1, 2024.

This file formalises the finite counting step from Lemma 15 (p. 23): a robot's clockwise,
counter-clockwise, or stay choices over `y` rounds form one of `3^y` move vectors, so when the
ID range has more than `3^y` values, two ID-indexed vectors coincide. It also proves that equal
vectors from a common start yield the same endpoint on a ring. The paper's argument that the
same vector can be assigned independently to each ID in a population, and its asymptotic
lower-bound conclusion `Ω(log L)`, are not formalised here.

## Model

The paper considers silent robots with unique IDs in `[0,L]`, operating in synchronous rounds
on an anonymous oriented ring. Robots have no direct communication; they can detect whether
they are alone and whether the number at their node increased or decreased, without learning
the exact multiplicity. In each round a robot moves clockwise, counter-clockwise, or stays.
Robots may start at multiple nodes. Lemma 15 is stated for robots initially co-located; its
counting proof assigns each robot a length-`y` vector over the three possible moves.

The definitions below formalise the finite vector-counting step. They do not model the local
observations, a distributed algorithm, or the adversarial starting population, so the
signature function is an explicit input to the pigeonhole theorem.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| move choices of a robot over `y` rounds, Lemma 15, p. 23 | `Move`, `MoveVector`, `displacement`, `ringEndpoint` | DEFINED |
| Lemma 15 counting step: more than `3^y` IDs force two equal move vectors | `moveVector_card`, `id_signature_collision` | PROVED (for any ID-to-vector function, under `3^y < L + 1`) |
| equal move vectors from a common start have the same ring endpoint | `same_vector_same_endpoint` | PROVED |
| Lemma 15's lower bound `Ω(log L)` and Theorem 16's `Ω(log L + k)`, pp. 23–24 | — | STATED ONLY (the bridge from silent-robot executions to an ID-only signature function, and the asymptotic bound, are not formalised) |
| Algorithm MultiStart, Theorem 14, pp. 21–22 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Papers.Das2025SilentRing

/-- One move in an oriented ring, coded by one of three values. -/
abbrev Move := Fin 3

/-- The code for a clockwise move. -/
def clockwise : Move := 0

/-- The code for a counter-clockwise move. -/
def counterClockwise : Move := 1

/-- The code for staying at the current node. -/
def stay : Move := 2

/-- The movement vector of one robot over `y` synchronous rounds. -/
abbrev MoveVector (y : ℕ) := Fin y → Move

/-- The signed displacement contributed by one move. -/
def signedMove (m : Move) : ℤ :=
  if m = clockwise then -1 else if m = counterClockwise then 1 else 0

/-- The total signed displacement of a movement vector. -/
def displacement {y : ℕ} (v : MoveVector y) : ℤ :=
  ∑ t : Fin y, signedMove (v t)

/-- The endpoint on an oriented `n`-node ring after following a movement vector from `start`.
The convention is clockwise = `-1` and counter-clockwise = `+1` in `ZMod n`. -/
def ringEndpoint (n : ℕ) (start : ZMod n) {y : ℕ} (v : MoveVector y) : ZMod n :=
  start + (displacement v : ZMod n)

/-- There are exactly three choices at every round, hence `3^y` possible vectors. -/
theorem moveVector_card (y : ℕ) : Fintype.card (MoveVector y) = 3 ^ y := by
  simp [MoveVector]

/-- If there are more possible IDs than move vectors, any assignment of vectors to IDs has
two distinct IDs with the same vector. -/
theorem id_signature_collision (L y : ℕ)
    (signature : Fin (L + 1) → MoveVector y)
    (hcount : 3 ^ y < L + 1) :
    ∃ i j : Fin (L + 1), i ≠ j ∧ signature i = signature j := by
  by_contra h
  have hinj : Function.Injective signature := by
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  have hcard := Fintype.card_le_of_injective signature hinj
  rw [moveVector_card] at hcard
  simp only [Fintype.card_fin] at hcard
  omega

/-- Robots that start together and use the same movement vector finish at the same node,
including when the ring wraps around. -/
theorem same_vector_same_endpoint (n : ℕ) (start : ZMod n) {y : ℕ}
    (v w : MoveVector y) (h : v = w) :
    ringEndpoint n start v = ringEndpoint n start w := by
  rw [h]

end MobilityMatters.Papers.Das2025SilentRing
