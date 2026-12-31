module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Variant `gathering/byzantine-ssync`: gathering with one Byzantine robot, three robots, SSYNC

Source: Agmon and Peleg, *Fault-tolerant gathering algorithms for autonomous mobile robots*,
SIAM J. Comput. 36(1), 2006 (`Agmon2006Fault`), Section 2 (model), Section 4 (impossibility).

## Model (as stated in the paper, Section 2)

* `n = 3` robots, points in the plane, unlimited visibility, anonymous, oblivious, no
  communication. The paper gives each robot a private coordinate system; **this file uses one
  global frame**, which is a simplification (see caveats).
* Semi-synchronous (SSYNC) rounds: a scheduler activates a set of robots in each round.
  Fairness: every nonfaulty robot is activated infinitely often.
* Look-Compute-Move: an active nonfaulty robot sees the multiset of positions, computes a goal
  point `g` with the (oblivious) algorithm, and moves. If `dist(p, g) <= S` it reaches `g`;
  otherwise it stops at some point of the segment `[p, g]` at distance at least `S` from `p`
  (`S > 0` is unknown to the robots and chosen by the adversary).
* Byzantine fault, at most one robot: the adversary controls the faulty robot's position
  arbitrarily in every round; it also chooses the stopping points of nonfaulty robots.
* Gathering: all nonfaulty robots reach one point and stay there forever.

## Status table

| paper statement | Lean name | status |
|---|---|---|
| Model, Section 2 (SSYNC, Look-Compute-Move, adversary, goal) | `Step`, `Run`, `Fair`, `Gathered`, `GatheringSolvable` | DEFINED |
| Theorem 4.1 (non-hyperactive algorithms fail; collinear scenario) | none | STATED ONLY |
| Lemma 4.2 (3-diverging algorithms fail; premature stopping) | none | STATED ONLY |
| Observation 4.3 (sufficient conditions C1-C5 for 3-diverging) | none | STATED ONLY |
| Theorem 4.4 (no algorithm gathers three robots with one Byzantine fault in SSYNC) | `impossibility_statement` (a `def`, not a theorem) | STATED ONLY |

## Why the impossibility is not proved here

Theorem 4.4 is not proved in this file. Its proof is planar: it needs continuous trajectories,
the premature-stopping construction with a system-dependent `S` (Lemma 4.2), the angle cases
C1-C5 of Observation 4.3, and the triangle lemmas 3.2-3.3 of the paper. I did not attempt it in
this pass, so there are no failed attempts to report. The statement is written as a `def`
(`impossibility_statement`) so that it is checked against the model.

## Non-vacuity (plain statement)

The usual check, that some algorithm meets the goal in the same model, cannot hold for this
model: the paper's Theorem 4.4 says no algorithm does. The positive results in the paper are for
other models (Section 3, crash faults in SSYNC; Section 5, Byzantine faults in FSYNC). So if
Theorem 4.4 were proved here it would be a non-existence statement about a model in which the
goal is unsolvable, and it would need to be named and marked as such.

## Caveats

* Global frame instead of private coordinate systems. The paper's argument works in the plane
  and does not depend on frames, but the Lean model does not encode frames.
* The view is the multiset of positions, including the robot's own; the robot knows its own
  position (as in the paper's Look step).

## Survey linkage (artifact audit, hub task 334, 22 Nov 2026)

Classification: **(d) superseded** by `Variants/Gathering/ByzantineSsync.lean` together with
`Survey/Gathering/ByzantineBridge.lean`, which prove Theorem 4.4 and discharge the generated row
`gathering/byzantine-ssync/lower_bound/Agmon2006Fault`
(`Claims.gathering.obligation_lb_Agmon2006Fault_byzantine_ssync_0`, in `Survey/Gathering/Proofs.lean`).
This module only states the impossibility as a `def`; no library module uses it, and it is reachable
only from the root `MobilityMatters.lean`.
-/

namespace MobilityMatters.Variants.Gathering.ByzantineSsyncHaiku

/-- A point of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Euclidean distance. -/
noncomputable def eucl (p q : Pt) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- An oblivious algorithm: from the multiset of positions (own included) and its own position,
a robot computes its goal point. -/
abbrev Alg := Multiset Pt → Pt → Pt

/-- The configuration seen by the robots: the multiset of the positions of all robots. -/
def view {n : ℕ} (p : Fin n → Pt) : Multiset Pt :=
  Finset.univ.val.map p

/-- One SSYNC round for the nonfaulty robots. `b` is the faulty robot, `act` the active set.
The faulty robot is unconstrained. An active nonfaulty robot moves to its goal if the goal is
within `S`; otherwise it stops on the segment `[p, g]` at distance at least `S` from `p`.
Inactive nonfaulty robots stay. -/
def Step (S : ℝ) (alg : Alg) (b : Fin 3) (act : Finset (Fin 3))
    (p q : Fin 3 → Pt) : Prop :=
  ∀ i : Fin 3, i ≠ b →
    if i ∈ act then
      let g := alg (view p) (p i)
      (eucl (p i) g ≤ S → q i = g) ∧
      (S < eucl (p i) g →
        (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          q i = ((p i).1 + t * (g.1 - (p i).1), (p i).2 + t * (g.2 - (p i).2))) ∧
        S ≤ eucl (p i) (q i))
    else q i = p i

/-- A run: a sequence of configurations with the faulty robot `b` and the activation sets
`act t`, where each round is a `Step`. -/
def Run (S : ℝ) (alg : Alg) (b : Fin 3) (act : ℕ → Finset (Fin 3)) (pos : ℕ → Fin 3 → Pt) :
    Prop :=
  ∀ t : ℕ, Step S alg b (act t) (pos t) (pos (t + 1))

/-- Fairness: every nonfaulty robot is activated infinitely often. -/
def Fair (b : Fin 3) (act : ℕ → Finset (Fin 3)) : Prop :=
  ∀ i : Fin 3, i ≠ b → ∀ t : ℕ, ∃ t' ≥ t, i ∈ act t'

/-- All nonfaulty robots are at one point `x` from time `t` on. -/
def Gathered (b : Fin 3) (pos : ℕ → Fin 3 → Pt) (t : ℕ) (x : Pt) : Prop :=
  ∀ t' ≥ t, ∀ i : Fin 3, i ≠ b → pos t' i = x

/-- Gathering is solvable: some algorithm, for every `S > 0`, every injective start, every
faulty robot, every fair SSYNC schedule and every adversary run, gathers the nonfaulty robots.
The adversary's choices are the start, `b`, `act`, and the run `pos`. -/
def GatheringSolvable : Prop :=
  ∃ alg : Alg, ∀ S : ℝ, 0 < S →
    ∀ (pos0 : Fin 3 → Pt), Function.Injective pos0 →
    ∀ (b : Fin 3) (act : ℕ → Finset (Fin 3)) (pos : ℕ → Fin 3 → Pt),
      pos 0 = pos0 → Fair b act → Run S alg b act pos →
      ∃ t : ℕ, ∃ x : Pt, Gathered b pos t x

/-- The impossibility claim of Theorem 4.4, as a statement (not proved in this file). -/
def impossibility_statement : Prop :=
  ¬ GatheringSolvable

end MobilityMatters.Variants.Gathering.ByzantineSsyncHaiku
