module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.Base

@[expose] public section

/-!
# `k` robots on a ring: the abstract dynamics of a program in `model_ring`

Part of hub task 1894 (part B of hub task 905, [Flocchini2013Ring] Algorithmica 65(3) 2013,
Thm 3.4 p.19).  Program-independent definitions: `view n c i b` is the view of robot `i` in the
positions `c` under the orientation `b` (the engine's look of `RingWholeView.system n k` with
strong multiplicity, as in `FiveRobots/Rules.lean`); `moveOf p n c i b` is where robot `i` goes when
activated with the orientation `b`; `Step p n c c'` is one atomic round of an arbitrary set of
robots, each with its own orientation; `FairSeq p n c` says every robot is activated infinitely
often; `Explores p n` is the terminating exploration of every fair sequence of rounds from a
tower-free start: every node visited, and the positions constant from some round on.

| Item | Lean | Status |
|---|---|---|
| view, move, round, fairness, exploration | `view`, `moveOf`, `Step`, `FairSeq`, `Explores` | DEFINITION |
| an idle round is a round | `step_refl` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The view of robot `i` in the positions `c` under the orientation `b`. -/
def view (n : ℕ) {k : ℕ} (c : Fin k → ZMod n) (i : Fin k) (b : Bool) : RingView n :=
  fun x => ringCount c (c i + ringSign n b * x)

/-- Where robot `i` goes when it is activated with the orientation `b`. -/
def moveOf (p : ObliviousRingProgram) (n : ℕ) (c : Fin p.robots → ZMod n) (i : Fin p.robots)
    (b : Bool) : ZMod n :=
  match p.compute n (view n c i b) with
  | .stay => c i
  | .forward => c i + ringSign n b
  | .backward => c i - ringSign n b

/-- One atomic round of an arbitrary set of robots, each with its own orientation. -/
def Step (p : ObliviousRingProgram) (n : ℕ) (c c' : Fin p.robots → ZMod n) : Prop :=
  ∀ i, c' i = c i ∨ ∃ b, c' i = moveOf p n c i b

/-- Every robot makes its move (for some orientation) in infinitely many rounds. -/
def FairSeq (p : ObliviousRingProgram) (n : ℕ) (c : ℕ → Fin p.robots → ZMod n) : Prop :=
  ∀ i T, ∃ t ≥ T, ∃ b, c (t + 1) i = moveOf p n (c t) i b

/-- **Terminating exploration**: every fair sequence of rounds from a tower-free start visits
every node and is constant from some round on. -/
def Explores (p : ObliviousRingProgram) (n : ℕ) : Prop :=
  ∀ c : ℕ → Fin p.robots → ZMod n, Function.Injective (c 0) →
    (∀ t, Step p n (c t) (c (t + 1))) → FairSeq p n c →
      (∀ y, ∃ t i, c t i = y) ∧ ∃ T, ∀ t ≥ T, c t = c T

/-- Idle rounds are rounds: no robot moves. -/
theorem step_refl (p : ObliviousRingProgram) (n : ℕ) (c : Fin p.robots → ZMod n) : Step p n c c :=
  fun _ => Or.inl rfl

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
