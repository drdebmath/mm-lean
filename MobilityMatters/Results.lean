module

public import MobilityMatters.Plane.Robots
public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# Recurring assumptions stated on individual results

The atlas records knowledge or model details that only a particular algorithm needs
in a result's `assumes` list rather than as an axis. The ones that recur, and that are
assumptions about the model (not about a proof), are defined here. Each is tagged
`-- result: <text>` with the exact wording used in the atlas.
-/

namespace MobilityMatters.Results

open MobilityMatters.Plane

variable {V R : Type*}

-- result: exclusive: no two robots ever share a node or traverse an edge together
/-- **Exclusivity** (robots on graphs): no two robots share a node, and no two robots
swap nodes along an edge in one step. -/
def Exclusive (pos : ℕ → R → V) : Prop :=
  (∀ t r r', r ≠ r' → pos t r ≠ pos t r') ∧
  ∀ t r r', r ≠ r' → ¬ (pos (t + 1) r = pos t r' ∧ pos (t + 1) r' = pos t r)

-- result: towers allowed (not exclusive)
/-- **Towers allowed**: several robots may share a node. -/
def TowersAllowed (_ : ℕ → R → V) : Prop := True

-- result: self-inconsistent robots
/-- **Self-inconsistent robots**: a robot's local frame may change at every Look:
frames are indexed by time. A *consistent* robot keeps its frame. -/
def Consistent {n : ℕ} (F : ℕ → Fin n → Frame) : Prop := ∀ t i, F t i = F 0 i

-- result: each robot keeps a fixed unit of distance, while its rotation and reflection may change at every Look
/-- **Variable disorientation with a fixed unit**: the scale of each robot's frame is
constant over time; rotation and reflection may change at every Look. -/
def FixedUnit {n : ℕ} (F : ℕ → Fin n → Frame) : Prop := ∀ t i, (F t i).scale = (F 0 i).scale

theorem Consistent.fixedUnit {n : ℕ} {F : ℕ → Fin n → Frame} (h : Consistent F) :
    FixedUnit F := fun t i => by rw [h t i]

-- result: the radius is the common unit of distance
/-- **Common unit**: every robot uses the same unit of distance. -/
def CommonUnit {n : ℕ} (F : Fin n → Frame) : Prop := ∀ i j, (F i).scale = (F j).scale

-- result: initial distance graph (edges between robots at distance at most $V$) connected
/-- **Connected initial visibility graph** (limited visibility `V`). -/
def InitialVisibilityConnected {n : ℕ} (Vis : ℝ) (c : Config n) : Prop :=
  (SimpleGraph.fromRel fun i j => dist (c i) (c j) ≤ Vis).Connected

-- result: unfair sequential adversary
-- result: unfair sequential scheduler with atomic moves
/-- **Unfair sequential scheduler**: one robot per round, with no fairness guarantee. -/
def UnfairSequential (σ : Schedule.RoundSchedule R) : Prop := ∀ t, ∃ a, σ t = {a}

theorem Schedule.IsSequential.unfair {σ : Schedule.RoundSchedule R}
    (h : Schedule.IsSequential σ) : UnfairSequential σ := h.1

-- result: $f$ known to all agents
-- result: knows $n$
-- result: knows $k$
-- result: robots know $n$
/-- **Knowledge of a parameter**: the program may depend on its value. A program
family `alg : ℕ → Prog` *uses* knowledge of a parameter `p` of the instance when it
runs `alg (p I)` on instance `I`. Not knowing it means `alg` is constant. -/
def KnowsParam {Inst Prog : Type*} (p : Inst → ℕ) (alg : ℕ → Prog) : Inst → Prog :=
  fun I => alg (p I)

-- result: the robots know the minimum move length $\delta$
-- result: $\delta$ known and common
/-- **Known `δ`**: the non-rigid movement parameter is part of the robots' input. -/
def KnowsDelta {Prog : Type*} (alg : ℝ → Prog) (δ : ℝ) : Prog := alg δ

-- result: $n \ge 3f+1$
/-- **Byzantine-resilient majority**: `n ≥ 3f + 1`. -/
def ByzantineThreshold (n f : ℕ) : Prop := 3 * f + 1 ≤ n

-- result: $k = n$
/-- **As many agents as nodes**. -/
def AgentsEqNodes (k n : ℕ) : Prop := k = n

end MobilityMatters.Results
