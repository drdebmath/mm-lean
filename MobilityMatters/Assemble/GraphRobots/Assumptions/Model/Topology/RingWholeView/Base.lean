module

public import MobilityMatters.Assemble.GraphRobots.Core
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

/-!
# The robots on graphs: the topology `ring` with the papers' whole view: the instances, the programs and the system

The declarations of the topology that the old engine (`Assemble/GraphRobots/Ring.lean`) shares with
the composed models, moved verbatim from it on 13 Nov 2026 (full names unchanged).  The
assembler of the topology, from the meanings of the assumptions, is `Topology/RingWholeView.lean`; keeping
it in its own file means that a change of the assembler rebuilds the variants on this topology
only, and not the old engine.
-/

namespace MobilityMatters.Assemble.GraphRobots

open MobilityMatters.Common
open MobilityMatters.Formalization
open AtlasAxis

/-- An **instance** of the family `oblivious-exploration` on a ring (S10): the ring of
`n ≥ 3` nodes, `ZMod n`.  The instance says nothing about the robots: their number is a
measure of the algorithm, and their start is the adversary's, quantified in the task
under the variant's start policy. -/
structure ObliviousRingInstance where
  /-- the number of nodes of the ring -/
  n : ℕ
  /-- a ring has at least three nodes -/
  hn : 3 ≤ n

/-- The **action** of a robot on the ring: stay, step to the first node of its reading
(`forward`), or to the last one (`backward`). -/
inductive RingStep where
  /-- stay where you are -/
  | stay
  /-- step to the node `p + ε` -/
  | forward
  /-- step to the node `p - ε` -/
  | backward
  deriving DecidableEq, Repr

/-- The **view** of a robot on a ring of `n` nodes: the reading `x ↦ d_{p + ε x}` of the
whole ring from its node `p`, in the orientation `ε` the adversary chose. -/
abbrev RingView (n : ℕ) : Type := ZMod n → ℕ

/-- A **program** of the oblivious robots on a ring: the number of robots it uses (the
measure `k`, a measure of the algorithm), the placement it prescribes (read only when the
variant designates the start), and the *Compute* phase, a function of the view alone --
the robots are oblivious.  The program may depend on `n`, as in [Flocchini2013Ring]
(§2.1); the view tells `n` anyway. -/
structure ObliviousRingProgram where
  /-- the number of robots -- the measure `k` -/
  robots : ℕ
  /-- the placement the program prescribes, read only under the `designated` policy -/
  initPos : ∀ n : ℕ, 3 ≤ n → Fin robots → ZMod n
  /-- the *Compute* phase: the action, from the view -/
  compute : ∀ n : ℕ, RingView n → RingStep

/-- The **orientation** the adversary gives a robot: `true` reads the ring in the
direction of `+1`, `false` in the direction of `-1`. -/
def ringSign (n : ℕ) : Bool → ZMod n
  | true => 1
  | false => -1

/-- The **number of robots** on the node `y`. -/
def ringCount {n k : ℕ} (pos : Fin k → ZMod n) (y : ZMod n) : ℕ :=
  (Finset.univ.filter fun j => pos j = y).card

/-- The two orientations are opposite. -/
theorem ringSign_not (n : ℕ) (b : Bool) : ringSign n (!b) = - ringSign n b := by
  cases b <;> simp [ringSign]

end MobilityMatters.Assemble.GraphRobots
