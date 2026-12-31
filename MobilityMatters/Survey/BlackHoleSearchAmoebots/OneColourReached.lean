module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourPhased
@[expose] public section
/-!
# One colour and the proximity goal: at most one enabled particle in the configurations that are reached

Hub task #7493 (continues #7455 and #7465). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3) and a fair asynchronous scheduler (p. 4), so the adversary chooses the three rotations and the
order of the looks and moves.

`OneEnabled rule` (`OneColourSchedules.lean`) asks for at most one enabled particle in **every** configuration. The class
of this file is wider: `OneReached A rule` asks for it only in the configurations that the motion with atomic turns
(`tflow`) reaches from the starts in the set `A`; it asks for it in every region, for all rotations and every order of the
turns. `Start` is the set of the admitted starts: three different nodes, connected, not a Δ. `Free rule`: the rule does not
use the compass. `twoGaits` is the rule of this file, a table with 20 entries. `FairTurns τ`: in the order `τ` each particle
has a turn again and again. `Strip`, `Skew`, `hgt` are as in `OneColourReturn.lean`.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source, (1) of the task: the wider class contains the class `OneEnabled` | `oneColourReached_of_oneEnabled` | PROVED, for every set of starts. Hypothesis: `OneEnabled rule` |
| not in the source, (1) of the task: **`oneColourPhased_run` for the wider class**: every run has the configurations of `tflow` for some order of the turns | `oneColourReached_run` | PROVED for every area and all rotations, with or without compass. Hypotheses: `OneReached A rule`; the start is in `A`, on three different nodes of the area; `CommonChirality`; all three particles alive at time `t` |
| not in the source, (1) of the task: **the class is strictly larger by one rule** | `oneColourReached_larger` | PROVED: `twoGaits` is without compass and in the class for `Start`, and not in `OneEnabled`. No hypothesis |
| not in the source, (2) of the task: **a rule of the class sweeps the strips of every width `W ≥ 5` and enters every node beyond the start line** | `oneColourReached_sweeps` | PROVED for the three directions of a strip and both sides of each, all rotations and every order with `FairTurns`, from one bent start for each strip. Hypothesis: `5 ≤ W`. It enters every node `x` of the strip with `W ≤ hgt k x` (beyond the start line). The motion is without a black hole |
| not in the source, (2) of the task: `oneColourSchedules_never_enters` is **false** for the class, with every number in the place of 19 and 16 | `oneColourReached_enters` | PROVED (counterexample `twoGaits` in a strip) |
| not in the source, (2) of the task: **`never_solved` for the class, from the straight start** | `oneColourReached_never_solved` | PROVED: no time of any run is solved, nobody moves. Hypotheses: `Free rule`; `OneReached A rule`; the start is the straight line with middle `a` and is in `A`; all nodes within 3 hops of `a` are in the area; the black hole is more than 2 hops from `a`; `CommonChirality` |
| not in the source, (2) of the task: no order of the turns and no rotations break a motion of the class | `oneColourReached_order` | PROVED. Hypotheses: `Free rule`; `OneReached A rule`; the start in `A`, on three different nodes of the region; `FairTurns` for one of the two orders |
| not in the source: the number 149 of the cycles, and which of them share a table | - | NOT FORMALISED; search only, see below |
| not in the source: a rule of the class that enters every node of every area from every bent start | - | NOT FORMALISED; open |
| not in the source: strips with `W` from 2 to 4 | - | NOT FORMALISED; `twoGaits` does not sweep them (search) |
| not in the source, (3) of the task: two enabled particles in a reached configuration | - | NOT FORMALISED; open, not attempted |

**No survey row is proved here, and `twoGaits` is not a solver**: from the straight start it rests. The theorems of this file
are about rules and do not have the hypothesis "the rule solves every admitted instance". Theorems about solvers, as in
`OneColourSweep.lean`, `OneColourReturn.lean` and `OneColourPhased.lean`, have no instance if Corollary 2 holds. That no rule
without compass is a solver was known (`oneColourFixed_noCompass_fails`).

## The answer to (2)

* The adversary has nothing against a gait of the class. If the rule does not use the compass, the rotations change
  nothing; if at most one particle is enabled, the order of the turns changes nothing (`oneColourReached_order`). So all
  149 cycles survive all rotations and all orders, and none of them can be broken or kept in a strip by a schedule.
* A gait alone enters only the nodes along one line. A sweep needs two different gaits, one for each way. `twoGaits` has
  two, and it turns at both sides with a step of one node.
* So the bounds of #7455 are not true for the class, and an exclusion must use other starts. The straight start excludes
  the whole class: both ends see the same up to half a turn, so both are enabled or none is, and the middle one sees a
  symmetric view.
* For Corollary 2: "one enabled particle in the reached configurations" with bent starts only does not stop a sweep of
  wide strips. A proof for such rules must use more than the motion in one strip: the
  ends of the area, corners, or a death.

## The proof

* `Fits`, `FitC`: an entry, turned by one of six rotations, fits what the particle reads. `dec_fwd`, `dec_bwd`: a particle
  moves if and only if an entry fits, in the direction of the entry. `table_uniq`: two entries that fit agree.
* `cert`: 86 states, up to rotation and translation. A state has the places of the three particles and a few nodes that
  are known to be in the region or outside, because somebody has seen them. `cert_ok` (`decide +kernel`, about 15 seconds):
  in no state two particles are enabled, for no region that agrees with the known nodes, and each move leads to a state.
  `inC_start`: every admitted start belongs to a state. `Good.turn`: so does all that is reached (`twoGaits_one`).
* `wait`, `advance`: the configuration waits until the enabled particle has its turn.
* The period in a strip with the rows `0` to `W` has six checked pieces (`up_ok`, …), each in a window that shows the same
  boundary for every `W ≥ 5`: one row up (4 moves), to the upper side (6), the turn (14), one row down (4), to the lower side
  (1), the turn (14). `later`: after a period the group is one node further on. `cover`: each row is visited.
* `line_rest`, `line_flow`: the straight line. `oneColourReached_run` uses `Atomic` and `atomic_run_at` of
  `OneColourPhased.lean`: their proofs use `OneEnabled` only in the configuration that the run has reached.

## What the search says (a guide, not proved in Lean)

About 20 CPU-minutes, `ownscratch/lane5/t7493`.
* `s2.py`: of the 149 cycles in the plane, 130 contain the bent start. Only 4 pairs of cycles fit in one table, two pairs up
  to reflection. The two gaits of `twoGaits` are one of these pairs; in both a particle moves that sees only one fellow, next to
  it.
* `s1.py`: from the bent start 372 tables move the group on in the plane; from the straight start none moves.
* `s4.cpp`: sweeps of the strip with 12 rows, for tables with at most one enabled particle in every region. Found for one
  of the pairs. `w.py`: the same table sweeps all strips tested, with 6 to 12, 18 and 19 rows. `a.py`: in closed areas with
  sides up to 5 it comes to rest in all cases and enters every node only once.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourReached
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourNear OneColourReturn OneColourSchedules
  OneColourPhased
open OneColourFixed (Hex)

/-! ## The class -/

/-- **At most one particle is enabled in the configurations that are reached**: in every region, for all rotations, from
every start in `A` on three different nodes of the region, and for every order of the atomic turns. -/
def OneReached (A : (Fin 3 → Node) → Prop) (rule : View 1 → Option (Fin 1) × Silbot.Action) : Prop :=
  ∀ (H : Node → Prop) [DecidablePred H] (K : Fin 3 → ZMod 6) (s : Fin 3 → Node), A s → Function.Injective s →
    (∀ i, H (s i)) → ∀ (τ : ℕ → Fin 3) (n : ℕ) (i j : Fin 3), Pend rule K H (tflow rule K H τ (con s) n) i →
      Pend rule K H (tflow rule K H τ (con s) n) j → i = j

/-! ## The rule `twoGaits` -/

/-- An entry of the table: the visible fellows, the boundary nodes, the direction of the expansion. -/
structure Ent where
  fs : List Node
  bs : List Node
  d : ZMod 6

/-- A state of the certificate: the places of the group, nodes known to be in the region, nodes known to be outside, and
the states after a move: number, rotation, translation, order of the particles. -/
structure Stt where
  sh : Fin 3 → Node
  ins : List Node
  outs : List Node
  nx : List (ℕ × ZMod 6 × Node × (Fin 3 → Fin 3))

/-- A step of a path: the particle, the rotation, the number of the entry, the places after the step. -/
abbrev Stp := Fin 3 × ZMod 6 × ℕ × (Fin 3 → Node)

/-- **The table**, found by the search. -/
def table : List Ent := [
  ⟨[(-2, 1), (-2, 2)], [], 4⟩,
  ⟨[(-1, 0)], [], 2⟩,
  ⟨[(-2, 1), (-1, 0)], [], 5⟩,
  ⟨[(-2, 2), (-1, 0)], [], 2⟩,
  ⟨[(-1, 2)], [(-2, 0), (-2, 1), (-2, 2)], 1⟩,
  ⟨[(-1, 1)], [(-2, 0), (-1, -1), (0, -2)], 1⟩,
  ⟨[(0, -1)], [(-2, 0), (-2, 1), (-2, 2)], 0⟩,
  ⟨[(0, 1)], [(-2, 0), (-1, -1), (0, -2)], 0⟩,
  ⟨[(-2, 1), (0, 2)], [(-2, 0), (-1, -1), (0, -2)], 2⟩,
  ⟨[(-1, -1)], [(-2, 2), (-1, 2), (0, 2)], 2⟩,
  ⟨[(-2, 0), (0, -2)], [(-2, 2), (-1, 2), (0, 2)], 2⟩,
  ⟨[(0, -1)], [(-2, 2), (-1, 2), (0, 2)], 1⟩,
  ⟨[(-2, 0), (0, -1)], [(-2, 2), (-1, 2), (0, 2)], 0⟩,
  ⟨[(-1, 0), (1, -2)], [(-2, 2), (-1, 2), (0, 2)], 0⟩,
  ⟨[(1, -1)], [(-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1, 2)], 0⟩,
  ⟨[(0, -2), (1, 1)], [(-2, 0), (-2, 1), (-2, 2)], 3⟩,
  ⟨[(1, 1)], [(-2, 0), (-2, 1), (-1, -1), (-1, 0), (0, -2), (0, -1), (1, -2)], 0⟩,
  ⟨[(0, -2)], [(-2, 1), (-2, 2), (-1, 1), (-1, 2), (0, 1), (0, 2), (1, 1)], 3⟩,
  ⟨[(-1, -1), (1, -2)], [(-2, 1), (-2, 2), (-1, 1), (-1, 2), (0, 1), (0, 2), (1, 1)], 3⟩,
  ⟨[(1, 1), (2, -2)], [(-2, 0), (-2, 1), (-2, 2)], 5⟩]

/-- The states of the certificate. The rule reaches no other configuration from an admitted start. -/
def cert : List Stt := [
  ⟨![(0, 0), (0, 1), (1, -1)], [], [], [(2, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (0, 2)], [], [], []⟩,
  ⟨![(0, 0), (0, 1), (1, -2)], [(-1, -1), (1, -3), (2, -3), (2, -1), (3, -3), (3, -2)], [], [(3, 5, (0, 0), ![0, 1, 2]), (4, 0, (0, 0), ![0, 1, 2]), (5, 4, (-1, 1), ![1, 0, 2]), (6, 4, (-1, 1), ![1, 0, 2]), (7, 3, (1, 1), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 1), (2, -1)], [(-1, -1), (0, 2)], [(-2, 1), (-2, 3)], [(8, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (1, -2)], [(-1, 0), (-1, 2), (2, -3), (3, -3)], [(0, 3)], [(9, 3, (1, -2), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (1, 2)], [(-2, 1), (-2, 3), (-1, -1), (-1, 2), (-1, 3), (0, 4)], [(-3, 3)], [(1, 0, (0, 0), ![0, 1, 2]), (10, 1, (1, 0), ![0, 1, 2]), (11, 0, (0, -1), ![0, 1, 2]), (12, 2, (-1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (1, 2)], [(-3, 3), (-2, 1), (-2, 3), (-1, -1), (-1, 2), (-1, 3), (0, 4)], [], [(1, 0, (0, 0), ![0, 1, 2]), (11, 0, (0, -1), ![0, 1, 2]), (12, 2, (-1, 0), ![0, 1, 2]), (13, 1, (1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 3), (1, 1)], [(-2, 3), (-2, 4), (1, -2), (2, -1), (2, 1)], [(3, -1)], [(14, 3, (1, 1), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (2, -2)], [(-1, -1), (0, 2), (1, -1), (2, -3), (2, 1), (3, -3)], [(-2, 1), (-2, 3)], [(15, 1, (2, -2), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (1, -2), (2, -4)], [(-2, 1)], [], [(16, 4, (0, -1), ![0, 1, 2]), (17, 1, (2, -3), ![2, 1, 0]), (18, 1, (2, -3), ![2, 1, 0]), (19, 1, (3, -4), ![2, 1, 0])]⟩,
  ⟨![(0, 0), (0, 1), (2, 0)], [(-3, 2), (-2, 3), (-1, 2), (0, 3), (1, 2)], [(-1, 4)], [(0, 1, (1, 0), ![0, 1, 2]), (20, 2, (2, 0), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 2), (1, 3)], [(-2, 2), (-2, 3), (-2, 4), (-1, 4), (0, 5)], [(0, -1)], [(21, 3, (1, 3), ![1, 2, 0]), (22, 3, (0, 3), ![2, 1, 0])]⟩,
  ⟨![(0, 0), (1, -2), (2, -4)], [(-2, 0), (-2, 1), (4, -5)], [], [(17, 1, (2, -3), ![2, 1, 0]), (17, 4, (0, -1), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (2, 0)], [(-3, 2), (-2, 3), (-1, 2), (-1, 4), (0, 3), (1, 2)], [], [(0, 1, (1, 0), ![0, 1, 2]), (23, 2, (2, 0), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (1, -2)], [(-1, 2), (2, 1), (3, -3), (3, -2)], [(-2, 2), (2, -1)], []⟩,
  ⟨![(0, 0), (0, 2), (2, 1)], [(-1, 0), (-1, 2), (-1, 3), (0, -1), (1, 3), (2, 2), (3, 2)], [(0, 4)], [(24, 0, (0, 0), ![0, 1, 2]), (25, 5, (0, 2), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 1), (1, 2)], [(-2, 1), (-1, -1), (1, -2)], [(-1, 2)], []⟩,
  ⟨![(0, 0), (0, 1), (1, 2)], [(-2, 1), (-1, -1), (0, 4), (1, -2)], [(-1, 2)], []⟩,
  ⟨![(0, 0), (0, 1), (1, 2)], [(-2, 1), (-1, 2), (0, 4), (1, -2)], [(-1, -1)], [(1, 0, (0, 0), ![0, 1, 2]), (26, 1, (1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (1, 3)], [(-2, 2), (-2, 3), (0, 5)], [(0, -1)], [(27, 3, (1, 3), ![1, 2, 0]), (28, 3, (0, 3), ![2, 1, 0])]⟩,
  ⟨![(0, 0), (0, 3), (1, 1)], [(2, -1), (2, 1), (2, 3), (3, -1), (3, 1)], [(-2, 2), (-2, 3), (-2, 4), (4, -1)], [(29, 3, (1, 1), ![1, 2, 0]), (30, 4, (-1, 3), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 3), (1, 1)], [(1, -2), (2, -1), (2, 1), (2, 3), (3, -1), (3, 1)], [(1, 4)], [(31, 3, (1, 1), ![1, 2, 0]), (32, 4, (0, 2), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 1), (0, 3)], [(-2, 0), (1, -1), (2, -1), (2, 1)], [(-3, 2), (-1, 2), (0, 4)], []⟩,
  ⟨![(0, 0), (0, 3), (1, 1)], [(2, -1), (2, 1), (2, 3), (3, -1), (3, 1), (4, -1)], [(-2, 2), (-2, 3), (-2, 4)], [(29, 3, (1, 1), ![1, 2, 0]), (33, 4, (-1, 3), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 1), (2, 1)], [(0, -1), (1, 2), (2, 2)], [], [(34, 1, (1, 0), ![0, 1, 2]), (35, 5, (0, 1), ![2, 0, 1]), (36, 5, (0, 1), ![2, 0, 1]), (37, 1, (1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (2, -2)], [(0, 2), (2, -3), (2, 1), (3, -3)], [(1, -1)], []⟩,
  ⟨![(0, 0), (0, 1), (2, 0)], [(-2, 3), (-1, 2)], [(-3, 2)], [(0, 1, (1, 0), ![0, 1, 2]), (38, 2, (2, 0), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 3), (1, 1)], [(1, -2), (2, 1), (2, 3), (3, 1)], [(1, 4)], [(39, 3, (1, 1), ![1, 2, 0]), (40, 4, (0, 2), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 1), (0, 3)], [(-2, 0), (1, -1), (2, 1)], [(-3, 2), (-1, 2), (0, 4)], []⟩,
  ⟨![(0, 0), (0, 1), (1, -2)], [(-2, 2), (-1, 2), (2, 1)], [(2, -1), (3, -3), (3, -2)], []⟩,
  ⟨![(0, 0), (0, 2), (2, 1)], [(-3, 2), (-3, 3), (-2, 4), (-1, 0), (-1, 2), (-1, 3), (0, 4), (1, 3)], [(-1, 5), (0, -1), (1, -1), (2, -1)], [(41, 0, (0, 2), ![1, 0, 2]), (42, 5, (0, 2), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 1), (1, -2)], [(-2, 2), (-1, 2), (2, 1)], [(2, -1)], []⟩,
  ⟨![(0, 0), (0, 1), (2, 0)], [(-3, 2), (-2, 3), (-1, 2), (0, 3), (1, -2), (1, 2)], [], [(0, 1, (1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (2, 1)], [(-3, 2), (-3, 3), (-2, 4), (-1, 0), (-1, 2), (-1, 3), (-1, 5), (0, 4), (1, 3)], [(0, -1), (1, -1), (2, -1)], [(41, 0, (0, 2), ![1, 0, 2]), (42, 5, (0, 2), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 1), (2, -1)], [(-2, 1), (-2, 3), (-1, -1), (0, 2)], [], [(43, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (2, -2)], [(-1, -1), (-1, 2), (-1, 3), (0, 2)], [(3, -3)], [(44, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (1, -2)], [(-1, 0), (-1, 2), (2, -3), (3, -3)], [], [(9, 3, (1, -2), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (2, -1)], [(-2, 1), (-1, -1), (0, 2)], [(-2, 3)], [(45, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 3), (1, 1)], [(2, 1), (3, 1)], [(-2, 2), (-2, 3), (-2, 4), (2, 3)], [(46, 3, (1, 1), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (1, -2)], [(-1, 2), (2, 1)], [(2, -1)], []⟩,
  ⟨![(0, 0), (0, 1), (2, 0)], [(-3, 2), (-2, 3), (-1, 2), (1, -2)], [], [(0, 1, (1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (1, -2), (2, -1)], [], [], [(47, 1, (1, -2), ![1, 0, 2]), (47, 3, (2, -1), ![2, 1, 0]), (47, 5, (0, 0), ![0, 2, 1])]⟩,
  ⟨![(0, 0), (0, 1), (2, -2)], [(0, 2), (2, -3), (2, 1)], [(1, -1), (3, -3)], []⟩,
  ⟨![(0, 0), (0, 1), (2, -2)], [(-2, 1), (-2, 3), (-1, -1), (0, 2), (1, -1), (2, -3), (2, 1), (3, -3)], [], [(48, 4, (-1, 1), ![1, 0, 2])]⟩,
  ⟨![(0, 0), (0, 2), (2, -1)], [(-1, 2), (-1, 3), (0, -2)], [], [(49, 2, (2, 0), ![1, 2, 0]), (50, 2, (1, 0), ![1, 2, 0]), (51, 2, (1, 0), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (2, -2)], [(-2, 1), (-1, -1), (0, 2), (1, -1), (2, -3), (2, 1), (3, -3)], [(-2, 3)], [(52, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (1, -2)], [(-1, 2), (2, 1)], [(2, -1), (3, -3), (3, -2)], []⟩,
  ⟨![(0, 0), (0, 1), (2, -1)], [], [(0, 2)], [(53, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (0, 3)], [(-3, 2), (-3, 3), (-2, 0), (-1, 2), (-1, 3), (0, 4), (1, -1)], [], [(54, 1, (1, 0), ![0, 1, 2]), (55, 3, (0, 3), ![2, 1, 0]), (56, 3, (0, 3), ![2, 1, 0])]⟩,
  ⟨![(0, 0), (0, 2), (2, 0)], [(-1, 0), (-1, 2), (-1, 3), (2, 1), (3, 0)], [(0, -1), (1, -1)], [(57, 2, (2, 0), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (2, -1)], [(-2, 1), (-2, 3), (-1, -1)], [], [(58, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (2, -1)], [(-2, 1), (-2, 3)], [(-1, -1)], [(59, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (2, -2)], [(-2, 1), (-1, -1), (-1, 2), (0, 2), (3, -3)], [(-2, 3), (-1, 3), (0, 3)], [(60, 1, (2, -2), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (2, -2)], [(1, -1), (2, -3), (2, 1), (3, -3)], [(0, 2)], [(61, 5, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (2, 1)], [(-2, 0), (0, -1), (1, 2), (3, 1)], [], [(34, 1, (1, 0), ![0, 1, 2]), (62, 5, (0, 1), ![2, 0, 1]), (63, 5, (0, 1), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 2), (0, 4)], [(-1, 4), (0, -1), (1, 0)], [(0, 5)], [(64, 3, (0, 2), ![1, 0, 2])]⟩,
  ⟨![(0, 0), (0, 2), (1, 3)], [(-1, 4), (0, -1), (0, 5), (1, 4), (2, 2), (2, 3), (3, 0), (3, 1)], [(-2, 3), (-2, 4)], [(65, 5, (1, 3), ![2, 1, 0])]⟩,
  ⟨![(0, 0), (0, 2), (2, 1)], [(0, -1), (1, -1), (2, -2), (2, -1)], [(-1, 2), (-1, 3), (2, 2)], []⟩,
  ⟨![(0, 0), (0, 1), (2, -2)], [(-2, 1), (-2, 3), (-1, -1), (1, -1), (2, -3), (2, 1), (3, -3)], [], [(48, 4, (-1, 1), ![1, 0, 2])]⟩,
  ⟨![(0, 0), (0, 1), (2, -2)], [(-2, 1), (-2, 3), (1, -1), (2, -3), (2, 1), (3, -3)], [(-1, -1)], [(48, 4, (-1, 1), ![1, 0, 2])]⟩,
  ⟨![(0, 0), (0, 2), (1, 3)], [(-2, 3), (-1, 4), (0, -1), (2, 2), (3, 0), (3, 1)], [(1, 4), (2, 3)], [(66, 3, (0, 3), ![2, 1, 0])]⟩,
  ⟨![(0, 0), (0, 1), (2, 0)], [(-1, 2), (3, -1)], [(-3, 2), (-2, 3)], [(0, 1, (1, 0), ![0, 1, 2]), (67, 2, (2, 0), ![1, 2, 0]), (68, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (2, -2)], [(-1, -1), (-1, 2), (0, 2), (0, 3)], [(3, -3)], [(69, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (1, -2)], [(-1, 0), (-1, 2), (0, 3), (2, -3), (3, -3)], [], []⟩,
  ⟨![(0, 0), (0, 2), (1, -2)], [(-1, 0), (-1, 2), (0, 3)], [(2, -3)], [(70, 1, (1, -1), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (1, -3), (3, -4)], [(-2, 1), (2, 0), (3, -1)], [(-1, -2), (1, -4)], [(71, 2, (2, -3), ![2, 1, 0])]⟩,
  ⟨![(0, 0), (0, 1), (0, 3)], [(-3, 2), (-3, 3), (-1, 2), (0, 4), (1, -1)], [(-2, 0)], [(72, 1, (1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 3), (1, 1)], [(2, 1)], [(-2, 2), (-2, 3), (-2, 4), (2, 3), (3, 1)], [(46, 3, (1, 1), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 2), (2, 0)], [(-1, 0), (-1, 2), (-1, 3), (0, -1), (0, 3), (1, -1), (2, 1), (3, -1)], [], [(73, 4, (0, 2), ![2, 0, 1]), (74, 2, (2, 0), ![1, 2, 0]), (75, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (2, -1)], [(-1, 2), (0, -2), (0, 3)], [], [(50, 2, (1, 0), ![1, 2, 0]), (51, 2, (1, 0), ![1, 2, 0]), (76, 2, (2, 0), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (2, 1)], [(0, -1), (1, 2), (3, 1)], [(-2, 0)], [(34, 1, (1, 0), ![0, 1, 2]), (37, 1, (1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (3, -1)], [(0, -2), (2, -3), (3, -3), (4, 0)], [(-1, 2), (1, 2)], [(77, 5, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (2, 1)], [(-2, 0), (0, -1), (3, 1)], [], [(34, 1, (1, 0), ![0, 1, 2]), (78, 5, (0, 1), ![2, 0, 1]), (79, 5, (0, 1), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 2), (2, 1)], [(-1, 0), (-1, 2), (0, -1), (1, -1), (2, -2), (2, -1)], [(2, 2)], [(80, 5, (1, 1), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 2), (2, 1)], [(-1, 0), (-1, 2), (-1, 3), (1, -1), (2, -2), (2, -1)], [(2, 2)], [(81, 5, (1, 1), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 2), (2, 1)], [(-1, 0), (-1, 2), (-1, 3), (0, -1), (1, -1), (2, -2), (2, -1)], [(2, 2)], [(80, 5, (1, 1), ![2, 0, 1])]⟩,
  ⟨![(0, 0), (0, 2), (2, 0)], [(-1, 0), (-1, 2), (-1, 3), (2, 1), (3, -1)], [(0, -1), (1, -1)], [(82, 2, (2, 0), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 1), (1, 2)], [(-1, -1), (-1, 2), (-1, 3), (0, 4), (3, -1), (3, 0)], [(-3, 3), (-2, 1), (-2, 3)], [(83, 1, (1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (2, -2)], [(-1, -1), (0, 2), (0, 3)], [(3, -3)], [(84, 0, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (1, -2)], [(-1, 0), (0, 3), (2, -3), (3, -3)], [], []⟩,
  ⟨![(0, 0), (0, 1), (1, -2)], [(-2, 1), (-1, -1), (1, -3), (2, -3), (2, -1), (3, -2)], [(-2, 2), (-1, 2)], [(3, 5, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 1), (1, -2)], [(-2, 1), (-1, -1), (1, -3), (2, -1), (3, -2)], [(-2, 2), (-1, 2)], [(3, 5, (0, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (2, 1)], [(-1, 0), (1, -1), (2, -2), (2, -1)], [(-1, 2), (-1, 3), (2, 2)], []⟩,
  ⟨![(0, 0), (0, 1), (2, 0)], [(-3, 2), (-1, 2), (1, -2), (1, 2), (2, -2)], [(-2, 3), (-1, 4), (0, 3)], [(0, 1, (1, 0), ![0, 1, 2])]⟩,
  ⟨![(0, 0), (0, 2), (2, -1)], [(0, -2), (0, 3)], [], [(50, 2, (1, 0), ![1, 2, 0]), (51, 2, (1, 0), ![1, 2, 0]), (85, 2, (2, 0), ![1, 2, 0])]⟩,
  ⟨![(0, 0), (0, 2), (2, 0)], [(-1, 0), (-1, 2), (-1, 3), (3, -1)], [(0, -1), (1, -1)], [(82, 2, (2, 0), ![1, 2, 0])]⟩]

/-- One row up. -/
def upL : List Stp := [
  (0, 3, 2, ![(-5, 5), (-3, 4), (-2, 3)]),
  (2, 5, 1, ![(-5, 5), (-3, 4), (-2, 4)]),
  (2, 0, 1, ![(-5, 5), (-3, 4), (-3, 5)]),
  (2, 1, 3, ![(-5, 5), (-3, 4), (-4, 5)])]

/-- To the upper side. -/
def topL : List Stp := [
  (0, 3, 2, ![(-7, 7), (-5, 6), (-4, 5)]),
  (2, 5, 1, ![(-7, 7), (-5, 6), (-4, 6)]),
  (2, 0, 1, ![(-7, 7), (-5, 6), (-5, 7)]),
  (2, 0, 12, ![(-7, 7), (-5, 6), (-4, 7)]),
  (2, 0, 9, ![(-7, 7), (-5, 6), (-5, 8)]),
  (2, 0, 17, ![(-7, 7), (-5, 6), (-6, 8)])]

/-- The turn at the upper side. -/
def turnL : List Stp := [
  (1, 0, 18, ![(-7, 7), (-7, 8), (-5, 6)]),
  (2, 0, 0, ![(-7, 7), (-7, 8), (-5, 5)]),
  (1, 5, 14, ![(-7, 7), (-6, 7), (-5, 5)]),
  (1, 0, 13, ![(-7, 7), (-5, 7), (-5, 5)]),
  (1, 0, 10, ![(-7, 7), (-6, 8), (-5, 5)]),
  (0, 4, 8, ![(-6, 7), (-6, 8), (-5, 5)]),
  (1, 5, 14, ![(-6, 7), (-5, 7), (-5, 5)]),
  (2, 5, 0, ![(-6, 7), (-5, 7), (-6, 5)]),
  (1, 5, 6, ![(-6, 7), (-4, 6), (-6, 5)]),
  (0, 5, 19, ![(-6, 6), (-4, 6), (-6, 5)]),
  (2, 4, 1, ![(-6, 6), (-4, 6), (-5, 5)]),
  (1, 1, 0, ![(-6, 6), (-3, 5), (-5, 5)]),
  (0, 2, 1, ![(-6, 5), (-3, 5), (-5, 5)]),
  (0, 3, 1, ![(-5, 4), (-3, 5), (-5, 5)])]

/-- One row down. -/
def downL : List Stp := [
  (0, 4, 1, ![(-3, 3), (-4, 4), (-2, 4)]),
  (2, 1, 0, ![(-3, 3), (-4, 4), (-1, 3)]),
  (1, 2, 1, ![(-3, 3), (-4, 3), (-1, 3)]),
  (1, 3, 1, ![(-3, 3), (-3, 2), (-1, 3)])]

/-- To the lower side. -/
def botL : List Stp := [
  (0, 3, 11, ![(-2, 0), (-2, 2), (0, 2)])]

/-- The turn at the lower side. -/
def backL : List Stp := [
  (0, 3, 17, ![(-1, 0), (-2, 2), (0, 2)]),
  (0, 1, 16, ![(-1, 1), (-2, 2), (0, 2)]),
  (2, 1, 0, ![(-1, 1), (-2, 2), (1, 1)]),
  (1, 2, 1, ![(-1, 1), (-2, 1), (1, 1)]),
  (1, 2, 6, ![(-1, 1), (-3, 2), (1, 1)]),
  (0, 2, 15, ![(0, 0), (-3, 2), (1, 1)]),
  (2, 2, 4, ![(0, 0), (-3, 2), (0, 1)]),
  (0, 2, 14, ![(-1, 1), (-3, 2), (0, 1)]),
  (2, 1, 5, ![(-1, 1), (-3, 2), (-1, 2)]),
  (2, 1, 3, ![(-1, 1), (-3, 2), (-2, 2)]),
  (1, 3, 2, ![(-1, 1), (-4, 3), (-2, 2)]),
  (0, 1, 7, ![(-1, 2), (-4, 3), (-2, 2)]),
  (0, 0, 1, ![(-2, 3), (-4, 3), (-2, 2)]),
  (0, 1, 3, ![(-3, 3), (-4, 3), (-2, 2)])]

/-- The 18 nodes within two hops, each once, as paths of two steps. -/
def ball : List (ZMod 6 × ZMod 6) := [(1, 5), (2, 0), (3, 1), (4, 2), (5, 3), (0, 4), (0, 0), (1, 1), (2, 2), (3, 3),
  (4, 4), (5, 5), (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

/-- The node at the end of the path. -/
def nd (p : ZMod 6 × ZMod 6) : Node := dirVec p.1 + dirVec p.2

/-- What the entry asks of the node `x`: `0` empty, `1` a contracted fellow, `2` boundary. -/
def code (e : Ent) (x : Node) : ℕ := if x ∈ e.fs then 1 else if x ∈ e.bs then 2 else 0

/-- What a particle reads, as a number. -/
def kd : Cell 1 → ℕ
  | .empty => 0
  | .contracted _ => 1
  | .boundary => 2
  | _ => 3

/-- The entry, turned by `r`, fits the view. -/
def fitsE (v : View 1) (r : ZMod 6) (e : Ent) : Bool :=
  ball.all fun p => kd (v.far (r + p.1) (r + p.2)) == code e (nd p)

/-- Some entry says: expand in direction `a`. -/
def tell (v : View 1) (a : ZMod 6) : Bool := table.any fun e => fitsE v (a - e.d) e

/-- **The rule** (ours): the table is read in all six rotations, so the compass is not used. A particle whose view is not
in the table stays. -/
def twoGaits (v : View 1) : Option (Fin 1) × Silbot.Action :=
  (none, match only (tell v) with
    | none => .stay
    | some a => .expand a)

/-! ## The certificate -/

def onS (q : Stt) (y : Node) : Bool := decide (∃ j, q.sh j = y)

/-- The state allows that the entry reads `n` at `y`. -/
def amc (q : Stt) (y : Node) : ℕ → Bool
  | 0 => !onS q y && !decide (y ∈ q.outs)
  | 1 => onS q y
  | _ => !onS q y && !decide (y ∈ q.ins)

/-- The state allows that the entry `e`, turned by `r`, fits the view of the particle at `sh m`. -/
def am (q : Stt) (m : Fin 3) (r : ZMod 6) (e : Ent) : Bool :=
  ball.all fun p => amc q (q.sh m + R r (nd p)) (code e (nd p))

/-- After the look, `x` is known to be in the region. -/
def kin (q : Stt) (m : Fin 3) (r : ZMod 6) (e : Ent) (x : Node) : Bool :=
  decide (x ∈ q.ins) || onS q x || ball.any fun p => decide (x = q.sh m + R r (nd p)) && !(code e (nd p) == 2)

/-- After the look, `x` is known to be outside. -/
def kout (q : Stt) (m : Fin 3) (r : ZMod 6) (e : Ent) (x : Node) : Bool :=
  decide (x ∈ q.outs) || ball.any fun p => decide (x = q.sh m + R r (nd p)) && (code e (nd p) == 2)

/-- The possible moves in a state. -/
def mvs (q : Stt) : List (Fin 3 × ZMod 6 × Ent) :=
  ([0, 1, 2] : List (Fin 3)).flatMap fun m => dirs.flatMap fun r =>
    (table.filter fun e => am q m r e).map fun e => (m, r, e)

/-- Two looks contradict each other about a node of the boundary. -/
def clash (q : Stt) (a b : Fin 3 × ZMod 6 × Ent) : Bool :=
  ball.any fun x => ball.any fun y => decide (q.sh a.1 + R a.2.1 (nd x) = q.sh b.1 + R b.2.1 (nd y)) &&
    ((code a.2.2 (nd x) == 2) != (code b.2.2 (nd y) == 2))

def okTwo (q : Stt) : Bool := (mvs q).all fun a => (mvs q).all fun b => decide (a.1 = b.1) || clash q a b

def okStep (q : Stt) : Bool := (mvs q).all fun a =>
  onS q (q.sh a.1 + dirVec (a.2.1 + a.2.2.d)) || kout q a.1 a.2.1 a.2.2 (q.sh a.1 + dirVec (a.2.1 + a.2.2.d)) ||
    q.nx.any fun n => match cert[n.1]? with
      | none => false
      | some q' => decide (n.2.2.2 ∈ perms) &&
          decide (∀ j, (if j = a.1 then q.sh a.1 + dirVec (a.2.1 + a.2.2.d) else q.sh j) =
            n.2.2.1 + R n.2.1 (q'.sh (n.2.2.2 j))) &&
          (q'.ins.all fun x => kin q a.1 a.2.1 a.2.2 (n.2.2.1 + R n.2.1 x)) &&
          q'.outs.all fun x => kout q a.1 a.2.1 a.2.2 (n.2.2.1 + R n.2.1 x)

/-! ## Checked paths -/

def seenB (lo hi : ℤ) (b t : Bool) (s : Fin 3 → Node) (y : Node) : ℕ → Bool
  | 0 => decide (lo ≤ y.2 ∧ y.2 ≤ hi ∧ ∀ j, s j ≠ y)
  | 1 => decide (lo ≤ y.2 ∧ y.2 ≤ hi ∧ ∃ j, s j = y)
  | _ => (b && decide (y.2 < lo)) || (t && decide (hi < y.2))

/-- One step of a path in a window with the rows `lo` to `hi`; below it is the boundary if `b`, above it if `t`. -/
def stepB (lo hi : ℤ) (b t : Bool) (s : Fin 3 → Node) (x : Stp) : Bool :=
  match table[x.2.2.1]? with
  | none => false
  | some e => (ball.all fun p => seenB lo hi b t s (s x.1 + R x.2.1 (nd p)) (code e (nd p))) &&
      decide (lo ≤ (s x.1 + dirVec (x.2.1 + e.d)).2 ∧ (s x.1 + dirVec (x.2.1 + e.d)).2 ≤ hi ∧
        ∀ j, s j ≠ s x.1 + dirVec (x.2.1 + e.d)) &&
      decide (∀ j, x.2.2.2 j = if j = x.1 then s x.1 + dirVec (x.2.1 + e.d) else s j)

/-- A path from `s` to `s'`, up to the order of the particles. -/
def pathB (lo hi : ℤ) (b t : Bool) : (Fin 3 → Node) → List Stp → (Fin 3 → Node) → Bool
  | s, [], s' => decide (∃ σ ∈ perms, ∀ i, s i = s' (σ i))
  | s, x :: L, s' => stepB lo hi b t s x && pathB lo hi b t x.2.2.2 L s'

/-- The group on the way up, with its lowest particle in row `p`. -/
def U (p : ℤ) : Fin 3 → Node := ![(-1 - p, p + 1), (-p, p + 1), (1 - p, p)]
/-- The group on the way down, with its lowest particle in row `q`. -/
def V (q : ℤ) : Fin 3 → Node := ![(-1 - q, q), (-1 - q, q + 1), (1 - q, q + 1)]
/-- The group at the upper side `W`. -/
def T (W : ℤ) : Fin 3 → Node := ![(1 - W, W - 1), (2 - W, W), (3 - W, W - 2)]
/-- The group at the lower side. -/
def B : Fin 3 → Node := ![(-2, 0), (-2, 2), (0, 2)]
/-- The start, one period later. -/
def U' : Fin 3 → Node := ![(-4, 3), (-3, 3), (-2, 2)]

/-- **The certificate is correct**: in no state two particles are enabled, and each move leads to a state. -/
theorem cert_ok : ∀ q ∈ cert, okTwo q = true ∧ okStep q = true := by decide +kernel

theorem table_uniq : ∀ e ∈ table, ∀ e' ∈ table, ∀ q : ZMod 6,
    (∀ p ∈ ball, code e' (R (-q) (nd p)) = code e (nd p)) → e.d = q + e'.d := by decide +kernel

theorem init_ok : ∀ d1 d2 : ZMod 6, d2 ≠ d1 → d2 ≠ d1 + 1 → d1 ≠ d2 + 1 → ∃ q ∈ cert, q.ins = [] ∧ q.outs = [] ∧
    ∃ g : ZMod 6, ∃ p ∈ perms, ∀ i, (![dirVec d1, 0, dirVec d2] : Fin 3 → Node) i =
      ((![dirVec d1, 0, dirVec d2] : Fin 3 → Node) 0 - R g (q.sh (p 0))) + R g (q.sh (p i)) := by decide +kernel

theorem up_ok : pathB 1 7 false false (U 3) upL (U 4) = true := by decide +kernel
theorem top_ok : pathB 3 8 false true (U 5) topL (T 8) = true := by decide +kernel
theorem turn_ok : pathB 3 8 false true (T 8) turnL (V 4) = true := by decide +kernel
theorem down_ok : pathB 1 6 false false (V 3) downL (V 2) = true := by decide +kernel
theorem bot_ok : pathB 0 5 true false (V 1) botL B = true := by decide +kernel
theorem back_ok : pathB 0 5 true false B backL U' = true := by decide +kernel

/-! ## `twoGaits` does not use the compass -/

section Look
variable {H : Node → Prop} [DecidablePred H]

theorem kd_free (f : Conf) (u : Node) (o o' : LocalOrientation) (x : Node) :
    kd (rcell H f u o x) = kd (rcell H f u o' x) := by
  unfold rcell pcell
  split_ifs <;> first
    | rfl
    | cases (full f).at x with
      | none => rfl
      | some l => dsimp only; cases ((full f).shape l).tail <;> rfl

theorem glob (k d : ZMod 6) : (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := rfl

theorem twoGaits_free : Free twoGaits := by
  intro H _ f i S K K'
  have hw : ∀ k a, tell (rview H f i ⟨k, false⟩) a = tell (rview H f i ⟨0, false⟩) (k + a) := fun k a => by
    have c := fun x => kd_free (H := H) f ((full f).shape i).head ⟨k, false⟩ ⟨0, false⟩ x
    unfold tell fitsE
    simp only [rview, glob, c, zero_add, add_sub_assoc, add_assoc]
  have key : ∀ k, aim S.head k (twoGaits (rview H f i ⟨k, false⟩)).2 =
      match only (tell (rview H f i ⟨0, false⟩)) with
      | none => .stay
      | some a => .toward (S.head + dirVec a) := fun k => by
    rw [← only_shift (hw k)]
    unfold twoGaits
    cases only (tell (rview H f i ⟨k, false⟩)) with
    | none => rfl
    | some a => simp only [aim, glob, Option.map_some]
  unfold rdec
  rw [key, key]

/-- The entry `e`, turned by `r`, fits what particle `i` reads. -/
def Fits (H : Node → Prop) [DecidablePred H] (c : Cf) (i : Fin 3) (r : ZMod 6) (e : Ent) : Prop :=
  ∀ p ∈ ball, kd (rcell H (emb c) (c i).head ⟨0, false⟩ ((c i).head + R r (nd p))) = code e (nd p)

theorem fits_view (c : Cf) (i : Fin 3) (r : ZMod 6) (e : Ent) :
    fitsE (rview H (emb c) i ⟨0, false⟩) r e = true ↔ Fits H c i r e := by
  have h : ((full (emb c)).shape i).head = (c i).head := rfl
  unfold fitsE Fits
  rw [List.all_eq_true]
  refine forall₂_congr fun p _ => ?_
  rw [beq_iff_eq]
  unfold rview
  simp only [h, glob, zero_add, nd, R_add, R_dir, add_assoc]

/-- If a particle decides to move, an entry fits. -/
theorem dec_fwd {K : Fin 3 → ZMod 6} {c : Cf} {i : Fin 3} {w : Node}
    (h : rdec twoGaits K H (emb c) i (c i) = .toward w) : (c i).tail = none ∧ ∃ e ∈ table, ∃ r, Fits H c i r e ∧
      w = (c i).head + dirVec (r + e.d) ∧ H w := by
  rw [twoGaits_free H (emb c) i (c i) K (fun _ => 0)] at h
  unfold rdec at h
  by_cases ht : (c i).tail = none
  swap
  · rw [ite_eq_right ht] at h; cases h
  refine ⟨ht, ?_⟩
  rw [ite_eq_left ht] at h
  unfold twoGaits at h
  cases ho : only (tell (rview H (emb c) i ⟨0, false⟩)) with
  | none => rw [ho] at h; cases h
  | some a =>
    rw [ho] at h
    obtain ⟨e, he, hf⟩ := List.any_eq_true.1 (only_some.1 ho).1
    simp only [aim, clip, glob, zero_add] at h
    by_cases hH : H ((c i).head + dirVec a)
    · rw [ite_eq_left hH] at h
      cases h
      exact ⟨e, he, a - e.d, (fits_view _ _ _ _).1 hf, by rw [sub_add_cancel], hH⟩
    · rw [ite_eq_right hH] at h; cases h

theorem dec_ne {K : Fin 3 → ZMod 6} {c : Cf} {i : Fin 3} (h : rdec twoGaits K H (emb c) i (c i) ≠ .stay) :
    ∃ e ∈ table, ∃ r, Fits H c i r e := by
  cases hd : rdec twoGaits K H (emb c) i (c i) with
  | stay => exact absurd hd h
  | toward w => obtain ⟨-, e, he, r, hf, -⟩ := dec_fwd hd; exact ⟨e, he, r, hf⟩

/-- What an entry asks of a node, for contracted particles at `s`. -/
def Seen (H : Node → Prop) (s : Fin 3 → Node) (y : Node) : ℕ → Prop
  | 0 => H y ∧ ∀ j, s j ≠ y
  | 1 => H y ∧ ∃ j, s j = y
  | _ => ¬ H y

def FitC (H : Node → Prop) (s : Fin 3 → Node) (i : Fin 3) (r : ZMod 6) (e : Ent) : Prop :=
  ∀ p ∈ ball, Seen H s (s i + R r (nd p)) (code e (nd p))

theorem code_cases (e : Ent) (x : Node) : code e x = 0 ∨ code e x = 1 ∨ code e x = 2 := by
  unfold code; split_ifs <;> simp

theorem nd_ne : ∀ p ∈ ball, ∀ r : ZMod 6, R r (nd p) ≠ 0 := by decide

theorem at_gen (c : Cf) (x : Node) : (full (emb c)).at x =
    if (c 0).head = x then some 0 else if (c 1).head = x then some 1 else if (c 2).head = x then some 2 else none := by
  unfold Config.at
  by_cases h0 : (c 0).head = x <;> by_cases h1 : (c 1).head = x <;> by_cases h2 : (c 2).head = x <;>
    simp [List.find?, full, emb, h0, h1, h2]

theorem at_none {c : Cf} {x : Node} (h : (full (emb c)).at x = none) (j : Fin 3) : (c j).head ≠ x := by
  rw [at_gen] at h
  split_ifs at h with h0 h1 h2
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem at_some {c : Cf} {x : Node} {j : Fin 3} (h : (full (emb c)).at x = some j) : (c j).head = x := by
  rw [at_gen] at h
  split_ifs at h with h0 h1 h2 <;> cases h <;> assumption

/-- An entry reads only the places of the heads: an expanded fellow in sight fits no entry. -/
theorem Fits.con {c : Cf} {s : Fin 3 → Node} (hc : ∀ j, (c j).head = s j) {i : Fin 3} {r : ZMod 6} {e : Ent}
    (h : Fits H c i r e) : FitC H s i r e := by
  intro p hp
  have h1 := h p hp
  rw [hc i] at h1
  have hne : s i + R r (nd p) ≠ s i := fun h => nd_ne p hp r (add_eq_left.1 h)
  generalize s i + R r (nd p) = y at h1 hne ⊢
  unfold rcell pcell at h1
  by_cases hH : H y
  swap
  · rw [ite_eq_left hH] at h1; rw [← h1]; exact hH
  rw [ite_eq_right (not_not.2 hH), ite_eq_right hne] at h1
  cases hat : (full (emb c)).at y with
  | none => rw [hat] at h1; rw [← h1]; exact ⟨hH, fun j => by rw [← hc j]; exact at_none hat j⟩
  | some j =>
    rw [hat] at h1; dsimp only at h1
    cases ht : ((full (emb c)).shape j).tail with
    | none => rw [ht] at h1; rw [← h1]; exact ⟨hH, j, by rw [← hc j]; exact at_some hat⟩
    | some z =>
      rw [ht] at h1
      have h3 : 3 = code e (nd p) := h1
      rcases code_cases e (nd p) with h2 | h2 | h2 <;> omega

theorem FitC.fits {s : Fin 3 → Node} {i : Fin 3} {r : ZMod 6} {e : Ent} (h : FitC H s i r e) : Fits H (con s) i r e := by
  intro p hp
  have h1 := h p hp
  have e0 : (con s i).head = s i := rfl
  rw [e0]
  have hne : s i + R r (nd p) ≠ s i := fun h => nd_ne p hp r (add_eq_left.1 h)
  generalize s i + R r (nd p) = y at h1 hne ⊢
  unfold rcell pcell
  rcases code_cases e (nd p) with h2 | h2 | h2 <;> rw [h2] at h1 ⊢
  · rw [ite_eq_right (not_not.2 h1.1), ite_eq_right hne]
    cases hat : (full (emb (con s))).at y with
    | none => rfl
    | some j => exact absurd (at_some hat) (h1.2 j)
  · rw [ite_eq_right (not_not.2 h1.1), ite_eq_right hne]
    obtain ⟨j, hj⟩ := h1.2
    cases hat : (full (emb (con s))).at y with
    | none => exact absurd hj (at_none hat j)
    | some j => rfl
  · rw [ite_eq_left (show ¬ H y from h1)]; rfl

omit [DecidablePred H] in
theorem Seen.eq {s : Fin 3 → Node} {y : Node} {e e' : Ent} {x x' : Node} (h : Seen H s y (code e x))
    (h' : Seen H s y (code e' x')) : code e' x' = code e x := by
  rcases code_cases e x with a | a | a <;> rcases code_cases e' x' with b | b | b <;> rw [a] at h <;> rw [b] at h' <;>
    rw [a, b]
  · obtain ⟨j, hj⟩ := h'.2; exact absurd hj (h.2 j)
  · exact absurd h.1 h'
  · obtain ⟨j, hj⟩ := h.2; exact absurd hj (h'.2 j)
  · exact absurd h.1 h'
  · exact absurd h'.1 h
  · exact absurd h'.1 h

theorem ball_R : ∀ q : ZMod 6, ∀ p ∈ ball, ∃ p' ∈ ball, nd p' = R q (nd p) := by decide +kernel

omit [DecidablePred H] in
theorem FitC.uniq {s : Fin 3 → Node} {i : Fin 3} {r r' : ZMod 6} {e e' : Ent} (he : e ∈ table) (he' : e' ∈ table)
    (h : FitC H s i r e) (h' : FitC H s i r' e') : r + e.d = r' + e'.d := by
  have := table_uniq e he e' he' (r' - r) fun p hp => by
    obtain ⟨p', hp', e1⟩ := ball_R (-(r' - r)) p hp
    have h2 := h' p' hp'
    rw [e1, R_mul, show r' + -(r' - r) = r by abel] at h2
    exact (h p hp).eq h2
  rw [this]; abel

theorem dec_bwd (K : Fin 3 → ZMod 6) {s : Fin 3 → Node} {i : Fin 3} {r : ZMod 6} {e : Ent} (he : e ∈ table)
    (h : FitC H s i r e) (hH : H (s i + dirVec (r + e.d))) :
    rdec twoGaits K H (emb (con s)) i (con s i) = .toward (s i + dirVec (r + e.d)) := by
  rw [twoGaits_free H (emb (con s)) i (con s i) K (fun _ => 0)]
  have ho : only (tell (rview H (emb (con s)) i ⟨0, false⟩)) = some (r + e.d) := by
    refine only_some.2 ⟨List.any_eq_true.2 ⟨e, he, ?_⟩, fun b hb => ?_⟩
    · rw [add_sub_cancel_right]; exact (fits_view _ _ _ _).2 h.fits
    · obtain ⟨e', he', hf⟩ := List.any_eq_true.1 hb
      have := FitC.uniq he he' h (((fits_view _ _ _ _).1 hf).con fun _ => rfl)
      rw [this, sub_add_cancel]
  unfold rdec twoGaits
  rw [ite_eq_left (show (con s i).tail = none from rfl), ho]
  simp only [aim, clip, glob, zero_add]
  exact ite_eq_left hH

end Look

/-! ## The certificate and the configurations -/

theorem perm_surj : ∀ p ∈ perms, ∀ j, ∃ i, p i = j := by decide
theorem perm_inj : ∀ p ∈ perms, ∀ i j, p i = p j → i = j := by decide
theorem perm_comp : ∀ p ∈ perms, ∀ p' ∈ perms, (fun i => p' (p i)) ∈ perms := by decide +kernel
theorem perm_id : (fun i => i) ∈ perms := by decide

section Cert
variable {H : Node → Prop} {s : Fin 3 → Node} {q : Stt} {D : Node} {g : ZMod 6} {p : Fin 3 → Fin 3}

/-- The configuration and the region belong to the state `q`, turned by `g` and moved by `D`. -/
structure Loc (H : Node → Prop) (s : Fin 3 → Node) (q : Stt) (D : Node) (g : ZMod 6) (p : Fin 3 → Fin 3) : Prop where
  im : ∀ i, s i = D + R g (q.sh (p i))
  pm : p ∈ perms
  ii : ∀ x ∈ q.ins, H (D + R g x)
  oo : ∀ x ∈ q.outs, ¬ H (D + R g x)

theorem Loc.on (h : Loc H s q D g p) (y : Node) : onS q y = true ↔ ∃ j, s j = D + R g y := by
  unfold onS
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := perm_surj p h.pm j
    exact ⟨i, h.im i⟩
  · rintro ⟨j, hj⟩
    rw [h.im j, add_right_inj, R_inj] at hj
    exact ⟨_, hj⟩

theorem Loc.pos (h : Loc H s q D g p) (i : Fin 3) (r : ZMod 6) (z : Node) :
    D + R g (q.sh (p i) + R (r - g) z) = s i + R r z := by
  rw [R_add, R_mul, h.im i, add_sub_cancel, add_assoc]

theorem Loc.am (h : Loc H s q D g p) (hm : ∀ i, H (s i)) {i : Fin 3} {r : ZMod 6} {e : Ent} (hf : FitC H s i r e) :
    am q (p i) (r - g) e = true := by
  unfold OneColourReached.am
  rw [List.all_eq_true]
  intro x hx
  have h1 := hf x hx
  rw [← h.pos] at h1
  generalize q.sh (p i) + R (r - g) (nd x) = y at h1 ⊢
  have no : (¬ ∃ j, s j = D + R g y) → onS q y = false := fun h' => by
    rw [← h.on] at h'; simpa using h'
  rcases code_cases e (nd x) with h2 | h2 | h2 <;> rw [h2] at h1 ⊢
  · have a := no (fun ⟨j, hj⟩ => h1.2 j hj)
    have b : y ∉ q.outs := fun hy => h.oo y hy h1.1
    simp [amc, a, b]
  · exact (h.on y).2 h1.2
  · have a := no (fun ⟨j, hj⟩ => h1 (hj ▸ hm j))
    have b : y ∉ q.ins := fun hy => h1 (h.ii y hy)
    simp [amc, a, b]

theorem mem_mvs {q : Stt} {m : Fin 3} {r : ZMod 6} {e : Ent} (he : e ∈ table) (h : am q m r e = true) :
    (m, r, e) ∈ mvs q := by
  unfold mvs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
  exact ⟨m, by fin_cases m <;> simp, r, OneColourSmallStep.all_dirs r, e, ⟨he, h⟩, rfl⟩

theorem Loc.kin (h : Loc H s q D g p) (hm : ∀ i, H (s i)) {i : Fin 3} {r : ZMod 6} {e : Ent} (hf : FitC H s i r e)
    {x : Node} (hx : kin q (p i) (r - g) e x = true) : H (D + R g x) := by
  unfold OneColourReached.kin at hx
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hx
  rcases hx with (hx | hx) | ⟨z, hz, hx⟩
  · exact h.ii x hx
  · obtain ⟨j, hj⟩ := (h.on x).1 hx
    rw [← hj]; exact hm j
  · rw [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨rfl, h2⟩ := hx
    have h1 := hf z hz
    rw [h.pos]
    rcases code_cases e (nd z) with a | a | a <;> rw [a] at h1 h2
    · exact h1.1
    · exact h1.1
    · exact absurd h2 (by decide)

theorem Loc.kout (h : Loc H s q D g p) {i : Fin 3} {r : ZMod 6} {e : Ent} (hf : FitC H s i r e)
    {x : Node} (hx : kout q (p i) (r - g) e x = true) : ¬ H (D + R g x) := by
  unfold OneColourReached.kout at hx
  rw [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hx
  rcases hx with hx | ⟨z, hz, hx⟩
  · exact h.oo x hx
  · rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
    obtain ⟨rfl, h2⟩ := hx
    have h1 := hf z hz
    rw [h2] at h1
    rw [h.pos]; exact h1

/-- The configuration belongs to a state of the certificate. -/
def InC (H : Node → Prop) (s : Fin 3 → Node) : Prop := ∃ q ∈ cert, ∃ D g p, Loc H s q D g p

/-- In a configuration of the certificate at most one particle is enabled. -/
theorem InC.two (h : InC H s) (hm : ∀ i, H (s i)) {i j : Fin 3} {r r' : ZMod 6} {e e' : Ent} (he : e ∈ table)
    (he' : e' ∈ table) (hf : FitC H s i r e) (hf' : FitC H s j r' e') : i = j := by
  obtain ⟨q, hq, D, g, p, hl⟩ := h
  have h1 := (cert_ok q hq).1
  unfold okTwo at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 _ (mem_mvs he (hl.am hm hf))
  rw [List.all_eq_true] at h2
  have h3 := h2 _ (mem_mvs he' (hl.am hm hf'))
  rw [Bool.or_eq_true, decide_eq_true_eq] at h3
  rcases h3 with h3 | h3
  · exact perm_inj p hl.pm i j h3
  · exfalso
    unfold clash at h3
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨x, hx, y, hy, h4, h5⟩ := h3
    have a := hf x hx
    have b := hf' y hy
    rw [← hl.pos, h4, hl.pos] at a
    rw [a.eq b] at h5
    simp at h5

theorem InC.step (h : InC H s) (hm : ∀ i, H (s i)) {i : Fin 3} {r : ZMod 6} {e : Ent} (he : e ∈ table)
    (hf : FitC H s i r e) (ht : H (s i + dirVec (r + e.d))) (hfree : ∀ j, s j ≠ s i + dirVec (r + e.d)) :
    InC H (Function.update s i (s i + dirVec (r + e.d))) := by
  obtain ⟨q, hq, D, g, p, hl⟩ := h
  have h1 := (cert_ok q hq).2
  unfold okStep at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 _ (mem_mvs he (hl.am hm hf))
  dsimp only at h2
  have ep : D + R g (q.sh (p i) + dirVec (r - g + e.d)) = s i + dirVec (r + e.d) := by
    rw [R_add, R_dir, hl.im i, show g + (r - g + e.d) = r + e.d by abel, add_assoc]
  rw [Bool.or_eq_true, Bool.or_eq_true] at h2
  rcases h2 with (h2 | h2) | h2
  · obtain ⟨j, hj⟩ := (hl.on _).1 h2
    rw [ep] at hj; exact absurd hj (hfree j)
  · have := hl.kout hf h2
    rw [ep] at this; exact absurd ht this
  · rw [List.any_eq_true] at h2
    obtain ⟨n, -, h3⟩ := h2
    cases hc : cert[n.1]? with
    | none => rw [hc] at h3; cases h3
    | some q' =>
      rw [hc] at h3
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
      obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3
      have comp : ∀ x, D + R g n.2.2.1 + R (g + n.2.1) x = D + R g (n.2.2.1 + R n.2.1 x) := fun x => by
        rw [R_add, R_mul, add_assoc]
      refine ⟨q', List.mem_of_getElem? hc, D + R g n.2.2.1, g + n.2.1, fun j => n.2.2.2 (p j), fun j => ?_,
        perm_comp p hl.pm _ h4, fun x hx => ?_, fun x hx => ?_⟩
      · rw [comp, ← h5 (p j)]
        by_cases hj : j = i
        · subst hj; rw [Function.update_self, ite_eq_left rfl, ep]
        · rw [Function.update_of_ne hj, ite_eq_right (fun h => hj (perm_inj p hl.pm _ _ h))]; exact hl.im j
      · rw [comp]; exact hl.kin hm hf (h6 x hx)
      · rw [comp]; exact hl.kout hf (h7 x hx)

end Cert

/-- A connected start that is not a Δ: one particle has the two others as neighbours, and these are not adjacent. -/
theorem start_shape {s : Fin 3 → Node} (hs : Start s) : ∃ v d1 d2, ∃ p ∈ perms, d2 ≠ d1 ∧ d2 ≠ d1 + 1 ∧ d1 ≠ d2 + 1 ∧
    ∀ i, s i = v + (![dirVec d1, 0, dirVec d2] : Fin 3 → Node) (p i) := by
  have nb : ∀ i, ∃ j, j ≠ i ∧ ∃ d, s j = s i + dirVec d := fun i => by
    obtain ⟨w⟩ := hs.connected.preconnected ⟨s i, ⟨i, rfl⟩⟩ ⟨s (i + 1), ⟨i + 1, rfl⟩⟩
    obtain ⟨⟨x, j, rfl⟩, h, -, -⟩ := w.exists_eq_cons_of_ne fun h =>
      (fin_ne i).1 (hs.distinct (congrArg Subtype.val h)).symm
    have h' : lattice.Adj (s i) (s j) := h
    exact ⟨j, fun e => h'.ne (by rw [e]), h'⟩
  choose f hf d hd using nb
  have mid : ∀ f : Fin 3 → Fin 3, (∀ i, f i ≠ i) → ∃ p ∈ perms, ∃ a b c, p a = 0 ∧ p b = 1 ∧ p c = 2 ∧ a ≠ b ∧
      c ≠ b ∧ (f b = a ∨ f a = b) ∧ (f b = c ∨ f c = b) := by decide +kernel
  obtain ⟨p, hp, a, b, c, pa, pb, pc, hab, hcb, h1, h2⟩ := mid f hf
  have opp : ∀ d : ZMod 6, dirVec d + dirVec (d + 3) = 0 := by decide
  have get : ∀ a b, (f b = a ∨ f a = b) → ∃ d, s a = s b + dirVec d := fun a b h => by
    rcases h with h | h
    · exact ⟨d b, by rw [← h]; exact hd b⟩
    · refine ⟨d a + 3, ?_⟩
      have := hd a
      rw [h] at this
      rw [this, add_assoc, opp, add_zero]
  obtain ⟨d1, e1⟩ := get a b h1
  obtain ⟨d2, e2⟩ := get c b h2
  have hac : a ≠ c := by rintro rfl; rw [pa] at pc; cases pc
  have all : ∀ i, i = a ∨ i = b ∨ i = c := fun i => by
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (p i) with h | h | h
    · exact Or.inl (perm_inj p hp _ _ (h.trans pa.symm))
    · exact Or.inr (Or.inl (perm_inj p hp _ _ (h.trans pb.symm)))
    · exact Or.inr (Or.inr (perm_inj p hp _ _ (h.trans pc.symm)))
  have third : ∀ d : ZMod 6, dirVec (d + 1) = dirVec d + dirVec (d + 2) := by decide
  have sy : ∀ {x y}, lattice.Adj x y → lattice.Adj y x := fun h => h.symm
  have delta : lattice.Adj (s a) (s c) → False := fun h => hs.not_delta fun i j hij => by
    have ba : lattice.Adj (s b) (s a) := ⟨d1, e1⟩
    have bc : lattice.Adj (s b) (s c) := ⟨d2, e2⟩
    rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | assumption
        | exact sy ‹_›
  refine ⟨s b, d1, d2, p, hp, ?_, ?_, ?_, fun i => ?_⟩
  · rintro rfl; exact hac (hs.distinct (e1.trans e2.symm))
  · rintro rfl; exact delta ⟨d1 + 2, by rw [e2, third, e1, add_assoc]⟩
  · rintro rfl; exact delta (sy ⟨d2 + 2, by rw [e1, third, e2, add_assoc]⟩)
  · rcases all i with rfl | rfl | rfl
    · rw [pa]; exact e1
    · rw [pb]; exact (add_zero _).symm
    · rw [pc]; exact e2

theorem inC_start {H : Node → Prop} {s : Fin 3 → Node} (hs : Start s) : InC H s := by
  obtain ⟨v, d1, d2, p, hp, h1, h2, h3, h4⟩ := start_shape hs
  obtain ⟨q, hq, a, b, g, p', hp', h5⟩ := init_ok d1 d2 h1 h2 h3
  refine ⟨q, hq, v + ((![dirVec d1, 0, dirVec d2] : Fin 3 → Node) 0 - R g (q.sh (p' 0))), g, fun i => p' (p i), fun i => ?_,
    perm_comp p hp p' hp', by rw [a]; simp, by rw [b]; simp⟩
  rw [h4 i, h5 (p i), add_assoc]

/-! ## At most one particle is enabled along every motion of `twoGaits` -/

section Along
variable {H : Node → Prop} [DecidablePred H] {K : Fin 3 → ZMod 6}

/-- The configurations that are reached: all contracted, or the enabled particle is expanded. -/
def Good (H : Node → Prop) (c : Cf) : Prop := ∃ s, (∀ i, H (s i)) ∧ InC H s ∧ (c = con s ∨
  ∃ i r, ∃ e ∈ table, FitC H s i r e ∧ H (s i + dirVec (r + e.d)) ∧ c = Xp s i (r + e.d))

theorem Good.one {c : Cf} (h : Good H c) {i j : Fin 3} (hi : Pend twoGaits K H c i) (hj : Pend twoGaits K H c j) :
    i = j := by
  obtain ⟨s, hm, hC, rfl | ⟨m, r, e, he, hf, -, rfl⟩⟩ := h
  · have get : ∀ i, Pend twoGaits K H (con s) i → ∃ e ∈ table, ∃ r, FitC H s i r e := fun i hi => by
      rcases hi with hi | hi
      · exact absurd rfl hi
      · obtain ⟨e, he, r, hf⟩ := dec_ne hi
        exact ⟨e, he, r, hf.con fun _ => rfl⟩
    obtain ⟨e, he, r, hf⟩ := get i hi
    obtain ⟨e', he', r', hf'⟩ := get j hj
    exact hC.two hm he he' hf hf'
  · have get : ∀ i, Pend twoGaits K H (Xp s m (r + e.d)) i → i = m := fun i hi => by
      by_contra hne
      rcases hi with hi | hi
      · rw [xp_other s _ hne] at hi; exact hi rfl
      · obtain ⟨e', he', r', hf'⟩ := dec_ne hi
        exact hne (hC.two hm he' he (hf'.con (xp_head s m _)) hf)
    rw [get i hi, get j hj]

theorem Good.turn {c : Cf} (h : Good H c) (i : Fin 3) : Good H (ract twoGaits K H c i) := by
  rcases turn_cases (rule := twoGaits) (K := K) (H := H) c i with e1 | ⟨ht, w, hdec, hw, -, e1⟩ | ⟨w, ht, hfree, e1⟩
  · rw [e1]; exact h
  · obtain ⟨s, hm, hC, rfl | ⟨m, r, e, he, hf, hH, rfl⟩⟩ := id h
    · obtain ⟨-, e, he, r, hf, rfl, -⟩ := dec_fwd hdec
      exact ⟨s, hm, hC, Or.inr ⟨i, r, e, he, hf.con fun _ => rfl, hw, e1⟩⟩
    · have : i = m := h.one (K := K) (Or.inr (by rw [hdec]; simp)) (Or.inl (by rw [xp_tail]; simp))
      subst this
      rw [xp_tail] at ht; cases ht
  · obtain ⟨s, hm, hC, rfl | ⟨m, r, e, he, hf, hH, rfl⟩⟩ := id h
    · cases ht
    · have : i = m := by
        by_contra hne; rw [xp_other s _ hne] at ht; cases ht
      subst this
      rw [xp_tail] at ht
      obtain rfl := Option.some.inj ht
      have hfr : ∀ j, s j ≠ s i + dirVec (r + e.d) := fun j => by rw [← xp_head s i (r + e.d) j]; exact hfree j
      refine ⟨Function.update s i (s i + dirVec (r + e.d)), fun j => ?_, hC.step hm he hf hH hfr, Or.inl ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact hH
        · rw [Function.update_of_ne hj]; exact hm j
      · rw [e1]
        funext j
        by_cases hj : j = i
        · subst hj; simp [con]
        · rw [Function.update_of_ne hj, xp_other s _ hj]; simp [con, Function.update_of_ne hj]

theorem twoGaits_one : OneReached Start twoGaits := by
  intro H _ K s hs _ hm τ n i j
  have h : Good H (tflow twoGaits K H τ (con s) n) := by
    induction n with
    | zero => exact ⟨s, hm, inC_start hs, Or.inl rfl⟩
    | succ n ih => exact ih.turn _
  exact h.one

end Along

/-! ## The order of the turns does not matter -/

section Order
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6} {H : Node → Prop} [DecidablePred H]
  {τ : ℕ → Fin 3} {c0 : Cf}

/-- Every particle has a turn again and again. -/
def FairTurns (τ : ℕ → Fin 3) : Prop := ∀ (i : Fin 3) (t : ℕ), ∃ u ≥ t, τ u = i

theorem tn_fair : FairTurns tn := fun i t => by
  obtain ⟨u, h1, h2, -⟩ := next_turn t i; exact ⟨u, h1, h2⟩

/-- The configuration waits for the turn of the enabled particle. -/
theorem wait (ho : ∀ n i j, Pend rule K H (tflow rule K H τ c0 n) i → Pend rule K H (tflow rule K H τ c0 n) j → i = j)
    (hτ : FairTurns τ) {t : ℕ} {c : Cf} (h : tflow rule K H τ c0 t = c) {i : Fin 3} (hp : Pend rule K H c i) :
    ∃ u ≥ t, tflow rule K H τ c0 (u + 1) = ract rule K H c i := by
  classical
  have hex := hτ i t
  have h1 := Nat.find_spec hex
  have h2 : ∀ v, t ≤ v → v ≤ Nat.find hex → tflow rule K H τ c0 v = c := fun v hv => by
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => h
    | succ v hv ih =>
      intro hu
      have e := ih (by omega)
      rw [tflow, e]
      refine idle_turn fun hq => Nat.find_min hex (m := v) (by omega) ⟨hv, ?_⟩
      have := ho v (τ v) i
      rw [e] at this
      exact this hq hp
  exact ⟨_, h1.1, by rw [tflow, h2 _ h1.1 le_rfl, h1.2]⟩

/-- `s'` comes from `s` by one move of `twoGaits`. -/
def Go (H : Node → Prop) (s s' : Fin 3 → Node) : Prop := ∃ i r, ∃ e ∈ table, FitC H s i r e ∧
  H (s i + dirVec (r + e.d)) ∧ (∀ j, s j ≠ s i + dirVec (r + e.d)) ∧ s' = Function.update s i (s i + dirVec (r + e.d))

theorem ract_go {s : Fin 3 → Node} {i : Fin 3} {d : ZMod 6}
    (h : rdec rule K H (emb (con s)) i (con s i) = .toward (s i + dirVec d)) : ract rule K H (con s) i = Xp s i d := by
  unfold ract mv
  rw [h]
  have : ¬ Edg (emb (con s)) (con s i).head (s i + dirVec d) := by
    rintro ⟨j, h | h⟩ <;> exact Option.some_ne_none _ (congrArg (fun S => S.tail) (Option.some.inj h)).symm
  have h2 : (∃ e, s i + dirVec d = (con s i).head + dirVec e) ∧ ¬ Edg (emb (con s)) (con s i).head (s i + dirVec d) :=
    ⟨⟨d, rfl⟩, this⟩
  show Function.update (con s) i (if _ then _ else _) = _
  rw [ite_eq_left h2]; rfl

theorem ract_xp (s : Fin 3 → Node) (i : Fin 3) (d : ZMod 6) :
    ract rule K H (Xp s i d) i = act rule K (Xp s i d) i := by
  unfold ract act mv; rw [xp_tail]

theorem advance (ho : ∀ n i j, Pend twoGaits K H (tflow twoGaits K H τ c0 n) i →
      Pend twoGaits K H (tflow twoGaits K H τ c0 n) j → i = j) (hτ : FairTurns τ) {s s' : Fin 3 → Node}
    (h : Relation.ReflTransGen (Go H) s s') {t : ℕ} (ht : tflow twoGaits K H τ c0 t = con s) :
    ∃ u ≥ t, tflow twoGaits K H τ c0 u = con s' := by
  induction h with
  | refl => exact ⟨t, le_rfl, ht⟩
  | tail _ h ih =>
    obtain ⟨u, hu, e1⟩ := ih
    obtain ⟨i, r, e, he, hf, hH, hfr, rfl⟩ := h
    have hd := dec_bwd K he hf hH
    obtain ⟨v, hv, e2⟩ := wait ho hτ e1 (i := i) (Or.inr (by rw [hd]; simp))
    rw [ract_go hd] at e2
    obtain ⟨x, hx, e3⟩ := wait ho hτ e2 (i := i) (Or.inl (by rw [xp_tail]; simp))
    rw [ract_xp, act_go hfr] at e3
    exact ⟨x + 1, by omega, e3⟩

end Order

/-! ## Paths -/

theorem Seen.map {H H' : Node → Prop} {s : Fin 3 → Node} {v : Node} {q : ZMod 6} (hH : ∀ x, H' (v + R q x) ↔ H x)
    {y : Node} {n : ℕ} (h : Seen H s y n) : Seen H' (fun i => v + R q (s i)) (v + R q y) n := by
  have inj : ∀ a, v + R q a = v + R q y ↔ a = y := fun a => by rw [add_right_inj, R_inj]
  match n, h with
  | 0, h => exact ⟨(hH _).2 h.1, fun j hj => h.2 j ((inj _).1 hj)⟩
  | 1, h => exact ⟨(hH _).2 h.1, h.2.imp fun j hj => (inj _).2 hj⟩
  | n + 2, h => exact fun h' => h ((hH _).1 h')

theorem Go.map {H H' : Node → Prop} {s s' : Fin 3 → Node} {v : Node} {q : ZMod 6} (hH : ∀ x, H' (v + R q x) ↔ H x)
    (h : Go H s s') : Go H' (fun i => v + R q (s i)) (fun i => v + R q (s' i)) := by
  obtain ⟨i, r, e, he, hf, h1, h2, rfl⟩ := h
  have et : v + R q (s i) + dirVec (q + r + e.d) = v + R q (s i + dirVec (r + e.d)) := by
    rw [R_add, R_dir, add_assoc, add_assoc q]
  refine ⟨i, q + r, e, he, fun p hp => ?_, by rw [et]; exact (hH _).2 h1, fun j => ?_, ?_⟩
  · have := (hf p hp).map hH
    rwa [R_add, R_mul, ← add_assoc] at this
  · rw [et, Ne, add_right_inj, R_inj]; exact h2 j
  · rw [et]
    funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]

theorem Go.perm {H : Node → Prop} {s s' : Fin 3 → Node} {σ : Fin 3 → Fin 3} (hσ : σ ∈ perms) (h : Go H s s') :
    Go H (fun i => s (σ i)) (fun i => s' (σ i)) := by
  obtain ⟨i, r, e, he, hf, h1, h2, rfl⟩ := h
  obtain ⟨i, rfl⟩ := perm_surj σ hσ i
  refine ⟨i, r, e, he, fun p hp => ?_, h1, fun j => h2 (σ j), funext fun j => ?_⟩
  · have := hf p hp
    rcases code_cases e (nd p) with a | a | a <;> rw [a] at this ⊢
    · exact ⟨this.1, fun j => this.2 (σ j)⟩
    · obtain ⟨j, hj⟩ := this.2
      obtain ⟨j, rfl⟩ := perm_surj σ hσ j
      exact ⟨this.1, j, hj⟩
    · exact this
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (perm_inj σ hσ _ _ h)]

/-- `s'` is reached from `s`, up to the order of the particles. -/
def Rch (H : Node → Prop) (s s' : Fin 3 → Node) : Prop :=
  ∃ σ ∈ perms, Relation.ReflTransGen (Go H) s fun i => s' (σ i)

theorem Rch.refl (H : Node → Prop) (s : Fin 3 → Node) : Rch H s s := ⟨_, perm_id, .refl⟩

theorem Rch.trans {H : Node → Prop} {s s' s'' : Fin 3 → Node} (h : Rch H s s') (h' : Rch H s' s'') : Rch H s s'' := by
  obtain ⟨σ, hσ, h1⟩ := h
  obtain ⟨ρ, hρ, h2⟩ := h'
  exact ⟨_, perm_comp σ hσ ρ hρ, h1.trans (h2.lift (fun u i => u (σ i)) fun _ _ h => h.perm hσ)⟩

theorem Rch.map {H H' : Node → Prop} {s s' : Fin 3 → Node} (v : Node) (q : ZMod 6)
    (hH : ∀ x, H' (v + R q x) ↔ H x) (h : Rch H s s') : Rch H' (fun i => v + R q (s i)) (fun i => v + R q (s' i)) := by
  obtain ⟨σ, hσ, h1⟩ := h
  exact ⟨σ, hσ, h1.lift (fun u i => v + R q (u i)) fun _ _ h => h.map hH⟩

/-- What the window shows of the region. -/
structure Win (lo hi : ℤ) (b t : Bool) (H : Node → Prop) : Prop where
  mid : ∀ x : Node, lo ≤ x.2 → x.2 ≤ hi → H x
  low : b = true → ∀ x : Node, x.2 < lo → ¬ H x
  top : t = true → ∀ x : Node, hi < x.2 → ¬ H x

theorem stepB_sound {lo hi : ℤ} {b t : Bool} {H : Node → Prop} (hw : Win lo hi b t H) {s : Fin 3 → Node} {x : Stp}
    (h : stepB lo hi b t s x = true) : Go H s x.2.2.2 := by
  unfold stepB at h
  cases he : table[x.2.2.1]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    refine ⟨x.1, x.2.1, e, List.mem_of_getElem? he, fun p hp => ?_, hw.mid _ h2 h3, h4, funext fun j => ?_⟩
    · have := h1 p hp
      rcases code_cases e (nd p) with a | a | a <;> rw [a] at this ⊢
      · obtain ⟨a, b, c⟩ := of_decide_eq_true this
        exact ⟨hw.mid _ a b, c⟩
      · obtain ⟨a, b, c⟩ := of_decide_eq_true this
        exact ⟨hw.mid _ a b, c⟩
      · change (b && decide (_ < lo) || t && decide (hi < _)) = true at this
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
        rcases this with ⟨a, b⟩ | ⟨a, b⟩
        · exact hw.low a _ b
        · exact hw.top a _ b
    · rw [h5 j]
      by_cases hj : j = x.1
      · rw [ite_eq_left hj, hj, Function.update_self]
      · rw [ite_eq_right hj, Function.update_of_ne hj]

theorem pathB_sound {lo hi : ℤ} {b t : Bool} {H : Node → Prop} (hw : Win lo hi b t H) {s' : Fin 3 → Node} :
    ∀ (L : List Stp) (s : Fin 3 → Node), pathB lo hi b t s L s' = true → Rch H s s'
  | [], s, h => by
    obtain ⟨σ, hσ, h1⟩ := of_decide_eq_true h
    exact ⟨σ, hσ, by rw [show s = fun i => s' (σ i) from funext h1]⟩
  | x :: L, s, h => by
    unfold pathB at h
    rw [Bool.and_eq_true] at h
    obtain ⟨σ, hσ, h1⟩ := pathB_sound hw L _ h.2
    exact ⟨σ, hσ, .head (stepB_sound hw h.1) h1⟩

/-- The strip with the rows `0` to `W`. -/
def Z (W : ℤ) (x : Node) : Prop := 0 ≤ x.2 ∧ x.2 ≤ W

section Period
variable {W : ℤ}

/-- A checked path, moved by `v`. -/
theorem move {lo hi : ℤ} {b t : Bool} {s s' u u' : Fin 3 → Node} {L : List Stp} (h : pathB lo hi b t s L s' = true)
    (v : Node) (h1 : 0 ≤ lo + v.2) (h2 : hi + v.2 ≤ W) (h3 : b = true → lo + v.2 = 0) (h4 : t = true → hi + v.2 = W)
    (hu : ∀ i, u i = v + s i) (hu' : ∀ i, u' i = v + s' i) : Rch (Z W) u u' := by
  have hw : Win lo hi b t (fun x => Z W (v + R 0 x)) := by
    refine ⟨fun x a b => ?_, fun hb x a => ?_, fun ht x a => ?_⟩ <;> simp only [Z, R_zero, Prod.snd_add]
    · omega
    · have := h3 hb; omega
    · have := h4 ht; omega
  have := (pathB_sound hw L s h).map (H' := Z W) v 0 fun x => Iff.rfl
  simp only [R_zero] at this
  rwa [show u = fun i => v + s i from funext hu, show u' = fun i => v + s' i from funext hu']

theorem go_up {p : ℤ} (h1 : 2 ≤ p) (h2 : p + 4 ≤ W) : Rch (Z W) (U p) (U (p + 1)) := by
  refine move up_ok (3 - p, p - 3) (by simp only []; omega) (by simp only []; omega) (by simp) (by simp) ?_ ?_ <;>
    intro i <;> fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [U] <;> ring

theorem go_down {q : ℤ} (h1 : 2 ≤ q) (h2 : q + 4 ≤ W) : Rch (Z W) (V q) (V (q - 1)) := by
  refine move down_ok (3 - q, q - 3) (by simp only []; omega) (by simp only []; omega) (by simp) (by simp) ?_ ?_ <;>
    intro i <;> fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [V] <;> ring

theorem go_top (hW : 5 ≤ W) : Rch (Z W) (U (W - 3)) (T W) := by
  refine move top_ok (8 - W, W - 8) (by simp only []; omega) (by simp only []; omega) (by simp) (fun _ => by simp only []; omega)
    ?_ ?_ <;>
    intro i <;> fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [U, T] <;> ring

theorem go_turn (hW : 5 ≤ W) : Rch (Z W) (T W) (V (W - 4)) := by
  refine move turn_ok (8 - W, W - 8) (by simp only []; omega) (by simp only []; omega) (by simp) (fun _ => by simp only []; omega)
    ?_ ?_ <;>
    intro i <;> fin_cases i <;> refine Prod.ext ?_ ?_ <;> simp [V, T] <;> ring

theorem go_bot (hW : 5 ≤ W) : Rch (Z W) (V 1) B :=
  move bot_ok 0 (by decide) (by simpa using hW) (fun _ => by decide) (by simp) (fun _ => (zero_add _).symm)
    fun _ => (zero_add _).symm

theorem go_back (hW : 5 ≤ W) : Rch (Z W) B U' :=
  move back_ok 0 (by decide) (by simpa using hW) (fun _ => by decide) (by simp) (fun _ => (zero_add _).symm)
    fun _ => (zero_add _).symm

theorem up_all {p : ℤ} (h1 : 2 ≤ p) : p + 3 ≤ W → Rch (Z W) (U 2) (U p) := by
  induction p, h1 using Int.leInduction with
  | base => exact fun _ => .refl _ _
  | succ p hp ih => exact fun h => (ih (by omega)).trans (go_up hp (by omega))

theorem down_all (n : ℕ) : (n : ℤ) + 5 ≤ W → Rch (Z W) (V (W - 4)) (V (W - 4 - n)) := by
  induction n with
  | zero => intro _; simpa using Rch.refl _ _
  | succ n ih =>
    intro h
    push_cast at h ⊢
    have := (ih (by omega)).trans (go_down (q := W - 4 - n) (by omega) (by omega))
    rwa [show W - 4 - (n : ℤ) - 1 = W - 4 - (n + 1) by ring] at this

theorem to_top (hW : 5 ≤ W) : Rch (Z W) (U 2) (T W) := (up_all (p := W - 3) (by omega) (by omega)).trans (go_top hW)

theorem to_low (hW : 5 ≤ W) : Rch (Z W) (U 2) (V 1) := by
  have := down_all (W := W) (W - 5).toNat (by omega)
  rw [show W - 4 - ((W - 5).toNat : ℤ) = 1 by omega] at this
  exact ((to_top hW).trans (go_turn hW)).trans this

/-- `n` periods later the group is `n` nodes further on. -/
theorem later (hW : 5 ≤ W) {s : Fin 3 → Node} (h : Rch (Z W) (U 2) s) (n : ℕ) :
    Rch (Z W) (U 2) fun i => (-(n : ℤ), 0) + s i := by
  induction n with
  | zero => rwa [show (fun i => ((-((0 : ℕ) : ℤ), 0) : Node) + s i) = s by funext i; simp]
  | succ n ih =>
    have h1 := ((to_low hW).trans (go_bot hW)).trans (go_back hW)
    have h2 := ih.map (H' := Z W) (-1, 0) 0 fun x => by simp only [Z, R_zero, Prod.snd_add, zero_add]
    simp only [R_zero] at h2
    rw [show (fun i => ((-1, 0) : Node) + U 2 i) = U' by funext i; fin_cases i <;> rfl] at h2
    have h3 := h1.trans h2
    rwa [show (fun i => ((-((n + 1 : ℕ) : ℤ), 0) : Node) + s i) = fun i => (-1, 0) + ((-(n : ℤ), 0) + s i) by
      funext i; rw [← add_assoc]; congr 1; refine Prod.ext ?_ ?_ <;> simp]

/-- **Every node ahead is entered.** -/
theorem cover (hW : 5 ≤ W) {x : Node} (hx : Z W x) (h : x.1 ≤ -W) : ∃ s, Rch (Z W) (U 2) s ∧ ∃ i, s i = x := by
  have fin : ∀ {s : Fin 3 → Node} (i : Fin 3), Rch (Z W) (U 2) s → (s i).2 = x.2 → x.1 ≤ (s i).1 →
      ∃ s, Rch (Z W) (U 2) s ∧ ∃ i, s i = x := fun {s} i h1 h2 h3 =>
    ⟨_, later hW h1 ((s i).1 - x.1).toNat, i, Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)⟩
  obtain ⟨h0, h1⟩ := hx
  rcases (by omega : x.2 = 0 ∨ x.2 = 1 ∨ x.2 = 2 ∨ (3 ≤ x.2 ∧ x.2 ≤ W - 2) ∨ x.2 = W - 1 ∨ x.2 = W) with
    e | e | e | e | e | e
  · exact fin 0 ((to_low hW).trans (go_bot hW)) (by rw [e]; rfl) (by show x.1 ≤ -2; omega)
  · exact fin 0 (to_low hW) (by rw [e]; rfl) (by show x.1 ≤ -1 - 1; omega)
  · exact fin 2 (.refl _ _) (by rw [e]; rfl) (by show x.1 ≤ 1 - 2; omega)
  · exact fin 1 (up_all (p := x.2 - 1) (by omega) (by omega)) (by show x.2 - 1 + 1 = _; omega)
      (by show x.1 ≤ -(x.2 - 1); omega)
  · exact fin 0 (to_top hW) (by rw [e]; rfl) (by show x.1 ≤ 1 - W; omega)
  · exact fin 1 (to_top hW) (by rw [e]; rfl) (by show x.1 ≤ 2 - W; omega)

end Period

/-- The heights of a turned node. -/
theorem hgt_R (q : ZMod 6) (x : Node) : hgt (2 + q) (R q x) = x.2 ∧ hgt (3 + q) (R q x) = -x.1 := by
  have key : ∀ q : ZMod 6, (dirVec q = (1, 0) ∧ dirVec (q + 1) = (0, 1) ∧ sd (2 + q) = (0, 1) ∧ sd (3 + q) = (-1, 0)) ∨
      (dirVec q = (0, 1) ∧ dirVec (q + 1) = (-1, 1) ∧ sd (2 + q) = (-1, 0) ∧ sd (3 + q) = (-1, -1)) ∨
      (dirVec q = (-1, 1) ∧ dirVec (q + 1) = (-1, 0) ∧ sd (2 + q) = (-1, -1) ∧ sd (3 + q) = (0, -1)) ∨
      (dirVec q = (-1, 0) ∧ dirVec (q + 1) = (0, -1) ∧ sd (2 + q) = (0, -1) ∧ sd (3 + q) = (1, 0)) ∨
      (dirVec q = (0, -1) ∧ dirVec (q + 1) = (1, -1) ∧ sd (2 + q) = (1, 0) ∧ sd (3 + q) = (1, 1)) ∨
      (dirVec q = (1, -1) ∧ dirVec (q + 1) = (1, 0) ∧ sd (2 + q) = (1, 1) ∧ sd (3 + q) = (0, 1)) := by decide
  rcases key q with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
    simp only [hgt, ht, R, a, b, c, d] <;> constructor <;> ring

/-! ## The straight start -/

section Straight
variable {rule : View 1 → Option (Fin 1) × Silbot.Action}

theorem g_sym (a b : Node) : G rule a b = G rule b a := by
  have : vue a b 0 = vue b a 0 := by simp only [vue, cel, or_comm]
  unfold G; rw [this]

theorem g_half (hf : Free rule) (a b : Node) : G rule (-a) (-b) = (G rule a b).map (3 + ·) := by
  have : vue (R 3 a) (R 3 b) 3 = vue a b 0 := by simp only [vue, ← R_dir, ← R_add, cel_R, zero_add]
  rw [← R_three, ← R_three, ← out_free hf (R 3 a) (R 3 b) 3, this, G]
  cases (rule (vue a b 0)).2 <;> simp [out0]

/-- The straight line with its middle at `a`. -/
def line (a : Node) (d : ZMod 6) : Fin 3 → Node := ![a - dirVec d, a, a + dirVec d]

theorem line_inj (a : Node) (d : ZMod 6) : Function.Injective (line a d) := by
  have h : ∀ d : ZMod 6, dirVec d ≠ 0 ∧ dirVec d + dirVec d ≠ 0 := by decide
  obtain ⟨h1, h2⟩ := h d
  have e1 : a - dirVec d ≠ a := fun h => h1 (sub_eq_self.1 h)
  have e2 : a + dirVec d ≠ a := fun h => h1 (add_eq_left.1 h)
  have e3 : a - dirVec d ≠ a + dirVec d := fun h => h2 (by
    have := congrArg (fun z => z - (a - dirVec d)) h; simp only [sub_self] at this
    rw [this]; abel)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [line, eq_comm]

/-- In the plane, nobody decides to move on a straight line. -/
theorem line_rest (hf : Free rule) (ho : ∀ i j, Pend rule (fun _ => 0) Un (con (line a d)) i →
    Pend rule (fun _ => 0) Un (con (line a d)) j → i = j) (K : Fin 3 → ZMod 6) (i : Fin 3) :
    rdec rule K Un (emb (con (line a d))) i (con (line a d) i) = .stay := by
  have dec : ∀ K : Fin 3 → ZMod 6, ∀ {i j l : Fin 3}, i ≠ j ∧ i ≠ l ∧ j ≠ l → ∀ x y, line a d j - line a d i = x →
      line a d l - line a d i = y → rdec rule K Un (emb (con (line a d))) i (con (line a d) i) =
        match G rule x y with
        | none => .stay
        | some e => .toward (line a d i + dirVec e) := by
    rintro K i j l h x y rfl rfl; exact dec_con hf K _ h
  have d0 := fun K => dec K (i := 0) (j := 1) (l := 2) (by decide) (dirVec d) (dirVec d + dirVec d)
    (by show a - (a - dirVec d) = _; abel) (by show a + dirVec d - (a - dirVec d) = _; abel)
  have d1 := fun K => dec K (i := 1) (j := 2) (l := 0) (by decide) (dirVec d) (-dirVec d)
    (by show a + dirVec d - a = _; abel) (by show a - dirVec d - a = _; abel)
  have d2 := fun K => dec K (i := 2) (j := 1) (l := 0) (by decide) (-dirVec d) (-(dirVec d + dirVec d))
    (by show a - (a + dirVec d) = _; abel) (by show a - dirVec d - (a + dirVec d) = _; abel)
  have mid : G rule (dirVec d) (-dirVec d) = none := by
    have h1 := g_half hf (dirVec d) (-dirVec d)
    rw [neg_neg, g_sym] at h1
    cases h : G rule (dirVec d) (-dirVec d) with
    | none => rfl
    | some e =>
      rw [h] at h1
      exact absurd (Option.some.inj h1) ((by decide : ∀ e : ZMod 6, e ≠ 3 + e) e)
  have h2 := g_half hf (dirVec d) (dirVec d + dirVec d)
  have fin : G rule (dirVec d) (dirVec d + dirVec d) = none := by
    cases h : G rule (dirVec d) (dirVec d + dirVec d) with
    | none => rfl
    | some e =>
      rw [h] at h2
      refine absurd (ho 0 2 (Or.inr ?_) (Or.inr ?_)) (by decide)
      · rw [d0, h]; simp
      · rw [d2, h2]; simp
  rw [fin] at h2
  fin_cases i
  · exact (d0 K).trans (by rw [fin])
  · exact (d1 K).trans (by rw [mid])
  · exact (d2 K).trans (by rw [h2]; rfl)

/-- Away from the boundary the straight line rests for ever. -/
theorem line_flow (hf : Free rule) {A : (Fin 3 → Node) → Prop} (ho : OneReached A rule) (hA : A (line a d))
    {H : Node → Prop} [DecidablePred H] (hH : ∀ y, Hex 3 y → H (a + y)) (K : Fin 3 → ZMod 6) (τ : ℕ → Fin 3) (n : ℕ) :
    tflow rule K H τ (con (line a d)) n = con (line a d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tflow, ih]
    refine idle_turn ?_
    rintro (h | h)
    · exact h rfl
    · refine h ?_
      generalize τ n = i
      have hd : ∃ v, Hex 1 v ∧ (con (line a d) i).head = a + v := by
        have := hex_dir d
        fin_cases i
        · exact ⟨-dirVec d, by simp only [Hex, Prod.fst_neg, Prod.snd_neg] at *; omega, sub_eq_add_neg _ _⟩
        · exact ⟨0, by decide, (add_zero _).symm⟩
        · exact ⟨dirVec d, this, rfl⟩
      obtain ⟨v, hv, e⟩ := hd
      have deep : Deep H (con (line a d) i).head := by
        rw [e]
        refine fun d1 => ⟨?_, fun d2 => ?_⟩
        · rw [add_assoc]; exact hH _ (by have := hex_plus hv (hex_dir d1); simp only [Hex] at *; omega)
        · rw [add_assoc, add_assoc]; exact hH _ (hex_plus (m := 1) (n := 2) hv (hex_plus (hex_dir d1) (hex_dir d2)))
      rw [rdec_deep rfl deep, ← rdec_deep (H := Un) rfl fun _ => ⟨trivial, fun _ => trivial⟩]
      exact line_rest hf (fun i j => ho Un (fun _ => 0) _ hA (line_inj a d) (fun _ => trivial) (fun _ => 0) 0 i j) K i

end Straight

end OneColourReached

/-! ## The theorems -/

open OneColourReached OneColourPhased OneColourSchedules OneColourProximity Fresh in
/-- **The class contains the class of #7455 and #7465**: if at most one particle is enabled in every configuration, then
in every configuration that is reached, from any named set of starts. -/
theorem oneColourReached_of_oneEnabled (rule : View 1 → Option (Fin 1) × Silbot.Action) (ho : OneEnabled rule)
    (A : (Fin 3 → Node) → Prop) : OneReached A rule := by
  intro H _ K s _ hi hm τ n i j
  have h : Fit H (tflow rule K H τ (con s) n) := by
    induction n with
    | zero => exact ⟨hi, hm, fun _ _ h => (Option.some_ne_none _ h.symm).elim,
        fun _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ _ h => absurd rfl h⟩
    | succ n ih => exact ih.turn ho _
  exact h.one ho

open OneColourReached OneColourPhased OneColourSchedules OneColourProximity Fresh in
/-- **From atomic turns to all runs, for the wider class.** At most one particle is enabled in the configurations reached
from the starts in `A`, and the start of the instance is in `A`. In every run with common chirality, where a look and its
move are separate events, the configuration at each time at which all three particles are alive is one of `tflow` for some
order of the turns. `Phased` and `Silbot.Fair` are not needed. The rule may use the compass. -/
theorem oneColourReached_run (rule : View 1 → Option (Fin 1) × Silbot.Action) {A : (Fin 3 → Node) → Prop}
    (ho : OneReached A rule) (out : View 1 → Finset (List (ZMod 6))) (w : World) (hA : A w.start)
    (hi : Function.Injective w.start) (hm : ∀ i, w.area.Has (w.start i)) (r : Silbot.Run (Fin 3))
    (hr : CommonChirality r.orient) (t : ℕ) (ha : ∀ i, (states (alg rule out) w r t).cfg.alive i = true) :
    ∃ (τ : ℕ → Fin 3) (n : ℕ), n ≤ t ∧ (states (alg rule out) w r t).cfg.shape =
      tflow rule (fun i => (r.orient i).rot) w.area.Has τ (con w.start) n := by
  rcases atomic_run_at (out := out) (fun τ n _ => ho w.area.Has _ w.start hA hi hm τ n) hi hm hr t with
    ⟨τ, n, p, hn, h, -⟩ | ⟨⟨i, h⟩, -⟩
  · exact ⟨τ, n, hn, funext fun i => h.2.1 i _ rfl⟩
  · rw [ha i] at h; cases h

open OneColourReached OneColourPhased OneColourSchedules OneColourProximity Fresh in
/-- **No order of the turns and no choice of the rotations breaks a motion of this class.** The rule does not use the
compass and is in the class. Then what is reached for some rotations and some order of the turns is reached for all
rotations and for every order in which each particle has a turn again and again. -/
theorem oneColourReached_order (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    {A : (Fin 3 → Node) → Prop} (ho : OneReached A rule) (H : Node → Prop) [DecidablePred H] {s : Fin 3 → Node}
    (hA : A s) (hi : Function.Injective s) (hm : ∀ i, H (s i)) (K K' : Fin 3 → ZMod 6) (τ τ' : ℕ → Fin 3)
    (hτ : FairTurns τ) (n : ℕ) : ∃ u, tflow rule K H τ (con s) u = tflow rule K' H τ' (con s) n := by
  have hK : ∀ n, tflow rule K' H τ' (con s) n = tflow rule K H τ' (con s) n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [tflow, tflow, ih, OneColourSide.ract, OneColourSide.ract, hf H _ _ _ K' K]
  rw [hK]
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hp : Pend rule K H (tflow rule K H τ' (con s) n) (τ' n)
    · obtain ⟨v, -, hv⟩ := wait (ho H K s hA hi hm τ) hτ hu hp
      exact ⟨v + 1, hv⟩
    · exact ⟨u, by rw [hu, tflow, idle_turn hp]⟩

open OneColourReached OneColourPhased OneColourSchedules OneColourReturn OneColourProximity OneColourSide OneColourNear
  Fresh in
/-- **A rule of the class sweeps the strips of every width from 5 on and enters every node beyond the start line**: without compass,
with at most one enabled particle in every configuration reached from an admitted start in any region. All three directions
of a strip, all rotations, every order in which each particle has a turn again and again. So
`oneColourSchedules_strip` is false for the wider class. -/
theorem oneColourReached_sweeps : Free twoGaits ∧ OneReached Start twoGaits ∧ ∀ (j : ZMod 6) (W : ℤ), 5 ≤ W →
    ∃ k, Skew j k ∧ ∃ s, Start s ∧ (∀ i, Strip j W (s i)) ∧ ∀ (K : Fin 3 → ZMod 6) (τ : ℕ → Fin 3), FairTurns τ →
      ∀ x, Strip j W x → W ≤ hgt k x → ∃ t i, (tflow twoGaits K (Strip j W) τ (con s) t i).head = x := by
  refine ⟨twoGaits_free, twoGaits_one, fun j W hW => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, j = 2 + q := ⟨j - 2, by abel⟩
  have hgtv : ∀ z : Node, hgt (2 + q) (R q (0, -W) + R q z) = z.2 - W ∧ hgt (3 + q) (R q (0, -W) + R q z) = -z.1 := by
    intro z
    rw [← R_add]
    obtain ⟨a, b⟩ := hgt_R q ((0, -W) + z)
    rw [a, b]
    constructor <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  have hH : ∀ z, Strip (2 + q) W (R q (0, -W) + R q z) ↔ Z W z := fun z => by
    unfold Strip Z; rw [(hgtv z).1]; omega
  have hs : Start fun i => R q (0, -W) + R q (U 2 i) := by
    have e0 : U 2 0 = U 2 1 + dirVec 3 := by decide
    have e2 : U 2 2 = U 2 1 + dirVec 5 := by decide
    refine OneColourSmallStep.start_path (a := 0) (b := 1) (c := 2) (by decide) ⟨q + 3, ?_⟩ ⟨q + 5, ?_⟩ (fun d h => ?_)
      (fun h => ?_) (by decide)
    · rw [e0, R_add, R_dir, add_assoc]
    · rw [e2, R_add, R_dir, add_assoc]
    · rw [add_assoc, add_right_inj, show d = q + (d - q) by abel, ← R_dir, ← R_add, R_inj] at h
      exact (by decide : ∀ d : ZMod 6, U 2 2 ≠ U 2 0 + dirVec d) _ h
    · rw [add_right_inj, R_inj] at h
      exact absurd h (by decide)
  have hm : ∀ i, Strip (2 + q) W (R q (0, -W) + R q (U 2 i)) := fun i => (hH _).2 (by
    unfold Z; fin_cases i <;> simp [U] <;> omega)
  refine ⟨3 + q, (by unfold Skew; decide : ∀ q : ZMod 6, Skew (2 + q) (3 + q)) q, _, hs, hm, fun K τ hτ x hx hk => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, x = R q (0, -W) + R q z := ⟨R (-q) x - (0, -W), by
    rw [← R_add, add_sub_cancel, R_mul, add_neg_cancel, R_zero]⟩
  rw [(hgtv z).2] at hk
  obtain ⟨s, ⟨σ, hσ, h1⟩, i, hi⟩ := cover hW ((hH z).1 hx) (by omega)
  obtain ⟨i, rfl⟩ := perm_surj σ hσ i
  have h2 := h1.lift (fun u i => R q (0, -W) + R q (u i)) fun _ _ h => h.map hH
  obtain ⟨t, -, ht⟩ := advance (fun n => twoGaits_one (Strip (2 + q) W) K _ hs hs.distinct hm τ n) hτ h2 (t := 0) rfl
  exact ⟨t, i, by rw [ht]; show R q (0, -W) + R q (s (σ i)) = _; rw [hi]⟩

open OneColourReached OneColourPhased OneColourSchedules OneColourReturn OneColourMotions OneColourProximity
  OneColourSide OneColourNear Fresh in
/-- **The class is strictly larger**: `twoGaits` is in it, and there is a configuration in which two of its particles are
enabled. It is not reached. -/
theorem oneColourReached_larger : Free twoGaits ∧ OneReached Start twoGaits ∧ ¬ OneEnabled twoGaits := by
  refine ⟨twoGaits_free, twoGaits_one, fun ho => ?_⟩
  obtain ⟨-, -, h⟩ := oneColourReached_sweeps
  obtain ⟨k, hk, s, hs, hm, h1⟩ := h 2 38 (by decide)
  obtain ⟨x, h2, h3, h4⟩ := oneColourSchedules_strip twoGaits twoGaits_free ho hk le_rfl hs.distinct hm 38
  obtain ⟨t, i, hx⟩ := h1 (fun _ => 0) tn tn_fair x h2 h3
  exact h4 _ _ _ _ hx

open OneColourReached OneColourPhased OneColourSchedules OneColourReturn OneColourMotions OneColourProximity
  OneColourSide OneColourNear Fresh in
/-- **`oneColourSchedules_never_enters` is false for the wider class**, with any number `m` in the place of 19 and 16: there
are a region, an admitted start and a node `x` with `m` hops to the boundary and more than `m` hops to the start, and
`twoGaits` enters `x`, for all rotations and every order in which each particle has a turn again and again. -/
theorem oneColourReached_enters (m : ℤ) (hm : 0 ≤ m) : ∃ (W : ℤ) (s : Fin 3 → Node) (x : Node), Start s ∧
    (∀ i, Strip 2 W (s i)) ∧ (∀ y, OneColourFixed.Hex m y → Strip 2 W (x + y)) ∧
    (∀ i, ¬ OneColourFixed.Hex m (s i - x)) ∧ ∀ (K : Fin 3 → ZMod 6) (τ : ℕ → Fin 3), FairTurns τ →
      ∃ t i, (tflow twoGaits K (Strip 2 W) τ (con s) t i).head = x := by
  obtain ⟨k, hk, s, hs, hin, h1⟩ := oneColourReached_sweeps.2.2 2 (2 * m + 5) (by omega)
  obtain ⟨x, h2, h3⟩ := node hk (-m) (max (2 * m + 5) (max (hgt k (s 0)) (max (hgt k (s 1)) (hgt k (s 2))) + m + 1))
  refine ⟨2 * m + 5, s, x, hs, hin, fun y hy => ?_, fun i hi => ?_, fun K τ hτ =>
    h1 K τ hτ x ⟨by omega, by omega⟩ (by omega)⟩
  · have := hgt_hex hy 2
    unfold Strip
    rw [hgt_plus]; omega
  · have h4 := (hgt_hex hi k).1
    have h5 : hgt k (s i) = hgt k (s i - x) + hgt k x := by rw [← hgt_plus, sub_add_cancel]
    have h6 : hgt k (s i) ≤ max (hgt k (s 0)) (max (hgt k (s 1)) (hgt k (s 2))) := by
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    omega

open OneColourReached OneColourPhased OneColourSchedules OneColourProximity Fresh in
/-- **From the straight start no rule of the class is ever solved.** The rule does not use the compass and is in the class
for a set `A` of starts that contains the straight line with middle `a`. All nodes within three hops of `a` are in the area
and the black hole is more than two hops from `a`. Then no time of any run with common chirality meets the proximity goal:
nobody ever moves. -/
theorem oneColourReached_never_solved (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    {A : (Fin 3 → Node) → Prop} (ho : OneReached A rule) (out : View 1 → Finset (List (ZMod 6))) (w : World) (a : Node)
    (d : ZMod 6) (hs : w.start = line a d) (hA : A w.start) (hx : ∀ y, OneColourFixed.Hex 3 y → w.area.Has (a + y))
    (hfar : ¬ OneColourFixed.Hex 2 (w.hole - a)) (r : Silbot.Run (Fin 3)) (hr : CommonChirality r.orient) (t : ℕ) :
    ¬ SolvedFrom .proximity (alg rule out) w r t := by
  have hex1 : ∀ i, ∃ v, OneColourFixed.Hex 1 v ∧ w.start i = a + v := fun i => by
    rw [hs]
    have := hex_dir d
    fin_cases i
    · exact ⟨-dirVec d, by simp only [OneColourFixed.Hex, Prod.fst_neg, Prod.snd_neg] at *; omega, sub_eq_add_neg _ _⟩
    · exact ⟨0, by decide, (add_zero _).symm⟩
    · exact ⟨dirVec d, this, rfl⟩
  have hi : Function.Injective w.start := by rw [hs]; exact line_inj a d
  have hm : ∀ i, w.area.Has (w.start i) := fun i => by
    obtain ⟨v, hv, e⟩ := hex1 i
    rw [e]; exact hx v (by simp only [OneColourFixed.Hex] at *; omega)
  have rest : ∀ K τ n, tflow rule K w.area.Has τ (con w.start) n = con w.start := fun K τ n => by
    rw [hs] at hA ⊢; exact line_flow hf ho hA hx K τ n
  have run := atomic_run_at (out := out) (fun τ n _ => ho w.area.Has _ w.start hA hi hm τ n) hi hm hr t
  rintro ⟨-, -, hg⟩
  have h1 : (states (alg rule out) w r t).cfg.alive 1 = true ∧
      ((states (alg rule out) w r t).cfg.shape 1).head = a := by
    rcases run with ⟨τ, n, p, -, h, -⟩ | ⟨-, τ, n, i, h⟩
    · rw [rest] at h
      exact ⟨h.1 1, by rw [h.2.1 1 _ rfl, hs]; rfl⟩
    · rw [rest] at h
      obtain ⟨v, hv, e⟩ := hex1 i
      refine absurd ?_ hfar
      have h' : w.start i = w.hole := h
      rw [← h', e, add_sub_cancel_left]
      simp only [OneColourFixed.Hex] at *; omega
  have h2 := hg 1 h1.1
  obtain ⟨-, e, h | ⟨f, h⟩⟩ := (h2.2 _ h2.1).1
  · refine hfar ?_
    have := hex_dir e
    rw [h, h1.2]; simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
  · refine hfar ?_
    have := hex_dir e
    have := hex_dir f
    rw [h, h1.2]; simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega

end MobilityMatters.Survey.BlackHoleSearchAmoebots
