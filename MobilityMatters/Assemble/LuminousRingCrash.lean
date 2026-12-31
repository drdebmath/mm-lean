module

public import MobilityMatters.Assemble.LuminousRing

@[expose] public section

/-!
# The crash-tolerant luminous ring variant on the paper's model (12 Nov 2026)

The variant `ring-fsync-perpetual-crash` of `exploration-luminous` ([Ooshita2024Crash]) was
assembled on the graph-robots model, which tells a robot `n` and writes its view in a frame of
the ring graph (`Assemble/LuminousRing.lean`, docstring).  This assembler puts it on the
paper's model ([Ooshita2022Ring], `Papers/Ooshita2022Ring.lean`, which [Ooshita2024Crash] §2
extends with crashes):

* an instance is a ring `C_n`, `n ≥ 3`; an algorithm is a `RingAlgo` (a light of `colours`
  colours as the only memory, a well-defined rule table on the paper's views, a designated start
  on every ring; the robots do not know `n`);
* **crashes** ([Ooshita2024Crash] §2.1): "at most `f` robots crash.  A robot can crash between
  two consecutive phases …  If a robot crashes, the robot neither changes its color nor its
  position after it crashes.  Even after robot `r` crashes, other robots still observe `r` and the
  color of `r`".  In an FSYNC round a crash before the *Compute* (or after the *Move*) leaves the
  robot as it is; a crash between *Compute* and *Move* gives it the colour of its rule without
  moving it (`CrashExec.step`, `late`).  A crash between *Look* and *Compute* changes nothing
  either;
* **the goal** ([Ooshita2025Colors] Definition 1): every node is visited infinitely often by a
  robot that has not crashed (`ExploresPerpetuallyLive`; a crashed robot standing on a node does
  not visit it).  Definition 1 of [Ooshita2024Crash] asks only that every node be visited
  infinitely often by some robot; the live-robot goal is the stronger one;
* the measures are the team and the number of colours.

The budget `f` is the variant's (`crashes := 1`).
-/

namespace MobilityMatters.Assemble.LuminousRingCrash

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Formalization

section exec

variable {G : Type} [CommRing G] [DecidableEq G] {Col : Type} {k : ℕ}

/-- **An FSYNC execution with crashes**: the configurations, the scheduler's choices for the
moves `← ∨ →`, the robots that crash, the round in which each crashes, and whether it crashes
between *Compute* and *Move* (`late`: it takes the colour of its rule and does not move). -/
structure CrashExec (A : Algo Col) (c₀ : Config G Col k) (f : ℕ) where
  conf : ℕ → Config G Col k
  dir : ℕ → Fin k → ℤ
  crashed : Finset (Fin k)
  crashAt : Fin k → ℕ
  late : Fin k → Bool
  start : conf 0 = c₀
  budget : crashed.card ≤ f
  dir_range : ∀ t i, dir t i = 1 ∨ dir t i = -1
  step : ∀ t i, conf (t + 1) i =
    if i ∈ crashed ∧ crashAt i < t then conf t i
    else if i ∈ crashed ∧ crashAt i = t then
      (if late i then ((conf t i).1, (newPos A (conf t) i (dir t i)).2) else conf t i)
    else newPos A (conf t) i (dir t i)

/-- Robot `i` has not crashed at time `t` (it completes the round `t`). -/
def CrashExec.Alive {A : Algo Col} {c₀ : Config G Col k} {f : ℕ} (e : CrashExec A c₀ f)
    (t : ℕ) (i : Fin k) : Prop :=
  i ∉ e.crashed ∨ t < e.crashAt i

/-- **Perpetual exploration with crashes** ([Ooshita2025Colors] Definition 1): every node is
visited infinitely often by a robot that has not crashed.  Definition 1 of [Ooshita2024Crash] asks
only that every node be visited infinitely often by some robot; the live-robot goal is the stronger
one. -/
def ExploresPerpetuallyLive {A : Algo Col} {c₀ : Config G Col k} {f : ℕ} (e : CrashExec A c₀ f) :
    Prop :=
  ∀ x : G, ∀ t, ∃ t' ≥ t, ∃ i, e.Alive t' i ∧ (e.conf t' i).1 = x

end exec

/-- The algorithm explores the ring of `n` nodes perpetually when at most `f` robots crash. -/
def SolvesPerpCrash (f : ℕ) (alg : RingAlgo) (n : ℕ) : Prop :=
  ∀ e : CrashExec (G := ZMod n) alg.rule (alg.start n) f, ExploresPerpetuallyLive e

/-- **The model of `ring-fsync-perpetual-crash`**: the paper's model on every ring `C_n`,
`n ≥ 3`, at most one crash. -/
def assemblePerpetual : Model :=
  paperRingModel
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "crash"),
      ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "fsync")]
    (fun n => 3 ≤ n) (SolvesPerpCrash 1)

end MobilityMatters.Assemble.LuminousRingCrash
