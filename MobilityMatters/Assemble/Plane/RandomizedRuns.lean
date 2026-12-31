module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# Coin-driven runs of oblivious robots in the plane (task #66, 16 Nov 2026)

ADDITIVE MODULE: no existing declaration is changed.  The plane engine
(`Assemble/Plane/Core.lean`) gives oblivious robots no coins: `planeState .oblivious = Unit`, and
the tapes of the other memories are part of the adversary's initial state, not fresh random bits.
The randomized lower bounds of the family `scattering` ([Bramas2017RandomBit] Thm 4.1, p.14;
[Izumi2018Connectivity] Thm 4, p.51) are about **anonymous oblivious robots that draw fresh random
bits at every activation**.  This file gives the runs of such robots, **on the engine** (no second
engine): one round is `Common.step` of the plane's system `Plane.planeSystem` (the *Look* with the
visibility and the multiplicity detection, the *Move* with the movement), run with an algorithm
whose internal state is the robot's **coin tape**, and the tape is replaced by a fresh one before
every round, so that nothing persists from one cycle to the next (obliviousness).

* `CoinProgram d`: one program for every team size (it does not read `n`; the robots are uniform,
  [Izumi2018Connectivity] p.44, [Bramas2017RandomBit] p.14): from the robot's view (its own
  position and what it sees, in its local coordinates; the frame is forgotten, `Plane.View`) and a
  coin tape `ℕ → Bool`, a destination in local coordinates.
* `CoinAdv k`: the adversary, chosen independently of the coins: the round schedule, the
  orientation and unit of every robot's local frame in every round (the **origin** of the frame is
  the robot's current position, as in both papers: "relative to its own location"
  [Bramas2017RandomBit] p.3; "originated at the current position of the robot"
  [Izumi2018Connectivity] p.44), and the non-rigid stops.
* `CoinOutcome k`: the outcome of all the coins, one fair bit for each round, robot and bit index;
  the tape of robot `i` in round `t` is `fun b => ω (t, i, b)`.
* `coinRun`: the configuration in every round.
* `epochsUpTo σ t`: the number of consecutive epochs (`EpochsBetween`, the asynchronous rounds of
  both papers) in the rounds `0, …, t - 1`; `scatterEpochs`: the epochs until the first scattered
  configuration (`⊤` if there is none).

Sanity facts (PROVED): the run starts at the start and follows `Common.step`; the **idle** program
(destination = own position) never moves any robot; a scattered start is scattered in `0` epochs.
-/

namespace MobilityMatters.Assemble.Plane.CoinRuns

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.Scattering

noncomputable section

/-- A **coin tape**: the random bits a robot draws in one activation. -/
abbrev Coin := ℕ → Bool

/-- A **randomized oblivious program**: from the view (own position and the robots seen, in local
coordinates, at the multiplicity level `d`) and a fresh coin tape, a destination in local
coordinates.  One program for every team size: the view does not contain `n`. -/
abbrev CoinProgram (d : Multiplicity) := Plane.View d → Coin → P

/-- The **idle** program: every robot stays where it is. -/
def idle (d : Multiplicity) : CoinProgram d := fun v _ => v.own

/-- The program as an algorithm of the engine's system `planeSystem`: the internal state is the
coin tape of the activation (it is overwritten by a fresh tape before every round, `coinStep`),
the light is trivial, and *Compute* applies the program to the view of the snapshot. -/
def CoinProgram.algorithm {d : Multiplicity} (A : CoinProgram d) (k : ℕ) (vis : Visibility)
    (mv : Movement) : Algorithm (planeSystem k d vis mv) Coin where
  init := fun _ => false
  initLight := ()
  compute := fun coin snap => (coin, (), A ⟨snap.own, snap.seen⟩ coin)

/-- The **adversary** of a coin-driven run, fixed before the coins: the schedule, the orientation
and unit of each robot's frame in each round (the origin of `frames t i` is ignored: the frame is
centred at the robot, `CoinAdv.frameAt`), and the fraction of the path each robot travels (read
only by non-rigid moves). -/
structure CoinAdv (k : ℕ) where
  /-- the robots activated in each round -/
  sched : RoundSchedule (Fin k)
  /-- the orientation and the unit of each robot's local frame in each round -/
  frames : ℕ → Fin k → Frame
  /-- the non-rigid stop of each robot in each round -/
  travel : ℕ → Fin k → ℝ

/-- The frame of robot `i` in round `t` in the configuration `c`: the adversary's orientation and
unit, **centred at the robot's current position**. -/
def CoinAdv.frameAt {k : ℕ} (adv : CoinAdv k) (t : ℕ) (c : Config k) (i : Fin k) : Frame :=
  { adv.frames t i with origin := c i }

/-- The engine's per-round adversary choice (`PlaneAdv`) of round `t` in the configuration `c`. -/
def CoinAdv.planeAdv {k : ℕ} (adv : CoinAdv k) (t : ℕ) (c : Config k) : PlaneAdv k where
  frames := adv.frameAt t c
  travel := adv.travel t

/-- The **outcome of the coins**: one bit for each round, robot and bit index. -/
abbrev CoinOutcome (k : ℕ) := ℕ × Fin k × ℕ → Bool

/-- The coin tape of robot `i` in round `t`. -/
def CoinOutcome.tape {k : ℕ} (ω : CoinOutcome k) (t : ℕ) (i : Fin k) : Coin :=
  fun b => ω (t, i, b)

/-- **One round** of a coin-driven run: `Common.step` of `planeSystem`, the robots' states being
the fresh tapes `coins`; the new positions. -/
def coinStep {d : Multiplicity} (vis : Visibility) (mv : Movement) (A : CoinProgram d) {k : ℕ}
    (active : Set (Fin k)) (adv : PlaneAdv k) (coins : Fin k → Coin) (c : Config k) : Config k :=
  fun i => ((step (planeSystem k d vis mv) (A.algorithm k vis mv) active adv
    (fun j => ((c j, ()), coins j))) i).1.1

/-- The **coin-driven run** of the program `A` from the start `s`, against the adversary `adv`,
with the coin outcome `ω`: the configuration at the beginning of every round. -/
def coinRun {d : Multiplicity} (vis : Visibility) (mv : Movement) (A : CoinProgram d) {k : ℕ}
    (s : Config k) (adv : CoinAdv k) (ω : CoinOutcome k) : ℕ → Config k
  | 0 => s
  | t + 1 => coinStep vis mv A (adv.sched t) (adv.planeAdv t (coinRun vis mv A s adv ω t))
      (ω.tape t) (coinRun vis mv A s adv ω t)

@[simp] theorem coinRun_zero {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} (s : Config k) (adv : CoinAdv k) (ω : CoinOutcome k) :
    coinRun vis mv A s adv ω 0 = s := rfl

theorem coinRun_succ {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} (s : Config k) (adv : CoinAdv k) (ω : CoinOutcome k) (t : ℕ) :
    coinRun vis mv A s adv ω (t + 1) =
      coinStep vis mv A (adv.sched t) (adv.planeAdv t (coinRun vis mv A s adv ω t))
        (ω.tape t) (coinRun vis mv A s adv ω t) := rfl

/-- A robot that is not active does not move. -/
theorem coinStep_inactive {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} {active : Set (Fin k)} (adv : PlaneAdv k) (coins : Fin k → Coin)
    (c : Config k) {i : Fin k} (hi : i ∉ active) : coinStep vis mv A active adv coins c i = c i := by
  classical
  simp [coinStep, step, hi]

/-- An active robot moves as the engine's *Move* says, to the program's destination. -/
theorem coinStep_active {d : Multiplicity} (vis : Visibility) (mv : Movement)
    (A : CoinProgram d) {k : ℕ} {active : Set (Fin k)} (adv : PlaneAdv k) (coins : Fin k → Coin)
    (c : Config k) {i : Fin k} (hi : i ∈ active) :
    coinStep vis mv A active adv coins c i =
      planeMove mv adv (fun j => (c j, ())) i
        (A ⟨(adv.frames i).toLocal (c i),
          Multiplicity.observe d (visiblePositions vis (adv.frames i) c i)⟩ (coins i)) := by
  classical
  simp [coinStep, step, hi, CoinProgram.algorithm, planeSystem]

/-- A move to the point where the robot already stands leaves it there, rigid or not. -/
theorem stopPoint_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- **The idle program never moves a robot**, under any visibility, movement, adversary and
coins: every round's configuration is the start. -/
theorem coinRun_idle {d : Multiplicity} (vis : Visibility) (mv : Movement) {k : ℕ}
    (s : Config k) (adv : CoinAdv k) (ω : CoinOutcome k) :
    ∀ t, coinRun vis mv (idle d) s adv ω t = s
  | 0 => rfl
  | t + 1 => by
    rw [coinRun_succ, coinRun_idle vis mv s adv ω t]
    funext i
    by_cases hi : i ∈ adv.sched t
    · rw [coinStep_active vis mv _ _ _ _ hi]
      cases mv with
      | rigid => simp [planeMove, idle, Frame.toGlobal_toLocal]
      | nonRigid δ => simp [planeMove, idle, Frame.toGlobal_toLocal, stopPoint_self]
    · exact coinStep_inactive vis mv _ _ _ _ hi

/-! ## Time in epochs -/

open Classical in
/-- The number of consecutive **epochs** of the schedule `σ` in the rounds `0, …, t - 1`
(`EpochsBetween`; an epoch is the asynchronous round of [Bramas2017RandomBit] p.4 and
[Izumi2018Connectivity] p.44).  With at least one robot an epoch lasts at least one round, so the
count is at most `t`. -/
def epochsUpTo {k : ℕ} (σ : RoundSchedule (Fin k)) (t : ℕ) : ℕ :=
  Nat.findGreatest (fun m => EpochsBetween σ m 0 t) t

/-- The rounds `0, …, t - 1` contain `epochsUpTo σ t` epochs. -/
theorem epochsBetween_epochsUpTo {k : ℕ} (σ : RoundSchedule (Fin k)) (t : ℕ) :
    EpochsBetween σ (epochsUpTo σ t) 0 t := by
  classical
  unfold epochsUpTo
  exact Nat.findGreatest_spec (P := fun m => EpochsBetween σ m 0 t) (Nat.zero_le t)
    (show EpochsBetween σ 0 0 t from Nat.zero_le t)

@[simp] theorem epochsUpTo_zero {k : ℕ} (σ : RoundSchedule (Fin k)) : epochsUpTo σ 0 = 0 := by
  classical
  simp [epochsUpTo]

/-- The **epochs until the run is first scattered**: the least `epochsUpTo σ t` over the rounds
`t` whose configuration has pairwise distinct positions; `⊤` if the run is never scattered. -/
def scatterEpochs {k : ℕ} (σ : RoundSchedule (Fin k)) (run : ℕ → Config k) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : IsScattered (run t)), ((epochsUpTo σ t : ℕ) : ℕ∞)

/-- A run that starts scattered is scattered after `0` epochs. -/
theorem scatterEpochs_eq_zero {k : ℕ} (σ : RoundSchedule (Fin k)) {run : ℕ → Config k}
    (h : IsScattered (run 0)) : scatterEpochs σ run = 0 := by
  apply le_antisymm _ (zero_le)
  exact (iInf₂_le 0 h).trans (by simp)

end

end MobilityMatters.Assemble.Plane.CoinRuns
