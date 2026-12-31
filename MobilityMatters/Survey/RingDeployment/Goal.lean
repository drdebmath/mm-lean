module

public import MobilityMatters.Basic
public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Lights
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/RingDeployment/Models.lean`.
-/

/-!
# Uniform deployment on a ring: the goal of the family

The survey's family `ring-deployment` asks `n` **robots** on a **ring** (a circle of
length `L`) to reach positions at equal distance `d = L/n` from their **neighbours**
(the next robots along the ring in either direction) and to stop there: this is
**uniform deployment**, the "self-deployment" of [Flocchini2008Deployment]
(ALGOSENSORS 2006; TCS 402(1):67-80).

The survey's `oriented` variant assumes a common clockwise orientation, unlimited
visibility, transparent point robots, and no faults. Its robots are anonymous and
oblivious and run the same deterministic rule. The generated model is
`Survey.RingDeployment.Models.model_oriented`.

## The model

The ring is a circle of length `L > 0`, represented by `AddCircle L`
(the quotient `ℝ / Lℤ`). A configuration is `Fin n → AddCircle L`.
The **gap** of a robot is its clockwise distance to the next robot. A run here
records one configuration per round.

The model uses `Assemble.RingDeploymentTeam.assembleT`. The instance supplies
`L`, the positive team size `n`, and arbitrary distinct initial positions
(`startDistinct`, [Flocchini2008Deployment], §2, p. 71). The rule receives `L`
and the team size (`Knowledge.team`), so it can compute `d = L/n` as assumed in
Theorem 2 (p. 73). The paper's open question about dispensing with knowledge of
`d` requires a different information model.

| Survey axis (`data/problems/symmetry-breaking/ring-deployment.json`) | Lean reading |
|---|---|
| body = point, visibility = unlimited, opacity = transparent, frames = chirality | `circleSystemRel` gives each robot the set of occupied points relative to itself in a common clockwise orientation. Theorem 2 requires visibility to distance `2d`. |
| faults = none, deterministic, anonymous, oblivious | All robots run the same rule without identifiers or fault transitions. `CircleUniformAlgorithm.Admissible` restricts it to one state and one internal colour. The charged colour count is `0`. |
| scheduler = async | `Scheduler.holds .async` admits fair round executions. Look and Move occur within the same round, which excludes stale observations (engine finding GR-async, hub task 240). |
| movement = non-rigid | `circleSystemRel` moves each active robot by its full computed displacement. The paper permits a move to stop short subject to its minimum-progress assumption (§2, p. 70). |

## The goals

The family has one goal in two readings, one per **goal variant** of the family: the
**exact** one, which is the specification of the family, and the **approximate** one,
which the same paper obtains when the robots do **not** know `d`.

| goal | the survey's words | the Lean definition |
|---|---|---|
| uniform (exact) deployment | "the robots reach positions at equal distance `d = L/n` from their neighbours **and stop**" | `Goal`, the spec predicate `Specs.DeploysUniformly` (`-- problem: ring-deployment`) |
| `ε`-approximate deployment | "it is `ε`-approximate if within finite time the distance between two consecutive sensors is between `d − ε` and `d + ε`" ([Flocchini2008Deployment], Abstract) | `GoalApprox` |

The survey goal requires the robots to stop at equal gaps. The paper's success
condition (§2, p. 71) requires exact spacing at every time after some finite
time. It permits motion that preserves those gaps.

The survey measures **time** in rounds or epochs and **colours** per robot.
`DeploymentTime`, `EpochTime`, and `Colours` give definitions for traces and
lights. The assembled model charges `0` colours for an oblivious rule and its
time field is the constant `0` (engine finding GR-time0).

## What is proved here

* the goal of the family **is** the specification `Specs.DeploysUniformly`, which
  already contains the "and stop" part;
* the **gap** of a robot is the clockwise distance to its clockwise neighbour, and
  the geometry of the ring is worked out: the clockwise arc between two points, the
  number of steps clockwise between two robots, and the gap of a **uniform**
  configuration (it is exactly `d = L/n`);
* **exact deployment implies `ε`-approximate deployment**, with `ε = 0`: a run that
  deploys the robots exactly also deploys them within every tolerance;
* the goal is **satisfiable** on a trivial instance (the uniform configuration, in
  which nobody moves) and it is **not trivially true** (the robots cannot all stand
  at one point), for both readings of the goal;
* the measures are measures: the deployment time is a round at which the robots are
  uniformly deployed, and it is the least such round; the colour measure of the
  oblivious robots of the standard variant is `0`;
* `defaults` and `ignoredAxes` record the family's original axis conventions. The
  assembled model's readings of movement, scheduler and time are given above.

[Flocchini2008Deployment]: https://doi.org/10.1016/j.tcs.2008.03.006
-/

namespace MobilityMatters.Survey.RingDeployment

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs

variable {n : ℕ}

/-! ## The ring: the clockwise arc -/

/-- The **clockwise arc** from the point `x` to the point `y` of the ring of length
`L`: the length of the arc that goes clockwise from `x` to `y`.  It is the unique
number `r` with `0 ≤ r < L` that is congruent to `y - x` modulo `L`; it is `0` when
`x = y`, and it is the length of the gap between two robots when they are the
neighbours of one another.

This is the orientation that the *chirality* of the standard variant gives to the
ring: the robots agree on which way is clockwise, so they all measure the arc in the
same direction ([Flocchini2008Deployment], §3: the ring is *oriented*). -/
noncomputable def Clockwise (L : ℝ) [Fact (0 < L)] (x y : AddCircle L) : ℝ :=
  ((AddCircle.equivIco L 0 (y - x) : ℝ))

/-- The clockwise arc of a length `r` with `0 ≤ r < L` is `r` itself: `r` is already
the representative of its class in `[0, L)`. -/
theorem clockwise_of_mem {L : ℝ} [Fact (0 < L)] {r : ℝ} (h0 : 0 ≤ r) (hL : r < L) :
    Clockwise L 0 (r : AddCircle L) = r := by
  have h := AddCircle.equivIco_coe_of_mem (a := 0)
    (show r ∈ Set.Ico 0 (0 + L) from ⟨h0, by simpa using hL⟩)
  simp only [Clockwise, sub_zero]
  exact h

/-- The clockwise arc of a length `r` with `-L < r < 0` is `r + L`: the arc that goes
clockwise from `0` to a point *behind* `0` is the long way round the ring. -/
theorem clockwise_of_neg_mem {L : ℝ} [Fact (0 < L)] {r : ℝ} (h0 : -L < r) (hL : r < 0) :
    Clockwise L 0 (r : AddCircle L) = r + L := by
  have hmem : r + L ∈ Set.Ico 0 (0 + L) := ⟨by linarith, by linarith⟩
  have h := AddCircle.equivIco_coe_of_mem (a := 0) hmem
  have hper : ((r + L : ℝ) : AddCircle L) = (r : AddCircle L) := by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  simp only [Clockwise, sub_zero]
  rw [← hper]
  exact h

/-- The clockwise arc from a point to itself is `0`. -/
theorem clockwise_self (L : ℝ) [Fact (0 < L)] (x : AddCircle L) : Clockwise L x x = 0 := by
  have h := AddCircle.equivIco_coe_of_mem (a := 0)
    (show (0 : ℝ) ∈ Set.Ico 0 (0 + L) from ⟨le_rfl, by simpa using Fact.out⟩)
  simp only [Clockwise, sub_self]
  exact h

/-- The clockwise arc from `x` to `y` is `r` when `y - x` is the class of `r` and
`0 ≤ r < L`. -/
theorem clockwise_eq {L : ℝ} [Fact (0 < L)] {x y : AddCircle L} {r : ℝ}
    (h0 : 0 ≤ r) (hL : r < L) (h : y - x = (r : AddCircle L)) : Clockwise L x y = r := by
  have h' : (AddCircle.equivIco L 0 (y - x) : ℝ) = r := by
    rw [h]
    exact AddCircle.equivIco_coe_of_mem (a := 0)
      (show r ∈ Set.Ico 0 (0 + L) from ⟨h0, by simpa using hL⟩)
  exact h'

/-! ## The uniform deployment -/

/-- The **uniform deployment** of `n` robots on a ring of length `L`: the robot `i`
stands at the point `x₀ + i·d`, where `d = L/n` is the distance between two
neighbours.  This is the configuration the goal of the family asks for. -/
noncomputable def uniformPos (L : ℝ) (x₀ : AddCircle L) (i : Fin n) : AddCircle L :=
  x₀ + (((i : ℕ) : ℝ) * (L / (n : ℝ)) : ℝ)

/-- The number of **steps clockwise** from the robot `i` to the robot `j` on a ring of
`n` robots: the number of robots one passes on the way.  For two **different** robots
this is the unique `m` with `1 ≤ m < n` for which the robot `j` is the `m`-th robot
clockwise after the robot `i`; it is then the number of gaps between them.  From a
robot to itself it is `n`, one full turn of the ring. -/
def steps (n : ℕ) (i j : Fin n) : ℕ :=
  if j.val ≤ i.val then j.val + n - i.val else j.val - i.val

/-- Two different robots are at least one step clockwise apart. -/
theorem steps_pos_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    1 ≤ steps n i j := by
  have hne : j.val ≠ i.val := by
    intro h
    apply hij
    exact Fin.ext h.symm
  by_cases h : j.val ≤ i.val
  · have hsub : j.val + n - i.val = j.val + (n - i.val) :=
      Nat.add_sub_assoc (Nat.le_of_lt i.isLt) j.val
    have h1 : 1 ≤ n - i.val := by omega
    rw [steps, ite_eq_left h, hsub]
    omega
  · have hlt : i.val < j.val := by omega
    have h2 : 1 ≤ j.val - i.val := by omega
    rw [steps, ite_eq_right h]
    omega

/-- The number of steps clockwise between two different robots is less than the
number of robots: one full turn of the ring brings a robot back to itself. -/
theorem steps_lt {n : ℕ} {i j : Fin n} (hij : i ≠ j) : steps n i j < n := by
  have hne : j.val ≠ i.val := by
    intro h
    apply hij
    exact Fin.ext h.symm
  by_cases h : j.val ≤ i.val
  · have hlt : j.val < i.val := by omega
    have hsub : j.val + n - i.val = j.val + (n - i.val) :=
      Nat.add_sub_assoc (Nat.le_of_lt i.isLt) j.val
    have h1 : j.val + (n - i.val) < n := by omega
    rw [steps, ite_eq_left h, hsub]
    omega
  · have hlt : i.val < j.val := by omega
    have h1 : j.val - i.val < n := by omega
    rw [steps, ite_eq_right h]
    omega

/-- **The geometry of the uniform deployment**: the clockwise arc from the robot `i`
to the robot `j` is the number of steps between them times the distance `d = L/n`
between two neighbours. -/
theorem clockwise_uniform {L : ℝ} [Fact (0 < L)] {n : ℕ} (hn : 0 < n) (x₀ : AddCircle L)
    (i j : Fin n) (hij : i ≠ j) :
    Clockwise L (uniformPos L x₀ i) (uniformPos L x₀ j) = steps n i j * (L / (n : ℝ)) := by
  have hdpos : 0 < L / (n : ℝ) := div_pos Fact.out (by exact_mod_cast hn.pos)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnd : (n : ℝ) * (L / (n : ℝ)) = L := mul_div_cancel₀ _ hn0
  -- the difference of the two positions, in the ring
  have hdiff : uniformPos L x₀ j - uniformPos L x₀ i
      = (((j.val : ℝ) - (i.val : ℝ)) * (L / (n : ℝ)) : AddCircle L) := by
    simp only [uniformPos]
    rw [add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
    congr 1
    ring
  -- the number of steps, and its cast
  have hmcast : ((steps n i j : ℕ) : ℝ) =
      (j.val : ℝ) - (i.val : ℝ) + (if j.val ≤ i.val then (n : ℝ) else 0) := by
    by_cases h : j.val ≤ i.val
    · have hsub : j.val + n - i.val = j.val + (n - i.val) :=
        Nat.add_sub_assoc (Nat.le_of_lt i.isLt) j.val
      have hcast : ((n - i.val : ℕ) : ℝ) = (n : ℝ) - (i.val : ℝ) := Nat.cast_sub (Nat.le_of_lt i.isLt)
      have h3 : ((j.val + n - i.val : ℕ) : ℝ) = (j.val : ℝ) + ((n - i.val : ℕ) : ℝ) := by
        rw [hsub, Nat.cast_add]
      rw [steps, ite_eq_left h, h3, hcast]
      rw [ite_eq_left h]
      ring
    · have hle : i.val ≤ j.val := by omega
      have hcast : ((j.val - i.val : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) := Nat.cast_sub hle
      rw [steps, ite_eq_right h, hcast]
      rw [ite_eq_right h]
      ring
  -- the distance between the two robots, as a real number
  have hreal : steps n i j * (L / (n : ℝ))
      = ((j.val : ℝ) - (i.val : ℝ)) * (L / (n : ℝ))
        + (if j.val ≤ i.val then L else 0) := by
    rw [hmcast]
    by_cases h : j.val ≤ i.val
    · rw [ite_eq_left h]
      have hmul : ((j.val : ℝ) - (i.val : ℝ) + (n : ℝ)) * (L / (n : ℝ))
          = ((j.val : ℝ) - (i.val : ℝ)) * (L / (n : ℝ)) + (n : ℝ) * (L / (n : ℝ)) := by ring
      rw [hmul, hnd]
      rw [ite_eq_left h]
    · rw [ite_eq_right h]
      rw [ite_eq_right h]
      ring
  -- the class of the distance between the two robots
  have hclass : uniformPos L x₀ j - uniformPos L x₀ i
      = ((steps n i j : ℝ) * (L / (n : ℝ)) : AddCircle L) := by
    rw [hdiff]
    have hre : ((steps n i j : ℝ) * (L / (n : ℝ)) : AddCircle L)
        = ((steps n i j * (L / (n : ℝ)) : ℝ) : AddCircle L) := rfl
    rw [← hre, hreal]
    by_cases h : j.val ≤ i.val
    · rw [ite_eq_left h, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    · rw [ite_eq_right h, add_zero]
  -- the bounds of the distance
  have hm1 : 1 ≤ steps n i j := steps_pos_of_ne hij
  have hmn : steps n i j < n := steps_lt hij
  have h0 : 0 ≤ steps n i j * (L / (n : ℝ)) := by
    have : (0 : ℝ) < (steps n i j : ℝ) := by exact_mod_cast hm1
    positivity
  have hL : steps n i j * (L / (n : ℝ)) < L := by
    have h1 : (steps n i j : ℝ) < n := by exact_mod_cast hmn
    calc steps n i j * (L / (n : ℝ)) < n * (L / (n : ℝ)) := by
          have : (0 : ℝ) < L / (n : ℝ) := hdpos
          nlinarith
      _ = L := hnd
  exact clockwise_eq h0 hL hclass

/-- The **next robot clockwise** of the robot `i` in a uniform deployment of `n`
robots: the robot at the index `(i+1) % n`. -/
def nextIdx (n : ℕ) (hn : 0 < n) (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- The next robot clockwise is exactly one step away. -/
theorem steps_next {n : ℕ} (hn : 0 < n) (hn2 : 1 < n) (i : Fin n) :
    steps n i (nextIdx n hn i) = 1 := by
  have hlt : i.val + 1 < n ∨ i.val + 1 = n := by omega
  rcases hlt with hlt | hlt
  · have h1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
    have h2 : nextIdx n hn i = ⟨i.val + 1, hlt⟩ := by
      simp only [nextIdx, h1]
    have h3 : ¬ (i.val + 1 ≤ i.val) := by omega
    rw [steps, h2, ite_eq_right h3]
    rw [show ((⟨i.val + 1, hlt⟩ : Fin n) : ℕ) = i.val + 1 from rfl]
    omega
  · have h1 : i.val + 1 = n := hlt
    have h2 : (i.val + 1) % n = 0 := by
      rw [h1]
      exact Nat.mod_self n
    have h3 : nextIdx n hn i = ⟨0, hn⟩ := by
      simp only [nextIdx, h2]
    have h4 : (0 : ℕ) ≤ i.val := by omega
    rw [steps, h3, ite_eq_left h4]
    rw [show ((⟨0, hn⟩ : Fin n) : ℕ) = 0 from rfl]
    omega

/-- The next robot clockwise of the robot `i` is a different robot, when there are at
least two robots on the ring. -/
theorem nextIdx_ne {n : ℕ} (hn : 0 < n) (hn2 : 1 < n) (i : Fin n) :
    nextIdx n hn i ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [nextIdx] at this
  have hlt : i.val + 1 < n ∨ i.val + 1 = n := by omega
  rcases hlt with hlt | hlt
  · rw [Nat.mod_eq_of_lt hlt] at this
    omega
  · rw [hlt, Nat.mod_self] at this
    omega

/-! ## The gap -/

/-- The infimum of a function over a finite set is at most its value at any member of
the set.  This is `Finset.inf'_le` with the proof of non-emptiness made explicit. -/
theorem inf'_le_of_mem {α : Type*} {β : Type*} [SemilatticeInf α] {s : Finset β}
    (H : s.Nonempty) (f : β → α) {b : β} (hb : b ∈ s) : s.inf' H f ≤ f b :=
  Finset.inf'_le f hb

/-- The **gap** of the robot `i`: the distance along the ring from `i` to its
**clockwise neighbour**, that is, to the nearest robot clockwise of `i`.  This is the
survey's notion of a *gap* ("the distance along the ring from a robot to the next
robot clockwise"), and it is the quantity the goal of [Flocchini2008Deployment] puts
a bound on.

With a single robot on the ring the gap is the whole ring: the robot is its own
clockwise neighbour, one full turn away. -/
noncomputable def Gap (L : ℝ) [Fact (0 < L)] (cfg : Fin n → AddCircle L) (i : Fin n) : ℝ :=
  if h : ((Finset.univ : Finset (Fin n)).erase i).Nonempty then
    (Finset.univ : Finset (Fin n)).erase i |>.inf' h (fun j => Clockwise L (cfg i) (cfg j))
  else L

/-- **The gap of a uniform deployment is the distance `d = L/n` between two
neighbours**: every robot has its clockwise neighbour at distance `d`. -/
theorem gap_uniform_perm (L : ℝ) [Fact (0 < L)] {n : ℕ} (hn : 0 < n) (x₀ : AddCircle L)
    (σ : Fin n ≃ Fin n) (j : Fin n) :
    Gap L (fun k => uniformPos L x₀ (σ k)) j = L / n := by
  by_cases hn2 : 2 ≤ n
  · have hne : ((Finset.univ : Finset (Fin n)).erase j).Nonempty := by
      refine ⟨nextIdx n hn j, ?_⟩
      rw [Finset.mem_erase]
      exact ⟨nextIdx_ne hn (by omega) j, Finset.mem_univ _⟩
    rw [Gap, dite_eq_left hne]
    have hlow : L / (n : ℝ)
        ≤ Finset.inf' ((Finset.univ : Finset (Fin n)).erase j) hne
            (fun k => Clockwise L (uniformPos L x₀ (σ j)) (uniformPos L x₀ (σ k))) := by
      refine Finset.le_inf' hne
        (fun k => Clockwise L (uniformPos L x₀ (σ j)) (uniformPos L x₀ (σ k))) ?_
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hne' : σ j ≠ σ k := fun h => hkj (Eq.symm (σ.injective h))
      have hsteps : 1 ≤ steps n (σ j) (σ k) := steps_pos_of_ne hne'
      rw [clockwise_uniform hn x₀ (σ j) (σ k) hne']
      have h1 : (0 : ℝ) < L / (n : ℝ) := div_pos Fact.out (by exact_mod_cast hn.pos)
      have h2 : (1 : ℝ) ≤ (steps n (σ j) (σ k) : ℝ) := by exact_mod_cast hsteps
      nlinarith
    have hupp : Finset.inf' ((Finset.univ : Finset (Fin n)).erase j) hne
            (fun k => Clockwise L (uniformPos L x₀ (σ j)) (uniformPos L x₀ (σ k))) ≤ L / (n : ℝ) := by
      have hk : σ.symm (nextIdx n hn (σ j)) ∈ (Finset.univ : Finset (Fin n)).erase j := by
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h
        have h2 : nextIdx n hn (σ j) = σ j := by
          have := congrArg σ h
          simpa using this
        exact nextIdx_ne hn (by omega) (σ j) h2
      have hsym : σ (σ.symm (nextIdx n hn (σ j))) = nextIdx n hn (σ j) :=
        Equiv.apply_symm_apply σ _
      have hle := inf'_le_of_mem hne
        (b := σ.symm (nextIdx n hn (σ j)))
        (fun k => Clockwise L (uniformPos L x₀ (σ j)) (uniformPos L x₀ (σ k))) hk
      rw [hsym] at hle
      rw [clockwise_uniform hn x₀ (σ j) (nextIdx n hn (σ j))
          (Ne.symm (nextIdx_ne hn (by omega) (σ j)))] at hle
      rw [steps_next hn (by omega) (σ j)] at hle
      simpa only [Nat.cast_one, one_mul] using hle
    exact le_antisymm hupp hlow
  · have hn1 : n = 1 := by omega
    subst hn1
    have hnotne : ¬ ((Finset.univ : Finset (Fin 1)).erase j).Nonempty := by
      rintro ⟨k, hk⟩
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      exact absurd (Fin.ext (by omega)) hkj
    rw [Gap, dite_eq_right hnotne]
    simp

/-! ## The goals of the family -/

/-- **Uniform deployment on a ring**: the robots stop at positions equally spaced
around the ring, one robot at each of the points `x₀ + i·L/n`.

This is the goal of the family `ring-deployment`, written once.  It is the spec
predicate `Specs.DeploysUniformly` of `MobilityMatters/Specs/Plane.lean`, the one tagged
`-- problem: ring-deployment`, which the survey's statement fixes: "$n$ robots on a
ring (a circle of length $L$) must reach positions at equal distance $d = L/n$ from
their neighbours (the next robots along the ring in either direction) and stop". -/
def Goal (L : ℝ) (c : ℕ → Fin n → AddCircle L) : Prop := Specs.DeploysUniformly L c

/-- **`ε`-approximate uniform deployment**: the robots stop in a configuration in
which every **gap** is within `ε` of the distance `d = L/n` between two neighbours.

This is the second reading of the goal of the family, the one [Flocchini2008Deployment]
obtains when the robots do **not** know `d`: "it is `ε`-approximate if within finite
time the distance between two consecutive sensors is between `d − ε` and `d + ε`"
(Abstract).  The robots stop, as in the exact goal. -/
noncomputable def GoalApprox (L ε : ℝ) [Fact (0 < L)] (c : ℕ → Fin n → AddCircle L) : Prop :=
  ∃ T, (∀ t ≥ T, c t = c T) ∧ ∀ i, |Gap L (c T) i - (L / n)| ≤ ε

/-- **Exact deployment implies `ε`-approximate deployment**: a run that puts the
robots at equal distance from one another also puts them within every tolerance of
the distance between two neighbours. -/
theorem deploys_imp_approx {L : ℝ} [Fact (0 < L)] {n : ℕ} {c : ℕ → Fin n → AddCircle L}
    (hn : 0 < n) (h : Goal L c) : GoalApprox L 0 c := by
  obtain ⟨T, x₀, σ, hconst, hpos⟩ := h
  refine ⟨T, hconst, ?_⟩
  intro i
  have hcfg : (c T) = fun k => uniformPos L x₀ (σ.symm k) := by
    funext k
    rw [show c T k = c T (σ (σ.symm k)) from by rw [Equiv.apply_symm_apply]]
    exact hpos (σ.symm k)
  rw [hcfg]
  have hg : Gap L (fun k => uniformPos L x₀ (σ.symm k)) i = L / n :=
    gap_uniform_perm L hn x₀ σ.symm i
  rw [hg]
  simp

/-! ## The measures of the family -/

/-- A configuration is **uniformly deployed** when the robots stand at the points
`x₀ + i·L/n`, one robot at each: the configuration-level half of the goal. -/
def IsUniform (L : ℝ) (cfg : Fin n → AddCircle L) : Prop :=
  ∃ x₀ : AddCircle L, ∃ σ : Fin n ≃ Fin n,
    ∀ i, cfg (σ i) = x₀ + (((i : ℕ) : ℝ) * (L / (n : ℝ)) : ℝ)

/-- The **deployment time**: the first round at which the robots are uniformly
deployed.  This is the survey's measure `time` for the round-based schedulers ("rounds
(FSYNC, SSYNC) or epochs (ASYNC) until the task is done"). -/
noncomputable abbrev DeploymentTime (L : ℝ) (c : ℕ → Fin n → AddCircle L)
    (h : ∃ t, IsUniform L (c t)) : ℕ :=
  Measures.firstTime (P := IsUniform L) (c := c) h

/-- In the round of the deployment time the robots are uniformly deployed. -/
theorem deploymentTime_spec {L : ℝ} {c : ℕ → Fin n → AddCircle L}
    {h : ∃ t, IsUniform L (c t)} : IsUniform L (c (DeploymentTime L c h)) :=
  Measures.firstTime_spec (P := IsUniform L) (c := c) (h := h)

/-- The deployment time is the least round at which the robots are uniformly
deployed. -/
theorem deploymentTime_le {L : ℝ} {c : ℕ → Fin n → AddCircle L} {h : ∃ t, IsUniform L (c t)}
    {t : ℕ} (ht : IsUniform L (c t)) : DeploymentTime L c h ≤ t :=
  Measures.firstTime_le (P := IsUniform L) (c := c) (h := h) ht

/-- The **deployment time of a run that is already deployed in round `0` is `0`**. -/
theorem deploymentTime_eq_zero {L : ℝ} {c : ℕ → Fin n → AddCircle L}
    {h : ∃ t, IsUniform L (c t)} (h0 : IsUniform L (c 0)) : DeploymentTime L c h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := IsUniform L) (c := c) (h := h)).2 h0

/-- An **index of epochs** for the rounds of a run: `ep t` is the number of epochs
that are over when round `t` begins.  Under FSYNC and SSYNC the epochs are the rounds
themselves; under ASYNC an epoch is an interval of time in which every robot
completes one cycle, and the relation between the epochs of an asynchronous schedule
and the rounds of the Look–Compute–Move engine is left to the domain layer
(PENDING, `MobilityMatters/Plane/LCM.lean`). -/
abbrev EpochIndex := Measures.EpochIndex

/-- The **epoch time**: the number of epochs the algorithm needs.  This is the
survey's measure `time` for the asynchronous variant, the standard one. -/
noncomputable abbrev EpochTime (L : ℝ) (c : ℕ → Fin n → AddCircle L)
    (h : ∃ t, IsUniform L (c t)) (ep : ℕ → ℕ) : ℕ :=
  Measures.epochTime ep (P := IsUniform L) (c := c) h

/-- The **colour measure** of the family: the number of colours of the light that
each robot carries.  The survey counts `0` for the oblivious robots
(`ring-deployment.json`, `measures`: "colours of the light per robot (0 for oblivious
robots)"), and the light model of the plane (`Plane.OBLOT`, `Plane.FSTA`,
`Plane.FCOM`, `Plane.LUMI`) says whether the robots carry a light at all. -/
abbrev Colours (m : LightModel) (c : ℕ) : ℕ :=
  Common.Lights.colours (Common.LightAccess.ofPlane m) c

/-- The oblivious robots of the standard variant carry no light: the colour measure
is `0`, which is what the survey records for the variant `oriented`. -/
theorem colours_oblivious (c : ℕ) : Colours OBLOT c = 0 := by
  rw [Colours]
  exact Common.Lights.colours_ofPlane_oblivious c

/-- A robot that carries a light has one colour for each colour of the light. -/
theorem colours_of_light {c : ℕ} {m : LightModel} (hm : m.own || m.others) :
    Colours m c = c := by
  rw [Colours, Common.Lights.colours_ofPlane]
  simp [hm]

/-! ## The defaults of the family -/
/-- The **defaults** of the family `ring-deployment`: the value of every axis that
the survey's variant `oriented` does not fix.  They are the level-`0` values of the
axes of the model *mobile robots in the plane*
(`data/models/mobile-robots-in-the-plane.json`): the scheduler is asynchronous, the
robots are oblivious, their moves are non-rigid, they do not detect multiplicities,
they are deterministic and they are anonymous.

The family **ignores no axis**: the `ignore_axes` of `ring-deployment.json` is the
empty list, so every axis of the model is read by the model of the variant. -/
def defaults : Assumptions :=
  [("scheduler", "async"), ("memory", "oblivious"), ("movement", "non-rigid"),
    ("multiplicity", "none"), ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **standard values** of the family: the assumptions the survey records for
the standard variant `oriented`, together with the defaults for the axes it does not
mention. -/
def standardAssumptions : Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "none"), ("frames", "chirality")] ++ defaults

/-- The **ignored axes** of the family: there are none.  The JSON records an empty
`ignore_axes` for `ring-deployment` (`data/problems/ring-deployment.json`), so every
axis of the model *mobile robots in the plane* that the family uses is fixed, either by
the variant `oriented` or by the **defaults** above. -/
def ignoredAxes : Assumptions := []

/-- The family **ignores no axis**: the list of ignored axes is empty. -/
theorem ignoredAxes_nil : ignoredAxes = [] := rfl

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- The **positions** of the entities of an execution of the Look–Compute–Move
engine: the first component of their state.  The goals of the family are stated on
such a position function. -/
def positions {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-- The goal of the family, read on an execution whose positions are points of a
ring of length `L`.  The hypothesis `hpos` says that the positions of the system are
points of the ring; for the ring's own system (PENDING,
`MobilityMatters/Plane/LCM.lean`) it holds by definition, and the goal layer does not
depend on that file. -/
def ExecutionGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (L : ℝ) (hpos : sys.Pos = AddCircle L) : Prop :=
  Goal L (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1))

/-! ## Trivial instances -/

/-- The **uniform run**: the robot `i` stands at the point `x₀ + i·L/n` from the
start, and nobody moves.  This is the trivial instance of the goal of the family. -/
noncomputable def uniformRun (L : ℝ) (x₀ : AddCircle L) : ℕ → Fin n → AddCircle L :=
  fun _ i => uniformPos L x₀ i

/-- The **trivial failure**: every robot stands at the same point of the ring, and
nobody moves. -/
noncomputable def togetherRun (L : ℝ) (x : AddCircle L) : ℕ → Fin n → AddCircle L :=
  fun _ _ => x

/-! ## Sanity: the goals can be met, and they are not met by every run -/

/-- **The goal of the family is satisfiable**: in the uniform run the robots are
deployed exactly, and they stay there. -/
theorem goal_trivial {n : ℕ} (L : ℝ) (x₀ : AddCircle L) :
    Goal L (uniformRun L x₀ : ℕ → Fin n → AddCircle L) := by
  refine ⟨0, x₀, Equiv.refl _, ?_, ?_⟩
  · intro t _
    funext i
    rfl
  · intro i
    rfl

/-- **The goal of the family is not trivial**: two robots cannot both stand at the
point `x₀` and at the point `x₀ + L/n`, so a run in which every robot stands at the
same point never deploys them. -/
theorem goal_not_trivial {L : ℝ} [Fact (0 < L)] {n : ℕ} (hn : 2 ≤ n) (hL : 0 < L)
    (x : AddCircle L) : ¬ Goal L (togetherRun L x : ℕ → Fin n → AddCircle L) := by
  rintro ⟨T, x₀, σ, _, hpos⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h0 := hpos i0
  have h1 := hpos i1
  have hne : i0 ≠ i1 := by
    intro h
    have h2 := congrArg Fin.val h
    simp at h2
  -- the two robots stand at the first two positions of the uniform deployment
  have ha : togetherRun L x T (σ i0) = uniformPos L x₀ i0 := by
    rw [h0]
    rfl
  have hb : togetherRun L x T (σ i1) = uniformPos L x₀ i1 := by
    rw [h1]
    rfl
  have hclock : Clockwise L (uniformPos L x₀ i0) (uniformPos L x₀ i1)
      = steps n i0 i1 * (L / (n : ℝ)) :=
    clockwise_uniform (by omega) x₀ i0 i1 hne
  have hsame : Clockwise L (togetherRun L x T (σ i0)) (togetherRun L x T (σ i1)) = 0 := by
    rw [show togetherRun L x T (σ i0) = x from rfl,
      show togetherRun L x T (σ i1) = x from rfl]
    exact clockwise_self L x
  rw [← ha, ← hb] at hclock
  rw [hsame] at hclock
  have hsteps : 1 ≤ steps n i0 i1 := steps_pos_of_ne hne
  have hdpos : 0 < L / (n : ℝ) := div_pos hL (by exact_mod_cast (by omega : 0 < n))
  have hpos' : 0 < steps n i0 i1 * (L / (n : ℝ)) := by
    have : (0 : ℝ) < (steps n i0 i1 : ℝ) := by
      exact_mod_cast hsteps
    nlinarith [mul_pos this hdpos]
  linarith

/-- **The approximate goal is satisfiable**: the uniform run deploys the robots
within every tolerance, and it does so exactly. -/
theorem goalApprox_trivial {L : ℝ} [Fact (0 < L)] {n : ℕ} (hn : 0 < n) (x₀ : AddCircle L)
    (ε : ℝ) (hε : 0 ≤ ε) : GoalApprox L ε (uniformRun L x₀ : ℕ → Fin n → AddCircle L) := by
  obtain ⟨T, hT, hgap⟩ := deploys_imp_approx hn (goal_trivial L x₀)
  refine ⟨T, hT, ?_⟩
  intro i
  have h1 := hgap i
  have h2 : Gap L (uniformRun L x₀ T) i = L / n := by
    have h0 : |Gap L (uniformRun L x₀ T) i - L / n| = 0 := by
      have := abs_nonneg (Gap L (uniformRun L x₀ T) i - L / n)
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  rw [h2, sub_self, abs_zero]
  exact hε

/-- **The approximate goal is not trivial**: when every robot stands at the same
point, every gap is `0`, and the distance between two neighbours is not `0`. -/
theorem goalApprox_not_trivial {L : ℝ} [Fact (0 < L)] {n : ℕ} (hn : 2 ≤ n) (x : AddCircle L)
    (ε : ℝ) (hε : ε < L / n) : ¬ GoalApprox L ε (togetherRun L x : ℕ → Fin n → AddCircle L) := by
  rintro ⟨T, _, hgap⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hgap0 := hgap i0
  have hne' : i0 ≠ i1 := by
    intro h
    have h2 := congrArg Fin.val h
    simp at h2
  have hne : ((Finset.univ : Finset (Fin n)).erase i0).Nonempty := by
    refine ⟨i1, ?_⟩
    rw [Finset.mem_erase]
    exact ⟨Ne.symm hne', Finset.mem_univ _⟩
  have hzero : Gap L (togetherRun L x T : Fin n → AddCircle L) i0 = 0 := by
    rw [Gap, dite_eq_left hne]
    have hmem : i1 ∈ (Finset.univ : Finset (Fin n)).erase i0 := by
      rw [Finset.mem_erase]
      exact ⟨Ne.symm hne', Finset.mem_univ _⟩
    have hle : Finset.inf' ((Finset.univ : Finset (Fin n)).erase i0) hne
        (fun k => Clockwise L (togetherRun L x T i0) (togetherRun L x T k))
        ≤ Clockwise L (togetherRun L x T i0) (togetherRun L x T i1) :=
      inf'_le_of_mem hne (b := i1)
        (fun k => Clockwise L (togetherRun L x T i0) (togetherRun L x T k)) hmem
    rw [show togetherRun L x T i1 = x from rfl, show togetherRun L x T i0 = x from rfl,
      clockwise_self] at hle
    refine le_antisymm hle
      (Finset.le_inf' hne
        (fun k => Clockwise L (togetherRun L x T i0) (togetherRun L x T k)) ?_)
    intro k hk
    have hkj : k ≠ i0 := (Finset.mem_erase.mp hk).1
    rw [show togetherRun L x T i0 = x from rfl,
      show togetherRun L x T k = x from rfl, clockwise_self]
  have h1 : (0 : ℝ) ≤ L / (n : ℝ) := div_nonneg (le_of_lt (Fact.out : 0 < L)) (Nat.cast_nonneg _)
  have habs : |(0 : ℝ) - L / n| = L / n := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [hzero, habs] at hgap0
  linarith

end MobilityMatters.Survey.RingDeployment
