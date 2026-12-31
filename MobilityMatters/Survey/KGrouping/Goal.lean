module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/KGrouping/Models.lean`.
-/

/-!
# k-grouping: the goal of the family, and its measures

The survey's family `k-grouping` (`data/problems/k-grouping.json`) asks a swarm of
`n` anonymous **robots** in the plane to split into exactly `k` **groups**, each
group gathered at -- or converging towards -- its own point, the points being
distinct and kept apart.  The number of groups `k` is given to the robots; the
sizes of the groups are free unless the variant fixes them, and all three
variants of the family do fix them ("every group has exactly `n/k` robots").
With `k = 1` the family is **gathering**, which is how the survey derives the
sibling family `gathering` from it.

The family is the problem Efrima and Peleg called **partitioning**:
`Partition(n, k)` ([Efrima2009Partition], §1: "in which `n` robots, at initially
distinct positions, must divide themselves into `k` size-balanced subsets.  The
robots in each subset must converge, so that some minimal distance is kept
between robots of different subsets").

This file gives the goal of the family **once**, in the temporal vocabulary of
`MobilityMatters.Common.Goals`, over the Look--Compute--Move engine of
`MobilityMatters.Common.Round`, together with the **measures** the survey
records for it, and the **defaults** and the **ignored axes** of the family.
The spec predicate of the family is the one already written down in
`MobilityMatters.Specs` and tagged `-- problem: k-grouping`:
`Specs.FormsGroups`, "the robots occupy exactly `k` distinct points, and stay";
the goals below are built on that predicate, not on a second copy of it.

## The model

An **instance** of the family is `n` robots, the number `k` of groups they must
form, and the configuration they start in.  The robots start at **distinct**
points: the *non-overlap* assumption of [Efrima2009Partition], §1 ("No two
robots have the same initial position").  A **run** of the family is the
sequence `c : ℕ → Config n` of the positions of the robots, one configuration
per round.

The family is a **round** model: under FSYNC and SSYNC the robots perform one
atomic Look--Compute--Move cycle per round, and under ASYNC the cycles are
interleaved.  The robots are **oblivious** (nothing survives from one cycle to
the next), **anonymous** (one algorithm for all of them), **silent** (no
messages), and they have **unlimited visibility** and are **transparent**
(nobody obstructs anybody's sight).  They can count the robots at a point:
the paper's model assumes "a robot can tell the number of robots residing in
the same point", that is, **strong** multiplicity detection.

## The goals

The family has one goal, read in three ways.

| reading | the goal | the variants that use it |
|---|---|---|
| `Goal` | the robots occupy exactly `k` distinct points, and stay there -- this is `Specs.FormsGroups`, the specification tagged `-- problem: k-grouping` | every variant (the strict reading) |
| `GoalBalanced` | the same, with the groups **balanced**: every one of the `k` points carries exactly `m` robots | every variant (the survey's `statement`: "every group has exactly `n/k` robots") |
| `GoalPartition` | the robots **converge** in `k` groups of `m` robots, and the groups stay more than `2η` apart, for some fixed `η > 0` -- the goal `Partition(n, k)` of [Efrima2009Partition], §1 | every variant |

`GoalConverging` is `GoalPartition` with the separation distance `η` given
rather than existentially quantified; it is the reading the *proofs* of the
family need, because the separation constant of the paper is
`η = ½ min_{i ≠ j} dist(CH_i[t₀], CH_j[t₀])`, a constant of the instance.

The **inclusions** between the readings are the point of the third one:

* `GoalBalanced` implies `Goal` -- the balance of the groups is extra;
* `GoalBalanced` implies `GoalPartition` -- the robots are already at the `k`
  distinct points, so they are within `0 < ε` of the other robots of their
  group, and the `k` points are more than `2η` apart for a suitable `η > 0`
  (`exists_separation`);
* `GoalPartition` does **not** imply `Goal` -- the robots of [Efrima2009Partition]
  only *converge*, they need not arrive in finite time, and they need not be
  balanced either.

## The variants, their assumptions, and their Lean components

Every value of every axis is defined **once**, at the most general layer it makes
sense at, and the table below says where it lives.  `PENDING` means that the
component does not exist yet and names the layer file it will come from.

| variant | its assumptions (`data/problems/k-grouping.json`) | the Lean component of each |
|---|---|---|
| `equal-groups` (the **standard** variant) | body = point; visibility = unlimited; opacity = transparent; faults = crash; frames = compass | goal `GoalEqualGroups`; body → `Plane.PointConfig`; visibility → `Plane.SeesUnlimited`; opacity → `Plane.SeesTransparent`; faults → `Plane.PlaneCrash` (f); frames → `Plane.Compass`; the axes the variant leaves out: scheduler → `Schedule.IsAsync`; memory → `Plane.OBLOT`; movement → `Plane.NonRigidMove` (δ); multiplicity → `Plane.strongSnapshot`; algorithm → `Plane.DeterministicCompute`; ids → `Plane.AnonymousRobots`; the model → **NO MODEL** yet: the generator skips the variant (`PLANE_SKIP` in `scripts/generate_models.py`; the crash model is planned hub task 391), so there is no `MobilityMatters/Survey/KGrouping/Models/EqualGroups.lean` |
| `no-compass` | body = point; visibility = unlimited; opacity = transparent; faults = none; scheduler = fsync | goal `GoalNoCompass`; faults → `Plane.PlaneNoFaults`; scheduler → `Schedule.IsFSync`; frames → `Plane.NoAgreement` (the variant fixes no agreement on the local coordinate systems); the rest as in `equal-groups`; the model → `MobilityMatters/Survey/KGrouping/Models/NoCompass.lean` (generated) |
| `randomized-ssync` | body = point; visibility = unlimited; opacity = transparent; faults = crash; scheduler = ssync; algorithm = randomized | goal `GoalRandomizedSSync`; scheduler → `Schedule.IsSSync`; algorithm → `Plane.RandomizedCompute`; the rest as in `equal-groups`; the model → **NO MODEL** yet: the generator skips the variant (`PLANE_SKIP` in `scripts/generate_models.py`, randomized SSYNC model of [Efrima2009Partition] §2.3), so there is no `MobilityMatters/Survey/KGrouping/Models/RandomizedSsync.lean` |

The assumptions that are *not* recorded by the JSON are the **defaults** of the
family, and the ones that the family **ignores** are read as follows; each of
them is again a definition that already exists, and this file does not redefine
any of them.

| axis | the value in a k-grouping | the Lean component |
|---|---|---|
| `body` (default) | point robots | `Plane.PointConfig` |
| `scheduler` (default) | asynchronous: the algorithm of [Efrima2009Partition] works in every timing model | `Schedule.IsAsync` |
| `memory` (default) | oblivious: the robots keep nothing between cycles | `Plane.OBLOT` |
| `frames` (default) | no agreement on the local coordinate systems | `Plane.NoAgreement` |
| `movement` (default) | non-rigid: a move may be stopped after at least `δ` | `Plane.NonRigidMove` (δ) |
| `multiplicity` (default) | strong: "a robot can tell the number of robots residing in the same point" ([Efrima2009Partition], §1) | `Plane.strongSnapshot` |
| `algorithm` (default) | deterministic | `Plane.DeterministicCompute` |
| `ids` (default) | anonymous: one algorithm for all the robots | `Plane.AnonymousRobots` |

The survey's data records **no** ignored axis for this family (`ignore_axes` is
the empty list): every axis of the model means something for a k-grouping, and
`ignoredAxes` is the empty list.  The axes above are the ones that the
**standard** variant does not record; they take the values of the table, which
are the level-0 values of the axis (`planeDefaults`), except for the
multiplicity detection, which the paper's model fixes at *strong* -- that is
the assumption the **statement** of the family fixes (`fixedAssumptions`).

The **defaults** of the family are therefore:

| declaration | what it is |
|---|---|
| `planeAxes` | the names of the axes of the model `mobile-robots-in-the-plane` |
| `planeDefaults` | the level-0 value of every axis of the model |
| `equalGroupsAssumptions`, `noCompassAssumptions`, `randomizedSSyncAssumptions` | the assumptions of the three variants: the ones the survey records, completed by the level-0 value of every axis the variant does not record |
| `defaultAssumptions` | the assumptions of the **standard** variant `equal-groups` |
| `unrecordedAxes` | the axes the standard variant does not record, with the value each of them takes |
| `ignoredAxes` | the axes the family ignores: none |
| `fixedAssumptions` | the assumptions the statement of the family fixes: the strong multiplicity detection |
| `recordedAxes` | the axes a list of assumptions records |

The claims of the family are stated over a model of it, in the namespace
`MobilityMatters.Formalization.Claims.k_grouping`; the model of each variant is
to be written in a sibling file `MobilityMatters/Survey/KGrouping/<Variant>.lean`,
and the status of every obligation is in `verify/survey/k-grouping.md`.

## The measures

* the **time** (the survey's `time` measure): "rounds (FSYNC, SSYNC) or epochs
  (ASYNC) until the task is done; 'finite' when only solvability is known".
  For the round-based schedulers this is `GroupingTime`, the time of first
  success of `Common/Goals.lean`, read on the *strict* reading of the goal (the
  robots occupy exactly `k` distinct points).  The paper's robots only
  *converge*, they need not arrive, so the time of the reading that the paper
  states is `ConvergingTime`: for a fixed split of the robots and a tolerance
  `ε`, the first round in which the robots of one group are within `ε` of one
  another.  The **epoch** measure of the asynchronous scheduler is **PENDING**,
  `MobilityMatters/Common/Goals.lean`: the engine of `Common/Round.lean` leaves
  the relation between an asynchronous schedule (`Schedule.IsEpoch`) and the
  rounds it induces to the domain layer;
* the **colours** (the survey's `colours` measure): "colours of the light per
  robot (0 for oblivious robots)".  This is the measure `colours` of
  `MobilityMatters/Common/Memory.lean`: the number of colours of the light a
  robot carries, `card Light`.  (The survey counts *no* colour for an oblivious
  robot, whose light is the unit type, so the two counts differ by one in that
  case; `Common/Memory.lean` counts the colours of the light type.)  All three
  variants of the family have oblivious robots, and the survey records `0`
  colours for each of them.

## What is proved here

* the three readings of the goal, and the inclusions between them
  (`goalBalanced_imp_goal`, `goalBalanced_imp_goalPartition`,
  `goalPartition_iff_goalConverging`, `goalConverging_mono`);
* the goal **under crash faults** of [Efrima2009Partition], §1 (p.1357), on the
  correct robots only (`GoalConvergingFaulty`, `GoalPartitionFaulty`): it is the
  fault-free goal when no robot crashes (`goalConvergingFaulty_univ_iff`,
  `goalPartitionFaulty_univ_iff`), and the fault-free goal implies it
  (`goalConverging_imp_faulty`, `goalPartition_imp_faulty`); it is the documented
  target of the crash branch of the family's engine goal (hub task 270);
* the three goals of the three variants **coincide** (`goals_agree`): what the
  robots may do changes from one variant to the next -- a compass, a scheduler,
  randomness -- but what they must achieve does not;
* `Goal` with `k = 1` is **gathering** (`goal_one_imp_gathers`), which is how the
  survey derives the family `gathering` from this one;
* the **time** measure is the first success and the least one
  (`groupingTime_spec`, `groupingTime_le`), and the same for the converging
  reading (`convergingTime_spec`, `convergingTime_le`,
  `goalConverging_has_convergingTime`);
* the **defaults**: they agree with the assumptions the survey records
  (`defaultAssumptions_agree`, `defaultAssumptions_of_claims`,
  `noCompassAssumptions_of_claims`, `randomizedSSyncAssumptions_of_claims`),
  every axis of the model has a value in them
  (`defaultAssumptions_has_every_axis` and its two siblings), they record
  nothing on an ignored axis (`defaultAssumptions_no_ignored_axis`), and the
  assumption the statement of the family fixes -- the strong multiplicity
  detection -- is on an axis that no variant records
  (`multiplicity_not_recorded`, `fixedAssumptions_axis_not_recorded`);
* **sanity**: every goal is met on a trivial instance -- two robots, two groups
  of one robot each, two units apart -- and no goal is met by every run: two
  robots that stay at the same point are never two groups, and three robots of
  which two share a point are never two groups of two;
* the two readings are **different**: the robots of a run that exchanges their
  places in every round form two separated groups of one robot each, and they
  never occupy two fixed points (`goalPartition_of_swappingRun`,
  `not_goal_of_swappingRun`).  This is what the paper's algorithms achieve: the
  robots of a group *converge*, they need not arrive.

[Efrima2009Partition]: https://doi.org/10.1016/j.tcs.2008.04.042
-/

namespace MobilityMatters.Survey.KGrouping

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Specs

variable {n : ℕ}

noncomputable section

/-! ## The groups of a configuration -/

/-- The **occupied points** of a configuration: the points of the plane at which at
least one of the robots stands. -/
def occupied (cfg : Config n) : Finset P :=
  Finset.univ.image cfg

/-- The **number of robots** standing at the point `p`. -/
def robotsAt (cfg : Config n) (p : P) : ℕ :=
  (Finset.univ.filter (fun i => cfg i = p)).card

/-- A configuration is **balanced** into `k` groups of `m` robots**: it occupies
exactly `k` distinct points, and every one of them carries exactly `m` robots.
This is the *size-balance* of [Efrima2009Partition], §1. -/
def BalancedGroups (k m : ℕ) (cfg : Config n) : Prop :=
  (occupied cfg).card = k ∧ ∀ p ∈ occupied cfg, robotsAt cfg p = m

/-- The **group** `j` of a split of the robots: the robots that are sent to it. -/
def group (g : Fin n → Fin k) (j : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => g i = j)

/-- A split of the `n` robots into `k` **groups of `m` robots**: every group holds
exactly `m` robots, and every group is used.  The robots of different groups are
disjoint, because the groups are the *fibres* of the split. -/
def Balanced (k m : ℕ) (g : Fin n → Fin k) : Prop :=
  (∀ j : Fin k, (group g j).card = m) ∧ (∀ j : Fin k, (group g j).Nonempty)

/-! ## The goals of the family -/

/-- **The goal of the family `k-grouping`**: the robots occupy exactly `k` distinct
points of the plane, and they stay there.  This is the specification of the family,
`MobilityMatters.Specs.FormsGroups` (tagged `-- problem: k-grouping`); it is
reused, not restated. -/
def Goal (k : ℕ) (c : ℕ → Config n) : Prop :=
  FormsGroups k c

/-- **The goal of the family with equal groups**: the robots occupy exactly `k`
distinct points, every one of them carrying exactly `m` robots, and they stay
there.  This is the reading of the survey's `statement` of the three variants of
the family ("every group has exactly `n/k` robots"). -/
def GoalBalanced (k m : ℕ) (c : ℕ → Config n) : Prop :=
  ∃ T, BalancedGroups k m (c T) ∧ ∀ t ≥ T, c t = c T

/-- **Converging groups**: for a fixed separation `η`, the robots are split into
`k` disjoint groups of `m` robots; the robots of one group get arbitrarily close
to one another, and the groups stay more than `2η` apart.  This is the
*proximity* and *separation* conditions of [Efrima2009Partition], §1, with the
separation constant `η` given rather than existentially quantified. -/
def GoalConverging (k m : ℕ) (η : ℝ) (c : ℕ → Config n) : Prop :=
  ∃ g : Fin n → Fin k, Balanced k m g ∧
    (∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ i i' : Fin n, g i = g i' → dist (c t i) (c t i') < ε) ∧
    (∃ T, ∀ t ≥ T, ∀ j j' : Fin k, j ≠ j' →
      ∀ i ∈ group g j, ∀ i' ∈ group g j', 2 * η < dist (c t i) (c t i'))

/-- **Partitioning**: the goal of [Efrima2009Partition], §1 -- "For some fixed
`η > 0`, for every `η ≥ ε > 0`, there is a time `t_ε`, such that for every time
`t > t_ε`, `R` can be partitioned into `k` disjoint subsets `S_1, …, S_k`
satisfying: *Partition*, `R = ⋃ S_i` and `S_i ∩ S_j = ∅`; *Size-balance*,
`|S_i| = m` for every `i`; *Proximity*, `dist(r_w, r_l) < ε` for `r_w, r_l ∈ S_i`;
*Separation*, `dist(S_i, S_j) > 2η` for `i ≠ j`".  This is the goal of the three
variants of the family. -/
def GoalPartition (k m : ℕ) (c : ℕ → Config n) : Prop :=
  ∃ η > 0, GoalConverging k m η c

/-! ## The goal of each variant -/

/-- **The goal of the variant `equal-groups`**: the robots form `k` groups of
`m = n/k` robots that converge apart, with a full compass
([Efrima2009Partition], Proposition 2.7).  The source's algorithm tolerates
crashes, but this goal is **fault-free** today: it is `GoalPartition`, on all the
robots.  The goal on the correct robots only, `GoalPartitionFaulty`, is the pending
target of this variant (planned hub task 391; audit hub task 270). -/
def GoalEqualGroups (k m : ℕ) (c : ℕ → Config n) : Prop :=
  GoalPartition k m c

/-- **The goal of the variant `no-compass`**: the same, with no common
orientation -- the goal that no deterministic algorithm meets
([Efrima2009Partition], Proposition 3.3). -/
def GoalNoCompass (k m : ℕ) (c : ℕ → Config n) : Prop :=
  GoalPartition k m c

/-- **The goal of the variant `randomized-ssync`**: the same, met by a randomized
algorithm in SSYNC ([Efrima2009Partition], §2.3). -/
def GoalRandomizedSSync (k m : ℕ) (c : ℕ → Config n) : Prop :=
  GoalPartition k m c

/-- The goal of the variant `equal-groups` is the goal of the family. -/
theorem goalEqualGroups_iff {k m : ℕ} {c : ℕ → Config n} :
    GoalEqualGroups k m c ↔ GoalPartition k m c := Iff.rfl

/-- The goal of the variant `no-compass` is the goal of the family. -/
theorem goalNoCompass_iff {k m : ℕ} {c : ℕ → Config n} :
    GoalNoCompass k m c ↔ GoalPartition k m c := Iff.rfl

/-- The goal of the variant `randomized-ssync` is the goal of the family. -/
theorem goalRandomizedSSync_iff {k m : ℕ} {c : ℕ → Config n} :
    GoalRandomizedSSync k m c ↔ GoalPartition k m c := Iff.rfl

/-- **The three goals of the three variants coincide**: what the robots may do
changes from one variant to the next -- a compass, a scheduler, randomness -- but
what they must achieve does not.  It holds definitionally (`Iff.rfl` on each side:
all three goals are `GoalPartition`), and will need restating when `equal-groups`
moves to the faulty goal `GoalPartitionFaulty` (planned hub task 391). -/
theorem goals_agree {k m : ℕ} {c : ℕ → Config n} :
    GoalEqualGroups k m c ↔ GoalNoCompass k m c ∧ GoalRandomizedSSync k m c := by
  constructor
  · intro h
    exact ⟨h, h⟩
  · intro h
    exact h.1

/-! ## The inclusions between the readings -/

/-- **A separation exists**: for a finite set of points there is a positive `η`
such that any two distinct points of the set are more than `2η` apart.  This is
what the paper's separation constant `η = ½ min_{i ≠ j} dist(CH_i[t₀], CH_j[t₀])`
is built on ([Efrima2009Partition], Proposition 2.7). -/
theorem exists_separation (S : Finset P) :
    ∃ η > 0, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * η < dist p q := by
  classical
  set D : Finset (P × P) := (S.product S).filter (fun pq : P × P => pq.1 ≠ pq.2) with hD
  by_cases hDempty : D = ∅
  · refine ⟨1, by norm_num, ?_⟩
    intro p hp q hq hpq
    have hmem : (p, q) ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
    rw [hDempty] at hmem
    simp at hmem
  · have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hDempty
    set M : Finset ℝ := D.image (fun pq : P × P => dist pq.1 pq.2) with hM
    have hMne : M.Nonempty := hDne.image _
    have hpos : ∀ x ∈ M, 0 < x := by
      intro x hx
      rw [hM] at hx
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hx
      exact dist_pos.mpr (Finset.mem_filter.mp hpq).2
    have hmin : 0 < M.min' hMne := hpos _ (Finset.min'_mem M hMne)
    refine ⟨M.min' hMne / 4, by linarith, ?_⟩
    intro p hp q hq hpq
    have hmem : dist p q ∈ M := by
      rw [hM]
      refine Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
    have hle : M.min' hMne ≤ dist p q := Finset.min'_le M (dist p q) hmem
    linarith

/-- **The balanced reading implies the spec**: the balance of the groups is extra,
the specification only asks for the `k` distinct points. -/
theorem goalBalanced_imp_goal {k m : ℕ} {c : ℕ → Config n} (h : GoalBalanced k m c) :
    Goal k c := by
  obtain ⟨T, hbal, hstay⟩ := h
  obtain ⟨hcard, -⟩ := hbal
  exact ⟨T, hcard, hstay⟩

/-- **The balanced reading implies the goal of the paper**: if the robots occupy
exactly `k` distinct points, each carrying exactly `m` robots, and they stay
there, then they form `k` groups of `m` robots that are within `ε` of one another
for every `ε > 0` (they are at the same point), and the groups are more than
`2η` apart for a suitable `η > 0` (the `k` points are distinct). -/
theorem goalBalanced_imp_goalPartition {k m : ℕ} {c : ℕ → Config n} (hm : 0 < m)
    (h : GoalBalanced k m c) : GoalPartition k m c := by
  obtain ⟨T, hbal, hstay⟩ := h
  obtain ⟨hcard, hcounts⟩ := hbal
  obtain ⟨η, hη, hsep⟩ := exists_separation (occupied (c T))
  refine ⟨η, hη, ?_⟩
  have e : {p // p ∈ occupied (c T)} ≃ Fin k :=
    Fintype.equivFinOfCardEq (α := {p // p ∈ occupied (c T)}) (by
      have hcard' : Fintype.card {p // p ∈ occupied (c T)} = (occupied (c T)).card :=
        Fintype.card_coe (occupied (c T))
      rw [hcard']
      exact hcard)
  have hmem : ∀ i : Fin n, c T i ∈ occupied (c T) := by
    intro i
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  set g : Fin n → Fin k := fun i => e ⟨c T i, hmem i⟩ with hg
  have hval : ∀ (j : Fin k) (i : Fin n), g i = j → c T i = (e.symm j).val := by
    intro j i hgj
    have hgj' : e ⟨c T i, hmem i⟩ = j := by
      rw [hg] at hgj
      exact hgj
    have h' : (⟨c T i, hmem i⟩ : {p // p ∈ occupied (c T)}) = e.symm j :=
      e.injective (hgj'.trans (e.apply_symm_apply j).symm)
    exact congrArg Subtype.val h'
  have hval' : ∀ (i i' : Fin n), g i = g i' → c T i = c T i' := by
    intro i i' h
    have h' : e ⟨c T i, hmem i⟩ = e ⟨c T i', hmem i'⟩ := by
      rw [hg] at h
      exact h
    have h'' : (⟨c T i, hmem i⟩ : {p // p ∈ occupied (c T)}) =
        (⟨c T i', hmem i'⟩ : {p // p ∈ occupied (c T)}) := e.injective h'
    exact congrArg Subtype.val h''
  have hgj : ∀ j : Fin k, group g j = Finset.univ.filter (fun i => c T i = (e.symm j).val) := by
    intro j
    ext i
    simp only [group, Finset.mem_filter, Finset.mem_univ, true_and, g]
    constructor
    · intro h
      exact hval j i h
    · intro h
      have h' : (⟨c T i, hmem i⟩ : {p // p ∈ occupied (c T)}) = e.symm j := Subtype.ext h
      rw [h']
      exact e.apply_symm_apply j
  have hcardj : ∀ j : Fin k, (group g j).card = m := by
    intro j
    rw [hgj j]
    exact hcounts (e.symm j).val (e.symm j).property
  refine ⟨g, ⟨hcardj, ?_⟩, ?_, ?_⟩
  · -- every group is used
    intro j
    rw [← Finset.card_pos]
    exact hcardj j ▸ hm
  · -- the robots of one group get arbitrarily close to one another
    intro ε hε
    refine ⟨T, ?_⟩
    intro t ht i i' hgi
    have heq : c T i = c T i' := hval' i i' hgi
    rw [congrFun (hstay t ht) i, congrFun (hstay t ht) i', heq]
    simp [dist_self]
    exact hε
  · -- the groups stay more than `2η` apart
    refine ⟨T, ?_⟩
    intro t ht j j' hjj' i hi i' hi'
    have hgi : g i = j := (Finset.mem_filter.mp hi).2
    have hgi' : g i' = j' := (Finset.mem_filter.mp hi').2
    have h1 : c T i = (e.symm j).val := hval j i hgi
    have h2 : c T i' = (e.symm j').val := hval j' i' hgi'
    have hne : (e.symm j).val ≠ (e.symm j').val := fun h =>
      hjj' (e.symm.injective (Subtype.ext h))
    rw [congrFun (hstay t ht) i, congrFun (hstay t ht) i', h1, h2]
    exact hsep (e.symm j).val (e.symm j).property (e.symm j').val (e.symm j').property hne

/-- **The goal of the paper is the converging reading**, with the separation
constant existentially quantified: this is how the two are related. -/
theorem goalPartition_iff_goalConverging {k m : ℕ} {c : ℕ → Config n} :
    GoalPartition k m c ↔ ∃ η > 0, GoalConverging k m η c := Iff.rfl

/-- **The converging reading is monotone in the separation constant**: a smaller
separation is easier to achieve, so a solution for a separation `η` is a solution
for every `η' ≤ η`.  The separation constant of the paper is a constant of the
*instance* -- `η = ½ min_{i ≠ j} dist(CH_i[t₀], CH_j[t₀])` -- and the model layer
may pick it as small as it likes; `GoalPartition` asks for a positive one. -/
theorem goalConverging_mono {k m : ℕ} {c : ℕ → Config n} {η η' : ℝ}
    (h : GoalConverging k m η c) (hη : η' ≤ η) :
    GoalConverging k m η' c := by
  obtain ⟨g, hbal, hprox, hsep⟩ := h
  refine ⟨g, hbal, hprox, ?_⟩
  obtain ⟨T, hT⟩ := hsep
  refine ⟨T, ?_⟩
  intro t ht j j' hjj' i hi i' hi'
  have h2 : 2 * η' ≤ 2 * η := by linarith
  exact h2.trans_lt (hT t ht j j' hjj' i hi i' hi')

/-! ## The goal under crash faults

[Efrima2009Partition], §1 (p.1357): "In a faulty setting in which `f̂ ≤ f` robots
crash, all the non-faulty robots are required to converge into `k` subsets.  Each
subset must be of size greater than `max{m − f̂, 0}` and smaller than `m + 1`.  Note
that in case `f ≥ m`, fewer than `k` actual subsets may be formed since some subsets
may be empty."  The strict "greater than" contradicts the remark that a subset may be
empty; the reading taken here (accepted in the ruling of hub task 270) is
`m − f̂ ≤ |S_i ∩ correct| ≤ m`, with `f̂ = n − |correct|` the number of crashed robots
(natural subtraction, so the lower bound is `max{m − f̂, 0}`).

| reading | the goal |
|---|---|
| `GoalConvergingFaulty k m correct η` | a split `g` of the robots into `k` subsets, every subset holding between `m − f̂` and `m` correct robots; the correct robots of one subset converge, and the correct robots of different subsets stay more than `2η` apart |
| `GoalPartitionFaulty k m correct` | the same for some `η > 0` |

The crashed robots are free: they are neither required to converge nor kept apart.
These goals are the documented **target** of the crash branch of the family's goal
(`Assemble/Plane/Assumptions/Family/KGrouping/Goal.lean`, not changed here: that
change belongs to the follow-up task "k-grouping/equal-groups model").  With no crash
they are `GoalConverging` and `GoalPartition` (`goalConvergingFaulty_univ_iff`,
`goalPartitionFaulty_univ_iff`, for `0 < m`), and the fault-free goals imply them for
every set of correct robots (`goalConverging_imp_faulty`,
`goalPartition_imp_faulty`). -/

/-- **Converging groups under crashes**, for a fixed separation `η`: a split `g` of the
robots into `k` subsets such that every subset holds between `m − f̂` and `m` correct
robots (`f̂ = n − |correct|`), the correct robots of one subset get arbitrarily close
to one another, and the correct robots of different subsets stay more than `2η` apart
([Efrima2009Partition], §1, p.1357). -/
def GoalConvergingFaulty (k m : ℕ) (correct : Finset (Fin n)) (η : ℝ)
    (c : ℕ → Config n) : Prop :=
  ∃ g : Fin n → Fin k,
    (∀ j : Fin k, m - (n - correct.card) ≤ (group g j ∩ correct).card ∧
      (group g j ∩ correct).card ≤ m) ∧
    (∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ i ∈ correct, ∀ i' ∈ correct, g i = g i' →
      dist (c t i) (c t i') < ε) ∧
    (∃ T, ∀ t ≥ T, ∀ j j' : Fin k, j ≠ j' →
      ∀ i ∈ group g j ∩ correct, ∀ i' ∈ group g j' ∩ correct, 2 * η < dist (c t i) (c t i'))

/-- **Partitioning under crashes**: `GoalConvergingFaulty` for some fixed `η > 0`, the
requirement of [Efrima2009Partition], §1 (p.1357) on the non-faulty robots. -/
def GoalPartitionFaulty (k m : ℕ) (correct : Finset (Fin n)) (c : ℕ → Config n) : Prop :=
  ∃ η > 0, GoalConvergingFaulty k m correct η c

/-- With no crashed robot (and `0 < m`), the faulty reading is the fault-free one. -/
theorem goalConvergingFaulty_univ_iff {k m : ℕ} {η : ℝ} {c : ℕ → Config n} (hm : 0 < m) :
    GoalConvergingFaulty k m Finset.univ η c ↔ GoalConverging k m η c := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  constructor
  · rintro ⟨g, hsize, hprox, hsep⟩
    have hsz : ∀ j, (group g j).card = m := by
      intro j
      have := hsize j
      rw [Finset.inter_univ, hcard, Nat.sub_self, Nat.sub_zero] at this
      omega
    refine ⟨g, ⟨hsz, fun j => Finset.card_pos.mp (by rw [hsz j]; exact hm)⟩, ?_, ?_⟩
    · intro ε hε
      obtain ⟨T, hT⟩ := hprox ε hε
      exact ⟨T, fun t ht i i' h => hT t ht i (Finset.mem_univ _) i' (Finset.mem_univ _) h⟩
    · obtain ⟨T, hT⟩ := hsep
      refine ⟨T, fun t ht j j' hjj' i hi i' hi' => ?_⟩
      exact hT t ht j j' hjj' i (by simpa using hi) i' (by simpa using hi')
  · rintro ⟨g, ⟨hsz, -⟩, hprox, hsep⟩
    refine ⟨g, fun j => ?_, ?_, ?_⟩
    · rw [Finset.inter_univ, hcard, Nat.sub_self, Nat.sub_zero, hsz j]
      exact ⟨le_rfl, le_rfl⟩
    · intro ε hε
      obtain ⟨T, hT⟩ := hprox ε hε
      exact ⟨T, fun t ht i _ i' _ h => hT t ht i i' h⟩
    · obtain ⟨T, hT⟩ := hsep
      refine ⟨T, fun t ht j j' hjj' i hi i' hi' => ?_⟩
      exact hT t ht j j' hjj' i (Finset.mem_inter.mp hi).1 i' (Finset.mem_inter.mp hi').1

/-- With no crashed robot (and `0 < m`), partitioning under crashes is partitioning. -/
theorem goalPartitionFaulty_univ_iff {k m : ℕ} {c : ℕ → Config n} (hm : 0 < m) :
    GoalPartitionFaulty k m Finset.univ c ↔ GoalPartition k m c := by
  unfold GoalPartitionFaulty GoalPartition
  constructor
  · rintro ⟨η, hη, h⟩
    exact ⟨η, hη, (goalConvergingFaulty_univ_iff hm).mp h⟩
  · rintro ⟨η, hη, h⟩
    exact ⟨η, hη, (goalConvergingFaulty_univ_iff hm).mpr h⟩

/-- The fault-free goal implies the faulty one, for every set of correct robots: a
subset of `m` robots loses at most the `f̂ = n − |correct|` crashed ones. -/
theorem goalConverging_imp_faulty {k m : ℕ} {η : ℝ} {c : ℕ → Config n}
    (correct : Finset (Fin n)) (h : GoalConverging k m η c) :
    GoalConvergingFaulty k m correct η c := by
  obtain ⟨g, ⟨hsz, -⟩, hprox, hsep⟩ := h
  refine ⟨g, fun j => ?_, ?_, ?_⟩
  · have hsplit := Finset.card_inter_add_card_sdiff (group g j) correct
    have hsub : (group g j \ correct).card ≤ (Finset.univ \ correct).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
    have hcompl : (Finset.univ \ correct).card = n - correct.card := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin]
    rw [hsz j] at hsplit
    omega
  · intro ε hε
    obtain ⟨T, hT⟩ := hprox ε hε
    exact ⟨T, fun t ht i _ i' _ hii' => hT t ht i i' hii'⟩
  · obtain ⟨T, hT⟩ := hsep
    refine ⟨T, fun t ht j j' hjj' i hi i' hi' => ?_⟩
    exact hT t ht j j' hjj' i (Finset.mem_inter.mp hi).1 i' (Finset.mem_inter.mp hi').1

/-- Partitioning implies partitioning under crashes, for every set of correct robots. -/
theorem goalPartition_imp_faulty {k m : ℕ} {c : ℕ → Config n}
    (correct : Finset (Fin n)) (h : GoalPartition k m c) :
    GoalPartitionFaulty k m correct c := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, goalConverging_imp_faulty correct h⟩

/-! ## The instance of the family -/

/-- An **instance** of `k-grouping`: `n` robots, the number `k` of groups they
must form, and the configuration they start in.  The robots start at **distinct**
points: the *non-overlap* assumption of [Efrima2009Partition], §1 ("No two
robots have the same initial position"). -/
structure Instance (n : ℕ) where
  /-- the initial configuration of the robots -/
  start : Config n
  /-- the number of groups the robots must form -/
  groups : ℕ
  /-- the *non-overlap* assumption: no two robots start at the same point -/
  distinct : Function.Injective start

/-- The **goal of an instance**: the run starts at the configuration of the
instance, and the robots form the `k` groups of the instance, each of them of
`n / k` robots ([Efrima2009Partition], §1: "We assume that `n` is divisible by
`k` and define `m = n/k`"). -/
def Instance.goal (inst : Instance n) (c : ℕ → Config n) : Prop :=
  c 0 = inst.start ∧ GoalPartition inst.groups (n / inst.groups) c

/-- **The class of instances of [Efrima2009Partition], Proposition 3.3** ("deterministic,
`k > 1`"): more than one group, each of at least two robots, and `k` divides `n` (the paper's
standing assumption, "`n` is divisible by `k`").  With `k = n` every group is one robot and the
start, at distinct points, is already a partition, so the class excludes it; with `k = 1` the
task is gathering.  This is the class the generated obligations
`obligation_lb_Efrima2009Partition_no_compass_0` and `obligation_optimal_time_no_compass`
take as their parameter `instances` (`INSTANCE_CLASS` of `scripts/formalize.py`, 6 Nov 2026);
the proposition is proved for it outside the generated models
(`Variants.KGrouping.NoCompass.no_compass_unsolvable`: `1 < k`, `k < n`, `k ∣ n`). -/
def Instance.ManyGroups (inst : Instance n) : Prop :=
  1 < inst.groups ∧ inst.groups < n ∧ inst.groups ∣ n

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- **The goal of the family**, read on the positions of the robots in an
execution of a Look–Compute–Move system whose positions are points of the plane.
The hypothesis `hpos` says that the positions of the system are points of the
plane; for the plane's own system (`Plane.planeSystem`, in `Plane/LCM.lean`) it
holds by definition, and the goal layer does not depend on that file. -/
def ExecGoal {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (k m : ℕ) (hpos : sys.Pos = P) : Prop :=
  GoalPartition k m (fun t i => Eq.mpr hpos.symm ((e.conf t i).1.1))

/-! ## The measures -/

/-- The **grouping time**: the first round in which the robots occupy exactly `k`
distinct points.  This is the survey's `time` measure for the round-based
schedulers ("rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done",
`data/problems/k-grouping.json`, §measures). -/
noncomputable abbrev GroupingTime (k : ℕ) (c : ℕ → Config n)
    (h : ∃ t, (occupied (c t)).card = k) : ℕ :=
  Measures.firstTime (P := fun cfg : Config n => (occupied cfg).card = k) (c := c) h

/-- In the round of the grouping time the robots occupy exactly `k` distinct
points. -/
theorem groupingTime_spec {k : ℕ} {c : ℕ → Config n} {h : ∃ t, (occupied (c t)).card = k} :
    (occupied (c (GroupingTime k c h))).card = k :=
  Measures.firstTime_spec (P := fun cfg : Config n => (occupied cfg).card = k) (c := c) (h := h)

/-- The grouping time is the *least* round in which the robots occupy exactly `k`
distinct points. -/
theorem groupingTime_le {k : ℕ} {c : ℕ → Config n} {h : ∃ t, (occupied (c t)).card = k}
    {t : ℕ} (ht : (occupied (c t)).card = k) : GroupingTime k c h ≤ t :=
  Measures.firstTime_le (P := fun cfg : Config n => (occupied cfg).card = k) (c := c) (h := h) ht

/-- The **converging time**: for a fixed split of the robots into `k` groups and a
fixed tolerance `ε`, the first round in which the robots of one group are all
within `ε` of one another.  This is the survey's `time` measure read on the
*converging* goal of [Efrima2009Partition]: the robots of a group need not
arrive, but they are arbitrarily close to one another from some round on, so the
time is indexed by the tolerance. -/
noncomputable abbrev ConvergingTime (g : Fin n → Fin k) (ε : ℝ) (c : ℕ → Config n)
    (h : ∃ t, ∀ i i' : Fin n, g i = g i' → dist (c t i) (c t i') < ε) : ℕ :=
  Measures.firstTime (P := fun cfg : Config n => ∀ i i' : Fin n, g i = g i' → dist (cfg i) (cfg i') < ε)
    (c := c) h

/-- In the round of the converging time the robots of one group are within `ε` of
one another. -/
theorem convergingTime_spec {k : ℕ} {g : Fin n → Fin k} {ε : ℝ} {c : ℕ → Config n}
    {h : ∃ t, ∀ i i' : Fin n, g i = g i' → dist (c t i) (c t i') < ε} :
    ∀ i i' : Fin n, g i = g i' →
      dist (c (ConvergingTime g ε c h) i) (c (ConvergingTime g ε c h) i') < ε :=
  Measures.firstTime_spec (P := fun cfg : Config n => ∀ i i' : Fin n, g i = g i' → dist (cfg i) (cfg i') < ε) (c := c) (h := h)

/-- The converging time is the *least* round in which the robots of one group are
within `ε` of one another. -/
theorem convergingTime_le {k : ℕ} {g : Fin n → Fin k} {ε : ℝ} {c : ℕ → Config n}
    {h : ∃ t, ∀ i i' : Fin n, g i = g i' → dist (c t i) (c t i') < ε}
    {t : ℕ} (ht : ∀ i i' : Fin n, g i = g i' → dist (c t i) (c t i') < ε) :
    ConvergingTime g ε c h ≤ t :=
  Measures.firstTime_le (P := fun cfg : Config n => ∀ i i' : Fin n, g i = g i' → dist (cfg i) (cfg i') < ε) (c := c) (h := h) ht

/-- **The converging goal gives a converging time for every tolerance**: from some
round on, the robots of one group are within `ε` of one another.  This is the time
measure of the paper's algorithms, which converge and need not arrive. -/
theorem goalConverging_has_convergingTime {k m : ℕ} {η ε : ℝ} {c : ℕ → Config n}
    (hε : 0 < ε) (h : GoalConverging k m η c) :
    ∃ g : Fin n → Fin k, ∃ t : ℕ, ∀ i i' : Fin n, g i = g i' →
      dist (c t i) (c t i') < ε := by
  obtain ⟨g, _, hprox, _⟩ := h
  obtain ⟨T, hT⟩ := hprox ε hε
  exact ⟨g, T, hT T le_rfl⟩

/-- The number of colours of the light of an **oblivious** robot: the light is the
unit type, which has one colour.  The survey counts *no* colour for an oblivious
robot ("0 colours", `data/problems/k-grouping.json`), and the model layer
reports the survey's count. -/
theorem colours_oblivious : Common.colours (L := Unit) = 1 :=
  Common.colours_unit

/-- The number of colours of a light with `c` colours. -/
theorem colours_of_light {c : ℕ} {sys : System (Fin n)} (h : Common.Colours c sys)
    [Fintype sys.Light] : Common.colours (L := sys.Light) = c :=
  Common.colours_of_Colours h

/-! ## The defaults of the family -/

/-- The **axes** of the model `mobile-robots-in-the-plane`: the names of the axes
of `data/models/mobile-robots-in-the-plane.json`, in the order the survey records
them. -/
def planeAxes : List String :=
  ["body", "visibility", "opacity", "faults", "scheduler", "memory", "frames",
    "movement", "multiplicity", "algorithm", "ids"]

/-- The **level-0 value** of every axis of the model `mobile-robots-in-the-plane`:
the value that assumes nothing (`data/models/mobile-robots-in-the-plane.json`,
`axes`).  These are the values the axes that a variant of the family does not
record take -- except for the multiplicity detection, which the paper's model
fixes at *strong*. -/
def planeDefaults : Formalization.Assumptions :=
  [("body", "fat"), ("visibility", "limited"), ("opacity", "opaque"),
    ("faults", "byzantine"), ("scheduler", "async"), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **assumptions of the variant `equal-groups`**, the standard one: the ones
the survey records for it, completed by the level-0 value of every axis it does
not record. -/
def equalGroupsAssumptions : Formalization.Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "crash"), ("scheduler", "async"), ("memory", "oblivious"),
    ("frames", "compass"), ("movement", "non-rigid"), ("multiplicity", "strong"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **assumptions of the variant `no-compass`**: the ones the survey records
for it -- the faults are `none` and the scheduler is FSYNC -- completed by the
level-0 value of every axis it does not record; in particular the robots have no
agreement on their local coordinate systems (`frames` = `none`). -/
def noCompassAssumptions : Formalization.Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "none"), ("scheduler", "fsync"), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "strong"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **assumptions of the variant `randomized-ssync`**: the ones the survey
records for it -- the scheduler is SSYNC and the algorithm is randomised --
completed by the level-0 value of every axis it does not record. -/
def randomizedSSyncAssumptions : Formalization.Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "crash"), ("scheduler", "ssync"), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "strong"),
    ("algorithm", "randomized"), ("ids", "anonymous")]

/-- The **default assumptions** of the family `k-grouping`: the assumptions of the
**standard** variant `equal-groups` -- the one the survey marks `standard`
(`data/problems/k-grouping.json`) -- that is, the survey's `standard` values
together with the value of every axis the standard variant does not record. -/
def defaultAssumptions : Formalization.Assumptions := equalGroupsAssumptions

/-- The **axes the standard variant does not record**, with the value each of them
takes in a k-grouping.  The survey's data records no *ignored* axis for this
family (`ignore_axes` is empty): every axis of the model means something for a
k-grouping. -/
def unrecordedAxes : Formalization.Assumptions :=
  [("scheduler", "async"), ("memory", "oblivious"), ("movement", "non-rigid"),
    ("multiplicity", "strong"), ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **axes the family ignores**: none.  The survey's data records the empty
list for `data/problems/k-grouping.json`, `ignore_axes`: every axis of the model
means something for a k-grouping, and the axes a variant does not fix take the
level-0 value of the axis. -/
def ignoredAxes : List String := []

/-- The assumptions the **statement of the family** fixes, and that the survey's
data does not record: the **strong multiplicity detection** of [Efrima2009Partition],
§1 ("a robot can tell the number of robots residing in the same point").  The
survey's results list it among their assumptions. -/
def fixedAssumptions : Formalization.Assumptions := [("multiplicity", "strong")]

/-- The **axes** a list of assumptions records: the first components of its pairs. -/
def recordedAxes (a : Formalization.Assumptions) : List String := a.map Prod.fst

/-- Every axis of the model has a value in a list of assumptions whose axes are
the axes of the model: the value is the one the list gives to that axis. -/
theorem exists_value_of_same_axes {l : Formalization.Assumptions}
    (hkeys : l.map Prod.fst = planeAxes) {a : String} (ha : a ∈ planeAxes) :
    ∃ v, (a, v) ∈ l := by
  obtain ⟨p, hp, hpa⟩ := List.mem_map.mp (hkeys ▸ ha)
  rcases p with ⟨k, v⟩
  have hka : k = a := hpa
  subst k
  exact ⟨v, hp⟩

/-- **Every axis of the model has a value** in the default assumptions. -/
theorem defaultAssumptions_has_every_axis :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ defaultAssumptions := by
  intro a ha
  exact exists_value_of_same_axes (l := defaultAssumptions) (by rfl) ha

/-- **Every axis of the model has a value** in the assumptions of the variant
`equal-groups`. -/
theorem equalGroupsAssumptions_has_every_axis :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ equalGroupsAssumptions := by
  intro a ha
  exact exists_value_of_same_axes (l := equalGroupsAssumptions) (by rfl) ha

/-- **Every axis of the model has a value** in the assumptions of the variant
`no-compass`. -/
theorem noCompassAssumptions_has_every_axis :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ noCompassAssumptions := by
  intro a ha
  exact exists_value_of_same_axes (l := noCompassAssumptions) (by rfl) ha

/-- **Every axis of the model has a value** in the assumptions of the variant
`randomized-ssync`. -/
theorem randomizedSSyncAssumptions_has_every_axis :
    ∀ a ∈ planeAxes, ∃ v, (a, v) ∈ randomizedSSyncAssumptions := by
  intro a ha
  exact exists_value_of_same_axes (l := randomizedSSyncAssumptions) (by rfl) ha

/-- The default assumptions of the family record nothing on the axes the family
ignores: those are fixed by the family's statement, not by the variant. -/
theorem defaultAssumptions_no_ignored_axis :
    ∀ p ∈ defaultAssumptions, p.1 ∉ ignoredAxes := by
  intro p hp
  simp [ignoredAxes]

/-- The axes the family ignores are not among the axes of the model: the family
ignores no axis at all. -/
theorem ignoredAxes_no_axis : ∀ a ∈ ignoredAxes, a ∉ planeAxes := by
  simp [ignoredAxes]

/-! ## Sanity: the goals can be met -/

/-- The **origin** of the plane. -/
def origin : P := !₂[0, 0]

/-- The point two units to the east of the origin. -/
def east2 : P := !₂[2, 0]

/-- The distance between the origin and the point `d` units to the east of it. -/
private theorem dist_origin_east (d : ℝ) : dist (!₂[0, 0] : P) (!₂[d, 0] : P) = |d| := by
  have h2 : dist (!₂[0, 0] : P) (!₂[d, 0] : P) ^ 2 = (d : ℝ) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[0, 0] : P) (!₂[d, 0] : P) := dist_nonneg
  nlinarith [sq_abs d, abs_nonneg d,
    sq_nonneg (dist (!₂[0, 0] : P) (!₂[d, 0] : P) - |d|)]

/-- The distance between the origin and the point two units to the east of it. -/
theorem dist_origin_east2 : dist origin east2 = 2 := by
  show dist (!₂[0, 0] : P) (!₂[2, 0] : P) = 2
  rw [dist_origin_east, abs_of_nonneg (by norm_num)]

/-- The origin and the point two units to the east of it are two different points. -/
theorem origin_ne_east2 : origin ≠ east2 := by
  intro h
  have hd : dist origin east2 = 0 := by rw [h, dist_self]
  rw [dist_origin_east2] at hd
  norm_num at hd

/-- **Two robots, one at the origin and one two units to the east of it**: the
trivial instance of the family, with `k = 2` groups of one robot each. -/
def twoRobots : Config 2 := fun i => if i.val = 0 then origin else east2

/-- Robot `0` of the trivial instance stands at the origin. -/
theorem twoRobots_zero : twoRobots (0 : Fin 2) = origin := by
  simp [twoRobots]

/-- Robot `1` of the trivial instance stands two units to the east of the origin. -/
theorem twoRobots_one : twoRobots (1 : Fin 2) = east2 := by
  simp [twoRobots]

/-- Robot `0` of the trivial instance does not stand at the eastern point. -/
theorem twoRobots_zero_ne : twoRobots (0 : Fin 2) ≠ east2 := by
  rw [twoRobots_zero]
  exact origin_ne_east2

/-- Robot `1` of the trivial instance does not stand at the origin. -/
theorem twoRobots_one_ne : twoRobots (1 : Fin 2) ≠ origin := by
  rw [twoRobots_one]
  exact Ne.symm origin_ne_east2

/-- The two robots of the trivial instance stand at two different points. -/
theorem twoRobots_injective : Function.Injective twoRobots := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [twoRobots] at hij
  · rfl
  · exact (origin_ne_east2 hij).elim
  · exact (origin_ne_east2 hij.symm).elim
  · rfl

/-- The trivial instance is a valid one: the two robots start at distinct points. -/
def twoRobots_instance : Instance 2 :=
  { start := twoRobots, groups := 2, distinct := twoRobots_injective }

/-- A run in which every robot stands at `p` for ever. -/
def stayAt (p : P) : ℕ → Config n := fun _ _ => p

/-- A run in which the two robots of the trivial instance stand still. -/
def stillTwo : ℕ → Config 2 := constRun twoRobots

/-- The two robots of the trivial instance stand at two distinct points, so they
occupy exactly two points. -/
theorem occupied_twoRobots : (occupied twoRobots).card = 2 := by
  have h := Finset.card_image_of_injective (Finset.univ : Finset (Fin 2)) twoRobots_injective
  simpa [occupied] using h

/-- The number of robots of the trivial instance that stand at the origin. -/
theorem robotsAt_twoRobots_origin : robotsAt twoRobots origin = 1 := by
  have h : Finset.univ.filter (fun i : Fin 2 => twoRobots i = origin) = {0} := by
    ext i
    fin_cases i <;> simp [twoRobots_zero, twoRobots_one_ne]
  rw [robotsAt, h]
  simp

/-- The number of robots of the trivial instance that stand at the eastern point. -/
theorem robotsAt_twoRobots_east2 : robotsAt twoRobots east2 = 1 := by
  have h : Finset.univ.filter (fun i : Fin 2 => twoRobots i = east2) = {1} := by
    ext i
    fin_cases i <;> simp [twoRobots_zero_ne, twoRobots_one]
  rw [robotsAt, h]
  simp

/-- **The two robots of the trivial instance form two groups of one robot each**:
they occupy exactly two points, and each of them carries one robot. -/
theorem balancedGroups_twoRobots : BalancedGroups 2 1 twoRobots := by
  refine ⟨occupied_twoRobots, ?_⟩
  intro p hp
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (by rw [occupied] at hp; exact hp)
  fin_cases i
  · have hp' : p = origin := hi.symm
    subst hp'
    exact robotsAt_twoRobots_origin
  · have hp' : p = east2 := hi.symm
    subst hp'
    exact robotsAt_twoRobots_east2

/-- **The goal of the family is satisfiable**: the two robots of the trivial
instance occupy exactly `k = 2` distinct points and stay there. -/
theorem goal_twoRobots : Goal 2 (stillTwo) :=
  ⟨0, occupied_twoRobots, fun _ _ => rfl⟩

/-- **The goal of the family with equal groups is satisfiable**: the two robots of
the trivial instance form two groups of one robot each. -/
theorem goalBalanced_twoRobots : GoalBalanced 2 1 (stillTwo) := by
  refine ⟨0, ?_, fun t _ => rfl⟩
  have h : stillTwo 0 = twoRobots := rfl
  rw [h]
  exact balancedGroups_twoRobots

/-- The number of robots in the group `j` of the trivial split: one. -/
theorem group_id_card (j : Fin 2) : (group (fun i : Fin 2 => i) j).card = 1 := by
  have h : Finset.univ.filter (fun i : Fin 2 => (fun i : Fin 2 => i) i = j) = {j} := by
    ext i
    fin_cases i <;> simp
  show (Finset.univ.filter (fun i : Fin 2 => (fun i : Fin 2 => i) i = j)).card = 1
  rw [h]
  simp

/-- Every group of the trivial split is used. -/
theorem group_id_nonempty (j : Fin 2) : (group (fun i : Fin 2 => i) j).Nonempty := by
  rw [← Finset.card_pos]
  have h := group_id_card j
  omega

/-- The two robots of the trivial instance are two units apart. -/
theorem dist_stillTwo (t : ℕ) : dist (stillTwo t 0) (stillTwo t 1) = 2 := by
  have h0 : stillTwo t 0 = origin := by
    show twoRobots 0 = origin
    exact twoRobots_zero
  have h1 : stillTwo t 1 = east2 := by
    show twoRobots 1 = east2
    exact twoRobots_one
  rw [h0, h1, dist_origin_east2]

/-- Two *different* robots of the trivial instance are two units apart. -/
theorem twoRobots_dist (i i' : Fin 2) (h : i ≠ i') :
    dist (twoRobots i) (twoRobots i') = 2 := by
  have hival : i.val = 0 ∨ i.val = 1 := by omega
  have hival' : i'.val = 0 ∨ i'.val = 1 := by omega
  rcases hival with hi | hi <;> rcases hival' with hi' | hi'
  · have h1 : i = 0 := Fin.ext hi
    have h2 : i' = 0 := Fin.ext hi'
    exact absurd (h1 ▸ h2.symm) h
  · have h1 : i = 0 := Fin.ext hi
    have h2 : i' = 1 := Fin.ext hi'
    subst h1
    subst h2
    rw [twoRobots_zero, twoRobots_one, dist_origin_east2]
  · have h1 : i = 1 := Fin.ext hi
    have h2 : i' = 0 := Fin.ext hi'
    subst h1
    subst h2
    rw [twoRobots_one, twoRobots_zero, dist_comm, dist_origin_east2]
  · have h1 : i = 1 := Fin.ext hi
    have h2 : i' = 1 := Fin.ext hi'
    exact absurd (h1 ▸ h2.symm) h

/-- Two *different* robots of the trivial instance are two units apart. -/
theorem dist_stillTwo_ne (t : ℕ) (i i' : Fin 2) (h : i ≠ i') :
    dist (stillTwo t i) (stillTwo t i') = 2 := by
  show dist (twoRobots i) (twoRobots i') = 2
  exact twoRobots_dist i i' h

/-- **The converging reading is satisfiable**: the two robots of the trivial
instance form two groups of one robot each, and the two groups are more than
`2η = 1` apart. -/
theorem goalConverging_twoRobots : GoalConverging 2 1 (1 / 2) (stillTwo) := by
  refine ⟨fun i => i, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    exact group_id_card j
  · intro j
    exact group_id_nonempty j
  · intro ε hε
    refine ⟨0, ?_⟩
    intro t _ i i' hii
    have : i = i' := Fin.ext (congrArg Fin.val hii)
    subst this
    simp [dist_self]
    exact hε
  · refine ⟨0, ?_⟩
    intro t _ j j' hjj' i hi i' hi'
    have hij : i = j := (Finset.mem_filter.mp hi).2
    have hij' : i' = j' := (Finset.mem_filter.mp hi').2
    have hne : i ≠ i' := fun h => hjj' (hij ▸ hij' ▸ h)
    rw [dist_stillTwo_ne t i i' hne]
    norm_num

/-- **The goal of the paper is satisfiable**: the two robots of the trivial
instance form two groups of one robot each, and the two groups are more than
`2η = 1` apart. -/
theorem goalPartition_twoRobots : GoalPartition 2 1 (stillTwo) :=
  ⟨1 / 2, by norm_num, goalConverging_twoRobots⟩

/-- **The goal of the variant `equal-groups` is satisfiable**. -/
theorem goalEqualGroups_twoRobots : GoalEqualGroups 2 1 (stillTwo) :=
  goalPartition_twoRobots

/-- **The goal of the variant `no-compass` is satisfiable**. -/
theorem goalNoCompass_twoRobots : GoalNoCompass 2 1 (stillTwo) :=
  goalPartition_twoRobots

/-- **The goal of the variant `randomized-ssync` is satisfiable**. -/
theorem goalRandomizedSSync_twoRobots : GoalRandomizedSSync 2 1 (stillTwo) :=
  goalPartition_twoRobots

/-! ## Sanity: the goals are not trivially true -/

/-- A run in which the two robots stand at the **same** point for ever. -/
def togetherRun : ℕ → Config 2 := fun _ _ => origin

/-- The two robots of `togetherRun` stand at the same point, so they never occupy
two distinct points. -/
theorem occupied_togetherRun (t : ℕ) : (occupied (togetherRun t)).card = 1 := by
  have h : Finset.univ.image (togetherRun t) = {origin} := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
      simp [togetherRun] at hi
      exact Finset.mem_singleton.mpr hi.symm
    · intro hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact Finset.mem_image.mpr ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩
  rw [occupied, h]
  simp

/-- **The goal of the family is not trivial**: two robots that stand at the same
point for ever never occupy `k = 2` distinct points. -/
theorem not_goal_of_togetherRun : ¬ Goal 2 togetherRun := by
  rintro ⟨T, hcard, -⟩
  have hcard' : (occupied (togetherRun T)).card = 2 := hcard
  have h := occupied_togetherRun T
  rw [h] at hcard'
  omega

/-- **The goal of the family with equal groups is not trivial**: two robots at the
same point occupy one point, not two. -/
theorem not_goalBalanced_of_togetherRun : ¬ GoalBalanced 2 1 togetherRun := by
  rintro ⟨T, hbal, -⟩
  obtain ⟨hcard, -⟩ := hbal
  have hcard' : (occupied (togetherRun T)).card = 2 := hcard
  have h := occupied_togetherRun T
  rw [h] at hcard'
  omega

/-- **The converging reading is not trivial**: two robots at the same point are
never more than `2η` apart, so they never form two separated groups. -/
theorem not_goalConverging_of_togetherRun {η : ℝ} (hη : 0 < η) :
    ¬ GoalConverging 2 1 η togetherRun := by
  rintro ⟨g, hbal, -, hsep⟩
  obtain ⟨T, hT⟩ := hsep
  obtain ⟨i, hi⟩ := hbal.2 0
  obtain ⟨i', hi'⟩ := hbal.2 1
  have hd : 2 * η < dist (togetherRun T i) (togetherRun T i') :=
    hT T le_rfl 0 1 (by decide) i hi i' hi'
  have e0 : togetherRun T i = origin := rfl
  have e1 : togetherRun T i' = origin := rfl
  rw [e0, e1, dist_self] at hd
  linarith

/-- **The goal of the paper is not trivial**: two robots at the same point are
never more than `2η` apart, so they never form two separated groups. -/
theorem not_goalPartition_of_togetherRun : ¬ GoalPartition 2 1 togetherRun := by
  rintro ⟨η, hη, h⟩
  exact not_goalConverging_of_togetherRun hη h

/-- **The goal of the variant `equal-groups` is not trivial**. -/
theorem not_goalEqualGroups_of_togetherRun : ¬ GoalEqualGroups 2 1 togetherRun :=
  not_goalPartition_of_togetherRun

/-- **The goal of the variant `no-compass` is not trivial**. -/
theorem not_goalNoCompass_of_togetherRun : ¬ GoalNoCompass 2 1 togetherRun :=
  not_goalPartition_of_togetherRun

/-- **The goal of the variant `randomized-ssync` is not trivial**. -/
theorem not_goalRandomizedSSync_of_togetherRun :
    ¬ GoalRandomizedSSync 2 1 togetherRun :=
  not_goalPartition_of_togetherRun

/-- **The goal of the family is not met by every run**. -/
theorem goal_not_trivial : ¬ (∀ c : ℕ → Config 2, Goal 2 c) :=
  fun h => not_goal_of_togetherRun (h togetherRun)

/-- **The goal of the paper is not met by every run**. -/
theorem goalPartition_not_trivial : ¬ (∀ c : ℕ → Config 2, GoalPartition 2 1 c) :=
  fun h => not_goalPartition_of_togetherRun (h togetherRun)

/-- **Three robots, two of which share a point**: the trivial instance of a
k-grouping with `k = 2` groups, in which the groups are *not* balanced. -/
def threeRobots : Config 3 := fun i => if i.val = 2 then east2 else origin

/-- The three robots of `threeRobots` occupy exactly two points. -/
theorem occupied_threeRobots : (occupied threeRobots).card = 2 := by
  have h : Finset.univ.image threeRobots = {origin, east2} := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
      fin_cases i <;> simp [threeRobots] at hi
      · rw [Finset.mem_insert]
        exact Or.inl hi.symm
      · rw [Finset.mem_insert]
        exact Or.inl hi.symm
      · rw [Finset.mem_insert]
        exact Or.inr (Finset.mem_singleton.mpr hi.symm)
    · intro hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_image.mpr ⟨(0 : Fin 3), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨(2 : Fin 3), Finset.mem_univ _, rfl⟩
  rw [occupied, h]
  simp [origin_ne_east2]

/-- **The balanced reading is stronger than the spec**: three robots of which two
share a point do occupy exactly `k = 2` points, but the groups are not balanced
(two robots at one point, one at the other). -/
theorem goal_of_threeRobots : Goal 2 (constRun threeRobots) :=
  ⟨0, occupied_threeRobots, fun _ _ => rfl⟩

/-- ... and the goal with equal groups is therefore not met by that run. -/
theorem not_goalBalanced_of_threeRobots : ¬ GoalBalanced 2 2 (constRun threeRobots) := by
  rintro ⟨T, hbal, -⟩
  obtain ⟨hcard, hcounts⟩ := hbal
  have hT : constRun threeRobots T = threeRobots := rfl
  have hmem : east2 ∈ occupied threeRobots := by
    rw [occupied]
    exact Finset.mem_image.mpr ⟨(2 : Fin 3), Finset.mem_univ _, rfl⟩
  have h1 := hcounts east2 (by rw [hT]; exact hmem)
  rw [hT] at h1
  have h2 : robotsAt threeRobots east2 = 1 := by
    have hh : Finset.univ.filter (fun i : Fin 3 => threeRobots i = east2) = {2} := by
      ext i
      fin_cases i <;> simp [threeRobots, origin_ne_east2]
    rw [robotsAt, hh]
    simp
  rw [h2] at h1
  omega

/-! ## The two readings differ: the robots need not arrive -/

/-- The **swap** of the two robots of the trivial instance: robot `0` goes to the
place of robot `1` and vice versa. -/
def swap (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩

/-- The swap sends robot `0` to the place of robot `1`. -/
theorem swap_zero : swap (0 : Fin 2) = 1 := by
  apply Fin.ext
  simp only [swap, Fin.val_zero, Fin.val_one]

/-- The swap sends robot `1` to the place of robot `0`. -/
theorem swap_one : swap (1 : Fin 2) = 0 := by
  apply Fin.ext
  simp only [swap, Fin.val_one, Fin.val_zero]

/-- The swap is injective: it sends the two robots of the trivial instance to two
different places. -/
theorem swap_injective : Function.Injective swap := by
  intro i j h
  have h' := congrArg Fin.val h
  simp only [swap] at h'
  have : i.val = j.val := by omega
  exact Fin.ext this

/-- A run in which the two robots of the trivial instance **exchange** their
places in every round: the robots never settle, and they are always two units
apart. -/
def swappingRun : ℕ → Config 2 :=
  fun t i => if t % 2 = 0 then twoRobots i else twoRobots (swap i)

/-- Two *different* robots of `swappingRun` are two units apart. -/
theorem dist_swappingRun_ne (t : ℕ) (i i' : Fin 2) (h : i ≠ i') :
    dist (swappingRun t i) (swappingRun t i') = 2 := by
  by_cases hpar : t % 2 = 0
  · have e0 : swappingRun t i = twoRobots i := by simp [swappingRun, hpar]
    have e1 : swappingRun t i' = twoRobots i' := by simp [swappingRun, hpar]
    rw [e0, e1]
    exact twoRobots_dist i i' h
  · have e0 : swappingRun t i = twoRobots (swap i) := by simp [swappingRun, hpar]
    have e1 : swappingRun t i' = twoRobots (swap i') := by simp [swappingRun, hpar]
    rw [e0, e1]
    exact twoRobots_dist (swap i) (swap i') (fun h' => h (swap_injective h'))

/-- **The two readings of the goal are different**: the robots of `swappingRun`
form two separated groups of one robot each -- each group holds a single robot,
so it is trivially within `ε` of itself, and the two groups are two units apart
-- but they never occupy two *fixed* points, so they never meet the strict
reading of the goal.  This is what the paper's algorithms achieve: the robots of a
group *converge*, they need not arrive
([Efrima2009Partition], §1: "The robots in each subset must converge"). -/
theorem goalPartition_of_swappingRun : GoalPartition 2 1 swappingRun := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  refine ⟨fun i => i, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    exact group_id_card j
  · intro j
    exact group_id_nonempty j
  · intro ε hε
    refine ⟨0, ?_⟩
    intro t _ i i' hii
    have : i = i' := Fin.ext (congrArg Fin.val hii)
    subst this
    simp [dist_self]
    exact hε
  · refine ⟨0, ?_⟩
    intro t _ j j' hjj' i hi i' hi'
    have hij : i = j := (Finset.mem_filter.mp hi).2
    have hij' : i' = j' := (Finset.mem_filter.mp hi').2
    have hne : i ≠ i' := fun h => hjj' (hij ▸ hij' ▸ h)
    rw [dist_swappingRun_ne t i i' hne]
    norm_num

/-- ... and the strict reading of the goal is not met by that run. -/
theorem not_goal_of_swappingRun : ¬ Goal 2 swappingRun := by
  rintro ⟨T, hcard, hstay⟩
  have h1 : swappingRun (T + 1) 0 = swappingRun T 0 := congrFun (hstay (T + 1) (by omega)) 0
  have hpar : T % 2 = 0 ∨ T % 2 = 1 := by omega
  rcases hpar with hT | hT
  · have hT1 : (T + 1) % 2 ≠ 0 := by
      rw [Nat.add_mod, hT]
      norm_num
    have e0 : swappingRun T 0 = origin := by simp [swappingRun, hT, twoRobots_zero]
    have e1 : swappingRun (T + 1) 0 = east2 := by
      simp [swappingRun, hT1, swap_zero, twoRobots_one]
    rw [e0] at h1
    rw [e1] at h1
    exact origin_ne_east2 h1.symm
  · have hT1 : (T + 1) % 2 = 0 := by
      rw [Nat.add_mod, hT]
    have e0 : swappingRun T 0 = east2 := by
      simp [swappingRun, hT, swap_zero, twoRobots_one]
    have e1 : swappingRun (T + 1) 0 = origin := by simp [swappingRun, hT1, twoRobots_zero]
    rw [e0] at h1
    rw [e1] at h1
    exact origin_ne_east2 h1

/-! ## The family with `k = 1` is gathering -/

/-- **Gathering is `k`-grouping with `k = 1`**: a single group of all the `n`
robots.  This is how the survey derives the family `gathering` from the family
`k-grouping` ("Gathering is its special case `k = 1`"). -/
theorem goal_one_imp_gathers {c : ℕ → Config n} [NeZero n] (h : Goal 1 c) :
    GathersPlane c :=
  Specs.formsGroups_one_iff_gathers c h

end
end MobilityMatters.Survey.KGrouping
