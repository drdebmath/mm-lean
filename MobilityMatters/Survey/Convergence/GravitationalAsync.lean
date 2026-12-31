module

public import MobilityMatters.Survey.Convergence.Models.Async
public import MobilityMatters.Survey.Convergence.Models.Assumptions.Async
public import MobilityMatters.Formalization.Claims.Convergence.Async
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Assemble.Plane.EventCycles
public import MobilityMatters.Theorems.CentreOfGravity.Bridge
public import MobilityMatters.Theorems.CentreOfGravity.Converges

@[expose] public section

/-!
# Go to COG converges under full ASYNC: the rows of the variant `async` of `convergence`

Hub task 136 (18 Nov 2026), part 2 of 2 (the abstract runs and the potential are in
`Theorems/CentreOfGravity/Hull.lean`, Lemmas 2.6-2.8 in `Theorems/CentreOfGravity/Round.lean`, subtask 338).  Since hub
task 6837 Theorem 2.9 on the abstract runs is in `Theorems/CentreOfGravity/Converges.lean`, and the reading of
event runs as locations and destinations in `Theorems/CentreOfGravity/Bridge.lean`; names unchanged.  Source:
[Cohen2005Gravitational], §1.2 (pp. 1518-1519) and Theorem 2.9 (p. 1523): "In the full
(sudden-stop) ASYNC model for any N ≥ 2, in d-dimensional Euclidean space, N robots performing
Algorithm Go to COG will converge", read in the plane (`d = 2`, the model's only dimension).

**The algorithm** (`cogProgram`, `cogAlgo`).  The robot reads its strong view (the multiset of
the positions of all the robots, its own included, in its local frame; multiplicity = strong,
fixed by the source, p. 1518) and moves to the mean of the positions, `cogLocal`.  It ignores the
pattern, its state and its light (oblivious, `0` colours).

**The model** (`model_async`, generated).  Event runs (separate *Look*, *Compute*, *Move*,
*Look*s of moving robots, stale snapshots); the adversary chooses any similarity at every *Look*
and the stopping point of every *Move* (`stopPoint`, minimal move `δ = 1` in the global unit);
fair (every robot completes infinitely many cycles); no faults; the team is any `n ≥ 2`.

**The proof.**  The frame does not change the centre of gravity (`toGlobal_cogLocal`), so the end
of a *Move* is `stopPoint` of the position towards the true centre of gravity of the snapshot
(`move_cog`).  `toCogRun` reads every event run of Go to COG as an abstract run of
`Theorems/CentreOfGravity/Hull.lean`: the location of a robot and its destination (`destS`: its position when
it waits, the end of its *Move* once it has looked, its target while it moves); a *Look* of a
waiting robot is a `looker` step (`run_look`), every other event keeps the destinations and moves
robots along their segments (`run_nonlook`); fairness carries over (`toCogRun_fair`).  Theorem 2.9
on abstract runs (`CogRun.converges`) follows from `Ψ` never increasing (Lemma 2.4), `h ≤ Ψ`
(Lemma 2.5) and the decrease in every round (`CogRun.Psi_round`, Lemmas 2.6-2.8): `Ψ` tends to
`0`, the hull shrinks to a point, and the robots converge to it.

| source / brief item | Lean name | status |
|---|---|---|
| p. 1519, Algorithm Go to COG, in the model | `cogLocal`, `cogProgram`, `cogAlgo` | DEFINITION |
| p. 1519, "invariant under any linear transformation" (here: every similarity) | `toGlobal_cogLocal`, `move_cog` | PROVED |
| §1.2 + §2, event runs read as locations and destinations | `toCogRun`, `run_look`, `run_nonlook`, `toCogRun_fair` | PROVED |
| proof of Theorem 2.9 (p. 1523): `Ψ → 0` | `CogRun.Psi_small` | PROVED (with `CogRun.Psi_round`) |
| Theorem 2.9 (p. 1523), abstract runs in the plane | `CogRun.converges` | PROVED (with `CogRun.Psi_round`) |
| Theorem 2.9 over `model_async`: Go to COG solves every instance | `cog_solves` | PROVED (with `CogRun.Psi_round`) |
| brief item 1, `obligation_Cohen2005Gravitational_async_0` | `obligation_Cohen2005Gravitational_async_0` | PROVED (with `CogRun.Psi_round`, subtask 338) |
| brief item 2, `obligation_optimal_colours_async` (lower half `0 ≤ colours`) | `obligation_optimal_colours_async` | PROVED (with `CogRun.Psi_round`, subtask 338) |

**Status.**  Both rows are stated exactly as generated and proved over the generated model, every
admitted event run included, with Lemmas 2.6-2.8 (`CogRun.Psi_round`, `Theorems/CentreOfGravity/Round.lean`,
subtask 338) proved: PROVED.  **Not expressible:**
the paper's `d`-dimensional space (the model is the plane).
-/

namespace MobilityMatters.Survey.Convergence.GravitationalAsync


open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.Convergence.Models
open MobilityMatters.Survey.Convergence.Gravitational

noncomputable section

/-- **The centre of gravity of a strong view**, in the robot's local coordinates: the mean of
the multiset of the positions it sees. -/
def cogLocal (v : View .strong) : P :=
  (Multiset.card (Finsupp.toMultiset v.seen) : ℝ)⁻¹ • (Finsupp.toMultiset v.seen).sum

/-- **Algorithm Go to COG** ([Cohen2005Gravitational] p. 1519), as a team-free program of the
model: move to the centre of gravity of the view. -/
def cogProgram : PlaneUniformProgram axes_async where
  c := 1
  init := idleState axes_async.memory
  initLight := idleLight axes_async.memory
  compute := fun _ v => (idleState axes_async.memory, idleLight axes_async.memory,
    cogLocal (show View .strong from v))

/-- Go to COG, admitted by the model on every team. -/
def cogU : UniformAlgo (parts_async.readings axes_async goal_async) goal_async :=
  ⟨cogProgram, Parts.uniform_admissible parts_async axes_async goal_async rfl _⟩

/-- **The frame does not change the centre of gravity** -/
theorem toGlobal_cogLocal {N : ℕ} (hN : 0 < N) (F : Frame) (c : Config N) (i : Fin N) (own : P) :
    F.toGlobal (cogLocal ⟨own, MobilityMatters.Common.Multiplicity.observe .strong (visiblePositions .unlimited F c i)⟩) =
      cog c := by
  simp only [cogLocal, MobilityMatters.Common.Multiplicity.observe, Multiset.toFinsupp_toMultiset,
    visiblePositions_unlimited, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]
  rw [show (Finset.univ.val.map (fun j => F.toLocal (c j))).sum = ∑ j, F.toLocal (c j) from rfl,
    toLocal_avg F hN, Frame.toGlobal_toLocal]
  rfl


section Cog

variable {k : ℕ} {F : Multiset P}

/-- The *Move* computed by Go to COG from a snapshot: the robot heads for the centre of gravity of
the snapshot and stops where the adversary's `stopPoint` says (minimal move `1`). -/
theorem move_cog (hk : 0 < k) (adv : PlaneAdv k) (cf : Fin k → P × Unit) (i : Fin k)
    (st : planeState axes_async.memory) :
    (PlaneAlgo.system axes_async ((cogProgram.run k).at F)).move adv cf i
        ((PlaneAlgo.algorithm axes_async ((cogProgram.run k).at F)).compute st
          ((PlaneAlgo.system axes_async ((cogProgram.run k).at F)).look adv cf i)).2.2 =
      stopPoint (cf i).1 (cog fun j => (cf j).1) (adv.travel i) 1 := by
  show stopPoint (cf i).1 ((adv.frames i).toGlobal (cogLocal ⟨(adv.frames i).toLocal (cf i).1,
    MobilityMatters.Common.Multiplicity.observe .strong
      (visiblePositions .unlimited (adv.frames i) (fun j => (cf j).1) i)⟩)) (adv.travel i) 1 = _
  rw [toGlobal_cogLocal hk]

/-- **The abstract run of an event run of Go to COG**: the positions, the destinations and the
robots that look. -/
def toCogRun (hk : 0 < k) (r : PlaneEventRun axes_async ((cogProgram.run k).at F)) : CogRun k 1 where
  x t i := posS (r.state t) i
  γ t i := destS (r.state t) i
  looker := lookerOf r
  init i := rfl
  look_x t i h := by
    funext j
    obtain ⟨hev, hph⟩ := lookerOf_some h
    show posS ((r.state t).run _ _ (r.adv t) (r.ev t)) j = _
    rw [hev]
    exact (run_look (r.state t) (r.adv t) hph).1 j
  look_idle t i h := (run_look (r.state t) (r.adv t) (lookerOf_some h).2).2.1
  look_other t i j h hj := by
    obtain ⟨hev, hph⟩ := lookerOf_some h
    show destS ((r.state t).run _ _ (r.adv t) (r.ev t)) j = _
    rw [hev]
    exact (run_look (r.state t) (r.adv t) hph).2.2.1 j hj
  look_seg t i h := by
    obtain ⟨hev, hph⟩ := lookerOf_some h
    show destS ((r.state t).run _ _ (r.adv t) (r.ev t)) i ∈ _
    rw [hev, (run_look (r.state t) (r.adv t) hph).2.2.2]
    erw [move_cog hk]
    exact stopPoint_mem_segment _ _ _ _
  look_far t i h := by
    obtain ⟨hev, hph⟩ := lookerOf_some h
    show destS ((r.state t).run _ _ (r.adv t) (r.ev t)) i = _ ∨
      1 ≤ dist _ (destS ((r.state t).run _ _ (r.adv t) (r.ev t)) i)
    rw [hev, (run_look (r.state t) (r.adv t) hph).2.2.2]
    erw [move_cog hk]
    exact stopPoint_reaches_or_far _ _ _ _
  move_γ t h := by
    funext i
    exact (run_nonlook (r.state t) (r.adv t) (r.ev t) (lookerOf_none h)).1 i
  move_seg t h i := (run_nonlook (r.state t) (r.adv t) (r.ev t) (lookerOf_none h)).2 i

/-- The locations of the abstract run are the positions of the event run. -/
theorem toCogRun_x (hk : 0 < k) (r : PlaneEventRun axes_async ((cogProgram.run k).at F)) :
    (toCogRun hk r).x = r.posAt := rfl

/-- **A fair event run gives a fair abstract run.** -/
theorem toCogRun_fair (hk : 0 < k) (r : PlaneEventRun axes_async ((cogProgram.run k).at F))
    (hfair : r.Fair) : (toCogRun hk r).Fair := by
  intro i T
  obtain ⟨a, b, hTa, hab, hla, hcb⟩ := ERun.cycle_of_fair r hfair i T
  refine ⟨a, hTa, lookerOf_of_looks hla, b + 1, by omega, ?_⟩
  have hidle := ERun.phase_idle_of_completes r hcb
  show posS (r.state (b + 1)) i = destS (r.state (b + 1)) i
  unfold destS
  simp only [hidle]
  try rfl

end Cog


/-! ## The rows -/

/-- **Go to COG as an algorithm of the model** (team from the instance). -/
def cogAlgo : model_async.Algo := cogU

/-- On an instance of the model Go to COG is run by the team of the instance. -/
theorem cog_run_eq (w : model_async.World) :
    uniformRun axes_async goal_async (parts_async.readings axes_async goal_async)
      (parts_async.admitsIdle axes_async goal_async rfl) cogU () w.1.1 =
      ⟨w.1.1, cogU.1.run w.1.1, cogU.2 _ w.2.1⟩ := by
  classical
  unfold uniformRun
  exact dite_eq_left w.2.1

/-- Go to COG admits every instance of the model. -/
theorem cog_admits (w : model_async.World) : model_async.admits cogAlgo w :=
  congrArg Sigma.fst (cog_run_eq w)

/-- **Go to COG solves every instance of the model**: in every event run the model admits, the
robots converge to one point ([Cohen2005Gravitational] Theorem 2.9, `d = 2`). -/
theorem cog_solves (w : model_async.World) : model_async.Solves cogAlgo w := by
  change (compose axes_async goal_async parts_async).Solves
    (uniformRun axes_async goal_async (parts_async.readings axes_async goal_async)
      (parts_async.admitsIdle axes_async goal_async rfl) cogU () w.1.1) w
  rw [cog_run_eq w]
  refine ⟨rfl, ?_⟩
  have hev : (parts_async.readings axes_async goal_async).events := ⟨rfl, rfl⟩
  simp only [hev, ite_true]
  rintro h r d hadm
  change Specs.Converges r.posAt
  have hN : 2 ≤ w.1.1 := w.2.1
  have hfair : r.Fair := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, hfair, -⟩ := hadm
    have hempty : d.crashed = ∅ := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
    exact fun i T => hfair i (by rw [hempty]; exact Set.notMem_empty i)
      (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  exact CogRun.converges (toCogRun (by omega) r) hN one_pos (toCogRun_fair (by omega) r hfair)

/-- The instance of two robots at the origin. -/
def world2 : model_async.World := ⟨⟨2, ⟨fun _ => 0, 0⟩⟩, ⟨le_rfl, trivial, trivial⟩⟩

/-- **Row `obligation_Cohen2005Gravitational_async_0`** ([Cohen2005Gravitational] Theorem 2.9,
p. 1523): Go to COG, `0` colours, solves every instance of `model_async` (finite time read as
solvability). -/
theorem obligation_Cohen2005Gravitational_async_0 :
    Claims.convergence.obligation_Cohen2005Gravitational_async_0 model_async
      model_async_assumptions :=
  ⟨cogAlgo, trivial, fun _ => le_of_eq rfl, trivial, trivial,
    ⟨world2, cog_admits world2⟩, fun w _ => cog_solves w⟩

/-- **Row `obligation_optimal_colours_async`**: Go to COG solves with `0` colours, and no
algorithm uses fewer. -/
theorem obligation_optimal_colours_async :
    Claims.convergence.obligation_optimal_colours_async model_async model_async_assumptions :=
  ⟨⟨cogAlgo, le_of_eq rfl, ⟨world2, cog_admits world2⟩,
    fun w _ => cog_solves w⟩, fun _ _ => Nat.zero_le _⟩

end

end MobilityMatters.Survey.Convergence.GravitationalAsync
