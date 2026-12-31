module

public import MobilityMatters.Survey.Gathering.Bridge
public import MobilityMatters.Survey.Gathering.Shared.DupWeakObserveOfAllMultiple
public import MobilityMatters.Survey.Gathering.Models.Crash
public import MobilityMatters.Survey.Gathering.Models.Assumptions.Crash

@[expose] public section

/-!
# Gathering with crash faults: no algorithm gathers from a non-legal start ([Pattanayak2019Crash] Theorem 1)

The variant `gathering/crash` (`model_crash`: SSYNC, oblivious, weak multiplicity detection, no
common frame, non-rigid moves, unlimited visibility, crash faults, team `≥ 3`).

**Source.** [Pattanayak2019Crash] (arXiv 1608.02432v1).  Sec. 2, p. 2: "A configuration is a legal
configuration if it has at most one multiplicity point."  Theorem 1, p. 3: "For a non-legal
configuration, it is impossible to design a wait-free deterministic algorithm which gathers all
the robots with weak multiplicity detection in SSYNC model."  The proof (p. 3) reduces to the case
of two multiplicity points, which "is same as having only two robots in SSYNC model. So those two
can not gather [17]" ([17] = Suzuki–Yamashita, [Suzuki1999Formation]).

**The row.**  `obligation_lb_Pattanayak2019Crash_crash_0` is the impossibility on the class of
instances `instances` (reviewed table `INSTANCE_CLASS` of `scripts/formalize.py`, 17 Nov 2026),
bound here to `nonLegalStart`: at least two start points holding at least two robots each.  The
paper states the theorem for **wait-free** algorithms; the proof does not use wait-freeness, and
the row is proved for every algorithm of the model, which is stronger.  Crashes are not needed:
the fault-free run (`crashed = ∅`) is an admitted crash run, so a solver must gather in it.

**The proof.**
* `weak_observe_of_all_multiple` (the reduction lemma): when every observed point holds at least
  two robots, the weak view is the view without multiplicity detection, every point flagged
  `multiple`.  So every robot of a group sees a fixed function of the set of occupied points.
* From a start in which every occupied point holds at least two robots (`AllMultipleStart`), the
  groups of robots on one point (`groups_of_allMultiple`) move as the robots of the variant module
  `Variants.Gathering.NoMultiplicity`: same frame, same activation, same view (`look_G`, `step_G`);
  merged groups are still multiplicities, so every point stays flagged along the run.
* The adversary of `Variants.Gathering.NoMultiplicity` (`act`, `exec`, frames `sg m = ±1`, the
  Suzuki–Yamashita case being `m = 0`) keeps the groups apart for ever (`notGathered`,
  `fair_exec`), and its run is an admitted SSYNC run of `model_crash` (`not_solves_groups`).
  The plane conversions (`toP`, `ofP`, `sframe`, `seenOf`) are reused from
  `Survey/Gathering/Bridge.lean`, read only.

## Status

| source | Lean name | status |
|---|---|---|
| Thm 1 p. 3, as the row on the class `nonLegalStart` (all algorithms, not only wait-free) | `obligation_lb_Pattanayak2019Crash_crash_0_proved` | **PROVED** |
| the class is inhabited | `obligation_lb_Pattanayak2019Crash_crash_0_inhabited` (the idle program, 4 robots, start `(2, 2)`) | **PROVED** |
| "both multiplicity points behave the same as two robots" (p. 3), weak view of multiplicities | `weak_observe_of_all_multiple`, `look_G`, `step_G` | **PROVED** |
| Thm 1 per instance, for non-legal starts with no single robot | `not_solves_all_multiplicity` | **PROVED** |
| Thm 1 per instance, for non-legal starts that contain single robots | — | NOT FORMALISED |

**Limits.**  The row is a class impossibility: no algorithm gathers from every non-legal start
(the witness is the start `(2, 2)` of four robots).  The per-instance reading is proved for the
non-legal starts without single robots; for the starts that also hold single robots it is NOT
FORMALISED (the paper's steps (ii)–(iii) treat two multiplicities plus single robots as "the same
as two robots", which does not hold view for view).
-/

namespace MobilityMatters.Survey.Gathering.CrashMultiplicityImpossible

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Variants.Gathering
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.Gathering.Bridge (toP ofP ofP_toP toP_ofP toP_add toP_sub toP_smul
  toP_injective sframe sframe_toLocal sframe_toGlobal seenOf)

open Classical

/-- **The reduction lemma** ("both multiplicity points behave the same as two robots",
[Pattanayak2019Crash] p. 3): when every observed point holds at least two robots, weak
multiplicity detection sees the view without multiplicity detection, each point flagged
`multiple`. -/
theorem weak_observe_of_all_multiple {α : Type*} [DecidableEq α] (m : Multiset α)
    (h : ∀ p ∈ m, 2 ≤ m.count p) :
    Multiplicity.observe .weak m
      = (Multiplicity.observe .none m).image (fun p => (p, Occupancy.multiple)) :=
  MobilityMatters.Survey.Gathering.Shared.DupWeakObserveOfAllMultiple.weak_observe_of_all_multiple m h

/-- With unlimited visibility a robot sees the positions of all the robots, its own included. -/
theorem visiblePositions_unlimited {n : ℕ} (F : Frame) (pos : Config n) (i : Fin n) :
    visiblePositions .unlimited F pos i = Finset.univ.val.map fun j => F.toLocal (pos j) :=
  MobilityMatters.Survey.Gathering.Shared.DupWeakObserveOfAllMultiple.visiblePositions_unlimited F pos i

section Groups
variable {k m : ℕ} (alg : PlaneAlgo axes_crash k) (g : Fin k → Fin (m + 2))

/-- The algorithm of the variant module `NoMultiplicity` that a generated algorithm induces on
views whose points are all multiplicities: the set of points becomes the weak view, each point
flagged `multiple`. -/
noncomputable def valgW : NoMultiplicity.Algo := fun V =>
  ofP (alg.compute (⟨0, (if h : V.Finite then h.toFinset.image toP else ∅).image
    (fun p => (p, Occupancy.multiple))⟩ : planeView .weak .none 1 k)).2.2

/-- `valgW` on the view of a group. -/
theorem valgW_view (s : Fin (m + 2) → ℝ) (c : NoMultiplicity.Config (m + 2)) (a : Fin (m + 2)) :
    valgW alg (NoMultiplicity.view s c a)
      = ofP (alg.compute (⟨0, (seenOf s c a).image (fun p => (p, Occupancy.multiple))⟩ :
          planeView .weak .none 1 k)).2.2 := by
  have hfin : (NoMultiplicity.view s c a).Finite :=
    (Set.finite_range c).image _
  have : hfin.toFinset.image toP = seenOf s c a := by
    ext x
    simp [seenOf, NoMultiplicity.view]
  simp only [valgW, dite_eq_left hfin, this]

/-- The configuration of the engine in which the robot `i` stands at the point of its group
`g i`. -/
noncomputable def posG (c : NoMultiplicity.Config (m + 2)) :
    Configuration (PlaneAlgo.system axes_crash alg) (planeState axes_crash.memory) :=
  fun i => ((toP (c (g i)), ()), ())

/-- The adversary of the engine: every robot gets the frame `±1` of its group, and moves reach
their destination. -/
noncomputable def advG (s : Fin (m + 2) → ℝ) (hs : ∀ a, s a * s a = 1)
    (c : NoMultiplicity.Config (m + 2)) : PlaneAdv k :=
  ⟨fun i => sframe (s (g i)) (hs (g i)) (toP (c (g i))), fun _ => 1⟩

/-- The robots of the active groups. -/
def actG (A : Finset (Fin (m + 2))) : Finset (Fin k) := Finset.univ.filter fun i => g i ∈ A

/-- **The Look of a robot of a group**: since every point holds a whole group, of at least two
robots, the weak view is the set of the groups' points, each flagged `multiple`. -/
theorem look_G (hsurj : Function.Surjective g) (hfib : ∀ i, ∃ j, j ≠ i ∧ g j = g i)
    (s : Fin (m + 2) → ℝ) (hs : ∀ a, s a * s a = 1)
    (c : NoMultiplicity.Config (m + 2)) (i : Fin k) :
    planeSnapshot.view (d := axes_crash.multiplicity.level) (c := alg.c) (n := k)
      axes_crash.memory.access
      ((PlaneAlgo.system axes_crash alg).look (advG g s hs c)
        (fun j => (posG alg g c j).1) i)
      = (⟨0, (seenOf s c (g i)).image (fun p => (p, Occupancy.multiple))⟩ :
          planeView .weak .none 1 k) := by
  show (⟨(sframe (s (g i)) (hs (g i)) (toP (c (g i)))).toLocal (toP (c (g i))),
    Multiplicity.observe .weak (visiblePositions .unlimited
      (sframe (s (g i)) (hs (g i)) (toP (c (g i)))) (fun j => toP (c (g j))) i)⟩ : View .weak)
      = ⟨0, _⟩
  rw [visiblePositions_unlimited]
  set f : Fin k → P := fun j => (sframe (s (g i)) (hs (g i)) (toP (c (g i)))).toLocal (toP (c (g j)))
    with hf
  have key : ∀ j, f j = toP (s (g i) • (c (g j) - c (g i))) := by
    intro j; simp only [hf, sframe_toLocal]; rw [toP_smul, toP_sub]
  have hmult : ∀ p ∈ Finset.univ.val.map f, 2 ≤ (Finset.univ.val.map f).count p := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨j', hj', hg⟩ := hfib j
    rw [Multiset.count_map]
    rw [← Finset.filter_val, ← Finset.card_def]
    exact Finset.one_lt_card.2 ⟨j, by simp, j', by simp [hf, hg], fun h => hj' h.symm⟩
  have hnone : Multiplicity.observe .none (Finset.univ.val.map f) = seenOf s c (g i) := by
    ext x
    rw [Multiplicity.observe_none_mem]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, seenOf,
      Finset.mem_image, key]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨g j, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨j, rfl⟩ := hsurj a
      exact ⟨j, rfl⟩
  rw [weak_observe_of_all_multiple _ hmult, hnone, sframe_toLocal]
  simp

/-- **One round of the engine is one round of the variant module on the groups.** -/
theorem step_G (hsurj : Function.Surjective g) (hfib : ∀ i, ∃ j, j ≠ i ∧ g j = g i)
    (s : Fin (m + 2) → ℝ) (hs : ∀ a, s a * s a = 1)
    (c : NoMultiplicity.Config (m + 2)) (A : Finset (Fin (m + 2))) :
    step (PlaneAlgo.system axes_crash alg) (PlaneAlgo.algorithm axes_crash alg)
        (↑(actG g A) : Set (Fin k)) (advG g s hs c) (posG alg g c)
      = posG alg g (NoMultiplicity.nxt (valgW alg) s c A) := by
  funext i
  by_cases hi : g i ∈ A
  · have hi' : i ∈ (↑(actG g A) : Set (Fin k)) := by simp [actG, hi]
    have h1 := step_active_position (PlaneAlgo.system axes_crash alg)
      (PlaneAlgo.algorithm axes_crash alg) (↑(actG g A) : Set (Fin k))
      (advG g s hs c) (posG alg g c) hi'
    have hl := look_G alg g hsurj hfib s hs c i
    have hpos : ((step (PlaneAlgo.system axes_crash alg)
        (PlaneAlgo.algorithm axes_crash alg) (↑(actG g A) : Set (Fin k))
        (advG g s hs c) (posG alg g c) i).1.1 : P)
          = toP (NoMultiplicity.nxt (valgW alg) s c A (g i)) := by
      rw [h1]
      show stopPoint (toP (c (g i))) ((sframe (s (g i)) (hs (g i)) (toP (c (g i)))).toGlobal
        (alg.compute (planeSnapshot.view (d := axes_crash.multiplicity.level)
          (c := alg.c) (n := k) axes_crash.memory.access
          ((PlaneAlgo.system axes_crash alg).look (advG g s hs c)
            (fun j => (posG alg g c j).1) i))).2.2) 1 1 = _
      rw [hl, stopPoint, dite_eq_left le_rfl, sframe_toGlobal]
      simp only [NoMultiplicity.nxt, hi, ite_true, NoMultiplicity.dest]
      rw [valgW_view alg s c (g i)]
      rw [toP_add, toP_smul, toP_ofP, inv_eq_of_mul_eq_one_right (hs (g i))]
    exact Prod.ext (Prod.ext hpos rfl) rfl
  · have hi' : i ∉ (↑(actG g A) : Set (Fin k)) := by simp [actG, hi]
    have := step_inactive (PlaneAlgo.system axes_crash alg)
      (PlaneAlgo.algorithm axes_crash alg) (↑(actG g A) : Set (Fin k))
      (advG g s hs c) (posG alg g c) hi'
    rw [this]
    simp [posG, NoMultiplicity.nxt, hi]

/-- The frames `sg m = ±1` are reflections or the identity. -/
theorem sg_sq (m : ℕ) : ∀ a, NoMultiplicity.sg m a * NoMultiplicity.sg m a = 1 := by
  intro a; unfold NoMultiplicity.sg; split_ifs <;> norm_num

end Groups

/-- **No algorithm gathers from groups of at least two robots** on at least two points, in the
composed model of the variant, per instance: the groups run as the robots of
`Variants.Gathering.NoMultiplicity` under its adversary, and the fault-free run is admitted. -/
theorem not_solves_groups {k m : ℕ} (prog : PlaneProgram axes_crash k)
    (hadm : parts_crash.Admissible axes_crash goal_crash prog)
    (inst : PlaneInstance k)
    (hwf : parts_crash.WellFormed axes_crash goal_crash ⟨k, inst⟩)
    (g : Fin k → Fin (m + 2)) (c0 : NoMultiplicity.Config (m + 2))
    (hinj : Function.Injective c0) (hsurj : Function.Surjective g)
    (hfib : ∀ i, ∃ j, j ≠ i ∧ g j = g i) (hstart : ∀ i, inst.start i = toP (c0 (g i))) :
    ¬ (compose axes_crash goal_crash parts_crash).Solves ⟨k, prog, hadm⟩ ⟨⟨k, inst⟩, hwf⟩ := by
  intro hs'
  obtain ⟨-, hs⟩ := hs'
  generalize prog.at inst.pattern = alg at hs
  let alg' := valgW alg
  have hsg := sg_sq m
  let sch : ℕ → Finset (Fin (m + 2)) :=
    fun t => NoMultiplicity.act alg' m t (NoMultiplicity.exec alg' m c0 t)
  have hfair : NoMultiplicity.Fair sch := NoMultiplicity.fair_exec (alg := alg') c0 hinj
  let ex : Execution (PlaneAlgo.system axes_crash alg) (PlaneAlgo.algorithm axes_crash alg) :=
    { conf := fun t => posG alg g (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 t)
      sched := fun t => (↑(actG g (sch t)) : Set (Fin k))
      adv := fun t => advG g (NoMultiplicity.sg m) hsg
        (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 t)
      step_eq := fun t => by
        rw [NoMultiplicity.run, step_G alg g hsurj hfib] }
  have hssync : IsSSync ex.sched := by
    refine ⟨fun t => ?_, fun i t => ?_⟩
    · obtain ⟨a, ha⟩ := hfair.nonempty t
      obtain ⟨i, rfl⟩ := hsurj a
      exact ⟨i, by simp [ex, actG, ha]⟩
    · obtain ⟨t', ht', h⟩ := hfair.infinitely (g i) t
      exact ⟨t', ht', by simp [ex, actG, h]⟩
  let d0 : CrashData ex.toRun :=
    { crashed := ∅
      crashAt := fun _ => 0
      correct := fun t i _ => ex.noFaults t i
      crashes := fun i hi => absurd hi (Set.notMem_empty i) }
  have hres := hs rfl ex.toRun
    (by
      funext i
      show ((toP (c0 (g i)), ()), ()) = ((inst.start (Fin.cast rfl.symm i), alg.initLight), alg.init)
      simp [hstart]
      rfl)
    (show IsSSync ex.sched from hssync)
    (by intro t i; exact Subgroup.mem_top _)
    ⟨d0, AtMostFaulty.empty _⟩
  have hcg : Survey.Gathering.CorrectGathers (correctRobots (∅ : Set (Fin k)))
      (fun t i => (ex.toRun.conf t i).1.1) := hres d0 (AtMostFaulty.empty _)
  obtain ⟨T, p, hp⟩ := hcg
  have hg' : NoMultiplicity.Gathered (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 T) := by
    intro a b
    obtain ⟨i, rfl⟩ := hsurj a
    obtain ⟨j, rfl⟩ := hsurj b
    have h1 : toP (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 T (g i)) = p :=
      hp T le_rfl i (by simp [correctRobots])
    have h2 : toP (NoMultiplicity.run alg' (NoMultiplicity.sg m) sch c0 T (g j)) = p :=
      hp T le_rfl j (by simp [correctRobots])
    exact toP_injective (h1.trans h2.symm)
  rw [NoMultiplicity.run_eq_exec] at hg'
  exact NoMultiplicity.notGathered (alg := alg') c0 hinj T hg'

/-- A start with at least two points, every one of which holds at least two robots. -/
def AllMultipleStart {k : ℕ} (s : Fin k → P) : Prop :=
  2 ≤ (Finset.univ.image s).card ∧ ∀ i, ∃ j, j ≠ i ∧ s j = s i

/-- **The non-legal starts** of [Pattanayak2019Crash] (Sec. 2 p. 2, Theorem 1 p. 3): at least
two start points holding at least two robots each (more than one multiplicity point). -/
def nonLegalStart (w : model_crash.World) : Prop :=
  2 ≤ ((Finset.univ.image w.1.2.start).filter fun p =>
    2 ≤ (Finset.univ.filter fun i => w.1.2.start i = p).card).card

/-- A start whose points all hold at least two robots is not legal. -/
theorem nonLegalStart_of_allMultiple (w : model_crash.World)
    (h : AllMultipleStart w.1.2.start) : nonLegalStart w := by
  unfold nonLegalStart
  rw [Finset.filter_true_of_mem]
  · exact h.1
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj, hji⟩ := h.2 i
    exact Finset.one_lt_card.2 ⟨i, by simp, j, by simp [hji], fun h' => hj h'.symm⟩

/-- The groups of a start whose points all hold at least two robots: the robot `i` is in the
group `g i` at the point `c0 (g i)`. -/
theorem groups_of_allMultiple {k : ℕ} (s : Fin k → P) (h : AllMultipleStart s) :
    ∃ (m : ℕ) (g : Fin k → Fin (m + 2)) (c0 : NoMultiplicity.Config (m + 2)),
      Function.Injective c0 ∧ Function.Surjective g ∧ (∀ i, ∃ j, j ≠ i ∧ g j = g i) ∧
      ∀ i, s i = toP (c0 (g i)) := by
  set S := Finset.univ.image s with hS
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 2 := ⟨S.card - 2, by have h2 : 2 ≤ S.card := h.1; omega⟩
  let e : S ≃ Fin (m + 2) := S.equivFin.trans (finCongr hm)
  have hmem : ∀ i, s i ∈ S := fun i => Finset.mem_image_of_mem s (Finset.mem_univ i)
  refine ⟨m, fun i => e ⟨s i, hmem i⟩, fun a => ofP (e.symm a).1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : (e.symm a).1 = (e.symm b).1 := by
      have := congrArg toP hab
      simpa using this
    exact e.symm.injective (Subtype.ext h1)
  · intro a
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (e.symm a).2
    refine ⟨i, ?_⟩
    have : (⟨s i, hmem i⟩ : S) = e.symm a := Subtype.ext hi
    show e ⟨s i, hmem i⟩ = a
    rw [this, Equiv.apply_symm_apply]
  · intro i
    obtain ⟨j, hj, hji⟩ := h.2 i
    exact ⟨j, hj, by simp [hji]⟩
  · intro i
    simp

/-- **[Pattanayak2019Crash] Theorem 1, per instance, for the non-legal starts without single
robots**: no algorithm of `model_crash` gathers from a start with at least two points, each
holding at least two robots. -/
theorem not_solves_all_multiplicity (u : model_crash.Algo) (w : model_crash.World)
    (hw : AllMultipleStart w.1.2.start) : ¬ model_crash.Solves u w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hk : TeamOk goal_crash.team k := hwf.1
  change ¬ (compose axes_crash goal_crash parts_crash).Solves
    (uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl) u () k) ⟨⟨k, inst⟩, hwf⟩
  have hrun : uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl) u () k = ⟨k, u.1.run k, u.2 k hk⟩ := by
    unfold uniformRun
    exact dite_eq_left hk
  rw [hrun]
  obtain ⟨m, g, c0, hinj, hsurj, hfib, hstart⟩ := groups_of_allMultiple inst.start hw
  exact not_solves_groups (u.1.run k) (u.2 k hk) inst hwf g c0 hinj hsurj hfib hstart

/-- The start `(2, 2)`: two robots at `(0, 0)` and two at `(1, 0)`. -/
noncomputable def start4 : Fin 4 → P := fun i => toP (if (i : ℕ) < 2 then 0 else 1, 0)

/-- The instance of four robots on the start `(2, 2)`. -/
noncomputable def world4 : model_crash.World :=
  ⟨⟨4, ⟨start4, 0⟩⟩, by
    refine ⟨show 3 ≤ 4 by norm_num, trivial, ?_⟩
    show (Assumptions.Family.Gathering.Goal.meaning goal_crash).start axes_crash _ _
    simp [Assumptions.Family.Gathering.Goal.meaning, axes_crash]⟩

/-- Both points of the start `(2, 2)` hold two robots. -/
theorem allMultiple_start4 : AllMultipleStart start4 := by
  have hne : start4 0 ≠ start4 2 := by
    intro h
    have := congrArg (fun q => (ofP q).1) h
    simp [start4] at this
  refine ⟨Finset.one_lt_card.2 ⟨start4 0, by simp, start4 2, by simp, hne⟩, ?_⟩
  intro i
  fin_cases i
  · exact ⟨1, by decide, by simp [start4]⟩
  · exact ⟨0, by decide, by simp [start4]⟩
  · exact ⟨3, by decide, by simp [start4]⟩
  · exact ⟨2, by decide, by simp [start4]⟩

/-- The instance of four robots on `(2, 2)` has only multiplicities. -/
theorem allMultiple_world4 : AllMultipleStart world4.1.2.start := allMultiple_start4

/-- The start `(2, 2)` is not legal. -/
theorem nonLegalStart_world4 : nonLegalStart world4 :=
  nonLegalStart_of_allMultiple world4 allMultiple_world4

/-- **[Pattanayak2019Crash] Theorem 1, the row**: no algorithm of `model_crash` gathers from every
non-legal start (for every deterministic algorithm, not only the wait-free ones). -/
theorem obligation_lb_Pattanayak2019Crash_crash_0_proved :
    Claims.gathering.obligation_lb_Pattanayak2019Crash_crash_0 model_crash model_crash_assumptions
      nonLegalStart :=
  QuestionOnT.of_forall fun u _ _ =>
    ⟨world4, ⟨composeT_admits parts_crash rfl u world4, trivial⟩, nonLegalStart_world4,
      not_solves_all_multiplicity u world4 allMultiple_world4⟩

/-- The idle program: the robots stay where they are. -/
noncomputable def idleUniform : model_crash.Algo :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_crash 3)),
    Parts.uniform_admissible parts_crash axes_crash goal_crash rfl _⟩

/-- **The class of the row is inhabited**: the idle program covers the non-legal start `(2, 2)`
of four robots. -/
theorem obligation_lb_Pattanayak2019Crash_crash_0_inhabited :
    QuestionOnT.Inhabited model_crash nonLegalStart Bound.finite :=
  ⟨idleUniform, 0, world4, ⟨composeT_admits parts_crash rfl idleUniform world4, trivial⟩,
    nonLegalStart_world4⟩

end MobilityMatters.Survey.Gathering.CrashMultiplicityImpossible
