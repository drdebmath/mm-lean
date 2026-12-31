module

public import MobilityMatters.Survey.Gathering.Bridge
public import MobilityMatters.Survey.Gathering.Shared.DupWeakObserveOfAllMultiple

@[expose] public section

/-!
# Gathering: starts whose points all hold several robots (axes-generic lemmas)

Hub task #637 (follow-up of #443), lemma file of the family `gathering`.  When every observed
point holds at least two robots, weak multiplicity detection sees no more than the view without
multiplicity detection, each point flagged `multiple` ("both multiplicity points behave the same as
two robots", [Pattanayak2019Crash] p. 3).  So groups of at least two robots on the points of a
start run as the robots of `Variants.Gathering.NoMultiplicity` under its SSYNC adversary with frames
`±1`, and the impossibility of that module transfers ([Agmon2006Fault] p. 58: no gathering from
more than one multiplicity point).

**The axes.**  The lemmas hold for every plane model whose robots are oblivious, move non-rigidly
with `δ = 1`, detect weak multiplicity, see the whole plane and are transparent; the other axes
(scheduler, faults and fault budget, frames, body, ids, ...) are free, because the engine's system
(`PlaneAlgo.system`) does not read them.  They are stated over `allMultAxes ax`, the axes `ax` with
those five fields set (and `connectedGatheringStart := false`, which a point start with unlimited
visibility needs); `allMultAxes_eq` says that `allMultAxes ax = ax` under exactly these
hypotheses.  Both uses in the library are of this form, definitionally:
`allMultAxes axes_async_weak = axes_async_weak` (`Rows/AsyncWeak.lean`) and
`allMultAxes axes_crash = axes_crash` (ASYNC versus SSYNC, no faults versus crash with budget 1).

Users: `Rows/AsyncWeak.lean` (the counterexample to the `async_weak` rows).  The two
observation lemmas are shared with `CrashMultiplicityImpossible.lean` through
`Shared/DupWeakObserveOfAllMultiple.lean` (hub task #7772).

| source | Lean name | status |
|---|---|---|
| the axes of the reduction, and their hypothesis form | `allMultAxes`, `allMultAxes_eq` | DEFINED / PROVED |
| [Pattanayak2019Crash] p. 3: with all points multiple, the weak view is the view without multiplicity, flagged `multiple` | `weak_observe_of_all_multiple` | PROVED |
| unlimited visibility: a robot sees all positions, its own included | `visiblePositions_unlimited` | PROVED |
| the algorithm of `NoMultiplicity` induced on all-multiple views | `valgW`, `valgW_view` | DEFINED / PROVED |
| the engine configuration, adversary and active robots of the groups | `posG`, `advG`, `actG` | DEFINED |
| the Look of a robot of a group | `look_G` | PROVED |
| one engine round is one round of `NoMultiplicity` on the groups | `step_G` | PROVED |
| the frames `sg m = ±1` are isometries | `sg_sq` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.AllMultiplicity

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Variants.Gathering
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.Gathering.Bridge (toP ofP ofP_toP toP_ofP toP_add toP_sub toP_smul
  toP_injective sframe sframe_toLocal sframe_toGlobal seenOf)

open Classical

/-- The axes `ax` with the robot-level fields the reduction needs: oblivious robots, non-rigid
moves with `δ = 1`, weak multiplicity detection, unlimited visibility, transparent robots (and no
connected-start requirement).  The scheduler, the faults, the fault budget and the other fields
are those of `ax`. -/
def allMultAxes (ax : PlaneAxes) : PlaneAxes :=
  { ax with
    memory := .oblivious
    movement := .nonRigid 1
    multiplicity := .weak
    visibility := .unlimited
    opacity := .transparent
    connectedGatheringStart := false
    connectedGatheringStart_valid := by simp }

/-- **The hypotheses of the reduction**: axes with these five fields (and no connected-start
requirement) are their own `allMultAxes`. -/
theorem allMultAxes_eq {ax : PlaneAxes} (hmem : ax.memory = .oblivious)
    (hmov : ax.movement = .nonRigid 1) (hmul : ax.multiplicity = .weak)
    (hvis : ax.visibility = .unlimited) (hop : ax.opacity = .transparent)
    (hcon : ax.connectedGatheringStart = false) : allMultAxes ax = ax := by
  cases ax
  dsimp only at hmem hmov hmul hvis hop hcon
  subst hmem hmov hmul hvis hop hcon
  rfl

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
variable {k m : ℕ} (ax : PlaneAxes) (alg : PlaneAlgo (allMultAxes ax) k) (g : Fin k → Fin (m + 2))

/-- The algorithm of the variant module `NoMultiplicity` that a generated algorithm induces on
views whose points are all multiplicities: the set of points becomes the weak view, each point
flagged `multiple`. -/
noncomputable def valgW : NoMultiplicity.Algo := fun V =>
  ofP (alg.compute (⟨0, (if h : V.Finite then h.toFinset.image toP else ∅).image
    (fun p => (p, Occupancy.multiple))⟩ : planeView .weak .none 1 k)).2.2

/-- `valgW` on the view of a group. -/
theorem valgW_view (s : Fin (m + 2) → ℝ) (c : NoMultiplicity.Config (m + 2)) (a : Fin (m + 2)) :
    valgW ax alg (NoMultiplicity.view s c a)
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
    Configuration (PlaneAlgo.system (allMultAxes ax) alg) (planeState (allMultAxes ax).memory) :=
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
    planeSnapshot.view (d := (allMultAxes ax).multiplicity.level) (c := alg.c) (n := k)
      (allMultAxes ax).memory.access
      ((PlaneAlgo.system (allMultAxes ax) alg).look (advG g s hs c)
        (fun j => (posG ax alg g c j).1) i)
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
    step (PlaneAlgo.system (allMultAxes ax) alg) (PlaneAlgo.algorithm (allMultAxes ax) alg)
        (↑(actG g A) : Set (Fin k)) (advG g s hs c) (posG ax alg g c)
      = posG ax alg g (NoMultiplicity.nxt (valgW ax alg) s c A) := by
  funext i
  by_cases hi : g i ∈ A
  · have hi' : i ∈ (↑(actG g A) : Set (Fin k)) := by simp [actG, hi]
    have h1 := step_active_position (PlaneAlgo.system (allMultAxes ax) alg)
      (PlaneAlgo.algorithm (allMultAxes ax) alg) (↑(actG g A) : Set (Fin k))
      (advG g s hs c) (posG ax alg g c) hi'
    have hl := look_G ax alg g hsurj hfib s hs c i
    have hpos : ((step (PlaneAlgo.system (allMultAxes ax) alg)
        (PlaneAlgo.algorithm (allMultAxes ax) alg) (↑(actG g A) : Set (Fin k))
        (advG g s hs c) (posG ax alg g c) i).1.1 : P)
          = toP (NoMultiplicity.nxt (valgW ax alg) s c A (g i)) := by
      rw [h1]
      show stopPoint (toP (c (g i))) ((sframe (s (g i)) (hs (g i)) (toP (c (g i)))).toGlobal
        (alg.compute (planeSnapshot.view (d := (allMultAxes ax).multiplicity.level)
          (c := alg.c) (n := k) (allMultAxes ax).memory.access
          ((PlaneAlgo.system (allMultAxes ax) alg).look (advG g s hs c)
            (fun j => (posG ax alg g c j).1) i))).2.2) 1 1 = _
      rw [hl, stopPoint, dite_eq_left le_rfl, sframe_toGlobal]
      simp only [NoMultiplicity.nxt, hi, ite_true, NoMultiplicity.dest]
      rw [valgW_view ax alg s c (g i)]
      rw [toP_add, toP_smul, toP_ofP, inv_eq_of_mul_eq_one_right (hs (g i))]
    exact Prod.ext (Prod.ext hpos rfl) rfl
  · have hi' : i ∉ (↑(actG g A) : Set (Fin k)) := by simp [actG, hi]
    have := step_inactive (PlaneAlgo.system (allMultAxes ax) alg)
      (PlaneAlgo.algorithm (allMultAxes ax) alg) (↑(actG g A) : Set (Fin k))
      (advG g s hs c) (posG ax alg g c) hi'
    rw [this]
    simp [posG, NoMultiplicity.nxt, hi]

/-- The frames `sg m = ±1` are reflections or the identity. -/
theorem sg_sq (m : ℕ) : ∀ a, NoMultiplicity.sg m a * NoMultiplicity.sg m a = 1 := by
  intro a; unfold NoMultiplicity.sg; split_ifs <;> norm_num

end Groups

end MobilityMatters.Survey.Gathering.AllMultiplicity
