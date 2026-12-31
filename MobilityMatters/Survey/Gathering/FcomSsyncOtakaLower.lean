module

public import MobilityMatters.Survey.Gathering.Models.FcomSsync
public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Survey.Gathering.TwoRobotNormalised
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# gathering/fcom_ssync: Otaka2026 two-colour impossibility (n >= 3), subtask of hub task 701

Variant `gathering/fcom_ssync`, model `model_fcom_ssync` (Survey/Gathering/Models/FcomSsync.lean):
FCOM lights with a preset start colour, SSYNC scheduler, rigid moves, chirality, no faults. Its
look phase is `LocalUnawareLook.composeT`, which admits only local-unaware programs: a robot's
compute reads the view with the lights at its own point erased (`localUnaware_iff`,
`view_unaware_eq_erase`).

| Source | Lean name | Status |
|---|---|---|
| [Otaka2026TwoState] Theorem 2(1) p. 8, from Theorem 1 p. 7 and the n > 2 extension in its proof (p. 7) | `otaka_two_colours_impossible` | PROVED over `model_fcom_ssync`, weaker than Theorem 1 (see the deviation below) |

Proof: on the team-3 instance `inst3` (robots `0`, `1` at the origin, robot `2` at `e1`), the
co-located robots `0`, `1` have the same state and are activated together, so by local
unawareness the three-robot dynamics is the two-robot FCOM colour game (`game3`); the two-robot
argument (`TwoRobotColourGame.wins_fcom_two`, using the bound of 2 colours) gives a fair SSYNC
schedule that keeps the invariant `Good` (robots `0`, `1` identical, apart from robot `2`)
forever (`confSeq3_good`), so no admitted 2-colour program gathers.

Declared deviation (audit #257, ruling (6)): Theorem 1 is for fixed frames with consistent
chirality and a shared unit. In the model the adversary chooses a frame for every robot in every
round (any direct similarity, so the unit varies), and the proof uses this (`advOf3`,
`TwoRobotNormalised.frameAt`). The impossibility is therefore against a stronger adversary than
the paper's, and the result is weaker than Theorem 1.

Witness: `QuestionOnT` allows one covered instance family; the proof uses team 3 on two points
(`inst3`). Non-vacuity (`QuestionOnT.Met`, the existence of a gathering program with more
colours) is not proved in this file; it follows only from the three-colour algorithm of
[Terai2023Gathering] Theorem 6 (hub task 705).
-/

namespace MobilityMatters.Survey.Gathering.FcomSsyncOtakaLower

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- The configurations of the engine for a three-robot program of the model. -/
abbrev Cf (alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3) :=
  Common.Configuration (Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg)
    (Assemble.Plane.planeState axes_fcom_ssync.memory)

/-- The robot that robot `i` looks at: the robots `0` and `1` share a point and look at robot
`2`; robot `2` looks at robot `0`. -/
def oth3 (i : Fin 3) : Fin 3 := if i = 2 then 0 else 2

/-- The adversary of [Otaka2026TwoState], p. 7, for three robots on two points: each robot gets
the normalised frame in which it stands at the origin and the other point is `(1, 0)` (a direct
similarity, so common chirality holds), and every move reaches its destination (rigid). -/
noncomputable def advOf3 {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3} (c : Cf alg) :
    Plane.PlaneAdv 3 :=
  ⟨fun i => TwoRobotNormalised.frameAt (c i).1.1 (c (oth3 i)).1.1, fun _ => 1⟩

/-- The invariant of the execution: robots `0` and `1` are identical (same point, same colour,
same state), and robot `2` stands at another point. -/
def Good {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3} (c : Cf alg) : Prop :=
  c 0 = c 1 ∧ (c 0).1.1 ≠ (c 2).1.1

theorem good_other {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3} {c : Cf alg} (hg : Good c)
    (i j : Fin 3) (hij : (c j).1.1 ≠ (c i).1.1) : c j = c (oth3 i) := by
  obtain ⟨h01, hne⟩ := hg
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact absurd (congrArg (fun x => x.1.1) h01).symm hij
  · rfl
  · exact absurd (congrArg (fun x => x.1.1) h01) hij
  · exact absurd rfl hij
  · rfl
  · rfl
  · exact h01.symm
  · exact absurd rfl hij

theorem good_oth {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3} {c : Cf alg} (hg : Good c)
    (i : Fin 3) : (c i).1.1 ≠ (c (oth3 i)).1.1 := by
  obtain ⟨h01, hne⟩ := hg
  fin_cases i
  · exact hne
  · show (c 1).1.1 ≠ (c 2).1.1
    rw [← h01]; exact hne
  · exact Ne.symm hne

theorem frame_local {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3} {c : Cf alg} (hg : Good c)
    (i : Fin 3) :
    ((advOf3 c).frames i).toLocal (c i).1.1 = 0 ∧
      ((advOf3 c).frames i).toLocal (c (oth3 i)).1.1 = TwoRobotNormalised.e1 := by
  have h := good_oth hg i
  show (TwoRobotNormalised.frameAt (c i).1.1 (c (oth3 i)).1.1).toLocal (c i).1.1 = 0 ∧
    (TwoRobotNormalised.frameAt (c i).1.1 (c (oth3 i)).1.1).toLocal (c (oth3 i)).1.1 =
      TwoRobotNormalised.e1
  rw [TwoRobotNormalised.frameAt_of_ne h]
  exact ⟨TwoRobotNormalised.nf_toLocal_self _ _ h, TwoRobotNormalised.nf_toLocal_other _ _ h⟩

/-- The erased view of a robot under the adversary: itself at the origin, the two points, and the
colour `b` of the robots at the other point at `(1, 0)`. -/
noncomputable def cv3 (alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3) (b : Fin alg.c) :
    Plane.planeView (axes_fcom_ssync.multiplicity.level) (axes_fcom_ssync.memory.access) alg.c 3 :=
  (⟨0, TwoRobotNormalised.seen2, none,
    Common.Multiplicity.observe .none {(TwoRobotNormalised.e1, b)}⟩ :
    Plane.LightView .none (Fin alg.c) 3)

/-- **The local-unaware view** of every robot is `cv3` of the colour at the other point: a robot
does not see the robot that shares its point ([Otaka2026TwoState] p. 5). -/
theorem view_unaware {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3} (c : Cf alg)
    (hg : Good c) (i : Fin 3) :
    Plane.planeSnapshot.view _ (Assemble.Plane.LocalUnawareLook.unawareLook axes_fcom_ssync alg
      (advOf3 c) (fun j => (c j).1) i) = cv3 alg (c (oth3 i)).1.2 := by
  obtain ⟨hF0, hF1⟩ := frame_local hg i
  have hoth := good_oth hg i
  have hS : ∀ j, j ∈ Assemble.Plane.sightRobots Plane.Visibility.unlimited
      (fun c i j => Assemble.Plane.LocalUnawareLook.unawareSight axes_fcom_ssync c i j)
      (fun j => (c j).1.1) i ↔ (c j).1.1 ≠ (c i).1.1 := by
    intro j
    unfold Assemble.Plane.sightRobots Plane.visibleRobots
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, -, h⟩; exact h
    · intro h
      exact ⟨⟨Finset.mem_univ _, fun hji => h (by rw [hji]), trivial⟩,
        fun h' => absurd h' (by decide), h⟩
  show (⟨((advOf3 c).frames i).toLocal (c i).1.1,
      Common.Multiplicity.observe .none (Assemble.Plane.sightPositions Plane.Visibility.unlimited
        (fun c i j => Assemble.Plane.LocalUnawareLook.unawareSight axes_fcom_ssync c i j)
        ((advOf3 c).frames i) (fun j => (c j).1.1) i), none,
      Common.Multiplicity.observe .none (Assemble.Plane.sightColoredRobots Plane.Visibility.unlimited
        (fun c i j => Assemble.Plane.LocalUnawareLook.unawareSight axes_fcom_ssync c i j)
        ((advOf3 c).frames i) (fun j => (c j).1.1) (fun j => (c j).1.2) i)⟩ :
      Plane.LightView .none (Fin alg.c) 3) = cv3 alg (c (oth3 i)).1.2
  unfold cv3
  rw [hF0]
  congr 1
  · ext x
    simp only [Common.Multiplicity.observe, TwoRobotNormalised.seen2, Multiset.mem_toFinset,
      Assemble.Plane.sightPositions, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
      Multiset.mem_singleton, hF0]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inl h
      · right
        rw [good_other hg i j ((hS j).1 hj), hF1]
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨oth3 i, (hS _).2 (Ne.symm hoth), by rw [hF1, h]⟩
  · ext x
    simp only [Common.Multiplicity.observe, Multiset.mem_toFinset,
      Assemble.Plane.sightColoredRobots, Multiset.mem_map, Finset.mem_val,
      Multiset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [good_other hg i j ((hS j).1 hj), hF1]
    · rintro rfl
      exact ⟨oth3 i, (hS _).2 (Ne.symm hoth), by rw [hF1]⟩

/-- One round of an active robot: it moves to the global point of its destination in the
normalised frame and shows the colour its program computes on the erased view. -/
theorem step_active3 {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3}
    (hLU : Assemble.Plane.LocalUnawareLook.LocalUnaware alg) (c : Cf alg) (hg : Good c)
    (A : Set (Fin 3)) (i : Fin 3) (hi : i ∈ A) :
    Common.step (Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg)
        (Assemble.Plane.PlaneAlgo.algorithm axes_fcom_ssync alg) A (advOf3 c) c i =
      (((TwoRobotNormalised.frameAt (c i).1.1 (c (oth3 i)).1.1).toGlobal
          (alg.compute (cv3 alg (c (oth3 i)).1.2)).2.2,
        (alg.compute (cv3 alg (c (oth3 i)).1.2)).2.1),
        (alg.compute (cv3 alg (c (oth3 i)).1.2)).1) := by
  have hc : (Assemble.Plane.PlaneAlgo.algorithm axes_fcom_ssync alg).compute (c i).2
      ((Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg).look (advOf3 c)
        (fun j => (c j).1) i) = alg.compute (cv3 alg (c (oth3 i)).1.2) := by
    show alg.compute (Plane.planeSnapshot.view _
      ((Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg).look (advOf3 c)
        (fun j => (c j).1) i)) = _
    rw [(hLU (advOf3 c) (fun j => (c j).1) i).1, view_unaware c hg i]
  simp only [Common.step, ite_eq_left hi]
  rw [hc]
  rfl

/-- The robots activated by a move of the colour game: the pair `{0, 1}` plays robot `0` of the
two-robot game, robot `2` plays robot `1`. -/
def actSet3 : TwoRobotColourGame.Move → Set (Fin 3)
  | .r0 => {0, 1}
  | .r1 => {2}
  | .both => Set.univ

theorem mem01 (m : TwoRobotColourGame.Move) : (0 : Fin 3) ∈ actSet3 m ↔ (1 : Fin 3) ∈ actSet3 m := by
  cases m <;> simp [actSet3]

/-- The colour game of the program under the adversary: the class of the destination and the new
colour depend on the colour at the other point only (FCOM). -/
noncomputable def game3 (alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3) :
    TwoRobotColourGame.Game (Fin alg.c) where
  x := alg.initLight
  D := fun _ b => TwoRobotNormalised.cls (alg.compute (cv3 alg b)).2.2
  N := fun _ b => (alg.compute (cv3 alg b)).2.1

/-- **A safe move keeps the invariant**, and the colours follow the game. -/
theorem step_safe3 {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3}
    (hLU : Assemble.Plane.LocalUnawareLook.LocalUnaware alg) (c : Cf alg) (hg : Good c)
    (m : TwoRobotColourGame.Move) (hs : (game3 alg).safe ((c 0).1.2, (c 2).1.2) m) :
    Good (Common.step (Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg)
        (Assemble.Plane.PlaneAlgo.algorithm axes_fcom_ssync alg) (actSet3 m) (advOf3 c) c) ∧
      (((Common.step (Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg)
        (Assemble.Plane.PlaneAlgo.algorithm axes_fcom_ssync alg) (actSet3 m) (advOf3 c) c) 0).1.2,
       ((Common.step (Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg)
        (Assemble.Plane.PlaneAlgo.algorithm axes_fcom_ssync alg) (actSet3 m) (advOf3 c) c) 2).1.2) =
        (game3 alg).next ((c 0).1.2, (c 2).1.2) m := by
  obtain ⟨h01, hne⟩ := hg
  have hg' : Good c := ⟨h01, hne⟩
  set c' := Common.step (Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg)
    (Assemble.Plane.PlaneAlgo.algorithm axes_fcom_ssync alg) (actSet3 m) (advOf3 c) c with hc'
  set D0 := (alg.compute (cv3 alg (c 2).1.2)).2.2 with hD0
  set D2 := (alg.compute (cv3 alg (c 0).1.2)).2.2 with hD2
  have a0 : 0 ∈ actSet3 m → c' 0 =
      (((TwoRobotNormalised.nf (c 0).1.1 (c 2).1.1 hne).toGlobal D0,
        (alg.compute (cv3 alg (c 2).1.2)).2.1), (alg.compute (cv3 alg (c 2).1.2)).1) := by
    intro hA
    rw [hc', step_active3 hLU c hg' _ 0 hA]
    show (((TwoRobotNormalised.frameAt (c 0).1.1 (c 2).1.1).toGlobal D0,
      (alg.compute (cv3 alg (c 2).1.2)).2.1), (alg.compute (cv3 alg (c 2).1.2)).1) = _
    rw [TwoRobotNormalised.frameAt_of_ne hne]
  have a1 : 1 ∈ actSet3 m → c' 1 = c' 0 := by
    intro hA
    rw [a0 ((mem01 m).2 hA), hc', step_active3 hLU c hg' _ 1 hA]
    show (((TwoRobotNormalised.frameAt (c 1).1.1 (c 2).1.1).toGlobal
      (alg.compute (cv3 alg (c 2).1.2)).2.2, (alg.compute (cv3 alg (c 2).1.2)).2.1),
      (alg.compute (cv3 alg (c 2).1.2)).1) = _
    rw [← h01, TwoRobotNormalised.frameAt_of_ne hne]
  have a2 : 2 ∈ actSet3 m → c' 2 =
      (((TwoRobotNormalised.nf (c 2).1.1 (c 0).1.1 (Ne.symm hne)).toGlobal D2,
        (alg.compute (cv3 alg (c 0).1.2)).2.1), (alg.compute (cv3 alg (c 0).1.2)).1) := by
    intro hA
    rw [hc', step_active3 hLU c hg' _ 2 hA]
    show (((TwoRobotNormalised.frameAt (c 2).1.1 (c 0).1.1).toGlobal D2,
      (alg.compute (cv3 alg (c 0).1.2)).2.1), (alg.compute (cv3 alg (c 0).1.2)).1) = _
    rw [TwoRobotNormalised.frameAt_of_ne (Ne.symm hne)]
  have i0 : 0 ∉ actSet3 m → c' 0 = c 0 := fun hA => Common.step_inactive _ _ _ _ c hA
  have i1 : 1 ∉ actSet3 m → c' 1 = c 1 := fun hA => Common.step_inactive _ _ _ _ c hA
  have i2 : 2 ∉ actSet3 m → c' 2 = c 2 := fun hA => Common.step_inactive _ _ _ _ c hA
  have e01 : c' 0 = c' 1 := by
    by_cases h : (0 : Fin 3) ∈ actSet3 m
    · exact (a1 ((mem01 m).1 h)).symm
    · rw [i0 h, i1 (fun h' => h ((mem01 m).2 h')), h01]
  have g0 := TwoRobotNormalised.nf_toGlobal_eq_other (c 0).1.1 (c 2).1.1 hne D0
  have g2 := TwoRobotNormalised.nf_toGlobal_eq_other (c 2).1.1 (c 0).1.1 (Ne.symm hne) D2
  have z0 := TwoRobotNormalised.nf_toGlobal_eq_self (c 0).1.1 (c 2).1.1 hne D0
  have z2 := TwoRobotNormalised.nf_toGlobal_eq_self (c 2).1.1 (c 0).1.1 (Ne.symm hne) D2
  cases m with
  | r0 =>
    have hs' : TwoRobotNormalised.cls D0 ≠ .hit := hs
    rw [Ne, TwoRobotNormalised.cls_hit] at hs'
    have hA0 : (0 : Fin 3) ∈ actSet3 .r0 := by simp [actSet3]
    have hA2 : (2 : Fin 3) ∉ actSet3 .r0 := by simp [actSet3]
    refine ⟨⟨e01, ?_⟩, ?_⟩
    · rw [a0 hA0, i2 hA2]
      exact fun h => hs' (g0.1 h)
    · rw [a0 hA0, i2 hA2]; rfl
  | r1 =>
    have hs' : TwoRobotNormalised.cls D2 ≠ .hit := hs
    rw [Ne, TwoRobotNormalised.cls_hit] at hs'
    have hA0 : (0 : Fin 3) ∉ actSet3 .r1 := by simp [actSet3]
    have hA2 : (2 : Fin 3) ∈ actSet3 .r1 := by simp [actSet3]
    refine ⟨⟨e01, ?_⟩, ?_⟩
    · rw [i0 hA0, a2 hA2]
      exact fun h => hs' (g2.1 h.symm)
    · rw [i0 hA0, a2 hA2]; rfl
  | both =>
    have hs' : (TwoRobotNormalised.cls D0 = .hit ∧ TwoRobotNormalised.cls D2 ≠ .stay) ∨
        (TwoRobotNormalised.cls D2 = .hit ∧ TwoRobotNormalised.cls D0 ≠ .stay) ∨
        (TwoRobotNormalised.cls D0 = .stay ∧ TwoRobotNormalised.cls D2 = .stay) := hs
    have hA0 : (0 : Fin 3) ∈ actSet3 .both := Set.mem_univ _
    have hA2 : (2 : Fin 3) ∈ actSet3 .both := Set.mem_univ _
    refine ⟨⟨e01, ?_⟩, ?_⟩
    · rw [a0 hA0, a2 hA2]
      show (TwoRobotNormalised.nf (c 0).1.1 (c 2).1.1 hne).toGlobal D0 ≠
        (TwoRobotNormalised.nf (c 2).1.1 (c 0).1.1 (Ne.symm hne)).toGlobal D2
      rcases hs' with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, h1⟩
      · intro h
        have e : (TwoRobotNormalised.nf (c 0).1.1 (c 2).1.1 hne).toGlobal D0 = (c 2).1.1 :=
          g0.2 (TwoRobotNormalised.cls_hit.1 h0)
        have hz : D2 = 0 := z2.1 (h.symm.trans e)
        exact h1 (by rw [hz]; exact TwoRobotNormalised.cls_zero)
      · intro h
        have e : (TwoRobotNormalised.nf (c 2).1.1 (c 0).1.1 (Ne.symm hne)).toGlobal D2 =
            (c 0).1.1 := g2.2 (TwoRobotNormalised.cls_hit.1 h1)
        have hz : D0 = 0 := z0.1 (h.trans e)
        exact h0 (by rw [hz]; exact TwoRobotNormalised.cls_zero)
      · intro h
        have hD0' : D0 ≠ TwoRobotNormalised.e1 := fun h' => by
          rw [TwoRobotNormalised.cls_hit.2 h'] at h0; exact absurd h0 (by decide)
        have hD2' : D2 ≠ TwoRobotNormalised.e1 := fun h' => by
          rw [TwoRobotNormalised.cls_hit.2 h'] at h1; exact absurd h1 (by decide)
        have e0 := z0.2 ((TwoRobotNormalised.cls_stay hD0').1 h0)
        have e2 := z2.2 ((TwoRobotNormalised.cls_stay hD2').1 h1)
        exact hne (e0.symm.trans (h.trans e2))
    · rw [a0 hA0, a2 hA2]; rfl

/-- The configurations of the execution that plays the schedule `μ`. -/
noncomputable def confSeq3 {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3}
    (μ : ℕ → TwoRobotColourGame.Move) (c0 : Cf alg) : ℕ → Cf alg
  | 0 => c0
  | t + 1 => Common.step (Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg)
      (Assemble.Plane.PlaneAlgo.algorithm axes_fcom_ssync alg) (actSet3 (μ t))
      (advOf3 (confSeq3 μ c0 t)) (confSeq3 μ c0 t)

/-- **Along a safe schedule the invariant holds**: the pair never meets robot `2`. -/
theorem confSeq3_good {alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3}
    (hLU : Assemble.Plane.LocalUnawareLook.LocalUnaware alg) (μ : ℕ → TwoRobotColourGame.Move)
    (hs : ∀ t, (game3 alg).safe ((game3 alg).state μ t) (μ t))
    (c0 : Cf alg) (h0 : Good c0) (hl0 : (c0 0).1.2 = alg.initLight)
    (hl2 : (c0 2).1.2 = alg.initLight) (t : ℕ) :
    Good (confSeq3 μ c0 t) ∧
      ((confSeq3 μ c0 t 0).1.2, (confSeq3 μ c0 t 2).1.2) = (game3 alg).state μ t := by
  induction t with
  | zero =>
    refine ⟨h0, ?_⟩
    show ((c0 0).1.2, (c0 2).1.2) = (alg.initLight, alg.initLight)
    rw [hl0, hl2]
    rfl
  | succ t ih =>
    have hsafe := hs t
    rw [← ih.2] at hsafe
    obtain ⟨hg', hcol⟩ := step_safe3 hLU (confSeq3 μ c0 t) ih.1 (μ t) hsafe
    refine ⟨hg', ?_⟩
    show _ = (game3 alg).next ((game3 alg).state μ t) (μ t)
    rw [← ih.2]
    exact hcol

/-- The normalised frames are direct similarities: they meet common chirality. -/
theorem frameAt_chirality (p q : Plane.P) :
    (TwoRobotNormalised.frameAt p q).similarity ∈ Common.Plane.chiralityFrames := by
  rw [Plane.mem_chiralityFrames_similarity]
  unfold TwoRobotNormalised.frameAt
  split_ifs with h
  · simp [TwoRobotNormalised.idFrame]
  · have hr := TwoRobotNormalised.rr_pos h
    have hs := TwoRobotNormalised.rr_sq p q
    simp only [TwoRobotNormalised.nf, Matrix.det_fin_two_of]
    field_simp
    nlinarith [hs]

/-- Three robots: two at the origin, one at `(1, 0)`. -/
noncomputable def inst3 : Assemble.Plane.PlaneInstance 3 :=
  ⟨![0, 0, TwoRobotNormalised.e1], 0⟩

/-- The world of the three-robot instance. -/
noncomputable def w3 : model_fcom_ssync.World :=
  ⟨⟨3, inst3⟩, ⟨le_refl 3, trivial, trivial⟩⟩

theorem readings_not_events :
    ¬ (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync
      goal_fcom_ssync).events := fun h => by cases h.1

/-- [Otaka2026TwoState] Theorem 1 / Theorem 2(1): no local-unaware FCOM program with at most two
colours gathers every admitted instance of the generated model. -/
theorem otaka_two_colours_impossible :
    QuestionOnT model_fcom_ssync (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite := by
  rintro ⟨u, C, -, hc, -, -, hall⟩
  have h3 : Assemble.Plane.TeamOk goal_fcom_ssync.team 3 := le_refl 3
  have hrun : ∀ x : Unit, Assemble.Plane.Compose.uniformRun axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)
      (Assemble.Plane.LocalUnawareLook.admitsIdle parts_fcom_ssync axes_fcom_ssync
        goal_fcom_ssync rfl) u x 3 = ⟨3, u.1.run 3, u.2 3 h3⟩ := by
    intro x
    unfold Assemble.Plane.Compose.uniformRun
    exact dite_eq_left h3
  have hcov : Covers model_fcom_ssync Bound.finite C u w3 := by
    refine ⟨?_, trivial⟩
    change (Assemble.Plane.Compose.uniformRun axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)
      (Assemble.Plane.LocalUnawareLook.admitsIdle parts_fcom_ssync axes_fcom_ssync
        goal_fcom_ssync rfl) u () 3).1 = 3
    rw [hrun]
  have hcw := hc w3 ⟨hcov, trivial⟩
  change (Assemble.Plane.Compose.uniformRun axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)
      (Assemble.Plane.LocalUnawareLook.admitsIdle parts_fcom_ssync axes_fcom_ssync
        goal_fcom_ssync rfl) u () 3).2.1.c ≤ 2 at hcw
  rw [hrun] at hcw
  have hS := hall w3 ⟨hcov, trivial⟩
  change (Assemble.Plane.Compose.modelOf axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync
        goal_fcom_ssync)).Solves
    (Assemble.Plane.Compose.uniformRun axes_fcom_ssync goal_fcom_ssync
      (Assemble.Plane.LocalUnawareLook.readings parts_fcom_ssync axes_fcom_ssync goal_fcom_ssync)
      (Assemble.Plane.LocalUnawareLook.admitsIdle parts_fcom_ssync axes_fcom_ssync
        goal_fcom_ssync rfl) u () 3) w3 at hS
  rw [hrun] at hS
  obtain ⟨-, hS⟩ := hS
  rw [ite_eq_right readings_not_events] at hS
  -- the program run by the three robots, and its local unawareness
  let alg : Assemble.Plane.PlaneAlgo axes_fcom_ssync 3 := (u.1.run 3).at 0
  have hLU : Assemble.Plane.LocalUnawareLook.LocalUnaware alg := (u.2 3 h3).2 0
  have hcard : Fintype.card (Fin alg.c) ≤ 2 := by
    rw [Fintype.card_fin]; exact hcw
  obtain ⟨μ, hs, hf0, hf1⟩ := TwoRobotColourGame.wins_fcom_two (game3 alg) hcard
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  let c0 : Cf alg := Assemble.Plane.PlaneInstance.initialConf axes_fcom_ssync alg rfl inst3
  have hg0 : Good c0 := by
    refine ⟨rfl, ?_⟩
    show inst3.start 0 ≠ inst3.start 2
    simpa [inst3] using TwoRobotNormalised.e1_ne_zero.symm
  let ex : Common.Execution (Assemble.Plane.PlaneAlgo.system axes_fcom_ssync alg)
      (Assemble.Plane.PlaneAlgo.algorithm axes_fcom_ssync alg) :=
    { conf := confSeq3 μ c0
      sched := fun t => actSet3 (μ t)
      adv := fun t => advOf3 (confSeq3 μ c0 t)
      step_eq := fun _ => rfl }
  have hfair : ex.sched.Fair := by
    intro a t
    fin_cases a
    · obtain ⟨t', ht', h⟩ := hf0 t
      refine ⟨t', ht', ?_⟩
      show (0 : Fin 3) ∈ actSet3 (μ t')
      cases hm : μ t' <;> rw [hm] at h <;> simp_all [actSet3, TwoRobotColourGame.Move.act0]
    · obtain ⟨t', ht', h⟩ := hf0 t
      refine ⟨t', ht', ?_⟩
      show (1 : Fin 3) ∈ actSet3 (μ t')
      cases hm : μ t' <;> rw [hm] at h <;> simp_all [actSet3, TwoRobotColourGame.Move.act0]
    · obtain ⟨t', ht', h⟩ := hf1 t
      refine ⟨t', ht', ?_⟩
      show (2 : Fin 3) ∈ actSet3 (μ t')
      cases hm : μ t' <;> rw [hm] at h <;> simp_all [actSet3, TwoRobotColourGame.Move.act1]
  have hne : ∀ t, (ex.sched t).Nonempty := by
    intro t
    show (actSet3 (μ t)).Nonempty
    cases μ t
    · exact ⟨0, by simp [actSet3]⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, Set.mem_univ _⟩
  have hres := hS rfl ex.toRun rfl ⟨hne, hfair⟩
    (fun t i => frameAt_chirality _ _)
    ((Assemble.Plane.Compose.Parts.none_holdsRun parts_fcom_ssync
      (goal := goal_fcom_ssync) ex.toRun rfl).2 ex.noFaults)
  have hgat := (Assemble.Plane.Compose.Parts.gathering_goalRun_none parts_fcom_ssync
    (goal := goal_fcom_ssync) (g := goal_fcom_ssync) ex.toRun (0 : Multiset Plane.P) rfl rfl).1 hres
  simp only [Assemble.Plane.gatheringHolds, Survey.Gathering.Gathers, Specs.GathersPlane] at hgat
  obtain ⟨T, p, hp⟩ := hgat
  have hT := (confSeq3_good hLU μ hs c0 hg0 rfl rfl T).1.2
  exact hT ((hp T le_rfl 0).trans (hp T le_rfl 2).symm)

end MobilityMatters.Survey.Gathering.FcomSsyncOtakaLower
