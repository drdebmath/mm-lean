module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.EventCore

@[expose] public section

/-!
# The adversarial (N, K) defected view: a leaf runtime of `gathering/defected-adversarial-one-axis`

Hub task 814 (coordinator ruling 9 Dec 2026 04:3x, item 5): the defected Look is a leaf runtime of
this variant, not engine code in the generated model file. The section below was moved verbatim from
`Survey/Gathering/DefectedAdversarialOneAxisModel.lean`; only its namespace changed
(`DefectedView` → `MobilityMatters.Survey.Gathering.DefectedAdversarialView`, because the
distance-based runtime of hub task 815 already uses `MobilityMatters.Survey.Gathering.DefectedView`).

Source: [Shukla2026Gathering] (arXiv 2603.05788 v1, a preprint), Sect. 2 pp. 4-5 (the adversarial
(N, K) defected view), p. 3 (K may differ between robots), Theorem 6.1 p. 16.

**The defected view** (p. 4): "an adversary selects an arbitrary subset of at most K robot positions
from the set of positions occupied by the other N - 1 robots ... If the number of distinct robot
positions (excluding r_i) is less than or equal to K, then r_i observes all of them. Otherwise, the
adversary selects a subset of exactly K positions"; "a robot always observes its own position"
(p. 5); "The subset of observed positions may vary across the activation cycles" (p. 4).

The plane engine's Look shows every robot in sight. This file gives the defected Look without
changing the engine: `system` is the engine's system whose adversary also chooses, at each Look of a
robot `i`, a set `S i` of positions, and whose Look is the engine's `sightLook` with the sight
"`j`'s position is in `S i`". Its move is the engine's `planeMove`, so the non-rigid rule (a robot
stops at its target or after at least delta, `stopPoint`) is built into the move and is not a run
predicate: the hand-written `Admitted` drops none of the engine's run conditions. An event run is
admitted when it starts in the instance, its frames meet the frames meaning of the variant
(`Parts.framesOkRun`, unchanged), at every Look of `i` the choice is legal for the configuration of
that Look (`LegalSelection`) and every robot completes infinitely many cycles (no faults). `solves`
and `timeBound` quantify over every `K` with `1 ≤ K i ≤ k - 2` (`KOk`), `meets` over some.

`algorithm` and `paths` restate `PlaneAlgo.algorithm` and `PlaneEvents.planePaths` field by field:
those are typed over `PlaneAlgo.system` (adversary `PlaneAdv k`), while the adversary of `system`
here is `PlaneAdv k × (Fin k → Finset P)`, so they cannot be reused definitionally.

Declared deviation (tracker D8, approved 9 Dec 2026): the own position is never one of the K
(`othersPositions` removes it), see the model file.

| fact | Lean name | status |
|---|---|---|
| the adversary always has a legal choice | `exists_legalSelection` | PROVED |
| at most K other positions: all are seen | `legalSelection_all` | PROVED |
| more than K: exactly K are seen | `legalSelection_card` | PROVED |
| the positions in sight are the own one and the chosen ones | `sightPositions_toFinset` | PROVED |
| the defected readings admit the idle program | `admitsIdle` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.DefectedAdversarialView

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Compose

noncomputable section

variable {k : ℕ}

/-- The distinct positions occupied by the robots other than `i`, minus the position of `i`. -/
def othersPositions (c : Fin k → P) (i : Fin k) : Finset P :=
  ((Finset.univ.erase i).image c).erase (c i)

/-- A legal choice of the adversary at a Look of `i`: `K` of those positions, or all of them. -/
def LegalSelection (K : ℕ) (c : Fin k → P) (i : Fin k) (S : Finset P) : Prop :=
  S ⊆ othersPositions c i ∧ S.card = min K (othersPositions c i).card

/-- The parameters `K` of the robots: `1 ≤ K i ≤ k - 2`. -/
def KOk (k : ℕ) (K : Fin k → ℕ) : Prop := ∀ i, 1 ≤ K i ∧ K i ≤ k - 2

/-- The adversary always has a legal choice. -/
theorem exists_legalSelection (K : ℕ) (c : Fin k → P) (i : Fin k) :
    ∃ S, LegalSelection K c i S := by
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (min_le_right K (othersPositions c i).card)
  exact ⟨S, hS, hc⟩

/-- When at most `K` other positions are occupied, the robot sees all of them. -/
theorem legalSelection_all {K : ℕ} {c : Fin k → P} {i : Fin k} {S : Finset P}
    (hS : LegalSelection K c i S) (hK : (othersPositions c i).card ≤ K) :
    S = othersPositions c i :=
  Finset.eq_of_subset_of_card_le hS.1 (by rw [hS.2, min_eq_right hK])

/-- Otherwise it sees exactly `K` of them. -/
theorem legalSelection_card {K : ℕ} {c : Fin k → P} {i : Fin k} {S : Finset P}
    (hS : LegalSelection K c i S) (hK : K ≤ (othersPositions c i).card) : S.card = K := by
  rw [hS.2, min_eq_left hK]

/-- **The defected Look sees its own position and the chosen positions, nothing else**: the
positions in sight (before the multiplicity reading) are, as a set, the own position and the
adversary's choice `S`, in the robot's local frame. -/
theorem sightPositions_toFinset (F : Frame) (c : Config k) (i : Fin k) {S : Finset P}
    (hS : S ⊆ othersPositions c i) :
    (sightPositions Visibility.unlimited (fun c _ j => c j ∈ S) F c i).toFinset =
      insert (F.toLocal (c i)) (S.image F.toLocal) := by
  classical
  ext x
  simp only [sightPositions, sightRobots, visibleRobots, Multiset.mem_toFinset,
    Multiset.mem_cons, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, ⟨⟨_, _⟩, hj⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c j, hj, rfl⟩
  · rintro (h | ⟨p, hp, rfl⟩)
    · exact Or.inl h
    · have := hS hp
      simp only [othersPositions, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
        and_true] at this
      obtain ⟨_, j, hji, rfl⟩ := this
      exact Or.inr ⟨j, ⟨⟨hji, by simp [Visibility.Sees, SeesUnlimited]⟩, hp⟩, rfl⟩

/-- The system of the defected view. -/
def system (axes : PlaneAxes) (alg : PlaneAlgo axes k) : System (Fin k) where
  Pos := P
  Light := planeLight (axes.memory.access) alg.c
  Snap := planeSnapshot (axes.multiplicity.level) (axes.memory.access) alg.c k
  Act := P
  Adv := PlaneAdv k × (Fin k → Finset P)
  look := fun a cfg i => sightLook k (axes.multiplicity.level) (axes.visibility.visibility)
    (axes.memory.access) alg.c (fun c i' j => c j ∈ a.2 i') a.1 cfg i
  move := fun a cfg i x => planeMove (axes.movement.movement) a.1 cfg i x

/-- The program run in the defected system (the engine's `PlaneAlgo.algorithm`). -/
def algorithm (axes : PlaneAxes) (alg : PlaneAlgo axes k) :
    Algorithm (system axes alg) (planeState (axes.memory)) where
  init := alg.init
  initLight := alg.initLight
  compute := fun _ snap => alg.compute (planeSnapshot.view (axes.memory.access) snap)

/-- The paths of the plane in the defected system (the engine's `planePaths`). -/
def paths (axes : PlaneAxes) (alg : PlaneAlgo axes k) : MobilityMatters.Assemble.PlaneEvents.Paths (system axes alg) where
  on := fun (x y z : P) => z ∈ segment ℝ x y
  write := fun snap old new =>
    if axes.keepLight && alg.keep (planeSnapshot.view (axes.memory.access) snap) then old
    else new

/-- The **event runs** (ASYNC) of the defected system. -/
abbrev DRun (axes : PlaneAxes) (alg : PlaneAlgo axes k) :=
  MobilityMatters.Assemble.PlaneEvents.ERun (system axes alg) (algorithm axes alg) (paths axes alg)

/-- The positions of a run at time `t`. -/
def DRun.posAt {axes : PlaneAxes} {alg : PlaneAlgo axes k} (r : DRun axes alg) : ℕ → Config k :=
  fun t i => (r.pos t i : P)

/-- At every Look of `i` the adversary's choice is legal for the configuration of that Look. -/
def DRun.Defected {axes : PlaneAxes} {alg : PlaneAlgo axes k} (K : Fin k → ℕ) (r : DRun axes alg) :
    Prop :=
  ∀ t i, r.Looks t i → LegalSelection (K i) (r.posAt t) i ((r.adv t).2 i)

/-- The initial configuration of an instance. -/
def initialConf (axes : PlaneAxes) (alg : PlaneAlgo axes k) {k' : ℕ} (h : k' = k)
    (w : PlaneInstance k') : Configuration (system axes alg) (planeState (axes.memory)) :=
  fun i => ((w.start (Fin.cast h.symm i), alg.initLight), alg.init)

/-- An **admitted** run: the start, the frames of the variant, legal defected choices for `K`, and
every robot completes infinitely many cycles (no faults). -/
def Admitted (X : Parts) (axes : PlaneAxes) {alg : PlaneAlgo axes k}
    (c₀ : Configuration (system axes alg) (planeState (axes.memory))) (K : Fin k → ℕ)
    (r : DRun axes alg) : Prop :=
  r.c₀ = c₀ ∧ X.framesOkRun axes alg (fun m => (r.adv m).1) ∧ r.Defected K ∧
    ∀ i T, ∃ t ≥ T, r.Completes t i

/-- The **event branch** of the defected model; `K` is the adversary's, `1 ≤ K i ≤ k - 2`. -/
def events (X : Parts) (axes : PlaneAxes) : EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ K, KOk k K ∧ ∃ r : DRun axes (prog.at w.2.pattern),
      Admitted X axes (initialConf axes (prog.at w.2.pattern) h w.2) K r ∧
      X.goal.holdsEv X.faults r.posAt ∅ (fun _ => 0) w.2.pattern
  solves k prog w :=
    ∀ h : w.1 = k, ∀ K, KOk k K → ∀ r : DRun axes (prog.at w.2.pattern),
      Admitted X axes (initialConf axes (prog.at w.2.pattern) h w.2) K r →
      X.goal.holdsEv X.faults r.posAt ∅ (fun _ => 0) w.2.pattern
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ K, KOk k K → ∀ r : DRun axes (prog.at w.2.pattern),
      Admitted X axes (initialConf axes (prog.at w.2.pattern) h w.2) K r →
      ∀ T, r.EpochsOn Set.univ m 0 T →
        X.goal.holdsEvFrom X.faults r.posAt ∅ (fun _ => 0) w.2.pattern T

/-- The readings of the parts with the defected event branch. -/
def readings (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) : Readings axes :=
  { X.readings axes goal with ev := events X axes }

/-- The defected readings admit the idle program (the admissibility is the parts'). -/
theorem admitsIdle (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (h : X.memory.access = axes.memory.access) : (readings X axes goal).AdmitsIdle goal :=
  X.admitsIdle axes goal h

end

end MobilityMatters.Survey.Gathering.DefectedAdversarialView
