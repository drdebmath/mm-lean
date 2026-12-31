module

public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-!
# Local-unaware FCOM robots in the plane

Hand-written (hub task 118, 17 Nov 2026). The FCOM look of the engine (`Memory/Fcom.lean`,
`access := .others`) gives a robot the lights of **every** other robot it sees, those at its own
point included: the robots are *local-aware*. [Otaka2026TwoState] p. 5: "If any robot ri can
observe the other robots located on pi, it is said to be local-aware. Otherwise, it is said to be
local-unaware." Theorem 2(1) of [Otaka2026TwoState] (p. 8, 3 colours are optimal) and Theorem 6 of
[Terai2023Gathering] (p. 22; Algorithm 2: "external-light, rigid, 3 colors (A,B,C),
local-unawareness, set-view, SSYNC") are for local-unaware robots; with local awareness 2 colours
suffice ([Terai2023Gathering] Theorem 7, p. 23).

This file gives the model of the local-unaware robots without changing the engine: the composed
model `composeT` admits only the programs that are **local-unaware** (`LocalUnaware`): on every
snapshot of the engine they compute what they compute on the snapshot of the local-unaware look
(`unawareLook`: the robots at the observer's point are left out of its sight; its own position is
kept, as in every snapshot). The engine's look, the parts, the axes and the assumptions of the
variant are unchanged.

The fidelity of this restriction, for FCOM robots without multiplicity detection and transparent
(the variant `gathering/fcom-ssync`):

| fact | Lean name | status |
|---|---|---|
| the local-unaware view is the engine's view with the lights at the own point erased (`seen` unchanged) | `view_unaware_eq_erase` | PROVED |
| every program of the erased view (`g ∘ eraseOwn`) is local-unaware | `localUnaware_comp_erase` | PROVED |
| a program is local-unaware iff on every view of the engine it reads only the erased view | `localUnaware_iff` | PROVED |
| the idle program is local-unaware (the model admits it) | `idle_localUnaware`, `admitsIdle` | PROVED |
| the model carries the assumptions of the variant | `composeT_assumptions` | PROVED (`rfl`) |

So the admitted programs are exactly the programs of the local-unaware view of the papers.
Out of the fidelity lemmas' scope: other multiplicity levels, opaque robots and other light
accesses (`eraseOwn` is the identity there; `LocalUnaware` itself is defined for every axes).
-/

namespace MobilityMatters.Assemble.Plane.LocalUnawareLook

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose

noncomputable section

/-- The sight of a local-unaware robot: the robots the body lets it see, minus those at its point. -/
def unawareSight (axes : PlaneAxes) {n : ℕ} (c : Config n) (i j : Fin n) : Prop :=
  (axes.opacity = .opaque → axes.sight c i j) ∧ c j ≠ c i

/-- The local-unaware Look. -/
def unawareLook (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k) :
    PlaneAdv k → (Fin k → P × planeLight (axes.memory.access) alg.c) → Fin k →
      planeSnapshot (axes.multiplicity.level) (axes.memory.access) alg.c k :=
  sightLook k (axes.multiplicity.level) (axes.visibility.visibility) (axes.memory.access) alg.c
    (fun c i j => unawareSight axes c i j)

/-- A program is local-unaware: on every snapshot of the engine it does what it does on the
local-unaware snapshot. -/
def LocalUnaware {axes : PlaneAxes} {k : ℕ} (alg : PlaneAlgo axes k) : Prop :=
  ∀ adv cfg i,
    alg.compute (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i)) =
      alg.compute (planeSnapshot.view _ (unawareLook axes alg adv cfg i)) ∧
    alg.keep (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i)) =
      alg.keep (planeSnapshot.view _ (unawareLook axes alg adv cfg i)) ∧
    alg.halt (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i)) =
      alg.halt (planeSnapshot.view _ (unawareLook axes alg adv cfg i))

/-- The readings of the parts, with the local-unaware programs only. -/
def readings (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) : Readings axes :=
  { X.readings axes goal with
    admissible := fun k prog => (X.readings axes goal).admissible k prog ∧
      ∀ F : Multiset P, LocalUnaware (prog.at F) }

theorem idle_localUnaware (axes : PlaneAxes) (k : ℕ) :
    LocalUnaware (PlaneProgram.ofAlgo (idlePlaneAlgo axes k) |>.at 0) := by
  intro adv cfg i
  refine ⟨?_, rfl, rfl⟩
  rcases axes with ⟨_, _, memory, _, _, _, _, opacity⟩
  cases memory <;> cases opacity <;> rfl

theorem admitsIdle (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (h : X.memory.access = axes.memory.access) : (readings X axes goal).AdmitsIdle goal :=
  fun k hk => ⟨X.admitsIdle axes goal h k hk, fun _ => idle_localUnaware axes k⟩

def composeT (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) : MobilityMatters.Formalization.Model :=
  modelOfT axes goal (readings X axes goal) (admitsIdle X axes goal h)

/-! ## Fidelity: the local-unaware programs are exactly the programs of the erased view -/

open Classical in
/-- **The erasure** of the robots at the observer's own point: the FCOM view without
multiplicity detection, with the lights of the robots at the robot's own position removed. This is
what a local-unaware robot cannot read ([Otaka2026TwoState] p. 5). On the other views (another
light access or another multiplicity level) it is the identity; the lemmas below use it only for
FCOM without multiplicity detection, and the model itself does not use it (`LocalUnaware` is
stated on the looks). -/
def eraseOwn {c n : ℕ} : {d : Multiplicity} → {a : Common.LightAccess} →
    planeView d a c n → planeView d a c n
  | .none, .others => fun (v : LightView .none (Fin c) n) =>
      ({ own := v.own, seen := v.seen, ownLight := v.ownLight,
         othersLights := v.othersLights.filter (fun q => q.1 ≠ v.own) } :
        LightView .none (Fin c) n)
  | .none, .none => id
  | .none, .own => id
  | .none, .both => id
  | .weak, _ => id
  | .strong, _ => id

theorem toLocal_injective (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

/-- **(i) The local-unaware view is the erased view.** For FCOM robots without multiplicity
detection and transparent, the view of the local-unaware look is the view of the engine's look
with the lights at the robot's own point erased (`seen` is unchanged: the robot's own position is
in it anyway). -/
theorem view_unaware_eq_erase {axes : PlaneAxes} {k : ℕ} (alg : PlaneAlgo axes k)
    (hd : axes.multiplicity = .none) (ha : axes.memory = .fcom)
    (ho : axes.opacity = .transparent) (adv : PlaneAdv k)
    (cfg : Fin k → P × planeLight (axes.memory.access) alg.c) (i : Fin k) :
    planeSnapshot.view _ (unawareLook axes alg adv cfg i) =
      eraseOwn (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i)) := by
  classical
  cases axes
  simp only at hd ha ho
  subst hd ha ho
  simp only [unawareLook, PlaneAlgo.system, sightLook, planeLightSystem, planeSnapshot.view,
    eraseOwn, PlaneMultiplicity.level, PlaneMemory.access]
  congr 1
  · ext x
    simp only [Multiplicity.observe, sightPositions, visiblePositions, sightRobots,
      Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val]
    constructor
    · rintro (h | ⟨j, hj, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, (Finset.mem_filter.mp hj).1, hx⟩
    · rintro (h | ⟨j, hj, hx⟩)
      · exact Or.inl h
      · by_cases hji : (cfg j).1 = (cfg i).1
        · left; rw [← hx, hji]
        · refine Or.inr ⟨j, Finset.mem_filter.mpr ⟨hj, (by unfold unawareSight; exact ⟨nofun, hji⟩)⟩, hx⟩
  · ext q
    simp only [Multiplicity.observe, sightColoredRobots, visibleColoredRobots, sightRobots,
      Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val]
    rw [Finset.mem_filter]
    simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hj, -, hji⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, hj, rfl⟩, fun h => hji (toLocal_injective _ h)⟩
    · rintro ⟨⟨j, hj, rfl⟩, hne⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, (by
        unfold unawareSight; exact ⟨nofun, fun h => hne (congrArg (adv.frames i).toLocal h)⟩)⟩,
        rfl⟩

/-- The erasure is idempotent. -/
theorem eraseOwn_eraseOwn {c n : ℕ} {d : Multiplicity} {a : Common.LightAccess}
    (v : planeView d a c n) : eraseOwn (eraseOwn v) = eraseOwn v := by
  classical
  cases d <;> cases a <;> try rfl
  change LightView Multiplicity.none (Fin c) n at v
  obtain ⟨own, seen, ownLight, ol⟩ := v
  show (⟨own, seen, ownLight, (ol.filter fun q => q.1 ≠ own).filter fun q => q.1 ≠ own⟩ :
    LightView .none (Fin c) n) = ⟨own, seen, ownLight, ol.filter fun q => q.1 ≠ own⟩
  rw [Finset.filter_filter]
  simp only [and_self]

/-- **(ii) Every program of the erased view is local-unaware.** For FCOM robots without
multiplicity detection and transparent: if the program, the keep flag and the halt flag of `alg`
read the view only through `eraseOwn` (they are `g ∘ eraseOwn`), then `alg` is local-unaware. So
the admitted programs of `composeT` include every program of the local-unaware view. -/
theorem localUnaware_comp_erase {axes : PlaneAxes} {k : ℕ} (alg : PlaneAlgo axes k)
    (hd : axes.multiplicity = .none) (ha : axes.memory = .fcom)
    (ho : axes.opacity = .transparent)
    (g : planeView (axes.multiplicity.level) (axes.memory.access) alg.c k →
      planeState (axes.memory) × planeLight (axes.memory.access) alg.c × P)
    (gk gh : planeView (axes.multiplicity.level) (axes.memory.access) alg.c k → Bool)
    (hc : ∀ v, alg.compute v = g (eraseOwn v)) (hk : ∀ v, alg.keep v = gk (eraseOwn v))
    (hh : ∀ v, alg.halt v = gh (eraseOwn v)) : LocalUnaware alg := by
  intro adv cfg i
  have e := view_unaware_eq_erase alg hd ha ho adv cfg i
  have X := (eraseOwn_eraseOwn _).symm.trans (congrArg eraseOwn e.symm)
  exact ⟨((hc _).trans (congrArg g X)).trans (hc _).symm,
    ((hk _).trans (congrArg gk X)).trans (hk _).symm,
    ((hh _).trans (congrArg gh X)).trans (hh _).symm⟩

/-- **The local-unaware programs are exactly the programs of the erased view.** For FCOM robots
without multiplicity detection and transparent, `alg` is local-unaware exactly when, on every view
the engine's look produces, the program, the keep flag and the halt flag give the same result on
the view and on its erasure. -/
theorem localUnaware_iff {axes : PlaneAxes} {k : ℕ} (alg : PlaneAlgo axes k)
    (hd : axes.multiplicity = .none) (ha : axes.memory = .fcom)
    (ho : axes.opacity = .transparent) :
    LocalUnaware alg ↔ ∀ adv cfg i,
      alg.compute (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i)) =
        alg.compute (eraseOwn (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i))) ∧
      alg.keep (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i)) =
        alg.keep (eraseOwn (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i))) ∧
      alg.halt (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i)) =
        alg.halt (eraseOwn (planeSnapshot.view _ ((PlaneAlgo.system axes alg).look adv cfg i))) := by
  constructor
  · intro h adv cfg i
    have e := view_unaware_eq_erase alg hd ha ho adv cfg i
    obtain ⟨h1, h2, h3⟩ := h adv cfg i
    exact ⟨h1.trans (congrArg _ e), h2.trans (congrArg _ e), h3.trans (congrArg _ e)⟩
  · intro h adv cfg i
    have e := view_unaware_eq_erase alg hd ha ho adv cfg i
    obtain ⟨h1, h2, h3⟩ := h adv cfg i
    exact ⟨h1.trans (congrArg _ e.symm), h2.trans (congrArg _ e.symm),
      h3.trans (congrArg _ e.symm)⟩

/-- **(iii)** The model carries the assumptions of the variant. -/
theorem composeT_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) :
    (composeT axes goal X h).assumptions = axesToAssumptions axes goal := rfl

end

end MobilityMatters.Assemble.Plane.LocalUnawareLook
