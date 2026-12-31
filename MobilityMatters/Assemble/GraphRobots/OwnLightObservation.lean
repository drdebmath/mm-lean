module

public import MobilityMatters.Common.Round
public import MobilityMatters.Graphs.Robots

@[expose] public section

/-!
# A graph robot's own light in its view

| Source | Lean declaration | Status |
|---|---|---|
| Nagahama2022Grid §2.2.2, p. 77 | `System.withOwnLight` | DEFINED (own-colour component) |
| GR-self, hub audit #242 | `step_forgetOwnLight`, `execution_conf_forgetOwnLight`, `Run.followsStep_withOwnLight_iff` | PROVED (engine recovery) |
| GR-self, hub audit #242 | `ownLight_eq_of_alone`, `step_readOwnLightFromView`, `step_readUniqueLight` | PROVED (exclusive or one-colour subcases) |
| Nagahama2022Grid Algorithms 10 and 11, pp. 96 and 98 | `step_position_eq_of_tower`, `withOwnLight_separates`, `twoRobotTower_separation` | PROVED (round-level separation) |
| Nagahama2022Grid §§4.3.5–4.3.6 | A1 and B1 (terminating exploration) | WITHHELD (model wiring and exploration proofs pending) |

The separation concerns a common frame and a round activating both robots. Equal internal
states include the lights-only case and the common initial state of a designated start with
private memory. The source's unrestricted ASYNC executions are outside these round lemmas.
-/

namespace MobilityMatters.Common

variable {ι S : Type*}

/-- Add the observing entity's light to its view. The move still uses the original world. -/
def System.withOwnLight (sys : System ι) : System ι where
  Pos := sys.Pos
  Light := sys.Light
  Snap := sys.Light × sys.Snap
  Act := sys.Act
  Adv := sys.Adv
  look adv c i := ((c i).2, sys.look adv c i)
  move := sys.move

/-- Changing the frame of the same robot at a fixed configuration preserves any equality
of its old observations. Its own colour is independent of the frame. -/
theorem System.withOwnLight_look_eq {sys : System ι} {a b : sys.Adv}
    {c : ι → sys.Pos × sys.Light} {i : ι} (h : sys.look a c i = sys.look b c i) :
    sys.withOwnLight.look a c i = sys.withOwnLight.look b c i :=
  congrArg (fun v => ((c i).2, v)) h

/-- Read only the original observation. -/
def Algorithm.forgetOwnLight {sys : System ι} (alg : Algorithm sys S) :
    Algorithm sys.withOwnLight S where
  init := alg.init
  initLight := alg.initLight
  compute s v := alg.compute s v.2

/-- Adding the unused light component preserves the whole round. -/
theorem step_forgetOwnLight {sys : System ι} (alg : Algorithm sys S)
    (active : Set ι) (adv : sys.Adv) (c : Configuration sys S) :
    step sys.withOwnLight alg.forgetOwnLight active adv c = step sys alg active adv c := rfl

/-- The round equality propagates to every time with the same start, schedule and adversary. -/
theorem execution_conf_forgetOwnLight {sys : System ι} {alg : Algorithm sys S}
    (e : Execution sys alg) (e' : Execution sys.withOwnLight alg.forgetOwnLight)
    (h0 : e'.conf 0 = e.conf 0) (hs : e'.sched = e.sched) (ha : e'.adv = e.adv) :
    e'.conf = e.conf := by
  funext t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [e'.step_eq t, e.step_eq t]
    erw [step_forgetOwnLight alg (e'.sched t) (e'.adv t) (e'.conf t), hs, ha, ih]

/-- Regard a relaxed run of the original program as one of the lifted program. -/
def Run.withOwnLight {sys : System ι} {alg : Algorithm sys S} (e : Run sys alg) :
    Run sys.withOwnLight alg.forgetOwnLight :=
  ⟨e.conf, e.sched, e.adv⟩

/-- Each robot in the relaxed run follows exactly the same step after lifting. -/
theorem Run.followsStep_withOwnLight_iff {sys : System ι} {alg : Algorithm sys S}
    (e : Run sys alg) (t : ℕ) (i : ι) :
    e.withOwnLight.FollowsStep t i ↔ e.FollowsStep t i := Iff.rfl

/-- Supply the only colour from the initial light when the light type is a subsingleton. -/
def Algorithm.readUniqueLight {sys : System ι} [Subsingleton sys.Light]
    (alg : Algorithm sys.withOwnLight S) : Algorithm sys S where
  init := alg.init
  initLight := alg.initLight
  compute s v := alg.compute s (alg.initLight, v)

/-- In the one-colour subcase the original view suffices in every round. -/
theorem step_readUniqueLight {sys : System ι} [Subsingleton sys.Light]
    (alg : Algorithm sys.withOwnLight S) (active : Set ι) (adv : sys.Adv)
    (c : Configuration sys S) :
    step sys (alg.readUniqueLight (sys := sys)) active adv c = step sys.withOwnLight alg active adv c := by
  have h (i : ι) : alg.initLight = (c i).1.2 := @Subsingleton.elim sys.Light _ _ _
  funext i
  simp only [step, Algorithm.readUniqueLight, System.withOwnLight, h i]

end MobilityMatters.Common

namespace MobilityMatters.Graphs

open MobilityMatters.Common

variable {V C ι S : Type*} [Fintype ι] [DecidableEq ι]
variable {G : SimpleGraph V} [DecidableEq V] {d : HopDistance G} {φ : ℕ}

/-- A robot alone on its node sees the singleton consisting of its own colour there. -/
theorem ownLight_eq_of_alone (adv : ι → Frame G) (p : ι → V × C) (i : ι)
    (h : ∀ j, j ≠ i → (p j).1 ≠ (p i).1) :
    (hopView G d φ adv p i).colours (hopView G d φ adv p i).origin = {(p i).2} := by
  obtain ⟨colour, hcolour⟩ := Multiset.card_eq_one.mp (hopView_alone_card adv p i h)
  have hmem := hopView_own_colour_mem (d := d) (φ := φ) adv p i
  rw [hcolour] at hmem
  rw [hcolour, Multiset.mem_singleton.mp hmem]

/-- Read the singleton colour if the view supplies one. Otherwise use the default colour. -/
noncomputable def lightAtOrigin (default : C) (view : HopView V C) : C :=
  open Classical in
  if h : ∃ colour, view.colours view.origin = {colour} then Classical.choose h else default

omit [DecidableEq V] in
/-- If the colours at the view origin form the singleton `{colour}`, then `lightAtOrigin` returns `colour`, whatever the default is. -/
private theorem lightAtOrigin_of_singleton (default : C) (view : HopView V C) {colour : C}
    (h : view.colours view.origin = {colour}) : lightAtOrigin default view = colour := by
  classical
  have hex : ∃ c, view.colours view.origin = {c} := ⟨colour, h⟩
  rw [lightAtOrigin, dite_eq_left hex]
  let chosen := Classical.choose hex
  have hc : view.colours view.origin = {chosen} := Classical.choose_spec hex
  have hm : chosen ∈ view.colours view.origin := hc.symm ▸ Multiset.mem_singleton_self chosen
  exact Multiset.mem_singleton.mp (h ▸ hm)

variable [DecidableRel G.Adj]

/-- Use the unique colour on the local origin to implement a program with own-light access. -/
noncomputable def _root_.MobilityMatters.Common.Algorithm.readOwnLightFromView
    (alg : Algorithm (robotSystem G d φ C ι).withOwnLight S) :
    Algorithm (robotSystem G d φ C ι) S where
  init := alg.init
  initLight := alg.initLight
  compute s v := alg.compute s (lightAtOrigin alg.initLight v, v)

/-- The recovered program agrees in any round where every active robot is alone on its node.
Inactive robots may share nodes. -/
theorem step_readOwnLightFromView (alg : Algorithm (robotSystem G d φ C ι).withOwnLight S)
    (active : Set ι) (adv : (robotSystem G d φ C ι).Adv) (c : Configuration (robotSystem G d φ C ι) S)
    (h : ∀ i ∈ active, ∀ j, j ≠ i → (c j).1.1 ≠ (c i).1.1) :
    step (robotSystem G d φ C ι) alg.readOwnLightFromView active adv c =
      step (robotSystem G d φ C ι).withOwnLight alg active adv c := by
  funext i
  by_cases hi : i ∈ active
  · have hread : lightAtOrigin alg.initLight
        ((robotSystem G d φ C ι).look adv (fun j => (c j).1) i) = (c i).1.2 :=
      lightAtOrigin_of_singleton _ _
        (ownLight_eq_of_alone adv (fun j => (c j).1) i (h i hi))
    simp only [step, ite_eq_left hi, Algorithm.readOwnLightFromView, System.withOwnLight]
    erw [hread]
  · simp only [step, System.withOwnLight, ite_eq_right hi]

omit [DecidableRel G.Adj] in
/-- Robots at the same node, using the same frame, have identical old observations. -/
theorem hopView_tower_eq (adv : ι → Frame G) (p : ι → V × C) {i j : ι}
    (hpos : (p i).1 = (p j).1) (hframe : adv i = adv j) :
    hopView G d φ adv p i = hopView G d φ adv p j := by
  simp only [hopView, hpos, hframe]

/-- With equal private states, both robots in the tower compute the same complete output. -/
theorem compute_eq_of_tower (alg : Algorithm (robotSystem G d φ C ι) S)
    (adv : (robotSystem G d φ C ι).Adv) (c : Configuration (robotSystem G d φ C ι) S) {i j : ι}
    (hpos : (c i).1.1 = (c j).1.1) (hframe : adv i = adv j) (hstate : (c i).2 = (c j).2) :
    alg.compute (c i).2 ((robotSystem G d φ C ι).look adv (fun k => (c k).1) i) =
      alg.compute (c j).2 ((robotSystem G d φ C ι).look adv (fun k => (c k).1) j) :=
  congrArg₂ alg.compute hstate (hopView_tower_eq adv (fun k => (c k).1) hpos hframe)

/-- Under the old view, activating both robots in the same frame keeps them co-located
when their private states agree. -/
theorem step_position_eq_of_tower (alg : Algorithm (robotSystem G d φ C ι) S)
    (active : Set ι) (adv : (robotSystem G d φ C ι).Adv) (c : Configuration (robotSystem G d φ C ι) S)
    {i j : ι} (hi : i ∈ active) (hj : j ∈ active)
    (hpos : (c i).1.1 = (c j).1.1) (hframe : adv i = adv j) (hstate : (c i).2 = (c j).2) :
    (step (robotSystem G d φ C ι) alg active adv c i).1.1 =
      (step (robotSystem G d φ C ι) alg active adv c j).1.1 := by
  rw [step_active_position (robotSystem G d φ C ι) alg active adv c hi,
    step_active_position (robotSystem G d φ C ι) alg active adv c hj,
    compute_eq_of_tower alg adv c hpos hframe hstate]
  generalize ((alg.compute (c j).2
    ((robotSystem G d φ C ι).look adv (fun k => (c k).1) j)).2.2) = action
  cases action <;> simp only [robotSystem, hpos, hframe]

/-- With the own-light view, a robot of the selected colour requests the given local
destination. The other robots stay. -/
def moveOnColour [DecidableEq C] (colour : C) (dest : V) :
    Algorithm (robotSystem G d φ C ι).withOwnLight Unit where
  init := ()
  initLight := colour
  compute _ v :=
    let own : C := v.1
    ((), own, if own = colour then .step dest else .stay)

/-- A round activating two co-located robots of different colours can send one across
an edge and leave the other at the original node. -/
theorem withOwnLight_separates [DecidableEq C]
    (active : Set ι) (adv : (robotSystem G d φ C ι).Adv) (c : Configuration (robotSystem G d φ C ι) Unit)
    {i j : ι} (hi : i ∈ active) (hj : j ∈ active)
    (hpos : (c i).1.1 = (c j).1.1) (hcolour : (c j).1.2 ≠ (c i).1.2)
    (dest : V) (hedge : G.Adj (c i).1.1 ((adv i).invFun dest)) :
    let alg := moveOnColour (C := C) (d := d) (φ := φ) (ι := ι) (c i).1.2 dest
    (step (robotSystem G d φ C ι).withOwnLight alg active adv c i).1.1 ≠
      (step (robotSystem G d φ C ι).withOwnLight alg active adv c j).1.1 := by
  dsimp only
  let sys := robotSystem G d φ C ι
  let alg := moveOnColour (C := C) (d := d) (φ := φ) (ι := ι) (c i).1.2 dest
  rw [step_active_position sys.withOwnLight alg active adv c hi,
    step_active_position sys.withOwnLight alg active adv c hj]
  let light (k : ι) : C := (c k).1.2
  change sys.move adv (fun k => (c k).1) i
      (if light i = light i then RobotAct.step dest else .stay) ≠
    sys.move adv (fun k => (c k).1) j (if light j = light i then RobotAct.step dest else .stay)
  have hne : light j ≠ light i := hcolour
  erw [ite_eq_left (show light i = light i from rfl), ite_eq_right hne]
  change (robotSystem G d φ C ι).move adv (fun k => (c k).1) i (.step dest) ≠
    (robotSystem G d φ C ι).move adv (fun k => (c k).1) j .stay
  erw [robotSystem_move_step, ite_eq_left hedge, robotSystem_move_stay, ← hpos]
  exact (G.ne_of_adj hedge).symm

/-- The two-node graph with one edge, for a concrete simultaneous activation. -/
def twoNodeGraph : SimpleGraph Bool where
  Adj v w := v ≠ w
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel twoNodeGraph.Adj :=
  fun v w => inferInstanceAs (Decidable (v ≠ w))

/-- Two robots on the same endpoint of an edge start with distinct colours and
identity frames. Both readers start from the same configuration and activation set. -/
theorem twoRobotTower_separation :
    let sys := robotSystem twoNodeGraph (SimpleGraph.hopDistance twoNodeGraph) 1 Bool Bool
    let c : Configuration sys Unit := fun i => ((false, i), ())
    let adv : sys.Adv := fun _ => Frame.identity twoNodeGraph
    (∀ alg : Algorithm sys Unit,
      (step sys alg Set.univ adv c false).1.1 = (step sys alg Set.univ adv c true).1.1) ∧
    (∃ alg : Algorithm sys.withOwnLight Unit,
      (step sys.withOwnLight alg Set.univ adv c false).1.1 ≠
        (step sys.withOwnLight alg Set.univ adv c true).1.1) := by
  dsimp only
  constructor
  · intro alg
    exact step_position_eq_of_tower alg _ _ _ (Set.mem_univ false) (Set.mem_univ true)
      rfl rfl rfl
  · refine ⟨moveOnColour false true, ?_⟩
    exact withOwnLight_separates _ _ _ (Set.mem_univ false) (Set.mem_univ true)
      rfl (by change true ≠ false; decide) true (by change false ≠ true; decide)

end MobilityMatters.Graphs
