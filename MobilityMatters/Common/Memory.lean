module

public import MobilityMatters.Common.Round

@[expose] public section

/-!
# The memory axis: the state, the light, and the measures

A robot of the Look–Compute–Move engine of `Common/Round.lean` carries two kinds of
memory.

* Its **internal state** `S` is the private memory of the robot: it is written at
  the end of one *Compute* and read at the beginning of the next one, and nobody
  else sees it.  It is the *persistent memory* of the robot.
* Its **light** `sys.Light` is the part of the robot that the others see: its
  *colour*.  It is set by the robot itself, it persists between rounds, and every
  robot that looks at it reads it.  It is at once a *message* and a *memory*
  ([Peleg2005Swarms]; [Das2016Lights], §1).

The survey's **memory axis** says how much of this the robots have, and it is read
off the *view*: what `System.look` is allowed to read of the lights of the
configuration.  The four values are the ones of the `memory` axis of the plane
robots and of the luminous robots on graphs.

* **OBLOT** (oblivious): the robot has no light, and its view reads no light at
  all.  Nothing survives from one cycle to the next; the algorithm is *oblivious*
  in the sense of [Suzuki1999Formation]: the new position depends only on the
  current observation.
* **FSTA**: the robot reads *its own* light and nobody else's.  The light is an
  *internal* light: constant persistent memory, no communication
  ([Flocchini2016Constant], §2).
* **FCOM**: the robot reads the lights of the *others* and not its own.  The light
  is an *external* light: constant communication, no memory of its own
  ([Flocchini2016Constant], §2).
* **LUMI**: the robot reads every light, its own included.  The light is both
  memory and communication ([Das2016Lights], §1).

The *state* axis of the same family of models (the `memory` axis of the recolourable
exploration family) says how much the internal state holds: trivial (oblivious, one
state), finite (a constant number `K` of states), or `O(log n)` bits.

The two **measures** of this file are the ones the survey uses:

* the number of **bits** of memory of a state type, `Nat.clog 2 (card S)`: the
  least `k` with `card S ≤ 2 ^ k`, that is, the least number of bits that
  distinguishes the states;
* the number of **colours** of a light type, `card Light`: the number of
  colours of the light, which is also the number of bits a robot recovers from
  its own light when it alone can see it ([Das2016Lights]; the primer of the
  `exploration-luminous` family: a robot that reads its own flag "recalls
  `log_2 c` bits").

The file ends with the **inclusions** between the values of the axis, as maps of
algorithms that preserve the executions:

* **oblivious ⊆ finite state**: an algorithm with a trivial state is an algorithm
  with a finite state, using no memory at all;
* **OBLOT ⊆ FSTA**: an algorithm of the oblivious model can be run in the FSTA
  model, by forgetting the colours from the view;
* **FCOM ⊆ LUMI**: an algorithm of the FCOM model can be run in the LUMI model, by
  forgetting the robot's own light from the view.

The map of algorithms is formalised by the structure `Simulation`, which relates a
weak model to a strong one (the weak view is the strong view forgotten, and the two
models move the robots in the same way).  The four light accesses are related to
the light model of the plane robots, `MobilityMatters.Plane.LightModel`, of
`Plane/Robots.lean`, by the bridge `LightAccess.ofPlane` and
`LightAccess.toPlane` of `MobilityMatters/Plane/Lights.lean`.

[Das2016Lights]: https://arxiv.org/abs/1503.04544
[Flocchini2016Constant]: https://arxiv.org/abs/1306.1956
[Suzuki1999Formation]: https://doi.org/10.1137/S009753979628292X
[Peleg2005Swarms]: https://doi.org/10.1007/11603771_1
-/

namespace MobilityMatters.Common

open AtlasAxis
open MobilityMatters.Schedule

variable {ι : Type*}

/-! ## The light: the part of the memory that the others see -/

/-- The **light access** of a view: which of the lights the snapshot of a robot may
carry.  These four values are the four values of the `memory` axis of the survey
for the plane robots and for the luminous robots on graphs. -/
inductive LightAccess
  /-- **OBLOT**: no light at all: the robot shows no colour, and reads none. -/
  | none
  /-- **FSTA**: the robot reads its own light, which the others do not see: an
  internal light, that is, constant persistent memory and no communication. -/
  | own
  /-- **FCOM**: the robot reads the lights of the other robots, but not its own: an
  external light, that is, constant communication and no memory of its own. -/
  | others
  /-- **LUMI**: the robot reads every light, its own included: a full light, which
  is at once memory and communication. -/
  | both
  deriving DecidableEq, Repr

instance : AtlasAxis LightAccess where
  level | .none => 0 | .own => 1 | .others => 1 | .both => 2
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

@[simp] theorem LightAccess.level_none : level (LightAccess.none) = 0 := rfl

@[simp] theorem LightAccess.level_own : level (LightAccess.own) = 1 := rfl

@[simp] theorem LightAccess.level_others : level (LightAccess.others) = 1 := rfl

@[simp] theorem LightAccess.level_both : level (LightAccess.both) = 2 := rfl

/-- The **lights the robot `i` may read** under the access level `a`: the ones of
the robots whose light it sees.

* under `none` it reads no light at all;
* under `own` it reads its own light, and no other;
* under `others` it reads the lights of the other robots, and not its own;
* under `both` it reads every light. -/
def LightAccess.Visible (a : LightAccess) (i j : ι) : Prop :=
  match a with
  | .none => False
  | .own => i = j
  | .others => i ≠ j
  | .both => True

/-- The **light constraint** of an access level: what the view of a robot may read.
The view of the robot `i` is a function of the part of the configuration it may
read -- the positions of the robots, and the lights of the robots whose light it
sees -- and of nothing else.  This is the constraint the axis puts on
`System.look`.

* under `none` the view reads no light: the robots are oblivious;
* under `own` the view reads the robot's own light and no other: the light is an
  internal light (FSTA);
* under `others` the view reads the lights of the others and not its own: the
  light is an external light (FCOM);
* under `both` the view reads the whole configuration: a full light (LUMI). -/
def LightConstraint (a : LightAccess) {ι : Type*} (sys : System ι) : Prop :=
  ∀ adv c c' i, (∀ j, (c j).1 = (c' j).1) →
    (∀ j, a.Visible i j → (c j).2 = (c' j).2) →
    sys.look adv c i = sys.look adv c' i

/-- **The LUMI model constrains nothing**: the view of a robot may read the whole
configuration, and this is what the function `look` does by definition. -/
theorem lightConstraint_both {ι : Type*} (sys : System ι) : LightConstraint .both sys := by
  intro adv c c' i hpos hlight
  have : c = c' := by
    funext j
    exact Prod.ext (hpos j) (hlight j trivial)
  rw [this]

/-- **OBLOT ⊆ FSTA**: a view that reads no light at all reads, in particular, no
light of the other robots: the constraint of the oblivious model implies the
constraint of the FSTA model. -/
theorem lightConstraint_own_of_none {ι : Type*} (sys : System ι)
    (h : LightConstraint .none sys) : LightConstraint .own sys := by
  intro adv c c' i hpos _hown
  exact h adv c c' i hpos (fun _ hv => hv.elim)

/-- **OBLOT ⊆ FCOM**: a view that reads no light at all reads, in particular, not
the robot's own light. -/
theorem lightConstraint_others_of_none {ι : Type*} (sys : System ι)
    (h : LightConstraint .none sys) : LightConstraint .others sys := by
  intro adv c c' i hpos _hown
  exact h adv c c' i hpos (fun _ hv => hv.elim)

/-- **FSTA ⊆ LUMI**: the constraint of the FSTA model implies the constraint of the
LUMI model, which is no constraint at all. -/
theorem lightConstraint_both_of_own {ι : Type*} (sys : System ι)
    (_h : LightConstraint .own sys) : LightConstraint .both sys :=
  lightConstraint_both sys

/-- **FCOM ⊆ LUMI**: the constraint of the FCOM model implies the constraint of the
LUMI model, which is no constraint at all. -/
theorem lightConstraint_both_of_others {ι : Type*} (sys : System ι)
    (_h : LightConstraint .others sys) : LightConstraint .both sys :=
  lightConstraint_both sys

/-! ## The internal state: the private memory -/

/-- The **internal state** of the robots is trivial: `S = Unit`.  Nothing survives
from one round to the next: the robots are *oblivious* in the sense of
[Suzuki1999Formation]. -/
def UnitState {S : Type} : Prop := S = Unit

/-- The **internal state** of the robots is finite: a constant number of states,
and so a constant number of bits of memory. -/
def FiniteState {S : Type*} : Prop := Nonempty (Fintype S)

/-- The **state** of the robots is never read: the behaviour of an algorithm
depends on the view alone, and not on the state it carries from one round to the
next.  This is the semantic content of obliviousness, and it is what
[Flocchini2016Constant] call an algorithm without memory. -/
def StateBlind {ι : Type*} {S : Type} (sys : System ι) (alg : Algorithm sys S) : Prop :=
  ∀ s s' v, alg.compute s v = alg.compute s' v

/-- An algorithm with a trivial state is **state-blind**: it cannot read what it
carries from one round to the next, because it carries nothing. -/
theorem stateBlind_of_unitState {ι : Type*} {S : Type} (sys : System ι)
    (alg : Algorithm sys S) (h : UnitState (S := S)) : StateBlind sys alg := by
  intro s s' v
  cases h
  cases s
  cases s'
  rfl

/-! ## The light: the public memory -/

/-- The robots show **no light**: `Light = Unit`, that is, no colour at all, which
is the same as one colour ([Das2016Lights]: an oblivious robot has a light with a
single colour). -/
def NoLight {ι : Type*} (sys : System ι) : Prop := sys.Light = Unit

/-- The robots show a light with **`c` colours**: the type of the light is
equivalent to `Fin c`, so that the number of colours is exactly `c`. -/
def Colours {ι : Type*} (c : ℕ) (sys : System ι) : Prop := Nonempty (sys.Light ≃ Fin c)

/-! ## The models of the axis -/

/-- The **oblivious model** (OBLOT): the internal state is trivial, the robots show
no light, and the view reads no light at all. -/
def IsObliviousModel {ι : Type*} {S : Type} (sys : System ι) : Prop :=
  UnitState (S := S) ∧ NoLight sys ∧ LightConstraint .none sys

/-- The **finite-state model**: the internal state is a finite type, so that the
memory of the robots is a constant number of bits. -/
def IsFiniteStateModel {S : Type*} : Prop := FiniteState (S := S)

/-- The **FSTA model**: the view of a robot reads its own light and no other. -/
def IsFSTAModel {ι : Type*} (sys : System ι) : Prop := LightConstraint .own sys

/-- The **FCOM model**: the view of a robot reads the lights of the other robots
and not its own. -/
def IsFCOMModel {ι : Type*} (sys : System ι) : Prop := LightConstraint .others sys

/-- The **LUMI model**: the view of a robot reads every light, its own included. -/
def IsLUMIModel {ι : Type*} (sys : System ι) : Prop := LightConstraint .both sys

/-- An algorithm of the **oblivious model**: the robot has no light and no state,
and the algorithm never reads the state it carries from one round to the next, so
that nothing survives from one cycle to the next. -/
def IsObliviousAlgorithm {ι : Type*} {S : Type} (sys : System ι) (alg : Algorithm sys S) : Prop :=
  IsObliviousModel (S := S) sys ∧ StateBlind sys alg

/-- An algorithm of the **oblivious model** is state-blind: it carries nothing from
one round to the next, so it cannot read it. -/
theorem IsObliviousModel.isObliviousAlgorithm {ι : Type*} {S : Type} {sys : System ι}
    (h : IsObliviousModel (S := S) sys) (alg : Algorithm sys S) :
    IsObliviousAlgorithm (S := S) sys alg :=
  ⟨h, stateBlind_of_unitState sys alg h.1⟩

/-! ## The measures -/

/-- The number of **bits** of memory of a state type: the least `k` with
`card S ≤ 2 ^ k`.  A robot with `S` states needs that many bits to tell its states
apart. -/
def bits {S : Type*} [Fintype S] : ℕ := Nat.clog 2 (Fintype.card S)

/-- The number of **colours** of a light type. -/
def colours {L : Type*} [Fintype L] : ℕ := Fintype.card L

/-- `k` bits of memory are enough for a state type exactly when it has at most
`2 ^ k` states. -/
theorem bits_le_iff {S : Type*} [Fintype S] (k : ℕ) :
    bits (S := S) ≤ k ↔ Fintype.card S ≤ 2 ^ k := by
  rw [bits, Nat.clog_le_iff_le_pow (by norm_num)]

/-- `n` is at most `2 ^ n`. -/
private theorem two_pow_ge (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    rw [Nat.pow_succ]
    nlinarith

/-- A state type with `n` states needs at most `n` bits of memory. -/
theorem bits_le_card {S : Type*} [Fintype S] : bits (S := S) ≤ Fintype.card S := by
  rw [bits_le_iff]
  exact two_pow_ge _

/-- The trivial state uses **no memory at all**: the oblivious robots of the
oblivious model have zero bits. -/
theorem bits_unit : bits (S := Unit) = 0 := by
  rw [bits, Fintype.card_unit, Nat.clog_one_right]

/-- A light with `c` colours gives a robot that alone can see it `⌈log₂ c⌉` bits of
memory: the number of bits of the state type `Fin c`. -/
theorem bits_fin (c : ℕ) : bits (S := Fin c) = Nat.clog 2 c := by
  rw [bits, Fintype.card_fin]

/-- The number of **colours** of a light with `c` colours is `c`. -/
theorem colours_fin (c : ℕ) : colours (L := Fin c) = c := by
  rw [colours, Fintype.card_fin]

/-- A robot with no light has **one colour**, which is the same as no colour at
all. -/
theorem colours_unit : colours (L := Unit) = 1 := by
  rw [colours, Fintype.card_unit]

/-- A light with `c` colours has exactly `c` colours. -/
theorem colours_of_Colours {ι : Type*} {c : ℕ} {sys : System ι} (h : Colours c sys)
    [Fintype sys.Light] : colours (L := sys.Light) = c := by
  obtain ⟨e⟩ := h
  rw [colours, Fintype.card_congr e, Fintype.card_fin]

/-! ## The colours a robot carries -/

namespace Lights

/-- The number of **colours** a robot carries, under a light access and a light
with `c` colours: `c` when the robot has a light at all -- its own or the
others' -- and `0` when it has none.

This is the canonical measure of the colours of a light: the survey counts the
colours of the light of a robot, and `0` for the robots that carry no light at
all ("0 colours for oblivious robots").  The plane families read it through the
bridge `LightAccess.ofPlane` of `MobilityMatters/Plane/Lights.lean`. -/
def colours (a : LightAccess) (c : ℕ) : ℕ :=
  match a with
  | .none => 0
  | _ => c

/-- A robot with **no light at all** carries **no colour**. -/
theorem colours_oblivious (c : ℕ) : colours .none c = 0 := rfl

/-- A robot that **carries a light** carries one colour for each colour of the
light. -/
theorem colours_of_light {c : ℕ} {a : LightAccess} (h : a ≠ .none) :
    colours a c = c := by
  cases a <;> simp_all [colours]

end Lights

/-- A light with `c` colours gives `⌈log₂ c⌉` bits of memory to the robot that
alone can see it, and no memory at all to a robot that cannot see it: this is the
separation of the two roles of a light of [Flocchini2016Constant], §2. -/
theorem bits_le_colours (c : ℕ) : bits (S := Fin c) ≤ colours (L := Fin c) := by
  exact bits_le_card

/-- **OBLOT ⊆ FSTA** on the axis: the internal light assumes more than no light at
all. -/
theorem LightAccess.none_assumesLess_own : AssumesLess (none : LightAccess) .own := by
  simp [AssumesLess, AtlasAxis.level]

/-- **FCOM ⊆ LUMI** on the axis: the full light assumes more than the external
light. -/
theorem LightAccess.others_assumesLess_both : AssumesLess (others : LightAccess) .both := by
  simp [AssumesLess, AtlasAxis.level]

/-- **FSTA ⊆ LUMI** on the axis. -/
theorem LightAccess.own_assumesLess_both : AssumesLess (own : LightAccess) .both := by
  simp [AssumesLess, AtlasAxis.level]

/-- The internal light and the external light are **incomparable**: neither lets
the robot read everything the other does. -/
theorem LightAccess.own_others_incomparable :
    ¬ AssumesLess (own : LightAccess) .others ∧ ¬ AssumesLess (others : LightAccess) .own := by
  simp [AssumesLess, AtlasAxis.level]

/-! ## The levels are distinct -/

/-- A system in which the view of a robot is **its own light**: the robot has an
internal light (FSTA) and no communication at all. -/
def ownLightSystem : System (Fin 2) where
  Pos := ℕ
  Light := Fin 2
  Snap := Fin 2
  Act := ℕ
  Adv := Unit
  look := fun _ c i => (c i).2
  move := fun _ c i a => ((c i).1 : ℕ) + a

/-- The system of the FSTA model: the view of a robot reads its own light and
nothing else, so it reads no light of the other robots. -/
theorem ownLightSystem_fsta : LightConstraint .own ownLightSystem := by
  intro adv c c' i _hpos hown
  have h : (c i).2 = (c' i).2 := hown i rfl
  show (c i).2 = (c' i).2
  exact h

/-- The system of the FSTA model is **not** a system of the FCOM model: the view
of a robot does read its own light. -/
theorem ownLightSystem_not_fcom : ¬ LightConstraint .others ownLightSystem := by
  intro h
  have hne := h ()
    (fun _ => ((0 : ℕ), (0 : Fin 2)))
    (fun j => ((0 : ℕ), if j = 1 then (1 : Fin 2) else (0 : Fin 2)))
    (1 : Fin 2) (fun _ => rfl) (fun j hj => by
      have hji : (1 : Fin 2) ≠ j := hj
      have hji' : ¬ (j = (1 : Fin 2)) := Ne.symm hji
      simp only [hji']
      rfl)
  have hval : (0 : Fin 2).val = (1 : Fin 2).val := Fin.ext_iff.mp hne
  norm_num at hval

/-- A system in which the view of a robot is the **colour of the other robot**:
the robot communicates (FCOM) and has no memory of its own.  There are two robots,
so that every robot has exactly one other. -/
def othersLightSystem : System Bool where
  Pos := ℕ
  Light := Fin 2
  Snap := Fin 2
  Act := ℕ
  Adv := Unit
  look := fun _ c i => (c (!i)).2
  move := fun _ c i a => ((c i).1 : ℕ) + a

/-- The system of the FCOM model: the view of a robot reads the lights of the
other robots and not its own. -/
theorem othersLightSystem_fcom : LightConstraint .others othersLightSystem := by
  intro adv c c' i _hpos hown
  show (c (!i)).2 = (c' (!i)).2
  exact hown (!i) (by cases i <;> simp [LightAccess.Visible])

/-- The system of the FCOM model is **not** a system of the FSTA model: the view
of a robot does read the lights of the other robots. -/
theorem othersLightSystem_not_fsta : ¬ LightConstraint .own othersLightSystem := by
  intro h
  have hne := h ()
    (fun j => ((0 : ℕ), if j then (1 : Fin 2) else (0 : Fin 2)))
    (fun j => ((0 : ℕ), if j then (0 : Fin 2) else (0 : Fin 2)))
    false (fun _ => rfl) (fun j hj => by
      have hj' : false = j := hj
      subst hj'
      rfl)
  have hne' : (1 : Fin 2) = (0 : Fin 2) := by
    simp [othersLightSystem] at hne
  have hval : (1 : Fin 2).val = (0 : Fin 2).val := Fin.ext_iff.mp hne'
  norm_num at hval

/-! ## Running a weaker model in a stronger one -/

/-- The **shadow** of a world: the same positions, with the colours forgotten.
This is the world the weak model sees: the strong model, with the information it
hides taken away. -/
def shadowWorld {ι : Type*} {weak strong : System ι}
    (posEq : weak.Pos = strong.Pos) (lightMap : strong.Light → weak.Light)
    (c : ι → strong.Pos × strong.Light) : ι → weak.Pos × weak.Light :=
  fun j => ((cast posEq.symm (c j).1), lightMap (c j).2)

/-- A **simulation** of a weak model by a strong one.  The strong model hides some
information from the view -- the extra information that the weak model does not
have -- and the algorithms of the weak model are run in the strong model by
forgetting that information.

This is what the inclusions of the axis are made of: an algorithm of the weak model
is an algorithm of the strong model, and the executions correspond. -/
structure Simulation (weak strong : System ι) where
  /-- the positions of the two models are the same -/
  posEq : weak.Pos = strong.Pos
  /-- the adversary's per-round choices are the same -/
  advEq : weak.Adv = strong.Adv
  /-- the strong model hides its colours from the weak one -/
  lightMap : strong.Light → weak.Light
  /-- the weak model's colours are lifted back into the strong model -/
  lightEmb : weak.Light → strong.Light
  /-- the weak model's actions are lifted into the strong model -/
  actEmb : weak.Act → strong.Act
  /-- the strong view is forgotten to give the weak view -/
  forgetSnap : strong.Snap → weak.Snap
  /-- the weak view is the strong view forgotten -/
  view : ∀ (adv : weak.Adv) (c : ι → strong.Pos × strong.Light) (i : ι),
    weak.look adv (shadowWorld posEq lightMap c) i
      = forgetSnap (strong.look (cast advEq adv) c i)
  /-- the moves agree: the strong model moves the robot as the weak model does -/
  move : ∀ (adv : weak.Adv) (c : ι → strong.Pos × strong.Light) (i : ι) (a : weak.Act),
    cast posEq.symm (strong.move (cast advEq adv) c i (actEmb a))
      = weak.move adv (shadowWorld posEq lightMap c) i a
  /-- the weak colour is recovered from the strong one -/
  forgetEmb : ∀ l, lightMap (lightEmb l) = l

/-- The adversary's choice of the weak model, as a choice of the strong model. -/
def Simulation.advOf {ι : Type*} {weak strong : System ι} (s : Simulation weak strong)
    (adv : weak.Adv) : strong.Adv := cast s.advEq adv

/-- The **shadow** of a world, for a simulation. -/
def Simulation.shadow {ι : Type*} {weak strong : System ι} (s : Simulation weak strong)
    (c : ι → strong.Pos × strong.Light) : ι → weak.Pos × weak.Light :=
  shadowWorld s.posEq s.lightMap c

/-- The algorithm of the strong model that runs the algorithm `alg` of the weak
model: it forgets the extra information of the strong view. -/
def Simulation.lift {ι : Type*} {weak strong : System ι} {S : Type*}
    (s : Simulation weak strong) (alg : Algorithm weak S) : Algorithm strong S where
  init := alg.init
  initLight := s.lightEmb alg.initLight
  compute := fun st v =>
    let out := alg.compute st (s.forgetSnap v)
    (out.1, s.lightEmb out.2.1, s.actEmb out.2.2)

/-- The **projection** of a configuration of the strong model onto the weak model:
the same positions and the same states, with the colours forgotten. -/
def Simulation.proj {ι : Type*} {weak strong : System ι} {S : Type*}
    (s : Simulation weak strong) (c : ι → (strong.Pos × strong.Light) × S) :
    ι → (weak.Pos × weak.Light) × S :=
  fun j => (((cast s.posEq.symm ((c j).1.1), s.lightMap ((c j).1.2))), (c j).2)

/-- The **projection** of a configuration, computed. -/
theorem Simulation.proj_eq {ι : Type*} {weak strong : System ι} {S : Type*}
    (s : Simulation weak strong) (c : ι → (strong.Pos × strong.Light) × S) (j : ι) :
    s.proj c j = ((cast s.posEq.symm ((c j).1.1), s.lightMap ((c j).1.2)), (c j).2) := rfl

/-- **The executions correspond**: the execution of the lifted algorithm, read in
the weak model, is the execution of the weak algorithm.  The schedules and the
adversary's choices are the same, and the initial configurations correspond; then
the configurations correspond at every round.

What is preserved is the part of the configuration the two models share: the
positions and the states.  The colours are not preserved, since the weak model may
have no colour at all (the oblivious model), or a different one. -/
theorem Simulation.exec {ι : Type*} {weak strong : System ι} {S : Type*}
    (s : Simulation weak strong) (alg : Algorithm weak S)
    (eW : Execution weak alg) (eS : Execution strong (s.lift alg))
    (h0 : s.proj (eS.conf 0) = eW.conf 0)
    (hsched : ∀ t, eS.sched t = eW.sched t)
    (hadv : ∀ t, eS.adv t = s.advOf (eW.adv t)) :
    ∀ t, s.proj (eS.conf t) = eW.conf t := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [eS.step_eq t, eW.step_eq t]
    funext i
    by_cases hi : i ∈ eS.sched t
    · have hiW : i ∈ eW.sched t := by
        rw [← hsched t]
        exact hi
      have hstate : ∀ j, (eS.conf t j).2 = (eW.conf t j).2 := by
        intro j
        have hj := congrFun ih j
        have hj2 := congrArg Prod.snd hj
        calc (eS.conf t j).2 = (s.proj (eS.conf t) j).2 := rfl
          _ = (eW.conf t j).2 := hj2
      have hshadow : (fun j => (eW.conf t j).1)
          = shadowWorld s.posEq s.lightMap (fun j => (eS.conf t j).1) := by
        funext j
        have hj := congrFun ih j
        have hj1 := (congrArg Prod.fst hj).symm
        show (eW.conf t j).1
          = (cast s.posEq.symm ((eS.conf t j).1.1), s.lightMap ((eS.conf t j).1.2))
        rw [hj1]
        rfl
      have hadv' : ∀ t, eS.adv t = cast s.advEq (eW.adv t) := by
        intro t
        rw [hadv t]
        rfl
      have hview : weak.look (eW.adv t) (fun j => (eW.conf t j).1) i
          = s.forgetSnap (strong.look (eS.adv t) (fun j => (eS.conf t j).1) i) := by
        have h1 := s.view (eW.adv t) (fun j => (eS.conf t j).1) i
        rw [← hshadow] at h1
        rw [← hadv' t] at h1
        exact h1
      have hcomp :
          alg.compute (eS.conf t i).2
              (s.forgetSnap (strong.look (eS.adv t) (fun j => (eS.conf t j).1) i))
            = alg.compute (eW.conf t i).2
              (weak.look (eW.adv t) (fun j => (eW.conf t j).1) i) := by
        rw [← hview, hstate]
      have hS := step_active strong (s.lift alg) (eS.sched t) (eS.adv t) (eS.conf t) hi
      have hSp := step_active_position strong (s.lift alg) (eS.sched t) (eS.adv t) (eS.conf t) hi
      have hSl := step_active_light strong (s.lift alg) (eS.sched t) (eS.adv t) (eS.conf t) hi
      have hW := step_active weak alg (eW.sched t) (eW.adv t) (eW.conf t) hiW
      have hWp := step_active_position weak alg (eW.sched t) (eW.adv t) (eW.conf t) hiW
      have hWl := step_active_light weak alg (eW.sched t) (eW.adv t) (eW.conf t) hiW
      have hLift : (s.lift alg).compute (eS.conf t i).2
            (strong.look (eS.adv t) (fun j => (eS.conf t j).1) i)
          = ((alg.compute (eS.conf t i).2
                (s.forgetSnap (strong.look (eS.adv t) (fun j => (eS.conf t j).1) i))).1,
            s.lightEmb (alg.compute (eS.conf t i).2
                (s.forgetSnap (strong.look (eS.adv t) (fun j => (eS.conf t j).1) i))).2.1,
            s.actEmb (alg.compute (eS.conf t i).2
                (s.forgetSnap (strong.look (eS.adv t) (fun j => (eS.conf t j).1) i))).2.2) := by
        rfl
      show s.proj (step strong (s.lift alg) (eS.sched t) (eS.adv t) (eS.conf t)) i
        = step weak alg (eW.sched t) (eW.adv t) (eW.conf t) i
      apply Prod.ext
      · apply Prod.ext
        · -- the positions
          show cast s.posEq.symm
              (step strong (s.lift alg) (eS.sched t) (eS.adv t) (eS.conf t) i).1.1
            = (step weak alg (eW.sched t) (eW.adv t) (eW.conf t) i).1.1
          rw [hSp, hWp, hLift, hcomp]
          calc cast s.posEq.symm (strong.move (eS.adv t) (fun j => (eS.conf t j).1) i
                (s.actEmb (alg.compute (eW.conf t i).2
                  (weak.look (eW.adv t) (fun j => (eW.conf t j).1) i)).2.2))
              = cast s.posEq.symm (strong.move (cast s.advEq (eW.adv t))
                  (fun j => (eS.conf t j).1) i
                (s.actEmb (alg.compute (eW.conf t i).2
                  (weak.look (eW.adv t) (fun j => (eW.conf t j).1) i)).2.2)) := by
                rw [hadv' t]
            _ = weak.move (eW.adv t)
                (shadowWorld s.posEq s.lightMap (fun j => (eS.conf t j).1)) i
                (alg.compute (eW.conf t i).2
                  (weak.look (eW.adv t) (fun j => (eW.conf t j).1) i)).2.2 :=
              s.move (eW.adv t) (fun j => (eS.conf t j).1) i
                (alg.compute (eW.conf t i).2
                  (weak.look (eW.adv t) (fun j => (eW.conf t j).1) i)).2.2
            _ = weak.move (eW.adv t) (fun j => (eW.conf t j).1) i
                (alg.compute (eW.conf t i).2
                  (weak.look (eW.adv t) (fun j => (eW.conf t j).1) i)).2.2 := by
                rw [hshadow]
        · -- the colours
          show s.lightMap
              (step strong (s.lift alg) (eS.sched t) (eS.adv t) (eS.conf t) i).1.2
            = (step weak alg (eW.sched t) (eW.adv t) (eW.conf t) i).1.2
          rw [hSl, hWl, hLift, hcomp]
          exact s.forgetEmb _
      · -- the states
        show (step strong (s.lift alg) (eS.sched t) (eS.adv t) (eS.conf t) i).2
          = (step weak alg (eW.sched t) (eW.adv t) (eW.conf t) i).2
        rw [hS, hW, hLift, hcomp]
    · have hiW : i ∉ eW.sched t := by
        rw [← hsched t]
        exact hi
      have hj := congrFun ih i
      have hj1 := (congrArg Prod.fst hj).symm
      have hj1pos := congrArg Prod.fst hj1
      have hj1col := congrArg Prod.snd hj1
      have hj2 := congrArg Prod.snd hj
      show s.proj (step strong (s.lift alg) (eS.sched t) (eS.adv t) (eS.conf t)) i
        = step weak alg (eW.sched t) (eW.adv t) (eW.conf t) i
      have hproj := Simulation.proj_eq s (step strong (s.lift alg) (eS.sched t) (eS.adv t)
        (eS.conf t)) i
      rw [hproj, step_inactive strong (s.lift alg) (eS.sched t) (eS.adv t)
          (eS.conf t) hi, step_inactive weak alg (eW.sched t) (eW.adv t) (eW.conf t) hiW]
      apply Prod.ext
      · apply Prod.ext
        · -- the positions
          show cast s.posEq.symm ((eS.conf t i).1.1) = (eW.conf t i).1.1
          rw [hj1pos]
          rfl
        · -- the colours
          show s.lightMap ((eS.conf t i).1.2) = (eW.conf t i).1.2
          rw [hj1col]
          rfl
      · -- the states
        show (eS.conf t i).2 = (eW.conf t i).2
        rw [← hj2]
        rfl

/-! ## The inclusions of the axis

The values of the memory axis are ordered: a robot of the stronger model can do
everything a robot of the weaker model can do.  Each inclusion is realised by a
**map of algorithms** -- the algorithm of the weaker model, run in the stronger
model -- and the map preserves the executions: the execution of the stronger model,
read in the weaker one, is the execution of the weaker model. -/

/-! ### Oblivious is finite state -/

/-- **oblivious ⊆ finite state**: an algorithm of the oblivious model has a trivial
internal state, hence a finite one: it is an algorithm of the finite-state model.
The oblivious robots use no memory at all: zero bits. -/
theorem IsObliviousModel.isFiniteState {ι : Type*} {S : Type} {sys : System ι}
    (h : IsObliviousModel (S := S) sys) : IsFiniteStateModel (S := S) := by
  have hS : S = Unit := h.1
  subst hS
  exact ⟨inferInstance⟩

/-- **oblivious ⊆ finite state**, as a map of algorithms: the map is the identity,
and it preserves the executions -- an execution of the oblivious algorithm is an
execution of the same algorithm, read as an algorithm of the finite-state model,
and it satisfies the same constraint of the scheduler. -/
theorem oblot_finite_exec {ι : Type*} {sys : System ι} (alg : Algorithm sys Unit)
    (e : Execution sys alg) (h : IsObliviousModel (S := Unit) sys)
    (P : RoundSchedule ι → Prop) (hP : ExecUnder P e) :
    ExecUnder P e ∧ IsFiniteStateModel (S := Unit) :=
  ⟨hP, h.isFiniteState⟩

/-- The oblivious model uses **no memory at all**. -/
theorem oblot_bits {ι : Type*} {sys : System ι} (h : IsObliviousModel (S := Unit) sys) :
    bits (S := Unit) = 0 ∧ LightConstraint .none sys :=
  ⟨bits_unit, h.2.2⟩

/-! ### The map of algorithms: a simulation -/

/-- The **weak** model obtained from a strong one by hiding the lights from the
view: the view of a robot is the strong view with the colours forgotten.  The
snapshot has the same type as the one of the strong model: the view of the weak
model is a view of the strong model, with some of the lights forgotten. -/
def hideLights {ι : Type*} (sys : System ι) (forget : sys.Snap → sys.Snap) : System ι where
  Pos := sys.Pos
  Light := sys.Light
  Snap := sys.Snap
  Act := sys.Act
  Adv := sys.Adv
  look := fun adv c i => forget (sys.look adv c i)
  move := fun adv c i a => sys.move adv c i a

/-- The **simulation** of the weak model by the strong one: the weak view is the
strong view with the colours forgotten, and the two models move the robots in the
same way. -/
def hideSimulation {ι : Type*} (sys : System ι) (forget : sys.Snap → sys.Snap) :
    Simulation (hideLights sys forget) sys where
  posEq := rfl
  advEq := rfl
  lightMap := fun l => l
  lightEmb := fun l => l
  actEmb := fun a => a
  forgetSnap := forget
  view := by
    intro adv c i
    show forget (sys.look adv c i) = forget (sys.look adv c i)
    rfl
  move := by
    intro adv c i a
    show cast rfl.symm (sys.move adv c i a) = sys.move adv c i a
    rfl
  forgetEmb := fun l => rfl

/-! ### OBLOT is included in FSTA -/

/-- **OBLOT ⊆ FSTA**: the algorithm of the oblivious model, run in the FSTA model.
The weak model is the oblivious one -- its view reads no light at all, and it has a
single colour, that is, no light -- and the strong one is the FSTA model: the
robot reads its own light and no other.

The map of algorithms is the one of the simulation: the robot of the strong model
forgets the colours from the view, and the executions correspond. -/
theorem oblot_fsta_exec {ι : Type*} {weak strong : System ι} {S : Type}
    (s : Simulation weak strong)
    (_hobl : LightConstraint .none weak)
    (_hlit : Subsingleton weak.Light)
    (_hfsta : LightConstraint .own strong)
    (alg : Algorithm weak S) (eW : Execution weak alg) (eS : Execution strong (s.lift alg))
    (h0 : s.proj (eS.conf 0) = eW.conf 0)
    (hsched : ∀ t, eS.sched t = eW.sched t)
    (hadv : ∀ t, eS.adv t = s.advOf (eW.adv t)) :
    ∀ t, s.proj (eS.conf t) = eW.conf t :=
  s.exec alg eW eS h0 hsched hadv

/-- The system obtained by hiding the lights from the view is a system of the
**oblivious** model as soon as the forgotten view does not depend on the lights:
the view of a robot depends on the positions and on nothing else. -/
theorem hideLights_oblivious {ι : Type*} (sys : System ι) (forget : sys.Snap → sys.Snap)
    (hforget : ∀ adv c c' i, (∀ j, (c j).1 = (c' j).1) →
      forget (sys.look adv c i) = forget (sys.look adv c' i)) :
    LightConstraint .none (hideLights sys forget) := by
  intro adv c c' i hpos _hlight
  show forget (sys.look adv c i) = forget (sys.look adv c' i)
  exact hforget adv c c' i hpos

/-- **OBLOT ⊆ FSTA**, concretely: the algorithm of the oblivious model, run in the
FSTA model, forgets the colours from the view; the execution of the FSTA model,
read in the oblivious model, is the execution of the oblivious algorithm.  The weak
model is the oblivious one and the strong one the FSTA one. -/
theorem oblot_fsta_exec_concrete {ι : Type*} (sys : System ι)
    (forget : sys.Snap → sys.Snap)
    (hforget : ∀ adv c c' i, (∀ j, (c j).1 = (c' j).1) →
      forget (sys.look adv c i) = forget (sys.look adv c' i))
    (hlit : Subsingleton sys.Light)
    (hfsta : LightConstraint .own sys)
    (alg : Algorithm (hideLights sys forget) Unit)
    (eO : Execution (hideLights sys forget) alg)
    (eF : Execution sys ((hideSimulation sys forget).lift alg))
    (h0 : (hideSimulation sys forget).proj (eF.conf 0) = eO.conf 0)
    (hsched : ∀ t, eF.sched t = eO.sched t)
    (hadv : ∀ t, eF.adv t = (hideSimulation sys forget).advOf (eO.adv t)) :
    LightConstraint .none (hideLights sys forget) ∧ LightConstraint .own sys ∧
      Subsingleton sys.Light ∧
      ∀ t, (hideSimulation sys forget).proj (eF.conf t) = eO.conf t :=
  ⟨hideLights_oblivious sys forget hforget, hfsta, hlit,
    (hideSimulation sys forget).exec alg eO eF h0 hsched hadv⟩

/-! ### FCOM is included in LUMI -/

/-- **FCOM ⊆ LUMI**: the algorithm of the FCOM model, run in the LUMI model.  The
weak model is the FCOM one -- the robot reads the lights of the others and not its
own -- and the strong one is the LUMI model, in which it reads them all.

The map of algorithms is the one of the simulation: the robot of the strong model
forgets its own light from the view, and the executions correspond. -/
theorem fcom_lumi_exec {ι : Type*} {weak strong : System ι} {S : Type}
    (s : Simulation weak strong)
    (_hfcom : LightConstraint .others weak)
    (_hlumi : LightConstraint .both strong)
    (alg : Algorithm weak S) (eW : Execution weak alg) (eS : Execution strong (s.lift alg))
    (h0 : s.proj (eS.conf 0) = eW.conf 0)
    (hsched : ∀ t, eS.sched t = eW.sched t)
    (hadv : ∀ t, eS.adv t = s.advOf (eW.adv t)) :
    ∀ t, s.proj (eS.conf t) = eW.conf t :=
  s.exec alg eW eS h0 hsched hadv

/-- The system obtained by hiding the lights from the view is a system of the
**FCOM** model as soon as the forgotten view does not depend on the robot's own
light: the robot reads the lights of the others and not its own. -/
theorem hideLights_fcom {ι : Type*} (sys : System ι) (forget : sys.Snap → sys.Snap)
    (hforget : ∀ adv c c' i, (∀ j, (c j).1 = (c' j).1) →
      (∀ j, LightAccess.others.Visible i j → (c j).2 = (c' j).2) →
      forget (sys.look adv c i) = forget (sys.look adv c' i)) :
    LightConstraint .others (hideLights sys forget) := by
  intro adv c c' i hpos hown
  show forget (sys.look adv c i) = forget (sys.look adv c' i)
  exact hforget adv c c' i hpos hown

/-- **FCOM ⊆ LUMI**, concretely: the algorithm of the FCOM model, run in the LUMI
model, forgets the robot's own light from the view; the execution of the LUMI
model, read in the FCOM model, is the execution of the FCOM algorithm.  Nothing
else changes: the colours of the two executions are the same. -/
theorem fcom_lumi_exec_concrete {ι : Type*} {S : Type} (sys : System ι)
    (forget : sys.Snap → sys.Snap)
    (hforget : ∀ adv c c' i, (∀ j, (c j).1 = (c' j).1) →
      (∀ j, LightAccess.others.Visible i j → (c j).2 = (c' j).2) →
      forget (sys.look adv c i) = forget (sys.look adv c' i))
    (alg : Algorithm (hideLights sys forget) S)
    (eC : Execution (hideLights sys forget) alg)
    (eL : Execution sys ((hideSimulation sys forget).lift alg))
    (h0 : (hideSimulation sys forget).proj (eL.conf 0) = eC.conf 0)
    (hsched : ∀ t, eL.sched t = eC.sched t)
    (hadv : ∀ t, eL.adv t = (hideSimulation sys forget).advOf (eC.adv t)) :
    LightConstraint .others (hideLights sys forget) ∧
      ∀ t, (hideSimulation sys forget).proj (eL.conf t) = eC.conf t :=
  ⟨hideLights_fcom sys forget hforget,
    (hideSimulation sys forget).exec alg eC eL h0 hsched hadv⟩

end MobilityMatters.Common
