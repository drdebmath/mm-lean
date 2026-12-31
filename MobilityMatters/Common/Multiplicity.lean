module

public import MobilityMatters.Basic

@[expose] public section

/-!
# Multiplicity detection

Several robots may share a position: for point robots in the plane a *point* may
hold several of them, and for robots on a graph a *node* may hold several of them.
What a robot's Look -- its *view* -- reveals about this is the
**multiplicity-detection** axis of the atlas, and this file fixes it once and for
all, for an arbitrary type of positions `α` (a point of the plane for plane
robots, a node for graph robots).

* **No multiplicity detection** (`none`): the view is the *support* of the
  configuration, a `Finset α` of occupied positions.  A position occupied by
  several robots looks like a position occupied by a single robot.
* **Weak multiplicity detection** (`weak`): the view marks each occupied position
  as holding one robot or more than one.
* **Strong multiplicity detection** (`strong`): the view gives the *exact number*
  of robots at each occupied position.

Prencipe states that in his CORDA model the robots "can not distinguish whether
there is more than one fellow on a given position" [Prencipe2007Impossibility],
and proves that gathering is impossible without such a capability; Cieliebak,
Flocchini, Prencipe and Santoro then show that multiplicity detection makes the
gathering of any `n > 2` oblivious, disoriented, asynchronous robots possible
[Cieliebak2012Gathering].  The split between a *weak* and a *strong* detector is
used, for instance, by Bouzid, Das and Tixeuil [Bouzid2013Crash] and by
Pattanayak, Mondal, Ramesh and Mandal [Pattanayak2019Crash]; Terai, Wada and
Katayama note that strong detection alone already lets robots without lights
gather [Terai2023Gathering].

The three views are ordered by the information they carry: the strong view
determines the weak view, which determines the view of a robot without
multiplicity detection.  That is what makes an algorithm written for a weaker
level runnable under a stronger one; the *strictness* of the ordering (neither
implication reverses) is what the small examples below record.

The axis itself is `MobilityMatters.Common.Multiplicity`, an `AtlasAxis` whose
levels are the atlas's: `none` at level 0, `weak` at level 1, `strong` at level 2.
Positions are compared with a `DecidableEq`; for a position type without one -- a
point of `ℝ²`, say -- one instantiates it with `Classical.decEq`, which makes the
definitions noncomputable, as the plane model's snapshots are.
-/

namespace MobilityMatters.Common

open AtlasAxis

universe u

/-! ## What a robot sees at a position -/

/-- How many robots share a position, as far as a robot with **weak** multiplicity
detection can tell: exactly one, or more than one. -/
inductive Occupancy where
  /-- Exactly one robot stands at the position. -/
  | single : Occupancy
  /-- Two or more robots stand at the position. -/
  | multiple : Occupancy
  deriving DecidableEq, Repr

/-- The occupancy reported at a position where the robot counts `n` robots: `single`
if `n = 1`, `multiple` otherwise.  The value at `n = 0` is irrelevant, since a
position at which no robot stands never appears in a view. -/
def Occupancy.ofCount : ℕ → Occupancy := fun n => if n = 1 then .single else .multiple

@[simp] theorem Occupancy.ofCount_single {n : ℕ} : Occupancy.ofCount n = .single ↔ n = 1 := by
  simp [Occupancy.ofCount]

@[simp] theorem Occupancy.ofCount_multiple {n : ℕ} : Occupancy.ofCount n = .multiple ↔ n ≠ 1 := by
  simp [Occupancy.ofCount]

/-! ## The multiplicity-detection axis -/

/-- The **multiplicity-detection** axis: what a robot's view reveals about how many
robots share a position.

* `none`: no multiplicity detection -- a position holding several robots looks like
  a position holding a single robot.
* `weak`: weak multiplicity detection -- a robot sees whether a position holds more
  than one robot.
* `strong`: strong multiplicity detection -- a robot sees how many robots are at
  each position.

These are the values of the `multiplicity` axis of the atlas, for the models of
robots in the plane and of luminous robots on graphs. -/
inductive Multiplicity
  /-- No multiplicity detection: the view is the set of occupied positions. -/
  | none : Multiplicity
  /-- Weak multiplicity detection: each occupied position is marked as holding one
  robot or more than one. -/
  | weak : Multiplicity
  /-- Strong multiplicity detection: each occupied position comes with the exact
  number of robots on it. -/
  | strong : Multiplicity
  deriving DecidableEq, Repr

instance : AtlasAxis Multiplicity where
  level | .none => 0 | .weak => 1 | .strong => 2
  none := Multiplicity.none
  level_eq_zero_iff a := by cases a <;> simp

@[simp] theorem Multiplicity.level_none : level (Multiplicity.none) = 0 := rfl

@[simp] theorem Multiplicity.level_weak : level (Multiplicity.weak) = 1 := rfl

@[simp] theorem Multiplicity.level_strong : level (Multiplicity.strong) = 2 := rfl

/-! ## The views -/

/-- The **view** a robot obtains at a given level of multiplicity detection: the
snapshot its Look returns.

* at level `none` the view is the set of occupied positions;
* at level `weak` it is the set of occupied positions, each marked as holding one
  robot or more than one;
* at level `strong` it is the exact number of robots at each occupied position --
  which is the same information as the multiset of the positions of the robots
  (`Multiplicity.observe_strong_toMultiset`). -/
abbrev Multiplicity.View : Multiplicity → Type u → Type u
  | .none, α => Finset α
  | .weak, α => Finset (α × Occupancy)
  | .strong, α => Finsupp α ℕ

/-- The **view of a configuration**: what a robot with the given level of
multiplicity detection sees when it looks at the configuration.  The configuration
is the multiset of the positions of the robots.

This is the generic form of the snapshots of `MobilityMatters.Plane`, which are
written for the positions of point robots in `ℝ²`; there, `α` is a point of the
plane, and for robots on a graph `α` is a node. -/
-- atlas: mobile-robots-in-the-plane/multiplicity/none
-- atlas: mobile-robots-in-the-plane/multiplicity/weak
-- atlas: mobile-robots-in-the-plane/multiplicity/strong
def Multiplicity.observe {α : Type u} [DecidableEq α] :
    (d : Multiplicity) → Multiset α → View d α
  | .none, m => m.toFinset
  | .weak, m => m.toFinset.image fun p => (p, Occupancy.ofCount (m.count p))
  | .strong, m => Multiset.toFinsupp m

/-! ### What each view says -/

/-- A robot without multiplicity detection sees a position exactly when some robot
stands there: a position holding several robots looks like a position holding a
single one. -/
theorem Multiplicity.observe_none_mem {α : Type u} [DecidableEq α] (m : Multiset α) (p : α) :
    p ∈ observe .none m ↔ p ∈ m := by
  rw [observe]
  exact Multiset.mem_toFinset

/-- A robot with weak multiplicity detection sees a position as holding a single
robot exactly when exactly one robot stands there. -/
theorem Multiplicity.observe_weak_single {α : Type u} [DecidableEq α] (m : Multiset α) (p : α) :
    (p, .single) ∈ observe .weak m ↔ m.count p = 1 := by
  rw [observe, Finset.mem_image]
  simp only [Multiset.mem_toFinset]
  constructor
  · rintro ⟨q, hq, heq⟩
    have hp : q = p := by simpa using congrArg Prod.fst heq
    have hocc : Occupancy.ofCount (m.count q) = .single := congrArg Prod.snd heq
    simp only [Occupancy.ofCount_single] at hocc
    rw [hp] at hocc
    exact hocc
  · intro h
    refine ⟨p, ?_, ?_⟩
    · refine Multiset.count_pos.mp ?_
      show 0 < m.count p
      omega
    · simp [Occupancy.ofCount, h]

/-- A robot with weak multiplicity detection sees a position as holding more than
one robot exactly when at least two robots stand there. -/
theorem Multiplicity.observe_weak_multiple {α : Type u} [DecidableEq α] (m : Multiset α) (p : α) :
    (p, .multiple) ∈ observe .weak m ↔ 2 ≤ m.count p := by
  rw [observe, Finset.mem_image]
  simp only [Multiset.mem_toFinset]
  constructor
  · rintro ⟨q, hq, heq⟩
    have hp : q = p := by simpa using congrArg Prod.fst heq
    have hocc : Occupancy.ofCount (m.count q) = .multiple := congrArg Prod.snd heq
    simp only [Occupancy.ofCount_multiple] at hocc
    rw [hp] at hocc
    have hpos : 0 < m.count p := by
      refine Multiset.count_pos.mpr ?_
      show p ∈ m
      rw [← hp]
      exact hq
    omega
  · intro h
    refine ⟨p, ?_, ?_⟩
    · refine Multiset.count_pos.mp ?_
      show 0 < m.count p
      omega
    · have hne : m.count p ≠ 1 := by omega
      simp [Occupancy.ofCount, hne]

/-- A robot with strong multiplicity detection sees the exact number of robots at
every position. -/
theorem Multiplicity.observe_strong_count {α : Type u} [DecidableEq α] (m : Multiset α) (p : α) :
    (observe .strong m) p = m.count p := Multiset.toFinsupp_apply m p

/-- The strong view sees everything: the multiset of the positions of the robots can
be recovered from it.  This is what makes strong detection the strongest of the
three levels. -/
theorem Multiplicity.observe_strong_toMultiset {α : Type u} [DecidableEq α] (m : Multiset α) :
    Finsupp.toMultiset (observe .strong m) = m := by
  rw [observe]; exact Multiset.toFinsupp_toMultiset m

/-- The strong view sees the whole swarm: the sum of the counts is the number of
robots. -/
theorem Multiplicity.observe_strong_card {α : Type u} [DecidableEq α] (m : Multiset α) :
    (observe .strong m).sum (fun _ ↦ id) = m.card := by
  rw [observe]; exact Multiset.toFinsupp_sum_eq m

/-- The view of a robot without multiplicity detection is empty exactly when there
is no robot at all. -/
theorem Multiplicity.observe_none_nil {α : Type u} [DecidableEq α] (m : Multiset α) :
    observe .none m = ∅ ↔ m = 0 := by
  rw [observe, Finset.eq_empty_iff_forall_notMem, Multiset.eq_zero_iff_forall_notMem]
  simp [Multiset.mem_toFinset]

/-! ## Strong determines weak determines none -/

/-- The support of the strong view is the set of occupied positions: the strong
view sees exactly the positions at which some robot stands. -/
theorem Multiplicity.toFinsupp_support {α : Type u} [DecidableEq α] (m : Multiset α) :
    (Multiset.toFinsupp m).support = m.toFinset := Multiset.toFinsupp_support m

/-- **Strong determines weak**: from the strong view (the exact number of robots at
every occupied position) a robot reads the weak view (one robot or more than one at
every occupied position). -/
def Multiplicity.weakOfStrong {α : Type u} [DecidableEq α] (s : View .strong α) :
    View .weak α :=
  s.support.image fun p => (p, Occupancy.ofCount (s p))

/-- **Weak determines none**: from the weak view a robot reads the view of a robot
without multiplicity detection (the occupied positions). -/
def Multiplicity.noneOfWeak {α : Type u} [DecidableEq α] (w : View .weak α) :
    View .none α :=
  w.image Prod.fst

/-- **Strong determines weak**: the weak view of a configuration is the weak view
read off its strong view. -/
theorem Multiplicity.observe_weak {α : Type u} [DecidableEq α] (m : Multiset α) :
    observe .weak m = weakOfStrong (observe .strong m) := by
  have h : (Multiset.toFinsupp m).support = m.toFinset := toFinsupp_support m
  have h' : ∀ p, (Multiset.toFinsupp m) p = m.count p := fun p => Multiset.toFinsupp_apply m p
  simp only [observe, weakOfStrong, h, h']

/-- **Weak determines none**: the view of a robot without multiplicity detection is
the view read off the weak view. -/
theorem Multiplicity.observe_none {α : Type u} [DecidableEq α] (m : Multiset α) :
    observe .none m = noneOfWeak (observe .weak m) := by
  simp only [observe, noneOfWeak, Finset.image_image, Function.comp_def]
  ext p
  simp

/-- **Strong determines none**: the view of a robot without multiplicity detection is
read off the strong view, by forgetting first the counts and then the
multiplicities. -/
theorem Multiplicity.observe_none_of_strong {α : Type u} [DecidableEq α] (m : Multiset α) :
    noneOfWeak (weakOfStrong (observe .strong m)) = observe .none m := by
  calc noneOfWeak (weakOfStrong (observe .strong m))
      = noneOfWeak (observe .weak m) := congrArg noneOfWeak (observe_weak m)
    _ = observe .none m := (observe_none m).symm

/-- **Forget**: read off the view of level `d` from the strong view. -/
def Multiplicity.forget {α : Type u} [DecidableEq α] (d : Multiplicity) (s : View .strong α) :
    View d α :=
  match d with
  | .none => noneOfWeak (weakOfStrong s)
  | .weak => weakOfStrong s
  | .strong => s

/-- The level-`d` view of a configuration is the strong view read off at level `d`. -/
theorem Multiplicity.forget_observe {α : Type u} [DecidableEq α] (d : Multiplicity)
    (m : Multiset α) : forget d (observe .strong m) = observe d m := by
  cases d with
  | none => exact observe_none_of_strong m
  | weak => exact observe_weak m
  | strong => rfl

/-! ### The ordering of the levels -/

/-- Two levels of multiplicity detection, where the first **determines** the second:
the view at the second level is a function of the view at the first.  A robot with
strong multiplicity detection therefore sees everything a robot with weak detection
sees, and a robot with weak detection sees everything a robot without multiplicity
detection sees. -/
def Multiplicity.Determines {α : Type u} [DecidableEq α] (d d' : Multiplicity) : Prop :=
  ∃ f : View d α → View d' α, ∀ m : Multiset α, f (observe d m) = observe d' m

/-- **Strong determines weak**. -/
theorem Multiplicity.strongDeterminesWeak {α : Type u} [DecidableEq α] :
    Determines (α := α) .strong .weak :=
  ⟨weakOfStrong, fun m => (observe_weak m).symm⟩

/-- **Weak determines none**. -/
theorem Multiplicity.weakDeterminesNone {α : Type u} [DecidableEq α] :
    Determines (α := α) .weak .none :=
  ⟨noneOfWeak, fun m => (observe_none m).symm⟩

/-- **Strong determines none**. -/
theorem Multiplicity.strongDeterminesNone {α : Type u} [DecidableEq α] :
    Determines (α := α) .strong .none :=
  ⟨fun s => noneOfWeak (weakOfStrong s), fun m => observe_none_of_strong m⟩

/-- Determination is transitive. -/
theorem Multiplicity.Determines.trans {α : Type u} [DecidableEq α] {d d' d'' : Multiplicity}
    (h₁ : Determines (α := α) d d') (h₂ : Determines (α := α) d' d'') :
    Determines (α := α) d d'' := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨fun v => g (f v), fun m => ?_⟩
  show g (f (observe d m)) = observe d'' m
  rw [hf, hg]

/-- Every level determines itself. -/
theorem Multiplicity.Determines.refl {α : Type u} [DecidableEq α] (d : Multiplicity) :
    Determines (α := α) d d :=
  ⟨fun v => v, fun _ => rfl⟩

/-- **Strong determines weak determines none**: on the axis of the atlas, a stronger
multiplicity detection determines every weaker one. -/
theorem Multiplicity.determines_of_assumesLess {α : Type u} [DecidableEq α] {d d' : Multiplicity}
    (h : AssumesLess d' d) : Determines (α := α) d d' := by
  rcases h with h' | hlt
  · subst h'
    exact Determines.refl _
  · cases d with
    | none => cases d' <;> simp_all
    | weak =>
        cases d' with
        | none => exact weakDeterminesNone
        | weak => exact Determines.refl .weak
        | strong => simp_all
    | strong =>
        cases d' with
        | none => exact strongDeterminesNone
        | weak => exact strongDeterminesWeak
        | strong => exact Determines.refl .strong

/-! ### The semantics of the axis -/

/-- A **detector**: the device that turns the configuration of the swarm into the
strong view, that is, into the exact number of robots at every occupied position.
It is the environment of the multiplicity axis: the value of the axis says how much
of the detector's output a robot may read. -/
abbrev Multiplicity.Detector (α : Type u) := Multiset α → View .strong α

/-- The semantics of the multiplicity axis: the detector reveals at least what a
robot with detection level `d` must see, that is, the level-`d` view of every
configuration is a function of the detector's output. -/
def Multiplicity.holds {α : Type u} [DecidableEq α] (d : Multiplicity) (det : Detector α) : Prop :=
  ∀ d' : Multiplicity, AssumesLess d' d →
    ∃ f : View .strong α → View d' α, ∀ m : Multiset α, f (det m) = observe d' m

/-- The semantics is monotone: a detector that reveals everything a strong detector
reveals reveals everything a weaker level requires. -/
theorem Multiplicity.monotone {α : Type u} [DecidableEq α] :
    AtlasAxis.Monotone (Multiplicity.holds (α := α)) := by
  intro d d' h det hdet d'' h''
  exact hdet d'' (AtlasAxis.assumesLess_trans h'' h)

/-- A genuine detector -- one that reports the exact number of robots at every
occupied position -- satisfies the semantics of every level: the axis is not
vacuous. -/
theorem Multiplicity.holds_of_detector {α : Type u} [DecidableEq α] {d : Multiplicity}
    (det : Detector α) (hdet : ∀ m, det m = observe .strong m) : holds d det := by
  intro d' _
  refine ⟨forget d', fun m => ?_⟩
  rw [hdet, forget_observe]

/-- In particular the strong detector satisfies the semantics of every level. -/
theorem Multiplicity.holds_strongDetector {α : Type u} [DecidableEq α] (d : Multiplicity) :
    holds d (fun m => observe .strong m : Multiset α → View .strong α) :=
  holds_of_detector (det := fun m => observe .strong m) (fun _ => rfl)

/-! ## The levels are distinct -/

/-! ### Small examples -/

/-- One robot at position `0`: the robot without multiplicity detection sees the
position `0`, the robot with weak detection sees it as holding a single robot, and
the robot with strong detection counts one robot there. -/
theorem Multiplicity.observe_one :
    observe .none ({0} : Multiset ℕ) = {0} ∧
      observe .weak ({0} : Multiset ℕ) = {(0, .single)} ∧
      (observe .strong ({0} : Multiset ℕ)) 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Two robots at position `0`: the robot without multiplicity detection still sees
only the position `0`, but the robot with weak detection now sees it as holding
more than one robot, and the robot with strong detection counts two robots there. -/
theorem Multiplicity.observe_two :
    observe .none ({0, 0} : Multiset ℕ) = {0} ∧
      observe .weak ({0, 0} : Multiset ℕ) = {(0, .multiple)} ∧
      (observe .strong ({0, 0} : Multiset ℕ)) 0 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Three robots at position `0`: the weak view is the same as for two robots at
that position, but the strong view counts three robots there. -/
theorem Multiplicity.observe_three :
    observe .weak ({0, 0, 0} : Multiset ℕ) = {(0, .multiple)} ∧
      (observe .strong ({0, 0, 0} : Multiset ℕ)) 0 = 3 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **No multiplicity detection does not determine weak detection.**  One robot at a
position and two robots at the same position look the same to a robot without
multiplicity detection, but not to a robot with weak detection. -/
theorem Multiplicity.none_does_not_determine_weak :
    ¬ (∃ f : View .none ℕ → View .weak ℕ,
        ∀ m : Multiset ℕ, f (observe .none m) = observe .weak m) := by
  rintro ⟨f, hf⟩
  have h1 := hf ({0} : Multiset ℕ)
  have h2 := hf ({0, 0} : Multiset ℕ)
  have h12 : observe .none ({0} : Multiset ℕ) = observe .none ({0, 0} : Multiset ℕ) :=
    observe_one.1.trans observe_two.1.symm
  have hweq : observe .weak ({0} : Multiset ℕ) = observe .weak ({0, 0} : Multiset ℕ) := by
    rw [← h1, ← h2, h12]
  have hne : observe .weak ({0} : Multiset ℕ) ≠ observe .weak ({0, 0} : Multiset ℕ) := by
    rw [observe_one.2.1, observe_two.2.1]
    decide
  exact hne hweq

/-- **Weak multiplicity detection does not determine strong detection.**  Two robots
at a position and three robots at the same position look the same to a robot with
weak detection, but not to a robot with strong detection. -/
theorem Multiplicity.weak_does_not_determine_strong :
    ¬ (∃ f : View .weak ℕ → View .strong ℕ,
        ∀ m : Multiset ℕ, f (observe .weak m) = observe .strong m) := by
  rintro ⟨f, hf⟩
  have h1 := hf ({0, 0} : Multiset ℕ)
  have h2 := hf ({0, 0, 0} : Multiset ℕ)
  have h12 : observe .weak ({0, 0} : Multiset ℕ) = observe .weak ({0, 0, 0} : Multiset ℕ) :=
    observe_two.2.1.trans observe_three.1.symm
  have hweq : observe .strong ({0, 0} : Multiset ℕ) = observe .strong ({0, 0, 0} : Multiset ℕ) := by
    rw [← h1, ← h2, h12]
  have hne : observe .strong ({0, 0} : Multiset ℕ) ≠ observe .strong ({0, 0, 0} : Multiset ℕ) := by
    intro he
    have h0 := congrArg (fun s => s 0) he
    rw [observe_two.2.2, observe_three.2] at h0
    exact absurd h0 (by decide)
  exact hne hweq

/-- **The three levels of multiplicity detection are distinct**: strong detection
determines weak detection, which determines no detection, and neither of the two
implications reverses. -/
theorem Multiplicity.levels_distinct :
    Multiplicity.Determines (α := ℕ) .strong .weak ∧
      Multiplicity.Determines (α := ℕ) .weak .none ∧
      ¬ (∃ f : View .none ℕ → View .weak ℕ,
          ∀ m : Multiset ℕ, f (observe .none m) = observe .weak m) ∧
      ¬ (∃ f : View .weak ℕ → View .strong ℕ,
          ∀ m : Multiset ℕ, f (observe .weak m) = observe .strong m) :=
  ⟨strongDeterminesWeak, weakDeterminesNone,
    none_does_not_determine_weak, weak_does_not_determine_strong⟩

end MobilityMatters.Common
