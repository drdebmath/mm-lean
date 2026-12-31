module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family `mutual-visibility`

The robots reach, without colliding, a configuration in which every robot sees every other one; with faults and the kind `correct`, on the correct robots.

The goal record of the variant (`PlaneGoal`) is the argument.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

/-! ## The goal predicates (moved verbatim from `Assemble/Plane.lean`, full names kept) -/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane

noncomputable section

/-! ### The goal of the family `mutual-visibility` (5 Nov 2026)

The goal of the family reads the readings of `Survey/MutualVisibility/Goal.lean`
(`mutualVisibilityHolds`).  For the time and for the faulty variants it is read **on a set
`S` of robots from a round `T`** (`mutualVisibilityFrom`): no two robots of `S` ever share a
point (for fat robots: their discs never overlap), and the robots of `S` see each other --
in the **whole** configuration, so that every robot, faulty or not, is an obstacle
(`Plane.SeesOpaque`, `Survey.MutualVisibility.SeesFat`).  For `S` the whole team the reading
at some round is the goal of the family (`mutualVisibilityFrom_univ`). -/

/-- No two robots of `S` share a point. -/
def NoCollisionOn {k : ℕ} (S : Finset (Fin k)) (c : Config k) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≠ c j

/-- The discs of the robots of `S` do not overlap (fat robots, unit discs). -/
def FatOn {k : ℕ} (S : Finset (Fin k)) (c : Config k) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ dist (c i) (c j)

/-- Every robot of `S` sees every other robot of `S`, opaque point robots: no robot of the
configuration lies on the open segment between them. -/
def SeeEachOtherOn {k : ℕ} (S : Finset (Fin k)) (c : Config k) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → SeesOpaque c i j

/-- Every robot of `S` sees every other robot of `S`, fat robots: the open segment between
their centres meets no other disc of the configuration. -/
def SeeEachOtherFatOn {k : ℕ} (S : Finset (Fin k)) (c : Config k) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Survey.MutualVisibility.SeesFat c i j

/-- The **goal of the family `mutual-visibility`**, on a run, in the reading `r`: the four
goals of `Survey/MutualVisibility/Goal.lean`. -/
def mutualVisibilityHolds (r : VisibilityReading) {m : ℕ} (c : ℕ → Config m) : Prop :=
  match r with
  | .goal => Survey.MutualVisibility.Goal c
  | .terminating => Survey.MutualVisibility.GoalTerminating c
  | .permanent => Survey.MutualVisibility.GoalPermanent c
  | .fat => Survey.MutualVisibility.GoalFat c

/-- The **goal of the family `mutual-visibility` on the robots of `S`, done at round `T`**:
the robots of `S` never collide (fat robots: never overlap), and they see each other by
round `T` (`goal`, `fat`), from round `T` on (`permanent`), or from round `T` on while they
stand still (`terminating`). -/
def mutualVisibilityFrom (r : VisibilityReading) {k : ℕ} (S : Finset (Fin k))
    (pos : ℕ → Config k) (T : ℕ) : Prop :=
  match r with
  | .goal => (∀ t, NoCollisionOn S (pos t)) ∧ ∃ t ≤ T, SeeEachOtherOn S (pos t)
  | .terminating => (∀ t, NoCollisionOn S (pos t)) ∧
      (∀ i ∈ S, Survey.MutualVisibility.StoppedFrom pos i T) ∧ ∀ t ≥ T, SeeEachOtherOn S (pos t)
  | .permanent => (∀ t, NoCollisionOn S (pos t)) ∧ ∀ t ≥ T, SeeEachOtherOn S (pos t)
  | .fat => (∀ t, FatOn S (pos t)) ∧ ∃ t ≤ T, SeeEachOtherFatOn S (pos t)

/-- On a boundary-sight route, the fat goal uses the same sight convention as
the Look. Every robot remains a possible obstacle, including those outside S. -/
def mutualVisibilityFromWith (boundary : Bool) (r : VisibilityReading) {k : ℕ}
    (S : Finset (Fin k)) (pos : ℕ → Config k) (T : ℕ) : Prop :=
  if boundary && (match r with | .fat => true | _ => false) then
    (∀ t, FatOn S (pos t)) ∧
      ∃ t ≤ T, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → SeesFatBoundary (pos t) i j
  else mutualVisibilityFrom r S pos T

/-- Boundary sight for the unbounded fat goal. -/
def mutualVisibilityHoldsWith (boundary : Bool) (r : VisibilityReading) {k : ℕ}
    (pos : ℕ → Config k) : Prop :=
  if boundary && (match r with | .fat => true | _ => false) then
    (∀ t, FatConfig (pos t)) ∧ ∃ t, ∀ i j, i ≠ j → SeesFatBoundary (pos t) i j
  else mutualVisibilityHolds r pos

/-- **Done at a round, done later.** -/
theorem mutualVisibilityFrom_mono {r : VisibilityReading} {k : ℕ} {S : Finset (Fin k)}
    {pos : ℕ → Config k} {T T' : ℕ} (hT : T ≤ T') (h : mutualVisibilityFrom r S pos T) :
    mutualVisibilityFrom r S pos T' := by
  cases r with
  | goal => obtain ⟨h1, t, ht, h2⟩ := h; exact ⟨h1, t, ht.trans hT, h2⟩
  | terminating =>
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h1, fun i hi t' ht' => ?_, fun t ht => h3 t (hT.trans ht)⟩
      rw [h2 i hi t' (hT.trans ht'), h2 i hi T' hT]
  | permanent => exact ⟨h.1, fun t ht => h.2 t (hT.trans ht)⟩
  | fat => obtain ⟨h1, t, ht, h2⟩ := h; exact ⟨h1, t, ht.trans hT, h2⟩

/-- No collision on the whole team means the configuration is injective: all robots stand on distinct
points. Used in `mutualVisibilityFrom_univ` to turn the collision conjunct on `Finset.univ` into
the collision conjunct of the family goal. -/
theorem noCollisionOn_univ {k : ℕ} {c : Config k} (h : NoCollisionOn Finset.univ c) :
    Function.Injective c := by
  intro i j hij
  by_contra hne
  exact h i (Finset.mem_univ _) j (Finset.mem_univ _) hne hij

/-- Non-overlap of discs on the whole team is `FatConfig`: any two distinct robots are at distance at
least `2`. Used in the `fat` case of `mutualVisibilityFrom_univ`. -/
theorem fatOn_univ {k : ℕ} {c : Config k} (h : FatOn Finset.univ c) : FatConfig c :=
  fun i j hij => h i (Finset.mem_univ _) j (Finset.mem_univ _) hij

/-- **On the whole team, the goal done at a round is the goal of the family.** -/
theorem mutualVisibilityFrom_univ {r : VisibilityReading} {k : ℕ} {pos : ℕ → Config k} {T : ℕ}
    (h : mutualVisibilityFrom r Finset.univ pos T) : mutualVisibilityHolds r pos := by
  cases r with
  | goal =>
      obtain ⟨h1, t, -, h2⟩ := h
      exact ⟨fun t => noCollisionOn_univ (h1 t),
        t, fun i j hij => h2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩
  | terminating =>
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨fun t => noCollisionOn_univ (h1 t), T, fun i => h2 i (Finset.mem_univ _),
        fun i j hij => h3 T le_rfl i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩
  | permanent =>
      exact ⟨fun t => noCollisionOn_univ (h.1 t),
        T, fun t ht i j hij => h.2 t ht i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩
  | fat =>
      obtain ⟨h1, t, -, h2⟩ := h
      exact ⟨fun t => fatOn_univ (h1 t),
        t, fun i j hij => h2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩

/-- **The goal of the family is reached at some round, on the whole team.** -/
theorem mutualVisibilityHolds_iff {r : VisibilityReading} {k : ℕ} {pos : ℕ → Config k} :
    mutualVisibilityHolds r pos ↔ ∃ T, mutualVisibilityFrom r Finset.univ pos T := by
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => mutualVisibilityFrom_univ h⟩
  have hnc : ∀ c : Config k, Function.Injective c → NoCollisionOn Finset.univ c :=
    fun c hc i _ j _ hij heq => hij (hc heq)
  cases r with
  | goal =>
      obtain ⟨h1, t, h2⟩ := h
      exact ⟨t, fun t => hnc _ (h1 t), t, le_rfl, fun i _ j _ hij => h2 i j hij⟩
  | terminating =>
      obtain ⟨h1, T, h2, h3⟩ := h
      refine ⟨T, fun t => hnc _ (h1 t), fun i _ => h2 i, fun t ht i _ j _ hij => ?_⟩
      have hc : pos t = pos T := funext fun l => h2 l t ht
      rw [hc]; exact h3 i j hij
  | permanent =>
      obtain ⟨h1, T, h2⟩ := h
      exact ⟨T, fun t => hnc _ (h1 t), fun t ht i _ j _ hij => h2 t ht i j hij⟩
  | fat =>
      obtain ⟨h1, t, h2⟩ := h
      exact ⟨t, fun t i _ j _ hij => h1 t i j hij, t, le_rfl, fun i _ j _ hij => h2 i j hij⟩

/-! ### The collision scope (hub task 725, #289 C1, 3 Dec 2026)

For **crash** faults the source asks for no collision at all ([Aljohani2018Faults] Thm 1.1,
p. 33), and a crashed robot stays on its point (section 2, p. 34): a correct robot moving onto
a crashed one is a collision.  The scope `.all` reads every collision conjunct of
`mutualVisibilityFrom` against **every** robot: `∀ i ∈ S, ∀ j, i ≠ j → pos t i ≠ pos t j`
(this form is chosen; `mutualVisibilityFromScoped_all_of_univ` is the bridge from
`NoCollisionOn Finset.univ`).  The scope `.correct` is, by definition, the current reading
`mutualVisibilityFrom` (`mutualVisibilityFromScoped_correct`, by `rfl`); Byzantine variants keep
it, since a Byzantine robot is not an obstacle the correct robots must avoid by the goal.

The fat reading `.fat` with the scope `.all` reads `FatAllOn` (every disc of `S` clear of every
other disc).  No fat crash variant exists today (3 Dec 2026): the only mutual-visibility variant
with `faults = crash` is `crash`, with opaque point robots. -/

/-- Which robots a correct robot must not collide with: the correct robots of `S` only
(`correct`, the current reading), or every robot of the team, crashed ones included (`all`). -/
inductive CollisionScope
  | correct
  | all
  deriving DecidableEq, Repr

/-- No robot of `S` shares a point with **any** other robot of the team. -/
def NoCollisionAllOn {k : ℕ} (S : Finset (Fin k)) (c : Config k) : Prop :=
  ∀ i ∈ S, ∀ j, i ≠ j → c i ≠ c j

/-- The disc of no robot of `S` overlaps the disc of **any** other robot (fat robots). -/
def FatAllOn {k : ℕ} (S : Finset (Fin k)) (c : Config k) : Prop :=
  ∀ i ∈ S, ∀ j, i ≠ j → 2 ≤ dist (c i) (c j)

/-- Avoiding every robot of the team implies avoiding the other robots of `S`: the `.all` collision
conjunct gives the `.correct` one by restricting `j` to `S`. Used in
`mutualVisibilityFromScoped_all_correct`. -/
theorem NoCollisionAllOn.noCollisionOn {k : ℕ} {S : Finset (Fin k)} {c : Config k}
    (h : NoCollisionAllOn S c) : NoCollisionOn S c :=
  fun i hi j _ hij => h i hi j hij

/-- Fat version of `NoCollisionAllOn.noCollisionOn`: a disc of `S` clear of every other disc is clear of
the other discs of `S`. Used in the `fat` case of `mutualVisibilityFromScoped_all_correct`. -/
theorem FatAllOn.fatOn {k : ℕ} {S : Finset (Fin k)} {c : Config k}
    (h : FatAllOn S c) : FatOn S c :=
  fun i hi j _ hij => h i hi j hij

/-- **The bridge**: no collision on the whole team gives the collision conjunct of `.all`. -/
theorem noCollisionAllOn_of_univ {k : ℕ} {S : Finset (Fin k)} {c : Config k}
    (h : NoCollisionOn Finset.univ c) : NoCollisionAllOn S c :=
  fun i _ j hij => h i (Finset.mem_univ _) j (Finset.mem_univ _) hij

/-- Fat version of `noCollisionAllOn_of_univ`: non-overlap of discs on the whole team gives the `FatAllOn`
conjunct on every set `S`. Used in the `fat` case of `mutualVisibilityFromScoped_all_of_univ`. -/
theorem fatAllOn_of_univ {k : ℕ} {S : Finset (Fin k)} {c : Config k}
    (h : FatOn Finset.univ c) : FatAllOn S c :=
  fun i _ j hij => h i (Finset.mem_univ _) j (Finset.mem_univ _) hij

/-- The goal of the family on the robots of `S`, done at round `T`, with the collision scope
`sc`: for `.correct` it is `mutualVisibilityFrom` itself; for `.all` every collision conjunct
(`goal`, `terminating`, `permanent`; `fat`) is read against every robot of the team. -/
def mutualVisibilityFromScoped (sc : CollisionScope) (r : VisibilityReading) {k : ℕ}
    (S : Finset (Fin k)) (pos : ℕ → Config k) (T : ℕ) : Prop :=
  match sc with
  | .correct => mutualVisibilityFrom r S pos T
  | .all =>
      match r with
      | .goal => (∀ t, NoCollisionAllOn S (pos t)) ∧ ∃ t ≤ T, SeeEachOtherOn S (pos t)
      | .terminating => (∀ t, NoCollisionAllOn S (pos t)) ∧
          (∀ i ∈ S, Survey.MutualVisibility.StoppedFrom pos i T) ∧
          ∀ t ≥ T, SeeEachOtherOn S (pos t)
      | .permanent => (∀ t, NoCollisionAllOn S (pos t)) ∧ ∀ t ≥ T, SeeEachOtherOn S (pos t)
      | .fat => (∀ t, FatAllOn S (pos t)) ∧ ∃ t ≤ T, SeeEachOtherFatOn S (pos t)

/-- **The scope `.correct` is the current goal**, definitionally. -/
theorem mutualVisibilityFromScoped_correct {r : VisibilityReading} {k : ℕ}
    {S : Finset (Fin k)} {pos : ℕ → Config k} {T : ℕ} :
    mutualVisibilityFromScoped .correct r S pos T = mutualVisibilityFrom r S pos T := rfl

/-- **The all-robots goal implies the current one.** -/
theorem mutualVisibilityFromScoped_all_correct {r : VisibilityReading} {k : ℕ}
    {S : Finset (Fin k)} {pos : ℕ → Config k} {T : ℕ}
    (h : mutualVisibilityFromScoped .all r S pos T) : mutualVisibilityFrom r S pos T := by
  cases r with
  | goal => exact ⟨fun t => (h.1 t).noCollisionOn, h.2⟩
  | terminating => exact ⟨fun t => (h.1 t).noCollisionOn, h.2⟩
  | permanent => exact ⟨fun t => (h.1 t).noCollisionOn, h.2⟩
  | fat => exact ⟨fun t => (h.1 t).fatOn, h.2⟩

/-- Every scope implies the current goal. -/
theorem mutualVisibilityFromScoped.toFrom {sc : CollisionScope} {r : VisibilityReading} {k : ℕ}
    {S : Finset (Fin k)} {pos : ℕ → Config k} {T : ℕ}
    (h : mutualVisibilityFromScoped sc r S pos T) : mutualVisibilityFrom r S pos T := by
  cases sc with
  | correct => exact h
  | all => exact mutualVisibilityFromScoped_all_correct h

/-- **Done at a round, done later**, in every collision scope. -/
theorem mutualVisibilityFromScoped_mono {sc : CollisionScope} {r : VisibilityReading} {k : ℕ}
    {S : Finset (Fin k)} {pos : ℕ → Config k} {T T' : ℕ} (hT : T ≤ T')
    (h : mutualVisibilityFromScoped sc r S pos T) : mutualVisibilityFromScoped sc r S pos T' := by
  cases sc with
  | correct => exact mutualVisibilityFrom_mono hT h
  | all =>
      cases r with
      | goal => obtain ⟨h1, t, ht, h2⟩ := h; exact ⟨h1, t, ht.trans hT, h2⟩
      | terminating =>
          obtain ⟨h1, h2, h3⟩ := h
          refine ⟨h1, fun i hi t' ht' => ?_, fun t ht => h3 t (hT.trans ht)⟩
          rw [h2 i hi t' (hT.trans ht'), h2 i hi T' hT]
      | permanent => exact ⟨h.1, fun t ht => h.2 t (hT.trans ht)⟩
      | fat => obtain ⟨h1, t, ht, h2⟩ := h; exact ⟨h1, t, ht.trans hT, h2⟩

/-- **The bridge, on the goal**: the current goal read on the whole team gives the all-robots
goal on every set `S` of robots (no collision on `Finset.univ` is the collision conjunct of
`.all`; sight and standing still restrict to `S`). -/
theorem mutualVisibilityFromScoped_all_of_univ {r : VisibilityReading} {k : ℕ}
    {S : Finset (Fin k)} {pos : ℕ → Config k} {T : ℕ}
    (h : mutualVisibilityFrom r Finset.univ pos T) : mutualVisibilityFromScoped .all r S pos T := by
  cases r with
  | goal =>
      obtain ⟨h1, t, ht, h2⟩ := h
      exact ⟨fun t => noCollisionAllOn_of_univ (h1 t), t, ht,
        fun i _ j _ hij => h2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩
  | terminating =>
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨fun t => noCollisionAllOn_of_univ (h1 t), fun i _ => h2 i (Finset.mem_univ _),
        fun t ht i _ j _ hij => h3 t ht i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩
  | permanent =>
      exact ⟨fun t => noCollisionAllOn_of_univ (h.1 t),
        fun t ht i _ j _ hij => h.2 t ht i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩
  | fat =>
      obtain ⟨h1, t, ht, h2⟩ := h
      exact ⟨fun t => fatAllOn_of_univ (h1 t), t, ht,
        fun i _ j _ hij => h2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij⟩

/-- On the whole team the two scopes agree. -/
theorem mutualVisibilityFromScoped_univ_iff {sc : CollisionScope} {r : VisibilityReading}
    {k : ℕ} {pos : ℕ → Config k} {T : ℕ} :
    mutualVisibilityFromScoped sc r Finset.univ pos T ↔ mutualVisibilityFrom r Finset.univ pos T :=
  ⟨mutualVisibilityFromScoped.toFrom, fun h => by
    cases sc with
    | correct => exact h
    | all => exact mutualVisibilityFromScoped_all_of_univ h⟩

/-- `mutualVisibilityFromWith` with the collision scope `sc`: the boundary-sight fat reading
uses `FatAllOn` for `.all`; `.correct` is `mutualVisibilityFromWith` itself. -/
def mutualVisibilityFromWithScope (boundary : Bool) (sc : CollisionScope) (r : VisibilityReading)
    {k : ℕ} (S : Finset (Fin k)) (pos : ℕ → Config k) (T : ℕ) : Prop :=
  match sc with
  | .correct => mutualVisibilityFromWith boundary r S pos T
  | .all =>
      if boundary && (match r with | .fat => true | _ => false) then
        (∀ t, FatAllOn S (pos t)) ∧
          ∃ t ≤ T, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → SeesFatBoundary (pos t) i j
      else mutualVisibilityFromScoped .all r S pos T

/-- The scope `.correct` of `mutualVisibilityFromWithScope` is `mutualVisibilityFromWith`, whatever the
sight convention `boundary` (by `rfl`). -/
theorem mutualVisibilityFromWithScope_correct {boundary : Bool} {r : VisibilityReading} {k : ℕ}
    {S : Finset (Fin k)} {pos : ℕ → Config k} {T : ℕ} :
    mutualVisibilityFromWithScope boundary .correct r S pos T =
      mutualVisibilityFromWith boundary r S pos T := rfl

/-- With the centre sight convention the scoped reading is `mutualVisibilityFromScoped`. -/
theorem mutualVisibilityFromWithScope_false {sc : CollisionScope} {r : VisibilityReading} {k : ℕ}
    {S : Finset (Fin k)} {pos : ℕ → Config k} {T : ℕ} :
    mutualVisibilityFromWithScope false sc r S pos T = mutualVisibilityFromScoped sc r S pos T := by
  cases sc <;> rfl

end

end MobilityMatters.Assemble.Plane

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **The goal of the family `mutual-visibility`**, for the goal record `goal`. -/
def meaningWithSight (goal : PlaneGoal) (boundary : Bool) : Family.Goal.Meaning where
  start _ _ w := Function.Injective w.2.start
  holdsRun F {_} {k} {_} e _ :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (mutualVisibilityHoldsWith boundary goal.visibilityReading pos) (match goal.gatheringKind with
      | .correct => F.correctly e (fun S => ∃ T, mutualVisibilityFromWith boundary goal.visibilityReading S pos T)
          (mutualVisibilityHoldsWith boundary goal.visibilityReading pos)
      | _ => mutualVisibilityHoldsWith boundary goal.visibilityReading pos)
  holdsRunFrom F {_} {k} {_} e _ T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    let mv : Finset (Fin k) → Prop := fun S => mutualVisibilityFromWith boundary goal.visibilityReading S pos T
    F.ifNone (mv Finset.univ) (match goal.gatheringKind with
      | .correct => F.correctly e mv (mv Finset.univ)
      | _ => mv Finset.univ)
  holdsEv F {_} pos Fs _ _ :=
    F.ifNone (mutualVisibilityHoldsWith boundary goal.visibilityReading pos) (match goal.gatheringKind with
      | .correct => ∃ T, mutualVisibilityFromWith boundary goal.visibilityReading (correctRobots Fs) pos T
      | _ => mutualVisibilityHoldsWith boundary goal.visibilityReading pos)
  holdsEvFrom F {k} pos Fs _ _ T :=
    let mv : Finset (Fin k) → Prop := fun S => mutualVisibilityFromWith boundary goal.visibilityReading S pos T
    F.ifNone (mv Finset.univ) (match goal.gatheringKind with
      | .correct => mv (correctRobots Fs)
      | _ => mv Finset.univ)

/-- **The goal of the family `mutual-visibility` with a collision scope** (hub task 725):
`meaningWithSight` with every goal read on a set of robots through
`mutualVisibilityFromWithScope boundary sc`.  For `sc = .correct` it is `meaningWithSight`
(`meaningWithScope_correct`, by `rfl`).  The generator emits the scope `.all` for the variant
`crash` only (coordinator 2b). -/
def meaningWithScope (goal : PlaneGoal) (boundary : Bool) (sc : CollisionScope) :
    Family.Goal.Meaning where
  start _ _ w := Function.Injective w.2.start
  holdsRun F {_} {k} {_} e _ :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (mutualVisibilityHoldsWith boundary goal.visibilityReading pos) (match goal.gatheringKind with
      | .correct => F.correctly e
          (fun S => ∃ T, mutualVisibilityFromWithScope boundary sc goal.visibilityReading S pos T)
          (mutualVisibilityHoldsWith boundary goal.visibilityReading pos)
      | _ => mutualVisibilityHoldsWith boundary goal.visibilityReading pos)
  holdsRunFrom F {_} {k} {_} e _ T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    let mv : Finset (Fin k) → Prop :=
      fun S => mutualVisibilityFromWithScope boundary sc goal.visibilityReading S pos T
    F.ifNone (mv Finset.univ) (match goal.gatheringKind with
      | .correct => F.correctly e mv (mv Finset.univ)
      | _ => mv Finset.univ)
  holdsEv F {_} pos Fs _ _ :=
    F.ifNone (mutualVisibilityHoldsWith boundary goal.visibilityReading pos) (match goal.gatheringKind with
      | .correct => ∃ T, mutualVisibilityFromWithScope boundary sc goal.visibilityReading
          (correctRobots Fs) pos T
      | _ => mutualVisibilityHoldsWith boundary goal.visibilityReading pos)
  holdsEvFrom F {k} pos Fs _ _ T :=
    let mv : Finset (Fin k) → Prop :=
      fun S => mutualVisibilityFromWithScope boundary sc goal.visibilityReading S pos T
    F.ifNone (mv Finset.univ) (match goal.gatheringKind with
      | .correct => mv (correctRobots Fs)
      | _ => mv Finset.univ)

/-- **The scope `.correct` is the current meaning**, definitionally. -/
theorem meaningWithScope_correct (goal : PlaneGoal) (boundary : Bool) :
    meaningWithScope goal boundary .correct = meaningWithSight goal boundary := rfl

/-- The family goal with the original centre sight convention. -/
def meaning (goal : PlaneGoal) : Family.Goal.Meaning :=
  meaningWithSight goal false

/-- The family goal of a routed fat variant with boundary-point sight. -/
def boundaryMeaning (goal : PlaneGoal) : Family.Goal.Meaning :=
  meaningWithSight goal true

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal
