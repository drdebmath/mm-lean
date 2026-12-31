module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.PlaneEventModel

@[expose] public section

/-!
# The type layer of the event runs of the plane (13 Nov 2026)

Part of the split of the plane engine by assumption (`ownscratch/assumption-split-plane/`,
Stage C1).  The runs of the `async` value of the scheduler axis are the **event runs** of
`Assemble/PlaneEventModel.lean`.  This file holds what the event runs are, independently of what a
variant asks of them: the paths of the plane (with the routing field `keepLight`), the event runs
of a program, their positions, the crash data of a run, the termination of a robot (with the
routing field `terminate`) and the epochs counted on a set of robots.  Like the round runs of the
core, these are indexed by the whole axes record (the system of the program); they read no
assumption's meaning.

The declarations are moved **verbatim** from `Assemble/Plane.lean` (full names kept).  What a
variant asks of an event run — the frames, the fault budget, the fairness of the correct robots,
the goal — is read from the parts in `Assemble/Plane/Compose.lean`; the old readings stay in
`Assemble/Plane.lean`.
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane

noncomputable section

/-- The **paths of the plane**: a moving robot advances along the segment from its position to
its target.  The light a *Compute* leaves is the computed colour, except that a program that
**keeps** its light (`PlaneAlgo.keep`) leaves the light it shows, when the variant routes `Keep`
(`PlaneAxes.keepLight`; 11 Nov 2026). -/
def _root_.MobilityMatters.Assemble.PlaneEvents.planePaths (axes : PlaneAxes)
    (alg : PlaneAlgo axes k) : PlaneEvents.Paths (PlaneAlgo.system axes alg) where
  on := fun (x y z : P) => z ∈ segment ℝ x y
  write := fun snap old new =>
    if axes.keepLight && alg.keep (planeSnapshot.view (axes.memory.access) snap) then old
    else new

/-- The program **never keeps** its light in the variant (`keepLight` off, or `keep` false). -/
def PlaneAlgo.NoKeep (axes : PlaneAxes) (alg : PlaneAlgo axes k) : Prop :=
  axes.keepLight = true → ∀ v, alg.keep v = false

/-- The program **never terminates** in the variant (`terminate` off, or `halt` false). -/
def PlaneAlgo.NoHalt (axes : PlaneAxes) (alg : PlaneAlgo axes k) : Prop :=
  axes.terminate = true → ∀ v, alg.halt v = false

/-- **A variant that does not route `Keep` never keeps a light**: with `keepLight` off, every
program satisfies `NoKeep`, whatever its `keep` field.  Callers pass it (usually with `rfl`) to
`PlaneEvents.planePaths_plain`, to read an event run with plain paths (as in
`Assemble/Plane/ComposeFacts.lean` and the pattern formation and gathering rows). -/
theorem PlaneAlgo.noKeep_of_axes {axes : PlaneAxes} (alg : PlaneAlgo axes k)
    (h : axes.keepLight = false) : alg.NoKeep axes := fun h' => absurd h' (by simp [h])

/-- **A variant that does not route termination never terminates**: with `terminate` off, every
program satisfies `NoHalt`, whatever its `halt` field.  Callers pass it (usually with `rfl`) to
`PlaneEventRun.not_halts`, to discharge the fairness of the correct robots, or directly to
results that need `NoHalt` (as in `Assemble/Plane/ComposeFacts.lean`). -/
theorem PlaneAlgo.noHalt_of_axes {axes : PlaneAxes} (alg : PlaneAlgo axes k)
    (h : axes.terminate = false) : alg.NoHalt axes := fun h' => absurd h' (by simp [h])

/-- **A program that never keeps its light has plain paths**: the *Compute* of its event runs
writes the computed colour. -/
theorem _root_.MobilityMatters.Assemble.PlaneEvents.planePaths_plain {axes : PlaneAxes}
    {alg : PlaneAlgo axes k} (h : alg.NoKeep axes) : (PlaneEvents.planePaths axes alg).Plain := by
  intro v o l
  show (if axes.keepLight && alg.keep (planeSnapshot.view (axes.memory.access) v) then o
    else l) = l
  cases hk : axes.keepLight
  · rfl
  · rw [h hk]; rfl

/-- The **gathering goal** on a configuration: every robot stands at the point `p`. -/
def _root_.MobilityMatters.Assemble.PlaneEvents.gatheredAt (axes : PlaneAxes)
    (alg : PlaneAlgo axes k) (p : P)
    (c : Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light) : Prop :=
  ∀ i, (c i).1 = p

/-- The **event runs** of an algorithm of the plane. -/
abbrev PlaneEventRun (axes : PlaneAxes) (alg : PlaneAlgo axes k) :=
  PlaneEvents.ERun (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)
    (PlaneEvents.planePaths axes alg)

/-- The positions of an event run at time `t`. -/
noncomputable def PlaneEventRun.posAt {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) : ℕ → Config k :=
  fun t i => (r.pos t i : P)

/-- The **crash data** of an event run: the robots that crash, and when; a crashed robot has no
event from its crash time on (it stays where it is, visible, with its colour). -/
structure PlaneEventCrash {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) where
  /-- the robots that crash -/
  crashed : Set (Fin k)
  /-- the time at which a robot crashes -/
  crashAt : Fin k → ℕ
  /-- a crashed robot has no event from its crash time on -/
  frozen : ∀ i ∈ crashed, ∀ t ≥ crashAt i, (r.ev t).robot ≠ some i

/-- Robot `i` **terminates** at time `t` (11 Nov 2026): the event is its *Compute*, on a
snapshot whose view the program answers with `halt`, in a variant that routes termination
(`PlaneAxes.terminate`). -/
def PlaneEventRun.HaltsAt {axes : PlaneAxes} {alg : PlaneAlgo axes k} (r : PlaneEventRun axes alg)
    (t : ℕ) (i : Fin k) : Prop :=
  axes.terminate = true ∧ r.ev t = .compute i ∧ ∃ a cf, (r.state t).phase i = .looked a cf ∧
    alg.halt (planeSnapshot.view (axes.memory.access) ((PlaneAlgo.system axes alg).look a cf i))
      = true

/-- Robot `i` **terminates** in the run. -/
def PlaneEventRun.Halts {axes : PlaneAxes} {alg : PlaneAlgo axes k} (r : PlaneEventRun axes alg)
    (i : Fin k) : Prop :=
  ∃ t, r.HaltsAt t i

/-- A program that never terminates has no terminating robot. -/
theorem PlaneEventRun.not_halts {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (h : alg.NoHalt axes) (r : PlaneEventRun axes alg) (i : Fin k) : ¬ r.Halts i := by
  rintro ⟨t, ht, -, a, cf, -, hh⟩
  rw [h ht] at hh
  exact Bool.false_ne_true hh

/-- An **epoch** of an event run, counted on the robots `C` (11 Nov 2026): within the times
`s, …, u - 1` every robot of `C` looks and then completes a cycle, unless it has terminated
before `u`.  Without termination it is `ERun.EpochOn`. -/
def PlaneEventRun.EpochOn {axes : PlaneAxes} {alg : PlaneAlgo axes k} (r : PlaneEventRun axes alg)
    (C : Set (Fin k)) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i ∈ C, (∃ t < u, r.HaltsAt t i) ∨
    ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧ r.Looks a i ∧ r.Completes b i

/-- The times `s, …, t - 1` contain `m` consecutive epochs of the robots of `C`. -/
def PlaneEventRun.EpochsOn {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, r.EpochOn C s u ∧ r.EpochsOn C m u t

/-- `m + 1` consecutive epochs contain `m`. -/
theorem PlaneEventRun.EpochsOn.pred {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    {r : PlaneEventRun axes alg} {C : Set (Fin k)} :
    ∀ {m s t : ℕ}, r.EpochsOn C (m + 1) s t → r.EpochsOn C m s t
  | 0, _, _, ⟨_, hu, hut⟩ => hu.1.trans hut
  | _ + 1, _, _, ⟨u, hu, hrest⟩ => ⟨u, hu, PlaneEventRun.EpochsOn.pred hrest⟩

/-- Fewer epochs are contained in the same times. -/
theorem PlaneEventRun.EpochsOn.mono {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    {r : PlaneEventRun axes alg} {C : Set (Fin k)} {m m' s t : ℕ}
    (hm : m ≤ m') (h : r.EpochsOn C m' s t) : r.EpochsOn C m s t := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- Without termination the epochs are those of `ERun.EpochsOn`. -/
theorem PlaneEventRun.epochsOn_iff {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (h : alg.NoHalt axes) (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ m s t, r.EpochsOn C m s t ↔ PlaneEvents.ERun.EpochsOn r C m s t := by
  have hno : ∀ t i, ¬ r.HaltsAt t i := fun t i ht => r.not_halts h i ⟨t, ht⟩
  have hE : ∀ s u, r.EpochOn C s u ↔ PlaneEvents.ERun.EpochOn r C s u := by
    intro s u
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i hi => (h2 i hi).resolve_left (fun ⟨t, _, ht⟩ => hno t i ht)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i hi => Or.inr (h2 i hi)⟩
  intro m
  induction m with
  | zero => intro s t; rfl
  | succ m ih =>
    intro s t
    simp only [PlaneEventRun.EpochsOn, PlaneEvents.ERun.EpochsOn, hE, ih]

end

end MobilityMatters.Assemble.Plane
