module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication

@[expose] public section

/-!
# The fault axis of the model `search-in-geometric-domains`

The **meaning** of a fault model: which instances the causality condition compares (the robots do
not know which of them the adversary made faulty), what news reaches a robot through a channel
of the communication model, and what the robots report.  The value files are
`Faults/{None,Crash,Byzantine}.lean`.  The fault conditions with the adversary's choice made
explicit (`CrashFaultsOf`, `ByzantineFaultsOf`) were moved here verbatim from `Assemble/Search.lean`.
-/

namespace MobilityMatters.Assemble.Search

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **crash faults** of a variant, with the adversary's choice `F` of the robots that
fail: the robots outside `F` report the hidden point when they pass over it, and never
report a false one; the robots in `F` never report a false one either -- they stay
silent.

This is the component `Search.CrashFaults` of the domain layer, read with the adversary's
choice made explicit: the component says that *some* set of at most `f` robots fails, and
this says which one it is.  The budget `f` of the variant is the bound on the size of
that set, and it is the *instance* that carries the set: the budget is a parameter of the
variant, and the choice is the adversary's. -/
def CrashFaultsOf {k : ℕ} (F : Finset (Fin k)) (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (r : Search.Reports k (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ i ∉ F, Reliable γ x r i) ∧ (∀ i ∈ F, ∀ t y, r i t = some y → y = x)

/-- The **Byzantine faults** of a variant, with the adversary's choice `F` of the robots
that lie: the robots outside `F` report the hidden point when they pass over it, and never
report a false one; the robots in `F` may report a false position.

This is the component `Search.ByzantineFaults` of the domain layer, read with the
adversary's choice made explicit. -/
def ByzantineFaultsOf {k : ℕ} (F : Finset (Fin k))
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (r : Search.Reports k (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i ∉ F, Reliable γ x r i

/-- **The crash faults of the model imply the component of the domain layer**: the
model's condition is the component, with the adversary's choice of the faulty robots
made explicit. -/
theorem crashFaultsOf_of {k : ℕ} {f : ℕ} {F : Finset (Fin k)}
    {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {r : Search.Reports k (EuclideanSpace ℝ (Fin 2))} (hcard : F.card ≤ f)
    (h : CrashFaultsOf F γ x r) : CrashFaults f γ x r := by
  exact ⟨F, hcard, h.1, h.2⟩

/-- **The Byzantine faults of the model imply the component of the domain layer**. -/
theorem byzantineFaultsOf_of {k : ℕ} {f : ℕ} {F : Finset (Fin k)}
    {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {r : Search.Reports k (EuclideanSpace ℝ (Fin 2))} (hcard : F.card ≤ f)
    (h : ByzantineFaultsOf F γ x r) : ByzantineFaults f γ x r := by
  exact ⟨F, hcard, h⟩

/-- The reports of a robot that has not failed: it reports the hidden point exactly
when it passes over it. -/
theorem reports_reliable {k : ℕ} {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {r : Fin k → ℝ → Option (EuclideanSpace ℝ (Fin 2))}
    (hr : ∀ i t, r i t = if γ i t = x then some x else none) (i : Fin k) :
    Reliable γ x r i := by
  constructor
  · intro t hpass
    have hx : γ i t = x := hpass
    simp [hr, hx]
  · intro t y hy
    have hy' : (if γ i t = x then some x else none) = some y := by
      simpa [hr] using hy
    split at hy'
    · simp at hy'; exact hy'.symm
    · simp at hy'

end MobilityMatters.Assemble.Search

namespace MobilityMatters.Assemble.Search.Assumptions.Model.Faults

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open Classical

/-- The **meaning** of a fault model. -/
structure Meaning where
  /-- the instances the causality condition compares (same shape, up to the faults or not) -/
  shape : SearchInstance → SearchInstance → Prop
  /-- the news of robot `j` at the time `u` reaches robot `i` by the time `s`, through a channel of
      the learning relation, in the run that carries it -/
  newsReaches : Communication.LearnsRel → (alg : SearchStrategy) → SearchInstance →
    SearchInstance → (Fin alg.k → ℝ) → Fin alg.k → Fin alg.k → ℝ → ℝ → Prop
  /-- what the robots report: the reliable ones report the hidden point when on it, and never a
      false one -/
  ok : SearchStrategy → SearchInstance → Prop

/-- The compared instances **have the same start** (every value of the axis has it). -/
def Meaning.SameStart (F : Meaning) : Prop :=
  ∀ w w' : SearchInstance, F.shape w w' → w.start = w'.start

/-- The compared instances **have the same speeds** (every value of the axis has it). -/
def Meaning.SameSpeeds (F : Meaning) : Prop :=
  ∀ w w' : SearchInstance, F.shape w w' → w.speeds = w'.speeds

end MobilityMatters.Assemble.Search.Assumptions.Model.Faults
