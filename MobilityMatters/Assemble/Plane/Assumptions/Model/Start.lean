module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# The start condition of a plane variant (hub task 374, engine finding PE1)

An **instance condition** on the initial configuration of the robots, beyond the body's and the
goal's: the start of a plane instance is unrestricted unless the variant's parts say otherwise
(`Compose.Parts.startCondition`, read only by the readings' `wellFormed`).

| source | Lean name | status |
|---|---|---|
| [Cieliebak2012Gathering] §1.3 p. 832 ("distinct locations"), proof of Thm 5.35 ("since H is initial, it is still and plain") | `DistinctStart`, `StartCondition.distinct` | definition |
| [Agmon2006Fault] p. 58 (the start "does not include more than one multiplicity point of nonfaulty robots") | `AtMostOneMultiplicity`, `StartCondition.atMostOneMultiplicity` | definition |
| unrestricted start (the default of every variant) | `StartCondition.any` | definition |

`StartCondition.guard c s P` is the start condition `c` of the configuration `s` conjoined with
the goal's start condition `P`, **by cases on `c`**: for `.any` it *is* `P` (definitionally), so
that a variant at the default reads exactly as before the field existed. Which variant carries
which condition is the generator's table (`PLANE_START_CONDITIONS`), not this file's.
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Plane

/-- **Distinct start**: the robots start at pairwise distinct positions (the "plain" start of
[Cieliebak2012Gathering] §1.3 p. 832). -/
def DistinctStart {k : ℕ} (c : Config k) : Prop := Function.Injective c

/-- **At most one multiplicity point**: every two co-located pairs of robots share one point
([Agmon2006Fault] p. 58). -/
def AtMostOneMultiplicity {k : ℕ} (c : Config k) : Prop :=
  ∀ i j i' j' : Fin k, i ≠ j → c i = c j → i' ≠ j' → c i' = c j' → c i = c i'

/-- The **start condition** of a plane variant: an instance condition on the initial
configuration. -/
inductive StartCondition where
  /-- no condition: robots may start anywhere, co-located or not (the default) -/
  | any
  /-- pairwise distinct positions -/
  | distinct
  /-- at most one point holds two or more robots -/
  | atMostOneMultiplicity
  deriving DecidableEq, Repr

namespace StartCondition

/-- The condition a start condition puts on a configuration. -/
def holds : StartCondition → {k : ℕ} → Config k → Prop
  | .any, _, _ => True
  | .distinct, _, c => DistinctStart c
  | .atMostOneMultiplicity, _, c => AtMostOneMultiplicity c

/-- The start condition `sc` of `s` conjoined with the condition `P`; for `.any` it is `P`
itself (definitionally), so that the default changes no reading. -/
def guard : StartCondition → {k : ℕ} → Config k → Prop → Prop
  | .any, _, _, P => P
  | .distinct, _, c, P => DistinctStart c ∧ P
  | .atMostOneMultiplicity, _, c, P => AtMostOneMultiplicity c ∧ P

@[simp] theorem holds_any {k : ℕ} (c : Config k) : StartCondition.any.holds c := trivial

@[simp] theorem guard_any {k : ℕ} (c : Config k) (P : Prop) :
    StartCondition.any.guard c P ↔ P := Iff.rfl

/-- The guard is the condition and `P`. -/
theorem guard_iff (sc : StartCondition) {k : ℕ} (c : Config k) (P : Prop) :
    sc.guard c P ↔ sc.holds c ∧ P := by
  cases sc <;> simp [guard, holds]

/-- The guard gives `P`, whatever the condition. -/
theorem guard_elim {sc : StartCondition} {k : ℕ} {c : Config k} {P : Prop}
    (h : sc.guard c P) : P := ((guard_iff sc c P).1 h).2

/-- The guard gives the condition. -/
theorem guard_holds {sc : StartCondition} {k : ℕ} {c : Config k} {P : Prop}
    (h : sc.guard c P) : sc.holds c := ((guard_iff sc c P).1 h).1

/-- Build the guard from the condition and `P`. -/
theorem guard_intro {sc : StartCondition} {k : ℕ} {c : Config k} {P : Prop}
    (hc : sc.holds c) (hP : P) : sc.guard c P := (guard_iff sc c P).2 ⟨hc, hP⟩

end StartCondition

/-- A distinct start has at most one multiplicity point (it has none). -/
theorem DistinctStart.atMostOneMultiplicity {k : ℕ} {c : Config k} (h : DistinctStart c) :
    AtMostOneMultiplicity c :=
  fun _ _ _ _ hij he _ _ => absurd (h he) hij

/-- A distinct start satisfies every start condition. -/
theorem StartCondition.holds_of_distinct (sc : StartCondition) {k : ℕ} {c : Config k}
    (h : DistinctStart c) : sc.holds c := by
  cases sc
  · trivial
  · exact h
  · exact h.atMostOneMultiplicity

/-- A distinct start passes every guard whose `P` holds. -/
theorem StartCondition.guard_of_distinct (sc : StartCondition) {k : ℕ} {c : Config k} {P : Prop}
    (h : DistinctStart c) (hP : P) : sc.guard c P :=
  StartCondition.guard_intro (sc.holds_of_distinct h) hP

end MobilityMatters.Assemble.Plane
