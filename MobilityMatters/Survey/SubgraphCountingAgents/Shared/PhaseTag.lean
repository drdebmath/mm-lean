module

public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

@[expose] public section

/-!
# Phase tags shared by the setup and tree compositions

The composed rules of `TriangleSetupCompose` and `TriangleTreeExtract` carry a phase bit in the
low bit of the register.  The tag helpers and the restart of a run are defined here once.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV (helper, no statement) | `tagged`, `projected`, `tagOf`, `phaseStates`, `startPhase` | DEFINED |
| [Chand2026Triangle] §IV (helper) | `tagOf_tagged`, `projected_tagged`, `projected_coLights`, `size_tagged` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.PhaseTag

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

/-- The low bit identifies the phase while preserving the other light fields. -/
def tagged {D : ℕ} (tag : Bool) (l : TMem 1 D) : TMem 1 D :=
  { l with reg := 2 * l.reg + tag.toNat }

/-- Drops the phase bit: halves the register of a light and keeps its other fields, undoing `tagged`. -/
def projected {D : ℕ} (l : TMem 1 D) : TMem 1 D :=
  { l with reg := l.reg / 2 }

/-- Reads the phase bit of a light: `true` exactly when its register is odd (the width phase), `false` for the tree phase. -/
def tagOf {D : ℕ} (l : TMem 1 D) : Bool :=
  l.reg % 2 == 1

/-- Reading the phase bit of a tagged light returns the tag that was written. -/
theorem tagOf_tagged {D : ℕ} (tag : Bool) (l : TMem 1 D) :
    tagOf (tagged tag l) = tag := by
  have h : (2 * l.reg + tag.toNat) % 2 = tag.toNat := by
    cases tag <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  unfold tagOf tagged
  change ((2 * l.reg + tag.toNat) % 2 == 1) = tag
  rw [h]
  cases tag <;> rfl

/-- Projecting a tagged light gives back the original light, for either tag. -/
theorem projected_tagged {D : ℕ} (tag : Bool) (l : TMem 1 D) :
    projected (tagged tag l) = l := by
  have h : (2 * l.reg + tag.toNat) / 2 = l.reg := by
    cases tag <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  cases l
  simp only [projected, tagged] at *
  rw [h]

/-- If every robot's light carries the same tag, projecting the multiset of lights that robot `i` sees at its node gives the co-located lights of the untagged configuration. -/
theorem projected_coLights {n k D : ℕ} (pos : Fin k → Fin n)
    (lt : Fin k → TMem 1 D) (tag : Bool) (i : Fin k) :
    (tCoLights pos (fun j => tagged tag (lt j)) i).map projected = tCoLights pos lt i := by
  simp [tCoLights, Multiset.map_map, projected_tagged]

/-- Tagging costs at most one bit: the bit size of a tagged register is at most the bit size of the original register plus one. -/
theorem size_tagged {D : ℕ} (tag : Bool) (l : TMem 1 D) :
    Nat.size (tagged tag l).reg ≤ Nat.size l.reg + 1 := by
  have h := (Nat.size_le.mp (le_refl (Nat.size l.reg)))
  apply Nat.size_le.mpr
  change 2 * l.reg + tag.toNat < 2 ^ (Nat.size l.reg + 1)
  rw [pow_succ]
  cases tag <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

open MobilityMatters.Assemble.GraphAgents in
/-- Positions and lights of `k` robots after `t` synchronous rounds of `rule` on the instance's graph, starting from `start` and `light`. Each round every robot applies `rule` to its degree, port reversal, light and co-located lights, moves along the returned port, and keeps its label. -/
def phaseStates {w : GraphAgentInstance} {k : ℕ} (rule : TRule 1)
    (start : Fin k → Fin w.n) (light : Fin k → TMem 1 w.D) :
    ℕ → (Fin k → Fin w.n) × (Fin k → TMem 1 w.D)
  | 0 => (start, light)
  | t + 1 =>
    let (pos, lt) := phaseStates rule start light t
    let step := fun i => rule w.D (w.G.degree (pos i)) (w.G.rev (pos i)) (lt i)
      (tCoLights pos lt i)
    (fun i => tStepTo w.G (pos i) (step i).2,
      fun i => { (step i).1 with label := (lt i).label })

open MobilityMatters.Assemble.GraphAgents in
/-- Starts a fresh run of `phase` from positions `start`, each robot's light initialised by `phaseLight` with register `reg i` and the label of `R`. The run reuses the labels, label bounds, size bound and connectivity of `R`; its rounds are `phaseStates`. -/
def startPhase {rule : TRule 1} {w : GraphAgentInstance} {k : ℕ}
    (R : PhaseRun rule w k) (phase : TRule 1)
    (start : Fin k → Fin w.n) (reg : Fin k → ℕ) : PhaseRun phase w k where
  pos t := (phaseStates phase start (fun i => phaseLight w.D (reg i) (some (R.lab i))) t).1
  lt t := (phaseStates phase start (fun i => phaseLight w.D (reg i) (some (R.lab i))) t).2
  hstep := fun _ _ => ⟨rfl, rfl⟩
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

end MobilityMatters.Survey.SubgraphCountingAgents.PhaseTag
