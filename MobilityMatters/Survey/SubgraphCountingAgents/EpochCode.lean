module

public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

/-!
# Epoch coding shared by the triangle and butterfly guess epochs

The port code, the running light of a guess epoch and the phase-simulation kit were repeated word
for word in `TriangleTreeEpochs` and `ButterflyEpochs`; they live here once.

| source | Lean name | status |
| --- | --- | --- |
| (support, no paper statement) | `wCode`, `wPort`, `wEnc`, `wDec`, `wJ`, `wK`, `wStates`, `wPhase` and their round-trip lemmas | DEFINED / PROVED (helper lemmas) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.EpochCode

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

@[expose] public section

/-- Port code: `0` for `none`, `q + 1` for port `q`. -/
def wCode {D : ℕ} : Option (Fin D) → ℕ
  | none => 0
  | some q => q.val + 1

/-- Inverse of `wCode` (the decoding of `epochSplit`). -/
def wPort (D c : ℕ) : Option (Fin D) :=
  if _h : c = 0 then none else if h2 : c - 1 < D then some ⟨c - 1, h2⟩ else none

/-- Decoding inverts the port code: `wPort D (wCode o) = o` for every port option `o`. -/
theorem wPort_code {D : ℕ} (o : Option (Fin D)) : wPort D (wCode o) = o := by
  cases o <;> simp [wPort, wCode]

/-- A port code is at most `D`: `wCode o ≤ D` (`none` codes to `0`, port `q` to `q + 1 ≤ D`). -/
theorem wCode_le {D : ℕ} (o : Option (Fin D)) : wCode o ≤ D := by
  cases o with
  | none => exact Nat.zero_le _
  | some q => exact q.isLt

/-- The running light: epoch `j`, round `t` inside it, and the simulated inner light. -/
def wEnc {D : ℕ} (j t : ℕ) (l : TMem 1 D) : TMem 1 D :=
  ⟨⟨none, 0⟩, l.label, Nat.pair (Nat.pair j t) (Nat.pair (wCode l.mem.entry) l.reg)⟩

/-- The simulated inner light of a running light. -/
def wDec {D : ℕ} (l : TMem 1 D) : TMem 1 D :=
  ⟨⟨wPort D (Nat.unpair (Nat.unpair l.reg).2).1, 0⟩, l.label,
    (Nat.unpair (Nat.unpair l.reg).2).2⟩

/-- The epoch index `j` stored in a running light's register (first component of its first pair). -/
def wJ {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair l.reg).1).1

/-- The round counter `t` inside the epoch, stored in a running light's register. -/
def wK {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair l.reg).1).2

/-- A running light has no entry port: `(wEnc j t l).mem.entry = none`. -/
theorem wEnc_entry {D : ℕ} (j t : ℕ) (l : TMem 1 D) : (wEnc j t l).mem.entry = none :=
  rfl

/-- Encoding a light as a running light keeps its label. -/
theorem wEnc_label {D : ℕ} (j t : ℕ) (l : TMem 1 D) : (wEnc j t l).label = l.label :=
  rfl

/-- The epoch index read from the running light `wEnc j t l` is `j`. -/
theorem wJ_enc {D : ℕ} (j t : ℕ) (l : TMem 1 D) : wJ (wEnc j t l) = j := by
  simp only [wJ, wEnc, Nat.unpair_pair]

/-- The round counter read from the running light `wEnc j t l` is `t`. -/
theorem wK_enc {D : ℕ} (j t : ℕ) (l : TMem 1 D) : wK (wEnc j t l) = t := by
  simp only [wK, wEnc, Nat.unpair_pair]

/-- Decoding a running light gives back the simulated inner light: `wDec (wEnc j t l) = l`. -/
theorem wDec_wEnc {D : ℕ} (j t : ℕ) (l : TMem 1 D) : wDec (wEnc j t l) = l := by
  obtain ⟨⟨e, d⟩, lab, x⟩ := l
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp only [wDec, wEnc, Nat.unpair_pair, wPort_code]

/-- Decoding the co-located lights of an encoded configuration gives the co-located lights of the
inner configuration, for every agent `i`. -/
theorem wCo {n k D : ℕ} (pos : Fin k → Fin n) (lt : Fin k → TMem 1 D) (j t : ℕ)
    (i : Fin k) : (tCoLights pos (fun a => wEnc j t (lt a)) i).map wDec = tCoLights pos lt i := by
  simp [tCoLights, Multiset.map_map, wDec_wEnc]

/-- The states of `rule` after `t` rounds from the positions `start` and lights `light`. -/
def wStates {w : GraphAgentInstance} {k : ℕ} (rule : TRule 1)
    (start : Fin k → Fin w.n) (light : Fin k → TMem 1 w.D) :
    ℕ → (Fin k → Fin w.n) × (Fin k → TMem 1 w.D)
  | 0 => (start, light)
  | t + 1 =>
    let (pos, lt) := wStates rule start light t
    let step := fun i => rule w.D (w.G.degree (pos i)) (w.G.rev (pos i)) (lt i)
      (tCoLights pos lt i)
    (fun i => tStepTo w.G (pos i) (step i).2,
      fun i => { (step i).1 with label := (lt i).label })

/-- The run of `phase` from the homes `R.pos 0` with zero registers. -/
def wPhase {rule' : TRule 1} {w : GraphAgentInstance} {k : ℕ}
    (R : PhaseRun rule' w k) (phase : TRule 1) : PhaseRun phase w k where
  pos t := (wStates phase (R.pos 0) (fun i => phaseLight w.D 0 (some (R.lab i))) t).1
  lt t := (wStates phase (R.pos 0) (fun i => phaseLight w.D 0 (some (R.lab i))) t).2
  hstep := fun _ _ => ⟨rfl, rfl⟩
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

end

end MobilityMatters.Survey.SubgraphCountingAgents.EpochCode
