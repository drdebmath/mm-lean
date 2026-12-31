module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

@[expose] public section

/-!
# Bitwise leader election followed by a final forest flood

[Chand2026Triangle] §IV pp. 4–5 (bitwise election by repeated seeded floods, then one seeded
flood that grows the tree from the elected agent) and Theorem 2(1) p. 7, in the given local-light
model (`PhaseRun`, `TRule 1`).

**Construction** (`elRule flood B S` with `B = 2j+2` bits and segments of `S = F+1` rounds, where
`F = 6·2^j+2` is the flood duration of `GlobalFloodCert`).  The register of every agent holds
`⟨clock, prefix, simulated entry port, simulated register⟩` (`elEnc`); the clock is common.
There are `B+1` segments; segment `m` is one preparation round (stay home), then `F` rounds of the
flood rule on the decoded simulated light.

* Preparation of segment `m ≥ 1` appends one bit to the own prefix: `0` exactly when the flood of
  segment `m-1` left a nonzero register (some data), else `1` (`elNewPrefix`).
* Segment `m < B` seeds (register `1`) exactly the agents whose label is below `2^B` and whose next
  prefix `label / 2^(B-m-1)` equals twice the current prefix; segment `B` seeds exactly the agents
  whose label equals the own chosen prefix (`elSeed`).
* After the last segment one round strips the wrapper to `phaseLight D (epCode (dat i)) label`.

`len j = (2j+3)(6·2^j+3)+1`.  When `n ≤ 2^j` all labels are below `2^(2j+2)` and every agent keeps
the prefix `μ / 2^(B-m)` of the minimum label `μ` (induction on the number of bits, using the
trace clause when no agent is seeded and the coverage clause when the minimum is seeded); so the
last flood has the unique seed `μ`, and its data share the leader `μ` (trace clause).  On any
guess the data satisfy `EpInv` (supplied by `GlobalFloodCert`).  The register is a nested
`Nat.pair` of four numbers below `2^p`, `p = (CF+2)·D(j+log₂ n) + CF + 7`.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV (bounded seeded flood handoff) | `GlobalFloodCert` | DEFINED |
| [Chand2026Triangle] §IV and [20] (leader and tree) | `buildCert_of_globalFlood` | PROVED (CONDITIONAL: the hypothesis `GlobalFloodCert`, supplied by #2306) |
| bitwise election, simulation of the floods | `elRule`, `elSim`, `elStepSeg`, `elCore` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochElection

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

/-- A fixed-duration forest flood whose given size guess ensures coverage from any seed. -/
def GlobalFloodCert (rule : ℕ → TRule 1) (C : ℕ) : Prop :=
  ∀ (j : ℕ) (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun (rule j) w k)
    (seed : Fin k → Bool), 2 ≤ w.n → Function.Bijective (R.pos 0) →
    (∀ i, R.lt 0 i = phaseLight w.D (if seed i then 1 else 0) (some (R.lab i))) →
    (∀ t ≤ 6 * 2 ^ j + 2, ∀ i,
      Nat.size (R.lt t i).reg ≤ C * (w.D * (j + Nat.log2 w.n)) + C) ∧
    (∀ i, R.pos (6 * 2 ^ j + 2) i = R.pos 0 i) ∧
    ∃ dat : Fin k → EpData w.D, EpInv w (R.pos 0) R.lab dat ∧
      (∀ i, R.lt (6 * 2 ^ j + 2) i =
        phaseLight w.D (epCode (dat i)) (some (R.lab i))) ∧
      (∀ i, seed i = true → dat i = some (R.lab i, 0, none)) ∧
      (∀ i L d p, dat i = some (L, d, p) → ∃ a, seed a = true ∧ L = R.lab a) ∧
      (w.n ≤ 2 ^ j → (∃ a, seed a = true) → ∀ i, dat i ≠ none)

/-! ### Encoding of the wrapper register -/

/-- Code of an entry port: `0` for none, `q + 1` for the port `q`. -/
def elPortCode {D : ℕ} : Option (Fin D) → ℕ
  | none => 0
  | some q => q.val + 1

/-- Decoding of `elPortCode`. -/
def elPort (D c : ℕ) : Option (Fin D) :=
  if c = 0 then none else if h : c - 1 < D then some ⟨c - 1, h⟩ else none

/-- `elPort` inverts `elPortCode`: decoding the code of any entry port `p` (none or some port of `Fin D`) gives back `p`. -/
theorem elPort_decode {D : ℕ} (p : Option (Fin D)) : elPort D (elPortCode p) = p := by
  cases p <;> simp [elPort, elPortCode]

/-- The code of an entry port is at most `D`: `0` for none and `q + 1 ≤ D` for the port `q : Fin D`. -/
theorem elPortCode_le {D : ℕ} (p : Option (Fin D)) : elPortCode p ≤ D := by
  cases p with
  | none => exact Nat.zero_le _
  | some q => exact q.isLt

/-- The wrapper light: clock `t`, own prefix `P`, and the simulated light `l` (entry port and
register); the exposed label is the simulated one. -/
def elEnc {D : ℕ} (t P : ℕ) (l : TMem 1 D) : TMem 1 D :=
  phaseLight D (Nat.pair t (Nat.pair P (Nat.pair (elPortCode l.mem.entry) l.reg))) l.label

/-- The common clock of a wrapper light. -/
def elClock {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair l.reg).1

/-- The own prefix of a wrapper light. -/
def elPre {D : ℕ} (l : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair l.reg).2).1

/-- The simulated light of a wrapper light. -/
def elDec {D : ℕ} (l : TMem 1 D) : TMem 1 D :=
  ⟨⟨elPort D (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).1, 0⟩, l.label,
    (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).2⟩

/-- The clock read from the wrapper light `elEnc t P l` is `t`. -/
theorem elClock_enc {D t P : ℕ} (l : TMem 1 D) : elClock (elEnc t P l) = t := by
  simp only [elClock, elEnc, phaseLight, Nat.unpair_pair]

/-- The own prefix read from the wrapper light `elEnc t P l` is `P`. -/
theorem elPre_enc {D t P : ℕ} (l : TMem 1 D) : elPre (elEnc t P l) = P := by
  simp only [elPre, elEnc, phaseLight, Nat.unpair_pair]

/-- Decoding the wrapper light `elEnc t P l` returns the simulated light `l` (entry port, register and label). -/
theorem elDec_enc {D t P : ℕ} (l : TMem 1 D) : elDec (elEnc t P l) = l := by
  obtain ⟨⟨p, d⟩, lab, x⟩ := l
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp only [elDec, elEnc, phaseLight, Nat.unpair_pair, elPort_decode]

/-- The wrapper light `elEnc t P l` exposes the label of the simulated light `l` (by definition). -/
theorem elEnc_label {D t P : ℕ} (l : TMem 1 D) : (elEnc t P l).label = l.label := rfl

/-- The register of `phaseLight D r x` is `r` (by definition). -/
theorem elPL_reg {D r : ℕ} {x : Option ℕ} : (phaseLight D r x).reg = r := rfl

/-- The label of `phaseLight D r x` is `x` (by definition). -/
theorem elPL_label {D r : ℕ} {x : Option ℕ} : (phaseLight D r x).label = x := rfl

/-- The initial light is already a wrapper light: with clock `0`, prefix `0` and the simulated light `phaseLight D 0 x`, `elEnc` gives back `phaseLight D 0 x` (since `Nat.pair 0 0 = 0` and no entry port codes as `0`). -/
theorem elEnc_zero {D : ℕ} (x : Option ℕ) : elEnc 0 0 (phaseLight D 0 x) = phaseLight D 0 x := by
  simp [elEnc, phaseLight, elPortCode, Nat.pair]

/-- Decoding the co-located wrapper lights `elEnc t (P a) (lt a)` seen by agent `i` (any common clock `t` and any prefixes `P`) gives exactly the co-located simulated lights `tCoLights pos lt i`. -/
theorem elCoLights {n k D : ℕ} (pos : Fin k → Fin n) (lt : Fin k → TMem 1 D) (t : ℕ)
    (P : Fin k → ℕ) (i : Fin k) :
    (tCoLights pos (fun a => elEnc t (P a) (lt a)) i).map elDec = tCoLights pos lt i := by
  simp [tCoLights, Multiset.map_map, elDec_enc]

/-! ### The rule -/

/-- The prefix after the preparation of segment `m`: unchanged at `m = 0`, else one more bit,
`0` exactly when the last flood left a nonzero register. -/
def elNewPrefix (m P r : ℕ) : ℕ := if m = 0 then P else 2 * P + (if r = 0 then 1 else 0)

/-- The seed of segment `m`: a label below `2^B` whose next prefix is twice the current prefix
(`m < B`), or the label equal to the chosen prefix (`m = B`). -/
def elSeed (B m P a : ℕ) : Bool :=
  if m < B then decide (a < 2 ^ B ∧ a / 2 ^ (B - m - 1) = 2 * P) else decide (a = P)

/-- **The election rule**: `B + 1` segments of `S` rounds (one preparation round, then the flood
rule on the decoded simulated light), then one round that strips the wrapper. -/
def elRule (fl : TRule 1) (B S : ℕ) : TRule 1 := fun D deg rev l co =>
  if elClock l < (B + 1) * S then
    if elClock l % S = 0 then
      (elEnc (elClock l + 1) (elNewPrefix (elClock l / S) (elPre l) (elDec l).reg)
        (phaseLight D (if elSeed B (elClock l / S)
            (elNewPrefix (elClock l / S) (elPre l) (elDec l).reg) (l.label.getD 0) then 1 else 0)
          l.label), .stay)
    else
      (elEnc (elClock l + 1) (elPre l) (fl D deg rev (elDec l) (co.map elDec)).1,
        (fl D deg rev (elDec l) (co.map elDec)).2)
  else if elClock l = (B + 1) * S then (phaseLight D (elDec l).reg l.label, .stay)
  else (l, .stay)

/-- Preparation round of segment `m` (for `0 < S` and `m < B + 1`): from the wrapper light at clock `m * S` with prefix `P` and simulated light `phaseLight D r (some a)`, the election rule stays home, advances the clock to `m * S + 1`, sets the prefix to `elNewPrefix m P r`, and resets the simulated register to `1` if `a` is a seed of segment `m` for that new prefix (`elSeed`), else `0`. -/
theorem elRule_prep {fl : TRule 1} {B S m D deg P r a : ℕ} {rev : Fin D → Fin D}
    {co : Multiset (TMem 1 D)} (hS : 0 < S) (hm : m < B + 1) :
    elRule fl B S D deg rev (elEnc (m * S) P (phaseLight D r (some a))) co =
      (elEnc (m * S + 1) (elNewPrefix m P r)
        (phaseLight D (if elSeed B m (elNewPrefix m P r) a then 1 else 0) (some a)), .stay) := by
  have h1 : m * S < (B + 1) * S := Nat.mul_lt_mul_of_pos_right hm hS
  have h2 : m * S % S = 0 := Nat.mul_mod_left m S
  have h3 : m * S / S = m := Nat.mul_div_cancel m hS
  simp only [elRule, elClock_enc, elPre_enc, elDec_enc, elEnc_label, elPL_reg, elPL_label,
    Option.getD_some, h1, h2, h3, ↓reduceIte]

/-- Flood round: at a clock `t < (B + 1) * S` that is not a multiple of `S`, the election rule applies the flood rule `fl` to the simulated light `l` and the decoded co-located lights, advances the clock to `t + 1`, keeps the prefix `P`, and makes the move of `fl`. -/
theorem elRule_flood {fl : TRule 1} {B S t D deg P : ℕ} {rev : Fin D → Fin D} {l : TMem 1 D}
    {co : Multiset (TMem 1 D)} (ht : t < (B + 1) * S) (hs : t % S ≠ 0) :
    elRule fl B S D deg rev (elEnc t P l) co =
      (elEnc (t + 1) P (fl D deg rev l (co.map elDec)).1, (fl D deg rev l (co.map elDec)).2) := by
  simp only [elRule, elClock_enc, elPre_enc, elDec_enc, ht, hs, ↓reduceIte]

/-- Final round: at clock `(B + 1) * S` the election rule strips the wrapper, leaving `phaseLight D l.reg l.label` from the simulated light `l`, and stays home. -/
theorem elRule_fin {fl : TRule 1} {B S D deg P : ℕ} {rev : Fin D → Fin D} {l : TMem 1 D}
    {co : Multiset (TMem 1 D)} :
    elRule fl B S D deg rev (elEnc ((B + 1) * S) P l) co = (phaseLight D l.reg l.label, .stay) := by
  simp only [elRule, elClock_enc, elDec_enc, elEnc_label, lt_self_iff_false, ↓reduceIte]

/-! ### Replaying a flood -/

/-- The states of a phase rule run from the given positions and lights. -/
def elStates {w : GraphAgentInstance} {k : ℕ} (phase : TRule 1)
    (home : Fin k → Fin w.n) (light : Fin k → TMem 1 w.D) :
    ℕ → (Fin k → Fin w.n) × (Fin k → TMem 1 w.D)
  | 0 => (home, light)
  | t + 1 =>
    let (pos, lt) := elStates phase home light t
    let next := fun i => phase w.D (w.G.degree (pos i)) (w.G.rev (pos i)) (lt i)
      (tCoLights pos lt i)
    (fun i => tStepTo w.G (pos i) (next i).2,
      fun i => { (next i).1 with label := (lt i).label })

/-- A fresh run of the phase rule from the homes of `R` with the registers `regs`. -/
def elRun {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1}
    (R : PhaseRun rule w k) (phase : TRule 1) (regs : Fin k → ℕ) : PhaseRun phase w k where
  pos t := (elStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).1
  lt t := (elStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).2
  hstep := fun _ _ => ⟨rfl, rfl⟩
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

/-- The prefix used at the preparation of segment `m`, from the segment state `s`. -/
def elQ {k : ℕ} (m : ℕ) (s : Fin k → ℕ × ℕ) (i : Fin k) : ℕ := elNewPrefix m (s i).1 (s i).2

/-- The seeds of segment `m`. -/
def elSeedOf {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1} (R : PhaseRun rule w k)
    (B m : ℕ) (s : Fin k → ℕ × ℕ) (a : Fin k) : Bool :=
  elSeed B m (elQ m s a) (R.lab a)

/-- The flood of segment `m`. -/
def elFlood {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1} (R : PhaseRun rule w k)
    (fl : TRule 1) (B m : ℕ) (s : Fin k → ℕ × ℕ) : PhaseRun fl w k :=
  elRun R fl (fun a => if elSeedOf R B m s a then 1 else 0)

/-- The state (own prefix, simulated register) at the start of segment `m`. -/
def elSeg {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1} (R : PhaseRun rule w k)
    (fl : TRule 1) (B F : ℕ) : ℕ → Fin k → ℕ × ℕ
  | 0 => fun _ => (0, 0)
  | m + 1 => fun i =>
    (elQ m (elSeg R fl B F m) i, ((elFlood R fl B m (elSeg R fl B F m)).lt F i).reg)

/-- At the start of segment `0` every agent has prefix `0` and simulated register `0`. -/
theorem elSeg_zero {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1} (R : PhaseRun rule w k)
    (fl : TRule 1) (B F : ℕ) (i : Fin k) : elSeg R fl B F 0 i = (0, 0) := rfl

/-- The prefix at the start of segment `m + 1` is the prefix `elQ m` chosen at the preparation of segment `m`. -/
theorem elSeg_succ_fst {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1} (R : PhaseRun rule w k)
    (fl : TRule 1) (B F m : ℕ) (i : Fin k) :
    (elSeg R fl B F (m + 1) i).1 = elQ m (elSeg R fl B F m) i := rfl

/-- The simulated register at the start of segment `m + 1` is the register left after `F` rounds of the flood of segment `m`. -/
theorem elSeg_succ_snd {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1} (R : PhaseRun rule w k)
    (fl : TRule 1) (B F m : ℕ) (i : Fin k) :
    (elSeg R fl B F (m + 1) i).2 = ((elFlood R fl B m (elSeg R fl B F m)).lt F i).reg := rfl

/-- At segment `0` the preparation keeps the prefix: `elQ 0 s i` is the prefix component of `s i`. -/
theorem elQ_zero {k : ℕ} (s : Fin k → ℕ × ℕ) (i : Fin k) : elQ 0 s i = (s i).1 := by
  simp [elQ, elNewPrefix]

/-- At segment `m + 1` the preparation appends one bit: `elQ (m + 1) s i` is twice the prefix of `s i`, plus `1` exactly when its register is `0`. -/
theorem elQ_succ {k : ℕ} (m : ℕ) (s : Fin k → ℕ × ℕ) (i : Fin k) :
    elQ (m + 1) s i = 2 * (s i).1 + (if (s i).2 = 0 then 1 else 0) := by
  simp [elQ, elNewPrefix]

/-- The flood of a segment carries the labels of the run `R`. -/
theorem elFlood_lab {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1} (R : PhaseRun rule w k)
    (fl : TRule 1) (B m : ℕ) (s : Fin k → ℕ × ℕ) : (elFlood R fl B m s).lab = R.lab := rfl

/-- The flood of a segment starts from the initial positions (homes) of the run `R`. -/
theorem elFlood_pos0 {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1} (R : PhaseRun rule w k)
    (fl : TRule 1) (B m : ℕ) (s : Fin k → ℕ × ℕ) : (elFlood R fl B m s).pos 0 = R.pos 0 := rfl

/-- Along the segment states of the election, the prefix chosen at segment `m` has at most `m` bits: `elQ m (elSeg R fl B F m) i < 2 ^ m` for every agent `i` (induction on `m`). -/
theorem elQ_lt {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1} (R : PhaseRun rule w k)
    (fl : TRule 1) (B F : ℕ) : ∀ m i, elQ m (elSeg R fl B F m) i < 2 ^ m
  | 0, i => by rw [elQ_zero, elSeg_zero]; exact Nat.one_pos
  | m + 1, i => by
    have h := elQ_lt R fl B F m i
    rw [elQ_succ, elSeg_succ_fst, pow_succ]
    split_ifs <;> omega

/-- Replay of flood rounds inside one segment. -/
theorem elSim {fl : TRule 1} {B S : ℕ} {w : GraphAgentInstance} {k : ℕ}
    (R : PhaseRun (elRule fl B S) w k) (X : PhaseRun fl w k) (a m : ℕ) (P : Fin k → ℕ)
    (hp : R.pos a = X.pos 0) (hl : R.lt a = fun i => elEnc a (P i) (X.lt 0 i))
    (hr : ∀ u < m, a + u < (B + 1) * S ∧ (a + u) % S ≠ 0) (u : ℕ) (hu : u ≤ m) :
    R.pos (a + u) = X.pos u ∧ R.lt (a + u) = fun i => elEnc (a + u) (P i) (X.lt u i) := by
  induction u with
  | zero => exact ⟨hp, hl⟩
  | succ t ih =>
    obtain ⟨hpos, hlight⟩ := ih (by omega)
    obtain ⟨hstop, hmod⟩ := hr t (by omega)
    have hsame (i : Fin k) :
        elRule fl B S w.D (w.G.degree (R.pos (a + t) i))
          (w.G.rev (R.pos (a + t) i)) (R.lt (a + t) i)
          (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        (elEnc (a + t + 1) (P i) (fl w.D (w.G.degree (X.pos t i)) (w.G.rev (X.pos t i))
            (X.lt t i) (tCoLights (X.pos t) (X.lt t) i)).1,
          (fl w.D (w.G.degree (X.pos t i)) (w.G.rev (X.pos t i))
            (X.lt t i) (tCoLights (X.pos t) (X.lt t) i)).2) := by
      simp only [hpos, hlight, elRule_flood hstop hmod, elCoLights]
    constructor
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).1, hsame i, hpos]
      exact (X.hstep t i).1.symm
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).2, hsame i, hlight, (X.hstep t i).2]
      rfl

/-- One segment: the preparation round, then the flood of the segment. -/
theorem elStepSeg {fl : TRule 1} {B F : ℕ} {w : GraphAgentInstance} {k : ℕ}
    (R : PhaseRun (elRule fl B (F + 1)) w k) (m : ℕ) (hm : m < B + 1)
    (hp : R.pos (m * (F + 1)) = R.pos 0)
    (hl : R.lt (m * (F + 1)) = fun i => elEnc (m * (F + 1)) (elSeg R fl B F m i).1
      (phaseLight w.D (elSeg R fl B F m i).2 (some (R.lab i))))
    (u : ℕ) (hu : u ≤ F) :
    R.pos (m * (F + 1) + 1 + u) = (elFlood R fl B m (elSeg R fl B F m)).pos u ∧
    R.lt (m * (F + 1) + 1 + u) = fun i => elEnc (m * (F + 1) + 1 + u)
      (elQ m (elSeg R fl B F m) i) ((elFlood R fl B m (elSeg R fl B F m)).lt u i) := by
  have hS : 0 < F + 1 := Nat.succ_pos F
  have hsame (i : Fin k) :
      elRule fl B (F + 1) w.D (w.G.degree (R.pos (m * (F + 1)) i))
        (w.G.rev (R.pos (m * (F + 1)) i)) (R.lt (m * (F + 1)) i)
        (tCoLights (R.pos (m * (F + 1))) (R.lt (m * (F + 1))) i) =
      (elEnc (m * (F + 1) + 1) (elQ m (elSeg R fl B F m) i)
        ((elFlood R fl B m (elSeg R fl B F m)).lt 0 i), .stay) := by
    rw [hl]
    exact elRule_prep hS hm
  have h1p : R.pos (m * (F + 1) + 1) = (elFlood R fl B m (elSeg R fl B F m)).pos 0 := by
    funext i
    rw [(R.hstep _ i).1, hsame i]
    exact congrFun hp i
  have h1l : R.lt (m * (F + 1) + 1) = fun i => elEnc (m * (F + 1) + 1)
      (elQ m (elSeg R fl B F m) i) ((elFlood R fl B m (elSeg R fl B F m)).lt 0 i) := by
    funext i
    rw [(R.hstep _ i).2, hsame i, hl]
    rfl
  refine elSim R _ (m * (F + 1) + 1) F _ h1p h1l (fun v hv => ?_) u hu
  have h2 : (m + 1) * (F + 1) = m * (F + 1) + (F + 1) := by ring
  have h3 : (m + 1) * (F + 1) ≤ (B + 1) * (F + 1) := Nat.mul_le_mul_right _ hm
  refine ⟨by omega, ?_⟩
  rw [show m * (F + 1) + 1 + v = (1 + v) + m * (F + 1) by ring, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-! ### Arithmetic -/

theorem elLen_lt (j : ℕ) : (2 * j + 2 + 1) * (6 * 2 ^ j + 2 + 1) + 1 < 2 ^ (2 * j + 7) := by
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  have hx : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hp : 2 ^ (2 * j + 7) = 128 * (2 ^ j * 2 ^ j) := by ring
  rw [hp]
  have h1 : 2 * j + 2 + 1 ≤ 2 * 2 ^ j + 1 := by omega
  have h2 : (2 * j + 2 + 1) * (6 * 2 ^ j + 2 + 1) ≤ (2 * 2 ^ j + 1) * (6 * 2 ^ j + 2 + 1) :=
    Nat.mul_le_mul_right _ h1
  nlinarith

/-- The election length `(2j+3)(6·2^j+3)+1` is at most `(8·CF+64)·(2^j·j^2) + (8·CF+64)`, for every `CF` and `j` (the length bound required by `BuildCert`). -/
theorem elLen_le (CF j : ℕ) :
    (2 * j + 2 + 1) * (6 * 2 ^ j + 2 + 1) + 1 ≤ (8 * CF + 64) * (2 ^ j * j ^ 2) + (8 * CF + 64) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num
  · have hx : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hj2 : j ≤ j ^ 2 := by nlinarith
    have hj1 : 1 ≤ j ^ 2 := by nlinarith
    have h1 : 2 * j + 2 + 1 ≤ 5 * j ^ 2 := by omega
    have h2 : 6 * 2 ^ j + 2 + 1 ≤ 9 * 2 ^ j := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : 5 * j ^ 2 * (9 * 2 ^ j) = 45 * (2 ^ j * j ^ 2) := by ring
    have h5 : 45 * (2 ^ j * j ^ 2) ≤ (8 * CF + 64) * (2 ^ j * j ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Register size of a wrapper light: if `1 ≤ D`, `1 ≤ L`, the clock `t < 2^(2j+7)`, the prefix `P < 2^(2j+2)` and the simulated register has at most `CF·(D·(j+L)) + CF` bits, then the register of `elEnc t P l` has at most `(8·CF+64)·(D·(j+L)) + (8·CF+64)` bits (all four nested `Nat.pair` components lie below `2^p` with `p = (CF+2)·D·(j+L) + CF + 7`). -/
theorem elEnc_size {CF D j L t P : ℕ} {l : TMem 1 D} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (ht : t < 2 ^ (2 * j + 7)) (hP : P < 2 ^ (2 * j + 2))
    (hx : Nat.size l.reg ≤ CF * (D * (j + L)) + CF) :
    Nat.size (elEnc t P l).reg ≤ (8 * CF + 64) * (D * (j + L)) + (8 * CF + 64) := by
  let X := D * (j + L)
  let p := (CF + 2) * X + CF + 7
  have hDX : D ≤ X := by
    simpa [X] using Nat.mul_le_mul_left D (show 1 ≤ j + L by omega)
  have hjX : j ≤ X := by
    simpa [X] using Nat.mul_le_mul hD (show j ≤ j + L by omega)
  have h2X : 2 * X ≤ (CF + 2) * X := Nat.mul_le_mul_right X (by omega)
  have hCX : CF * X ≤ (CF + 2) * X := Nat.mul_le_mul_right X (by omega)
  have pow_mono (s : ℕ) (hs : s ≤ p) : 2 ^ s ≤ (2 : ℕ) ^ p :=
    Nat.pow_le_pow_right (by decide) hs
  have ht' : t < 2 ^ p := ht.trans_le (pow_mono _ (by dsimp [p]; omega))
  have hP' : P < 2 ^ p := hP.trans_le (pow_mono _ (by dsimp [p]; omega))
  have he : elPortCode l.mem.entry < 2 ^ p :=
    (elPortCode_le _).trans_lt (Nat.lt_two_pow_self.trans_le (pow_mono D (by dsimp [p]; omega)))
  have hr : l.reg < 2 ^ p :=
    Nat.size_le.mp (hx.trans (by change CF * X + CF ≤ p; dsimp [p]; omega))
  have h1 : Nat.pair (elPortCode l.mem.entry) l.reg < 2 ^ (2 * p) := pair_lt_two_pow he hr
  have h2 : Nat.pair P (Nat.pair (elPortCode l.mem.entry) l.reg) < 2 ^ (2 * (2 * p)) :=
    pair_lt_two_pow (hP'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) h1
  have h3 : Nat.pair t (Nat.pair P (Nat.pair (elPortCode l.mem.entry) l.reg)) <
      2 ^ (2 * (2 * (2 * p))) :=
    pair_lt_two_pow (ht'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) h2
  have hs : Nat.size (elEnc t P l).reg ≤ 2 * (2 * (2 * p)) := Nat.size_le.mpr h3
  have h8 : 8 * ((CF + 2) * X) ≤ (8 * CF + 64) * X := by
    calc 8 * ((CF + 2) * X) = (8 * CF + 16) * X := by ring
      _ ≤ (8 * CF + 64) * X := Nat.mul_le_mul_right _ (by omega)
  change Nat.size (elEnc t P l).reg ≤ (8 * CF + 64) * X + (8 * CF + 64)
  dsimp [p] at hs
  omega

/-- The code of epoch data is `0` exactly when the data are `none`. -/
theorem elEpCode_eq_zero {D : ℕ} {x : EpData D} : epCode x = 0 ↔ x = none := by
  rcases x with _ | ⟨L, d, p⟩
  · simp [epCode]
  · simp [epCode]

/-! ### The core argument -/

theorem elCore {fl : TRule 1} {CF j B F : ℕ} (hB : B = 2 * j + 2) (hF : F = 6 * 2 ^ j + 2)
    {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (elRule fl B (F + 1)) w k) (hn : 2 ≤ w.n)
    (hzero : ∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i)))
    (hfl : ∀ (m : ℕ) (s : Fin k → ℕ × ℕ),
      (∀ t ≤ F, ∀ i, Nat.size ((elFlood R fl B m s).lt t i).reg ≤
        CF * (w.D * (j + Nat.log2 w.n)) + CF) ∧
      (∀ i, (elFlood R fl B m s).pos F i = (elFlood R fl B m s).pos 0 i) ∧
      ∃ dat : Fin k → EpData w.D,
        EpInv w ((elFlood R fl B m s).pos 0) (elFlood R fl B m s).lab dat ∧
        (∀ i, (elFlood R fl B m s).lt F i =
          phaseLight w.D (epCode (dat i)) (some ((elFlood R fl B m s).lab i))) ∧
        (∀ i, elSeedOf R B m s i = true → dat i = some ((elFlood R fl B m s).lab i, 0, none)) ∧
        (∀ i L d p, dat i = some (L, d, p) →
          ∃ a, elSeedOf R B m s a = true ∧ L = (elFlood R fl B m s).lab a) ∧
        (w.n ≤ 2 ^ j → (∃ a, elSeedOf R B m s a = true) → ∀ i, dat i ≠ none)) :
    (∀ t ≤ (B + 1) * (F + 1) + 1, ∀ i, Nat.size (R.lt t i).reg ≤
      (8 * CF + 64) * (w.D * (j + Nat.log2 w.n)) + (8 * CF + 64)) ∧
    (∀ i, R.pos ((B + 1) * (F + 1) + 1) i = R.pos 0 i) ∧
    ∃ dat : Fin k → EpData w.D, EpInv w (R.pos 0) R.lab dat ∧
      (∀ i, R.lt ((B + 1) * (F + 1) + 1) i = phaseLight w.D (epCode (dat i)) (some (R.lab i))) ∧
      (w.n ≤ 2 ^ j → ∃ L, ∀ i, ∃ d p, dat i = some (L, d, p)) := by
  simp only [elFlood_lab, elFlood_pos0] at hfl
  have hS : 0 < F + 1 := Nat.succ_pos F
  -- the segment boundaries
  have hSeg : ∀ m ≤ B + 1, R.pos (m * (F + 1)) = R.pos 0 ∧
      R.lt (m * (F + 1)) = fun i => elEnc (m * (F + 1)) (elSeg R fl B F m i).1
        (phaseLight w.D (elSeg R fl B F m i).2 (some (R.lab i))) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by rw [Nat.zero_mul], ?_⟩
      funext i
      rw [Nat.zero_mul, hzero i, elSeg_zero]
      exact (elEnc_zero _).symm
    | succ m ih =>
      obtain ⟨hp, hl⟩ := ih (by omega)
      obtain ⟨hp2, hl2⟩ := elStepSeg R m (by omega) hp hl F le_rfl
      obtain ⟨-, hhome, dat, -, hfin, -⟩ := hfl m (elSeg R fl B F m)
      have he : (m + 1) * (F + 1) = m * (F + 1) + 1 + F := by ring
      rw [he]
      refine ⟨hp2.trans (funext hhome), ?_⟩
      rw [hl2]
      funext i
      simp only [elSeg_succ_fst, elSeg_succ_snd, hfin i, elPL_reg]
  have hD := degreeBound_pos_of_connected w R.hconn hn
  have hL : 1 ≤ Nat.log2 w.n := by
    have hlt : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
    by_contra h
    have hz : Nat.log2 w.n = 0 := by omega
    simp [hz] at hlt
    omega
  -- the final flood and the strip round
  obtain ⟨hbitsB, -, dat, hinv, hfinB, -, htraceB, hcoverB⟩ := hfl B (elSeg R fl B F B)
  obtain ⟨hpE, hlE⟩ := hSeg (B + 1) le_rfl
  have hstrip (i : Fin k) : R.pos ((B + 1) * (F + 1) + 1) i = R.pos 0 i ∧
      R.lt ((B + 1) * (F + 1) + 1) i = phaseLight w.D (epCode (dat i)) (some (R.lab i)) := by
    have hr : elRule fl B (F + 1) w.D (w.G.degree (R.pos ((B + 1) * (F + 1)) i))
        (w.G.rev (R.pos ((B + 1) * (F + 1)) i)) (R.lt ((B + 1) * (F + 1)) i)
        (tCoLights (R.pos ((B + 1) * (F + 1))) (R.lt ((B + 1) * (F + 1))) i) =
        (phaseLight w.D (epCode (dat i)) (some (R.lab i)), .stay) := by
      rw [hlE]
      simp only [elRule_fin, elPL_reg, elPL_label, elSeg_succ_snd, hfinB i]
    constructor
    · rw [(R.hstep _ i).1, hr, hpE]
      rfl
    · rw [(R.hstep _ i).2, hr, hlE]
      rfl
  have hRaise : CF * (w.D * (j + Nat.log2 w.n)) + CF ≤
      (8 * CF + 64) * (w.D * (j + Nat.log2 w.n)) + (8 * CF + 64) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have hlen : (B + 1) * (F + 1) + 1 < 2 ^ (2 * j + 7) := by
    rw [hB, hF]; exact elLen_lt j
  refine ⟨?_, fun i => (hstrip i).1, dat, hinv, fun i => (hstrip i).2, ?_⟩
  · -- register bound
    intro t ht i
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rw [hzero i, elPL_reg, Nat.size_zero]
      exact Nat.zero_le _
    by_cases hlast : t = (B + 1) * (F + 1) + 1
    · subst hlast
      rw [(hstrip i).2, elPL_reg]
      have hb := hbitsB F le_rfl i
      rw [hfinB i, elPL_reg] at hb
      exact hb.trans hRaise
    · have hm : (t - 1) / (F + 1) < B + 1 := (Nat.div_lt_iff_lt_mul hS).2 (by omega)
      have hu : (t - 1) % (F + 1) < F + 1 := Nat.mod_lt _ hS
      have he := Nat.div_add_mod' (t - 1) (F + 1)
      obtain ⟨hp0, hl0⟩ := hSeg ((t - 1) / (F + 1)) hm.le
      have hstep := (elStepSeg R _ hm hp0 hl0 ((t - 1) % (F + 1)) (by omega)).2
      rw [show (t - 1) / (F + 1) * (F + 1) + 1 + (t - 1) % (F + 1) = t by omega] at hstep
      rw [hstep]
      have hQ : elQ ((t - 1) / (F + 1)) (elSeg R fl B F ((t - 1) / (F + 1))) i < 2 ^ (2 * j + 2) :=
        (elQ_lt R fl B F _ i).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact elEnc_size hD hL (by omega) hQ ((hfl _ _).1 _ (by omega) i)
  · -- one common leader on a good guess
    intro hgood
    have hlabB : ∀ a, R.lab a < 2 ^ B := by
      intro a
      have h1 := R.hlabk a
      have hk : k ≤ 2 ^ j := by rw [R.hkn]; exact hgood
      have hk2 : k ^ 2 ≤ 2 ^ j * 2 ^ j := by rw [sq]; exact Nat.mul_le_mul hk hk
      have hx : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hpow : 2 ^ B = 4 * (2 ^ j * 2 ^ j) := by rw [hB]; ring
      have hjj : 2 ^ j ≤ 2 ^ j * 2 ^ j := by nlinarith
      rw [hpow]
      omega
    have : Nonempty (Fin k) := ⟨⟨0, by rw [R.hkn]; omega⟩⟩
    obtain ⟨a0, -, hmin⟩ := Finset.exists_min_image Finset.univ R.lab Finset.univ_nonempty
    have hPre : ∀ m ≤ B, ∀ i, elQ m (elSeg R fl B F m) i = R.lab a0 / 2 ^ (B - m) := by
      intro m hm
      induction m with
      | zero =>
        intro i
        rw [elQ_zero, elSeg_zero, Nat.sub_zero, Nat.div_eq_of_lt (hlabB a0)]
      | succ m ih =>
        intro i
        have hP := ih (by omega)
        obtain ⟨-, -, dat', -, hfin', -, htrace', hcover'⟩ := hfl m (elSeg R fl B F m)
        have hmB : m < B := by omega
        have hdiv : R.lab a0 / 2 ^ (B - m) = R.lab a0 / 2 ^ (B - m - 1) / 2 := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ, show B - m - 1 + 1 = B - m by omega]
        have hseed : ∀ a, elSeedOf R B m (elSeg R fl B F m) a = true ↔
            (R.lab a < 2 ^ B ∧
              R.lab a / 2 ^ (B - m - 1) = 2 * (R.lab a0 / 2 ^ (B - m - 1) / 2)) := by
          intro a
          simp only [elSeedOf, elSeed, hmB, ↓reduceIte, hP a, hdiv, decide_eq_true_eq]
        have hq := Nat.div_add_mod (R.lab a0 / 2 ^ (B - m - 1)) 2
        rw [elQ_succ, elSeg_succ_fst, hP i, elSeg_succ_snd, hfin' i, elPL_reg, hdiv,
          show B - (m + 1) = B - m - 1 by omega]
        rcases Nat.mod_two_eq_zero_or_one (R.lab a0 / 2 ^ (B - m - 1)) with h0 | h1
        · have hs0 : elSeedOf R B m (elSeg R fl B F m) a0 = true :=
            (hseed a0).2 ⟨hlabB a0, by omega⟩
          have hne : epCode (dat' i) ≠ 0 :=
            fun h => hcover' hgood ⟨a0, hs0⟩ i (elEpCode_eq_zero.1 h)
          simp only [hne, ↓reduceIte]
          omega
        · have hnone : dat' i = none := by
            rcases hdi : dat' i with _ | ⟨L, d, p⟩
            · rfl
            · exfalso
              obtain ⟨a, ha, -⟩ := htrace' i L d p hdi
              obtain ⟨-, ha2⟩ := (hseed a).1 ha
              have hle : R.lab a0 / 2 ^ (B - m - 1) ≤ R.lab a / 2 ^ (B - m - 1) :=
                Nat.div_le_div_right (hmin a (Finset.mem_univ a))
              omega
          rw [hnone]
          simp only [epCode, ↓reduceIte]
          omega
    have hseed : ∀ a, elSeedOf R B B (elSeg R fl B F B) a = true ↔ R.lab a = R.lab a0 := by
      intro a
      simp only [elSeedOf, elSeed, lt_self_iff_false, ↓reduceIte, hPre B le_rfl a, Nat.sub_self,
        pow_zero, Nat.div_one, decide_eq_true_eq]
    refine ⟨R.lab a0, fun i => ?_⟩
    rcases hdi : dat i with _ | ⟨L, d, p⟩
    · exact absurd hdi (hcoverB hgood ⟨a0, (hseed a0).2 rfl⟩ i)
    · obtain ⟨a, ha, hLa⟩ := htraceB i L d p hdi
      exact ⟨d, p, by rw [hLa, (hseed a).1 ha]⟩

/-- [Chand2026Triangle] §IV: from a forest flood family `flood` satisfying `GlobalFloodCert flood CF`, the election rule `elRule (flood j) (2j+2) (6·2^j+3)` with length `(2j+3)(6·2^j+3)+1` and constant `8·CF+64` satisfies `BuildCert` (data satisfying `EpInv` on every guess, agents back home, bounded registers, and one common leader when `n ≤ 2^j`). Conditional on the hypothesis `GlobalFloodCert`. -/
theorem buildCert_of_globalFlood {flood : ℕ → TRule 1} {CF : ℕ}
    (hf : GlobalFloodCert flood CF) :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ) (C : ℕ), BuildCert rule len C := by
  refine ⟨fun j => elRule (flood j) (2 * j + 2) (6 * 2 ^ j + 2 + 1),
    fun j => (2 * j + 2 + 1) * (6 * 2 ^ j + 2 + 1) + 1, 8 * CF + 64, fun j => elLen_le CF j, ?_⟩
  intro j w k R hn hbij hzero
  exact elCore rfl rfl R hn hzero (fun m s =>
    hf j w k (elFlood R (flood j) (2 * j + 2) m s) (elSeedOf R (2 * j + 2) m s) hn hbij
      (fun _ => rfl))

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochElection
