module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeEpochs

@[expose] public section

/-!
# one guess epoch in two phases: build, then verify (hub task #2219 split)

[Chand2026Triangle] §IV and its cited [20]: the epoch of `TriangleTreeEpochs.EpochCert` for the
size guess `N = 2 ^ j` is run as two fixed-length phases.

* **Build** (`BuildCert`): from zero registers at dispersed homes, elect a leader and grow a
  tree; every agent ends at home with the data `EpData` (leader label, depth, parent port) or
  nothing, written as `phaseLight D (epCode d) label`.  The data always satisfy the structural
  invariant `EpInv` (a parent is a real neighbour with the same leader and depth one less; depth
  `0` exactly at the agent whose own label is the leader).  Once `n ≤ 2 ^ j` every agent has
  data with one common leader.
* **Verify** (`VerifyCert`): from such data, check every node against all its neighbours,
  count children, convergecast (flag, size) to each root with a deadline, and broadcast the root's
  decision; the verdict is common (all `none`, or a `SpanTree` with the parent ports and child
  counts), and never `none` when the data are one common tree and `n ≤ 2 ^ j`.  Soundness: a
  root says ok only when its tree is closed under adjacency, hence the whole connected graph.
* `epochCert_of_parts` composes the two phases (the build's final light is the verify's start
  light) into an `EpochCert`.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV, [20] (build data) | `EpData`, `epCode`, `EpInv` | DEFINED |
| [Chand2026Triangle] §IV, [20] (build phase contract) | `BuildCert` | DEFINED |
| [Chand2026Triangle] §IV (verify phase contract) | `VerifyCert` | DEFINED |
| sequential composition of the two phases | `epochCert_of_parts` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeEpochs

/-- The data an agent holds after the build phase: `none`, or its leader label, its depth and
its parent port (`none` at a root). -/
abbrev EpData (D : ℕ) : Type := Option (ℕ × ℕ × Option (Fin D))

/-- The register code of the build data: `0` for `none`, else
`Nat.pair L (Nat.pair d (0 or q + 1)) + 1`. -/
def epCode {D : ℕ} : EpData D → ℕ
  | none => 0
  | some (L, d, p) =>
    Nat.pair L (Nat.pair d (match p with
      | none => 0
      | some q => q.val + 1)) + 1

/-- The structural invariant of the build data on the homes `home` with labels `lab`: depth `0`
exactly at the roots, a root's leader is its own label, and a parent port is a real port to an
agent with data of the same leader and depth one less. -/
def EpInv (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n) (lab : Fin k → ℕ)
    (dat : Fin k → EpData w.D) : Prop :=
  ∀ i L d p, dat i = some (L, d, p) →
    (p = none ↔ d = 0) ∧ (d = 0 → L = lab i) ∧
    ∀ q, p = some q → q.val < w.G.degree (home i) ∧
      ∃ i', home i' = w.G.nbr (home i) q ∧ ∃ p', dat i' = some (L, d - 1, p')

/-- **The build phase** for the guess `N = 2 ^ j`: exactly `len j` rounds (a function of `j`
only) from zero registers at dispersed homes; every agent home at the end with the light
`phaseLight D (epCode (dat i)) label`, where the data `dat` satisfy `EpInv`; one common leader
for all agents once `n ≤ 2 ^ j`; registers within `C·(D·(j + log₂ n)) + C` bits. -/
def BuildCert (rule : ℕ → TRule 1) (len : ℕ → ℕ) (C : ℕ) : Prop :=
  (∀ j, len j ≤ C * (2 ^ j * j ^ 2) + C) ∧
  ∀ (j : ℕ) (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun (rule j) w k), 2 ≤ w.n →
    Function.Bijective (R.pos 0) →
    (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
    (∀ t ≤ len j, ∀ i, Nat.size (R.lt t i).reg ≤ C * (w.D * (j + Nat.log2 w.n)) + C) ∧
    (∀ i, R.pos (len j) i = R.pos 0 i) ∧
    ∃ dat : Fin k → EpData w.D, EpInv w (R.pos 0) R.lab dat ∧
      (∀ i, R.lt (len j) i = phaseLight w.D (epCode (dat i)) (some (R.lab i))) ∧
      (w.n ≤ 2 ^ j → ∃ L, ∀ i, ∃ d p, dat i = some (L, d, p))

/-- **The verify phase** for the guess `N = 2 ^ j`: exactly `len j` rounds from the build data
(any data satisfying `EpInv`) at dispersed homes; every agent home at the end; a common verdict
(all `none`, or a rooted spanning tree on the homes with every verdict its parent port and child
count); never `none` when all agents share one leader and `n ≤ 2 ^ j`; registers within
`C·(D·(j + log₂ n)) + C` bits. -/
def VerifyCert (rule : ℕ → TRule 1) (len : ℕ → ℕ)
    (out : ∀ D, TMem 1 D → Option (Option (Fin D) × ℕ)) (C : ℕ) : Prop :=
  (∀ j, len j ≤ C * (2 ^ j * j ^ 2) + C) ∧
  ∀ (j : ℕ) (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun (rule j) w k)
    (dat : Fin k → EpData w.D), 2 ≤ w.n →
    Function.Bijective (R.pos 0) → EpInv w (R.pos 0) R.lab dat →
    (∀ i, R.lt 0 i = phaseLight w.D (epCode (dat i)) (some (R.lab i))) →
    (∀ t ≤ len j, ∀ i, Nat.size (R.lt t i).reg ≤ C * (w.D * (j + Nat.log2 w.n)) + C) ∧
    (∀ i, R.pos (len j) i = R.pos 0 i) ∧
    ((∀ i, out w.D (R.lt (len j) i) = none) ∨
      ∃ (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ),
        SpanTree w (R.pos 0) par nch ∧ ∀ i, out w.D (R.lt (len j) i) = some (par i, nch i)) ∧
    (w.n ≤ 2 ^ j → (∃ L, ∀ i, ∃ d p, dat i = some (L, d, p)) →
      ∀ i, out w.D (R.lt (len j) i) ≠ none)

/-- Encode a port of degree `D` as a natural: `0` for `none`, and `q.val + 1` for `some q`,
so the code `0` is reserved for `none` and every code is at most `D` (see `partPortCode_le`).
`partPort` is its inverse on codes of the form `partPortCode p` (see `partPort_decode`). -/
def partPortCode {D : ℕ} : Option (Fin D) → ℕ
  | none => 0
  | some q => q.val + 1

/-- Decode a natural `c` as a port of degree `D`: `none` when `c = 0` or when `c - 1` is not
below `D`, and `some ⟨c - 1, _⟩` otherwise. This is the inverse of `partPortCode` on the
codes produced by `partPortCode` (see `partPort_decode`); codes outside that range decode
to `none`. -/
def partPort (D c : ℕ) : Option (Fin D) :=
  if c = 0 then none else if h : c - 1 < D then some ⟨c - 1, h⟩ else none

/-- Decoding the code of a port returns the port: `partPort` inverts `partPortCode` for
every `p : Option (Fin D)`. -/
private theorem partPort_decode {D : ℕ} (p : Option (Fin D)) :
    partPort D (partPortCode p) = p := by
  cases p <;> simp [partPort, partPortCode]

/-- The code of a port of degree `D` is at most `D`: `0` for `none`, and `q.val + 1 ≤ D`
for `some q`, since `q.val < D`. -/
private theorem partPortCode_le {D : ℕ} (p : Option (Fin D)) : partPortCode p ≤ D := by
  cases p with
  | none => exact Nat.zero_le _
  | some q => exact q.isLt

/-- The phase clock and simulated light share the register. The exposed label is unchanged. -/
def partEncode {D : ℕ} (t : ℕ) (l : TMem 1 D) : TMem 1 D :=
  phaseLight D (Nat.pair t (Nat.pair (partPortCode l.mem.entry) l.reg)) l.label

/-- Decode a light packed by `partEncode`: unpair the register into the clock `t` (discarded),
the port code and the original register, and rebuild the light with entry `partPort D` of
that code, depth `0` and the original label and register. The inverse of `partEncode`
for every light, as stated in `partDecode_encode`. -/
def partDecode {D : ℕ} (l : TMem 1 D) : TMem 1 D :=
  let c := Nat.unpair (Nat.unpair l.reg).2
  ⟨⟨partPort D c.1, 0⟩, l.label, c.2⟩

/-- `partDecode` undoes `partEncode`: for every clock `t : ℕ` and every light
`l : TMem 1 D`, decoding the packed light recovers `l` exactly (its depth is forced to `0`
by the `TMem 1 D` entry type, and the entry is recovered by `partPort_decode`). -/
private theorem partDecode_encode {D : ℕ} (t : ℕ) (l : TMem 1 D) :
    partDecode (partEncode t l) = l := by
  obtain ⟨⟨p, d⟩, lab, x⟩ := l
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp only [partDecode, partEncode, phaseLight, Nat.unpair_pair, partPort_decode]

/-- Encoding every light at clock `t` with `partEncode` and then decoding the co-located
lights of `i` with `partDecode` recovers exactly the co-located lights `tCoLights pos lt i`:
`partDecode` is the inverse of `partEncode`, and decoding commutes with the multiset map
in `tCoLights`. No hypothesis is needed. -/
private theorem partCoLights {n k D : ℕ} (pos : Fin k → Fin n) (lt : Fin k → TMem 1 D)
    (t : ℕ) (i : Fin k) :
    (tCoLights pos (fun a => partEncode t (lt a)) i).map partDecode = tCoLights pos lt i := by
  simp [tCoLights, Multiset.map_map, partDecode_encode]

/-- A time-indexed sequence of phases as one rule. The register carries a clock `t`
(the first component of its `Nat.pair` unpacking). While `t < stop`, the rule decodes its
own and its co-located lights with `partDecode`, applies `phaseAt t`, and re-encodes the
result at clock `t + 1` with `partEncode`, keeping the action of `phaseAt t`. Once
`t ≥ stop` it leaves the light unchanged and stays. -/
def partSequence (phaseAt : ℕ → TRule 1) (stop : ℕ) : TRule 1 :=
  fun D deg rev l co =>
    let t := (Nat.unpair l.reg).1
    if t < stop then
      let next := phaseAt t D deg rev (partDecode l) (co.map partDecode)
      (partEncode (t + 1) next.1, next.2)
    else (l, .stay)

/-- One step of `partSequence` before the stop: under the hypothesis `ht : t < stop`, applying
`partSequence phaseAt stop` to the packed light `partEncode t l` (with co-located lights `co`)
decodes them, applies `phaseAt t` to `l` and `co.map partDecode`, and re-encodes the
resulting light at clock `t + 1`, preserving the action of `phaseAt t`. -/
private theorem partSequence_step {phaseAt : ℕ → TRule 1} {stop D deg t : ℕ}
    {rev : Fin D → Fin D} {l : TMem 1 D} {co : Multiset (TMem 1 D)} (ht : t < stop) :
    partSequence phaseAt stop D deg rev (partEncode t l) co =
      (partEncode (t + 1) (phaseAt t D deg rev l (co.map partDecode)).1,
        (phaseAt t D deg rev l (co.map partDecode)).2) := by
  simp only [partSequence, show (Nat.unpair (partEncode t l).reg).1 = t by
    simp only [partEncode, phaseLight, Nat.unpair_pair], ht, ↓reduceIte, partDecode_encode]

/-- The positions and lights after `t` synchronous steps of `phase`, starting from positions
`home` and lights `light` on the instance `w`. At step `0` it returns `(home, light)`; each
successor step applies `phase` at the current position, with degree `w.G.degree`, reversal
`w.G.rev` and co-located lights `tCoLights`, moves with `tStepTo`, and keeps each agent's
label unchanged. -/
def partStates {w : GraphAgentInstance} {k : ℕ} (phase : TRule 1)
    (home : Fin k → Fin w.n) (light : Fin k → TMem 1 w.D) :
    ℕ → (Fin k → Fin w.n) × (Fin k → TMem 1 w.D)
  | 0 => (home, light)
  | t + 1 =>
    let (pos, lt) := partStates phase home light t
    let next := fun i => phase w.D (w.G.degree (pos i)) (w.G.rev (pos i)) (lt i)
      (tCoLights pos lt i)
    (fun i => tStepTo w.G (pos i) (next i).2,
      fun i => { (next i).1 with label := (lt i).label })

/-- A `PhaseRun` for `phase` obtained from an existing run `R : PhaseRun rule w k` by
replaying `phase` from `R`'s starting positions `R.pos 0` with initial lights
`phaseLight w.D (regs i) (some (R.lab i))`, via `partStates`. The labels `lab`, their
injectivity `hlab`, bound `hlabk`, agent count `hkn` and connectivity `hconn` are copied
from `R`; the step and initial-label obligations hold definitionally. -/
def partRun {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1}
    (R : PhaseRun rule w k) (phase : TRule 1) (regs : Fin k → ℕ) : PhaseRun phase w k where
  pos t := (partStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).1
  lt t := (partStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).2
  hstep := fun _ _ => ⟨rfl, rfl⟩
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

/-- Replay a contiguous interval during which the round counter selects the same phase. -/
private theorem partSim {w : GraphAgentInstance} {k stop : ℕ}
    {phaseAt : ℕ → TRule 1} {phase : TRule 1}
    (R : PhaseRun (partSequence phaseAt stop) w k) (P : PhaseRun phase w k) (a m : ℕ)
    (hp : R.pos a = P.pos 0) (hl : R.lt a = fun i => partEncode a (P.lt 0 i))
    (hphase : ∀ t < m, a + t < stop ∧ phaseAt (a + t) = phase) (t : ℕ) (ht : t ≤ m) :
    R.pos (a + t) = P.pos t ∧ R.lt (a + t) = fun i => partEncode (a + t) (P.lt t i) := by
  induction t with
  | zero => exact ⟨hp, hl⟩
  | succ t ih =>
    obtain ⟨hpos, hlight⟩ := ih (by omega)
    obtain ⟨hstop, hselect⟩ := hphase t (by omega)
    have hsame (i : Fin k) :
        partSequence phaseAt stop w.D (w.G.degree (R.pos (a + t) i))
          (w.G.rev (R.pos (a + t) i)) (R.lt (a + t) i)
          (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        (partEncode (a + t + 1) (phase w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).1,
          (phase w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).2) := by
      simp only [hpos, hlight, partSequence_step hstop, hselect, partCoLights]
    constructor
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).1, hsame i, hpos]
      exact (P.hstep t i).1.symm
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).2, hsame i, hlight, (P.hstep t i).2]
      rfl


/-- Register-size bound for a packed light. Under `hD : 1 ≤ D` and `hL : 1 ≤ L`, the clock
hypothesis `ht : t ≤ C * (2 ^ j * j ^ 2) + C`, and the input bound
`hx : Nat.size l.reg ≤ C * (D * (j + L)) + C`, the register of `partEncode t l` satisfies
`Nat.size (partEncode t l).reg ≤ 4 * (C + 4) * (D * (j + L)) + 4 * (C + 4)`. The proof
bounds `t`, `partPortCode l.mem.entry` and `l.reg` by `2 ^ p` for a common `p` (using
`epochTime_lt_two_pow` and `partPortCode_le`) and then applies `pair_lt_two_pow` twice,
doubling the bit budget at each pairing. -/
private theorem partEncode_size {C D j L t : ℕ} {l : TMem 1 D} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (ht : t ≤ C * (2 ^ j * j ^ 2) + C)
    (hx : Nat.size l.reg ≤ C * (D * (j + L)) + C) :
    Nat.size (partEncode t l).reg ≤ 4 * (C + 4) * (D * (j + L)) + 4 * (C + 4) := by
  let X := D * (j + L)
  let p := (C + 4) * X + (C + 4)
  have hDX : D ≤ X := by
    simpa [X] using Nat.mul_le_mul_left D (show 1 ≤ j + L by omega)
  have hjX : j ≤ X := by
    simpa [X] using Nat.mul_le_mul hD (show j ≤ j + L by omega)
  have hp : p = C * X + 4 * X + C + 4 := by dsimp [p]; ring
  have pow_mono (s : ℕ) (hs : s ≤ p) : 2 ^ s ≤ (2 : ℕ) ^ p :=
    Nat.pow_le_pow_right (by decide) hs
  have htime : t < 2 ^ p :=
    ht.trans_lt ((epochTime_lt_two_pow C j).trans_le (pow_mono _ (by rw [hp]; omega)))
  have hentry : partPortCode l.mem.entry < 2 ^ p :=
    (partPortCode_le _).trans_lt
      (Nat.lt_two_pow_self.trans_le (pow_mono D (by rw [hp]; omega)))
  have hreg : l.reg < 2 ^ p :=
    Nat.size_le.mp (hx.trans (by change C * X + C ≤ p; rw [hp]; omega))
  have hsize : Nat.size (partEncode t l).reg ≤ 2 * (2 * p) := by
    apply Nat.size_le.mpr
    change Nat.pair t (Nat.pair (partPortCode l.mem.entry) l.reg) < 2 ^ (2 * (2 * p))
    apply pair_lt_two_pow _ (pair_lt_two_pow hentry hreg)
    exact htime.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2 * (2 * p) := hsize
    _ = _ := by dsimp [p, X]; ring

/-- **Composition**: the build phase followed by the verify phase (the build's final light is
the verify's start light) is one guess epoch. -/
theorem epochCert_of_parts {ruleA : ℕ → TRule 1} {lenA : ℕ → ℕ} {CA : ℕ}
    {ruleB : ℕ → TRule 1} {lenB : ℕ → ℕ}
    {outB : ∀ D, TMem 1 D → Option (Option (Fin D) × ℕ)} {CB : ℕ}
    (hA : BuildCert ruleA lenA CA) (hB : VerifyCert ruleB lenB outB CB) :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ)
      (out : ∀ D, TMem 1 D → Option (Option (Fin D) × ℕ)) (C : ℕ),
      EpochCert rule len out C := by
  obtain ⟨hLenA, hBuild⟩ := hA
  obtain ⟨hLenB, hVerify⟩ := hB
  let choose (j t : ℕ) : TRule 1 := if t < lenA j then ruleA j else ruleB j
  let len (j : ℕ) := lenA j + lenB j
  let C := CA + CB
  have hlen (j : ℕ) : len j ≤ C * (2 ^ j * j ^ 2) + C := by
    calc
      len j ≤ (CA * (2 ^ j * j ^ 2) + CA) + (CB * (2 ^ j * j ^ 2) + CB) :=
        Nat.add_le_add (hLenA j) (hLenB j)
      _ = _ := by dsimp [C]; ring
  refine ⟨fun j => partSequence (choose j) (len j), len, fun D l => outB D (partDecode l),
    4 * (C + 4), ?_, ?_⟩
  · intro j
    exact (hlen j).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  intro j w k R hn hbij hzero
  let A := partRun R (ruleA j) (fun _ => 0)
  obtain ⟨hBitsA, hHomeA, dat, hInv, hHand, hLeader⟩ :=
    hBuild j w k A hn hbij (fun _ => rfl)
  have hInit : R.lt 0 = fun i => partEncode 0 (A.lt 0 i) := by
    funext i
    exact hzero i
  have hSimA (t : ℕ) (ht : t ≤ lenA j) :
      R.pos t = A.pos t ∧ R.lt t = fun i => partEncode t (A.lt t i) := by
    simpa only [Nat.zero_add] using
      (partSim R A 0 (lenA j) rfl hInit (fun s hs => by
        constructor
        · dsimp [len]; omega
        · simp [choose, hs]) t ht)
  let B := partRun R (ruleB j) (fun i => epCode (dat i))
  obtain ⟨hBitsB, hHomeB, hVerdict, hSuccess⟩ :=
    hVerify j w k B dat hn hbij hInv (fun _ => rfl)
  obtain ⟨hposA, hlightA⟩ := hSimA (lenA j) le_rfl
  have hStartB : R.pos (lenA j) = B.pos 0 :=
    hposA.trans (funext hHomeA)
  have hLightB : R.lt (lenA j) = fun i => partEncode (lenA j) (B.lt 0 i) := by
    rw [hlightA]
    funext i
    exact congrArg (partEncode (lenA j)) (hHand i)
  have hSimB (t : ℕ) (ht : t ≤ lenB j) :
      R.pos (lenA j + t) = B.pos t ∧
        R.lt (lenA j + t) = fun i => partEncode (lenA j + t) (B.lt t i) :=
    partSim R B (lenA j) (lenB j) hStartB hLightB (fun s hs => by
      constructor
      · dsimp [len]; omega
      · simp [choose, show ¬lenA j + s < lenA j by omega]) t ht
  obtain ⟨hposB, hlightB⟩ := hSimB (lenB j) le_rfl
  have hOut (i : Fin k) : outB w.D (partDecode (R.lt (len j) i)) = outB w.D (B.lt (lenB j) i) := by
    change outB w.D (partDecode (R.lt (lenA j + lenB j) i)) = _
    rw [hlightB, partDecode_encode]
  have hD := degreeBound_pos_of_connected w R.hconn hn
  have hL : 1 ≤ Nat.log2 w.n := by
    have hlt : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
    by_contra h
    have hz : Nat.log2 w.n = 0 := by omega
    simp [hz] at hlt
    omega
  have hRaise (b x : ℕ) (hb : b ≤ C) : b * x + b ≤ C * x + C :=
    Nat.add_le_add (Nat.mul_le_mul_right x hb) hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht i
    by_cases h : t ≤ lenA j
    · rw [(hSimA t h).2]
      exact partEncode_size hD hL (ht.trans (hlen j))
        ((hBitsA t h i).trans (hRaise CA _ (by dsimp [C]; omega)))
    · have hs : t - lenA j ≤ lenB j := by dsimp [len] at ht; omega
      have he : lenA j + (t - lenA j) = t := by omega
      have hl := (hSimB (t - lenA j) hs).2
      rw [he] at hl
      rw [hl]
      exact partEncode_size hD hL (ht.trans (hlen j))
        ((hBitsB _ hs i).trans (hRaise CB _ (by dsimp [C]; omega)))
  · intro i
    exact (congrFun hposB i).trans (hHomeB i)
  · rcases hVerdict with hNone | ⟨par, nch, hSpan, hSome⟩
    · exact Or.inl (fun i => (hOut i).trans (hNone i))
    · exact Or.inr ⟨par, nch, hSpan, fun i => (hOut i).trans (hSome i)⟩
  · intro h i hout
    exact hSuccess h (hLeader h) i ((hOut i).symm.trans hout)

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
