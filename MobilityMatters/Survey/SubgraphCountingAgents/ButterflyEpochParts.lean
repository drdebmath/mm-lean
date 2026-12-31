module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochs
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

@[expose] public section

/-!
# One butterfly guess epoch in two phases: build, then verify (hub task #2443 split)

[Chand2025Butterfly] Thm 3.5 p. 5 (leader, spanning tree, bipartition), run with the size guess
`N = 2 ^ j`.  The epoch of `ButterflyEpochs.BEpochCert` is run as two fixed-length phases, as in
`TriangleEpochParts` (whose build data `EpData`, `epCode`, `EpInv` are reused), but with the
tighter length `O(2^j·j)` (co-located lights are read whole) and with the verdict carrying the
depth parity (`SideTree`) instead of the child count.

* **Build** (`BBuildCert`): the triangle `BuildCert` (leader election and tree growth, data with
  leader, depth and parent port satisfying `EpInv`, one common leader once `n ≤ 2 ^ j`), with
  `len j ≤ C·(2^j·j) + C`.
* **Verify** (`BVerifyCert`): from any data satisfying `EpInv`, a common verdict: all `none`, or a
  `SideTree` on the homes with every verdict its parent port and side; never `none` when all
  agents share one leader and `n ≤ 2 ^ j`; `len j ≤ C·(2^j·j) + C`.
* `bepochCert_of_parts` composes the two phases into a `BEpochCert` (copy the proof of
  `TriangleEpochParts.epochCert_of_parts`, with the bound `2^j·j` and the verdict `SideTree`).

| source | Lean name | status |
|---|---|---|
| Thm 3.5 p. 5 (build phase contract) | `BBuildCert` | DEFINED |
| Thm 3.5 p. 5 (verify phase contract) | `BVerifyCert` | DEFINED |
| sequential composition of the two phases | `bepochCert_of_parts` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochParts

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochs

/-- **The build phase** for the guess `N = 2 ^ j`: the triangle build contract `BuildCert`
(exactly `len j` rounds from zero registers at dispersed homes, every agent home at the end with
the light `phaseLight D (epCode (dat i)) label`, `EpInv` data, one common leader once
`n ≤ 2 ^ j`, registers within `C·(D·(j + log₂ n)) + C` bits), with `len j ≤ C·(2^j·j) + C`. -/
def BBuildCert (rule : ℕ → TRule 1) (len : ℕ → ℕ) (C : ℕ) : Prop :=
  (∀ j, len j ≤ C * (2 ^ j * j) + C) ∧ BuildCert rule len C

/-- **The verify phase** for the guess `N = 2 ^ j`: exactly `len j ≤ C·(2^j·j) + C` rounds from
the build data (any data satisfying `EpInv`) at dispersed homes; every agent home at the end; a
common verdict (all `none`, or a `SideTree` on the homes with every verdict its parent port and
side); never `none` when all agents share one leader and `n ≤ 2 ^ j`; registers within
`C·(D·(j + log₂ n)) + C` bits. -/
def BVerifyCert (rule : ℕ → TRule 1) (len : ℕ → ℕ)
    (out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)) (C : ℕ) : Prop :=
  (∀ j, len j ≤ C * (2 ^ j * j) + C) ∧
  ∀ (j : ℕ) (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun (rule j) w k)
    (dat : Fin k → EpData w.D), 2 ≤ w.n →
    Function.Bijective (R.pos 0) → EpInv w (R.pos 0) R.lab dat →
    (∀ i, R.lt 0 i = phaseLight w.D (epCode (dat i)) (some (R.lab i))) →
    (∀ t ≤ len j, ∀ i, Nat.size (R.lt t i).reg ≤ C * (w.D * (j + Nat.log2 w.n)) + C) ∧
    (∀ i, R.pos (len j) i = R.pos 0 i) ∧
    ((∀ i, out w.D (R.lt (len j) i) = none) ∨
      ∃ (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool),
        SideTree w (R.pos 0) par side ∧ ∀ i, out w.D (R.lt (len j) i) = some (par i, side i)) ∧
    (w.n ≤ 2 ^ j → (∃ L, ∀ i, ∃ d p, dat i = some (L, d, p)) →
      ∀ i, out w.D (R.lt (len j) i) ≠ none)

/-- Encode an entry `p : Option (Fin D)` as a natural number: `none` is `0` and `some q` is `q.val + 1`, so the encoding never collides with the `0` used for `none`. -/
def bpPortCode {D : ℕ} : Option (Fin D) → ℕ
  | none => 0
  | some q => q.val + 1

/-- Decode a natural number `c` as an entry in `Option (Fin D)`: `0` gives `none`, and `c` with `c - 1 < D` gives `some ⟨c - 1, _⟩`; any other `c` also gives `none`. -/
def bpPort (D c : ℕ) : Option (Fin D) :=
  if c = 0 then none else if h : c - 1 < D then some ⟨c - 1, h⟩ else none

/-- Decoding the code of `p : Option (Fin D)` recovers `p`: `bpPort D (bpPortCode p) = p`. -/
private theorem bpPort_decode {D : ℕ} (p : Option (Fin D)) :
    bpPort D (bpPortCode p) = p := by
  cases p <;> simp [bpPort, bpPortCode]

/-- The code of `p : Option (Fin D)` is at most `D`: it is `0` for `none` and `q.val + 1 ≤ D` for `some q`, since `q.val < D`. -/
private theorem bpPortCode_le {D : ℕ} (p : Option (Fin D)) : bpPortCode p ≤ D := by
  cases p with
  | none => exact Nat.zero_le _
  | some q => exact q.isLt

/-- The phase clock and simulated light share the register. The exposed label is unchanged. -/
def bpEncode {D : ℕ} (t : ℕ) (l : TMem 1 D) : TMem 1 D :=
  phaseLight D (Nat.pair t (Nat.pair (bpPortCode l.mem.entry) l.reg)) l.label

/-- Decode a light `l : TMem 1 D` produced by `bpEncode`: unpack `l.reg` twice to recover the entry code `c.1` and the original register `c.2`, restore the entry with `bpPort D c.1`, set the second memory component to `0`, keep `l.label`, and use `c.2` as the register. -/
def bpDecode {D : ℕ} (l : TMem 1 D) : TMem 1 D :=
  let c := Nat.unpair (Nat.unpair l.reg).2
  ⟨⟨bpPort D c.1, 0⟩, l.label, c.2⟩

/-- Decoding an encoded light recovers it: for every `t : ℕ` and `l : TMem 1 D`, `bpDecode (bpEncode t l) = l`. -/
private theorem bpDecode_encode {D : ℕ} (t : ℕ) (l : TMem 1 D) :
    bpDecode (bpEncode t l) = l := by
  obtain ⟨⟨p, d⟩, lab, x⟩ := l
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp only [bpDecode, bpEncode, phaseLight, Nat.unpair_pair, bpPort_decode]

/-- Co-located lights are unchanged by encoding all of them at the same `t` and then decoding: `(tCoLights pos (fun a => bpEncode t (lt a)) i).map bpDecode = tCoLights pos lt i`. -/
private theorem bpCoLights {n k D : ℕ} (pos : Fin k → Fin n) (lt : Fin k → TMem 1 D)
    (t : ℕ) (i : Fin k) :
    (tCoLights pos (fun a => bpEncode t (lt a)) i).map bpDecode = tCoLights pos lt i := by
  simp [tCoLights, Multiset.map_map, bpDecode_encode]

/-- Run the phase selected by the encoded clock: reading `t` from the first component of `Nat.unpair l.reg`, if `t < stop` apply `phaseAt t` to the decoded own light `bpDecode l` and the decoded co-located lights `co.map bpDecode`, then encode the resulting light with clock `t + 1` and keep its move; if `t ≥ stop`, leave `l` unchanged and stay. -/
def bpSequence (phaseAt : ℕ → TRule 1) (stop : ℕ) : TRule 1 :=
  fun D deg rev l co =>
    let t := (Nat.unpair l.reg).1
    if t < stop then
      let next := phaseAt t D deg rev (bpDecode l) (co.map bpDecode)
      (bpEncode (t + 1) next.1, next.2)
    else (l, .stay)

/-- One step of `bpSequence phaseAt stop` below the stop: if `t < stop`, then from the encoded light `bpEncode t l` it produces the encoded light `bpEncode (t + 1) (phaseAt t D deg rev l (co.map bpDecode)).1` and the move `(phaseAt t D deg rev l (co.map bpDecode)).2`. -/
private theorem bpSequence_step {phaseAt : ℕ → TRule 1} {stop D deg t : ℕ}
    {rev : Fin D → Fin D} {l : TMem 1 D} {co : Multiset (TMem 1 D)} (ht : t < stop) :
    bpSequence phaseAt stop D deg rev (bpEncode t l) co =
      (bpEncode (t + 1) (phaseAt t D deg rev l (co.map bpDecode)).1,
        (phaseAt t D deg rev l (co.map bpDecode)).2) := by
  simp only [bpSequence, show (Nat.unpair (bpEncode t l).reg).1 = t by
    simp only [bpEncode, phaseLight, Nat.unpair_pair], ht, ↓reduceIte, bpDecode_encode]

/-- The pure state trajectory of `phase` starting from positions `home` and lights `light`: at step `0` it is `(home, light)`, and each successor applies `phase` at every `i` using `w.D`, the degree and reverse-port function of the current position, the current light, and the co-located lights `tCoLights pos lt i`; the new position is given by `tStepTo` and the new light keeps the label of the previous light. -/
def bpStates {w : GraphAgentInstance} {k : ℕ} (phase : TRule 1)
    (home : Fin k → Fin w.n) (light : Fin k → TMem 1 w.D) :
    ℕ → (Fin k → Fin w.n) × (Fin k → TMem 1 w.D)
  | 0 => (home, light)
  | t + 1 =>
    let (pos, lt) := bpStates phase home light t
    let next := fun i => phase w.D (w.G.degree (pos i)) (w.G.rev (pos i)) (lt i)
      (tCoLights pos lt i)
    (fun i => tStepTo w.G (pos i) (next i).2,
      fun i => { (next i).1 with label := (lt i).label })

/-- Replay `phase` as a `PhaseRun phase w k` starting from the initial positions `R.pos 0` of the given run `R`, with initial lights `phaseLight w.D (regs i) (some (R.lab i))` at each `i`, following the trajectory `bpStates`; it inherits `lab`, `hlab`, `hlabk`, `hkn` and `hconn` from `R` and the label at step `0` is preserved. -/
def bpRun {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1}
    (R : PhaseRun rule w k) (phase : TRule 1) (regs : Fin k → ℕ) : PhaseRun phase w k where
  pos t := (bpStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).1
  lt t := (bpStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).2
  hstep := fun _ _ => ⟨rfl, rfl⟩
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

/-- Replay a contiguous interval during which the round counter selects the same phase. -/
private theorem bpSim {w : GraphAgentInstance} {k stop : ℕ}
    {phaseAt : ℕ → TRule 1} {phase : TRule 1}
    (R : PhaseRun (bpSequence phaseAt stop) w k) (P : PhaseRun phase w k) (a m : ℕ)
    (hp : R.pos a = P.pos 0) (hl : R.lt a = fun i => bpEncode a (P.lt 0 i))
    (hphase : ∀ t < m, a + t < stop ∧ phaseAt (a + t) = phase) (t : ℕ) (ht : t ≤ m) :
    R.pos (a + t) = P.pos t ∧ R.lt (a + t) = fun i => bpEncode (a + t) (P.lt t i) := by
  induction t with
  | zero => exact ⟨hp, hl⟩
  | succ t ih =>
    obtain ⟨hpos, hlight⟩ := ih (by omega)
    obtain ⟨hstop, hselect⟩ := hphase t (by omega)
    have hsame (i : Fin k) :
        bpSequence phaseAt stop w.D (w.G.degree (R.pos (a + t) i))
          (w.G.rev (R.pos (a + t) i)) (R.lt (a + t) i)
          (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        (bpEncode (a + t + 1) (phase w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).1,
          (phase w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).2) := by
      simp only [hpos, hlight, bpSequence_step hstop, hselect, bpCoLights]
    constructor
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).1, hsame i, hpos]
      exact (P.hstep t i).1.symm
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).2, hsame i, hlight, (P.hstep t i).2]
      rfl


/-- Size bound for an encoded light: if `1 ≤ D`, `1 ≤ L`, `t ≤ C * (2 ^ j * j ^ 2) + C` and `Nat.size l.reg ≤ C * (D * (j + L)) + C`, then `Nat.size (bpEncode t l).reg ≤ 4 * (C + 4) * (D * (j + L)) + 4 * (C + 4)`. -/
private theorem bpEncode_size {C D j L t : ℕ} {l : TMem 1 D} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (ht : t ≤ C * (2 ^ j * j ^ 2) + C)
    (hx : Nat.size l.reg ≤ C * (D * (j + L)) + C) :
    Nat.size (bpEncode t l).reg ≤ 4 * (C + 4) * (D * (j + L)) + 4 * (C + 4) := by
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
  have hentry : bpPortCode l.mem.entry < 2 ^ p :=
    (bpPortCode_le _).trans_lt
      (Nat.lt_two_pow_self.trans_le (pow_mono D (by rw [hp]; omega)))
  have hreg : l.reg < 2 ^ p :=
    Nat.size_le.mp (hx.trans (by change C * X + C ≤ p; rw [hp]; omega))
  have hsize : Nat.size (bpEncode t l).reg ≤ 2 * (2 * p) := by
    apply Nat.size_le.mpr
    change Nat.pair t (Nat.pair (bpPortCode l.mem.entry) l.reg) < 2 ^ (2 * (2 * p))
    apply pair_lt_two_pow _ (pair_lt_two_pow hentry hreg)
    exact htime.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2 * (2 * p) := hsize
    _ = _ := by dsimp [p, X]; ring

private theorem bpLen_sq (C j : ℕ) : C * (2 ^ j * j) + C ≤ C * (2 ^ j * j ^ 2) + C := by
  have h : j ≤ j ^ 2 := by
    rcases Nat.eq_zero_or_pos j with h0 | hp
    · simp [h0]
    · rw [sq]; exact Nat.le_mul_of_pos_left j hp
  exact Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.mul_le_mul_left _ h)) C

/-- **Sequential composition**: a build phase followed by a verify phase is one guess epoch. -/
theorem bepochCert_of_parts {ruleA : ℕ → TRule 1} {lenA : ℕ → ℕ} {CA : ℕ}
    {ruleB : ℕ → TRule 1} {lenB : ℕ → ℕ}
    {outB : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)} {CB : ℕ}
    (hA : BBuildCert ruleA lenA CA) (hB : BVerifyCert ruleB lenB outB CB) :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ)
      (out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)) (C : ℕ),
      BEpochCert rule len out C := by
  obtain ⟨hLenA, -, hBuild⟩ := hA
  obtain ⟨hLenB, hVerify⟩ := hB
  let choose (j t : ℕ) : TRule 1 := if t < lenA j then ruleA j else ruleB j
  let len (j : ℕ) := lenA j + lenB j
  let C := CA + CB
  have hlen (j : ℕ) : len j ≤ C * (2 ^ j * j) + C := by
    calc
      len j ≤ (CA * (2 ^ j * j) + CA) + (CB * (2 ^ j * j) + CB) :=
        Nat.add_le_add (hLenA j) (hLenB j)
      _ = _ := by dsimp [C]; ring
  refine ⟨fun j => bpSequence (choose j) (len j), len, fun D l => outB D (bpDecode l),
    4 * (C + 4), ?_, ?_⟩
  · intro j
    exact (hlen j).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  intro j w k R hn hbij hzero
  let A := bpRun R (ruleA j) (fun _ => 0)
  obtain ⟨hBitsA, hHomeA, dat, hInv, hHand, hLeader⟩ :=
    hBuild j w k A hn hbij (fun _ => rfl)
  have hInit : R.lt 0 = fun i => bpEncode 0 (A.lt 0 i) := by
    funext i
    exact hzero i
  have hSimA (t : ℕ) (ht : t ≤ lenA j) :
      R.pos t = A.pos t ∧ R.lt t = fun i => bpEncode t (A.lt t i) := by
    simpa only [Nat.zero_add] using
      (bpSim R A 0 (lenA j) rfl hInit (fun s hs => by
        constructor
        · dsimp [len]; omega
        · simp [choose, hs]) t ht)
  let B := bpRun R (ruleB j) (fun i => epCode (dat i))
  obtain ⟨hBitsB, hHomeB, hVerdict, hSuccess⟩ :=
    hVerify j w k B dat hn hbij hInv (fun _ => rfl)
  obtain ⟨hposA, hlightA⟩ := hSimA (lenA j) le_rfl
  have hStartB : R.pos (lenA j) = B.pos 0 :=
    hposA.trans (funext hHomeA)
  have hLightB : R.lt (lenA j) = fun i => bpEncode (lenA j) (B.lt 0 i) := by
    rw [hlightA]
    funext i
    exact congrArg (bpEncode (lenA j)) (hHand i)
  have hSimB (t : ℕ) (ht : t ≤ lenB j) :
      R.pos (lenA j + t) = B.pos t ∧
        R.lt (lenA j + t) = fun i => bpEncode (lenA j + t) (B.lt t i) :=
    bpSim R B (lenA j) (lenB j) hStartB hLightB (fun s hs => by
      constructor
      · dsimp [len]; omega
      · simp [choose, show ¬lenA j + s < lenA j by omega]) t ht
  obtain ⟨hposB, hlightB⟩ := hSimB (lenB j) le_rfl
  have hOut (i : Fin k) : outB w.D (bpDecode (R.lt (len j) i)) = outB w.D (B.lt (lenB j) i) := by
    change outB w.D (bpDecode (R.lt (lenA j + lenB j) i)) = _
    rw [hlightB, bpDecode_encode]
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
      exact bpEncode_size hD hL ((ht.trans (hlen j)).trans (bpLen_sq C j))
        ((hBitsA t h i).trans (hRaise CA _ (by dsimp [C]; omega)))
    · have hs : t - lenA j ≤ lenB j := by dsimp [len] at ht; omega
      have he : lenA j + (t - lenA j) = t := by omega
      have hl := (hSimB (t - lenA j) hs).2
      rw [he] at hl
      rw [hl]
      exact bpEncode_size hD hL ((ht.trans (hlen j)).trans (bpLen_sq C j))
        ((hBitsB _ hs i).trans (hRaise CB _ (by dsimp [C]; omega)))
  · intro i
    exact (congrFun hposB i).trans (hHomeB i)
  · rcases hVerdict with hNone | ⟨par, side, hSide, hSome⟩
    · exact Or.inl (fun i => (hOut i).trans (hNone i))
    · exact Or.inr ⟨par, side, hSide, fun i => (hOut i).trans (hSome i)⟩
  · intro h i hout
    exact hSuccess h (hLeader h) i ((hOut i).symm.trans hout)

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochParts
