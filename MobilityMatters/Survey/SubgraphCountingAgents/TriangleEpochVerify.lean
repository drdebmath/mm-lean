module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyCheck
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyCast

@[expose] public section

/-!
# the verify phase of one guess epoch: check, convergecast, common verdict (hub task #2219 split)

[Chand2026Triangle] §IV: for the size guess `N = 2 ^ j`, from build data satisfying `EpInv` at
dispersed homes, one rule checks every node against all its neighbours, counts children,
convergecasts (flag, size) to each root with a deadline and broadcasts the root's decision, in
exactly `len j ≤ C·(2^j·j²) + C` rounds; the verdict is common and is a `SpanTree` when not
`none`.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV | `exists_verifyCert` | PROVED (from `exists_checkCert` #2315 and `exists_castCert` #2316) |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochVerify

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts

/-- Sequencing kit (adapted from `TriangleEpochParts`, where it is private): the composed
light carries a marker in the entry slot (port `0`), the round counter and the simulated light
in the register; a start light (entry `none`) is read as round `0`. -/
def vMark (D : ℕ) : Option (Fin D) := if h : 0 < D then some ⟨0, h⟩ else none

/-- Numeric code of an entry port: `none` is `0` and `some q` is `q + 1`, so that it can be stored in the register. -/
def vCode {D : ℕ} : Option (Fin D) → ℕ
  | none => 0
  | some q => q.val + 1

/-- Inverse of `vCode`: the code `0`, or any code `c` with `c - 1 ≥ D`, gives `none`; otherwise `c` gives the port `c - 1`. -/
def vPort (D c : ℕ) : Option (Fin D) :=
  if c = 0 then none else if h : c - 1 < D then some ⟨c - 1, h⟩ else none

/-- `vPort` undoes `vCode`: decoding the code of any entry port `p` gives back `p`. -/
private theorem vPort_code {D : ℕ} (p : Option (Fin D)) : vPort D (vCode p) = p := by
  cases p <;> simp [vPort, vCode]

/-- The code of an entry port among `D` ports is at most `D`. -/
private theorem vCode_le {D : ℕ} (p : Option (Fin D)) : vCode p ≤ D := by
  cases p with
  | none => exact Nat.zero_le _
  | some q => exact q.isLt

/-- Composed light for round counter `t`: the entry slot holds the marker `vMark D`, the label is kept, and the register is `Nat.pair t (Nat.pair (vCode entry) reg)`, packing the counter with the simulated light's entry port and register. -/
def vEnc {D : ℕ} (t : ℕ) (l : TMem 1 D) : TMem 1 D :=
  ⟨⟨vMark D, 0⟩, l.label, Nat.pair t (Nat.pair (vCode l.mem.entry) l.reg)⟩

/-- Simulated light read from a composed light: a start light (entry `none`) is read as `phaseLight D reg label`; otherwise the entry port and register are unpacked from the second component of the register, and the label is kept. -/
def vDec {D : ℕ} (l : TMem 1 D) : TMem 1 D :=
  if l.mem.entry = none then phaseLight D l.reg l.label
  else ⟨⟨vPort D (Nat.unpair (Nat.unpair l.reg).2).1, 0⟩, l.label,
    (Nat.unpair (Nat.unpair l.reg).2).2⟩

/-- Round counter read from a composed light: `0` for a start light (entry `none`), otherwise the first component of the register. -/
def vClk {D : ℕ} (l : TMem 1 D) : ℕ :=
  if l.mem.entry = none then 0 else (Nat.unpair l.reg).1

/-- With at least one port (`0 < D`) the marker `vMark D` is not `none`, so encoded lights are never read as start lights. -/
private theorem vMark_ne {D : ℕ} (hD : 0 < D) : vMark D ≠ none := by
  simp [vMark, hD]

/-- For `0 < D`, decoding `vEnc t l` gives back the simulated light `l`, for every counter `t`. -/
private theorem vDec_enc {D : ℕ} (hD : 0 < D) (t : ℕ) (l : TMem 1 D) :
    vDec (vEnc t l) = l := by
  obtain ⟨⟨p, d⟩, lab, x⟩ := l
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp [vDec, vEnc, vMark_ne hD, vPort_code]

/-- For `0 < D`, the round counter of `vEnc t l` is `t`. -/
private theorem vClk_enc {D : ℕ} (hD : 0 < D) (t : ℕ) (l : TMem 1 D) :
    vClk (vEnc t l) = t := by
  simp [vClk, vEnc, vMark_ne hD]

/-- A start light `phaseLight D x L` decodes to itself. -/
private theorem vDec_phase {D x : ℕ} {L : Option ℕ} :
    vDec (phaseLight D x L) = phaseLight D x L := by
  simp [vDec, phaseLight]

/-- A start light `phaseLight D x L` has round counter `0`. -/
private theorem vClk_phase {D x : ℕ} {L : Option ℕ} : vClk (phaseLight D x L) = 0 := by
  simp [vClk, phaseLight]

/-- Decoding keeps the label: `(vDec l).label = l.label`. -/
private theorem vDec_label {D : ℕ} (l : TMem 1 D) : (vDec l).label = l.label := by
  unfold vDec; split <;> rfl

/-- Replacing the label of an encoded light is the same as encoding the relabelled light (holds by `rfl`). -/
private theorem vEnc_relabel {D : ℕ} (t : ℕ) (l : TMem 1 D) (L : Option ℕ) :
    ({ vEnc t l with label := L } : TMem 1 D) = vEnc t { l with label := L } := rfl

/-- Mapping `f` over the lights co-located with robot `i` (`tCoLights pos lt i`) equals the co-located lights computed from the mapped lights `fun a => f (lt a)`. -/
private theorem vCo {n k D : ℕ} (pos : Fin k → Fin n) (lt : Fin k → TMem 1 D)
    (f : TMem 1 D → TMem 1 D) (i : Fin k) :
    (tCoLights pos lt i).map f = tCoLights pos (fun a => f (lt a)) i := by
  simp only [tCoLights, Multiset.map_map]
  rfl

/-- Sequenced rule: while the round counter `vClk l` is below `stop`, run `phaseAt (vClk l)` on the decoded own light and the decoded co-located lights, encode its new light with counter `vClk l + 1` and take its move; from round `stop` on, keep the light and stay. -/
def vSeq (phaseAt : ℕ → TRule 1) (stop : ℕ) : TRule 1 :=
  fun D deg rev l co =>
    if vClk l < stop then
      (vEnc (vClk l + 1) (phaseAt (vClk l) D deg rev (vDec l) (co.map vDec)).1,
        (phaseAt (vClk l) D deg rev (vDec l) (co.map vDec)).2)
    else (l, .stay)

/-- Positions and lights after `t` synchronous rounds of `phase` on instance `w`, starting from positions `home` and lights `light`: each robot applies `phase` to the degree and port reversal of its node, its own light and the co-located lights, moves along the chosen port with `tStepTo`, and keeps its label. -/
def vStates {w : GraphAgentInstance} {k : ℕ} (phase : TRule 1)
    (home : Fin k → Fin w.n) (light : Fin k → TMem 1 w.D) :
    ℕ → (Fin k → Fin w.n) × (Fin k → TMem 1 w.D)
  | 0 => (home, light)
  | t + 1 =>
    let (pos, lt) := vStates phase home light t
    let next := fun i => phase w.D (w.G.degree (pos i)) (w.G.rev (pos i)) (lt i)
      (tCoLights pos lt i)
    (fun i => tStepTo w.G (pos i) (next i).2,
      fun i => { (next i).1 with label := (lt i).label })

/-- The run of `phase` started at the initial positions `R.pos 0` of the run `R`, with start lights `phaseLight w.D (regs i) (some (R.lab i))`; it reuses `R`'s labels and the facts on labels, sizes and connectivity, and its step equations hold by `rfl`. -/
def vRun {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1}
    (R : PhaseRun rule w k) (phase : TRule 1) (regs : Fin k → ℕ) : PhaseRun phase w k where
  pos t := (vStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).1
  lt t := (vStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).2
  hstep := fun _ _ => ⟨rfl, rfl⟩
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

/-- Replay a contiguous interval during which the round counter selects the same phase. -/
private theorem vSim {w : GraphAgentInstance} {k stop : ℕ}
    {phaseAt : ℕ → TRule 1} {phase : TRule 1}
    (R : PhaseRun (vSeq phaseAt stop) w k) (P : PhaseRun phase w k) (hD : 0 < w.D) (a m : ℕ)
    (hp : R.pos a = P.pos 0)
    (hl : ∀ i, vDec (R.lt a i) = P.lt 0 i ∧ vClk (R.lt a i) = a)
    (hphase : ∀ t < m, a + t < stop ∧ phaseAt (a + t) = phase) (t : ℕ) (ht : t ≤ m) :
    R.pos (a + t) = P.pos t ∧ ∀ i, vDec (R.lt (a + t) i) = P.lt t i ∧
      vClk (R.lt (a + t) i) = a + t ∧ (t = 0 ∨ R.lt (a + t) i = vEnc (a + t) (P.lt t i)) := by
  induction t with
  | zero => exact ⟨hp, fun i => ⟨(hl i).1, (hl i).2, Or.inl rfl⟩⟩
  | succ t ih =>
    obtain ⟨hpos, hlight⟩ := ih (by omega)
    obtain ⟨hstop, hselect⟩ := hphase t (by omega)
    have hdec : (fun a' => vDec (R.lt (a + t) a')) = P.lt t :=
      funext fun a' => (hlight a').1
    have hsame (i : Fin k) :
        vSeq phaseAt stop w.D (w.G.degree (R.pos (a + t) i))
          (w.G.rev (R.pos (a + t) i)) (R.lt (a + t) i)
          (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        (vEnc (a + t + 1) (phase w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).1,
          (phase w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).2) := by
      simp only [vSeq, (hlight i).2.1, hstop, ↓reduceIte, vCo, hdec, (hlight i).1, hselect,
        hpos]
    have hlab (i : Fin k) : (R.lt (a + t) i).label = (P.lt t i).label := by
      rw [← (hlight i).1, vDec_label]
    have hnext (i : Fin k) : R.lt (a + (t + 1)) i = vEnc (a + (t + 1)) (P.lt (t + 1) i) := by
      rw [show a + (t + 1) = a + t + 1 by omega, (R.hstep (a + t) i).2, hsame i,
        vEnc_relabel, hlab i, (P.hstep t i).2]
    refine ⟨funext fun i => ?_, fun i => ?_⟩
    · rw [show a + (t + 1) = a + t + 1 by omega, (R.hstep (a + t) i).1, hsame i, hpos]
      exact (P.hstep t i).1.symm
    · rw [hnext i]
      exact ⟨vDec_enc hD _ _, vClk_enc hD _ _, Or.inr rfl⟩


/-- Register size bound for an encoded light: if `1 ≤ D`, `1 ≤ L`, `t ≤ C * (2 ^ j * j ^ 2) + C` and `Nat.size l.reg ≤ C * (D * (j + L)) + C`, then `Nat.size (vEnc t l).reg ≤ 4 * (C + 4) * (D * (j + L)) + 4 * (C + 4)`. -/
private theorem vEnc_size {C D j L t : ℕ} {l : TMem 1 D} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (ht : t ≤ C * (2 ^ j * j ^ 2) + C)
    (hx : Nat.size l.reg ≤ C * (D * (j + L)) + C) :
    Nat.size (vEnc t l).reg ≤ 4 * (C + 4) * (D * (j + L)) + 4 * (C + 4) := by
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
  have hentry : vCode l.mem.entry < 2 ^ p :=
    (vCode_le _).trans_lt
      (Nat.lt_two_pow_self.trans_le (pow_mono D (by rw [hp]; omega)))
  have hreg : l.reg < 2 ^ p :=
    Nat.size_le.mp (hx.trans (by change C * X + C ≤ p; rw [hp]; omega))
  have hsize : Nat.size (vEnc t l).reg ≤ 2 * (2 * p) := by
    apply Nat.size_le.mpr
    change Nat.pair t (Nat.pair (vCode l.mem.entry) l.reg) < 2 ^ (2 * (2 * p))
    apply pair_lt_two_pow _ (pair_lt_two_pow hentry hreg)
    exact htime.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2 * (2 * p) := hsize
    _ = _ := by dsimp [p, X]; ring

/-- **The verify phase** ([Chand2026Triangle] §IV): local check, child count, convergecast with
a deadline and broadcast of a common verdict for the guess `N = 2 ^ j`. -/
theorem exists_verifyCert :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ)
      (out : ∀ D, TMem 1 D → Option (Option (Fin D) × ℕ)) (C : ℕ),
      VerifyCert rule len out C := by
  obtain ⟨ruleA, lenA, CA, hLenA, hCheck⟩ := TriangleVerifyCheck.exists_checkCert
  obtain ⟨ruleB, lenB, outB, CB, hLenB, hCast⟩ := TriangleVerifyCast.exists_castCert
  let choose (j t : ℕ) : TRule 1 := if t < lenA j then ruleA j else ruleB j
  let len (j : ℕ) := lenA j + lenB j
  let C := CA + CB
  have hlen (j : ℕ) : len j ≤ C * (2 ^ j * j ^ 2) + C := by
    calc
      len j ≤ (CA * (2 ^ j * j ^ 2) + CA) + (CB * (2 ^ j * j ^ 2) + CB) :=
        Nat.add_le_add (hLenA j) (hLenB j)
      _ = _ := by dsimp [C]; ring
  refine ⟨fun j => vSeq (choose j) (len j), len, fun D l => outB D (vDec l),
    4 * (C + 4), ?_, ?_⟩
  · intro j
    exact (hlen j).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  intro j w k R dat hn hbij hInv hstart
  have hD := degreeBound_pos_of_connected w R.hconn hn
  let A := vRun R (ruleA j) (fun i => epCode (dat i))
  obtain ⟨hBitsA, hHomeA, flag, hHand, hSound, hComplete⟩ :=
    hCheck j w k A dat hn hbij hInv (fun _ => rfl)
  have hInitA (i : Fin k) : vDec (R.lt 0 i) = A.lt 0 i ∧ vClk (R.lt 0 i) = 0 := by
    rw [hstart i]
    exact ⟨vDec_phase, vClk_phase⟩
  have hSimA (t : ℕ) (ht : t ≤ lenA j) :
      R.pos t = A.pos t ∧ ∀ i, vDec (R.lt t i) = A.lt t i ∧ vClk (R.lt t i) = t ∧
        (t = 0 ∨ R.lt t i = vEnc t (A.lt t i)) := by
    simpa only [Nat.zero_add] using
      (vSim R A hD 0 (lenA j) rfl hInitA (fun s hs => by
        constructor
        · dsimp [len]; omega
        · simp [choose, hs]) t ht)
  let B := vRun R (ruleB j) (fun i => TriangleVerifyParts.chkCode (dat i) (flag i))
  obtain ⟨hBitsB, hHomeB, hVerdict, hSuccess⟩ :=
    hCast j w k B dat flag hn hbij hInv hSound (fun _ => rfl)
  obtain ⟨hposA, hlightA⟩ := hSimA (lenA j) le_rfl
  have hStartB : R.pos (lenA j) = B.pos 0 :=
    hposA.trans (funext hHomeA)
  have hLightB (i : Fin k) : vDec (R.lt (lenA j) i) = B.lt 0 i ∧ vClk (R.lt (lenA j) i) = lenA j :=
    ⟨(hlightA i).1.trans (hHand i), (hlightA i).2.1⟩
  have hSimB (t : ℕ) (ht : t ≤ lenB j) :
      R.pos (lenA j + t) = B.pos t ∧ ∀ i, vDec (R.lt (lenA j + t) i) = B.lt t i ∧
        vClk (R.lt (lenA j + t) i) = lenA j + t ∧
        (t = 0 ∨ R.lt (lenA j + t) i = vEnc (lenA j + t) (B.lt t i)) :=
    vSim R B hD (lenA j) (lenB j) hStartB hLightB (fun s hs => by
      constructor
      · dsimp [len]; omega
      · simp [choose, show ¬lenA j + s < lenA j by omega]) t ht
  obtain ⟨hposB, hlightB⟩ := hSimB (lenB j) le_rfl
  have hOut (i : Fin k) : outB w.D (vDec (R.lt (len j) i)) = outB w.D (B.lt (lenB j) i) := by
    change outB w.D (vDec (R.lt (lenA j + lenB j) i)) = _
    rw [(hlightB i).1]
  have hL : 1 ≤ Nat.log2 w.n := by
    have hlt : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
    by_contra h
    have hz : Nat.log2 w.n = 0 := by omega
    simp [hz] at hlt
    omega
  have hRaise (b x : ℕ) (hb : b ≤ C) : b * x + b ≤ C * x + C :=
    Nat.add_le_add (Nat.mul_le_mul_right x hb) hb
  have hRaise4 (x : ℕ) : C * x + C ≤ 4 * (C + 4) * x + 4 * (C + 4) :=
    Nat.add_le_add (Nat.mul_le_mul_right x (by omega)) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht i
    by_cases h : t ≤ lenA j
    · rcases (hSimA t h).2 i |>.2.2 with h0 | henc
      · subst h0
        have hb := hBitsA 0 (Nat.zero_le _) i
        rw [hstart i]
        change Nat.size (A.lt 0 i).reg ≤ _
        exact (hb.trans (hRaise CA _ (by dsimp [C]; omega))).trans (hRaise4 _)
      · rw [henc]
        exact vEnc_size hD hL (ht.trans (hlen j))
          ((hBitsA t h i).trans (hRaise CA _ (by dsimp [C]; omega)))
    · have hs : t - lenA j ≤ lenB j := by dsimp [len] at ht; omega
      have he : lenA j + (t - lenA j) = t := by omega
      have hl := (hSimB (t - lenA j) hs).2 i
      rw [he] at hl
      rcases hl.2.2 with h0 | henc
      · omega
      · rw [henc]
        exact vEnc_size hD hL (ht.trans (hlen j))
          ((hBitsB _ hs i).trans (hRaise CB _ (by dsimp [C]; omega)))
  · intro i
    exact (congrFun hposB i).trans (hHomeB i)
  · rcases hVerdict with hNone | ⟨par, nch, hSpan, hSome⟩
    · exact Or.inl (fun i => (hOut i).trans (hNone i))
    · exact Or.inr ⟨par, nch, hSpan, fun i => (hOut i).trans (hSome i)⟩
  · intro h hlead i hout
    exact hSuccess (hComplete h hlead) i ((hOut i).symm.trans hout)

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochVerify
