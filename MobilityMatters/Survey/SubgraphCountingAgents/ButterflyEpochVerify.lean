module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochParts
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyCheck
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastGather
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastBroadcast
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastCorrect
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleCastBound

@[expose] public section

/-!
# The verify phase of one butterfly guess epoch: check, convergecast, sides (hub task #2443 split)

[Chand2025Butterfly] Thm 3.5 p. 5, with the size guess `N = 2 ^ j`: from build data satisfying
`EpInv` (leader, depth, parent port) at dispersed homes, check every node against all its
neighbours, convergecast the AND of the flags to each root with a deadline and broadcast the
root's decision; the verdict is common, and when not `none` it is the parent port and the depth
parity (`side = decide (d % 2 = 1)`) of a `SideTree`; exactly `len j ≤ C·(2^j·j) + C` rounds.
Model: `TriangleEpochVerify.exists_verifyCert` (`TriangleVerifyCheck` with `T = 4·N·B`,
`B = 2j + 2`, and `TriangleVerifyCast`), which is `O(2^j·j)` but states `O(2^j·j²)`, and outputs
child counts.  Keep the depth parity in the register (it is in the build data), output
`(parent port, parity)`, and prove soundness: a root says ok only when its tree is closed under
adjacency, hence spans the connected graph, so the parent ports and depths of `EpInv` form a
`SideTree`.

How the proof goes (hub task #2484):
* `bvCheck`: the check rule `TriangleVerifyCheck.ckRule (2^j) (2j+2) (4·2^j·(2j+2))` of
  `TriangleVerifyCheck.exists_checkCert`, re-proved here with its explicit length
  `4·2^j·(2j+2) + 1 = O(2^j·j)` (the proof is copied; that theorem hides the length).
* `bvCast`: the convergecast/broadcast rule `TriangleCastSlot.castRule` (length `4·2^j + 1`)
  with the output `bvOut`, which reads the verdict of `TriangleCastSlot.castOut` and the depth
  parity from the build code the cast register keeps (`bvOut_light`).  When every root says ok,
  every agent has data (`cast_broadcast_run`), so the build depths and parent ports of `EpInv`
  form a `SideTree` (the unique root comes from the `SpanTree` of `cast_forest_correct`).
* `exists_bverifyCert`: the two phases in sequence (the gluing of
  `TriangleEpochVerify.exists_verifyCert`, copied, with the bound `2^j·j`).

| source | Lean name | status |
|---|---|---|
| Thm 3.5 p. 5, verify phase | `exists_bverifyCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochVerify

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochParts

/-! ## The check phase with its explicit length -/

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyParts in
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleVerifyCheck in
/-- The check phase (`TriangleVerifyCheck.exists_checkCert`, proof copied) with the length
`4·2^j·(2j+2) + 1 ≤ 600·(2^j·j) + 600`. -/
private theorem bvCheck :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ) (C : ℕ),
      (∀ j, len j ≤ C * (2 ^ j * j) + C) ∧ TriangleVerifyParts.CheckCert rule len C := by
  refine ⟨fun j => ckRule (2 ^ j) (2 * j + 2) (4 * (2 ^ j * (2 * j + 2))),
    fun j => 4 * (2 ^ j * (2 * j + 2)) + 1, 600, fun j => ?_, ?_⟩
  · show 4 * (2 ^ j * (2 * j + 2)) + 1 ≤ 600 * (2 ^ j * j) + 600
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have h1 : 2 ^ j ≤ 2 ^ j * j := Nat.le_mul_of_pos_right _ hj
      have h2 : 2 ^ j * (2 * j + 2) = 2 * (2 ^ j * j) + 2 * 2 ^ j := by ring
      omega
  · unfold CheckCert
    refine ⟨fun j => ?_, ?_⟩
    · show 4 * (2 ^ j * (2 * j + 2)) + 1 ≤ 600 * (2 ^ j * j ^ 2) + 600
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · norm_num
      · have h1 : 2 * j + 2 ≤ 4 * j ^ 2 := by nlinarith
        have h2 : 2 ^ j * (2 * j + 2) ≤ 2 ^ j * (4 * j ^ 2) := Nat.mul_le_mul_left _ h1
        have h3 : 2 ^ j * (4 * j ^ 2) = 4 * (2 ^ j * j ^ 2) := by ring
        omega
    intro j w k R dat hn hbij hinv h0
    dsimp only
    have hD : 0 < w.D := TriangleDiscovery.D_pos w R.hconn hn
    let e : Fin k ≃ Fin w.n := Equiv.ofBijective (R.pos 0) hbij
    let X : Ctx := ⟨w, k, e, R.lab, fun i => TriangleEpochParts.epCode (dat i), hD, 2 ^ j,
      2 * j + 2⟩
    have h0l : ∀ i, R.lt 0 i = X.LF 0 i := fun i => by rw [h0 i]; simp [X, Ctx.LF]
    have hrun := X.run (4 * (2 ^ j * (2 * j + 2))) R (fun i => rfl) h0l
    have hT := hrun _ le_rfl
    have hTe : (4 * (2 ^ j * (2 * j + 2))) % 2 = 0 := by omega
    have hdiv : 4 * (2 ^ j * (2 * j + 2)) / 2 = 2 * (2 ^ j * (2 * j + 2)) := by omega
    have hpT : ∀ i, X.posF (4 * (2 ^ j * (2 * j + 2))) i = X.e i := fun i => by
      simp [Ctx.posF, hTe]
    let flag : Fin k → Bool := fun i => X.flagF i (2 * (2 ^ j * (2 * j + 2))) &&
      decide (∀ q < w.G.degree (e i), (X.maskF i (2 * (2 ^ j * (2 * j + 2)))).testBit q = true)
    have hfin : ∀ i, R.pos (4 * (2 ^ j * (2 * j + 2)) + 1) i = R.pos 0 i ∧
        R.lt (4 * (2 ^ j * (2 * j + 2)) + 1) i =
          TrianglePhases.phaseLight w.D (chkCode (dat i) (flag i)) (some (R.lab i)) := by
      intro i
      have hpf : R.pos (4 * (2 ^ j * (2 * j + 2))) = X.posF _ := funext hT.1
      have hlf : R.lt (4 * (2 ^ j * (2 * j + 2))) = X.LF _ := funext hT.2
      have hk := X.key (4 * (2 ^ j * (2 * j + 2))) (4 * (2 ^ j * (2 * j + 2))) i
      refine ⟨?_, ?_⟩
      · rw [(R.hstep _ i).1, hpf, hlf]
        beta_reduce
        rw [hk, hpT]
        simp [core, tStepTo]
        rfl
      · rw [(R.hstep _ i).2, hpf, hlf]
        beta_reduce
        rw [hk, hpT, Ctx.label_LF]
        simp only [core, ite_true, TrianglePhases.phaseLight, chkCode, hdiv]
        rfl
    have hLg : 1 ≤ Nat.log2 w.n := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
    have hcode : ∀ i, TriangleEpochParts.epCode (dat i) <
        2 ^ (16 * (w.D + Nat.log2 w.n) + 16) :=
      fun i => Nat.size_le.mp (epCode_size_le w (R.pos 0) R.lab dat hinv R.hkn R.hlabk i)
    have hX1 : w.D ≤ w.D * (j + Nat.log2 w.n) := Nat.le_mul_of_pos_right _ (by omega)
    have hX2 : j + Nat.log2 w.n ≤ w.D * (j + Nat.log2 w.n) := Nat.le_mul_of_pos_left _ hD
    have hTlt : 4 * (2 ^ j * (2 * j + 2)) < 2 ^ (3 * j + 4) := by
      have h1 : 2 * j + 2 < 2 ^ (2 * j + 2) := Nat.lt_two_pow_self
      have h2 : 2 ^ j * (2 * j + 2) < 2 ^ j * 2 ^ (2 * j + 2) :=
        Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      have h3 : 2 ^ (3 * j + 4) = 4 * (2 ^ j * 2 ^ (2 * j + 2)) := by ring
      omega
    have hup : ∀ {x m m' : ℕ}, x < 2 ^ m → m ≤ m' → x < 2 ^ m' :=
      fun hx hm => lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
    obtain ⟨P, hP⟩ : ∃ P, P = 17 * w.D + 16 * Nat.log2 w.n + 3 * j + 20 := ⟨_, rfl⟩
    have hDP : w.D < 2 ^ P := hup Nat.lt_two_pow_self (by omega)
    have hmask : ∀ i m, X.maskF i m < 2 ^ w.D := X.maskF_lt
    have hretle : ∀ t i, X.retF t i ≤ w.D := X.retF_le
    refine ⟨?_, fun i => (hfin i).1, flag, fun i => (hfin i).2, ?_, ?_⟩
    · intro t ht i
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · rw [h0 i]
        have := epCode_size_le w (R.pos 0) R.lab dat hinv R.hkn R.hlabk i
        simp only [TrianglePhases.phaseLight]
        omega
      · rcases Nat.lt_or_ge t (4 * (2 ^ j * (2 * j + 2)) + 1) with htT | htT
        · rw [(hrun t (by omega)).2 i]
          simp only [Ctx.LF, htp.ne', ite_false, mkL]
          refine le_trans (enc_size (P := P) ?_ ?_ ?_ ?_ ?_) ?_
          · exact hup (show t < 2 ^ (3 * j + 4) by omega) (by omega)
          · exact hup (hcode i) (by omega)
          · exact toNat_lt_pow _ (by omega)
          · exact hup (hmask i _) (by omega)
          · exact lt_of_le_of_lt (hretle t i) hDP
          · omega
        · have htt : t = 4 * (2 ^ j * (2 * j + 2)) + 1 := by omega
          subst htt
          rw [(hfin i).2]
          simp only [TrianglePhases.phaseLight, chkCode]
          have h1 := pair_lt_two_pow (hup (hcode i) (show _ ≤ P by omega))
            (toNat_lt_pow (flag i) (show 1 ≤ P by omega))
          have h2 := Nat.size_le.mpr h1
          omega
    · intro i hf
      have hf' : X.flagF i (2 * (2 ^ j * (2 * j + 2))) = true ∧
          ∀ q < w.G.degree (e i), (X.maskF i (2 * (2 ^ j * (2 * j + 2)))).testBit q = true := by
        simpa [flag] using hf
      obtain ⟨hfl, hall⟩ := hf'
      obtain ⟨hinit, hmatch⟩ := (X.flagF_true i _).mp hfl
      obtain ⟨L, d, p, hdat, hd, -⟩ := initF_true (dat i) hinit
      refine ⟨L, d, p, hdat, hd, fun q hq => ?_⟩
      obtain ⟨s, hs, hh, hsq⟩ := (X.maskF_testBit i q.val _).mp (hall q.val hq)
      refine ⟨X.e.symm (X.tgt s i), ?_, ?_⟩
      · show X.e (X.e.symm (X.tgt s i)) = w.G.nbr (X.e i) q
        rw [Equiv.apply_symm_apply, Ctx.tgt]
        congr 1
        ext
        show s / (2 * X.B) % X.w.D = q.val
        rw [hsq, Nat.mod_eq_of_lt q.isLt]
      · have hm := hmatch s hs hh
        change matchL (TriangleEpochParts.epCode (dat i))
          (TriangleEpochParts.epCode (dat (X.e.symm (X.tgt s i)))) = true at hm
        rw [hdat] at hm
        exact (matchL_some _).mp hm
    · rintro hnN ⟨L, hL⟩ i
      have hkN : k ≤ 2 ^ j := R.hkn ▸ hnN
      have hlabB : ∀ a, R.lab a < 2 ^ (2 * j + 2) := by
        intro a
        have h1 := R.hlabk a
        have h2 : k ^ 2 ≤ 2 ^ j * 2 ^ j := by rw [sq]; exact Nat.mul_le_mul hkN hkN
        have h3 : 2 ^ (2 * j + 2) = 4 * (2 ^ j * 2 ^ j) := by ring
        have h4 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have h5 : 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.le_mul_of_pos_right _ h4
        omega
      have hcd : ∀ a, X.cd a ≠ 0 := fun a => by
        obtain ⟨d, p, h⟩ := hL a
        show TriangleEpochParts.epCode (dat a) ≠ 0
        rw [h]; exact epCode_some_ne p
      obtain ⟨d, p, hdi⟩ := hL i
      have hdk : d < k := depth_lt w hinv hdi
      have hdeg : w.G.degree (e i) ≤ 2 ^ j := (deg_le_n w _).trans hnN
      have hinit : initF X.N (X.cd i) (X.w.G.degree (X.e i)) = true := by
        show initF (2 ^ j) (TriangleEpochParts.epCode (dat i)) (w.G.degree (e i)) = true
        rw [hdi]; exact initF_of (by omega) hdeg
      have hfl : X.flagF i (2 * (2 ^ j * (2 * j + 2))) = true := by
        refine (X.flagF_true i _).mpr ⟨hinit, fun s _ _ => ?_⟩
        show matchL (TriangleEpochParts.epCode (dat i))
          (TriangleEpochParts.epCode (dat (X.e.symm (X.tgt s i)))) = true
        rw [hdi]
        obtain ⟨d', p', h'⟩ := hL (X.e.symm (X.tgt s i))
        exact (matchL_some _).mpr ⟨d', p', h'⟩
      have hall : ∀ q < w.G.degree (e i),
          (X.maskF i (2 * (2 ^ j * (2 * j + 2)))).testBit q = true := by
        intro q hq
        obtain ⟨s, hs, hh, hsq⟩ :=
          X.hit_exists i R.hlab hlabB (hcd i) q hq (show q < 2 ^ j by omega)
        exact (X.maskF_testBit i q _).mpr ⟨s, hs, hh, hsq⟩
      show (X.flagF i _ && decide _) = true
      rw [hfl, Bool.true_and, decide_eq_true_eq]
      exact hall

/-- Sequencing kit (adapted from `TriangleEpochParts`, where it is private): the composed
light carries a marker in the entry slot (port `0`), the round counter and the simulated light
in the register; a start light (entry `none`) is read as round `0`. -/
def bvMark (D : ℕ) : Option (Fin D) := if h : 0 < D then some ⟨0, h⟩ else none

/-- Encode an optional port as a natural number: `none ↦ 0`, `some q ↦ q + 1`. -/
def bvCode {D : ℕ} : Option (Fin D) → ℕ
  | none => 0
  | some q => q.val + 1

/-- Decode a natural number to an optional port: `0` and values above `D` give `none`, otherwise `c - 1`. -/
def bvPort (D c : ℕ) : Option (Fin D) :=
  if c = 0 then none else if h : c - 1 < D then some ⟨c - 1, h⟩ else none

/-- `bvPort` is a left inverse of `bvCode`: decoding an encoded optional port returns it. -/
private theorem bvPort_code {D : ℕ} (p : Option (Fin D)) : bvPort D (bvCode p) = p := by
  cases p <;> simp [bvPort, bvCode]

/-- The code of an optional port is at most the degree bound `D`. -/
private theorem bvCode_le {D : ℕ} (p : Option (Fin D)) : bvCode p ≤ D := by
  cases p with
  | none => exact Nat.zero_le _
  | some q => exact q.isLt

/-- Wrap a light for the sequencing kit: the entry slot holds the marker `bvMark D` (port `0`), the label is kept, and the register stores the round counter `t` paired with the code of the old entry and the old register. -/
def bvEnc {D : ℕ} (t : ℕ) (l : TMem 1 D) : TMem 1 D :=
  ⟨⟨bvMark D, 0⟩, l.label, Nat.pair t (Nat.pair (bvCode l.mem.entry) l.reg)⟩

/-- Unwrap a light produced by `bvEnc`, restoring entry, label and register; a light with entry `none` (a start light) is read as `phaseLight D reg label`. -/
def bvDec {D : ℕ} (l : TMem 1 D) : TMem 1 D :=
  if l.mem.entry = none then phaseLight D l.reg l.label
  else ⟨⟨bvPort D (Nat.unpair (Nat.unpair l.reg).2).1, 0⟩, l.label,
    (Nat.unpair (Nat.unpair l.reg).2).2⟩

/-- The round counter stored in a wrapped light; a light with entry `none` counts as round `0`. -/
def bvClk {D : ℕ} (l : TMem 1 D) : ℕ :=
  if l.mem.entry = none then 0 else (Nat.unpair l.reg).1

/-- For `0 < D` the marker `bvMark D` is not `none`, so wrapped lights are distinguished from start lights. -/
private theorem bvMark_ne {D : ℕ} (hD : 0 < D) : bvMark D ≠ none := by
  simp [bvMark, hD]

/-- For `0 < D`, `bvDec` undoes `bvEnc` for every counter `t` and every light. -/
private theorem bvDec_enc {D : ℕ} (hD : 0 < D) (t : ℕ) (l : TMem 1 D) :
    bvDec (bvEnc t l) = l := by
  obtain ⟨⟨p, d⟩, lab, x⟩ := l
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp [bvDec, bvEnc, bvMark_ne hD, bvPort_code]

/-- For `0 < D`, `bvClk` reads back the counter `t` written by `bvEnc`. -/
private theorem bvClk_enc {D : ℕ} (hD : 0 < D) (t : ℕ) (l : TMem 1 D) :
    bvClk (bvEnc t l) = t := by
  simp [bvClk, bvEnc, bvMark_ne hD]

/-- A start light `phaseLight D x L` is fixed by `bvDec`. -/
private theorem bvDec_phase {D x : ℕ} {L : Option ℕ} :
    bvDec (phaseLight D x L) = phaseLight D x L := by
  simp [bvDec, phaseLight]

/-- A start light `phaseLight D x L` is read as round `0` by `bvClk`. -/
private theorem bvClk_phase {D x : ℕ} {L : Option ℕ} : bvClk (phaseLight D x L) = 0 := by
  simp [bvClk, phaseLight]

/-- `bvDec` preserves the label of a light. -/
private theorem bvDec_label {D : ℕ} (l : TMem 1 D) : (bvDec l).label = l.label := by
  unfold bvDec; split <;> rfl

/-- Replacing the label of `bvEnc t l` equals encoding `l` with the new label (by `rfl`). -/
private theorem bvEnc_relabel {D : ℕ} (t : ℕ) (l : TMem 1 D) (L : Option ℕ) :
    ({ bvEnc t l with label := L } : TMem 1 D) = bvEnc t { l with label := L } := rfl

/-- Mapping a function over the co-located lights of agent `i` equals taking the co-located lights of the pointwise-mapped light assignment. -/
private theorem bvCo {n k D : ℕ} (pos : Fin k → Fin n) (lt : Fin k → TMem 1 D)
    (f : TMem 1 D → TMem 1 D) (i : Fin k) :
    (tCoLights pos lt i).map f = tCoLights pos (fun a => f (lt a)) i := by
  simp only [tCoLights, Multiset.map_map]
  rfl

/-- The sequenced rule: while the stored round counter is below `stop`, decode the light, apply `phaseAt` of that round to the decoded light and decoded co-located lights, and re-encode with counter plus one; from `stop` on, stay with the light unchanged. -/
def bvSeq (phaseAt : ℕ → TRule 1) (stop : ℕ) : TRule 1 :=
  fun D deg rev l co =>
    if bvClk l < stop then
      (bvEnc (bvClk l + 1) (phaseAt (bvClk l) D deg rev (bvDec l) (co.map bvDec)).1,
        (phaseAt (bvClk l) D deg rev (bvDec l) (co.map bvDec)).2)
    else (l, .stay)

/-- Positions and lights after `t` rounds of the rule `phase`, started from `home` and `light`: each agent applies `phase` to its light and co-located lights, moves by `tStepTo`, and keeps its own label. -/
def bvStates {w : GraphAgentInstance} {k : ℕ} (phase : TRule 1)
    (home : Fin k → Fin w.n) (light : Fin k → TMem 1 w.D) :
    ℕ → (Fin k → Fin w.n) × (Fin k → TMem 1 w.D)
  | 0 => (home, light)
  | t + 1 =>
    let (pos, lt) := bvStates phase home light t
    let next := fun i => phase w.D (w.G.degree (pos i)) (w.G.rev (pos i)) (lt i)
      (tCoLights pos lt i)
    (fun i => tStepTo w.G (pos i) (next i).2,
      fun i => { (next i).1 with label := (lt i).label })

/-- Re-run the same agents (homes, labels and graph data of `R`) under another rule `phase`, with start lights `phaseLight` holding the registers `regs`, as a `PhaseRun`. -/
def bvRun {w : GraphAgentInstance} {k : ℕ} {rule : TRule 1}
    (R : PhaseRun rule w k) (phase : TRule 1) (regs : Fin k → ℕ) : PhaseRun phase w k where
  pos t := (bvStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).1
  lt t := (bvStates phase (R.pos 0) (fun i => phaseLight w.D (regs i) (some (R.lab i))) t).2
  hstep := fun _ _ => ⟨rfl, rfl⟩
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 := fun _ => rfl
  hkn := R.hkn
  hconn := R.hconn

/-- Replay a contiguous interval during which the round counter selects the same phase. -/
private theorem bvSim {w : GraphAgentInstance} {k stop : ℕ}
    {phaseAt : ℕ → TRule 1} {phase : TRule 1}
    (R : PhaseRun (bvSeq phaseAt stop) w k) (P : PhaseRun phase w k) (hD : 0 < w.D) (a m : ℕ)
    (hp : R.pos a = P.pos 0)
    (hl : ∀ i, bvDec (R.lt a i) = P.lt 0 i ∧ bvClk (R.lt a i) = a)
    (hphase : ∀ t < m, a + t < stop ∧ phaseAt (a + t) = phase) (t : ℕ) (ht : t ≤ m) :
    R.pos (a + t) = P.pos t ∧ ∀ i, bvDec (R.lt (a + t) i) = P.lt t i ∧
      bvClk (R.lt (a + t) i) = a + t ∧ (t = 0 ∨ R.lt (a + t) i = bvEnc (a + t) (P.lt t i)) := by
  induction t with
  | zero => exact ⟨hp, fun i => ⟨(hl i).1, (hl i).2, Or.inl rfl⟩⟩
  | succ t ih =>
    obtain ⟨hpos, hlight⟩ := ih (by omega)
    obtain ⟨hstop, hselect⟩ := hphase t (by omega)
    have hdec : (fun a' => bvDec (R.lt (a + t) a')) = P.lt t :=
      funext fun a' => (hlight a').1
    have hsame (i : Fin k) :
        bvSeq phaseAt stop w.D (w.G.degree (R.pos (a + t) i))
          (w.G.rev (R.pos (a + t) i)) (R.lt (a + t) i)
          (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        (bvEnc (a + t + 1) (phase w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).1,
          (phase w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).2) := by
      simp only [bvSeq, (hlight i).2.1, hstop, ↓reduceIte, bvCo, hdec, (hlight i).1, hselect,
        hpos]
    have hlab (i : Fin k) : (R.lt (a + t) i).label = (P.lt t i).label := by
      rw [← (hlight i).1, bvDec_label]
    have hnext (i : Fin k) : R.lt (a + (t + 1)) i = bvEnc (a + (t + 1)) (P.lt (t + 1) i) := by
      rw [show a + (t + 1) = a + t + 1 by omega, (R.hstep (a + t) i).2, hsame i,
        bvEnc_relabel, hlab i, (P.hstep t i).2]
    refine ⟨funext fun i => ?_, fun i => ?_⟩
    · rw [show a + (t + 1) = a + t + 1 by omega, (R.hstep (a + t) i).1, hsame i, hpos]
      exact (P.hstep t i).1.symm
    · rw [hnext i]
      exact ⟨bvDec_enc hD _ _, bvClk_enc hD _ _, Or.inr rfl⟩


/-- Register size of a wrapped light: if `1 ≤ D`, `1 ≤ L`, the counter `t ≤ C·(2^j·j²) + C` and the old register has size at most `C·(D·(j+L)) + C`, then `(bvEnc t l).reg` has size at most `4·(C+4)·(D·(j+L)) + 4·(C+4)`. -/
private theorem bvEnc_size {C D j L t : ℕ} {l : TMem 1 D} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (ht : t ≤ C * (2 ^ j * j ^ 2) + C)
    (hx : Nat.size l.reg ≤ C * (D * (j + L)) + C) :
    Nat.size (bvEnc t l).reg ≤ 4 * (C + 4) * (D * (j + L)) + 4 * (C + 4) := by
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
  have hentry : bvCode l.mem.entry < 2 ^ p :=
    (bvCode_le _).trans_lt
      (Nat.lt_two_pow_self.trans_le (pow_mono D (by rw [hp]; omega)))
  have hreg : l.reg < 2 ^ p :=
    Nat.size_le.mp (hx.trans (by change C * X + C ≤ p; rw [hp]; omega))
  have hsize : Nat.size (bvEnc t l).reg ≤ 2 * (2 * p) := by
    apply Nat.size_le.mpr
    change Nat.pair t (Nat.pair (bvCode l.mem.entry) l.reg) < 2 ^ (2 * (2 * p))
    apply pair_lt_two_pow _ (pair_lt_two_pow hentry hreg)
    exact htime.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2 * (2 * p) := hsize
    _ = _ := by dsimp [p, X]; ring


/-! ## The convergecast/broadcast phase with the side output -/

/-- The verify output: the verdict of `castOut` with the parity of the depth stored in the
build code that the cast register keeps. -/
def bvOut (D : ℕ) (l : TMem 1 D) : Option (Option (Fin D) × Bool) :=
  match TriangleCastSlot.castOut D l with
  | none => none
  | some (p, _) => some (p, decide
      ((((TriangleCastSlot.castDepthPort (Nat.unpair l.reg).1).map Prod.fst).getD 0) % 2 = 1))

/-- The depth parity of build data (`false` without data). -/
def bvParity {D : ℕ} (x : EpData D) : Bool :=
  decide (((TriangleCastSlot.castDepth x).getD 0) % 2 = 1)

/-- The depth read from the register of a cast light (via `castDepthPort`) is the build depth `castDepth dat`, for any round, cast state, label and entry. -/
private theorem bvDepth_light {D : ℕ} (dat : EpData D) (t : ℕ)
    (s : TriangleCastSlot.CastState) (lab : Option ℕ) (e : Option (Fin D)) :
    (TriangleCastSlot.castDepthPort
        (Nat.unpair (TriangleCastSlot.castLight dat t s lab e).reg).1).map Prod.fst =
      TriangleCastSlot.castDepth dat := by
  rcases dat with _ | ⟨L, d, p⟩
  · simp [TriangleCastSlot.castLight, TriangleCastSlot.castReg, phaseLight,
      TriangleCastSlot.castDepthPort, epCode, TriangleCastSlot.castDepth, Nat.unpair_pair]
  · simp [TriangleCastSlot.castLight, TriangleCastSlot.castReg, phaseLight,
      TriangleCastSlot.castDepthPort, epCode, TriangleCastSlot.castDepth, Nat.unpair_pair]

/-- The output of a cast light: `bvOut` gives `some (castPar dat, bvParity dat)` when the cast state is ok and `none` otherwise. -/
private theorem bvOut_light {D : ℕ} (dat : EpData D) (t : ℕ)
    (s : TriangleCastSlot.CastState) (lab : Option ℕ) (e : Option (Fin D)) :
    bvOut D (TriangleCastSlot.castLight dat t s lab e) =
      (if s.ok then some (TriangleCastSlot.castPar dat, bvParity dat) else none) := by
  have h1 := TriangleCastSlot.cast_out_light dat t s lab e
  have h2 := bvDepth_light dat t s lab e
  unfold bvOut
  rw [h1]
  by_cases hs : s.ok
  · simp only [hs, ↓reduceIte, h2, bvParity]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]

/-- The contract of the convergecast/broadcast phase with the side output (the analogue of
`TriangleVerifyParts.CastCert`). -/
def BCastCert (rule : ℕ → TRule 1) (len : ℕ → ℕ)
    (out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)) (C : ℕ) : Prop :=
  ∀ (j : ℕ) (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun (rule j) w k)
    (dat : Fin k → EpData w.D) (flag : Fin k → Bool), 2 ≤ w.n →
    Function.Bijective (R.pos 0) → EpInv w (R.pos 0) R.lab dat →
    TriangleVerifyParts.ChkSound w (R.pos 0) (2 ^ j) dat flag →
    (∀ i, R.lt 0 i =
      phaseLight w.D (TriangleVerifyParts.chkCode (dat i) (flag i)) (some (R.lab i))) →
    (∀ t ≤ len j, ∀ i, Nat.size (R.lt t i).reg ≤ C * (w.D * (j + Nat.log2 w.n)) + C) ∧
    (∀ i, R.pos (len j) i = R.pos 0 i) ∧
    ((∀ i, out w.D (R.lt (len j) i) = none) ∨
      ∃ (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool),
        ButterflyPhases.SideTree w (R.pos 0) par side ∧
          ∀ i, out w.D (R.lt (len j) i) = some (par i, side i)) ∧
    ((∀ i, flag i = true) → ∀ i, out w.D (R.lt (len j) i) ≠ none)

/-- The convergecast/broadcast phase (`TriangleVerifyCast.exists_castCert`, re-run with the
output `bvOut`): a common verdict, a `SideTree` when not `none`. -/
private theorem bvCast :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ)
      (out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)) (C : ℕ),
      (∀ j, len j ≤ C * (2 ^ j * j) + C) ∧ BCastCert rule len out C := by
  refine ⟨TriangleCastSlot.castRule, TriangleCastSlot.castLen, bvOut, 128, ?_, ?_⟩
  · intro j
    unfold TriangleCastSlot.castLen
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
    · have h1 : 2 ^ j ≤ 2 ^ j * j := Nat.le_mul_of_pos_right _ hj
      omega
  · intro j w k R dat flag hn hbij hinv hchk h0
    obtain ⟨s, hgFrames, hh, hs, hS, hup⟩ :=
      TriangleCastGather.cast_gather_run R dat flag hbij hinv h0
    obtain ⟨final, hbFrames, hhome, hfinal, hcounts, hdown⟩ :=
      TriangleCastBroadcast.cast_broadcast_run R dat s hbij hinv hh hs (fun i => (hS i).2.1)
    have hD := TriangleCastBound.cast_degree_pos w R.hconn hn
    have hmem (t : ℕ) (ht : t ≤ TriangleCastSlot.castLen j) (i : Fin k) :
        Nat.size (R.lt t i).reg ≤ 128 * (w.D * (j + Nat.log2 w.n)) + 128 := by
      have hframe : ∃ m e, TriangleCastSlot.CastFrame R dat t m e ∧ ∀ a, (m a).count ≤ k := by
        by_cases hg : t ≤ 2 * 2 ^ j
        · exact hgFrames t hg
        · obtain ⟨m, e, hf, hc⟩ := hbFrames t (Nat.lt_of_not_ge hg) ht
          exact ⟨m, e, hf, fun a => (hc a).trans_le (hS a).1⟩
      obtain ⟨m, e, hf, hc⟩ := hframe
      rw [hf i]
      change Nat.size (TriangleCastSlot.castReg (epCode (dat i)) t (m i)) ≤ _
      exact TriangleCastBound.cast_register_bound j w.D w.n t _ (m i).count (m i).acc (m i).ok
        hD hn ht ((hc i).trans (Nat.le_of_eq R.hkn))
        (TriangleVerifyParts.epCode_size_le w (R.pos 0) R.lab dat hinv R.hkn R.hlabk i)
    obtain ⟨hcommon, hcomplete⟩ :=
      TriangleCastCorrect.cast_forest_correct w (R.pos 0) R.lab dat flag (fun i => (s i).acc)
        (fun i => (final i).ok) (fun i => (s i).count) hn R.hconn hbij R.hlab hinv hchk
        (fun i => (hS i).2.2)
        (by
          intro i L d p hd hlt
          obtain ⟨ha, hc⟩ := hup i L d p hd hlt
          refine ⟨ha, hc.trans ?_⟩
          rfl) hdown
    have hout (i : Fin k) :
        bvOut w.D (R.lt (TriangleCastSlot.castLen j) i) =
          (if (final i).ok then some (TriangleCastSlot.castPar (dat i), bvParity (dat i))
            else none) := by
      rw [hfinal i, bvOut_light]
    refine ⟨hmem, fun i => congrFun hhome i, ?_, ?_⟩
    · rcases hcommon with hnone | ⟨htree, hall⟩
      · exact Or.inl (fun i => by simp [hout i, hnone i])
      · refine Or.inr ⟨fun i => TriangleCastSlot.castPar (dat i), fun i => bvParity (dat i),
          ?_, fun i => by simp [hout i, hall i]⟩
        have hsome (i : Fin k) : ∃ L d p, dat i = some (L, d, p) := by
          obtain ⟨L, d, p, r, hi, -⟩ := (hdown i).mp (hall i)
          exact ⟨L, d, p, hi⟩
        refine ⟨⟨fun i => (TriangleCastSlot.castDepth (dat i)).getD 0, fun i => ?_⟩, htree.2.1⟩
        obtain ⟨L, d, p, hi⟩ := hsome i
        obtain ⟨h1, -, h3⟩ := hinv i L d p hi
        refine ⟨rfl, ?_, ?_⟩
        · simpa [TriangleCastSlot.castPar, TriangleCastSlot.castDepth, hi] using h1
        · intro q hq
          have hq' : p = some q := by
            simpa [TriangleCastSlot.castPar, hi] using hq
          obtain ⟨hlt, i', hi', p', hd'⟩ := h3 q hq'
          refine ⟨hlt, i', hi', ?_⟩
          have hd0 : d ≠ 0 := fun hz => by rw [h1.mpr hz] at hq'; simp at hq'
          simp only [TriangleCastSlot.castDepth, hi, hd', Option.map_some, Option.getD_some]
          omega
    · intro hf i
      simp [hout, hcomplete hf i]

/-- A linear-in-`2^j·j` bound weakens to `C·(2^j·j²) + C` (since `j ≤ j²`). -/
private theorem bvLen_sq (C j : ℕ) : C * (2 ^ j * j) + C ≤ C * (2 ^ j * j ^ 2) + C := by
  have h : j ≤ j ^ 2 := by
    rcases Nat.eq_zero_or_pos j with h0 | hp
    · simp [h0]
    · rw [sq]; exact Nat.le_mul_of_pos_left j hp
  exact Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.mul_le_mul_left _ h)) C

/-- **The verify phase** ([Chand2025Butterfly] Thm 3.5 p. 5): a sound common verdict carrying the
parent port and side, within `len j ≤ C·(2^j·j) + C` rounds. -/
theorem exists_bverifyCert :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ)
      (out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)) (C : ℕ),
      BVerifyCert rule len out C := by
  obtain ⟨ruleA, lenA, CA, hLenA, -, hCheck⟩ := bvCheck
  obtain ⟨ruleB, lenB, outB, CB, hLenB, hCast⟩ := bvCast
  let choose (j t : ℕ) : TRule 1 := if t < lenA j then ruleA j else ruleB j
  let len (j : ℕ) := lenA j + lenB j
  let C := CA + CB
  have hlen (j : ℕ) : len j ≤ C * (2 ^ j * j) + C := by
    calc
      len j ≤ (CA * (2 ^ j * j) + CA) + (CB * (2 ^ j * j) + CB) :=
        Nat.add_le_add (hLenA j) (hLenB j)
      _ = _ := by dsimp [C]; ring
  refine ⟨fun j => bvSeq (choose j) (len j), len, fun D l => outB D (bvDec l),
    4 * (C + 4), ?_, ?_⟩
  · intro j
    exact (hlen j).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega))
  intro j w k R dat hn hbij hInv hstart
  have hD := degreeBound_pos_of_connected w R.hconn hn
  let A := bvRun R (ruleA j) (fun i => epCode (dat i))
  obtain ⟨hBitsA, hHomeA, flag, hHand, hSound, hComplete⟩ :=
    hCheck j w k A dat hn hbij hInv (fun _ => rfl)
  have hInitA (i : Fin k) : bvDec (R.lt 0 i) = A.lt 0 i ∧ bvClk (R.lt 0 i) = 0 := by
    rw [hstart i]
    exact ⟨bvDec_phase, bvClk_phase⟩
  have hSimA (t : ℕ) (ht : t ≤ lenA j) :
      R.pos t = A.pos t ∧ ∀ i, bvDec (R.lt t i) = A.lt t i ∧ bvClk (R.lt t i) = t ∧
        (t = 0 ∨ R.lt t i = bvEnc t (A.lt t i)) := by
    simpa only [Nat.zero_add] using
      (bvSim R A hD 0 (lenA j) rfl hInitA (fun s hs => by
        constructor
        · dsimp [len]; omega
        · simp [choose, hs]) t ht)
  let B := bvRun R (ruleB j) (fun i => TriangleVerifyParts.chkCode (dat i) (flag i))
  obtain ⟨hBitsB, hHomeB, hVerdict, hSuccess⟩ :=
    hCast j w k B dat flag hn hbij hInv hSound (fun _ => rfl)
  obtain ⟨hposA, hlightA⟩ := hSimA (lenA j) le_rfl
  have hStartB : R.pos (lenA j) = B.pos 0 :=
    hposA.trans (funext hHomeA)
  have hLightB (i : Fin k) : bvDec (R.lt (lenA j) i) = B.lt 0 i ∧ bvClk (R.lt (lenA j) i) = lenA j :=
    ⟨(hlightA i).1.trans (hHand i), (hlightA i).2.1⟩
  have hSimB (t : ℕ) (ht : t ≤ lenB j) :
      R.pos (lenA j + t) = B.pos t ∧ ∀ i, bvDec (R.lt (lenA j + t) i) = B.lt t i ∧
        bvClk (R.lt (lenA j + t) i) = lenA j + t ∧
        (t = 0 ∨ R.lt (lenA j + t) i = bvEnc (lenA j + t) (B.lt t i)) :=
    bvSim R B hD (lenA j) (lenB j) hStartB hLightB (fun s hs => by
      constructor
      · dsimp [len]; omega
      · simp [choose, show ¬lenA j + s < lenA j by omega]) t ht
  obtain ⟨hposB, hlightB⟩ := hSimB (lenB j) le_rfl
  have hOut (i : Fin k) : outB w.D (bvDec (R.lt (len j) i)) = outB w.D (B.lt (lenB j) i) := by
    change outB w.D (bvDec (R.lt (lenA j + lenB j) i)) = _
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
        exact bvEnc_size hD hL ((ht.trans (hlen j)).trans (bvLen_sq C j))
          ((hBitsA t h i).trans (hRaise CA _ (by dsimp [C]; omega)))
    · have hs : t - lenA j ≤ lenB j := by dsimp [len] at ht; omega
      have he : lenA j + (t - lenA j) = t := by omega
      have hl := (hSimB (t - lenA j) hs).2 i
      rw [he] at hl
      rcases hl.2.2 with h0 | henc
      · omega
      · rw [henc]
        exact bvEnc_size hD hL ((ht.trans (hlen j)).trans (bvLen_sq C j))
          ((hBitsB _ hs i).trans (hRaise CB _ (by dsimp [C]; omega)))
  · intro i
    exact (congrFun hposB i).trans (hHomeB i)
  · rcases hVerdict with hNone | ⟨par, nch, hSpan, hSome⟩
    · exact Or.inl (fun i => (hOut i).trans (hNone i))
    · exact Or.inr ⟨par, nch, hSpan, fun i => (hOut i).trans (hSome i)⟩
  · intro h hlead i hout
    exact hSuccess (hComplete h hlead) i ((hOut i).symm.trans hout)

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochVerify
