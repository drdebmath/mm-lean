module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.EpochCode
public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.Helpers19
public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.TreeEpochArithmetic

@[expose] public section

/-!
# The butterfly setup by doubling size guesses (hub task #2425 split)

[Chand2025Butterfly] Thm 3.5 p. 5 gives the leader, spanning tree and bipartition in
`O(n log λ)` rounds with `λ` known.  Here `n` and `λ` are unknown: the setup runs as epochs
`j = 0, 1, 2, …` with the size guess `N = 2 ^ j`, each of fixed length `len j ≤ C·(2^j·j) + C`
(co-located lights are read whole in one round, so no bit-by-bit factor `j`), with a common
verdict.  `BEpochCert` is the contract of one epoch; `bsetup_of_bepochCert` composes the epochs
until the first success (at the latest `j = ⌈log₂ n⌉`, so `O(n log n)` rounds in total) and fires
`ready = sideCode (par, side)` in one common round.  Modelled on
`TriangleTreeEpochs.EpochCert` / `wave_of_epochCert` (a copy, except for the
light coding and `wStates`, `wPhase`, which both files import from `EpochCode.lean`).

| source | Lean name | status |
|---|---|---|
| one guess epoch (contract) | `BEpochCert` | DEFINED |
| doubling composition | `bsetup_of_bepochCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochs

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.EpochCode
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

/-- The verdict-carrying contract of one guess epoch.  `rule j` is the rule for the size guess
`N = 2 ^ j`; it runs for exactly `len j` rounds (a function of `j` only, never of `n` or `D`)
from zero registers at dispersed homes.  At round `len j` every agent is back at its home and
the verdicts `out` agree: either every agent says `none` (fail), or there is a rooted spanning
tree with sides (`SideTree`) on the homes and every agent's verdict is its parent port and side.
When the guess is large enough (`n ≤ 2 ^ j`) the verdict is never `none`.  Registers stay within
`C·(D·(j + log₂ n)) + C` bits during the epoch. -/
def BEpochCert (rule : ℕ → TRule 1) (len : ℕ → ℕ)
    (out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)) (C : ℕ) : Prop :=
  (∀ j, len j ≤ C * (2 ^ j * j) + C) ∧
  ∀ (j : ℕ) (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun (rule j) w k), 2 ≤ w.n →
    Function.Bijective (R.pos 0) →
    (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
    (∀ t ≤ len j, ∀ i, Nat.size (R.lt t i).reg ≤ C * (w.D * (j + Nat.log2 w.n)) + C) ∧
    (∀ i, R.pos (len j) i = R.pos 0 i) ∧
    ((∀ i, out w.D (R.lt (len j) i) = none) ∨
      ∃ (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool),
        SideTree w (R.pos 0) par side ∧ ∀ i, out w.D (R.lt (len j) i) = some (par i, side i)) ∧
    (w.n ≤ 2 ^ j → ∀ i, out w.D (R.lt (len j) i) ≠ none)

/-! ### Codes: port options, the running light, the final light -/

/-- The final light: the marker and the side code. -/
def wFin (D : ℕ) (L : Option ℕ) (v : Option (Fin D) × Bool) : TMem 1 D :=
  ⟨⟨wMark D, 0⟩, L, sideCode v.1 v.2⟩

/-- When `0 < D` the final light `wFin D L v` has an entry port (the done marker, port `0`), so it is never `none` and is distinguished from every running light. -/
private theorem wFin_ne {D : ℕ} (hD : 0 < D) (L : Option ℕ) (v : Option (Fin D) × Bool) :
    (wFin D L v).mem.entry ≠ none := by
  intro h
  simp [wFin, wMark, hD] at h

/-! ### The composed rule -/

/-- Epochs back to back: while running, step `rule j` on the decoded light; at the end of an
epoch, one stationary round either starts epoch `j + 1` or writes the final light; then stay. -/
def wRule (rule : ℕ → TRule 1) (len : ℕ → ℕ)
    (out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)) : TRule 1 :=
  fun D degree rev l others =>
    if l.mem.entry = none then
      if wK l < len (wJ l) then
        (wEnc (wJ l) (wK l + 1) (rule (wJ l) D degree rev (wDec l) (others.map wDec)).1,
          (rule (wJ l) D degree rev (wDec l) (others.map wDec)).2)
      else
        ((out D (wDec l)).elim (wEnc (wJ l + 1) 0 (phaseLight D 0 l.label)) (wFin D l.label),
          .stay)
    else (l, .stay)

/-- The setup signal: the register once the done marker is set. -/
def wReady (D : ℕ) (l : TMem 1 D) : Option ℕ :=
  if l.mem.entry = none then none else some l.reg

/-- A running light gives no setup signal: `wReady D (wEnc j t l) = none`. -/
private theorem wReady_enc {D : ℕ} (j t : ℕ) (l : TMem 1 D) : wReady D (wEnc j t l) = none := by
  simp only [wReady, wEnc_entry, eq_self, ↓reduceIte]

/-- When `0 < D` the final light signals its side code: `wReady D (wFin D L v) = some (sideCode v.1 v.2)`. -/
private theorem wReady_fin {D : ℕ} (hD : 0 < D) (L : Option ℕ) (v : Option (Fin D) × Bool) :
    wReady D (wFin D L v) = some (sideCode v.1 v.2) := by
  simp [wReady, wFin, wMark, hD]

/-- A running round: for `t < len j`, the composed rule on the running light `wEnc j t l` with co-located lights `co` steps `rule j` on `l` and the decoded `co`, stores the new inner light as `wEnc j (t + 1) _`, and makes the same move as `rule j`. -/
private theorem wRule_run {rule : ℕ → TRule 1} {len : ℕ → ℕ}
    {out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)} {D deg : ℕ} {rev : Fin D → Fin D}
    {j t : ℕ} {l : TMem 1 D} {co : Multiset (TMem 1 D)} (ht : t < len j) :
    wRule rule len out D deg rev (wEnc j t l) co =
      (wEnc j (t + 1) (rule j D deg rev l (co.map wDec)).1,
        (rule j D deg rev l (co.map wDec)).2) := by
  simp only [wRule, wEnc_entry, eq_self, ↓reduceIte, wJ_enc, wK_enc, wDec_wEnc, ht]

/-- A failed verdict round: for `¬ t < len j` and `out D l = none`, the composed rule stays and restarts as `wEnc (j + 1) 0 (phaseLight D 0 l.label)`, the zero-register light of epoch `j + 1` with the same label. -/
private theorem wRule_fail {rule : ℕ → TRule 1} {len : ℕ → ℕ}
    {out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)} {D deg : ℕ} {rev : Fin D → Fin D}
    {j t : ℕ} {l : TMem 1 D} {co : Multiset (TMem 1 D)} (ht : ¬ t < len j)
    (ho : out D l = none) :
    wRule rule len out D deg rev (wEnc j t l) co =
      (wEnc (j + 1) 0 (phaseLight D 0 l.label), .stay) := by
  simp only [wRule, wEnc_entry, eq_self, ↓reduceIte, wJ_enc, wK_enc, wDec_wEnc, ht, ho,
    Option.elim_none, wEnc_label]

/-- A successful verdict round: for `¬ t < len j` and `out D l = some v`, the composed rule stays and writes the final light `wFin D l.label v`. -/
private theorem wRule_done {rule : ℕ → TRule 1} {len : ℕ → ℕ}
    {out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)} {D deg : ℕ} {rev : Fin D → Fin D}
    {j t : ℕ} {l : TMem 1 D} {co : Multiset (TMem 1 D)} {v : Option (Fin D) × Bool}
    (ht : ¬ t < len j) (ho : out D l = some v) :
    wRule rule len out D deg rev (wEnc j t l) co = (wFin D l.label v, .stay) := by
  simp only [wRule, wEnc_entry, eq_self, ↓reduceIte, wJ_enc, wK_enc, wDec_wEnc, ht, ho,
    Option.elim_some, wEnc_label]

/-- When `0 < D` the final light is a fixed point: the composed rule keeps `wFin D L v` and stays, whatever the co-located lights. -/
private theorem wRule_fin {rule : ℕ → TRule 1} {len : ℕ → ℕ}
    {out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)} {D deg : ℕ} {rev : Fin D → Fin D}
    {L : Option ℕ} {v : Option (Fin D) × Bool} {co : Multiset (TMem 1 D)} (hD : 0 < D) :
    wRule rule len out D deg rev (wFin D L v) co = (wFin D L v, .stay) := by
  simp only [wRule, wFin_ne hD, ↓reduceIte]

/-! ### The phase-simulation kit (copied from `TriangleTreeExtract`, private there) -/

/-- Inside epoch `j` the composed run replays the run `P` of `rule j`. -/
private theorem wSim {w : GraphAgentInstance} {k : ℕ} {rule : ℕ → TRule 1} {len : ℕ → ℕ}
    {out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)}
    (R : PhaseRun (wRule rule len out) w k) (j : ℕ) (P : PhaseRun (rule j) w k) (a : ℕ)
    (hp : R.pos a = P.pos 0) (hl : R.lt a = fun i => wEnc j 0 (P.lt 0 i))
    (t : ℕ) (ht : t ≤ len j) :
    R.pos (a + t) = P.pos t ∧ R.lt (a + t) = fun i => wEnc j t (P.lt t i) := by
  induction t with
  | zero => exact ⟨hp, hl⟩
  | succ t ih =>
    obtain ⟨hpos, hlight⟩ := ih (by omega)
    have hlt : t < len j := by omega
    have hsame (i : Fin k) :
        wRule rule len out w.D (w.G.degree (R.pos (a + t) i)) (w.G.rev (R.pos (a + t) i))
          (R.lt (a + t) i) (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        (wEnc j (t + 1) (rule j w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).1,
          (rule j w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
            (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)).2) := by
      simp only [hpos, hlight, wRule_run hlt, wCo]
    constructor
    · funext i
      rw [show a + (t + 1) = a + t + 1 by omega, (R.hstep (a + t) i).1, hsame i, hpos]
      exact (P.hstep t i).1.symm
    · funext i
      rw [show a + (t + 1) = a + t + 1 by omega, (R.hstep (a + t) i).2, hsame i, hlight,
        (P.hstep t i).2]
      rfl

/-- A failed epoch: one stationary round into epoch `j + 1`. -/
private theorem wNext {w : GraphAgentInstance} {k : ℕ} {rule : ℕ → TRule 1} {len : ℕ → ℕ}
    {out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)}
    (R : PhaseRun (wRule rule len out) w k) (j : ℕ) (P : PhaseRun (rule j) w k) (a : ℕ)
    (hl : R.lt a = fun i => wEnc j (len j) (P.lt (len j) i))
    (ho : ∀ i, out w.D (P.lt (len j) i) = none) :
    R.pos (a + 1) = R.pos a ∧
      R.lt (a + 1) = fun i => wEnc (j + 1) 0 (phaseLight w.D 0 (P.lt (len j) i).label) := by
  have hs (i : Fin k) :
      wRule rule len out w.D (w.G.degree (R.pos a i)) (w.G.rev (R.pos a i))
        (R.lt a i) (tCoLights (R.pos a) (R.lt a) i) =
      (wEnc (j + 1) 0 (phaseLight w.D 0 (P.lt (len j) i).label), .stay) := by
    rw [hl]
    exact wRule_fail (lt_irrefl _) (ho i)
  constructor
  · funext i
    rw [(R.hstep a i).1, hs i]
    rfl
  · funext i
    rw [(R.hstep a i).2, hs i, hl]
    try rfl

/-- A successful epoch: one stationary round into the final light. -/
private theorem wDone {w : GraphAgentInstance} {k : ℕ} {rule : ℕ → TRule 1} {len : ℕ → ℕ}
    {out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)}
    (R : PhaseRun (wRule rule len out) w k) (j : ℕ) (P : PhaseRun (rule j) w k) (a : ℕ)
    (hl : R.lt a = fun i => wEnc j (len j) (P.lt (len j) i))
    (v : Fin k → Option (Fin w.D) × Bool) (ho : ∀ i, out w.D (P.lt (len j) i) = some (v i)) :
    R.pos (a + 1) = R.pos a ∧
      R.lt (a + 1) = fun i => wFin w.D (P.lt (len j) i).label (v i) := by
  have hs (i : Fin k) :
      wRule rule len out w.D (w.G.degree (R.pos a i)) (w.G.rev (R.pos a i))
        (R.lt a i) (tCoLights (R.pos a) (R.lt a) i) =
      (wFin w.D (P.lt (len j) i).label (v i), .stay) := by
    rw [hl]
    exact wRule_done (lt_irrefl _) (ho i)
  constructor
  · funext i
    rw [(R.hstep a i).1, hs i]
    rfl
  · funext i
    rw [(R.hstep a i).2, hs i, hl]
    try rfl

/-- After the final round every agent stays and keeps its light. -/
private theorem wStay {w : GraphAgentInstance} {k : ℕ} {rule : ℕ → TRule 1} {len : ℕ → ℕ}
    {out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)}
    (R : PhaseRun (wRule rule len out) w k) (hD : 0 < w.D) (a : ℕ)
    (L : Fin k → Option ℕ) (v : Fin k → Option (Fin w.D) × Bool)
    (hl : R.lt a = fun i => wFin w.D (L i) (v i)) (t : ℕ) :
    R.pos (a + t) = R.pos a ∧ R.lt (a + t) = fun i => wFin w.D (L i) (v i) := by
  induction t with
  | zero => exact ⟨rfl, hl⟩
  | succ t ih =>
    obtain ⟨ihp, ihl⟩ := ih
    have hs (i : Fin k) :
        wRule rule len out w.D (w.G.degree (R.pos (a + t) i)) (w.G.rev (R.pos (a + t) i))
          (R.lt (a + t) i) (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        (wFin w.D (L i) (v i), .stay) := by
      rw [ihl]
      exact wRule_fin hD
    constructor
    · funext i
      rw [show a + (t + 1) = a + t + 1 by omega, (R.hstep (a + t) i).1, hs i]
      exact congrFun ihp i
    · funext i
      rw [show a + (t + 1) = a + t + 1 by omega, (R.hstep (a + t) i).2, hs i, ihl]
      try rfl

/-! ### Epoch boundaries and arithmetic -/

/-- If every epoch length satisfies `len j ≤ C * (2 ^ j * j) + C`, then epochs `0, …, J` with their verdict rounds end by round `C * (J * 2 ^ (J + 1)) + (J + 1) * (C + 1)`: `wStart len (J + 1)` is at most that. -/
private theorem wStart_le (len : ℕ → ℕ) (C : ℕ) (hlen : ∀ j, len j ≤ C * (2 ^ j * j) + C)
    (J : ℕ) : wStart len (J + 1) ≤ C * (J * 2 ^ (J + 1)) + (J + 1) * (C + 1) := by
  induction J with
  | zero =>
    have e : wStart len (0 + 1) = 0 + len 0 + 1 := rfl
    have h0 : len 0 ≤ C := by simpa using hlen 0
    have z : C * (0 * 2 ^ (0 + 1)) = 0 := by simp
    rw [e, z]
    omega
  | succ J ih =>
    have e : wStart len (J + 1 + 1) = wStart len (J + 1) + len (J + 1) + 1 := rfl
    have h1 := hlen (J + 1)
    have h2 : C * (J * 2 ^ (J + 1)) ≤ C * ((J + 1) * 2 ^ (J + 1)) :=
      Nat.mul_le_mul le_rfl (Nat.mul_le_mul (by omega) le_rfl)
    have h3 : C * ((J + 1) * 2 ^ (J + 1 + 1)) =
        C * ((J + 1) * 2 ^ (J + 1)) + C * (2 ^ (J + 1) * (J + 1)) := by ring
    have h4 : (J + 1 + 1) * (C + 1) = (J + 1) * (C + 1) + C + 1 := by ring
    rw [e, h3, h4]
    omega

/-- Time bound: if `1 ≤ L`, `J ≤ L + 1` and `2 ^ L ≤ n`, the round count `C * (J * 2 ^ (J + 1)) + (J + 1) * (C + 1)` of `wStart_le` is at most `(20 * C + 40) * (n * L + D) + (20 * C + 40)`. -/
private theorem w_time (C J L n D : ℕ) (hL : 1 ≤ L) (hJ : J ≤ L + 1) (hn : 2 ^ L ≤ n) :
    C * (J * 2 ^ (J + 1)) + (J + 1) * (C + 1) ≤
      (20 * C + 40) * (n * L + D) + (20 * C + 40) := by
  have hP : 2 ^ (J + 1) ≤ 4 * n := by
    calc 2 ^ (J + 1) ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 * 2 ^ L := by ring
      _ ≤ 4 * n := by omega
  have hA : C * (J * 2 ^ (J + 1)) ≤ C * ((2 * L) * (4 * n)) :=
    Nat.mul_le_mul le_rfl (Nat.mul_le_mul (by omega) hP)
  have hA' : C * ((2 * L) * (4 * n)) = 8 * (C * (n * L)) := by ring
  have hB : (J + 1) * (C + 1) ≤ (3 * L) * (C + 1) := Nat.mul_le_mul (by omega) le_rfl
  have hB' : (3 * L) * (C + 1) = 3 * (C * L) + 3 * L := by ring
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  have hLL : 1 * L ≤ n * L := Nat.mul_le_mul hn1 le_rfl
  have hCL : C * L ≤ C * (n * L) := Nat.mul_le_mul le_rfl (by omega)
  have hgoal : (20 * C + 40) * (n * L + D) =
      20 * (C * (n * L)) + 40 * (n * L) + (20 * C + 40) * D := by ring
  rw [hgoal]
  omega

/-- The side code in terms of the port code: `sideCode p b = Nat.pair (wCode p) (if b then 1 else 0)`. -/
private theorem w_sideCode {D : ℕ} (p : Option (Fin D)) (b : Bool) :
    sideCode p b = Nat.pair (wCode p) (if b then 1 else 0) := by
  cases p <;> rfl

/-- **Doubling composition**: epochs `j = 0, 1, …` until the first common success, then one
stationary round firing `ready = sideCode (par, side)`; total `O(n log n)` rounds. -/
theorem bsetup_of_bepochCert {rule : ℕ → TRule 1} {len : ℕ → ℕ}
    {out : ∀ D, TMem 1 D → Option (Option (Fin D) × Bool)} {C : ℕ}
    (h : BEpochCert rule len out C) :
    ∃ (rule' : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C' : ℕ),
      BSetupCert rule' ready C' := by
  classical
  obtain ⟨hlen, hE⟩ := h
  have hlen2 : ∀ j, len j ≤ C * (2 ^ j * j ^ 2) + C := by
    intro j
    have hj : j ≤ j ^ 2 := by rw [sq]; exact Nat.le_mul_self j
    exact le_trans (hlen j)
      (Nat.add_le_add_right (Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl hj)) C)
  refine ⟨wRule rule len out, wReady, 20 * C + 40, ?_⟩
  intro w k R hn hbij h0
  have hk : k = w.n := R.hkn
  have hE' := fun j => hE j w k (wPhase R (rule j)) hn hbij (fun _ => rfl)
  have hlt : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  have hle : 2 ^ Nat.log2 w.n ≤ w.n := Nat.log2_self_le (by omega)
  unfold budget
  set L := Nat.log2 w.n with hL
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with hz | hz
    · rw [hz] at hlt
      norm_num at hlt
      omega
    · exact hz
  have i0 : Fin k := ⟨0, by omega⟩
  have hsucc : ∃ j, ∃ i, out w.D ((wPhase R (rule j)).lt (len j) i) ≠ none :=
    ⟨L + 1, i0, (hE' (L + 1)).2.2.2 (le_of_lt hlt) i0⟩
  obtain ⟨J, hJs, hJmin⟩ : ∃ J, (∃ i, out w.D ((wPhase R (rule J)).lt (len J) i) ≠ none) ∧
      ∀ j < J, ∀ i, out w.D ((wPhase R (rule j)).lt (len j) i) = none := by
    refine ⟨Nat.find hsucc, Nat.find_spec hsucc, fun j hj i => ?_⟩
    by_contra hne
    exact Nat.find_min hsucc hj ⟨i, hne⟩
  have hJL : J ≤ L + 1 := by
    by_contra hc
    exact (hE' (L + 1)).2.2.2 (le_of_lt hlt) i0 (hJmin (L + 1) (by omega) i0)
  obtain ⟨par, side, hside, hout⟩ : ∃ (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool),
      SideTree w (R.pos 0) par side ∧
        ∀ i, out w.D ((wPhase R (rule J)).lt (len J) i) = some (par i, side i) := by
    rcases (hE' J).2.2.1 with hnone | hsome
    · obtain ⟨i, hi⟩ := hJs
      exact absurd (hnone i) hi
    · exact hsome
  have hD : 0 < w.D := by
    obtain ⟨i1, -, huniq⟩ := hside.2
    have hi2 : ∃ i2 : Fin k, i2 ≠ i1 := by
      by_cases hz : i1 = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, fun e => ?_⟩
        rw [hz] at e
        have e2 := congrArg Fin.val e
        simp at e2
      · exact ⟨⟨0, by omega⟩, fun e => hz e.symm⟩
    obtain ⟨i2, hne⟩ := hi2
    rcases hpi : par i2 with _ | q
    · exact absurd (huniq i2 hpi) hne
    · exact lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hstart : ∀ j ≤ J, R.pos (wStart len j) = R.pos 0 ∧
      R.lt (wStart len j) = fun i => wEnc j 0 ((wPhase R (rule j)).lt 0 i) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨rfl, ?_⟩
      funext i
      show R.lt 0 i = _
      rw [h0 i]
      rfl
    | succ j ih =>
      intro hj
      obtain ⟨hp, hl⟩ := ih (by omega)
      obtain ⟨hp2, hl2⟩ := wSim R j (wPhase R (rule j)) (wStart len j) hp hl (len j) le_rfl
      obtain ⟨hp3, hl3⟩ := wNext R j (wPhase R (rule j)) (wStart len j + len j) hl2
        (hJmin j (by omega))
      refine ⟨?_, ?_⟩
      · show R.pos (wStart len j + len j + 1) = R.pos 0
        rw [hp3, hp2]
        funext i
        exact (hE' j).2.1 i
      · show R.lt (wStart len j + len j + 1) = _
        rw [hl3]
        funext i
        rw [phaseRun_label]
        rfl
  have hin : ∀ j ≤ J, ∀ s ≤ len j, R.pos (wStart len j + s) = (wPhase R (rule j)).pos s ∧
      R.lt (wStart len j + s) = fun i => wEnc j s ((wPhase R (rule j)).lt s i) :=
    fun j hj s hs =>
      wSim R j (wPhase R (rule j)) (wStart len j) (hstart j hj).1 (hstart j hj).2 s hs
  obtain ⟨hpJ, hlJ⟩ := hin J le_rfl (len J) le_rfl
  obtain ⟨hpr, hlr⟩ := wDone R J (wPhase R (rule J)) (wStart len J + len J) hlJ
    (fun i => (par i, side i)) hout
  have hposr : R.pos (wStart len (J + 1)) = R.pos 0 := by
    show R.pos (wStart len J + len J + 1) = R.pos 0
    rw [hpr, hpJ]
    funext i
    exact (hE' J).2.1 i
  have hfin : R.lt (wStart len (J + 1)) =
      fun i => wFin w.D (some (R.lab i)) (par i, side i) := by
    show R.lt (wStart len J + len J + 1) = _
    rw [hlr]
    funext i
    rw [phaseRun_label]
    rfl
  have hafter : ∀ t, wStart len (J + 1) ≤ t →
      R.lt t = fun i => wFin w.D (some (R.lab i)) (par i, side i) := by
    intro t ht
    have := (wStay R hD (wStart len (J + 1)) (fun i => some (R.lab i))
      (fun i => (par i, side i)) hfin (t - wStart len (J + 1))).2
    rwa [show wStart len (J + 1) + (t - wStart len (J + 1)) = t by omega] at this
  refine ⟨?_, wStart len (J + 1), ?_, par, side, hside, fun i => congrFun hposr i, ?_, ?_⟩
  · intro t i
    by_cases ht : t < wStart len (J + 1)
    · obtain ⟨j, hj, s, hs, rfl⟩ := wStart_decomp len J t ht
      rw [(hin j hj s hs).2]
      exact w_size_run C w.D L j s _ _ hL1 hD (le_trans hj hJL) (le_trans hs (hlen2 j))
        (wCode_le _) ((hE' j).1 s hs i)
    · rw [hafter t (by omega)]
      show Nat.size (sideCode (par i) (side i)) ≤ _
      rw [w_sideCode]
      refine w_size_fin C w.D L _ _ w.n hL1 hD (wCode_le _) ?_ hlt
      split <;> omega
  · exact le_trans (wStart_le len C hlen J) (w_time C J L w.n w.D hL1 hJL hle)
  · intro t ht i
    obtain ⟨j, hj, s, hs, rfl⟩ := wStart_decomp len J t ht
    rw [(hin j hj s hs).2]
    exact wReady_enc j s _
  · intro i
    rw [hfin]
    exact wReady_fin hD _ _

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochs
