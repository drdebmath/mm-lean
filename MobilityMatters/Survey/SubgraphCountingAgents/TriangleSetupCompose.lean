module

public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.Helpers19
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.PhaseTag

@[expose] public section

/-!
# compose the tree and width phases into the setup certificate

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV (sequential phases) | `setupCert_of_phases` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupCompose

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.PhaseTag

/-- The tree phase hands off in a stationary round. Width runs thereafter. -/
def setupRule (rules : Bool → TRule 1)
    (next : Bool → ∀ D, TMem 1 D → Option ℕ) : TRule 1 :=
  fun D degree rev l others =>
    let tag := tagOf l
    match next tag D (projected l) with
    | some reg => (tagged true (phaseLight D reg l.label), .stay)
    | none =>
      let result := rules tag D degree rev (projected l) (others.map projected)
      (tagged tag result.1, result.2)

/-- Readiness of the composed setup rule: a light is ready only in the width phase (tag `true`), and then exactly when the width phase's `ready` holds on the projected light; tree-phase lights are never ready. -/
def setupReady (ready : ∀ D, TMem 1 D → Option ℕ) (D : ℕ)
    (l : TMem 1 D) : Option ℕ :=
  if tagOf l then ready D (projected l) else none

open MobilityMatters.Assemble.GraphAgents in
/-- The composed rule simulates one phase. If at round `a` the composed run `R` has the positions of run `P` of `rules tag` and its lights are `P`'s lights tagged with `tag`, and `next tag` returns `none` on all of `P`'s lights before round `t`, then at round `a + t` the run `R` still has `P`'s positions and `P`'s lights tagged with `tag`. -/
private theorem simulatePhase {w : GraphAgentInstance} {k : ℕ}
    {rules : Bool → TRule 1} {next : Bool → ∀ D, TMem 1 D → Option ℕ}
    (R : PhaseRun (setupRule rules next) w k) (tag : Bool)
    (P : PhaseRun (rules tag) w k) (a : ℕ)
    (hp : R.pos a = P.pos 0)
    (hl : R.lt a = fun i => tagged tag (P.lt 0 i))
    (t : ℕ) (hready : ∀ s < t, ∀ i, next tag w.D (P.lt s i) = none) :
    R.pos (a + t) = P.pos t ∧ R.lt (a + t) = fun i => tagged tag (P.lt t i) := by
  induction t with
  | zero => exact ⟨hp, hl⟩
  | succ t ih =>
    obtain ⟨hpos, hlight⟩ := ih (fun s hs => hready s (by omega))
    have hstep := fun i => R.hstep (a + t) i
    have hsame (i : Fin k) :
        setupRule rules next w.D (w.G.degree (R.pos (a + t) i))
          (w.G.rev (R.pos (a + t) i)) (R.lt (a + t) i)
          (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        let result := rules tag w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
          (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)
        (tagged tag result.1, result.2) := by
      rw [hpos, hlight]
      simp [setupRule, tagOf_tagged, projected_coLights, projected_tagged,
        hready t (Nat.lt_succ_self t) i]
    constructor
    · funext i
      rw [Nat.add_succ, (hstep i).1, hsame i, hpos]
      exact (P.hstep t i).1.symm
    · funext i
      rw [Nat.add_succ, (hstep i).2, hsame i, hlight, (P.hstep t i).2]
      rfl

open MobilityMatters.Assemble.GraphAgents in
/-- Handoff round: if at round `t` all lights of the composed run carry tag `false` (tree phase) and `next false` returns register `reg i` on each projected light, then in round `t + 1` no robot moves and each light becomes the width-phase light `phaseLight` with register `reg i` and the same label, tagged `true`. -/
private theorem handoff {w : GraphAgentInstance} {k : ℕ}
    {rules : Bool → TRule 1} {next : Bool → ∀ D, TMem 1 D → Option ℕ}
    (R : PhaseRun (setupRule rules next) w k)
    {t : ℕ} {lt : Fin k → TMem 1 w.D} (reg : Fin k → ℕ)
    (hl : R.lt t = fun i => tagged false (lt i))
    (hr : ∀ i, next false w.D (lt i) = some (reg i)) :
    R.pos (t + 1) = R.pos t ∧
      R.lt (t + 1) = fun i => tagged true (phaseLight w.D (reg i) (lt i).label) := by
  have hs (i : Fin k) :
      setupRule rules next w.D (w.G.degree (R.pos t i))
        (w.G.rev (R.pos t i)) (R.lt t i) (tCoLights (R.pos t) (R.lt t) i) =
      (tagged true (phaseLight w.D (reg i) (lt i).label), .stay) := by
    rw [hl]
    simp only [setupRule, tagOf_tagged, projected_tagged, hr]
    rfl
  constructor
  · funext i
    rw [(R.hstep t i).1, hs i]
    rfl
  · funext i
    rw [(R.hstep t i).2, hs i, hl]
    rfl

/-- Conditional composition for [Chand2026Triangle] §IV, with one stationary
round to initialize the width phase at the dispersed tree homes. -/
theorem setupCert_of_phases :
    (∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ), TreeCert rule ready C) →
    (∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ), WidthCert rule ready C) →
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ), SetupCert rule ready C := by
  rintro ⟨tree, treeReady, Ct, ht⟩ ⟨width, widthReady, Cw, hw⟩
  let rules : Bool → TRule 1 := fun tag => if tag then width else tree
  let next : Bool → ∀ D, TMem 1 D → Option ℕ :=
    fun tag D l => if tag then none else treeReady D l
  let C := Ct + Cw + 1
  refine ⟨setupRule rules next, setupReady widthReady, C, ?_⟩
  intro w k R hn hzero
  let T := startPhase R (rules false) (R.pos 0) (fun _ => 0)
  have hT : TreeCert (rules false) treeReady Ct := ht
  obtain ⟨bt, s, hsTime, par, nch, hbij, htree, hsBefore, hsReady⟩ :=
    hT w k T hn (fun _ => rfl)
  have simT (t : ℕ) (hts : t ≤ s) :
      R.pos t = T.pos t ∧ R.lt t = fun i => tagged false (T.lt t i) := by
    simpa only [Nat.zero_add] using
      simulatePhase R false T 0 rfl (funext fun i => hzero i) t
        (fun u hu i => hsBefore u (by omega) i)
  have atT := simT s le_rfl
  let reg := fun i => treeCode (par i) (nch i)
  have passT := handoff R reg atT.2 hsReady
  let a := s + 1
  let W := startPhase R (rules true) (T.pos s) reg
  have hW : WidthCert (rules true) widthReady Cw := hw
  obtain ⟨bw, d, hdTime, B, hB, hdHome, hdBefore, hdReady⟩ :=
    hW w k W par nch hn hbij htree (fun _ => rfl)
  have simW (t : ℕ) :=
    simulatePhase R true W a (passT.1.trans atT.1)
      (passT.2.trans (funext fun i => by rw [phaseRun_label T s i]; rfl)) t
      (fun _ _ _ => rfl)
  have memLe (c : ℕ) (hc : c + 1 ≤ C) :
      c * (w.D * Nat.log2 w.n) + c + 1 ≤ C * (w.D * Nat.log2 w.n) + C := by
    have hm := Nat.mul_le_mul_right (w.D * Nat.log2 w.n) (show c ≤ C by omega)
    omega
  refine ⟨?_, a + d, ?_, B, hB, ?_, ?_, ?_⟩
  · intro t i
    by_cases hts : t ≤ s
    · rw [congrFun (simT t hts).2 i]
      exact (size_tagged false _).trans
        ((Nat.add_le_add_right (bt t i) 1).trans (memLe Ct (by dsimp [C]; omega)))
    · have e := congrFun (simW (t - a)).2 i
      rw [show a + (t - a) = t by dsimp [a]; omega] at e
      rw [e]
      exact (size_tagged true _).trans
        ((Nat.add_le_add_right (bw (t - a) i) 1).trans (memLe Cw (by dsimp [C]; omega)))
  · have hlog : 1 ≤ Nat.log2 w.n := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
    have hsquare : 1 ≤ Nat.log2 w.n ^ 2 := by
      simpa using Nat.pow_le_pow_left hlog 2
    have hnle : w.n ≤ w.n * Nat.log2 w.n ^ 2 := by
      simpa using Nat.mul_le_mul_left w.n hsquare
    have hdTime' := hdTime.trans (Nat.add_le_add_right (Nat.mul_le_mul_left Cw hnle) Cw)
    dsimp [a, C]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  · rw [(simW d).1, funext hdHome]
    exact hbij
  · intro t htr i
    by_cases hts : t ≤ s
    · rw [congrFun (simT t hts).2 i]
      simp [setupReady, tagOf_tagged]
    · have e := congrFun (simW (t - a)).2 i
      have ha : a ≤ t := by dsimp [a]; omega
      rw [Nat.add_sub_of_le ha] at e
      rw [e]
      simpa [setupReady, tagOf_tagged, projected_tagged] using
        hdBefore (t - a) (by omega) i
  · intro i
    rw [congrFun (simW d).2 i]
    simpa [setupReady, tagOf_tagged, projected_tagged] using hdReady i

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupCompose
