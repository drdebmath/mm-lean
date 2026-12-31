module

public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.Helpers19
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeWave
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeReport
public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.PhaseTag

@[expose] public section

/-!
# a rooted spanning tree on dispersed homes (hub task #2187)

[Chand2026Triangle] §IV: the second half of the tree phase of the setup.  From one agent on
every node (`Function.Bijective (R.pos 0)`, the homes) with `phaseLight D 0`, one uniform local
rule elects a leader, builds a rooted spanning tree with parent ports and child counts
(`SpanTree`), brings every agent back to its home, and in one common round every agent reports
`treeCode` of its parent port and child count.  No agent knows `n` or the actual maximum degree;
`D` is only an upper bound, so the rule uses the degree of the node it receives and never sweeps
`D` ports.  The register stays within `C·(D·log₂n) + C` bits in every round.

The rule is built from two phase contracts, both subtasks of this task:

* `TriangleTreeWave.exists_treeWave`: the wave — leader, distances, parent ports and child
  counts from the dispersed homes, signalled by `ready = some 0` in one common round in which
  every agent is back at its home and the register holds `Nat.pair (0 or port + 1) children`;
* `TriangleTreeReport.exists_treeReport`: the report — from that stable state, a convergecast of
  the node count and one common round in which every agent is back at its home and `ready`
  carries `treeCode` of its parent port and child count.

The composition uses one bit of the register as the phase tag (`2·reg + tag`) and runs the wave
while the tag is `false`.  In the round where the wave signal fires the rule stays and keeps the
register (the parent port and child count) under the tag `true`, so the report phase starts on
exactly the state the wave produced.  The composed `ready` is the report signal, silent during
the wave and firing once, in one common round, with the tree code.  Registers cost one extra bit,
and the times add, with `C = C_wave + C_report + 2`.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV | `exists_treeWave` (imported, subtask #2206) | PROVED |
| [Chand2026Triangle] §IV | `exists_treeReport` (imported, subtask #2207) | PROVED |
| [Chand2026Triangle] §IV | `exists_treeFromHomes` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeExtract

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
open MobilityMatters.Survey.SubgraphCountingAgents.PhaseTag

/-- The wave runs while the low bit is `false`; the first wave signal keeps the register (the
parent port and child count), tags it, and hands over to the report phase in one stationary
round. -/
def treeRule (rules : Bool → TRule 1)
    (next : Bool → ∀ D, TMem 1 D → Option ℕ) : TRule 1 :=
  fun D degree rev l others =>
    let tag := tagOf l
    match next tag D (projected l) with
    | some _ => (tagged true (phaseLight D (projected l).reg l.label), .stay)
    | none =>
      let result := rules tag D degree rev (projected l) (others.map projected)
      (tagged tag result.1, result.2)

/-- The composed ready signal: silent (`none`) while the tag is `false` (wave running), and once the tag is `true` it is the report phase's `ready` read on the projected (untagged) light. -/
def treeReady (ready : ∀ D, TMem 1 D → Option ℕ) (D : ℕ)
    (l : TMem 1 D) : Option ℕ :=
  if tagOf l then ready D (projected l) else none

/-- Simulation of one phase inside the composed rule. If at round `a` the run `R` is at the positions of `P` at time 0 with the lights of `P` tagged by `tag`, and the phase's `next` signal stays `none` before time `t`, then at round `a + t` the run `R` is at the positions of `P` at time `t` with its lights tagged by `tag`. -/
private theorem simulatePhase {w : GraphAgentInstance} {k : ℕ}
    {rules : Bool → TRule 1} {next : Bool → ∀ D, TMem 1 D → Option ℕ}
    (R : PhaseRun (treeRule rules next) w k) (tag : Bool)
    (P : PhaseRun (rules tag) w k) (a : ℕ)
    (hp : R.pos a = P.pos 0)
    (hl : R.lt a = fun i => tagged tag (P.lt 0 i))
    (t : ℕ) (hready : ∀ s < t, ∀ i, next tag w.D (P.lt s i) = none) :
    R.pos (a + t) = P.pos t ∧ R.lt (a + t) = fun i => tagged tag (P.lt t i) := by
  induction t with
  | zero => exact ⟨hp, hl⟩
  | succ t ih =>
    obtain ⟨hpos, hlight⟩ := ih (fun s hs => hready s (by omega))
    have hsame (i : Fin k) :
        treeRule rules next w.D (w.G.degree (R.pos (a + t) i))
          (w.G.rev (R.pos (a + t) i)) (R.lt (a + t) i)
          (tCoLights (R.pos (a + t)) (R.lt (a + t)) i) =
        let result := rules tag w.D (w.G.degree (P.pos t i)) (w.G.rev (P.pos t i))
          (P.lt t i) (tCoLights (P.pos t) (P.lt t) i)
        (tagged tag result.1, result.2) := by
      rw [hpos, hlight]
      simp [treeRule, tagOf_tagged, projected_coLights, projected_tagged,
        hready t (Nat.lt_succ_self t) i]
    constructor
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).1, hsame i, hpos]
      exact (P.hstep t i).1.symm
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).2, hsame i, hlight, (P.hstep t i).2]
      rfl

/-- The handover round. If at time `t` the lights of `R` are the `false`-tagged `lt` and every agent's wave signal `next false` is `some 0`, then in the next round every agent stays and its light becomes the `true`-tagged `phaseLight` with the same register and label, ready for the report phase. -/
private theorem handoff {w : GraphAgentInstance} {k : ℕ}
    {rules : Bool → TRule 1} {next : Bool → ∀ D, TMem 1 D → Option ℕ}
    (R : PhaseRun (treeRule rules next) w k)
    {t : ℕ} {lt : Fin k → TMem 1 w.D}
    (hl : R.lt t = fun i => tagged false (lt i))
    (hr : ∀ i, next false w.D (lt i) = some 0) :
    R.pos (t + 1) = R.pos t ∧
      R.lt (t + 1) = fun i => tagged true (phaseLight w.D (lt i).reg (lt i).label) := by
  have hs (i : Fin k) :
      treeRule rules next w.D (w.G.degree (R.pos t i))
        (w.G.rev (R.pos t i)) (R.lt t i) (tCoLights (R.pos t) (R.lt t) i) =
      (tagged true (phaseLight w.D (lt i).reg (lt i).label), .stay) := by
    rw [hl]
    simp only [treeRule, tagOf_tagged, projected_tagged, hr]
    rfl
  constructor
  · funext i
    rw [(R.hstep t i).1, hs i]
    rfl
  · funext i
    rw [(R.hstep t i).2, hs i, hl]
    rfl

/-- `Wave.splitState` and `Report.splitState` read the register only. -/
private theorem splitState_congr {D : ℕ} (a b : TMem 1 D) (h : a.reg = b.reg) :
    TriangleTreeReport.splitState a = TriangleTreeWave.splitState b := by
  unfold TriangleTreeReport.splitState TriangleTreeWave.splitState
  rw [h]

/-- The tree phase: the wave until its signal, then the report. -/
theorem exists_treeFromHomes :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k), 2 ≤ w.n →
        Function.Bijective (R.pos 0) →
        (∀ i, R.lt 0 i = phaseLight w.D 0 (some (R.lab i))) →
        Bounded R C ∧
        ∃ r ≤ C * (w.n * Nat.log2 w.n ^ 2) + C,
          ∃ (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ),
            (∀ i, R.pos r i = R.pos 0 i) ∧ SpanTree w (R.pos 0) par nch ∧
            (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
            (∀ i, ready w.D (R.lt r i) = some (treeCode (par i) (nch i))) := by
  obtain ⟨wave, waveReady, Cw, hw⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeWave.exists_treeWave
  obtain ⟨report, reportReady, Cr, hr⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeReport.exists_treeReport
  let rules : Bool → TRule 1 := fun tag => if tag then report else wave
  let next : Bool → ∀ D, TMem 1 D → Option ℕ :=
    fun tag D l => if tag then none else waveReady D l
  let C := Cw + Cr + 2
  refine ⟨treeRule rules next, treeReady reportReady, C, ?_⟩
  intro w k R hn hbij hzero
  let T := startPhase R (rules false) (R.pos 0) (fun _ => 0)
  obtain ⟨bt, s, hsTime, hsHome, hsBefore, hsReady, par, nch, htree, hsplit⟩ :=
    hw w k T hn hbij (fun _ => rfl)
  have simT (t : ℕ) (hts : t ≤ s) :
      R.pos t = T.pos t ∧ R.lt t = fun i => tagged false (T.lt t i) := by
    simpa only [Nat.zero_add] using
      simulatePhase R false T 0 rfl (funext fun i => hzero i) t
        (fun u hu i => hsBefore u (by omega) i)
  have atT := simT s le_rfl
  have passT := handoff R atT.2 hsReady
  let a := s + 1
  let W := startPhase R (rules true) (T.pos s) (fun i => (T.lt s i).reg)
  have hstart := simT s le_rfl
  have hbijW : Function.Bijective (W.pos 0) := by
    have h : W.pos 0 = T.pos 0 := funext fun i => hsHome i
    rw [h]
    exact hbij
  have htreeW : SpanTree w (W.pos 0) par nch := by
    have h : W.pos 0 = T.pos 0 := funext fun i => hsHome i
    rw [h]
    exact htree
  have hsplitW : ∀ i, TriangleTreeReport.splitState (W.lt 0 i) = (par i, nch i) :=
    fun i => (splitState_congr (W.lt 0 i) (T.lt s i) rfl).trans (hsplit i)
  obtain ⟨bg, d, hdTime, hdHome, hdBefore, hdReady⟩ :=
    hr w k W par nch hn hbijW htreeW hsplitW
  have simW (t : ℕ) :
      R.pos (a + t) = W.pos t ∧ R.lt (a + t) = fun i => tagged true (W.lt t i) :=
    simulatePhase R true W a (passT.1.trans atT.1)
      (passT.2.trans (funext fun i => by rw [phaseRun_label T s i]; rfl)) t
      (fun _ _ _ => rfl)
  have memLe (c : ℕ) (hc : c + 1 ≤ C) :
      c * (w.D * Nat.log2 w.n) + c + 1 ≤ C * (w.D * Nat.log2 w.n) + C := by
    have hm := Nat.mul_le_mul_right (w.D * Nat.log2 w.n) (show c ≤ C by omega)
    omega
  refine ⟨?_, a + d, ?_, par, nch, ?_, ?_, ?_, ?_⟩
  · intro t i
    by_cases hts : t ≤ s
    · rw [congrFun (simT t hts).2 i]
      exact (size_tagged false _).trans
        ((Nat.add_le_add_right (bt t i) 1).trans (memLe Cw (by dsimp [C]; omega)))
    · have e := congrFun (simW (t - a)).2 i
      rw [show a + (t - a) = t by dsimp [a]; omega] at e
      rw [e]
      have h0 : Nat.size (W.lt 0 i).reg ≤ Cw * (w.D * Nat.log2 w.n) + Cw := by
        simpa [W, startPhase, phaseStates, phaseLight] using bt s i
      have htag := size_tagged true (W.lt (t - a) i)
      have hgrow := bg (t - a) i
      have expand : C * (w.D * Nat.log2 w.n) + C =
          (Cw * (w.D * Nat.log2 w.n) + Cr * (w.D * Nat.log2 w.n)
            + 2 * (w.D * Nat.log2 w.n)) + (Cw + Cr + 2) := by
        dsimp [C]
        rw [Nat.add_mul, Nat.add_mul]
      rw [expand]
      omega
  · have expandT : C * (w.n * Nat.log2 w.n ^ 2) + C =
        (Cw * (w.n * Nat.log2 w.n ^ 2) + Cr * (w.n * Nat.log2 w.n ^ 2)
          + 2 * (w.n * Nat.log2 w.n ^ 2)) + (Cw + Cr + 2) := by
      dsimp [C]
      rw [Nat.add_mul, Nat.add_mul]
    rw [expandT]
    dsimp [a]
    omega
  · intro i
    have h1 := congrFun (simW d).1 i
    have h2 := hdHome i
    have h3 := hsHome i
    rw [h1, h2]
    exact h3
  · exact htree
  · intro t htr i
    by_cases hts : t ≤ s
    · rw [congrFun (simT t hts).2 i]
      simp [treeReady, tagOf_tagged]
    · have e := congrFun (simW (t - a)).2 i
      have ha : a ≤ t := by dsimp [a]; omega
      rw [Nat.add_sub_of_le ha] at e
      rw [e]
      simpa [treeReady, tagOf_tagged, projected_tagged] using
        hdBefore (t - a) (by omega) i
  · intro i
    rw [congrFun (simW d).2 i]
    simpa [treeReady, tagOf_tagged, projected_tagged] using hdReady i

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeExtract
