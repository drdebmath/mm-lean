module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeDisperse
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeExtract
public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.Helpers19
public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.PhaseTag

@[expose] public section

/-!
# arbitrary-start detecting dispersion with a leader and a spanning tree

[Chand2026Triangle] §IV and its cited [20] (Kshemkalyani, Kumar, Molla and Sharma, near-linear
time leader election): the tree phase of the setup is one uniform local rule built from two
phase contracts,

* `TriangleTreeDisperse.exists_disperseDetect`: from an arbitrary start with zero registers,
  termination-detecting dispersion — the agents are bijective on the nodes in one common
  first-ready round `r ≤ C·(n·log₂²n) + C`, the signal carrying `0`;
* `TriangleTreeExtract.exists_treeFromHomes`: from dispersed homes with zero registers, a rooted
  spanning tree with parent ports and child counts (`SpanTree`) in one common first-ready round
  that carries `treeCode` of the parent port and the number of children.

The composition uses one bit of the register as the phase tag (`2·reg + tag`,
`Shared.PhaseTag`).  While the tag is `false` the dispersion rule runs; in the round where its signal fires the rule resets the
register to `0` and stays (`phaseLight D 0`), and the next round the extraction rule starts on
the dispersed homes.  The composed `ready` is the extraction signal, so it is silent during
dispersion and fires once, in one common round, with the tree code.  Registers cost one extra
bit (`2·reg + 1 < 2^(size reg + 1)`), and the times add: both phases are
`C·(n·log₂²n) + C`, so the sum is too, with `C = C_disperse + C_extract + 1`.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV, cited [20] | `exists_disperseDetect` (imported, subtask #2195) | PROVED |
| [Chand2026Triangle] §IV | `exists_treeFromHomes` (imported, subtask #2196) | PROVED |
| §IV, [20]: detecting dispersion, leader, tree | `exists_treeCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupTree

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases

/-- Dispersion runs while the low bit is `false`; the first dispersion signal resets the
register to `0` and hands over to the extraction phase in one stationary round. -/
def treeRule (rules : Bool → TRule 1)
    (next : Bool → ∀ D, TMem 1 D → Option ℕ) : TRule 1 :=
  fun D degree rev l others =>
    let tag := PhaseTag.tagOf l
    match next tag D (PhaseTag.projected l) with
    | some _ => (PhaseTag.tagged true (phaseLight D 0 l.label), .stay)
    | none =>
      let result := rules tag D degree rev (PhaseTag.projected l) (others.map PhaseTag.projected)
      (PhaseTag.tagged tag result.1, result.2)

/-- The composed ready signal: silent during dispersion, then the extraction phase's signal read on
the untagged light. -/
def treeReady (ready : ∀ D, TMem 1 D → Option ℕ) (D : ℕ)
    (l : TMem 1 D) : Option ℕ :=
  if PhaseTag.tagOf l then ready D (PhaseTag.projected l) else none

open MobilityMatters.Assemble.GraphAgents in
/-- While the current phase has not signalled, the composed run follows the phase run `P`, with
every light tagged by the phase bit. -/
private theorem simulatePhase {w : GraphAgentInstance} {k : ℕ}
    {rules : Bool → TRule 1} {next : Bool → ∀ D, TMem 1 D → Option ℕ}
    (R : PhaseRun (treeRule rules next) w k) (tag : Bool)
    (P : PhaseRun (rules tag) w k) (a : ℕ)
    (hp : R.pos a = P.pos 0)
    (hl : R.lt a = fun i => PhaseTag.tagged tag (P.lt 0 i))
    (t : ℕ) (hready : ∀ s < t, ∀ i, next tag w.D (P.lt s i) = none) :
    R.pos (a + t) = P.pos t ∧ R.lt (a + t) = fun i => PhaseTag.tagged tag (P.lt t i) := by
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
        (PhaseTag.tagged tag result.1, result.2) := by
      rw [hpos, hlight]
      simp [treeRule, PhaseTag.tagOf_tagged, PhaseTag.projected_coLights, PhaseTag.projected_tagged,
        hready t (Nat.lt_succ_self t) i]
    constructor
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).1, hsame i, hpos]
      exact (P.hstep t i).1.symm
    · funext i
      rw [Nat.add_succ, (R.hstep (a + t) i).2, hsame i, hlight, (P.hstep t i).2]
      rfl

open MobilityMatters.Assemble.GraphAgents in
/-- In the round of the dispersion signal every agent stays, resets its register to `0` and sets the
phase bit. -/
private theorem handoff {w : GraphAgentInstance} {k : ℕ}
    {rules : Bool → TRule 1} {next : Bool → ∀ D, TMem 1 D → Option ℕ}
    (R : PhaseRun (treeRule rules next) w k)
    {t : ℕ} {lt : Fin k → TMem 1 w.D}
    (hl : R.lt t = fun i => PhaseTag.tagged false (lt i))
    (hr : ∀ i, next false w.D (lt i) = some 0) :
    R.pos (t + 1) = R.pos t ∧
      R.lt (t + 1) = fun i => PhaseTag.tagged true (phaseLight w.D 0 (lt i).label) := by
  have hs (i : Fin k) :
      treeRule rules next w.D (w.G.degree (R.pos t i))
        (w.G.rev (R.pos t i)) (R.lt t i) (tCoLights (R.pos t) (R.lt t) i) =
      (PhaseTag.tagged true (phaseLight w.D 0 (lt i).label), .stay) := by
    rw [hl]
    simp only [treeRule, PhaseTag.tagOf_tagged, PhaseTag.projected_tagged, hr]
    rfl
  constructor
  · funext i
    rw [(R.hstep t i).1, hs i]
    rfl
  · funext i
    rw [(R.hstep t i).2, hs i, hl]
    rfl

/-- The tree phase: dispersion until its signal, then extraction of the rooted spanning tree. -/
theorem exists_treeCert :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ), TreeCert rule ready C := by
  obtain ⟨disperse, disperseReady, Cd, hd⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeDisperse.exists_disperseDetect
  obtain ⟨extract, extractReady, Ce, he⟩ :=
    MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeExtract.exists_treeFromHomes
  let rules : Bool → TRule 1 := fun tag => if tag then extract else disperse
  let next : Bool → ∀ D, TMem 1 D → Option ℕ :=
    fun tag D l => if tag then none else disperseReady D l
  let C := Cd + Ce + 1
  refine ⟨treeRule rules next, treeReady extractReady, C, ?_⟩
  intro w k R hn hzero
  let T := PhaseTag.startPhase R (rules false) (R.pos 0) (fun _ => 0)
  obtain ⟨bd, s, hsTime, hbij, hsBefore, hsReady⟩ :=
    hd w k T hn (fun _ => rfl)
  have simT (t : ℕ) (hts : t ≤ s) :
      R.pos t = T.pos t ∧ R.lt t = fun i => PhaseTag.tagged false (T.lt t i) := by
    simpa only [Nat.zero_add] using
      simulatePhase R false T 0 rfl (funext fun i => hzero i) t
        (fun u hu i => hsBefore u (by omega) i)
  have atT := simT s le_rfl
  have passT := handoff R atT.2 hsReady
  let a := s + 1
  let W := PhaseTag.startPhase R (rules true) (T.pos s) (fun _ => 0)
  obtain ⟨be, d, hdTime, par, nch, hdHome, htree, hdBefore, hdReady⟩ :=
    he w k W hn hbij (fun _ => rfl)
  have simW (t : ℕ) :
      R.pos (a + t) = W.pos t ∧ R.lt (a + t) = fun i => PhaseTag.tagged true (W.lt t i) :=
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
      exact (PhaseTag.size_tagged false _).trans
        ((Nat.add_le_add_right (bd t i) 1).trans (memLe Cd (by dsimp [C]; omega)))
    · have e := congrFun (simW (t - a)).2 i
      rw [show a + (t - a) = t by dsimp [a]; omega] at e
      rw [e]
      exact (PhaseTag.size_tagged true _).trans
        ((Nat.add_le_add_right (be (t - a) i) 1).trans (memLe Ce (by dsimp [C]; omega)))
  · dsimp [a, C]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  · rw [(simW d).1, funext hdHome]
    exact hbij
  · rw [(simW d).1, funext hdHome]
    exact htree
  · intro t htr i
    by_cases hts : t ≤ s
    · rw [congrFun (simT t hts).2 i]
      simp [treeReady, PhaseTag.tagOf_tagged]
    · have e := congrFun (simW (t - a)).2 i
      have ha : a ≤ t := by dsimp [a]; omega
      rw [Nat.add_sub_of_le ha] at e
      rw [e]
      simpa [treeReady, PhaseTag.tagOf_tagged, PhaseTag.projected_tagged] using
        hdBefore (t - a) (by omega) i
  · intro i
    rw [congrFun (simW d).2 i]
    simpa [treeReady, PhaseTag.tagOf_tagged, PhaseTag.projected_tagged] using hdReady i

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupTree
