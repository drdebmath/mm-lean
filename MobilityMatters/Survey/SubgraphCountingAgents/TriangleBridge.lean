module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
public import MobilityMatters.Formalization.Bound.SubgraphCountingAgents.Triangles
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Graphs.PortGraphMask
public import MobilityMatters.Survey.SubgraphCountingAgents.PatternCompose

@[expose] public section

/-!
# From a certified rule to the row `obligation_Chand2026Triangle_triangles_0` (hub task 899)

The engine bridge of [Chand2026Triangle] Theorem 2 (p. 9, parts 1-2) over `model_triangles`:
the uniform program of a rule (one control state, `ds` data values, a register, output
`count := out D v.own`) runs, on every admitted instance with `team = size`, a `TRun` of the
rule; so a rule with `TriCert` gives the credited row at the model.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] Thm 2 parts 1-2, given `TriCert` | `row_of_triCert` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleBridge

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.PatternCompose

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- On an instance `w` admitted by `parts_triangles` for `axes_triangles` (`hw`), the label bound satisfies `w.labelBound ≤ w.team ^ 2`: the `.powTeam 2` label space of the triangles model. -/
theorem labelBound_le {w : GraphAgentInstance} (hw : parts_triangles.instanceOk axes_triangles w) :
    w.labelBound ≤ w.team ^ 2 :=
  hw.2.2.2.2.2.2.2.2.2.2.2

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If the schedule `e.sched` of an engine execution `e` satisfies the timing predicate of `parts_triangles` (`htime`), then every round is fully synchronous: `e.sched t = Set.univ` for all `t`. -/
theorem sched_univ {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {w : GraphAgentInstance} {k : ℕ}
    (e : Exec ds hds rule init out w k)
    (htime : parts_triangles.timing.predicate e.sched) :
    ∀ t, e.sched t = Set.univ := htime

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- Repackages an engine execution `e` of `toProgram ds hds rule init out` on `w` with `w.team` agents as a `TRun` of the rule. The hypotheses are that `w` is admitted (`hw`), `w.team = w.n` (`hkn`), the run has `w.team` agents (`h`), the schedule satisfies the timing predicate (`htime`), the initial configuration is the model's `initialConf` (`h0`), and `e` is an admitted execution (`hok`). The resulting run has positions `ePos e` and lights `eLt e`. -/
noncomputable def toTRun {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {w : GraphAgentInstance}
    (hw : parts_triangles.instanceOk axes_triangles w) (hkn : w.team = w.n)
    (h : ((toProgram ds hds rule init out).runProgram w.team).agents = w.team)
    (e : Exec ds hds rule init out w w.team) (htime : parts_triangles.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_triangles.initialConf w ((toProgram ds hds rule init out).runProgram w.team) h)
    (hok : parts_triangles.execOk axes_triangles w h e) :
    TRun ds rule init (maskW w) ((toProgram ds hds rule init out).runProgram w.team).agents where
  pos := ePos (w := w) e
  lt := eLt (w := w) e
  hstep := fun t i => by
    rw [← eO_eq]
    have hnf : Common.NoFaults e :=
      Compose.execOk_noFaults (axes := axes_triangles) (goal := familyGoal) rfl hok
    exact (engine_step e t i (hnf t i)).1 (by rw [sched_univ e htime t]; trivial)
  lab := fun i => w.labels (Fin.cast h i)
  hlab := by
    intro a b hab
    have hu : Function.Injective w.labels := hw.2.1
    exact Fin.cast_injective h (hu hab)
  hlabk := by
    intro i
    have hi := hw.2.2.1 (Fin.cast h i)
    conv_rhs => rw [h]
    exact hi.trans_le (Nat.add_le_add_left (labelBound_le hw) _)
  hlt0 := by
    intro i
    unfold eLt
    rw [h0]
    rfl
  hkn := h.trans hkn
  hconn := hw.2.2.2.2.2.2.1 trivial

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- The uniform algorithm of `parts_triangles` built from the program `toProgram ds hds rule init out`: the program itself, together with the local-communication side condition, which holds vacuously because the triangles model has local communication (`hc` is impossible). -/
noncomputable def toAlg (ds : ℕ) (hds : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ) : parts_triangles.UniformAlgo :=
  ⟨toProgram ds hds rule init out, fun hc => (Assumptions.Model.Communication.Local.isNone_iff.mp hc).elim⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `hC : TriCert ds rule init out C`, `w` is admitted by `parts_triangles` (`hw`) and `w.team = w.n` (`hkn`), then the program `toProgram ds hds rule init out` run with `w.team` agents is register-bounded on `w`, and its register size satisfies `parts_triangles.registerBits axes_triangles w p ≤ C * (w.D * Nat.log2 w.n) + C`, the register bound of `TriCert`. -/
theorem reg_bound {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : TriCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_triangles.instanceOk axes_triangles w) (hkn : w.team = w.n) :
    let p := (toProgram ds hds rule init out).runProgram w.team
    parts_triangles.RegBoundedOn axes_triangles w p ∧
      parts_triangles.registerBits axes_triangles w p ≤ C * (w.D * Nat.log2 w.n) + C := by
  dsimp only
  have hb : ∀ z ∈ ((toProgram ds hds rule init out).runProgram w.team).regBits ''
      parts_triangles.usedRegs axes_triangles w ((toProgram ds hds rule init out).runProgram w.team),
      z ≤ C * (w.D * Nat.log2 w.n) + C := by
    rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, hr⟩, rfl⟩
    change Nat.size r ≤ _
    rw [← hr]
    exact (hC _ _ (toTRun hw hkn h e htime h0 hok)).1 t i
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `hC : TriCert ds rule init out C`, `w` is admitted by `parts_triangles` (`hw`), `w.team = w.n` (`hkn`) and the run has `w.team` agents (`h`), then the program's algorithm satisfies `parts_triangles.TimeBound` on `w` within `C * (w.n * Nat.log2 w.n ^ 2 + w.D * Nat.log2 w.n) + C` rounds: every admitted execution reaches a round given by the `TriCert` witness in which every node is occupied and every agent reports the triangle count. -/
theorem time_bound {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : TriCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_triangles.instanceOk axes_triangles w) (hkn : w.team = w.n)
    (h : ((toProgram ds hds rule init out).runProgram w.team).agents = w.team) :
    parts_triangles.TimeBound axes_triangles ((toProgram ds hds rule init out).runAlgorithm w.team)
      w h (C * (w.n * Nat.log2 w.n ^ 2 + w.D * Nat.log2 w.n) + C) := by
  intro e htime h0 hok
  obtain ⟨r, hr, hcover, hout⟩ := (hC _ _ (toTRun hw hkn h e htime h0 hok)).2.2
  change r ≤ C * (w.n * Nat.log2 w.n ^ 2 + w.D * Nat.log2 w.n) + C at hr
  exact ⟨r, by omega, hcover, hout⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `hC : TriCert ds rule init out C`, `w` is admitted by `parts_triangles` (`hw`) and `w.team = w.n` (`hkn`), then the uniform algorithm `toAlg ds hds rule init out` solves `model_triangles` on `w`: it is a silent, register-bounded algorithm and every admitted execution reaches a reporting round within the `time_bound` bound. -/
theorem solves {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : TriCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_triangles.instanceOk axes_triangles w) (hkn : w.team = w.n) :
    model_triangles.Solves (toAlg ds hds rule init out) w := by
  have hag : ((toProgram ds hds rule init out).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  change parts_triangles.graphTask axes_triangles
    ((toProgram ds hds rule init out).runAlgorithm w.team) w _
  refine ⟨hag, ⟨Compose.runProgram_silent _ (toAlg ds hds rule init out).2 w.team,
    (reg_bound hds hC hw hkn).1⟩,
    fun h => ((by decide : GraphAgentFamily.subgraphCountingAgents ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.subgraphCountingAgents ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  obtain ⟨r, -, hr⟩ := time_bound hds hC hw hkn h e htime h0 hok
  exact ⟨r, hr⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `hC : TriCert ds rule init out C`, `w` is admitted by `parts_triangles` (`hw`) and `w.team = w.n` (`hkn`), then the least time of `toAlg ds hds rule init out` on `w` is at most `C * (w.n * Nat.log2 w.n ^ 2 + w.D * Nat.log2 w.n) + C`, and that time is bounded (the `time_bound` witness exists). -/
theorem time_le {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : TriCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_triangles.instanceOk axes_triangles w) (hkn : w.team = w.n) :
    model_triangles.time (toAlg ds hds rule init out) w ≤
        C * (w.n * Nat.log2 w.n ^ 2 + w.D * Nat.log2 w.n) + C ∧
      model_triangles.timeBounded (toAlg ds hds rule init out) w := by
  have hag : ((toProgram ds hds rule init out).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  have hTB := time_bound hds hC hw hkn hag
  exact ⟨Compose.leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `hC : TriCert ds rule init out C`, `w` is admitted by `parts_triangles` (`hw`), `w.team = w.n` (`hkn`) and `w.n = 1` (`hn`), then at most one memory content is ever used by `toProgram ds hds rule init out` run with `w.team` agents on `w`: on the one-node graph the `TriCert` singleton clause keeps every agent's memory at the initial `init w.D`. -/
theorem usedMemory_card_one_le {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : TriCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_triangles.instanceOk axes_triangles w) (hkn : w.team = w.n)
    (hn : w.n = 1) :
    (parts_triangles.usedMemory axes_triangles w ((toProgram ds hds rule init out).runProgram w.team)).card ≤ 1 := by
  classical
  let initContents : Fin 1 × Fin ds × Option (Fin w.D) :=
    (0, (init w.D).mem.data, (init w.D).mem.entry)
  calc
    _ ≤ ({initContents} : Finset _).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Compose.Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h, e, t, i, htime, h0, hok, -, rfl⟩ := hx
      have hm : (e.conf t i).1.2.mem = (init w.D).mem :=
        (hC _ _ (toTRun hw hkn h e htime h0 hok)).2.1 hn t i
      have hs : (e.conf t i).2 = (0 : Fin 1) := by
        change (_ : Fin 1) = 0
        exact Subsingleton.elim _ _
      have hx' : ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry)
          = initContents := by
        change ((_ : Fin 1), (_ : Fin ds), _) = _
        rw [hs, hm]
      rw [hx']
      exact Finset.mem_singleton_self _
    _ = 1 := Finset.card_singleton _

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- For any instance `w`, the bit cost of the memory contents ever used by `toProgram ds hds rule init out` run with `w.team` agents satisfies `Nat.clog 2 (usedMemory ...).card ≤ Nat.clog 2 ds + w.D`, since there are at most `ds * (w.D + 1)` possible contents (a `Fin ds` data value and an entry port in `Option (Fin w.D)`, with a single state). -/
theorem usedMemory_bits_le {ds : ℕ} (hds : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ) (w : GraphAgentInstance) :
    Nat.clog 2 (parts_triangles.usedMemory axes_triangles w
      ((toProgram ds hds rule init out).runProgram w.team)).card ≤ Nat.clog 2 ds + w.D := by
  have hcard : (parts_triangles.usedMemory axes_triangles w
      ((toProgram ds hds rule init out).runProgram w.team)).card ≤ ds * (w.D + 1) := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_option, Fintype.card_fin]
    exact (one_mul _).le
  refine (Nat.clog_mono_right 2 hcard).trans (Nat.clog_le_of_le_pow ?_)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) ds)
    (Nat.lt_two_pow_self (n := w.D))

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
theorem label_bits_le {w : GraphAgentInstance} (hw : parts_triangles.instanceOk axes_triangles w)
    (hkn : w.team = w.n) : labelCharge' axes_triangles.labelSpace w ≤ 2 * Nat.log2 w.n + 2 := by
  change Nat.clog 2 (w.team + w.labelBound) ≤ _
  apply Nat.clog_le_of_le_pow
  have hb := labelBound_le hw
  rw [hkn] at hb ⊢
  have hn : w.n + 1 ≤ 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
  rw [show 2 * Nat.log2 w.n + 2 = (Nat.log2 w.n + 1) * 2 by omega, pow_mul]
  calc
    w.n + w.labelBound ≤ w.n * (w.n + 1) := by rw [Nat.mul_add, Nat.mul_one, pow_two] at *; omega
    _ ≤ (2 ^ (Nat.log2 w.n + 1)) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) hn

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
theorem bits_le {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : TriCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_triangles.instanceOk axes_triangles w) (hkn : w.team = w.n) :
    model_triangles.bits (toAlg ds hds rule init out) w ≤
      (C + Nat.clog 2 ds + 3) * (w.D * Nat.log2 w.n) + (C + Nat.clog 2 ds + 3) := by
  change Nat.clog 2 (parts_triangles.usedMemory axes_triangles w
      ((toProgram ds hds rule init out).runProgram w.team)).card +
    parts_triangles.registerBits axes_triangles w ((toProgram ds hds rule init out).runProgram w.team) +
    labelCharge' axes_triangles.labelSpace w ≤ _
  have hreg := (reg_bound hds hC hw hkn).2
  have hlab := label_bits_le hw hkn
  by_cases hn : w.n = 1
  · have hm := Nat.clog_mono_right 2 (usedMemory_card_one_le hds hC hw hkn hn)
    simp [hn] at hreg hlab ⊢
    have : Nat.clog 2 1 = 0 := by decide
    omega
  · have hn2 : 2 ≤ w.n := by have := w.hteam; omega
    have hD := degree_pos (hw.2.2.2.2.2.2.1 trivial) hn2
    have hlog : 1 ≤ Nat.log2 w.n := by
      have hp : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
      by_contra! h
      have hz : Nat.log2 w.n = 0 := by omega
      simp [hz] at hp
      omega
    have hDl := Nat.mul_le_mul_left w.D hlog
    have hlD := Nat.mul_le_mul_right (Nat.log2 w.n) hD
    have hm := usedMemory_bits_le hds rule init out w
    simp only [Nat.mul_one, Nat.one_mul] at hDl hlD
    rw [Nat.add_mul, Nat.add_mul]
    omega


open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- The one-node instance is admitted by `model_triangles`. -/
theorem oneInst_ok : parts_triangles.instanceOk axes_triangles oneInst := by
  refine ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial, oneInst_connected,
    fun _ => oneInst_connected, fun _ u v huv => huv.symm, ?_, ?_⟩
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · show 1 ≤ 1; exact le_rfl
  · exact ⟨Compose.partsOf_graphSize_ok axes_triangles familyGoal oneInst, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
theorem meets_on_full_team {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : TriCert ds rule init out C) :
    Claims.subgraph_counting_agents.obligation_Chand2026Triangle_triangles_0_at_model := by
  unfold Claims.subgraph_counting_agents.obligation_Chand2026Triangle_triangles_0_at_model
    Claims.subgraph_counting_agents.obligation_Chand2026Triangle_triangles_0
  let alg := toAlg ds hds rule init out
  have hadm : ∀ w, Covers model_triangles .finite 0 alg w →
      parts_triangles.instanceOk axes_triangles w :=
    fun w hw => (Compose.composeU_admits axes_triangles familyGoal false parts_triangles alg w).1
      ((Covers_finite _ _ _ _).1 hw)
  refine ⟨alg, 0, ⟨⟨oneInst, ?_, rfl⟩, trivial,
    ⟨C + Nat.clog 2 ds + 3, fun w hw => ?_⟩, ⟨⟨C, fun w hw => ?_⟩, fun w hw => ?_⟩,
    fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2
      ((Compose.composeU_admits axes_triangles familyGoal false parts_triangles alg oneInst).2 oneInst_ok)
  · exact bits_le hds hC (hadm w hw.1) hw.2
  · exact (time_le hds hC (hadm w hw.1) hw.2).1
  · exact (time_le hds hC (hadm w hw.1) hw.2).2
  · exact solves hds hC (hadm w hw.1) hw.2

/-- **The row from a certified rule**: a rule with `TriCert` gives one uniform program that, on
every admitted instance of `model_triangles` with `team = size`, reports the triangle count at
every node within `O(n log² n + D log n)` rounds, with `O(D log n)` bits. -/
theorem row_of_triCert (ds : ℕ) (hds : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ) (C : ℕ) (hC : TriCert ds rule init out C) :
    Claims.subgraph_counting_agents.obligation_Chand2026Triangle_triangles_0_at_model := by
  exact meets_on_full_team hds hC

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleBridge
