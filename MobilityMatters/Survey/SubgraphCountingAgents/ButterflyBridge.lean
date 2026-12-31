module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflySpec
public import MobilityMatters.Formalization.Bound.SubgraphCountingAgents.Butterflies
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Graphs.PortGraphMask
public import MobilityMatters.Survey.SubgraphCountingAgents.PatternCompose

@[expose] public section

/-!
# From a certified rule to the row `obligation_Chand2025Butterfly_butterflies_0` (hub task 900)

The engine bridge of [Chand2025Butterfly] Theorem 4.4 (1) (p. 6) over `model_butterflies`: the
uniform program of a rule (one control state, `ds` data values, a register, output
`count := out D v.own`) runs, on every admitted instance with `team = size`, a `TRun` of the rule
from a dispersed start on a bipartite graph; so a rule with `BflyCert` gives the credited row at
the model.

A port of `TriangleBridge.lean` (hub task 2179; shared helpers now in `PatternCompose.lean`) to
`model_butterflies`: the start comes from the dispersed initial configuration (`toTRun_disp`),
bipartiteness and connectivity from the bipartite topology, the time bound is
`C·(n·log₂ n + D) + C`, and the one-node witness `oneInst` is admitted (`⊥` is bipartite).

| source | Lean name | status |
|---|---|---|
| [Chand2025Butterfly] Thm 4.4 (1), given `BflyCert` | `row_of_bflyCert` | PROVED (CONDITIONAL: on a rule with `BflyCert`; the research core is `ButterflyCore.lean`) |
| engine run of the uniform program is a `TRun` | `toTRun`, `toTRun_disp` | PROVED |
| register, time, memory bounds and the goal at the model | `reg_bound`, `time_bound`, `time_le`, `bits_le`, `solves` | PROVED |
| the row at the model from the certificate | `meets_on_full_team` | PROVED |

Deviations are those of the model (hub task 318): labels `≤ n²`, `D ≥ Δ` given, λ known NOT
MODELLED.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyBridge

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflySpec
open MobilityMatters.Survey.SubgraphCountingAgents.PatternCompose

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `w` is admitted by `parts_butterflies` under `axes_butterflies` (`hw`), then its label bound is at most the square of its team size: `w.labelBound ≤ w.team ^ 2`. -/
theorem labelBound_le {w : GraphAgentInstance} (hw : parts_butterflies.instanceOk axes_butterflies w) :
    w.labelBound ≤ w.team ^ 2 :=
  hw.2.2.2.2.2.2.2.2.2.2.2

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If the timing predicate of `parts_butterflies` holds for the schedule `e.sched` of an engine run `e` (`htime`), then every round is scheduled for all agents: `e.sched t = Set.univ` for every `t`. -/
theorem sched_univ {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {w : GraphAgentInstance} {k : ℕ}
    (e : Exec ds hds rule init out w k)
    (htime : parts_butterflies.timing.predicate e.sched) :
    ∀ t, e.sched t = Set.univ := htime

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- Builds the abstract run `TRun ds rule init w` for the program's agent count from an engine run `e` of `toProgram ds hds rule init out` on `w` by `w.team` agents, taking positions and lights as `ePos e` and `eLt e`. The hypotheses are that `w` is admitted (`hw`), `w.team = w.n` (`hkn`), the run program has exactly `w.team` agents (`h`), the timing predicate holds for `e.sched` (`htime`), the initial configuration is the model's initial configuration (`h0`), and `e` is an admitted execution (`hok`); the step condition uses `engine_step` and `sched_univ`, the labels are `w.labels` transported along `h`, and connectivity comes from `hw`. -/
noncomputable def toTRun {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {w : GraphAgentInstance}
    (hw : parts_butterflies.instanceOk axes_butterflies w) (hkn : w.team = w.n)
    (h : ((toProgram ds hds rule init out).runProgram w.team).agents = w.team)
    (e : Exec ds hds rule init out w w.team) (htime : parts_butterflies.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_butterflies.initialConf w ((toProgram ds hds rule init out).runProgram w.team) h)
    (hok : parts_butterflies.execOk axes_butterflies w h e) :
    TRun ds rule init (maskW w) ((toProgram ds hds rule init out).runProgram w.team).agents where
  pos := ePos (w := w) e
  lt := eLt (w := w) e
  hstep := fun t i => by
    rw [← eO_eq]
    have hnf : Common.NoFaults e :=
      Compose.execOk_noFaults (axes := axes_butterflies) (goal := familyGoal) rfl hok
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
  hconn := hw.2.2.2.2.2.1.2

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- **The start is dispersed**: the dispersed initial configuration places agent `i` at
`w.start i`, and `w.start` is injective. -/
theorem toTRun_disp {ds : ℕ} {hds : 1 ≤ ds} {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {w : GraphAgentInstance}
    (hw : parts_butterflies.instanceOk axes_butterflies w) (hkn : w.team = w.n)
    (h : ((toProgram ds hds rule init out).runProgram w.team).agents = w.team)
    (e : Exec ds hds rule init out w w.team) (htime : parts_butterflies.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_butterflies.initialConf w ((toProgram ds hds rule init out).runProgram w.team) h)
    (hok : parts_butterflies.execOk axes_butterflies w h e) :
    Function.Injective ((toTRun hw hkn h e htime h0 hok).pos 0) := by
  have hi : Function.Injective w.start := hw.2.2.2.2.1
  intro a b hab
  change (e.conf 0 a).1.1 = (e.conf 0 b).1.1 at hab
  rw [h0] at hab
  exact Fin.cast_injective h (hi hab)

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- Packages the uniform program `toProgram ds hds rule init out` as a `parts_butterflies.UniformAlgo`, supplying the local-communication condition by eliminating the impossible `isNone` case for the local communication meaning. -/
noncomputable def toAlg (ds : ℕ) (hds : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ) : parts_butterflies.UniformAlgo :=
  ⟨toProgram ds hds rule init out, fun hc => (Assumptions.Model.Communication.Local.isNone_iff.mp hc).elim⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `rule` has a certificate `BflyCert ds rule init out C` (`hC`), `w` is admitted (`hw`) and `w.team = w.n` (`hkn`), then the run program for `w.team` agents is register-bounded on `w` under `parts_butterflies`, and its register bound is at most `C * (w.D * Nat.log2 w.n) + C`, by applying the certificate to the `TRun` built by `toTRun` from each registered execution. -/
theorem reg_bound {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : BflyCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_butterflies.instanceOk axes_butterflies w) (hkn : w.team = w.n) :
    let p := (toProgram ds hds rule init out).runProgram w.team
    parts_butterflies.RegBoundedOn axes_butterflies w p ∧
      parts_butterflies.registerBits axes_butterflies w p ≤ C * (w.D * Nat.log2 w.n) + C := by
  dsimp only
  have hb : ∀ z ∈ ((toProgram ds hds rule init out).runProgram w.team).regBits ''
      parts_butterflies.usedRegs axes_butterflies w ((toProgram ds hds rule init out).runProgram w.team),
      z ≤ C * (w.D * Nat.log2 w.n) + C := by
    rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, hr⟩, rfl⟩
    change Nat.size r ≤ _
    rw [← hr]
    exact (hC _ _ (toTRun hw hkn h e htime h0 hok) (toTRun_disp hw hkn h e htime h0 hok)
      hw.2.2.2.2.2.1.1).1 t i
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `rule` has a certificate `BflyCert ds rule init out C` (`hC`), `w` is admitted (`hw`), `w.team = w.n` (`hkn`), and the run program has exactly `w.team` agents (`h`), then the run algorithm satisfies `parts_butterflies.TimeBound` on `w` with bound `C * (w.n * Nat.log2 w.n + w.D) + C`: every admitted execution reaches the certificate's cover and output conditions within that many rounds. -/
theorem time_bound {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : BflyCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_butterflies.instanceOk axes_butterflies w) (hkn : w.team = w.n)
    (h : ((toProgram ds hds rule init out).runProgram w.team).agents = w.team) :
    parts_butterflies.TimeBound axes_butterflies ((toProgram ds hds rule init out).runAlgorithm w.team)
      w h (C * (w.n * Nat.log2 w.n + w.D) + C) := by
  intro e htime h0 hok
  obtain ⟨r, hr, hcover, hout⟩ := (hC _ _ (toTRun hw hkn h e htime h0 hok) (toTRun_disp hw hkn h e htime h0 hok)
      hw.2.2.2.2.2.1.1).2.2
  change r ≤ C * (w.n * Nat.log2 w.n + w.D) + C at hr
  exact ⟨r, by omega, hcover, hout⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `rule` has a certificate `BflyCert ds rule init out C` (`hC`), `w` is admitted (`hw`) and `w.team = w.n` (`hkn`), then the algorithm `toAlg ds hds rule init out` solves `model_butterflies` on `w`, combining `time_bound` with the agent count, silence and register boundedness from `reg_bound`. -/
theorem solves {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : BflyCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_butterflies.instanceOk axes_butterflies w) (hkn : w.team = w.n) :
    model_butterflies.Solves (toAlg ds hds rule init out) w := by
  have hag : ((toProgram ds hds rule init out).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  change parts_butterflies.graphTask axes_butterflies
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
/-- If `rule` has a certificate `BflyCert ds rule init out C` (`hC`), `w` is admitted (`hw`) and `w.team = w.n` (`hkn`), then the running time of `toAlg ds hds rule init out` on `w` in `model_butterflies` is at most `C * (w.n * Nat.log2 w.n + w.D) + C`, and the time is bounded on `w`, by `time_bound` and the least-time bound for the run program. -/
theorem time_le {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : BflyCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_butterflies.instanceOk axes_butterflies w) (hkn : w.team = w.n) :
    model_butterflies.time (toAlg ds hds rule init out) w ≤
        C * (w.n * Nat.log2 w.n + w.D) + C ∧
      model_butterflies.timeBounded (toAlg ds hds rule init out) w := by
  have hag : ((toProgram ds hds rule init out).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  have hTB := time_bound hds hC hw hkn hag
  exact ⟨Compose.leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
/-- If `rule` has a certificate `BflyCert ds rule init out C` (`hC`), `w` is admitted (`hw`), `w.team = w.n` (`hkn`) and `w.n = 1` (`hn`), then at most one memory state is ever used on `w`: the cardinality of `parts_butterflies.usedMemory` for the run program is at most `1`, namely the initial memory state of the single agent. -/
theorem usedMemory_card_one_le {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : BflyCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_butterflies.instanceOk axes_butterflies w) (hkn : w.team = w.n)
    (hn : w.n = 1) :
    (parts_butterflies.usedMemory axes_butterflies w ((toProgram ds hds rule init out).runProgram w.team)).card ≤ 1 := by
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
        (hC _ _ (toTRun hw hkn h e htime h0 hok) (toTRun_disp hw hkn h e htime h0 hok)
      hw.2.2.2.2.2.1.1).2.1 hn t i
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
/-- Unconditionally in `ds`, `rule`, `init`, `out` and `w`, the number of bits needed for the used memories on `w` is at most `Nat.clog 2 ds + w.D`: the used-memory set has at most `ds * (w.D + 1)` elements (state, data value and optional entry port), and `Nat.clog 2 (ds * (w.D + 1)) ≤ Nat.clog 2 ds + w.D`. -/
theorem usedMemory_bits_le {ds : ℕ} (hds : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ) (w : GraphAgentInstance) :
    Nat.clog 2 (parts_butterflies.usedMemory axes_butterflies w
      ((toProgram ds hds rule init out).runProgram w.team)).card ≤ Nat.clog 2 ds + w.D := by
  have hcard : (parts_butterflies.usedMemory axes_butterflies w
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
theorem label_bits_le {w : GraphAgentInstance} (hw : parts_butterflies.instanceOk axes_butterflies w)
    (hkn : w.team = w.n) : labelCharge' axes_butterflies.labelSpace w ≤ 2 * Nat.log2 w.n + 2 := by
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
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : BflyCert ds rule init out C)
    {w : GraphAgentInstance} (hw : parts_butterflies.instanceOk axes_butterflies w) (hkn : w.team = w.n) :
    model_butterflies.bits (toAlg ds hds rule init out) w ≤
      (C + Nat.clog 2 ds + 3) * (w.D * Nat.log2 w.n) + (C + Nat.clog 2 ds + 3) := by
  change Nat.clog 2 (parts_butterflies.usedMemory axes_butterflies w
      ((toProgram ds hds rule init out).runProgram w.team)).card +
    parts_butterflies.registerBits axes_butterflies w ((toProgram ds hds rule init out).runProgram w.team) +
    labelCharge' axes_butterflies.labelSpace w ≤ _
  have hreg := (reg_bound hds hC hw hkn).2
  have hlab := label_bits_le hw hkn
  by_cases hn : w.n = 1
  · have hm := Nat.clog_mono_right 2 (usedMemory_card_one_le hds hC hw hkn hn)
    simp [hn] at hreg hlab ⊢
    have : Nat.clog 2 1 = 0 := by decide
    omega
  · have hn2 : 2 ≤ w.n := by have := w.hteam; omega
    have hD := degree_pos hw.2.2.2.2.2.1.2 hn2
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
/-- The one-node instance is admitted by `model_butterflies` (`⊥` on one node is bipartite and
connected, the one-agent start is injective). -/
theorem oneInst_ok : parts_butterflies.instanceOk axes_butterflies oneInst := by
  refine ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, ?_, ⟨?_, oneInst_connected⟩,
    fun h => (show False from h).elim, fun _ u v huv => huv.symm, ?_, ?_⟩
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · show SimpleGraph.Colorable (⊥ : SimpleGraph (Fin 1)) 2
    exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun h => h.elim)⟩
  · show 1 ≤ 1; exact le_rfl
  · exact ⟨Compose.partsOf_graphSize_ok axes_butterflies familyGoal oneInst, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Survey.SubgraphCountingAgents.Models MobilityMatters.Formalization in
theorem meets_on_full_team {ds : ℕ} (hds : 1 ≤ ds) {rule : TRule ds} {init : ∀ D, TMem ds D}
    {out : ∀ D, TMem ds D → Option ℕ} {C : ℕ} (hC : BflyCert ds rule init out C) :
    Claims.subgraph_counting_agents.obligation_Chand2025Butterfly_butterflies_0_at_model := by
  unfold Claims.subgraph_counting_agents.obligation_Chand2025Butterfly_butterflies_0_at_model
    Claims.subgraph_counting_agents.obligation_Chand2025Butterfly_butterflies_0
  let alg := toAlg ds hds rule init out
  have hadm : ∀ w, Covers model_butterflies .finite 0 alg w →
      parts_butterflies.instanceOk axes_butterflies w :=
    fun w hw => (Compose.composeU_admits axes_butterflies familyGoal false parts_butterflies alg w).1
      ((Covers_finite _ _ _ _).1 hw)
  refine ⟨alg, 0, ⟨⟨oneInst, ?_, rfl⟩, trivial,
    ⟨C + Nat.clog 2 ds + 3, fun w hw => ?_⟩, ⟨⟨C, fun w hw => ?_⟩, fun w hw => ?_⟩,
    fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2
      ((Compose.composeU_admits axes_butterflies familyGoal false parts_butterflies alg oneInst).2 oneInst_ok)
  · exact bits_le hds hC (hadm w hw.1) hw.2
  · exact (time_le hds hC (hadm w hw.1) hw.2).1
  · exact (time_le hds hC (hadm w hw.1) hw.2).2
  · exact solves hds hC (hadm w hw.1) hw.2

/-- **The row from a certified rule**: a rule with `BflyCert` gives one uniform program that, on
every admitted instance of `model_butterflies` with `team = size`, reports the butterfly count
at every node within `O(n log n + D)` rounds, with `O(D log n)` bits. -/
theorem row_of_bflyCert (ds : ℕ) (hds : 1 ≤ ds) (rule : TRule ds) (init : ∀ D, TMem ds D)
    (out : ∀ D, TMem ds D → Option ℕ) (C : ℕ) (hC : BflyCert ds rule init out C) :
    Claims.subgraph_counting_agents.obligation_Chand2025Butterfly_butterflies_0_at_model := by
  exact meets_on_full_team hds hC

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyBridge
