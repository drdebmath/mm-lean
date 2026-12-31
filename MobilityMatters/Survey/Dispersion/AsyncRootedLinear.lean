module

public import MobilityMatters.Survey.Dispersion.AsyncLinearTimeBridge
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinearRun

@[expose] public section

/-!
# The rooted companion row of [Pattanayak2025OptimalAsync] Thm 2 over `model_async` (hub task 512)

The row `obligation_Pattanayak2025OptimalAsync_async_3_rooted` (generated, Lean 989071b7c):
over `model_async` and the class of ROOTED starts (`Graphs.Rooted w.start`, every agent on one
node; [Pattanayak2025OptimalAsync] Thm 2 p. 19 and Alg 5), one uniform program disperses within
`O(k)` epochs with `O(log₂ (k + D))` bits.  The arbitrary-start row `async_3` (§6 p. 20, a sketch)
is not this file's.

The engine half is the bridge of hub task 508 (`AsyncLinearTimeBridge`: `toProgram`, `toARun`,
`epochsBy_exists`, `clog_mem_le`, `GraphFacts.oneDispInst`), restricted here to rooted instances: an engine run
on a rooted instance is an `ARun` whose agents all start on one node (`toARun_rooted`), on a port
graph without self-loops (`maskG_noLoop`: the instances are simple graphs, as in the paper).  The
research half is `AsyncRootedLinearRun.exists_rootedLinearCert` (a rule with `RootedLinearCert`,
P25 Alg 5; hub task 3378).

| source | Lean name | status |
|---|---|---|
| engine bridge (no source): a run on a rooted instance is a rooted `ARun` | `toARun_rooted` | PROVED |
| engine bridge (no source): the port graph of a run has no self-loop | `maskG_noLoop` | PROVED |
| engine bridge, given `RootedLinearCert` | `async_3_rooted_of_rootedLinearCert` | PROVED (CONDITIONAL on its hypothesis) |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Alg 5 (row `async_3_rooted`) | `obligation_Pattanayak2025OptimalAsync_async_3_rooted_at_model` | PROVED (from `exists_rootedLinearCert`, hub task 3378) |
| non-vacuity: a rooted instance admitted by `model_async` | `obligation_Pattanayak2025OptimalAsync_async_3_rooted_at_model_inhabited` | PROVED |

Constants: time `≤ C·k + C` epochs; memory `≤ (C + ⌈log₂ ds⌉ + 2)·(log₂ (k + D) + 1)`: the memory
contents used, the register and the identifier charge `⌈log₂ k⌉` of `composeTCounted` (the
`Ω(log k)` part of the bound is that charge, finding "identifier charge").  Readings (audit #197):
async = fair SSYNC with atomic Look-Compute-Move (A1: the bound certifies SSYNC only), time in
epochs, stabilisation goal, `D` for `Δ`, co-located reads only (N1), ids `[0, k)`.
The rule also reads the port numbers at the far ends of all ports of its node (the engine's `arrival` view)
before anybody has crossed the edges; in the paper (p. 11) an agent learns such a number only on
arrival.  So the row holds in the engine's view, which shows more than the paper's.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeBridge
open MobilityMatters.Survey.Dispersion.AsyncRootedLinearRun
open MobilityMatters.Survey.Dispersion.EngineMask

/-- **A run on a rooted instance is a rooted `ARun`**: every agent is at the start node of the
instance at round 0. -/
theorem toARun_rooted (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D)
    (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w)
    (hroot : MobilityMatters.Graphs.Rooted w.start)
    (h : ((toProgram ds hds rule init).runProgram w.team).agents = w.team)
    (e : Exec ds hds rule init w w.team) (hfair : e.sched.Fair)
    (h0 : e.conf 0 = (Compose.partsOf axes_async familyGoal).initialConf w
      ((toProgram ds hds rule init).runProgram w.team) h)
    (hnf : Common.NoFaults e) (i j : Fin ((toProgram ds hds rule init).runProgram w.team).agents) :
    (toARun ds hds rule init w hw h e hfair h0 hnf).pos 0 i =
      (toARun ds hds rule init w hw h e hfair h0 hnf).pos 0 j := by
  change ePos e 0 i = ePos e 0 j
  unfold ePos
  rw [h0]
  exact hroot (Fin.cast h i) (Fin.cast h j)

/-- **No self-loop in the port graph of a run**: the valid ports of an instance are the edges of its
simple graph `w.H` (`GraphAgentInstance.compat`), and the engine's mask (`maskG`, the graph of
`toARun`) keeps the valid ports.  This is the paper's "simple ... graph"
([Pattanayak2025OptimalAsync] §2, PDF p. 6), and it holds on every instance, so the row
needs no extra condition on its instances. -/
theorem maskG_noLoop (w : GraphAgentInstance) :
    ∀ x (p : Fin w.D), p.val < (maskG w.G).degree x → (maskG w.G).nbr x p ≠ x := by
  intro x p hp h
  rw [maskG_nbr w.G x p hp] at h
  exact w.H.loopless.irrefl x ((w.compat x x).2 ⟨p, hp, h⟩)

/-- **The registers** on a rooted instance. -/
theorem reg_bound (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : RootedLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w)
    (hroot : MobilityMatters.Graphs.Rooted w.start) :
    (Compose.partsOf axes_async familyGoal).RegBoundedOn axes_async w
        ((toProgram ds hds rule init).runProgram w.team) ∧
      (Compose.partsOf axes_async familyGoal).registerBits axes_async w
        ((toProgram ds hds rule init).runProgram w.team) ≤ C * Nat.log2 (w.team + w.D) + C := by
  have hb : ∀ z ∈ ((toProgram ds hds rule init).runProgram w.team).regBits ''
      (Compose.partsOf axes_async familyGoal).usedRegs axes_async w
        ((toProgram ds hds rule init).runProgram w.team),
      z ≤ C * Nat.log2 (w.team + w.D) + C := by
    rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, hr⟩, rfl⟩
    have hnf : Common.NoFaults e := Compose.execOk_noFaults rfl hok
    let R := toARun ds hds rule init w hw h e htime h0 hnf
    have h1 : Nat.size (e.conf t i).1.2.reg ≤ C * Nat.log2
        (((toProgram ds hds rule init).runProgram w.team).agents + w.D) + C :=
      (hC _ _ _ R (maskG_noLoop w) (toARun_rooted ds hds rule init w hw hroot h e htime h0 hnf)).1 t i
    have h2 : ((toProgram ds hds rule init).runProgram w.team).agents = w.team := h
    have h3 : C * Nat.log2 (((toProgram ds hds rule init).runProgram w.team).agents + w.D) + C =
        C * Nat.log2 (w.team + w.D) + C := by rw [h2]
    change Nat.size r ≤ _
    rw [← hr]
    omega
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

/-- **The time** on a rooted instance: the goal holds after `C·k + C` epochs. -/
theorem time_bound (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : RootedLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w)
    (hroot : MobilityMatters.Graphs.Rooted w.start)
    (h : ((toProgram ds hds rule init).runProgram w.team).agents = w.team) :
    (Compose.partsOf axes_async familyGoal).EpochTimeBound axes_async
      ((toProgram ds hds rule init).runAlgorithm w.team) w h (C * w.team + C) := by
  intro e htime h0 hok r hr
  have hnf : Common.NoFaults e := Compose.execOk_noFaults rfl hok
  let R := toARun ds hds rule init w hw h e htime h0 hnf
  have h2 : ((toProgram ds hds rule init).runProgram w.team).agents = w.team := h
  have hr' : EpochsBy R.act (C * ((toProgram ds hds rule init).runProgram w.team).agents + C) r := by
    have h3 : C * ((toProgram ds hds rule init).runProgram w.team).agents + C = C * w.team + C := by
      rw [h2]
    rw [h3]; exact hr
  obtain ⟨r', hr'r, hdist, hstay⟩ :=
    (hC _ _ _ R (maskG_noLoop w) (toARun_rooted ds hds rule init w hw hroot h e htime h0 hnf)).2 r hr'
  exact ⟨r', hr'r, fun a b _ _ hab => hdist a b hab, fun t ht a _ => hstay t ht a⟩

/-- **The program meets the goal** on every admitted rooted instance. -/
theorem solves (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : RootedLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w)
    (hroot : MobilityMatters.Graphs.Rooted w.start) :
    (Compose.composeU axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).Solves
      (toAlg ds hds rule init) w := by
  have hag : ((toProgram ds hds rule init).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  change (Compose.partsOf axes_async familyGoal).graphTask axes_async
    ((Compose.partsOf axes_async familyGoal).uniformRun (axes := axes_async) (goal := familyGoal)
      (epochs := true) (toAlg ds hds rule init) () w.team).1 w _
  refine ⟨hag, ⟨Compose.runProgram_silent _ (toAlg ds hds rule init).2 w.team,
    (reg_bound ds hds rule init C hC w hw hroot).1⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  have hnf : Common.NoFaults e := Compose.execOk_noFaults rfl hok
  let R := toARun ds hds rule init w hw h e htime h0 hnf
  obtain ⟨r, hr⟩ := epochsBy_exists R.act R.hfair
    (C * ((toProgram ds hds rule init).runProgram w.team).agents + C)
  obtain ⟨r', -, hdist, hstay⟩ :=
    (hC _ _ _ R (maskG_noLoop w) (toARun_rooted ds hds rule init w hw hroot h e htime h0 hnf)).2 r hr
  exact ⟨r', fun a b _ _ hab => hdist a b hab, fun t ht a _ => hstay t ht a⟩

/-- **The time** on a rooted instance is at most `C·k + C` epochs, and is a uniform bound. -/
theorem time_le (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : RootedLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w)
    (hroot : MobilityMatters.Graphs.Rooted w.start) :
    (Compose.composeU axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).time
        (toAlg ds hds rule init) w ≤ C * w.team + C ∧
      (Compose.composeU axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).timeBounded
        (toAlg ds hds rule init) w := by
  have hag : ((toProgram ds hds rule init).runProgram w.team).agents = w.team :=
    Nat.max_eq_right w.hteam
  have hTB := time_bound ds hds rule init C hC w hw hroot hag
  exact ⟨Compose.leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

/-- **The memory** on a rooted instance, in the counted measure. -/
theorem bits_le (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ)
    (hC : RootedLinearCert ds rule init C) (w : GraphAgentInstance)
    (hw : (Compose.partsOf axes_async familyGoal).instanceOk axes_async w)
    (hroot : MobilityMatters.Graphs.Rooted w.start) :
    (Compose.composeTCounted axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).bits
        (toAlg ds hds rule init) w ≤
      (C + Nat.clog 2 ds + 2) * Nat.log2 (w.team + w.D) + (C + Nat.clog 2 ds + 2) := by
  have h1 := Compose.composeTCounted_bits_le axes_async familyGoal true
    (Compose.partsOf axes_async familyGoal) (toAlg ds hds rule init) w
  have h2 : (Compose.composeU axes_async familyGoal true (Compose.partsOf axes_async familyGoal)).bits
      (toAlg ds hds rule init) w ≤
      Nat.clog 2 (1 * (ds * (w.D + 1))) + (C * Nat.log2 (w.team + w.D) + C) := by
    change (Compose.partsOf axes_async familyGoal).instanceBits axes_async w
      ((toProgram ds hds rule init).runProgram w.team) ≤ _
    unfold Compose.Parts.instanceBits
    change Nat.clog 2 _ + _ ≤ _
    have h3 := (reg_bound ds hds rule init C hC w hw hroot).2
    have h4 : ((Compose.partsOf axes_async familyGoal).usedMemory axes_async w
        ((toProgram ds hds rule init).runProgram w.team)).card ≤ 1 * (ds * (w.D + 1)) := by
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_option, Fintype.card_fin]
      exact le_rfl
    have h5 := Nat.clog_mono_right 2 h4
    omega
  have h6 := clog_mem_le ds w.team w.D w.hteam
  have h7 := Compose.clog_le_log2_add w.team w.D
  have h8 : (C + Nat.clog 2 ds + 2) * Nat.log2 (w.team + w.D) =
      C * Nat.log2 (w.team + w.D) + Nat.clog 2 ds * Nat.log2 (w.team + w.D) +
        2 * Nat.log2 (w.team + w.D) := by ring
  have h9 := Nat.zero_le (Nat.clog 2 ds * Nat.log2 (w.team + w.D))
  change (Compose.composeTCounted axes_async familyGoal true
    (Compose.partsOf axes_async familyGoal)).bits (toAlg ds hds rule init) w ≤ _ at h1
  omega

/-- The one-node, one-agent instance is rooted. -/
theorem oneInst_rooted : MobilityMatters.Graphs.Rooted GraphFacts.oneDispInst.start := fun _ _ => rfl

/-- **The bridge, rooted**: a rule with a rooted certificate proves the companion row over the
rooted starts (its program is `toProgram ds hds rule init`). -/
theorem async_3_rooted_of_rootedLinearCert (ds : ℕ) (hds : 1 ≤ ds) (rule : ARule ds)
    (init : ∀ D, AMem ds D) (C : ℕ) (hC : RootedLinearCert ds rule init C) :
    Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3_rooted model_async
      model_async_assumptions (fun w => MobilityMatters.Graphs.Rooted w.start) := by
  unfold Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3_rooted
  have hadm : ∀ w, Covers model_async .finite 0 (toAlg ds hds rule init) w →
      (Compose.partsOf axes_async familyGoal).instanceOk axes_async w :=
    fun w hw => (Compose.composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨toAlg ds hds rule init, 0, ⟨⟨GraphFacts.oneDispInst, ?_, oneInst_rooted⟩, trivial,
    ⟨C + Nat.clog 2 ds + 2, fun w hw => ?_⟩, ⟨⟨C, fun w hw => ?_⟩, fun w hw => ?_⟩,
    fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((Compose.composeU_admits _ _ _ _ _ _).2 oneInst_ok)
  · exact bits_le ds hds rule init C hC w (hadm w hw.1) hw.2
  · exact (time_le ds hds rule init C hC w (hadm w hw.1) hw.2).1
  · exact (time_le ds hds rule init C hC w (hadm w hw.1) hw.2).2
  · exact solves ds hds rule init C hC w (hadm w hw.1) hw.2

/-- **Row `async_3_rooted` at `model_async`** ([Pattanayak2025OptimalAsync] Thm 2 p. 19, Alg 5,
rooted starts): one uniform program disperses every admitted rooted instance within `O(k)` epochs
with `O(log₂ (k + D))` bits.  From `exists_rootedLinearCert`. -/
theorem obligation_Pattanayak2025OptimalAsync_async_3_rooted_at_model :
    Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3_rooted
      (M := model_async) (hassumptions := model_async_assumptions)
      (instances := fun w => MobilityMatters.Graphs.Rooted w.start) := by
  obtain ⟨ds, hds, rule, init, C, hC⟩ := exists_rootedLinearCert
  exact async_3_rooted_of_rootedLinearCert ds hds rule init C hC

/-- **Non-vacuity**: the class of rooted starts has a member that `model_async` admits for some
program (the one-node, one-agent instance). -/
theorem obligation_Pattanayak2025OptimalAsync_async_3_rooted_at_model_inhabited :
    ∃ alg : model_async.Algo, ∃ w : model_async.World, model_async.admits alg w ∧
      (fun w => MobilityMatters.Graphs.Rooted w.start) w :=
  ⟨toAlg 1 le_rfl (fun _ _ _ m _ => (m, .stay)) (fun _ => ⟨⟨none, 0⟩, none, 0⟩),
    GraphFacts.oneDispInst,
    (Compose.composeU_admits _ _ _ _ _ _).2 oneInst_ok, oneInst_rooted⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear
