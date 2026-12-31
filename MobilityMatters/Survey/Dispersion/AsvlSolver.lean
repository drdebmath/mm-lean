module

public import MobilityMatters.Survey.Dispersion.AsvlChase
public import MobilityMatters.Survey.Dispersion.IDDFSSolver

@[expose] public section

/-!
# Asvl solves dispersion, with its time and its memory (12 Nov 2026)

For axes with readable co-located agents, unique labels, `k ≤ n`, a connected topology, the
synchronous timing and no faults, the Asvl program (`asvlAlg`, Shintaku et al. 2020):

* meets the goal on every admitted instance (`asvl_solves`);
* within `tEndA = (⌊log₂ k⌋ + 1)(8 k + 10 + Bnd)` rounds, `Bnd = 5 min(Σ deg, kD, k²) + 5`
  (`asvl_time_le`, from `ARun.dispersed` and `ARun.stable`);
* with at most `⌈log₂ (D + 1)⌉ + 8 size (k + D + 4)` bits (`asvl_bits_le`).
-/

namespace MobilityMatters.Survey.Dispersion.AsvlSolver

open Classical MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Asvl
open MobilityMatters.Survey.Dispersion.AsvlEngine
open MobilityMatters.Survey.Dispersion.Models (familyGoal)

section solver

variable (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
  (hfault : axes.faults = .none) (hids : axes.ids = .unique) (hls : axes.labelSpace = .team) (hcount : axes.count = .kLeN)
  (hsync : axes.timing = .sync) (htop : (topologyOf axes.topology).connected)
  (hknow : axes.knowledge ≠ .boundN)

/-- The uniform algorithm of Asvl. -/
noncomputable def asvlAlg : (partsOf axes familyGoal).UniformAlgo :=
  ⟨asvlProgram, fun hc => asvlProgram_admissible axes hcomm (cast (communicationOf_isNone _) hc)⟩

/-- The dispersion round. -/
noncomputable def tEndA (w : GraphAgentInstance) : ℕ :=
  (Nat.log 2 (P w.team).agents + 1) * (4 * (P w.team).agents + 4 +
    (5 * min (∑ v, w.G.degree v) (min ((P w.team).agents * w.D)
      ((P w.team).agents * (P w.team).agents)) + 5) + 4 * (P w.team).agents + 6)

/-- The register bound. -/
noncomputable def regA (w : GraphAgentInstance) : ℕ := 8 * Nat.size ((P w.team).agents + w.D + 4)

include hfault in
/-- An execution that is `execOk` for a fault-free instance (`axes.faults = .none`) has `NoFaults`.
This is `execOk_noFaults` with the fault axis fixed. `asvl_timeBound`, `reg_size` and
`asvl_solves` use it to turn the admitted-execution hypothesis into `NoFaults e`; in
`asvl_timeBound` and `asvl_solves` this supplies the `NoFaults e` hypothesis of `run_final`. -/
theorem noFaults_of_ok (w : GraphAgentInstance) (h : (P w.team).agents = w.team)
    (e : Exec w w.team) (hok : (partsOf axes familyGoal).execOk axes w h e)
    (hglob : (communicationOf axes.communication).glob = false := by decide) : NoFaults e :=
  execOk_noFaults hfault hok hglob

include hids hls hcount htop in
/-- **Every admitted synchronous fault-free run** is dispersed from `tEndA` on, for ever. -/
theorem run_final (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (hs : ∀ t, e.sched t = Set.univ) (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (P w.team) h)
    (hnf : NoFaults e) :
    (∀ a b, a ≠ b → ePos e (tEndA w) a ≠ ePos e (tEndA w) b) ∧
      ∀ t, tEndA w ≤ t → ∀ a, ePos e t a = ePos e (tEndA w) a := by
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 htop
  let R := toARun axes hids hw hls h e hs h0 hnf hcount hconn
  have hkn : w.team ≤ w.n := by
    have : (countOf axes.count).ok w.team w.n := hw.1
    rw [hcount] at this; exact this.2
  by_cases hn : 2 ≤ w.n
  · have hd := R.dispersed hn (tEndA w) le_rfl
    exact ⟨hd, fun t ht a => R.stable hd t ht a⟩
  · have hone : ∀ x y : Fin w.n, x = y := fun x y => Fin.ext (by omega)
    refine ⟨fun a b hab => absurd (Fin.ext (by have := a.isLt; have := b.isLt; omega)) hab,
      fun t _ a => hone _ _⟩

include hfault hids hls hcount hsync htop in
/-- **Time bound of the Asvl run.** On every admitted instance, the uniform run of `asvlAlg` satisfies
`TimeBound` with the round `tEndA w`: every synchronous fault-free execution from the initial
configuration is dispersed at `tEndA w` and stays so. It is obtained from `run_final`, and
`asvl_time_le` uses it. -/
theorem asvl_timeBound (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes familyGoal).TimeBound axes
      ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
        (asvlAlg axes hcomm) () w.team).1 w h (tEndA w) := by
  intro e htime h0 hok
  have hs : ∀ t, e.sched t = Set.univ := by
    have htime' : (timingOf axes.timing).predicate e.sched := htime
    rw [hsync] at htime'; exact htime'
  obtain ⟨hd, hst⟩ := run_final axes hids hls hcount htop w hw h e hs h0
    (noFaults_of_ok axes hfault w h e hok hglob)
  refine ⟨tEndA w, by omega, ?_⟩
  exact ⟨fun a b _ _ hab => hd a b hab, fun t ht a _ => hst t ht a⟩

include hfault hids hls hcount hsync htop in
/-- **Every register the agents hold has at most `regA` bits.** -/
theorem reg_size (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (r : (P w.team).Reg) (hr : r ∈ (partsOf axes familyGoal).usedRegs axes w (P w.team))
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (P w.team).regBits r ≤ regA w := by
  obtain ⟨h, e, t, i, htime, h0, hok, _, _, hr⟩ := hr
  have ht : (timingOf axes.timing).predicate e.sched := htime
  have hs : ∀ t, e.sched t = Set.univ := by rw [hsync] at ht; exact ht
  have hnf := noFaults_of_ok axes hfault w h e hok hglob
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 htop
  have hinv := reg_eq axes hids h e hs h0 hnf t i
  have hR := (toARun axes hids hw hls h e hs h0 hnf hcount hconn).reg_size t i
  change Nat.size r ≤ _
  rw [← hr]
  change Nat.size (eLight e t i).reg ≤ _
  rw [hinv.1]
  exact hR

include hfault hids hls hcount hsync htop in
/-- **Register bound of Asvl.** On every admitted instance the registers used by the Asvl program are
bounded (`RegBoundedOn`), and the register size `registerBits` is at most `regA w`. It follows from
`reg_size` and is used by `asvl_solves` and `asvl_bits_le`. -/
theorem reg_bound (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes familyGoal).RegBoundedOn axes w (P w.team) ∧
      (partsOf axes familyGoal).registerBits axes w (P w.team) ≤ regA w := by
  have hb : ∀ z ∈ (P w.team).regBits '' (partsOf axes familyGoal).usedRegs axes w (P w.team),
      z ≤ regA w := by
    rintro _ ⟨r, hr, rfl⟩
    exact reg_size axes hfault hids hls hcount hsync htop w hw r hr hglob
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

include hfault hids hls hcount hsync htop in
/-- **Asvl meets the goal on every admitted instance.** -/
theorem asvl_solves (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).Solves (asvlAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes familyGoal).graphTask axes
    ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      (asvlAlg axes hcomm) () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent asvlProgram (asvlAlg axes hcomm).2 w.team,
    (reg_bound axes hfault hids hls hcount hsync htop w hw hglob).1⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  have hs : ∀ t, e.sched t = Set.univ := by
    have htime' : (timingOf axes.timing).predicate e.sched := htime
    rw [hsync] at htime'; exact htime'
  obtain ⟨hd, hst⟩ := run_final axes hids hls hcount htop w hw h e hs h0
    (noFaults_of_ok axes hfault w h e hok hglob)
  exact ⟨tEndA w, fun a b _ _ hab => hd a b hab, fun t ht a _ => hst t ht a⟩

include hfault hids hls hcount hsync htop in
/-- **The time** of Asvl is at most `tEndA`, and is a uniform bound. -/
theorem asvl_time_le (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).time (asvlAlg axes hcomm) w ≤ tEndA w ∧
      (composeU axes familyGoal false (partsOf axes familyGoal)).timeBounded (asvlAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hTB := asvl_timeBound axes hcomm hfault hids hls hcount hsync htop w hw hag hglob
  exact ⟨leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

include hfault hids hls hcount hsync htop hknow in
/-- **The memory** of Asvl in the measure of `assembleUniform`. -/
theorem asvl_bits_le (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (asvlAlg axes hcomm) w ≤
      Nat.clog 2 (w.D + 1) + regA w := by
  change (partsOf axes familyGoal).instanceBits axes w (P w.team) ≤ _
  unfold Parts.instanceBits
  change (knowledgeOf axes.knowledge).control _ _ + _ ≤ _
  rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ hknow]
  · have h1 := (reg_bound axes hfault hids hls hcount hsync htop w hw hglob).2
    have h2 : ((partsOf axes familyGoal).usedMemory axes w (P w.team)).card ≤ w.D + 1 := by
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_option, Fintype.card_fin]
      show 1 * (1 * (w.D + 1)) ≤ w.D + 1
      omega
    have h3 := Nat.clog_mono_right 2 h2
    omega

end solver

end MobilityMatters.Survey.Dispersion.AsvlSolver
