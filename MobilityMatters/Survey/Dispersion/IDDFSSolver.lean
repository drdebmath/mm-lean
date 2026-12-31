module

public import MobilityMatters.Survey.Dispersion.IDDFSEngine
public import MobilityMatters.Survey.Dispersion.Models.Common
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.NLeEdges

@[expose] public section

/-!
# The ID-DFS walker solves dispersion, with its time and its memory (11 Nov 2026)

For axes with readable co-located agents, unique labels, `k ≤ n`, a connected topology, the
synchronous timing, uniform agents, and either no faults or crash faults with a budget of at most
one, the ID-DFS program (`idAlg`):

* meets the goal on every admitted instance (`id_solves`);
* within `3 + 4 (B + 1)` rounds, `B = min (∑ deg + k) (k (D + 1))` (`id_time_le`);
* with at most `⌈log₂ (D + 1)⌉ + 8 (k + 1) (size (D + 2) + 1)` bits (`id_bits_le`), in the measure
  of `assembleUniform` (memory contents plus the register).

The graph facts used by the rows: `∑ deg ≤ 2 m` (`sum_degree_le`), `n ≤ m + 1` for a connected
graph (`n_le_edges`), and a connected graph whose nodes have at most one port has at most two
nodes (`n_le_two`).
-/

namespace MobilityMatters.Survey.Dispersion.IDDFSSolver

open Classical MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.IDDFS
open MobilityMatters.Survey.Dispersion.IDDFSEngine
open MobilityMatters.Survey.Dispersion.Models (familyGoal)
open MobilityMatters.Survey.Dispersion.GraphFacts (knowledgeOf_control_of_ne_boundN degree_eq_H
  sum_degree_le n_le_two)

/-! ## Graph facts

`degree_eq_H`, `sum_degree_le` and `n_le_two` are the lemmas of the family lemma file
`GraphFacts` (dedup batch 16, hub task 4636); only `n_le_edges` is proved here. -/

/-- **A connected graph has at least `n − 1` edges.** -/
theorem n_le_edges (w : GraphAgentInstance) (hc : w.H.Connected) : w.n ≤ instanceEdges w + 1 :=
  MobilityMatters.Survey.Dispersion.Shared.n_le_edges w hc

/-! ## The faults of an admitted execution -/

/-- **Faults of an admitted execution.** Under no faults, or crash faults with a budget of at most
one, any execution that satisfies the model's `execOk` has a fault record `F : Faults e` whose faulty
set `F.C` contains no member of the good team. It is used by `id_timeBound`, `reg_size` and
`id_solves` to obtain the fault set that `run_final` needs. -/
theorem faults_of_ok (axes : GraphAgentAxes)
    (hfault : axes.faults = .none ∨ (axes.faults = .crash ∧ axes.crashes ≤ 1))
    (w : GraphAgentInstance) (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (hok : (partsOf axes familyGoal).execOk axes w h e)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∃ F : Faults e, ∀ i ∈ F.C, i ∉ goodTeamOf (p := P w.team) (w := w) := by
  rcases hfault with hf | ⟨hf, hbud⟩
  · have hnf : NoFaults e := execOk_noFaults hf hok hglob
    exact ⟨⟨∅, Set.subsingleton_empty, fun _ => 0, fun t i _ => hnf t i,
      fun t i hi => absurd hi (Set.notMem_empty _)⟩, fun i hi => absurd hi (Set.notMem_empty _)⟩
  · obtain ⟨d, hat, hgood⟩ : ∃ d : CrashData e, AtMostFaulty axes.crashes d.crashed ∧
        ∀ i ∈ d.crashed, i ∉ goodTeamOf (p := P w.team) (w := w) := by
      have hok1 : (faultsOf axes.faults).execOk axes.crashes (idsOf axes.ids).visible h e :=
        ((Parts.execOk_of_glob_false _ axes hglob).1 hok).1
      rw [hf] at hok1; exact hok1
    have hsub : d.crashed.Subsingleton := by
      obtain ⟨hfin, hcard⟩ := hat
      have : d.crashed.ncard ≤ 1 := le_trans hcard hbud
      intro a ha b hb
      exact (Set.ncard_le_one hfin).1 this a ha b hb
    refine ⟨⟨d.crashed, hsub, d.crashAt, fun t i hfi => ?_, fun t i hi ht => (d.crashes i hi).2 t ht⟩,
      hgood⟩
    by_cases hi : i ∈ d.crashed
    · exact (d.crashes i hi).1 t (hfi.resolve_left (not_not.2 hi))
    · exact d.correct t i hi

/-! ## The solver -/

section solver

variable (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
  (hfault : axes.faults = .none ∨ (axes.faults = .crash ∧ axes.crashes ≤ 1))
  (hids : axes.ids = .unique) (hls : axes.labelSpace = .team) (hcount : axes.count = .kLeN)
  (hsync : axes.timing = .sync) (htop : (topologyOf axes.topology).connected)
  (hknow : axes.knowledge ≠ .boundN)

/-- The uniform algorithm of the ID-DFS walker. -/
noncomputable def idAlg : (partsOf axes familyGoal).UniformAlgo :=
  ⟨idProgram, fun hc => idProgram_admissible axes hcomm (cast (communicationOf_isNone _) hc)⟩

/-- The bound on `∑ sc`. -/
def bnd (w : GraphAgentInstance) : ℕ := min (∑ v, w.G.degree v + w.team) (w.team * (w.D + 1))

/-- The settling round. -/
def tEnd (w : GraphAgentInstance) : ℕ := 3 + 4 * (bnd w + 1)

/-- The register bound. -/
def regB (w : GraphAgentInstance) : ℕ := 8 * ((w.team + 1) * (Nat.size (w.D + 2) + 1))

include hfault hids hls hcount htop in
/-- **Every admitted synchronous run**: the agents that never crash are on distinct nodes for
ever from the round `tEnd`. -/
theorem run_final (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (hs : ∀ t, e.sched t = Set.univ) (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (P w.team) h)
    (F : Faults e) :
    (∀ a b, a ∉ F.C → b ∉ F.C → a ≠ b → ePos e (tEnd w) a ≠ ePos e (tEnd w) b) ∧
      ∀ t, tEnd w ≤ t → ∀ a, a ∉ F.C → ePos e t a = ePos e (tEnd w) a := by
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 htop
  let R := toIRun axes hids hw hls h e hs h0 F hcount hconn
  have hB : ∀ i t rest VS V sc, R.EInv i t rest VS V sc → ∑ v, sc v ≤ bnd w := by
    intro i t rest VS V sc hI
    have h1 := IRun.sum_bound_deg hI
    have h2 := IRun.sum_bound_team hI
    have h3 : (P w.team).agents * (w.D + 1) = w.team * (w.D + 1) := by rw [h]
    have h4 : (P w.team).agents = w.team := h
    refine le_min ?_ ?_
    · have : ∑ v, R.G.degree v = ∑ v, w.G.degree v := rfl
      omega
    · omega
  exact R.disperses (bnd w) hB

include hfault hids hls hcount hsync htop in
/-- **The ID-DFS walker is time-bounded by `tEnd w`.** On every admitted instance, every synchronous
admitted execution from the initial configuration has the non-crashing agents on distinct nodes,
and staying there, from round `tEnd w` on. It combines `faults_of_ok` with `run_final`, and is used
by `id_time_le`. -/
theorem id_timeBound (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (h : (P w.team).agents = w.team)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes familyGoal).TimeBound axes
      ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
        (idAlg axes hcomm) () w.team).1 w h (tEnd w) := by
  intro e htime h0 hok
  have hs : ∀ t, e.sched t = Set.univ := by
    have htime' : (timingOf axes.timing).predicate e.sched := htime
    rw [hsync] at htime'; exact htime'
  obtain ⟨F, hgood⟩ := faults_of_ok axes hfault w h e hok hglob
  obtain ⟨hd, hst⟩ := run_final axes hfault hids hls hcount htop w hw h e hs h0 F
  refine ⟨tEnd w, by omega, ?_⟩
  exact ⟨fun a b ha hb hab => hd a b (fun hc => hgood a hc ha) (fun hc => hgood b hc hb) hab,
    fun t ht a ha => hst t ht a (fun hc => hgood a hc ha)⟩

include hfault hids hls hcount hsync htop in
/-- **Every register the agents hold has at most `regB` bits.** -/
theorem reg_size (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (r : (P w.team).Reg) (hr : r ∈ (partsOf axes familyGoal).usedRegs axes w (P w.team))
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (P w.team).regBits r ≤ regB w := by
  obtain ⟨h, e, t, i, htime, h0, hok, _, _, hr⟩ := hr
  have ht : (timingOf axes.timing).predicate e.sched := htime
  have hs : ∀ t, e.sched t = Set.univ := by rw [hsync] at ht; exact ht
  obtain ⟨F, -⟩ := faults_of_ok axes hfault w h e hok hglob
  have hinv := inv_all axes hids hw hls h e hs h0 F t i
  change Nat.size r ≤ _
  rw [← hr]
  change Nat.size (eLight e t i).reg ≤ _
  rw [hinv.2.1]
  exact size_enc_le w.D w.team _ hinv.1

include hfault hids hls hcount hsync htop in
/-- **The register bound.** On an admitted instance the registers of the ID-DFS walker are bounded
(`RegBoundedOn`), and the register size is at most `regB w` bits. It follows from `reg_size`, and
is used by `id_solves` and `id_bits_le`. -/
theorem reg_bound (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (partsOf axes familyGoal).RegBoundedOn axes w (P w.team) ∧
      (partsOf axes familyGoal).registerBits axes w (P w.team) ≤ regB w := by
  have hb : ∀ z ∈ (P w.team).regBits '' (partsOf axes familyGoal).usedRegs axes w (P w.team),
      z ≤ regB w := by
    rintro _ ⟨r, hr, rfl⟩
    exact reg_size axes hfault hids hls hcount hsync htop w hw r hr hglob
  exact ⟨⟨_, hb⟩, csSup_le' hb⟩

include hfault hids hls hcount hsync htop in
/-- **The ID-DFS walker meets the goal on every admitted instance.** -/
theorem id_solves (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).Solves (idAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes familyGoal).graphTask axes
    ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      (idAlg axes hcomm) () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent idProgram (idAlg axes hcomm).2 w.team,
    (reg_bound axes hfault hids hls hcount hsync htop w hw hglob).1⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  have hs : ∀ t, e.sched t = Set.univ := by
    have htime' : (timingOf axes.timing).predicate e.sched := htime
    rw [hsync] at htime'; exact htime'
  obtain ⟨F, hgood⟩ := faults_of_ok axes hfault w h e hok hglob
  obtain ⟨hd, hst⟩ := run_final axes hfault hids hls hcount htop w hw h e hs h0 F
  exact ⟨tEnd w, fun a b ha hb hab => hd a b (fun hc => hgood a hc ha) (fun hc => hgood b hc hb) hab,
    fun t ht a ha => hst t ht a (fun hc => hgood a hc ha)⟩

include hfault hids hls hcount hsync htop in
/-- **The time** of the ID-DFS walker is at most `tEnd`, and is a uniform bound. -/
theorem id_time_le (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).time (idAlg axes hcomm) w ≤ tEnd w ∧
      (composeU axes familyGoal false (partsOf axes familyGoal)).timeBounded (idAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hTB := id_timeBound axes hcomm hfault hids hls hcount hsync htop w hw hag hglob
  exact ⟨leastTime_le hag _ hTB, ⟨hag, _, hTB⟩⟩

include hfault hids hls hcount hsync htop hknow in
/-- **The memory** of the ID-DFS walker in the measure of `assembleUniform`. -/
theorem id_bits_le (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (idAlg axes hcomm) w ≤
      Nat.clog 2 (w.D + 1) + regB w := by
  change (partsOf axes familyGoal).instanceBits axes w (P w.team) ≤ _
  unfold Parts.instanceBits
  change (knowledgeOf axes.knowledge).control _ _ + _ ≤ _
  rw [knowledgeOf_control_of_ne_boundN _ hknow]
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

/-! ## Arithmetic for the rows -/

/-- `size (D + 2) ≤ 3 log₂ D` for `D ≥ 2`. -/
theorem size_le_log (D : ℕ) (hD : 2 ≤ D) : Nat.size (D + 2) ≤ 3 * Nat.log2 D := by
  have hl : 1 ≤ Nat.log2 D := by
    rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hD)
  have h1 : D < 2 ^ (Nat.log2 D + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) D
  have h2 : D + 2 < 2 ^ (Nat.log2 D + 2) := by
    have : 2 ^ (Nat.log2 D + 2) = 2 * 2 ^ (Nat.log2 D + 1) := by ring
    have h3 : 2 ≤ 2 ^ (Nat.log2 D + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Nat.log2 D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := Nat.size_le.mpr h2
  omega

/-- `⌈log₂ (D + 1)⌉ ≤ 2 log₂ D` for `D ≥ 2`. -/
theorem clog_le_log (D : ℕ) (hD : 2 ≤ D) : Nat.clog 2 (D + 1) ≤ 2 * Nat.log2 D := by
  have hl : 1 ≤ Nat.log2 D := by
    rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hD)
  have h1 : D < 2 ^ (Nat.log2 D + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) D
  have : Nat.clog 2 (D + 1) ≤ Nat.log2 D + 1 := Nat.clog_le_of_le_pow (by omega)
  omega

/-- **The memory bound in the form `O(k log Δ)`**: `⌈log₂ (D + 1)⌉ + regB + ⌈log₂ k⌉ ≤
100 k log₂ D + 100` on every connected instance with `k ≤ n`. -/
theorem mem_le (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    Nat.clog 2 (w.D + 1) + regB w + Nat.clog 2 w.team ≤ 100 * (w.team * Nat.log2 w.D) + 100 := by
  have hk := w.hteam
  have hck : Nat.clog 2 w.team ≤ w.team := by
    have := Nat.clog_le_of_le_pow (b := 2) (show w.team ≤ 2 ^ w.team from
      (Nat.lt_two_pow_self).le)
    exact this
  unfold regB
  by_cases hD : 2 ≤ w.D
  · have h1 := size_le_log w.D hD
    have h2 := clog_le_log w.D hD
    have hl : 1 ≤ Nat.log2 w.D := by
      rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hD)
    have h3 : 8 * ((w.team + 1) * (Nat.size (w.D + 2) + 1)) ≤
        8 * ((w.team + 1) * (4 * Nat.log2 w.D)) :=
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ (by omega))
    have h4 : 8 * ((w.team + 1) * (4 * Nat.log2 w.D)) ≤ 64 * (w.team * Nat.log2 w.D) := by
      have : (w.team + 1) ≤ 2 * w.team := by omega
      calc 8 * ((w.team + 1) * (4 * Nat.log2 w.D)) = 32 * ((w.team + 1) * Nat.log2 w.D) := by ring
        _ ≤ 32 * ((2 * w.team) * Nat.log2 w.D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
        _ = 64 * (w.team * Nat.log2 w.D) := by ring
    have h5 : Nat.log2 w.D ≤ w.team * Nat.log2 w.D := Nat.le_mul_of_pos_left _ hk
    have h6 : w.team ≤ w.team * Nat.log2 w.D := Nat.le_mul_of_pos_right _ hl
    omega
  · have hn := n_le_two w hc (by omega)
    have hk2 : w.team ≤ 2 := by omega
    have hs : Nat.size (w.D + 2) ≤ 2 := Nat.size_le.mpr (by omega)
    have hcd : Nat.clog 2 (w.D + 1) ≤ 1 := Nat.clog_le_of_le_pow (by omega)
    have : 8 * ((w.team + 1) * (Nat.size (w.D + 2) + 1)) ≤ 8 * (3 * 3) :=
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul (by omega) (by omega))
    omega

/-- **The time bound in the form `O(m)`**: `tEnd ≤ 12 m + 11`. -/
theorem tEnd_le_edges (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    tEnd w ≤ 12 * instanceEdges w + 11 := by
  unfold tEnd bnd
  have h1 := sum_degree_le w
  have h2 := n_le_edges w hc
  have : min (∑ v, w.G.degree v + w.team) (w.team * (w.D + 1)) ≤ ∑ v, w.G.degree v + w.team :=
    min_le_left _ _
  omega

/-- **The time bound in the form `O(min (m, k Δ))`**: `tEnd ≤ 12 min (m, k D) + 19`. -/
theorem tEnd_le_min (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    tEnd w ≤ 12 * min (instanceEdges w) (w.team * w.D) + 19 := by
  unfold tEnd bnd
  have h1 := sum_degree_le w
  have h2 := n_le_edges w hc
  have hk := w.hteam
  by_cases hD : 1 ≤ w.D
  · have ha : min (∑ v, w.G.degree v + w.team) (w.team * (w.D + 1)) ≤
        3 * min (instanceEdges w) (w.team * w.D) + 1 := by
      rcases le_total (instanceEdges w) (w.team * w.D) with hm | hm
      · rw [min_eq_left hm]
        exact (min_le_left _ _).trans (by omega)
      · rw [min_eq_right hm]
        refine (min_le_right _ _).trans ?_
        have : w.team ≤ w.team * w.D := Nat.le_mul_of_pos_right _ hD
        nlinarith
    omega
  · have hD0 : w.D = 0 := by omega
    have hn := n_le_two w hc (by omega)
    have : min (∑ v, w.G.degree v + w.team) (w.team * (w.D + 1)) ≤ w.team * (w.D + 1) :=
      min_le_right _ _
    have e1 : w.team * (w.D + 1) = w.team := by rw [hD0]; ring
    omega

end MobilityMatters.Survey.Dispersion.IDDFSSolver
