module

public import MobilityMatters.Assemble.GraphAgentsFacts
public import MobilityMatters.Survey.CollaborativeExploration.Models.AnonymousSmallTeam
public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.AnonymousSmallTeam
public import MobilityMatters.Techniques.MemoryLowerBounds.StarWitness

@[expose] public section

/-!
# Collaborative exploration, `anonymous-small-team`: the lower-bound row over the generated model

Hub task 402.  Variant `anonymous_small_team` (anonymous graphs, a team of agents with small
memory, rooted start, synchronous), model `Models.model_anonymous_small_team`; readings and
deviations of the accepted audit, hub task 180 (commit `0af1ab19`).

| source | Lean name | status |
|---|---|---|
| [Disser2019Pebbles] Thm 24 (p. 33), survey lower bound `Ω(log log n)` agents with `O((log n)^(1-ε))` bits each | `obligation_lb_Disser2019Pebbles_anonymous_small_team_0` (`AgentLower`) | PROVED in the model (see "Where the bound comes from"); it does not certify the trap construction of Thms 22-24 |
| a lone agent on the star with `Δ` leaves uses `Δ` memory values | `star_usedMemory_ge` | PROVED |
| `⌊log₂ Δ⌋ ≤ bits` on that star | `star_bits_ge` | PROVED |

**Where the bound comes from.**  Not from Disser's trap graphs.  The row asks, for every algorithm
whose memory is `O((log n)^(1-ε))` bits on every admitted instance (`SmallMemory`), for admitted
instances with `log log n` arbitrarily large, a team of at most `log log n / C` agents, on which
the algorithm fails.  The proof uses the team of **one** agent on the **star** with `Δ = 2^L`
leaves, `L = 2^M`, rooted at the centre: `n = 2^L + 1`, `log₂ log₂ n = M`.  In this engine the
entry port is program memory (engine finding E6, audit #180 D2: `GraphAgentMem.entry` is counted
in `usedMemory`), so a lone agent at the centre sees nothing but its own (state, data, entry,
register): the departures towards the `Δ` leaves need `Δ` distinct memory values, hence
`⌊log₂ Δ⌋ = L` bits (`star_bits_ge`).  `SmallMemory` allows at most `C (L + 1)^(1-ε) + C < L`
bits once `M` is large, so the agent does not explore the star.  This is the star argument of
the audit's D2 (stated there for teams of `C (log log N + 1)` agents) with one agent, which the
row's team clause `C · team ≤ log log n` admits.  The bound is thus a consequence of E6 (the
entry port is charged as memory), and holds for the engine's richer view (D3: arrival ports and
co-located lights, irrelevant to a lone agent at a star's centre, where every arrival port is
`0`).  Deviations relied on: E6 / D2 (entry port charged); D1 (`labelSpace := .team`: no
identifier charge; the proof does not use it).

**Shared lemmas** (hub task 461).  `starPG`, `starInst`, `light_ext`, `run_label` and the
model-free core of the star bound (`star_card_ge`, `log2_le_clog_add_of_le_mul_pow`) live in
`Survey/Lemmas/GraphAgentStar.lean` (shared with `Survey/Exploration/TreesPerpetualLower.lean`,
Diks et al. 2004 Prop. 2.1); `star_usedMemory_ge` / `star_bits_ge` here are wrappers over the
parts of this variant and its goal `Explores`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.RowsAnonymousSmallTeam

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Schedule
open MobilityMatters.Problems
open MobilityMatters.Survey.Lemmas.GraphAgentStar

/-! ## The star (shared: `Survey/Lemmas/GraphAgentStar.lean`) -/

/-- The star instance is well formed for `anonymous-small-team`. -/
theorem starInst_ok (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    parts_anonymous_small_team.instanceOk axes_anonymous_small_team (starInst Δ hΔ) := by
  have htree : (SimpleGraph.starGraph (0 : Fin (Δ + 1))).IsTree := SimpleGraph.isTree_starGraph 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact (le_rfl : 1 ≤ 1)
  · intro a b _
    have ha : a.val < 1 := a.isLt
    have hb : b.val < 1 := b.isLt
    exact Fin.ext (by omega)
  · intro i; change 0 < 1; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · intro a b; rfl
  · exact htree.connected
  · intro _; exact htree.connected
  · intro _ u v huv; exact huv.symm
  · exact (le_rfl : 1 ≤ 1)
  · exact (inferInstance : Countable (Fin (Δ + 1)))

/-! ## The run on the star -/

/-- The measured prefix is everything: the family's goal is not `exploration`. -/
theorem no_coverage : ¬ parts_anonymous_small_team.coverage := fun h => absurd h.1 (by decide)

/-- **A lone agent exploring the star uses `Δ` memory values**: pairs of a value of its control
(state, data, entry port) and of its register, the register of at most `registerBits` bits.
Wrapper over `GraphAgentStar.star_card_ge`. -/
theorem star_usedMemory_ge (Δ : ℕ) (hΔ : 1 ≤ Δ) (u : model_anonymous_small_team.Algo)
    (hsol : model_anonymous_small_team.Solves u (starInst Δ hΔ)) :
    Δ ≤ (parts_anonymous_small_team.usedMemory axes_anonymous_small_team (starInst Δ hΔ)
        (u.1.runProgram 1)).card *
      2 ^ parts_anonymous_small_team.registerBits axes_anonymous_small_team (starInst Δ hΔ)
        (u.1.runProgram 1) := by
  classical
  set w := starInst Δ hΔ
  set p := u.1.runProgram 1
  have h : p.agents = w.team := rfl
  have hs : parts_anonymous_small_team.graphTask axes_anonymous_small_team (u.1.runAlgorithm 1) w
      (fun e => parts_anonymous_small_team.read (u.1.runAlgorithm 1) w e) := hsol
  set c₀ := parts_anonymous_small_team.initialConf w p h
  set E := (graphAgentExecution w p c₀).toRelaxed
  have h0 : 0 < p.agents := show 0 < 1 by omega
  have : Nonempty (Fin p.agents) := ⟨⟨0, h0⟩⟩
  have hT : parts_anonymous_small_team.timing.predicate E.sched := fun _ => rfl
  have hok : parts_anonymous_small_team.execOk axes_anonymous_small_team w h E :=
    ⟨Execution.noFaults _, fun _ t v => rfl, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  have hread := hs.2.2.2.2 h E hT rfl hok
  let i0 : Fin p.agents := ⟨0, h0⟩
  have hsub : ∀ a b : Fin p.agents, a = b := fun a b => by
    have ha : a.val < 1 := a.isLt
    have hb : b.val < 1 := b.isLt
    exact Fin.ext (by omega)
  let pos : ℕ → Fin (Δ + 1) := fun t => (graphAgentRun w p c₀ t i0).1.1
  have hvisit : ∀ v, ∃ t, pos t = v := by
    obtain ⟨T, hTe⟩ := (hread : Survey.CollaborativeExploration.Explores (agentPosition E))
    intro v
    obtain ⟨t, -, a, ha⟩ := hTe v
    refine ⟨t, ?_⟩
    rw [← ha, hsub a i0]
    rfl
  set B := parts_anonymous_small_team.registerBits axes_anonymous_small_team w p
  have hc := star_card_ge Δ hΔ p c₀ i0 hsub rfl hvisit B
    (parts_anonymous_small_team.usedMemory axes_anonymous_small_team w p ×ˢ Finset.univ) (by
    intro t _
    -- the register of the agent is bounded on the instance, by `registerBits`
    have hreg : p.regBits (graphAgentRun w p c₀ t i0).1.2.reg ≤ B :=
      le_csSup (show parts_anonymous_small_team.RegBoundedOn axes_anonymous_small_team w p
        from hs.2.1.2) ⟨_, ⟨h, E, t, i0, hT, rfl, hok, fun t _ => Execution.noFaults _ t i0,
          fun hc => absurd hc no_coverage, rfl⟩, rfl⟩
    refine ⟨Nat.size_le.mp hreg, Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩⟩
    unfold Parts.usedMemory
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h, E, t, i0, hT, rfl, hok,
      fun hc => absurd hc no_coverage, rfl⟩)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
  exact hc

/-- **A lone agent exploring the star with `Δ` leaves uses `⌊log₂ Δ⌋` bits there.** -/
theorem star_bits_ge (Δ : ℕ) (hΔ : 1 ≤ Δ) (u : model_anonymous_small_team.Algo)
    (hsol : model_anonymous_small_team.Solves u (starInst Δ hΔ)) :
    Nat.log2 Δ ≤ model_anonymous_small_team.bits u (starInst Δ hΔ) := by
  change Nat.log2 Δ ≤ Nat.clog 2
    (parts_anonymous_small_team.usedMemory axes_anonymous_small_team (starInst Δ hΔ)
      (u.1.runProgram 1)).card +
      parts_anonymous_small_team.registerBits axes_anonymous_small_team (starInst Δ hΔ)
        (u.1.runProgram 1)
  exact log2_le_clog_add_of_le_mul_pow (star_usedMemory_ge Δ hΔ u hsol)

/-! ## The arithmetic -/

/-- `n ≤ 2 ^ n` for every natural number `n`, by induction. Used in `obligation_lb_Disser2019Pebbles_anonymous_small_team_0` to get `M ≤ L` for `L = 2 ^ M`. -/
theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega

/-- `Nat.log2 (2 ^ L) = L` for every `L`, via `Nat.log2_eq_log_two` and `Nat.log_pow`. Used in `obligation_lb_Disser2019Pebbles_anonymous_small_team_0` to read off `⌊log₂ Δ⌋ = L` for the star with `Δ = 2 ^ L` leaves. -/
theorem log2_two_pow (L : ℕ) : Nat.log2 (2 ^ L) = L := by
  rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]

/-- `Nat.log2 (2 ^ L + 1) = L` when `1 ≤ L`: adding the single centre node to `2 ^ L` leaves does not change the floor of the logarithm, since `2 ^ L + 1 < 2 ^ (L + 1)` needs `2 ≤ 2 ^ L`. Used in `obligation_lb_Disser2019Pebbles_anonymous_small_team_0` for `hsize`, the size `n = 2 ^ L + 1` of the star. -/
theorem log2_two_pow_succ (L : ℕ) (hL : 1 ≤ L) : Nat.log2 (2 ^ L + 1) = L := by
  rw [Nat.log2_eq_log_two]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · have : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    rw [pow_succ]; omega

/-- `C (L + 1)^(1-ε) + C < L` once `(L + 1)^ε ≥ 4 (C + 1)` and `L ≥ 4 (C + 1)`. -/
theorem small_lt (L : ℝ) (C ε : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hpow : 4 * (C + 1) ≤ (L + 1) ^ ε) (hLC : 4 * (C + 1) ≤ L) :
    C * (L + 1) ^ ((1 : ℝ) - ε) + C < L := by
  have hx : 0 < L + 1 := by linarith
  have hxε : 0 < (L + 1) ^ ε := Real.rpow_pos_of_pos hx ε
  have h1 : (L + 1) ^ ((1 : ℝ) - ε) = (L + 1) / (L + 1) ^ ε := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  have h2 : C * ((L + 1) / (L + 1) ^ ε) ≤ (L + 1) / 4 := by
    rw [show C * ((L + 1) / (L + 1) ^ ε) = (C * (L + 1)) / (L + 1) ^ ε by ring,
      div_le_iff₀ hxε]
    have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (L + 1) / 4)
    nlinarith
  rw [h1]
  linarith

/-! ## The row -/

/-- **[Disser2019Pebbles] lower bound, over the generated model** (`AgentLower`): every
algorithm with `O((log n)^(1-ε))` bits fails, for every `N`, on an admitted instance with
`log₂ log₂ n ≥ N` and a team of one (`C = 1`): the star with `2^L` leaves, `L = 2^M`.  The
reason is the entry-port charge of the engine (E6, D2), not the trap construction. -/
theorem obligation_lb_Disser2019Pebbles_anonymous_small_team_0 :
    Claims.collaborative_exploration.obligation_lb_Disser2019Pebbles_anonymous_small_team_0
      model_anonymous_small_team model_anonymous_small_team_assumptions := by
  intro a hsmall
  obtain ⟨ε, hε0, -, C, hC0, hb⟩ := hsmall
  refine ⟨1, one_pos, fun N => ?_⟩
  set K : ℝ := 4 * (C + 1) with hK
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  set M : ℕ := N + 1 + ⌈K ^ (1 / ε)⌉₊ + ⌈K⌉₊ with hM
  set L : ℕ := 2 ^ M with hLdef
  have hML : M ≤ L := le_two_pow M
  have hL1 : 1 ≤ L := Nat.one_le_two_pow
  have hΔ : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  set w := starInst (2 ^ L) hΔ
  have hadm : model_anonymous_small_team.admits a w := ⟨rfl, starInst_ok _ _⟩
  have hsize : Nat.log2 (model_anonymous_small_team.size w) = L :=
    log2_two_pow_succ L hL1
  refine ⟨w, hadm, ?_, ?_, ?_⟩
  · rw [hsize, hLdef, log2_two_pow]; omega
  · change 1 * 1 ≤ Nat.log2 (Nat.log2 (model_anonymous_small_team.size w))
    rw [hsize, hLdef, log2_two_pow]; omega
  · intro hs
    have hbits := star_bits_ge (2 ^ L) hΔ a hs
    rw [log2_two_pow] at hbits
    have hbr := hb w hadm
    rw [hsize] at hbr
    have hLr : (L : ℝ) ≤ (model_anonymous_small_team.bits a w : ℝ) := by exact_mod_cast hbits
    -- `L` is large
    have hMr : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hML
    have hc1 : K ^ (1 / ε) ≤ (M : ℝ) := by
      have := Nat.le_ceil (K ^ (1 / ε))
      have : (⌈K ^ (1 / ε)⌉₊ : ℝ) ≤ (M : ℝ) := by rw [hM]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈K⌉₊]
      linarith
    have hc2 : K ≤ (M : ℝ) := by
      have := Nat.le_ceil K
      have : (⌈K⌉₊ : ℝ) ≤ (M : ℝ) := by rw [hM]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈K ^ (1 / ε)⌉₊]
      linarith
    have hpow : K ≤ ((L : ℝ) + 1) ^ ε := by
      have hb0 : 0 ≤ K ^ (1 / ε) := Real.rpow_nonneg hK0 _
      have hle : K ^ (1 / ε) ≤ (L : ℝ) + 1 := by linarith
      calc K = (K ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul hK0, one_div, inv_mul_cancel₀ hε0.ne', Real.rpow_one]
        _ ≤ ((L : ℝ) + 1) ^ ε := Real.rpow_le_rpow hb0 hle hε0.le
    have hlt := small_lt (L : ℝ) C ε (by exact_mod_cast hL1) hC0 hpow (by linarith)
    have hcast : (((L + 1 : ℕ)) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hbr
    linarith

end MobilityMatters.Survey.CollaborativeExploration.RowsAnonymousSmallTeam
