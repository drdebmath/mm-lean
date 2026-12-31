module

public import MobilityMatters.Survey.Dispersion.CoverDFSEngineMemory
public import MobilityMatters.Survey.Dispersion.GraphFacts

@[expose] public section

/-!
# The cover DFS in the composed model: solving, time and memory (hub task 421, 20 Nov 2026)

The bounds of the cover DFS (`CoverDFS.coverProgram`, [Kshemkalyani2025Almost] Thm 6.1) in the
composed model of the family `dispersion`, for synchronous, fault-free axes with unique labels,
`k ≤ n`, rooted starts and a connected topology.  Moved out of `CoverDFSRows` (which keeps its
rows and imports this file), so that other rows can use the bounds without importing a row's
proof file.  The namespace stays `CoverDFSRows`, so the names are unchanged.

| Lean name | statement | status |
|---|---|---|
| `coverAlg` | the cover DFS as a uniform algorithm | definition |
| `cover_solves` | it disperses every admitted instance | PROVED |
| `cover_time` | within `48 k + 12` rounds, and its time is bounded | PROVED |
| `size_add_four` | `size (x + 4) ≤ log₂ x + 4` for `x > 0` | PROVED |
| `cover_bits` | at most `65 log₂ (k + D) + 260` bits (label not counted) | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CoverDFSRows

open Classical MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverDFSEngine

noncomputable def coverAlg (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none) :
    (partsOf axes familyGoal).UniformAlgo :=
  ⟨coverProgram, fun hc => coverProgram_admissible axes hcomm (cast (communicationOf_isNone _) hc)⟩

section bound
variable (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
  (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
  (hinit : axes.initial = .rooted) (hsync : axes.timing = .sync)
  (htop : (topologyOf axes.topology).connected) (hknow : axes.knowledge ≠ .boundN)

include hf hids hcount hinit hsync htop in
/-- The cover DFS (`coverAlg`) solves dispersion on every admitted instance `w` of the composed
model: fault-free, synchronous, unique labels, `k ≤ n` agents, rooted start, connected topology,
with `communication ≠ none` and no global view (`hglob`, by default `decide`).  Every run
disperses the agents onto distinct nodes and keeps them there from some round on; the register
is bounded by `register_bound`. -/
theorem cover_solves (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).Solves (coverAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes familyGoal).graphTask axes
    ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      (coverAlg axes hcomm) () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent coverProgram (coverAlg axes hcomm).2 w.team,
    (register_bound axes familyGoal w (by decide) hf hids hcount hinit hsync htop hw hglob).1⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e ht h0 hok
  have hn : NoFaults e := execOk_noFaults hf hok hglob
  obtain ⟨T, -, hd, hs⟩ := admitted_run axes w hf hids hcount hinit hsync htop hw h e ht h0 hn
  exact ⟨T, fun a b _ _ hab => hd a b hab, fun t ht a _ => hs t ht a⟩

include hf hids hcount hinit hsync htop in
/-- Time of the cover DFS on an admitted instance `w` (same hypotheses as `cover_solves`): the
least dispersing round is at most `48 * w.team + 12`, and the time is bounded (`timeBounded`),
by `admitted_run` applied to every admitted run. -/
theorem cover_time (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).time (coverAlg axes hcomm) w ≤
        48 * w.team + 12 ∧
      (composeU axes familyGoal false (partsOf axes familyGoal)).timeBounded
        (coverAlg axes hcomm) w := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hT : (partsOf axes familyGoal).TimeBound axes
      ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
        (coverAlg axes hcomm) () w.team).1 w hag
      (48 * w.team + 12) := by
    intro e ht h0 hok
    have hn : NoFaults e := execOk_noFaults hf hok hglob
    obtain ⟨T, hT, hd, hs⟩ := admitted_run axes w hf hids hcount hinit hsync htop hw hag e ht h0 hn
    exact ⟨T, by omega, fun a b _ _ hab => hd a b hab, fun t ht a _ => hs t ht a⟩
  exact ⟨leastTime_le hag _ hT, ⟨hag, _, hT⟩⟩

/-- An additive constant in a register's field bound costs only a constant number of bits. -/
theorem size_add_four (x : ℕ) (hx : 0 < x) : Nat.size (x + 4) ≤ Nat.log2 x + 4 := by
  apply Nat.size_le.mpr
  rw [Nat.log2_eq_log_two]
  have hp := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x
  have : x + 4 < 8 * 2 ^ (Nat.log 2 x).succ := by omega
  calc x + 4 < 8 * 2 ^ (Nat.log 2 x).succ := this
    _ = 2 ^ (Nat.log 2 x + 4) := by rw [pow_add, pow_succ]; ring

include hf hids hcount hinit hsync htop hknow in
/-- Memory of the cover DFS on an admitted instance `w` (hypotheses of `cover_solves`, and
`knowledge ≠ boundN` so that the control is charged by the memory contents used): at most
`65 * log₂ (w.team + w.D) + 260` bits.  Register bits come from `register_bound`, the control
part from `GraphFacts.clog_five_le`; the identifier is not counted. -/
theorem cover_bits (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (coverAlg axes hcomm) w ≤
      65 * Nat.log2 (w.team + w.D) + 260 := by
  change (partsOf axes familyGoal).instanceBits axes w (P w.team) ≤ _
  have hr := (register_bound axes familyGoal w (by decide) hf hids hcount hinit hsync htop hw hglob).2
  have hs := size_add_four (w.team + w.D) (by have := w.hteam; omega)
  have hlog : Nat.log2 w.D ≤ Nat.log2 (w.team + w.D) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  have hc : Nat.clog 2 ((partsOf axes familyGoal).usedMemory axes w (P w.team)).card ≤
      Nat.log2 w.D + 4 := by
    apply le_trans _ (GraphFacts.clog_five_le w.D)
    apply Nat.clog_mono_right
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_option, Fintype.card_fin]
    show 1 * (1 * (w.D + 1)) ≤ 5 * (w.D + 1)
    omega
  unfold Parts.instanceBits
  change (knowledgeOf axes.knowledge).control _ _ + _ ≤ _
  rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ hknow]
  · have he : w.D + w.team + 4 = w.team + w.D + 4 := by omega
    rw [he] at hr
    omega

end bound

end MobilityMatters.Survey.Dispersion.CoverDFSRows
