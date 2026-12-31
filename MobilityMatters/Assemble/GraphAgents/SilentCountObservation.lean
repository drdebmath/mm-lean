module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# The count view and the flag view of silent graph agents (8 Dec 2026)

Hub task #784 (graphagents finding 29, engine finding GA-silent-count), step 2 of the design
contract approved by the coordinator on 8 Dec 2026 (notes of #784; evidence #214 N1, ruling of
19 Nov 2026). Additive: no existing model, field or declaration changes; no generator or engine
edit.

**The discrepancy.** The silent graph-agent view (communication `none`) carries the exact number of
agents at the node in every round: `graphAgentSystem` perceives
`card {a | (c a).1 = (c i).1}` (`Assemble/GraphAgents/Core.lean`, `graphAgentSystem`). The sources
give only three flags:

* [Gorain2022Silent] §1.3 p.3: at the beginning of round `t + 1` a robot at `v` learns
  `alone` (exactly one robot at `v`); if it stayed at `v` in round `t`, `decrease` (more robots left
  `v` than entered it in round `t`) and `increase` (fewer left than entered); otherwise both are
  false.
* [Das2025SilentRing] §2 p.3: the same three flags; "if equal numbers arrive and leave, nothing is
  detected".

**This file.**

* `silentCount` (D1): the count view; `graphAgentSystem_eq_silentCount` (B1) is the bridge: the
  engine's system is `labelledAgentSystem` with `silentCount` as its perceive.
* `SilentFlags`, `entered`, `left`, `silentFlags` (D2-D4): the flag view, verbatim [G] p.3
  (at the first round the previous configuration is the current one, so both change flags are
  false).
* `flags_eq_ofCounts` (T1): the flag view is a function of the stayed bit, the **previous** count
  and the current count (from `count_balance`: `count_prev + #entered = count_cur + #left`).
  This is the declared deviation made a theorem, **with its cost**: a count-view program
  simulates a flag-view program by storing the previous count (at most `k`, `silentCount_le_card`,
  so `⌈log₂ (k + 1)⌉` extra memory bits, charged by `programBits`) and a stayed bit. Upper rows
  over the count view are therefore easier only up to this additive memory cost. Gorain's
  `O(log L + log Δ)` absorbs it since `k ≤ L + 1`; no claim is made for rows with exact constants.
* `count_of_flags_card_le_two` (T2): the older (count) reading is recovered on the subcase of at
  most two agents: there the flag view determines the count.
* `flags_do_not_determine_count` (T3, separating execution): rooted starts (all agents on one
  node) with `k = 2` and `k = 3`: the round-0 flags are equal (not alone, no change) but the counts
  are `2` and `3`. The count view reveals `k` at round 0, the flag view does not; T2's bound is
  sharp.
* `colocated_same_events` (T4, the hinge of the lower rows): co-located agents that were
  co-located in the previous round get the same flags and the same count. This is the only sensing
  fact the proofs of [Ds] Lemma 15 / Theorem 16 (p.23) and [G] Theorem 2.3 (pp.33-34) use (argued,
  not formalised).

## Rows (source → Lean name → status)

| Source | Lean | Status |
|---|---|---|
| [G] Thm 2.2 p.33 (upper, rooted, `O(k log L + k² log Δ)` time, `O(log L + log Δ)` bits) | `obligation_Gorain2022Silent_silent_0` | stays as published over the count view (declared deviation, T1 + memory cost, T3 strict); the flag-view reading is WITHHELD (no flag model wired) |
| [Ds] Thm 14 p.22 (upper, oriented ring, `O(MaxSize + k)` rounds) | silent-ring R-R1 | unchanged, WITHHELD (RESULT_NOT_STATED, GA-ports / #382) |
| [Ds] Lemma 15 / Thm 16 p.23, [G] Thm 2.3 pp.33-34 (lower) | S-R2, R-R2, S-R3 (`log L` conjunct) | NOT STATED (GA-labelspace-default / #381); transfer to the count view argued via T4, CONDITIONAL on the #381 statement, unbooked |
| weaker-sensing opens | `open_silent_dispersion_2`, `open_silent_ring_dispersion_0` | not statable over the generated models; D4 is the vocabulary for the follow-up |

Proved here (no row restated): D1-D4, B1, T1 (`count_balance`, `flags_eq_ofCounts`,
`silentCount_le_card`), T2, T3, T4.

**Affected builders.** `composeTCounted` / `composeU` with communication `none`
(`Assemble/GraphAgents/Compose.lean`) as used by `Survey/Dispersion/Models/Silent.lean` and
`SilentRing.lean`, and the specialised #44 builder `Assemble/GraphAgents/SilentLabels.lean`
(`labelledModel` / `seededModel`, same view). The 32 other generated models with communication
`none` have sources outside this source set and are reported only.

**Not done (follow-up).** A faithful flag model needs the previous configuration in the look
(`Common.System.look` sees only the adversary's choice and the current configuration): a new leaf
flag `System` built on `Common.System`, like the `SilentLabels` pattern; patch text to the
coordinator (2b). No wiring into a generated model here.
-/

namespace MobilityMatters.Assemble.GraphAgents.SilentCount

open Finset

section Views

variable {ι V : Type*} [Fintype ι] [DecidableEq V]

/-- D1. The **count view** of agent `i`: the number of agents at its node. -/
def silentCount (pos : ι → V) (i : ι) : ℕ :=
  (univ.filter fun a => pos a = pos i).card

/-- The number of agents at the node `v`. -/
def countAt (pos : ι → V) (v : V) : ℕ :=
  (univ.filter fun a => pos a = v).card

/-- The count view of agent `i` is the number of agents at the node `pos i`, i.e. `countAt pos (pos i)`; holds by definition (`rfl`). -/
theorem silentCount_eq_countAt (pos : ι → V) (i : ι) :
    silentCount pos i = countAt pos (pos i) := rfl

/-- The stored count fits in `⌈log₂ (k + 1)⌉` bits: it is at most the team size `k`. -/
theorem silentCount_le_card (pos : ι → V) (i : ι) : silentCount pos i ≤ Fintype.card ι :=
  card_filter_le _ _

/-- Agent `i` is always counted at its own node. -/
theorem one_le_silentCount (pos : ι → V) (i : ι) : 1 ≤ silentCount pos i :=
  card_pos.mpr ⟨i, by simp⟩

/-- D3. The agents that entered `v` in the round from `prev` to `cur`. -/
def entered (prev cur : ι → V) (v : V) : Finset ι :=
  univ.filter fun a => prev a ≠ v ∧ cur a = v

/-- D3. The agents that left `v` in the round from `prev` to `cur`. -/
def left (prev cur : ι → V) (v : V) : Finset ι :=
  univ.filter fun a => prev a = v ∧ cur a ≠ v

end Views

/-- D2. The three flags of the silent model ([Gorain2022Silent] §1.3 p.3,
[Das2025SilentRing] §2 p.3). -/
structure SilentFlags where
  alone : Bool
  increase : Bool
  decrease : Bool
  deriving DecidableEq, Repr

/-- The flags determined by the stayed bit, the previous count and the current count. -/
def flagsOfCounts (stayed : Bool) (before after : ℕ) : SilentFlags :=
  { alone := decide (after = 1)
    increase := stayed && decide (before < after)
    decrease := stayed && decide (after < before) }

section Flags

variable {ι V : Type*} [Fintype ι] [DecidableEq V]

/-- D4. The **flag view** of agent `i` at the beginning of the round after the move from `prev`
to `cur`, verbatim [Gorain2022Silent] §1.3 p.3: `alone` iff exactly one agent is at its node;
if it stayed, `increase` iff fewer agents left its node than entered it, `decrease` iff more left
than entered; otherwise both are false. At the first round `prev = cur`. -/
def silentFlags (prev cur : ι → V) (i : ι) : SilentFlags :=
  { alone := decide (silentCount cur i = 1)
    increase := decide (prev i = cur i ∧
      (left prev cur (cur i)).card < (entered prev cur (cur i)).card)
    decrease := decide (prev i = cur i ∧
      (entered prev cur (cur i)).card < (left prev cur (cur i)).card) }

/-- Conservation at a node: the old count plus the arrivals is the new count plus the
departures. -/
theorem count_balance (prev cur : ι → V) (v : V) :
    countAt prev v + (entered prev cur v).card = countAt cur v + (left prev cur v).card := by
  simp only [countAt, entered, left, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h1 : prev a = v <;> by_cases h2 : cur a = v <;> simp [h1, h2]

/-- T1. The flag view is a function of the stayed bit, the previous count and the current
count (the declared deviation; the reduction costs one stored count and one stayed bit). -/
theorem flags_eq_ofCounts (prev cur : ι → V) (i : ι) :
    silentFlags prev cur i =
      flagsOfCounts (decide (prev i = cur i)) (silentCount prev i) (silentCount cur i) := by
  have hb := count_balance prev cur (cur i)
  by_cases h : prev i = cur i
  · have hp : silentCount prev i = countAt prev (cur i) := by
      rw [silentCount_eq_countAt, h]
    rw [hp, silentCount_eq_countAt cur i]
    simp only [silentFlags, flagsOfCounts, h, true_and, decide_true, Bool.true_and,
      silentCount_eq_countAt, SilentFlags.mk.injEq, decide_eq_decide]
    exact ⟨rfl, by omega, by omega⟩
  · simp [silentFlags, flagsOfCounts, h]

/-- T2. With at most two agents the flag view determines the count view: the older reading is
recovered on this subcase. -/
theorem count_of_flags_card_le_two (hk : Fintype.card ι ≤ 2) (prev cur : ι → V) (i : ι) :
    silentCount cur i = if (silentFlags prev cur i).alone then 1 else 2 := by
  have h1 := one_le_silentCount cur i
  have h2 := silentCount_le_card cur i
  by_cases h : silentCount cur i = 1
  · simp [silentFlags, h]
  · simp only [silentFlags, h, decide_false]
    simp only [Bool.false_eq_true, ite_false]
    omega

/-- On a rooted start (all agents on the node `v`) the count is the team size. -/
theorem rooted_count (v : V) (i : ι) :
    silentCount (fun _ : ι => v) i = Fintype.card ι := by
  simp [silentCount]

/-- On a rooted start at round 0 (no move yet) the flags are `alone` iff `k = 1`, and no
change. -/
theorem rooted_flags (v : V) (i : ι) :
    silentFlags (fun _ : ι => v) (fun _ : ι => v) i =
      ⟨decide (Fintype.card ι = 1), false, false⟩ := by
  simp [silentFlags, entered, left, rooted_count]

/-- T4. Agents co-located now and in the previous round get the same flags and the same count
(the only sensing fact of the lower-bound proofs, [Das2025SilentRing] Lemma 15 p.23,
[Gorain2022Silent] Theorem 2.3 pp.33-34; holds for both views). -/
theorem colocated_same_events (prev cur : ι → V) (i j : ι)
    (hc : cur i = cur j) (hp : prev i = prev j) :
    silentFlags prev cur i = silentFlags prev cur j ∧ silentCount cur i = silentCount cur j := by
  constructor
  · rw [flags_eq_ofCounts, flags_eq_ofCounts, silentCount_eq_countAt prev i,
      silentCount_eq_countAt prev j, silentCount_eq_countAt cur i, silentCount_eq_countAt cur j,
      hc, hp]
  · simp only [silentCount, hc]

end Flags

/-- T3. The separating execution: the rooted starts with `k = 2` and `k = 3` agents on one node
`v` give equal round-0 flags (not alone, no change) but the counts `2` and `3`. The count view
reveals `k` at round 0, the flag view does not; the bound of T2 is sharp. -/
theorem flags_do_not_determine_count {ι₂ ι₃ V : Type*} [Fintype ι₂] [Fintype ι₃] [DecidableEq V]
    (h2 : Fintype.card ι₂ = 2) (h3 : Fintype.card ι₃ = 3) (v : V) (i : ι₂) (j : ι₃) :
    silentFlags (fun _ : ι₂ => v) (fun _ : ι₂ => v) i =
        silentFlags (fun _ : ι₃ => v) (fun _ : ι₃ => v) j ∧
      silentCount (fun _ : ι₂ => v) i = 2 ∧ silentCount (fun _ : ι₃ => v) j = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rooted_flags, rooted_flags, h2, h3]
    rfl
  · rw [rooted_count, h2]
  · rw [rooted_count, h3]

open MobilityMatters.Graphs.AgentsRound in
/-- B1. The bridge: the engine's silent system is the labelled agent system whose perceive is
the count view `silentCount` of the positions. -/
theorem graphAgentSystem_eq_silentCount (w : GraphAgentInstance) (p : GraphAgentProgram) :
    graphAgentSystem w p =
      @labelledAgentSystem (Fin w.n) w.D (Fin p.agents) (Fin p.dataStates) ℕ ℕ Unit (Option ℕ)
        p.Reg w.G (fun (_ : Unit) c i => silentCount (fun a => (c a).1) i)
        (fun v => if w.labelsVisible then some (w.nodeLabel v) else none) := by
  unfold graphAgentSystem silentCount
  congr

end MobilityMatters.Assemble.GraphAgents.SilentCount
