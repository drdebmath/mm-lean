module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule
public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows

@[expose] public section

/-!
# Byzantine gathering, strong faults, known size, `f + 1` good agents (hub task #7073)

[Bouchard2016Byzantine], Theorem 3.3 (p. 5): if the agents know the size `n` of the graph and the
bound `f`, at least `f + 1` good agents gather in the presence of at most `f` strongly Byzantine agents;
all good agents stop in the same round at the same node. [Dieudonne2014Mischief], Theorem 4.5
(p. 1:24), is the same claim for at least `2f + 1` good agents, a smaller class. Statements:
`Survey/GatheringGraphs/FaultBudgetRows.lean` (readings V1 to V5 there). No time bound is claimed,
as in the source.

**The theorem is proved by a simplified algorithm** (contract approved on #7073, 25 Dec 2026). The
printed algorithm Byz-Known-Size (pp. 7-9) is NOT FORMALISED. With `T` the length of EXPLO(`n`)
(`exploSeq`), the rule `dec` works in phases of `phaseLen = 2(8T + 10)` clock rounds:
* Phase 0 is EXPLO; it wakes every agent. Phase `p >= 1` tests the hypothesis `config p`, a list of
  pairs (label, number of steps of EXPLO to the common node). The printed algorithm enumerates labelled
  graphs instead. The threshold is `thr f p = max (|keys p|) (f + 1)`.
* The second half of a phase is the way back, along the stored ports. So a phase has a fixed length,
  and the state "failure" of the paper is not needed.
* An agent whose label is in the hypothesis is a builder: it walks to its node and waits there until
  round `3T` of the phase. In the rounds `2T` to `3T` it is "orange" (`Ready`). A builder that sees
  `thr` orange builders enters a group of age 0.
* A group stays for `redLen = 2T + 1` rounds (red), then walks EXPLO as a tower. A member that sees
  fewer than `thr` agents of its age waits for the rest of the phase. A waiting agent that sees `thr`
  agents of one tower age joins them. At the end of EXPLO a tower of `thr` agents stops.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| [Bouchard2016Byzantine] Thm 3.3 (p. 5), simultaneous stop | `bouchard33_strict` | PROVED by the simplified algorithm; no hypothesis |
| [Bouchard2016Byzantine] Thm 3.3 (p. 5), gathering | `bouchard33_holds` | PROVED, from `bouchard33_strict` |
| [Dieudonne2014Mischief] Thm 4.5 (p. 1:24), simultaneous stop | `dieudonne45_strict` | PROVED, from `bouchard33_strict` |
| [Dieudonne2014Mischief] Thm 4.5 (p. 1:24), gathering | `dieudonne45_holds` | PROVED, from `dieudonne45_strict` |
| [Bouchard2016Byzantine] Algorithm Byz-Known-Size (pp. 7-9) | none | NOT FORMALISED |

The lemmas are about the simplified algorithm; the source column names the step of the paper that each
one replaces. Hypotheses: `R` = admitted wake run with faulty set `F` (`ByzRun False f h e F`); "running"
= no nonfaulty agent has stopped by round `t`; "graph" = connected with `n = N` nodes; "labels" =
distinct labels.

| Step of [Bouchard2016Byzantine] | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| Prop. 3.1 (p. 10), clocks differ by at most `T` | `clock_gap` | PROVED; `R`, running, graph, both agents nonfaulty |
| Prop. 3.2 (p. 10), home at the start of a phase | `home_at_phase_start` | PROVED; `R`, nonfaulty agent, not stopped, at the start of a phase (offset 0) |
| Lemma 3.3 (p. 12), one phase for all | `window`, `window_phase` | PROVED; `R`, running, graph, an orange nonfaulty builder in round `a`, at most `4T + 5` rounds later (`window_phase`) |
| count in Lemma 3.4 (p. 14) | `no_two_groups` | PROVED; `R`, injective labels, the nonfaulty agents counted have labels in `keys p`, different nodes or disjoint kinds, and each count is at least `thr f p` |
| Lemmas 3.2, 3.4 (pp. 11-16), how a group forms | `group_origin` | PROVED; `R`, running, graph, nonfaulty agent of age at most `redLen` |
| Lemmas 3.2, 3.4, 3.5 (pp. 11-16), one tower | `one_tower` | PROVED; `R`, running, graph, labels, a nonfaulty agent of age `redLen` |
| Lemma 3.6 (p. 16), common stop | `tower_step`, `tower_of_status`, `stop_together` | PROVED; `tower_step`: `R`, `TowerAt e F v t c`, `c < lenT N`; `tower_of_status`: running, graph, labels; `stop_together`: running, graph, labels |
| true hypothesis | `exists_good_phase` | PROVED; connected graph, labels |
| Lemma 3.7 (p. 17), some agent stops | `some_stop` | PROVED; connected graph, labels, at least `f + 1` good agents; the age bound is the same for all runs |
| register (model, V2) | `dec_capped` | PROVED; no hypothesis |

**Points of the printed proof** (repairable; Theorem 3.3 is not affected):
* P1. Lemma 3.6, p. 17: an agent `B` that enters state failure in a round of `{r - P(n) + 1, ..., r}`
  is said to have spent at least `5T + 4n + 1` rounds in the phase. This holds only if `B` fails out
  of state wait-for-a-tower. `B` may also have joined the tower and failed out of state tower; this
  case is missing. Repair: by Lemma 3.5 it is the tower of `C`, so `B` sees the group of `C` and does
  not fail.
* P2. Lemma 3.4, last case, p. 16: the clock difference obtained is `2T - 1`, which exceeds `T` only
  for `T >= 2`. This is not stated.
* P3. EXPLO steps relative to the entry port (p. 5) are undefined for a tower whose members entered by
  different ports; `exploSeq` reads a step modulo the degree (G2 of `Shared.lean`).
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongKnown
open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule

/-- clock, status (0 wait, 1 builder, 2 stopped, c+3 group of age c), way back -/
abbrev St : Type := ℕ × ℕ × List ℕ

/-- `T`, the length of EXPLO(`N`) -/
noncomputable def lenT (N : ℕ) : ℕ := (exploSeq N).length
/-- the number of rounds a group stays red -/
noncomputable def redLen (N : ℕ) : ℕ := 2 * lenT N + 1
/-- the length of the active part of a phase -/
noncomputable def actLen (N : ℕ) : ℕ := 8 * lenT N + 10
/-- the length of a phase: the active part and the way back -/
noncomputable def phaseLen (N : ℕ) : ℕ := 2 * actLen N

/-- hypothesis `p`: label and number of steps of EXPLO to the common node; phase 0 has none -/
def config : ℕ → List (ℕ × ℕ)
  | 0 => []
  | p + 1 => Denumerable.ofNat (List (ℕ × ℕ)) p
/-- the labels of hypothesis `p` -/
def keys (p : ℕ) : Finset ℕ := ((config p).map Prod.fst).toFinset
/-- the threshold of hypothesis `p` -/
def thr (f p : ℕ) : ℕ := max (keys p).card (f + 1)
/-- the number of steps of EXPLO that hypothesis `p` gives to label `l` -/
def steps (p l : ℕ) : ℕ := ((config p).lookup l).getD 0
/-- the status at the start of phase `p`: builder iff the label is in the hypothesis -/
def startStatus (p l : ℕ) : ℕ := if l ∈ keys p then 1 else 0

noncomputable section
variable (f N : ℕ)

/-- the "orange" builders -/
def Ready (x : Option ℕ × St) : Prop :=
  x.2.2.1 = 1 ∧ 2 * lenT N ≤ x.2.1 % phaseLen N ∧ x.2.1 % phaseLen N ≤ 3 * lenT N
/-- decidable, since it compares numbers -/
instance : DecidablePred (Ready N) := fun _ => by unfold Ready; infer_instance
/-- the agents that show a group of age `c` -/
def InGroup (c : ℕ) (x : Option ℕ × St) : Prop := x.2.2.1 = c + 3
/-- decidable, since it compares numbers -/
instance (c : ℕ) : DecidablePred (InGroup c) := fun _ => by unfold InGroup; infer_instance

/-- next status and, if it moves, the index of the EXPLO step -/
def groupAct (c : ℕ) : ℕ × Option ℕ :=
  if c < redLen N then (c + 4, none)
  else if c < redLen N + lenT N then (c + 4, some (c - redLen N)) else (2, none)

/-- **The rule of the active part**: phase `p`, round `τ` of the phase, label, status and the lights at the node
give the next status and the index of the EXPLO step, if any -/
def rule (p τ l s : ℕ) (all : Multiset (Option ℕ × St)) : ℕ × Option ℕ :=
  match s with
  | 0 => if p = 0 then (0, if τ < lenT N then some τ else none)
      else match (List.range (lenT N + 1)).find?
          (fun j => decide (thr f p ≤ (all.filter (InGroup (redLen N + j))).card)) with
        | some j => groupAct N (redLen N + j)
        | none => (0, none)
  | 1 => if thr f p ≤ (all.filter (Ready N)).card then (3, none)
      else if τ < lenT N ∧ τ < steps p l then (1, some τ)
      else if τ < 3 * lenT N then (1, none) else (0, none)
  | 2 => (2, none)
  | c + 3 => if thr f p ≤ (all.filter (InGroup c)).card then groupAct N c else (0, none)

/-- the action for an index of an EXPLO step -/
def moveOf (D d : ℕ) : Option ℕ → AgentAct (Fin D)
  | none => .stay
  | some j => portAct D d ((exploSeq N).getD j 0)

/-- **The algorithm**: the active part follows `rule` and stores the way back; then
the way back is played -/
def dec : GroupRule St := fun l D d arr o s =>
  if s.2.1 = 2 then (s, .stay)
  else
    let τ := s.1 % phaseLen N
    let p := s.1 / phaseLen N
    if τ < actLen N then
      let r := rule f N p τ l s.2.1 ((some l, s) ::ₘ o)
      let act := moveOf N D d r.2
      ((s.1 + 1, r.1, pushOf d arr act :: s.2.2), act)
    else
      ((s.1 + 1, if (s.1 + 1) % phaseLen N = 0 then startStatus (p + 1) l else 0, s.2.2.tail),
        popAct D (s.2.2.headD 0))

/-- the initial state -/
def init : St := (0, 0, [])
/-- an agent declares iff its status is 2 -/
def stop : St → Bool := fun s => decide (s.2.1 = 2)

variable {f N}
variable {w : GraphAgentInstance} {k : ℕ} {e : GroupRun init (dec f N) stop k w}
  {h : ((groupProgram init (dec f N) stop).runAlgorithm k).program.agents = w.team}
  {F : Set (Agent init (dec f N) stop k)}

/-- the status that agent `i` shows in round `t` -/
abbrev status (e : GroupRun init (dec f N) stop k w) (t : ℕ) (i : Agent init (dec f N) stop k) : ℕ :=
  (shown e t i).2.2.1
/-- the clock that agent `i` shows in round `t` -/
abbrev clock (e : GroupRun init (dec f N) stop k w) (t : ℕ) (i : Agent init (dec f N) stop k) : ℕ :=
  (shown e t i).2.1
/-- no nonfaulty agent has stopped by round `t` -/
def Running (e : GroupRun init (dec f N) stop k w) (F : Set (Agent init (dec f N) stop k)) (t : ℕ) :
    Prop := ∀ i ∉ F, status e t i ≠ 2
/-! ### Arithmetic of the clock -/
/-- EXPLO has at least one step -/
theorem lenT_pos (N : ℕ) : 1 ≤ lenT N := by
  unfold lenT
  rw [exploSeq_isUXS.2.1]
  exact Nat.mul_pos exploSeq_isUXS.1 (by positivity)
/-- the red period in terms of `T` -/
theorem redLen_eq (N : ℕ) : redLen N = 2 * lenT N + 1 := rfl
/-- the active part in terms of `T` -/
theorem actLen_eq (N : ℕ) : actLen N = 8 * lenT N + 10 := rfl
/-- the phase in terms of `T` -/
theorem phaseLen_eq (N : ℕ) : phaseLen N = 16 * lenT N + 20 := by
  unfold phaseLen; rw [actLen_eq]; omega

/-- quotient and remainder from a decomposition -/
theorem div_mod_of {c p x Q : ℕ} (h1 : c = p * Q + x) (h2 : x < Q) : c / Q = p ∧ c % Q = x := by
  subst h1
  have hQ : 0 < Q := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt h2, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

/-- quotient and remainder of the next number -/
theorem div_mod_cases (c : ℕ) {Q : ℕ} (hQ : 1 < Q) :
    c % Q < Q ∧ c = c / Q * Q + c % Q ∧
    ((c % Q + 1 < Q ∧ (c + 1) / Q = c / Q ∧ (c + 1) % Q = c % Q + 1) ∨
      (c % Q + 1 = Q ∧ (c + 1) / Q = c / Q + 1 ∧ (c + 1) % Q = 0)) := by
  have h1 : c % Q < Q := Nat.mod_lt _ (by omega)
  have h2 : c = c / Q * Q + c % Q := (Nat.div_add_mod' c Q).symm
  refine ⟨h1, h2, ?_⟩
  rcases Nat.lt_or_ge (c % Q + 1) Q with h3 | h3
  · exact Or.inl ⟨h3, div_mod_of (by omega) h3⟩
  · refine Or.inr ⟨by omega, div_mod_of (x := 0) ?_ (by omega)⟩
    rw [Nat.add_mul]; omega

/-! ### The rule, read forwards and backwards -/
section rules
variable {p τ l s : ℕ} {all : Multiset (Option ℕ × St)}

/-- before its last index a group goes on -/
theorem groupAct_lt {c : ℕ} (hc : c < redLen N + lenT N) :
    groupAct N c = (c + 4, if c < redLen N then none else some (c - redLen N)) := by
  unfold groupAct
  by_cases h1 : c < redLen N
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_left hc, ite_eq_right h1]
/-- at its last index a group stops -/
theorem groupAct_ge {c : ℕ} (hc : redLen N + lenT N ≤ c) : groupAct N c = (2, none) := by
  unfold groupAct
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- the rule of a group member -/
theorem rule_group {c : ℕ} : rule f N p τ l (c + 3) all =
    if thr f p ≤ (all.filter (InGroup c)).card then groupAct N c else (0, none) := rfl
/-- the rule of a builder -/
theorem rule_one : rule f N p τ l 1 all =
    if thr f p ≤ (all.filter (Ready N)).card then (3, none)
      else if τ < lenT N ∧ τ < steps p l then (1, some τ)
      else if τ < 3 * lenT N then (1, none) else (0, none) := rfl
/-- the rule of phase 0 -/
theorem rule_phase0 : rule f N 0 τ l 0 all = (0, if τ < lenT N then some τ else none) := rfl

/-- a waiting agent joins a tower that is large enough, or waits -/
theorem rule_wait_cases (hp : p ≠ 0) :
    (∃ j ≤ lenT N, thr f p ≤ (all.filter (InGroup (redLen N + j))).card ∧
      rule f N p τ l 0 all = groupAct N (redLen N + j)) ∨
    ((∀ j ≤ lenT N, ¬ thr f p ≤ (all.filter (InGroup (redLen N + j))).card) ∧
      rule f N p τ l 0 all = (0, none)) := by
  have h0 : rule f N p τ l 0 all = match (List.range (lenT N + 1)).find?
          (fun j => decide (thr f p ≤ (all.filter (InGroup (redLen N + j))).card)) with
        | some j => groupAct N (redLen N + j)
        | none => (0, none) := by
    show (if p = 0 then _ else _) = _
    rw [ite_eq_right hp]
  rw [h0]
  cases hf : (List.range (lenT N + 1)).find?
      (fun j => decide (thr f p ≤ (all.filter (InGroup (redLen N + j))).card)) with
  | some j =>
    left
    have h1 := List.find?_some hf
    have h2 := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    exact ⟨j, by omega, of_decide_eq_true h1, rfl⟩
  | none =>
    right
    refine ⟨fun j hj h1 => ?_, rfl⟩
    exact List.find?_eq_none.1 hf j (List.mem_range.2 (by omega)) (decide_eq_true h1)

/-- a group member never waits or builds by `groupAct` -/
theorem groupAct_ne (c : ℕ) : (groupAct N c).1 ≠ 0 ∧ (groupAct N c).1 ≠ 1 := by
  rcases Nat.lt_or_ge c (redLen N + lenT N) with h1 | h1
  · rw [groupAct_lt h1]; constructor <;> simp
  · rw [groupAct_ge h1]; constructor <;> simp

/-- where the statuses come from -/
theorem rule_inv (h2 : s ≠ 2) :
    ((rule f N p τ l s all).1 = 1 → s = 1 ∧ τ < 3 * lenT N) ∧
    (∀ c, (rule f N p τ l s all).1 = c + 3 →
      (c = 0 ∧ s = 1 ∧ thr f p ≤ (all.filter (Ready N)).card ∧ (rule f N p τ l s all).2 = none) ∨
      ∃ c0, c = c0 + 1 ∧ c0 < redLen N + lenT N ∧ thr f p ≤ (all.filter (InGroup c0)).card ∧
        (rule f N p τ l s all).2 = (if c0 < redLen N then none else some (c0 - redLen N)) ∧
        (s = c0 + 3 ∨ s = 0 ∧ redLen N ≤ c0)) ∧
    ((rule f N p τ l s all).1 = 2 → (rule f N p τ l s all).2 = none ∧
      ∃ c0, redLen N + lenT N ≤ c0 ∧ thr f p ≤ (all.filter (InGroup c0)).card ∧
        (s = c0 + 3 ∨ s = 0 ∧ c0 = redLen N + lenT N)) := by
  have key : ∀ c0, thr f p ≤ (all.filter (InGroup c0)).card →
      (s = c0 + 3 ∨ s = 0 ∧ redLen N ≤ c0 ∧ c0 ≤ redLen N + lenT N) →
      rule f N p τ l s all = groupAct N c0 →
      ((rule f N p τ l s all).1 = 1 → s = 1 ∧ τ < 3 * lenT N) ∧
      (∀ c, (rule f N p τ l s all).1 = c + 3 →
        (c = 0 ∧ s = 1 ∧ thr f p ≤ (all.filter (Ready N)).card ∧ (rule f N p τ l s all).2 = none) ∨
        ∃ c0, c = c0 + 1 ∧ c0 < redLen N + lenT N ∧ thr f p ≤ (all.filter (InGroup c0)).card ∧
          (rule f N p τ l s all).2 = (if c0 < redLen N then none else some (c0 - redLen N)) ∧
          (s = c0 + 3 ∨ s = 0 ∧ redLen N ≤ c0)) ∧
      ((rule f N p τ l s all).1 = 2 → (rule f N p τ l s all).2 = none ∧
        ∃ c0, redLen N + lenT N ≤ c0 ∧ thr f p ≤ (all.filter (InGroup c0)).card ∧
          (s = c0 + 3 ∨ s = 0 ∧ c0 = redLen N + lenT N)) := by
    intro c0 h3 h4 h5
    rw [h5]
    refine ⟨fun h6 => ((groupAct_ne c0).2 h6).elim, ?_⟩
    rcases Nat.lt_or_ge c0 (redLen N + lenT N) with h1 | h1
    · rw [groupAct_lt h1]
      refine ⟨fun c hc => Or.inr ⟨c0, ?_, h1, h3, rfl, ?_⟩, fun hc => ?_⟩
      · simp only at hc; omega
      · rcases h4 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr ⟨h4.1, h4.2.1⟩
      · simp only at hc; omega
    · rw [groupAct_ge h1]
      refine ⟨fun c hc => ?_, fun _ => ⟨rfl, c0, h1, h3, ?_⟩⟩
      · simp only at hc; omega
      · omega
  have zero : ∀ o, rule f N p τ l s all = (0, o) →
      ((rule f N p τ l s all).1 = 1 → s = 1 ∧ τ < 3 * lenT N) ∧
      (∀ c, (rule f N p τ l s all).1 = c + 3 →
        (c = 0 ∧ s = 1 ∧ thr f p ≤ (all.filter (Ready N)).card ∧ (rule f N p τ l s all).2 = none) ∨
        ∃ c0, c = c0 + 1 ∧ c0 < redLen N + lenT N ∧ thr f p ≤ (all.filter (InGroup c0)).card ∧
          (rule f N p τ l s all).2 = (if c0 < redLen N then none else some (c0 - redLen N)) ∧
          (s = c0 + 3 ∨ s = 0 ∧ redLen N ≤ c0)) ∧
      ((rule f N p τ l s all).1 = 2 → (rule f N p τ l s all).2 = none ∧
        ∃ c0, redLen N + lenT N ≤ c0 ∧ thr f p ≤ (all.filter (InGroup c0)).card ∧
          (s = c0 + 3 ∨ s = 0 ∧ c0 = redLen N + lenT N)) := by
    intro o h5
    rw [h5]
    exact ⟨fun h6 => absurd h6 (by simp), fun c h6 => absurd h6 (by simp),
      fun h6 => absurd h6 (by simp)⟩
  match s, h2 with
  | 0, _ =>
    by_cases hp : p = 0
    · subst hp; exact zero _ rule_phase0
    · rcases rule_wait_cases (f := f) (N := N) (τ := τ) (l := l) (all := all) hp with
        ⟨j, h1, h3, h4⟩ | ⟨-, h4⟩
      · exact key _ h3 (Or.inr ⟨rfl, by omega, by omega⟩) h4
      · exact zero _ h4
  | 1, _ =>
    by_cases h1 : thr f p ≤ (all.filter (Ready N)).card
    · rw [rule_one, ite_eq_left h1]
      refine ⟨fun h6 => absurd h6 (by simp), fun c hc => Or.inl ⟨?_, rfl, h1, rfl⟩,
        fun h6 => absurd h6 (by simp)⟩
      simp only at hc; omega
    · by_cases h3 : τ < 3 * lenT N
      · have h4 : (rule f N p τ l 1 all).1 = 1 := by
          rw [rule_one, ite_eq_right h1]
          by_cases h5 : τ < lenT N ∧ τ < steps p l
          · rw [ite_eq_left h5]
          · rw [ite_eq_right h5, ite_eq_left h3]
        rw [h4]
        exact ⟨fun _ => ⟨rfl, h3⟩, fun c hc => by omega, fun hc => by omega⟩
      · refine zero none ?_
        rw [rule_one, ite_eq_right h1, ite_eq_right (by omega), ite_eq_right h3]
  | c + 3, _ =>
    by_cases h1 : thr f p ≤ (all.filter (InGroup c)).card
    · exact key c h1 (Or.inl rfl) (by rw [rule_group, ite_eq_left h1])
    · exact zero none (by rw [rule_group, ite_eq_right h1])

/-- the next status is bounded, whatever the agent sees -/
theorem rule_le : (rule f N p τ l s all).1 ≤ s + redLen N + lenT N + 5 := by
  by_contra h1
  by_cases h2 : s = 2
  · subst h2; exact h1 (by show 2 ≤ _; omega)
  · obtain ⟨c, hc⟩ : ∃ c, (rule f N p τ l s all).1 = c + 3 :=
      ⟨(rule f N p τ l s all).1 - 3, by omega⟩
    rcases (rule_inv h2).2.1 c hc with h3 | ⟨c0, h3, h4, -⟩ <;> omega
end rules

/-! ### One round of one agent -/
/-- the decision in the active part -/
theorem dec_act (l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × St)) (s : St)
    (h2 : ¬ s.2.1 = 2) (hτ : s.1 % phaseLen N < actLen N) (r : ℕ × Option ℕ)
    (hr : r = rule f N (s.1 / phaseLen N) (s.1 % phaseLen N) l s.2.1 ((some l, s) ::ₘ o)) :
    dec f N l D d arr o s =
      ((s.1 + 1, r.1, pushOf d arr (moveOf N D d r.2) :: s.2.2), moveOf N D d r.2) := by
  subst hr
  unfold dec
  rw [ite_eq_right h2]
  exact ite_eq_left hτ
/-- the decision on the way back -/
theorem dec_back (l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × St)) (s : St)
    (h2 : ¬ s.2.1 = 2) (hτ : ¬ s.1 % phaseLen N < actLen N) :
    dec f N l D d arr o s = ((s.1 + 1, if (s.1 + 1) % phaseLen N = 0 then
      startStatus (s.1 / phaseLen N + 1) l else 0, s.2.2.tail), popAct D (s.2.2.headD 0)) := by
  unfold dec
  rw [ite_eq_right h2]
  exact ite_eq_right hτ
/-- the decision of a stopped agent -/
theorem dec_stopped (l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × St)) (s : St)
    (h2 : s.2.1 = 2) : dec f N l D d arr o s = (s, .stay) := by
  unfold dec
  exact ite_eq_left h2

/-- the outcome of the rule in the active part of a phase -/
def out (h : ((groupProgram init (dec f N) stop).runAlgorithm k).program.agents = w.team)
    (e : GroupRun init (dec f N) stop k w) (t : ℕ) (i : Agent init (dec f N) stop k) :
    ℕ × Option ℕ :=
  rule f N (clock e t i / phaseLen N) (clock e t i % phaseLen N) (lab h i) (status e t i)
    (here e t (agentPosition e t i))
/-- the node after a move of the rule -/
def goTo (w : GraphAgentInstance) (N : ℕ) (u : Fin w.n) : Option ℕ → Fin w.n
  | none => u
  | some j => RetraceWalk.follow w.G u [(exploSeq N).getD j 0]

/-- the decision of a nonfaulty agent in the active part -/
theorem decision_act (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (h2 : status e t i ≠ 2)
    (hτ : clock e t i % phaseLen N < actLen N) :
    decision e t i = ((clock e t i + 1, (out h e t i).1,
      pushOf (w.G.degree (agentPosition e t i)) ((PortGraph.mask w.G).rev (agentPosition e t i))
        (moveOf N w.D (w.G.degree (agentPosition e t i)) (out h e t i).2) :: (shown e t i).2.2.2),
      moveOf N w.D (w.G.degree (agentPosition e t i)) (out h e t i).2) := by
  have h1 : ((some (lab h i), (shown e t i).2) : Option ℕ × St) ::ₘ others e t i =
      here e t (agentPosition e t i) := by
    rw [← cons_others]
    exact congrArg (· ::ₘ others e t i) (Prod.ext (R.label_true t hi).symm rfl)
  unfold decision
  rw [R.label_true t hi, Option.getD_some]
  refine dec_act _ _ _ _ _ _ h2 hτ _ ?_
  unfold out
  rw [← h1]

/-- the decision of a nonfaulty agent on the way back -/
theorem decision_back {i} {t : ℕ} (h2 : status e t i ≠ 2)
    (hτ : actLen N ≤ clock e t i % phaseLen N) (hl : (reportedLabel e t i).getD 0 = lab h i) :
    decision e t i = ((clock e t i + 1, if (clock e t i + 1) % phaseLen N = 0 then
      startStatus (clock e t i / phaseLen N + 1) (lab h i) else 0, (shown e t i).2.2.2.tail),
      popAct w.D ((shown e t i).2.2.2.headD 0)) := by
  unfold decision
  rw [hl]
  exact dec_back _ _ _ _ _ _ h2 (not_lt.2 hτ)

/-- the action of the rule leads to `goTo` -/
theorem actMove_moveOf (u : Fin w.n) (r : Option ℕ) :
    RetraceWalk.actMove w.G u (moveOf N w.D (w.G.degree u) r) = goTo w N u r := by
  cases r with
  | none => rfl
  | some j => exact actMove_portAct _ _ _

/-- one round of the active part -/
theorem step_act (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∈ e.sched t)
    (h2 : status e t i ≠ 2) (hτ : clock e t i % phaseLen N < actLen N) :
    clock e (t + 1) i = clock e t i + 1 ∧ status e (t + 1) i = (out h e t i).1 ∧
      agentPosition e (t + 1) i = goTo w N (agentPosition e t i) (out h e t i).2 ∧
      (shown e (t + 1) i).2.2.2.length = (shown e t i).2.2.2.length + 1 ∧
      RetraceWalk.retrace w.G (agentPosition e (t + 1) i) (shown e (t + 1) i).2.2.2 =
        RetraceWalk.retrace w.G (agentPosition e t i) (shown e t i).2.2.2 := by
  obtain ⟨h3, h4⟩ := step_awake (R.follows t i hi) hs
  rw [decision_act R hi h2 hτ] at h3 h4
  unfold clock status
  rw [h4, h3]
  exact ⟨rfl, rfl, actMove_moveOf _ _, rfl, retrace_push _ _ _ _⟩

/-- one round of the way back -/
theorem step_back (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∈ e.sched t)
    (h2 : status e t i ≠ 2) (hτ : actLen N ≤ clock e t i % phaseLen N) :
    clock e (t + 1) i = clock e t i + 1 ∧
      status e (t + 1) i = (if (clock e t i + 1) % phaseLen N = 0 then
        startStatus (clock e t i / phaseLen N + 1) (lab h i) else 0) ∧
      (shown e (t + 1) i).2.2.2.length = (shown e t i).2.2.2.length - 1 ∧
      RetraceWalk.retrace w.G (agentPosition e (t + 1) i) (shown e (t + 1) i).2.2.2 =
        RetraceWalk.retrace w.G (agentPosition e t i) (shown e t i).2.2.2 := by
  obtain ⟨h3, h4⟩ := step_awake (R.follows t i hi) hs
  rw [decision_back (h := h) h2 hτ (by rw [R.label_true t hi]; rfl)] at h3 h4
  unfold clock status
  rw [h4, h3]
  refine ⟨rfl, rfl, List.length_tail, ?_⟩
  cases (shown e t i).2.2.2 with
  | nil => rfl
  | cons c st => exact retrace_pop _ _ _ _

/-- a dormant agent has clock 0 and waits -/
theorem asleep (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∉ e.sched t) :
    clock e t i = 0 ∧ status e t i = 0 := by
  have h1 : e.conf t i = e.conf 0 i := dormant_conf (fun s _ => R.follows s i hi)
    fun s hst hs' => hs (R.wake.1.mono hst.le hs')
  have h2 : shown e t i = shown e 0 i := by unfold shown reportedLabel; rw [h1]
  unfold clock status
  rw [h2, (R.start_facts i).2]
  exact ⟨rfl, rfl⟩

/-- the state at round 0 -/
theorem at_zero (R : ByzRun False f h e F) (i) :
    clock e 0 i = 0 ∧ status e 0 i = 0 ∧ (shown e 0 i).2.2.2 = [] := by
  unfold clock status
  rw [(R.start_facts i).2]
  exact ⟨rfl, rfl, rfl⟩

/-- a stopped agent does not change -/
theorem step_stopped (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (h2 : status e t i = 2) :
    (shown e (t + 1) i).2 = (shown e t i).2 ∧ agentPosition e (t + 1) i = agentPosition e t i := by
  by_cases hs : i ∈ e.sched t
  · obtain ⟨h3, h4⟩ := step_awake (R.follows t i hi) hs
    have h5 : decision e t i = ((shown e t i).2, .stay) := dec_stopped _ _ _ _ _ _ h2
    rw [h5] at h3 h4
    exact ⟨congrArg Prod.snd h4, h3⟩
  · obtain ⟨h3, h4⟩ := step_sleep R hi hs
    exact ⟨congrArg Prod.snd h3, h4⟩

/-! ### A. The clock (Prop. 3.1, 3.2, Lemma 3.1) -/
/-- a stopped agent keeps its state and its node -/
theorem stopped_stays (R : ByzRun False f h e F) {i} (hi : i ∉ F) {s t : ℕ} (hst : s ≤ t)
    (h2 : status e s i = 2) : (shown e t i).2 = (shown e s i).2 ∧
      agentPosition e t i = agentPosition e s i := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t _ ih =>
    have h3 : status e t i = 2 := by unfold status; rw [ih.1]; exact h2
    obtain ⟨h4, h5⟩ := step_stopped R hi h3
    exact ⟨h4.trans ih.1, h5.trans ih.2⟩

/-- an agent that has not stopped had not stopped before -/
theorem not_stopped_before (R : ByzRun False f h e F) {i} (hi : i ∉ F) {s t : ℕ} (hst : s ≤ t)
    (h2 : status e t i ≠ 2) : status e s i ≠ 2 := fun h3 => h2 (by
  unfold status; rw [(stopped_stays R hi hst h3).1]; exact h3)

/-- `Running` holds in every earlier round -/
theorem Running.mono (R : ByzRun False f h e F) {s t : ℕ} (hst : s ≤ t) (hr : Running e F t) :
    Running e F s := fun i hi => not_stopped_before R hi hst (hr i hi)

/-- the clock of an active agent grows by one -/
theorem step_clock (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∈ e.sched t)
    (h2 : status e t i ≠ 2) : clock e (t + 1) i = clock e t i + 1 := by
  rcases Nat.lt_or_ge (clock e t i % phaseLen N) (actLen N) with hτ | hτ
  · exact (step_act R hi hs h2 hτ).1
  · exact (step_back R hi hs h2 hτ).1

/-- the clock of a running agent is the number of its active rounds -/
theorem clock_eq_age (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (ht : status e t i ≠ 2) :
    clock e t i = age e t i := by
  induction t with
  | zero => rw [(at_zero R i).1]; simp [age]
  | succ t ih =>
    have h2 := not_stopped_before R hi (Nat.le_succ t) ht
    by_cases hs : i ∈ e.sched t
    · rw [step_clock R hi hs h2, (age_succ t i).1 hs, ih h2]
    · rw [(age_succ t i).2 hs, ← ih h2]
      unfold clock; rw [(step_sleep R hi hs).1]

/-- the clock of an active agent counts the rounds -/
theorem clock_run (R : ByzRun False f h e F) {i} (hi : i ∉ F) {a t : ℕ} (hat : a ≤ t)
    (ht : status e t i ≠ 2) (hs : i ∈ e.sched a) : clock e t i = clock e a i + (t - a) := by
  induction t, hat using Nat.le_induction with
  | base => simp
  | succ t hat ih =>
    have h2 := not_stopped_before R hi (Nat.le_succ t) ht
    rw [step_clock R hi (R.wake.1.mono hat hs) h2, ih h2]; omega

/-- an agent with a positive clock or status is active -/
theorem awake_of_clock (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ}
    (ht : clock e t i ≠ 0 ∨ status e t i ≠ 0) : i ∈ e.sched t := by
  by_contra hs
  obtain ⟨h1, h2⟩ := asleep R hi hs
  exact ht.elim (· h1) (· h2)

/-- an agent with a positive clock or status in the next round is active -/
theorem awake_of_succ (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ}
    (ht : clock e (t + 1) i ≠ 0 ∨ status e (t + 1) i ≠ 0) : i ∈ e.sched t := by
  by_contra hs
  obtain ⟨h1, h2⟩ := asleep R hi hs
  unfold clock status at ht
  rw [(step_sleep R hi hs).1] at ht
  exact ht.elim (· h1) (· h2)

/-- Prop. 3.2: at the start of a phase an agent is on its start node -/
theorem home_at_phase_start (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t p : ℕ}
    (ht : status e t i ≠ 2) (hp : clock e t i = p * phaseLen N) :
    agentPosition e t i = agentPosition e 0 i ∧
      status e t i = startStatus p (w.labels (Fin.cast h i)) := by
  have hQ := phaseLen_eq N
  have hA := actLen_eq N
  have key : ∀ t, status e t i ≠ 2 →
      RetraceWalk.retrace w.G (agentPosition e t i) (shown e t i).2.2.2 = agentPosition e 0 i ∧
      (shown e t i).2.2.2.length = (if clock e t i % phaseLen N < actLen N then
        clock e t i % phaseLen N else phaseLen N - clock e t i % phaseLen N) ∧
      (clock e t i % phaseLen N = 0 → status e t i =
        startStatus (clock e t i / phaseLen N) (lab h i)) := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨h1, h2, h3⟩ := at_zero R i
      rw [h1, h2, h3, Nat.zero_mod, Nat.zero_div, ite_eq_left (by omega)]
      exact ⟨rfl, rfl, fun _ => rfl⟩
    | succ t ih =>
      intro ht
      have h2 := not_stopped_before R hi (Nat.le_succ t) ht
      obtain ⟨i1, i2, i3⟩ := ih h2
      by_cases hs : i ∈ e.sched t
      · obtain ⟨c1, c2, c3⟩ := div_mod_cases (clock e t i) (Q := phaseLen N) (by omega)
        rcases Nat.lt_or_ge (clock e t i % phaseLen N) (actLen N) with hτ | hτ
        · obtain ⟨s1, s2, s3, s4, s5⟩ := step_act R hi hs h2 hτ
          rw [ite_eq_left hτ] at i2
          rw [s1, s4, s5, i1, i2]
          refine ⟨rfl, ?_, fun h0 => by omega⟩
          split_ifs <;> omega
        · obtain ⟨s1, s2, s4, s5⟩ := step_back R hi hs h2 hτ
          rw [ite_eq_right (by omega)] at i2
          rw [s1, s2, s4, s5, i1, i2]
          refine ⟨rfl, ?_, fun h0 => ?_⟩
          · split_ifs <;> omega
          · rw [ite_eq_left h0]
            rcases c3 with c3 | c3
            · omega
            · rw [c3.2.1]
      · obtain ⟨s1, s2⟩ := step_sleep R hi hs
        unfold clock status at *
        rw [s1, s2]
        exact ⟨i1, i2, i3⟩
  obtain ⟨h1, h2, h3⟩ := key t ht
  obtain ⟨h4, h5⟩ := div_mod_of (c := clock e t i) (p := p) (Q := phaseLen N) (x := 0) (by rw [hp]; rfl) (by omega)
  rw [h5, ite_eq_left (by omega)] at h2
  rw [List.eq_nil_of_length_eq_zero h2] at h1
  exact ⟨h1, by rw [h3 h5, h4]⟩

/-- in phase 0 every agent waits -/
theorem status_phase0 (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ}
    (hc : clock e t i < phaseLen N) : status e t i = 0 := by
  have hQ := phaseLen_eq N
  induction t with
  | zero => exact (at_zero R i).2.1
  | succ t ih =>
    by_cases hs : i ∈ e.sched t
    · by_cases h2 : status e t i = 2
      · have h3 := (step_stopped R hi h2).1
        have h4 := ih (by unfold clock at *; rwa [h3] at hc)
        omega
      · have h3 := step_clock R hi hs h2
        have h4 : clock e t i < phaseLen N := by omega
        have h5 := ih h4
        rcases Nat.lt_or_ge (clock e t i % phaseLen N) (actLen N) with hτ | hτ
        · rw [(step_act R hi hs h2 hτ).2.1, out, h5, Nat.div_eq_of_lt h4, rule_phase0]
        · rw [(step_back R hi hs h2 hτ).2.1, ite_eq_right]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have h3 := (step_sleep R hi hs).1
      unfold clock status at *
      rw [h3] at hc ⊢
      exact ih hc

/-- Prop. 3.1: the clocks of the nonfaulty agents differ by at most `T` -/
theorem clock_gap (R : ByzRun False f h e F) (hc : w.H.Connected) (hn : w.n = N) {i j} (hi : i ∉ F)
    (hj : j ∉ F) {t : ℕ} (ht : Running e F t) : clock e t i ≤ clock e t j + lenT N := by
  have hQ := phaseLen_eq N
  have hA := actLen_eq N
  by_contra hlt
  have hs := awake_of_clock R hi (t := t) (Or.inl (by omega))
  obtain ⟨r, hrt, hr, hr0⟩ := first_wake hs
  have h0 : clock e r i = 0 := by
    have h1 : e.conf r i = e.conf 0 i := dormant_conf (fun s _ => R.follows s i hi) hr0
    have h2 : shown e r i = shown e 0 i := by unfold shown reportedLabel; rw [h1]
    unfold clock; rw [h2]; exact (at_zero R i).1
  have h1 := clock_run R hi hrt (ht i hi) hr
  have h2 : ∀ x, r + x ≤ t → clock e (r + x) i = x := fun x hx => by
    rw [clock_run R hi (Nat.le_add_right r x) (Running.mono R hx ht i hi) hr]; omega
  have hv := explo_visits (e := e) (i := i) (s := r) (N := N) hc hn.le (fun t => R.follows t i hi)
    (fun x _ => R.wake.1.mono (Nat.le_add_right r x) hr) (fun x hx => by
      have hx' : x < lenT N := hx
      have h3 := h2 x (by omega)
      have h4 : clock e (r + x) i % phaseLen N = x := by rw [h3, Nat.mod_eq_of_lt (by omega)]
      rw [decision_act R hi (Running.mono R (by omega) ht i hi) (by omega), out, h4,
        status_phase0 R hi (by omega), h3, Nat.div_eq_of_lt (by omega), rule_phase0,
        ite_eq_left hx', moveOf, List.getD_eq_getElem _ _ hx])
  have h5 : j ∈ e.sched (r + lenT N) := R.all_awake hr hv hj
  have h6 := clock_run R hj (show r + lenT N ≤ t by omega) (ht j hj) h5
  omega

/-- around an orange builder the clocks of all nonfaulty agents are in its phase (Lemma 3.3) -/
theorem window (R : ByzRun False f h e F) (hc : w.H.Connected) (hn : w.n = N) {m} (hm : m ∉ F)
    {a t : ℕ} (hat : a ≤ t) (hr : Running e F t) (hrd : Ready N (shown e a m)) :
    1 ≤ clock e a m / phaseLen N ∧ ∀ j ∉ F, j ∈ e.sched a ∧
      clock e a m / phaseLen N * phaseLen N + lenT N + (t - a) ≤ clock e t j ∧
      clock e t j ≤ clock e a m / phaseLen N * phaseLen N + 4 * lenT N + (t - a) := by
  have hQ := phaseLen_eq N
  have hra := Running.mono R hat hr
  obtain ⟨h1, h2, h3⟩ := hrd
  have h1' : status e a m = 1 := h1
  have h2' : 2 * lenT N ≤ clock e a m % phaseLen N := h2
  have h3' : clock e a m % phaseLen N ≤ 3 * lenT N := h3
  obtain ⟨c1, c2, -⟩ := div_mod_cases (clock e a m) (Q := phaseLen N) (by omega)
  have hp : 1 ≤ clock e a m / phaseLen N := by
    by_contra h0
    have := status_phase0 R hm (t := a) (by
      rw [Nat.eq_zero_of_not_pos h0] at c2; omega)
    omega
  refine ⟨hp, fun j hj => ?_⟩
  have g1 := clock_gap R hc hn hm hj hra
  have g2 := clock_gap R hc hn hj hm hra
  have hl := lenT_pos N
  have hs := awake_of_clock R hj (t := a) (Or.inl (by omega))
  have h4 := clock_run R hj hat (hr j hj) hs
  exact ⟨hs, by omega, by omega⟩

/-- within `4T + 5` rounds of an orange builder all nonfaulty agents are in its phase -/
theorem window_phase (R : ByzRun False f h e F) (hc : w.H.Connected) (hn : w.n = N) {m} (hm : m ∉ F)
    {a t : ℕ} (hat : a ≤ t) (hr : Running e F t) (hrd : Ready N (shown e a m))
    (hlt : t - a ≤ 4 * lenT N + 5) {j} (hj : j ∉ F) :
    clock e t j / phaseLen N = clock e a m / phaseLen N ∧
      lenT N + (t - a) ≤ clock e t j % phaseLen N ∧
      clock e t j % phaseLen N ≤ 4 * lenT N + (t - a) := by
  have hQ := phaseLen_eq N
  obtain ⟨-, h1⟩ := window R hc hn hm hat hr hrd
  obtain ⟨-, h2, h3⟩ := h1 j hj
  obtain ⟨h4, h5⟩ := div_mod_of (c := clock e t j) (p := clock e a m / phaseLen N) (Q := phaseLen N)
    (x := clock e t j - clock e a m / phaseLen N * phaseLen N) (by omega) (by omega)
  exact ⟨h4, by omega, by omega⟩

/-! ### B. One group (Lemmas 3.2, 3.4, 3.5) -/
/-- the two statuses at the start of a phase -/
theorem startStatus_cases (p l : ℕ) :
    startStatus p l = 0 ∨ (startStatus p l = 1 ∧ l ∈ keys p ∧ 1 ≤ p) := by
  unfold startStatus
  by_cases hl : l ∈ keys p
  · refine Or.inr ⟨ite_eq_left hl, hl, ?_⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact absurd hl (by simp [keys, config])
    · exact hp
  · exact Or.inl (ite_eq_right hl)

/-- where a group status comes from -/
theorem group_inv (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t c : ℕ}
    (hs : status e (t + 1) i = c + 3) : i ∈ e.sched t ∧ status e t i ≠ 2 ∧
      ((c = 0 ∧ status e t i = 1 ∧
          thr f (clock e t i / phaseLen N) ≤ cnt e t (agentPosition e t i) (Ready N) ∧
          agentPosition e (t + 1) i = agentPosition e t i) ∨
        ∃ c0, c = c0 + 1 ∧ c0 < redLen N + lenT N ∧
          thr f (clock e t i / phaseLen N) ≤ cnt e t (agentPosition e t i) (InGroup c0) ∧
          agentPosition e (t + 1) i = goTo w N (agentPosition e t i)
            (if c0 < redLen N then none else some (c0 - redLen N)) ∧
          (status e t i = c0 + 3 ∨ status e t i = 0 ∧ redLen N ≤ c0)) := by
  have h1 := awake_of_succ R hi (t := t) (Or.inr (by omega))
  have h2 : status e t i ≠ 2 := fun h2 => by
    have h3 := (step_stopped R hi h2).1
    unfold status at *
    rw [h3] at hs; omega
  refine ⟨h1, h2, ?_⟩
  rcases Nat.lt_or_ge (clock e t i % phaseLen N) (actLen N) with hτ | hτ
  · obtain ⟨-, s2, s3, -⟩ := step_act R hi h1 h2 hτ
    rw [s2] at hs
    rcases (rule_inv h2).2.1 c hs with ⟨a1, a2, a3, a4⟩ | ⟨c0, a1, a2, a3, a4, a5⟩
    · exact Or.inl ⟨a1, a2, a3, by rw [s3, out, a4]; rfl⟩
    · exact Or.inr ⟨c0, a1, a2, a3, by rw [s3, out, a4], a5⟩
  · rw [(step_back R hi h1 h2 hτ).2.1] at hs
    split_ifs at hs
    rcases startStatus_cases (clock e t i / phaseLen N + 1) (lab h i) with h5 | h5 <;> omega

/-- where a stop comes from -/
theorem stop_inv (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (h2 : status e t i ≠ 2)
    (hs : status e (t + 1) i = 2) : i ∈ e.sched t ∧
      agentPosition e (t + 1) i = agentPosition e t i ∧ ∃ c0, redLen N + lenT N ≤ c0 ∧
        thr f (clock e t i / phaseLen N) ≤ cnt e t (agentPosition e t i) (InGroup c0) ∧
        (status e t i = c0 + 3 ∨ status e t i = 0 ∧ c0 = redLen N + lenT N) := by
  have h1 := awake_of_succ R hi (t := t) (Or.inr (by omega))
  refine ⟨h1, ?_⟩
  rcases Nat.lt_or_ge (clock e t i % phaseLen N) (actLen N) with hτ | hτ
  · obtain ⟨-, s2, s3, -⟩ := step_act R hi h1 h2 hτ
    rw [s2] at hs
    obtain ⟨a1, a2⟩ := (rule_inv h2).2.2 hs
    exact ⟨by rw [s3, out, a1]; rfl, a2⟩
  · rw [(step_back R hi h1 h2 hτ).2.1] at hs
    split_ifs at hs
    rcases startStatus_cases (clock e t i / phaseLen N + 1) (lab h i) with h5 | h5 <;> omega

/-- a builder has a label of the hypothesis, and only in the first `3T + 1` rounds of a phase -/
theorem builder_inv (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : status e t i = 1) :
    lab h i ∈ keys (clock e t i / phaseLen N) ∧ clock e t i % phaseLen N ≤ 3 * lenT N := by
  have hQ := phaseLen_eq N
  induction t with
  | zero => have := (at_zero R i).2.1; omega
  | succ t ih =>
    have h1 := awake_of_succ R hi (t := t) (Or.inr (by omega))
    have h2 : status e t i ≠ 2 := fun h2 => by
      have h3 := (step_stopped R hi h2).1
      unfold status at *
      rw [h3] at hs; omega
    obtain ⟨-, -, c3⟩ := div_mod_cases (clock e t i) (Q := phaseLen N) (by omega)
    rcases Nat.lt_or_ge (clock e t i % phaseLen N) (actLen N) with hτ | hτ
    · obtain ⟨s1, s2, -⟩ := step_act R hi h1 h2 hτ
      rw [s2] at hs
      obtain ⟨a1, a2⟩ := (rule_inv h2).1 hs
      obtain ⟨b1, -⟩ := ih a1
      rw [s1]
      rcases c3 with c3 | c3
      · rw [c3.2.1, c3.2.2]; exact ⟨b1, by omega⟩
      · omega
    · obtain ⟨s1, s2, -⟩ := step_back R hi h1 h2 hτ
      rw [s2] at hs
      split_ifs at hs with h0
      rcases startStatus_cases (clock e t i / phaseLen N + 1) (lab h i) with h5 | h5
      · omega
      · rw [s1]
        rcases c3 with c3 | c3
        · omega
        · rw [c3.2.1, c3.2.2]; exact ⟨h5.2.1, Nat.zero_le _⟩

/-- the age of a group is at most `redLen + T` -/
theorem group_le (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t c : ℕ}
    (hs : status e t i = c + 3) : c ≤ redLen N + lenT N := by
  cases t with
  | zero => have := (at_zero R i).2.1; omega
  | succ t =>
    obtain ⟨-, -, h3 | ⟨c0, h3, h4, -⟩⟩ := group_inv R hi hs <;> omega

/-- the threshold exceeds the number of Byzantine agents -/
theorem thr_pos (f p : ℕ) : f + 1 ≤ thr f p := le_max_right _ _

/-- a red agent was a builder at a node with enough orange builders, and since then its group was
large enough in every round -/
theorem group_origin (R : ByzRun False f h e F) (hc : w.H.Connected) (hn : w.n = N) {i} (hi : i ∉ F)
    {t c : ℕ} (hr : Running e F t) (hcR : c ≤ redLen N) (hs : status e t i = c + 3) :
    ∃ a, t = a + c + 1 ∧ ∃ m ∉ F, Ready N (shown e a m) ∧
      lab h i ∈ keys (clock e a m / phaseLen N) ∧
      thr f (clock e a m / phaseLen N) ≤ cnt e a (agentPosition e t i) (Ready N) ∧
      ∀ c' < c, thr f (clock e a m / phaseLen N) ≤
        cnt e (a + 1 + c') (agentPosition e t i) (InGroup c') := by
  have hR := redLen_eq N
  induction c generalizing t with
  | zero =>
    cases t with
    | zero => have := (at_zero R i).2.1; omega
    | succ t =>
      obtain ⟨-, -, ⟨-, h1, h2, h3⟩ | ⟨c0, h3, -⟩⟩ := group_inv R hi hs
      · obtain ⟨m, hm, -, hrd⟩ := witness R (thr_pos f _) _ h2
        have hw := (window_phase R hc hn hm le_rfl (Running.mono R (Nat.le_succ t) hr) hrd
          (by omega) hi).1
        refine ⟨t, rfl, m, hm, hrd, ?_, ?_, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
        · rw [← hw]; exact (builder_inv R hi h1).1
        · rw [← hw, h3]; exact h2
      · omega
  | succ c ih =>
    cases t with
    | zero => have := (at_zero R i).2.1; omega
    | succ t =>
      obtain ⟨-, -, ⟨h1, -⟩ | ⟨c0, h1, h2, h3, h4, h5⟩⟩ := group_inv R hi hs
      · omega
      · obtain rfl : c = c0 := by omega
        rw [ite_eq_left (by omega)] at h4
        have hr' := Running.mono R (Nat.le_succ t) hr
        obtain ⟨a, ha, m, hm, hrd, a1, a2, a3⟩ := ih hr' (by omega)
          (h5.resolve_right fun h6 => by omega)
        have hw := (window_phase R hc hn hm (by omega) hr' hrd (by omega) hi).1
        have h4' : agentPosition e (t + 1) i = agentPosition e t i := h4
        refine ⟨a, by omega, m, hm, hrd, a1, by rw [h4']; exact a2, fun c' hc' => ?_⟩
        rw [h4']
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h6 | rfl
        · exact a3 c' h6
        · rw [← hw, show a + 1 + c' = t by omega]; exact h3

/-- a tower of index `δ` had age `R` exactly `δ` rounds ago -/
theorem tower_origin (R : ByzRun False f h e F) {i} (hi : i ∉ F) {t δ : ℕ}
    (hs : status e t i = redLen N + δ + 3) :
    ∃ t0, t = t0 + δ ∧ ∃ j ∉ F, status e t0 j = redLen N + 3 := by
  induction δ generalizing t i with
  | zero => exact ⟨t, rfl, i, hi, hs⟩
  | succ δ ih =>
    cases t with
    | zero => have := (at_zero R i).2.1; omega
    | succ t =>
      obtain ⟨-, -, ⟨h1, -⟩ | ⟨c0, h1, -, h3, -⟩⟩ := group_inv R hi hs
      · omega
      · obtain ⟨j, hj, -, hj2⟩ := witness R (thr_pos f _) _ h3
        have hj3 : status e t j = c0 + 3 := hj2
        obtain ⟨t0, h4, h5⟩ := ih (t := t) hj (by omega)
        exact ⟨t0, by omega, h5⟩

/-- an agent that is orange or red has a label of the hypothesis of its phase -/
theorem key_of (R : ByzRun False f h e F) (hc : w.H.Connected) (hn : w.n = N) {m} (hm : m ∉ F)
    {a : ℕ} (hr : Running e F a) (hrd : Ready N (shown e a m)) {j} (hj : j ∉ F)
    (hs : Ready N (shown e a j) ∨ ∃ c ≤ redLen N, InGroup c (shown e a j)) :
    lab h j ∈ keys (clock e a m / phaseLen N) := by
  have hR := redLen_eq N
  have hw := (window_phase R hc hn hm le_rfl hr hrd (by omega) hj).1
  rcases hs with hs | ⟨c, hcR, hs⟩
  · rw [← hw]; exact (builder_inv R hj hs.1).1
  · obtain ⟨a', ha, m', hm', hrd', h1, -⟩ := group_origin R hc hn hj hr hcR hs
    have hw' := (window_phase R hc hn hm' (by omega) hr hrd' (by omega) hj).1
    rw [← hw, hw']; exact h1

/-- a formation cannot happen while another group is red -/
theorem clash (R : ByzRun False f h e F) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) (hn : w.n = N) {m} (hm : m ∉ F) {a c : ℕ} (hr : Running e F a)
    (hrd : Ready N (shown e a m)) (hcR : c ≤ redLen N) {u v : Fin w.n}
    (h1 : thr f (clock e a m / phaseLen N) ≤ cnt e a u (InGroup c))
    (h2 : thr f (clock e a m / phaseLen N) ≤ cnt e a v (Ready N)) : False := by
  refine no_two_groups R hinj (K := keys (clock e a m / phaseLen N))
    (show (keys (clock e a m / phaseLen N)).card ≤ thr f (clock e a m / phaseLen N) from
      le_max_left _ _) (thr_pos f _) (InGroup c) (Ready N)
    (Or.inr fun x hx hx' => ?_) (fun j hj hjs => ?_) h1 h2
  · have h3 : x.2.2.1 = c + 3 := hx
    have h4 : x.2.2.1 = 1 := hx'.1
    omega
  · exact key_of R hc hn hm hr hrd hj (hjs.elim (fun h3 => Or.inr ⟨c, hcR, h3⟩) Or.inl)

/-- Lemmas 3.4 and 3.5: when a group leaves state red, every other nonfaulty agent is in the same
group or waits; `a` is the round of its formation -/
theorem one_tower (R : ByzRun False f h e F) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) (hn : w.n = N) {t : ℕ} (ht : Running e F t) {i} (hi : i ∉ F)
    (hs : status e t i = redLen N + 3) : (∃ a, t = a + redLen N + 1 ∧ ∃ m ∉ F, Ready N (shown e a m)) ∧
      ∀ j ∉ F, (status e t j = redLen N + 3 ∧ agentPosition e t j = agentPosition e t i) ∨
        status e t j = 0 := by
  have hR := redLen_eq N
  obtain ⟨a, ha, m, hm, hrd, h1, h2, h3⟩ := group_origin R hc hn hi ht le_rfl hs
  refine ⟨⟨a, ha, m, hm, hrd⟩, fun j hj => ?_⟩
  have hw := window_phase R hc hn hm (by omega) ht hrd (by omega) hj
  rcases Nat.lt_or_ge (status e t j) 3 with h4 | h4
  · have h5 := ht j hj
    rcases Nat.eq_zero_or_pos (status e t j) with h6 | h6
    · exact Or.inr h6
    · have := (builder_inv R hj (t := t) (by omega)).2
      omega
  · left
    obtain ⟨c, hcs⟩ : ∃ c, status e t j = c + 3 := ⟨status e t j - 3, by omega⟩
    have hle := group_le R hj hcs
    rcases Nat.lt_or_ge (redLen N) c with hcR | hcR
    · -- an older tower: its red period meets the formation
      exfalso
      obtain ⟨t0, h5, j', hj', h6⟩ := tower_origin R hj (t := t) (δ := c - redLen N) (by omega)
      obtain ⟨a0, ha0, m0, hm0, hrd0, -, -, b3⟩ :=
        group_origin R hc hn hj' (Running.mono R (by omega) ht) le_rfl h6
      have hw0 := window_phase R hc hn hm0 (by omega) ht hrd0 (by omega) hj
      have b4 := b3 (c - redLen N - 1) (by omega)
      rw [show a0 + 1 + (c - redLen N - 1) = a by omega, ← hw0.1, hw.1] at b4
      exact clash R hinj hc hn hm (Running.mono R (by omega) ht) hrd (by omega) b4 h2
    · obtain ⟨a', ha', m', hm', hrd', -, b2, -⟩ := group_origin R hc hn hj ht hcR hcs
      have hw' := window_phase R hc hn hm' (by omega) ht hrd' (by omega) hj
      rw [← hw'.1, hw.1] at b2
      rcases Nat.lt_or_ge c (redLen N) with hlt | hge
      · -- a younger group: it formed in the red period
        exfalso
        have b4 := h3 (redLen N - c - 1) (by omega)
        rw [show a + 1 + (redLen N - c - 1) = a' by omega, ← hw.1, hw'.1] at b4
        rw [← hw.1, hw'.1] at b2
        exact clash R hinj hc hn hm' (Running.mono R (by omega) ht) hrd' (by omega) b4 b2
      · obtain rfl : c = redLen N := by omega
        obtain rfl : a' = a := by omega
        refine ⟨hcs, ?_⟩
        by_contra hne
        exact no_two_groups R hinj (K := keys (clock e a' m / phaseLen N))
          (show (keys (clock e a' m / phaseLen N)).card ≤ thr f (clock e a' m / phaseLen N) from
            le_max_left _ _) (thr_pos f _) (Ready N) (Ready N) (Or.inl hne)
          (fun l hl hls => key_of R hc hn hm (Running.mono R (by omega) ht) hrd hl
            (Or.inl (hls.elim id id))) b2 h2

/-! ### C. The tower (Lemma 3.6) -/
/-- a tower of index `c`: all nonfaulty agents are in it, or wait at nodes it has not visited -/
def TowerAt (e : GroupRun init (dec f N) stop k w) (F : Set (Agent init (dec f N) stop k))
    (v : Fin w.n) (t c : ℕ) : Prop :=
  (∃ i ∉ F, status e t i = redLen N + c + 3) ∧
  (∃ p ≥ 1, ∀ j ∉ F, clock e t j / phaseLen N = p ∧ 3 * lenT N < clock e t j % phaseLen N ∧
    clock e t j % phaseLen N ≤ 6 * lenT N + 2 + c) ∧ ∀ j ∉ F,
    (status e t j = redLen N + c + 3 ∧
      agentPosition e t j = RetraceWalk.follow w.G v ((exploSeq N).take c)) ∨
    (status e t j = 0 ∧ ∀ c' < c,
      agentPosition e t j ≠ RetraceWalk.follow w.G v ((exploSeq N).take c'))

/-- a node with enough agents of a tower status is the node of the tower, and the index is `c` -/
theorem TowerAt.at_tower (R : ByzRun False f h e F) {t c c1 p : ℕ} {u v : Fin w.n}
    (ht : TowerAt e F v t c) (h1 : thr f p ≤ cnt e t u (InGroup c1)) :
    c1 = redLen N + c ∧ u = RetraceWalk.follow w.G v ((exploSeq N).take c) := by
  obtain ⟨j, hj, hu, hj2⟩ := witness R (thr_pos f _) _ h1
  have hj3 : status e t j = c1 + 3 := hj2
  rcases ht.2.2 j hj with ⟨h2, h3⟩ | ⟨h2, -⟩
  · exact ⟨by omega, hu.symm.trans h3⟩
  · omega

/-- what the agents of a tower round do: with enough agents all at the node of the tower act as the
group, the others wait; without, everybody waits -/
theorem TowerAt.act (R : ByzRun False f h e F) {t c : ℕ} {v : Fin w.n} (hcT : c ≤ lenT N)
    (ht : TowerAt e F v t c) : ∃ p, ∀ j ∉ F, j ∈ e.sched t ∧
      clock e (t + 1) j = clock e t j + 1 ∧
      ((thr f p ≤ cnt e t (RetraceWalk.follow w.G v ((exploSeq N).take c)) (InGroup (redLen N + c)) ∧
          agentPosition e t j = RetraceWalk.follow w.G v ((exploSeq N).take c) ∧
          status e (t + 1) j = (groupAct N (redLen N + c)).1 ∧
          agentPosition e (t + 1) j = goTo w N (agentPosition e t j) (groupAct N (redLen N + c)).2) ∨
        (thr f p ≤ cnt e t (RetraceWalk.follow w.G v ((exploSeq N).take c)) (InGroup (redLen N + c)) ∧
          agentPosition e t j ≠ RetraceWalk.follow w.G v ((exploSeq N).take c) ∧
          status e t j = 0 ∧
          status e (t + 1) j = 0 ∧ agentPosition e (t + 1) j = agentPosition e t j) ∨
        (¬ thr f p ≤ cnt e t (RetraceWalk.follow w.G v ((exploSeq N).take c))
            (InGroup (redLen N + c)) ∧ status e (t + 1) j = 0)) := by
  have hA := actLen_eq N
  obtain ⟨-, ⟨p, hp, hcl⟩, hall⟩ := id ht
  refine ⟨p, fun j hj => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hcl j hj
  have hne : clock e t j ≠ 0 := fun h0 => by rw [h0, Nat.zero_div] at k1; omega
  have hs := awake_of_clock R hj (Or.inl hne)
  have h2 : status e t j ≠ 2 := by rcases hall j hj with h1 | h1 <;> omega
  obtain ⟨s1, s2, s3, -⟩ := step_act R hj hs h2 (by omega)
  refine ⟨hs, s1, ?_⟩
  unfold out at s2 s3
  rw [k1] at s2 s3
  rcases hall j hj with ⟨h1, h3⟩ | ⟨h1, -⟩
  · rw [h1, rule_group] at s2 s3
    by_cases hκ : thr f p ≤ cnt e t (RetraceWalk.follow w.G v ((exploSeq N).take c))
        (InGroup (redLen N + c))
    · left
      rw [ite_eq_left (by rw [h3]; exact hκ)] at s2 s3
      exact ⟨hκ, h3, s2, s3⟩
    · right; right
      rw [ite_eq_right (by rw [h3]; exact hκ)] at s2
      exact ⟨hκ, s2⟩
  · rw [h1] at s2 s3
    rcases rule_wait_cases (f := f) (N := N) (p := p) (τ := clock e t j % phaseLen N) (l := lab h j)
      (all := here e t (agentPosition e t j)) (by omega) with ⟨j1, h4, h5, h6⟩ | ⟨h5, h6⟩
    · left
      obtain ⟨h7, h8⟩ := ht.at_tower R h5
      rw [h6, h7] at s2 s3
      refine ⟨?_, h8, s2, s3⟩
      rw [← h8, ← h7]; exact h5
    · right
      rw [h6] at s2 s3
      by_cases hκ : thr f p ≤ cnt e t (RetraceWalk.follow w.G v ((exploSeq N).take c))
          (InGroup (redLen N + c))
      · left
        refine ⟨hκ, fun h7 => h5 c hcT ?_, h1, s2, s3⟩
        rw [h7]; exact hκ
      · exact Or.inr ⟨hκ, s2⟩

/-- one round of a tower: it goes on with all agents of its node, or all nonfaulty agents wait -/
theorem tower_step (R : ByzRun False f h e F) {t c : ℕ}
    {v : Fin w.n} (hcT : c < lenT N) (ht : TowerAt e F v t c) :
    TowerAt e F v (t + 1) (c + 1) ∨ ∀ i ∉ F, status e (t + 1) i = 0 := by
  have hQ := phaseLen_eq N
  obtain ⟨p, hact⟩ := ht.act R hcT.le
  by_cases hκ : thr f p ≤ cnt e t (RetraceWalk.follow w.G v ((exploSeq N).take c))
      (InGroup (redLen N + c))
  · left
    have hg : groupAct N (redLen N + c) = (redLen N + c + 4, some c) := by
      rw [groupAct_lt (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have hu : ∀ u, u = RetraceWalk.follow w.G v ((exploSeq N).take c) →
        goTo w N u (some c) = RetraceWalk.follow w.G v ((exploSeq N).take (c + 1)) := by
      rintro u rfl
      have hcT' : c < (exploSeq N).length := hcT
      rw [goTo, List.take_succ_eq_append_getElem hcT', RetraceWalk.follow_append,
        List.getD_eq_getElem _ _ hcT']
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · obtain ⟨j, hj, hv, -⟩ := witness R (thr_pos f _) _ hκ
      refine ⟨j, hj, ?_⟩
      rcases (hact j hj).2.2 with ⟨-, -, h1, -⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩
      · rw [h1, hg]; show _ + 4 = _; omega
      · exact absurd hv h1
      · exact absurd hκ h1
    · obtain ⟨p', hp, hcl⟩ := ht.2.1
      refine ⟨p', hp, fun j hj => ?_⟩
      obtain ⟨k1, k2, k3⟩ := hcl j hj
      obtain ⟨-, -, c3⟩ := div_mod_cases (clock e t j) (Q := phaseLen N) (by omega)
      rw [(hact j hj).2.1]
      rcases c3 with c3 | c3
      · rw [c3.2.1, c3.2.2]; exact ⟨k1, by omega, by omega⟩
      · omega
    · rcases (hact j hj).2.2 with ⟨-, h0, h1, h2⟩ | ⟨-, h1, h2, h3, h4⟩ | ⟨h1, -⟩
      · left
        rw [h1, h2, hg]
        exact ⟨by show _ + 4 = _; omega, hu _ h0⟩
      · right
        refine ⟨h3, fun c' hc' => ?_⟩
        rw [h4]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h6 | rfl
        · rcases ht.2.2 j hj with ⟨h7, -⟩ | ⟨-, h7⟩
          · omega
          · exact h7 c' h6
        · exact h1
      · exact absurd hκ h1
  · right
    intro j hj
    rcases (hact j hj).2.2 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd h1 hκ
    · exact absurd h1 hκ
    · exact h1

/-- a nonfaulty agent with a tower age is in a tower that contains or misses all others -/
theorem tower_of_status (R : ByzRun False f h e F) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) (hn : w.n = N) {t c : ℕ} (hr : Running e F t) {i} (hi : i ∉ F)
    (hs : status e t i = redLen N + c + 3) : c ≤ lenT N ∧ ∃ v, TowerAt e F v t c := by
  have hR := redLen_eq N
  refine ⟨by have := group_le R hi hs; omega, ?_⟩
  induction c generalizing t i with
  | zero =>
    obtain ⟨⟨a, ha, m, hm, hrd⟩, h1⟩ := one_tower R hinj hc hn hr hi hs
    refine ⟨agentPosition e t i, ⟨i, hi, hs⟩, ⟨_, (window R hc hn hm (by omega) hr hrd).1,
      fun j hj => ?_⟩, fun j hj => ?_⟩
    · obtain ⟨h2, h3, h4⟩ := window_phase R hc hn hm (by omega) hr hrd (by omega) hj
      exact ⟨h2, by omega, by omega⟩
    · rcases h1 j hj with ⟨h2, h3⟩ | h2
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h2, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩
  | succ c ih =>
    cases t with
    | zero => have := (at_zero R i).2.1; omega
    | succ t =>
      obtain ⟨-, -, ⟨h1, -⟩ | ⟨c0, h1, h2, h3, -⟩⟩ := group_inv R hi hs
      · omega
      · obtain ⟨j, hj, -, hj2⟩ := witness R (thr_pos f _) _ h3
        have hj3 : status e t j = c0 + 3 := hj2
        obtain ⟨v, hv⟩ := ih (t := t) (Running.mono R (Nat.le_succ t) hr) hj (by omega)
        refine ⟨v, (tower_step R (by omega) hv).resolve_right fun h0 => ?_⟩
        have := h0 i hi
        omega

/-- Lemma 3.6 -/
theorem stop_together (R : ByzRun False f h e F) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) (hn : w.n = N) {t : ℕ} (hr : Running e F t) {i} (hi : i ∉ F)
    (hs : status e (t + 1) i = 2) : ∀ j ∉ F, status e (t + 1) j = 2 ∧ j ∈ e.sched (t + 1) ∧
      agentPosition e (t + 1) j = agentPosition e (t + 1) i := by
  obtain ⟨-, h1, c0, h2, h3, -⟩ := stop_inv R hi (hr i hi) hs
  obtain ⟨m, hm, -, hm2⟩ := witness R (thr_pos f _) _ h3
  have hm3 : status e t m = c0 + 3 := hm2
  have hle := group_le R hm hm3
  obtain rfl : c0 = redLen N + lenT N := by omega
  obtain ⟨-, v, hv⟩ := tower_of_status R hinj hc hn hr hm hm3
  have hg : groupAct N (redLen N + lenT N) = (2, none) := groupAct_ge le_rfl
  obtain ⟨p, hact⟩ := hv.act R le_rfl
  have hat : ∀ j ∉ F, agentPosition e t j =
      RetraceWalk.follow w.G v ((exploSeq N).take (lenT N)) := by
    intro j hj
    rcases hv.2.2 j hj with ⟨-, h4⟩ | ⟨-, h4⟩
    · exact h4
    · obtain ⟨x, hx, hxv⟩ := exploSeq_isUXS.2.2 N w.G w.H w.compat hc (by simpa using hn.le) v
        (agentPosition e t j)
      have hx' : x ≤ lenT N := hx
      rcases Nat.lt_or_ge x (lenT N) with h5 | h5
      · exact absurd hxv.symm (h4 x h5)
      · obtain rfl : x = lenT N := by omega
        exact hxv.symm
  have hκ : thr f p ≤ cnt e t (RetraceWalk.follow w.G v ((exploSeq N).take (lenT N)))
      (InGroup (redLen N + lenT N)) := by
    rcases (hact i hi).2.2 with ⟨h4, -⟩ | ⟨h4, -⟩ | ⟨-, h4⟩
    · exact h4
    · exact h4
    · omega
  have key : ∀ j ∉ F, status e (t + 1) j = 2 ∧ j ∈ e.sched (t + 1) ∧
      agentPosition e (t + 1) j = agentPosition e t j := by
    intro j hj
    obtain ⟨h4, -, h5⟩ := hact j hj
    refine ⟨?_, R.wake.1.mono (Nat.le_succ t) h4, ?_⟩ <;>
    rcases h5 with ⟨-, -, h5, h6⟩ | ⟨-, h5, -⟩ | ⟨h5, -⟩
    · rw [h5, hg]
    · exact absurd (hat j hj) h5
    · exact absurd hκ h5
    · rw [h6, hg]; rfl
    · exact absurd (hat j hj) h5
    · exact absurd hκ h5
  intro j hj
  obtain ⟨h4, h5, h6⟩ := key j hj
  exact ⟨h4, h5, by rw [h6, h1, hat j hj, hat i hi]⟩

/-! ### D. The right hypothesis (Lemma 3.7) -/
/-- a phase whose hypothesis is true for the good agents; it depends on the instance only -/
theorem exists_good_phase (w : GraphAgentInstance) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) : ∃ p ≥ 1, ∃ v, (∀ l, l ∈ keys p ↔ ∃ i : Fin w.team, i.val < w.goodCount ∧
      w.labels i = l) ∧ ∀ i : Fin w.team, i.val < w.goodCount → steps p (w.labels i) ≤ lenT w.n ∧
        RetraceWalk.follow w.G (w.start i) ((exploSeq w.n).take (steps p (w.labels i))) = v := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  have h1 : ∀ i : Fin w.team, ∃ j ≤ (exploSeq w.n).length,
      RetraceWalk.follow w.G (w.start i) ((exploSeq w.n).take j) = v := fun i =>
    exploSeq_isUXS.2.2 w.n w.G w.H w.compat hc (by simp) (w.start i) v
  choose b hb1 hb2 using h1
  let I : List (Fin w.team) := (List.finRange w.team).filter fun i => decide (i.val < w.goodCount)
  have hI : ∀ i, i ∈ I ↔ i.val < w.goodCount := fun i => by simp [I]
  let L : List (ℕ × ℕ) := I.map fun i => (w.labels i, b i)
  have hL : config (Encodable.encode L + 1) = L := Denumerable.ofNat_encode L
  refine ⟨Encodable.encode L + 1, Nat.le_add_left _ _, v, fun l => ?_, fun i hi => ?_⟩
  · unfold keys
    rw [hL]
    simp only [L, List.map_map, List.mem_toFinset, List.mem_map, Function.comp, hI]
  · have h2 : steps (Encodable.encode L + 1) (w.labels i) = b i := by
      unfold steps
      rw [hL, lookup_map w.labels b hinj i I ((hI i).2 hi)]
      rfl
    rw [h2]
    exact ⟨hb1 i, hb2 i⟩

/-- Lemma 3.7, with the age that bounds the register -/
theorem some_stop (w : GraphAgentInstance) (hinj : Function.Injective w.labels)
    (hc : w.H.Connected) (hg : f + 1 ≤ w.goodCount) : ∃ K, ∀ (k : ℕ)
      (h : ((groupProgram init (dec f w.n) stop).runAlgorithm k).program.agents = w.team)
      (e : GroupRun init (dec f w.n) stop k w) F, ByzRun False f h e F →
      ∃ t, ∃ i ∉ F, status e t i = 2 ∧ ∀ j ∉ F, age e t j ≤ K := by
  classical
  obtain ⟨p, hp, v, hkeys, hsteps⟩ := exists_good_phase w hinj hc
  have hQ := phaseLen_eq w.n
  have hA := actLen_eq w.n
  have hR := redLen_eq w.n
  have hT := lenT_pos w.n
  refine ⟨p * phaseLen w.n + phaseLen w.n + lenT w.n, fun k h e F R => ?_⟩
  by_contra hno
  have hno' : ∀ t, (∀ j ∉ F, age e t j ≤ p * phaseLen w.n + phaseLen w.n + lenT w.n) →
      Running e F t := fun t ha i hi h2 => hno ⟨t, i, hi, h2, ha⟩
  have hpQ : phaseLen w.n ≤ p * phaseLen w.n := Nat.le_mul_of_pos_left _ hp
  -- the good team
  let G : Agent init (dec f w.n) stop k → Prop := fun i => i.val < w.goodCount
  have hGF : ∀ i, G i → i ∉ F := fun i hi hiF =>
    R.good i hiF (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  have hGk : ∀ i, G i → lab h i ∈ keys p := fun i hi => (hkeys _).2 ⟨Fin.cast h i, hi, rfl⟩
  have hcard : ∀ t u (P : Option ℕ × St → Prop) [DecidablePred P],
      (∀ i, G i → agentPosition e t i = u ∧ P (shown e t i)) → thr f p ≤ cnt e t u P := by
    intro t u P _ hall
    have h1 : w.goodCount ≤ cnt e t u P := by
      rw [cnt_eq]
      have h2 : (Finset.univ : Finset (Fin w.goodCount)).card = w.goodCount := Finset.card_fin _
      rw [← h2]
      refine Finset.card_le_card_of_injOn (fun x => Fin.cast h.symm
        (Fin.castLE w.hgoodCount x)) (fun x _ => ?_) (fun x _ y _ hxy => ?_)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hall _ x.isLt⟩
      · have := congrArg Fin.val hxy
        exact Fin.ext this
    have h2 : (keys p).card ≤ w.goodCount := by
      have h3 : keys p ⊆ (Finset.univ : Finset (Fin w.goodCount)).image
          fun x => w.labels (Fin.castLE w.hgoodCount x) := fun l hl => by
        obtain ⟨i, hi, rfl⟩ := (hkeys l).1 hl
        exact Finset.mem_image.2 ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card h3).trans (Finset.card_image_le.trans (Finset.card_fin _).le)
    exact (max_le h2 hg).trans h1
  -- the first wake-up of one good agent
  obtain ⟨r1, i0, hi0, hr1⟩ := R.wake.2.2
  have hG0 : G i0 := (Finset.mem_filter.1 hi0).2
  have hF0 := hGF i0 hG0
  obtain ⟨r, -, hr, hr0⟩ := first_wake hr1
  have hage0 : ∀ t, age e t i0 = t - r := age_eq_sub R.wake.1 hr hr0
  have hrun : ∀ t, t ≤ r + p * phaseLen w.n + phaseLen w.n → Running e F t := by
    intro t
    induction t with
    | zero => intro _ i _ h2; have := (at_zero R i).2.1; omega
    | succ t ih =>
      intro hle
      have h1 := ih (by omega)
      refine hno' _ fun j hj => ?_
      have h2 := clock_gap R hc rfl hj hF0 h1
      rw [clock_eq_age R hj (h1 j hj), clock_eq_age R hF0 (h1 i0 hF0), hage0] at h2
      have h3 := age_succ (e := e) t j
      by_cases hs : j ∈ e.sched t
      · rw [h3.1 hs]; omega
      · rw [h3.2 hs]; omega
  have hck0 : ∀ t, t ≤ r + p * phaseLen w.n + phaseLen w.n → clock e t i0 = t - r := fun t ht => by
    rw [clock_eq_age R hF0 (hrun t ht i0 hF0), hage0]
  -- the round in which all good agents can be orange
  have hex : ∃ t, ∀ j, G j → p * phaseLen w.n + 2 * lenT w.n ≤ clock e t j :=
    ⟨r + p * phaseLen w.n + 3 * lenT w.n, fun j hj => by
      have h1 := clock_gap R hc rfl hF0 (hGF j hj) (hrun (r + p * phaseLen w.n + 3 * lenT w.n)
        (by omega))
      rw [hck0 _ (by omega)] at h1; omega⟩
  obtain ⟨t1, ht1, hmin⟩ : ∃ t1, (∀ j, G j → p * phaseLen w.n + 2 * lenT w.n ≤ clock e t1 j) ∧
      ∀ s < t1, ¬ ∀ j, G j → p * phaseLen w.n + 2 * lenT w.n ≤ clock e s j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have ht1le : t1 ≤ r + p * phaseLen w.n + 3 * lenT w.n := by
    by_contra hlt
    refine hmin (r + p * phaseLen w.n + 3 * lenT w.n) (by omega) fun j hj => ?_
    have h1 := clock_gap R hc rfl hF0 (hGF j hj) (hrun (r + p * phaseLen w.n + 3 * lenT w.n)
      (by omega))
    rw [hck0 _ (by omega)] at h1; omega
  have ht1up : ∀ j ∉ F, clock e t1 j ≤ p * phaseLen w.n + 3 * lenT w.n := by
    cases t1 with
    | zero => have := ht1 i0 hG0; have := (at_zero R i0).1; omega
    | succ s =>
      have h1 := hmin s (Nat.lt_succ_self s)
      push Not at h1
      obtain ⟨j1, hj1, h2⟩ := h1
      intro j hj
      have h3 := clock_gap R hc rfl hj (hGF j1 hj1) (hrun (s + 1) (by omega))
      have h4 : clock e (s + 1) j1 ≤ clock e s j1 + 1 := by
        have h5 := hrun s (by omega) j1 (hGF j1 hj1)
        by_cases hs : j1 ∈ e.sched s
        · exact (step_clock R (hGF j1 hj1) hs h5).le
        · unfold clock; rw [(step_sleep R (hGF j1 hj1) hs).1]; omega
      omega
  -- builders before the first formation
  have hb : ∀ t ≤ t1, (∀ s < t, ∀ j, G j → clock e s j / phaseLen w.n = p → status e s j = 1 →
      ¬ thr f p ≤ cnt e s (agentPosition e s j) (Ready w.n)) → ∀ j, G j → ∀ x ≤ 3 * lenT w.n,
      clock e t j = p * phaseLen w.n + x → status e t j = 1 ∧ agentPosition e t j =
        RetraceWalk.follow w.G (w.start (Fin.cast h j))
          ((exploSeq w.n).take (min x (steps p (lab h j)))) := by
    intro t
    induction t with
    | zero => intro _ _ j _ x _ hx; have := (at_zero R j).1; omega
    | succ t ih =>
      intro hle hnf j hj x hx3 hx
      have hjF := hGF j hj
      have hrt := hrun (t + 1) (by omega) j hjF
      cases x with
      | zero =>
        obtain ⟨h1, h2⟩ := home_at_phase_start R hjF hrt (p := p) (by omega)
        refine ⟨?_, ?_⟩
        · rw [h2]; exact ite_eq_left (hGk j hj)
        · rw [h1, (R.start_facts j).1, Nat.zero_min, List.take_zero]; rfl
      | succ x =>
        have hs := awake_of_succ R hjF (t := t) (Or.inl (by omega))
        have h2 := hrun t (by omega) j hjF
        have h3 := step_clock R hjF hs h2
        have hx' : clock e t j = p * phaseLen w.n + x := by omega
        obtain ⟨h4, h5⟩ := ih (by omega) (fun s hs => hnf s (by omega)) j hj x (by omega) hx'
        obtain ⟨h6, h7⟩ := div_mod_of hx' (by omega)
        have h8 := hnf t (Nat.lt_succ_self t) j hj h6 h4
        obtain ⟨-, s2, s3, -⟩ := step_act R hjF hs h2 (by omega)
        have h9 : out h e t j = if x < lenT w.n ∧ x < steps p (lab h j) then (1, some x)
            else (1, none) := by
          unfold out
          rw [h6, h7, h4, rule_one]
          refine (ite_eq_right h8).trans ?_
          rw [ite_eq_left (show x < 3 * lenT w.n by omega)]
        rw [h9] at s2 s3
        have hst := (hsteps (Fin.cast h j) hj).1
        by_cases h10 : x < lenT w.n ∧ x < steps p (lab h j)
        · rw [ite_eq_left h10] at s2 s3
          refine ⟨s2, ?_⟩
          have h11 : x < (exploSeq w.n).length := h10.1
          rw [s3, h5, Nat.min_eq_left h10.2.le, Nat.min_eq_left h10.2, goTo,
            List.take_succ_eq_append_getElem h11, RetraceWalk.follow_append,
            List.getD_eq_getElem _ _ h11]
        · rw [ite_eq_right h10] at s2 s3
          have h12 : steps p (lab h j) ≤ x := by
            have hst' : steps p (lab h j) ≤ lenT w.n := hst
            omega
          refine ⟨s2, ?_⟩
          rw [s3, goTo, h5, Nat.min_eq_right h12, Nat.min_eq_right (by omega)]
  -- a formation takes place
  have hform : ∃ t, t ≤ t1 ∧ ∃ j, G j ∧ clock e t j / phaseLen w.n = p ∧ status e t j = 1 ∧
      thr f p ≤ cnt e t (agentPosition e t j) (Ready w.n) := by
    by_contra hnf
    have h1 := hb t1 le_rfl fun s hs j hj h2 h3 h4 => hnf ⟨s, hs.le, j, hj, h2, h3, h4⟩
    have h2 : ∀ j, G j → agentPosition e t1 j = v ∧ Ready w.n (shown e t1 j) ∧
        clock e t1 j / phaseLen w.n = p ∧ status e t1 j = 1 := by
      intro j hj
      have h3 := ht1 j hj
      have h4 := ht1up j (hGF j hj)
      have h5 : clock e t1 j = p * phaseLen w.n + (clock e t1 j - p * phaseLen w.n) := by omega
      obtain ⟨h6, h7⟩ := h1 j hj _ (by omega) h5
      obtain ⟨h8, h9⟩ := div_mod_of h5 (by omega)
      have hst : steps p (lab h j) ≤ lenT w.n := (hsteps _ hj).1
      rw [Nat.min_eq_right (by omega)] at h7
      refine ⟨h7.trans (hsteps _ hj).2, ⟨h6, ?_, ?_⟩, h8, h6⟩
      · show 2 * lenT w.n ≤ clock e t1 j % phaseLen w.n
        omega
      · show clock e t1 j % phaseLen w.n ≤ 3 * lenT w.n
        omega
    refine hnf ⟨t1, le_rfl, i0, hG0, (h2 i0 hG0).2.2.1, (h2 i0 hG0).2.2.2, ?_⟩
    rw [(h2 i0 hG0).1]
    exact hcard _ _ _ fun j hj => ⟨(h2 j hj).1, (h2 j hj).2.1⟩
  obtain ⟨a, ⟨hat1, j0, hj0, hph0, hst0, hct0⟩, hamin⟩ : ∃ a, (a ≤ t1 ∧ ∃ j, G j ∧
      clock e a j / phaseLen w.n = p ∧ status e a j = 1 ∧
      thr f p ≤ cnt e a (agentPosition e a j) (Ready w.n)) ∧ ∀ s < a, ¬ (s ≤ t1 ∧ ∃ j, G j ∧
      clock e s j / phaseLen w.n = p ∧ status e s j = 1 ∧
      thr f p ≤ cnt e s (agentPosition e s j) (Ready w.n)) :=
    ⟨Nat.find hform, Nat.find_spec hform, fun s hs => Nat.find_min hform hs⟩
  obtain ⟨m, hm, -, hrd⟩ := witness R (thr_pos f _) _ hct0
  have hwin : ∀ t, a ≤ t → t - a ≤ 4 * lenT w.n + 5 → ∀ j ∉ F, j ∈ e.sched t ∧
      status e t j ≠ 2 ∧ clock e t j / phaseLen w.n = p ∧
      lenT w.n + (t - a) ≤ clock e t j % phaseLen w.n ∧
      clock e t j % phaseLen w.n ≤ 4 * lenT w.n + (t - a) := by
    intro t hat hta j hj
    have hrt := hrun t (by omega)
    have h1 := window_phase R hc rfl hm hat hrt hrd hta hj
    have h2 := window_phase R hc rfl hm le_rfl (hrun a (by omega)) hrd (by omega) (hGF j0 hj0)
    refine ⟨R.wake.1.mono hat ((window R hc rfl hm hat hrt hrd).2 j hj).1, hrt j hj, ?_, h1.2⟩
    rw [h1.1, ← h2.1, hph0]
  have hba : ∀ j, G j → status e a j = 1 ∧ agentPosition e a j = v := by
    intro j hj
    obtain ⟨h1, h2, h3, h4, -⟩ := hwin a le_rfl (by omega) j (hGF j hj)
    obtain ⟨-, c2, -⟩ := div_mod_cases (clock e a j) (Q := phaseLen w.n) (by omega)
    rw [h3] at c2
    have h5 := ht1up j (hGF j hj)
    have h6 := clock_run R (hGF j hj) hat1 (hrun t1 (by omega) j (hGF j hj)) h1
    obtain ⟨h7, h8⟩ := hb a hat1 (fun s hs j hj h2 h3 h4 =>
      hamin s hs ⟨by omega, j, hj, h2, h3, h4⟩) j hj _ (by omega) c2
    have hst : steps p (lab h j) ≤ lenT w.n := (hsteps _ hj).1
    rw [Nat.min_eq_right (by omega)] at h8
    exact ⟨h7, h8.trans (hsteps _ hj).2⟩
  rw [(hba j0 hj0).2] at hct0
  -- the good agents stay one group
  have hgrp : ∀ c ≤ redLen w.n + lenT w.n, ∃ u, ∀ j, G j →
      status e (a + 1 + c) j = c + 3 ∧ agentPosition e (a + 1 + c) j = u := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨v, fun j hj => ?_⟩
      obtain ⟨h1, h2, h3, -, h4⟩ := hwin a le_rfl (by omega) j (hGF j hj)
      obtain ⟨-, s2, s3, -⟩ := step_act R (hGF j hj) h1 h2 (by omega)
      have h5 : out h e a j = (3, none) := by
        unfold out
        rw [h3, (hba j hj).1, (hba j hj).2, rule_one]
        exact ite_eq_left hct0
      rw [h5] at s2 s3
      exact ⟨s2, s3.trans (hba j hj).2⟩
    | succ c ih =>
      intro hcle
      obtain ⟨u, hu⟩ := ih (by omega)
      refine ⟨goTo w w.n u (if c < redLen w.n then none else some (c - redLen w.n)), fun j hj => ?_⟩
      obtain ⟨h1, h2, h3, -, h4⟩ := hwin (a + 1 + c) (by omega) (by omega) j (hGF j hj)
      obtain ⟨-, s2, s3, -⟩ := step_act R (hGF j hj) h1 h2 (by omega)
      have h5 : out h e (a + 1 + c) j =
          (c + 4, if c < redLen w.n then none else some (c - redLen w.n)) := by
        unfold out
        rw [h3, (hu j hj).1, (hu j hj).2, rule_group, ← groupAct_lt (by omega)]
        exact ite_eq_left (hcard _ _ _ fun l hl => ⟨(hu l hl).2, (hu l hl).1⟩)
      rw [h5] at s2 s3
      rw [(hu j hj).2] at s3
      exact ⟨s2, s3⟩
  obtain ⟨u, hu⟩ := hgrp _ le_rfl
  obtain ⟨h1, h2, h3, -, h4⟩ := hwin (a + 1 + (redLen w.n + lenT w.n)) (by omega) (by omega) i0 hF0
  obtain ⟨-, s2, -⟩ := step_act R hF0 h1 h2 (by omega)
  have h5 : out h e (a + 1 + (redLen w.n + lenT w.n)) i0 = (2, none) := by
    unfold out
    rw [h3, (hu i0 hG0).1, (hu i0 hG0).2, rule_group, ← groupAct_ge (N := w.n) le_rfl]
    exact ite_eq_left (hcard _ _ _ fun l hl => ⟨(hu l hl).2, (hu l hl).1⟩)
  rw [h5] at s2
  exact hrun _ (by omega) i0 hF0 s2

/-! ### E. Assembly -/
/-- one decision has finitely many next states, whatever the Byzantine agents show -/
theorem dec_capped : Capped (dec f N) False w := by
  intro j d arr s
  let B := s.2.1 + redLen N + lenT N + 5
  refine Set.Finite.subset (s := {s} ∪ ((fun q : ℕ × ℕ => ((s.1 + 1, q.1, q.2 :: s.2.2) : St)) ''
      (Set.Iic B ×ˢ Set.Iic w.D)) ∪ {((s.1 + 1, if (s.1 + 1) % phaseLen N = 0 then
        startStatus (s.1 / phaseLen N + 1) (w.labels j) else 0, s.2.2.tail) : St)})
    (((Set.finite_singleton _).union (((Set.finite_Iic _).prod (Set.finite_Iic _)).image _)).union
      (Set.finite_singleton _)) ?_
  rintro _ ⟨o, -, rfl⟩
  dsimp only
  by_cases h2 : s.2.1 = 2
  · rw [dec_stopped _ _ _ _ _ _ h2]
    exact Or.inl (Or.inl rfl)
  · by_cases hτ : s.1 % phaseLen N < actLen N
    · rw [dec_act _ _ _ _ _ _ h2 hτ _ rfl]
      exact Or.inl (Or.inr ⟨(_, _), ⟨rule_le, pushOf_le _ _ _⟩, rfl⟩)
    · rw [dec_back _ _ _ _ _ _ h2 hτ]
      exact Or.inr rfl

/-- the common stop of all nonfaulty agents -/
theorem common_stop (hinj : Function.Injective w.labels) (hc : w.H.Connected)
    (hg : f + 1 ≤ w.goodCount) : ∃ K, ∀ (k : ℕ)
      (h : ((groupProgram init (dec f w.n) stop).runAlgorithm k).program.agents = w.team)
      (e : GroupRun init (dec f w.n) stop k w) F, ByzRun False f h e F →
      ∃ S v, (∀ i ∉ F, status e S i = 2 ∧ i ∈ e.sched S ∧ agentPosition e S i = v ∧ age e S i ≤ K) ∧
        ∀ t < S, Running e F t := by
  classical
  obtain ⟨K, hK⟩ := some_stop (f := f) w hinj hc hg
  refine ⟨K, fun k h e F R => ?_⟩
  obtain ⟨t, i, hi, hs, ha⟩ := hK k h e F R
  have hex : ∃ t, ∃ i ∉ F, status e t i = 2 := ⟨t, i, hi, hs⟩
  obtain ⟨i0, hi0, hs0⟩ := Nat.find_spec hex
  have hmin : ∀ s < Nat.find hex, Running e F s := fun s hs j hj h2 =>
    Nat.find_min hex hs ⟨j, hj, h2⟩
  have hle : Nat.find hex ≤ t := Nat.find_min' hex ⟨i, hi, hs⟩
  obtain ⟨S, hS⟩ : ∃ S, Nat.find hex = S + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0] at hs0
    have := (R.start_facts i0).2
    rw [status, this] at hs0
    exact (show ¬ (0 : ℕ) = 2 by decide) hs0
  rw [hS] at hs0 hmin hle
  have key := stop_together R hinj hc rfl (hmin S (Nat.lt_succ_self S)) hi0 hs0
  refine ⟨S + 1, _, fun j hj => ⟨(key j hj).1, (key j hj).2.1, (key j hj).2.2, ?_⟩, hmin⟩
  refine le_trans ?_ (ha j hj)
  unfold age
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))

/-- **[Bouchard2016Byzantine], Theorem 3.3 (p. 5)**, simultaneous stop. PROVED by
the simplified algorithm. -/
theorem bouchard33_strict : bouchard33Strict := by
  intro f hf
  let alg : (FsKW.model f).Algo :=
    ⟨fun N => ⟨groupProgram init (dec f N) stop, groupProgram_admissible _ _ _ rfl⟩, fun _ => rfl⟩
  refine ⟨alg, coversEvery_FsKW f (f + 1) (Nat.succ_pos f) alg, ?_⟩
  rintro ⟨w, N⟩ ⟨-, hag, hok⟩ ⟨hg, ht, hN⟩
  obtain rfl : N = w.n := hN
  have hinj : Function.Injective w.labels := hok.2.1
  have hc : w.H.Connected := hok.2.2.2.2.2.2.1 trivial
  obtain ⟨K, hK⟩ := common_stop (f := f) (w := w) hinj hc hg
  have hstop : SimultaneousStop parts_strongK (axes_strongK f)
      ((groupProgram init (dec f w.n) stop).runAlgorithm w.team) w := by
    intro h e h1 h2 h3
    obtain ⟨F, R⟩ := (strong_iff f h).1 ⟨h1, h2, h3⟩
    obtain ⟨S, v, hS, hr⟩ := hK _ h e F R
    have hgF : ∀ i ∈ goodTeamOf (p := ((groupProgram init (dec f w.n) stop).runAlgorithm
        w.team).program) (w := w), i ∉ F := fun i hi hiF => R.good i hiF hi
    refine ⟨S, ⟨v, fun t ht i hi => ?_⟩, fun i hi => ⟨(hS i (hgF i hi)).2.1, ?_⟩, fun t ht i hi _ => ?_⟩
    · rw [(stopped_stays R (hgF i hi) ht (hS i (hgF i hi)).1).2]
      exact (hS i (hgF i hi)).2.2.1
    · exact decide_eq_true (hS i (hgF i hi)).1
    · exact decide_eq_false (hr t ht i (hgF i hi))
  have hreg : parts_strongK.RegBoundedOnW (axes_strongK f) w
      ((groupProgram init (dec f w.n) stop).runAlgorithm w.team).program := by
    refine regBounded_strong init (dec f w.n) stop w f w.team K dec_capped ?_
    intro h e F R i hi t
    obtain ⟨S, v, hS, hr⟩ := hK _ h e F R
    obtain ⟨h1, -, -, h4⟩ := hS i hi
    rcases le_total t S with hle | hle
    · refine ⟨t, le_rfl, le_trans ?_ h4, rfl⟩
      classical
      unfold age
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))
    · exact ⟨S, hle, h4, (stopped_stays R hi hle h1).1⟩
  refine ⟨⟨?_, ⟨(fun h => by cases h), hreg⟩, (fun h => by cases h), (fun h => by cases h),
    fun h e h1 h2 h3 => ?_⟩, simultaneousStopWithin_top.2 hstop⟩
  · exact hag.symm ▸ rfl
  · obtain ⟨S, ⟨v, hv⟩, hd, _⟩ := hstop h e h1 h2 h3
    exact ⟨S, v, hv, fun i hi => (hd i hi).2⟩

/-- [Bouchard2016Byzantine], Theorem 3.3 (p. 5), gathering. PROVED. -/
theorem bouchard33_holds : bouchard33 := bouchard33_of_strict bouchard33_strict
/-- [Dieudonne2014Mischief], Theorem 4.5 (p. 1:24), simultaneous stop. PROVED. -/
theorem dieudonne45_strict : dieudonne45Strict := dieudonne45Strict_of_bouchard33Strict bouchard33_strict
/-- [Dieudonne2014Mischief], Theorem 4.5 (p. 1:24), gathering. PROVED. -/
theorem dieudonne45_holds : dieudonne45 := dieudonne45_of_strict dieudonne45_strict
end
end MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongKnown
