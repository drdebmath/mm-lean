module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
public import MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
public import MobilityMatters.Formalization.Previews.GatheringGraphs.FaultBudget
public import MobilityMatters.Variants.GatheringGraphs.WeakByzantine
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions

@[expose] public section

/-!
# [Dieudonne2014Mischief], Theorem 3.11 over the fault-budget families

Hub task #7122. **The theorem holds with the simultaneous first stop** (`strictQuestionOn_FwUW`): for every
`f ≥ 1`, with `n` unknown, no program makes exactly `f + 1` good agents gather and stop together against at
most `f` weakly Byzantine agents. The matching upper bound for `f + 2` is `dieudonne310Strict`.

**The first form of the statement is false.** It was `GoodQuestionOn FwU (fun f => f + 1)`, the obligation
`Previews.gathering_graphs.obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model`. This file proves
its negation (parts A to G): at `f = 1` one program gathers two good agents against one weakly Byzantine
agent on every admitted instance, with `n` unknown.

**The paper is not contradicted.** [Dieudonne2014Mischief] asks (Sect. 1.2, p. 1:3) that the good agents
declare termination in the same round *and stop*. The goal of the families,
`TerminatingGathersWithDetection`, asks for a round from which the good agents stay on one node and in
which all of them declare; it does not ask that this is the first declaration (deviation V1 of
`FaultBudgetRows.lean`). So a program that declares in every round meets the declaration for free, and what
is left is to be together from some round on. The proof of Theorem 3.11 (p. 1:16) uses the missing part: in
its second network agent 1 declares in the round of the first network, when the other good agents are
far away. Under the goal of the families these agents may go on exploring and find agent 1 later.

**The program** (`prog`, `f = 1`). The state is a clock, a blacklist and the company of the last round.
1. An agent that sees a label that is not blacklisted stays, and its clock stops.
2. A label of the company that is no longer at the node is blacklisted.
3. An agent without company follows the schedule `plan` of its clock: in phase `p` the agents of one label
   play the exploration sequence for one size, and all others wait, with a pause of `p` rounds before.
   Every pair (label, size) has infinitely many phases.
4. It declares in every round.

**Why it gathers.** Two good agents that meet never part and never blacklist each other (`Duo.fair`,
`Duo.frozen`). The Byzantine agent cannot change its label, so it holds a good agent during one interval
only (`hold_once`). If it holds one for ever, the other explores and finds it. If it holds neither from some
round on, the two clocks differ by a constant, and a phase with a longer pause lets one explore while
the other waits (`finds`). The meeting time is bounded over all moves of the third agent by compactness
(`meet_bounded`), so the register is bounded, as the model asks.

**The proof of the restated theorem** (parts H to K, after pp. 1:16-1:17). All agents are awake from round `0`.
1. Run `E` (`confE`): `f + 1` good agents with the labels `0 .. f` in one cluster of `G_{k,4}`. Let `T` be the
   round of their common stop, and `τ = T + 1` (so that `T = 0` is covered; the paper uses `t` itself).
2. Run `E'` (`confF`) on `G_{k,4τ+2}`: agent 1 (label `0`) is in the cluster `C₀`, the other `f` good agents are in
   `C_{2τ+1}`. The `f` Byzantine agents start in `C₀` with the labels `1 .. f` of `E`. Each shows the light that
   its original shows in `E`, and it walks so that it is with agent 1 exactly when its original is (`nodeP`).
3. Up to round `τ` agent 1 meets no other good agent (`far_apart`), so it sees the same in both runs
   (`view_same`, `same_le`): labels, lights, number of agents, degree `3k - 1 = D` and arrival ports agree.
4. So it declares for the first time in round `T` of `E'`, where the other good agents are elsewhere
   (`not_both_stop`).

The networks `net`, their local facts and the parameters `paperCfg` are those of
`Variants/GatheringGraphs/WeakByzantine.lean`; the induction is redone on the engine's runs, whose views and
lights differ from that model's.

| source | Lean name | status, with every hypothesis |
| --- | --- | --- |
| [Dieudonne2014Mischief] Thm 3.11, p. 1:16, as `GoodQuestionOn FwU (f + 1)` | `not_goodQuestionOn_FwU`, `not_obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model` | the statement is REFUTED (PROVED negation, no hypothesis); the paper's theorem is not |
| the claim that it denies, at `f = 1` | `claim_one` | PROVED; no hypothesis |
| the program solves an instance | `solves` | PROVED; admitted instance, `goodCount = 2`, `team ≤ 3` |
| the tight row over `FwU`, `FwK` (Thms 3.11, 3.10, 3.6) | `not_obligation_optimal_team_weak_byzantine_at_model` | the statement is REFUTED, through its lower half |
| Thm 3.11 in the paper's own model | `theorem3_11` of `Variants/GatheringGraphs/WeakByzantine.lean` | PROVED there; it asks for the first common stop |
| Thm 3.11 over the families with the simultaneous stop, as `StrictQuestionOn FwUW stopFwUW (f + 1)` | `strictQuestionOn_FwUW` | PROVED; no hypothesis (every `f ≥ 1`; the restated goal of #7122) |
| the same against strongly Byzantine agents, `StrictQuestionOn FsUW stopFsUW (f + 1)` | `strictQuestionOn_FsUW` (through `strictQuestionOn_FsUW_of_FwUW`) | PROVED; no hypothesis |
| the strongly Byzantine corollary, `GoodQuestionOn FsU (f + 1)` | none | NOT FORMALISED; it was to follow from the refuted statement, and its truth is not settled here (`prog` relies on true labels) |
| `GoodQuestionOn FwUW (f + 1)` (dormant agents) | none | NOT FORMALISED; `optimal_team_weak_byzantine_W_lower` has a false hypothesis |
| the plain statement over `FwU` at budgets `f ≥ 2` | none | NOT FORMALISED; the refutation needs `f = 1` only |
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakLower

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
open MobilityMatters.Survey.Rendezvous

/-! ## A. The program -/

/-- The state of an agent: its clock, the labels it has blacklisted, and its company (the labels it
stayed for in the round before). -/
abbrev St : Type := ℕ × Finset (Option ℕ) × Finset (Option ℕ)

/-- The state before the first round. -/
def init : St := (0, ∅, ∅)

/-- **The schedule.** Phase `p` is the clock interval `[2^p, 2^(p+1))`. Its number codes a label `a` and
a size `N`; in it the agents labelled `a` play `exploSeq N` after a pause of `p` rounds and all
other agents wait. -/
noncomputable def plan (l c : ℕ) : Option ℕ :=
  if 2 ^ Nat.log 2 c + Nat.log 2 c ≤ c ∧ (Nat.unpair (Nat.log 2 c)).1 = l then
    (exploSeq (Nat.unpair (Nat.unpair (Nat.log 2 c)).2).1)[c - (2 ^ Nat.log 2 c + Nat.log 2 c)]?
  else none

/-- The action of a scheduled port, or waiting. -/
def planAct (D d : ℕ) : Option ℕ → AgentAct (Fin D)
  | none => .stay
  | some p => portAct D d p

/-- The blacklist after a look: a label of the company that is no longer at the node is added. -/
def bad (O : Finset (Option ℕ)) (s : St) : Finset (Option ℕ) := s.2.1 ∪ (s.2.2 \ O)

/-- The labels at the node that are not blacklisted. -/
def comp (O : Finset (Option ℕ)) (s : St) : Finset (Option ℕ) := O \ bad O s

/-- The next state: the clock runs only when there is no company. -/
def next (O : Finset (Option ℕ)) (s : St) : St :=
  (if (comp O s).Nonempty then s.1 else s.1 + 1, bad O s, comp O s)

theorem next_clock_le (O : Finset (Option ℕ)) (s : St) : (next O s).1 ≤ s.1 + 1 := by
  unfold next
  dsimp only
  split_ifs
  · exact Nat.le_succ _
  · exact le_rfl

/-- The action: stay with company, otherwise follow the schedule. -/
noncomputable def act (l D d : ℕ) (O : Finset (Option ℕ)) (s : St) : AgentAct (Fin D) :=
  if (comp O s).Nonempty then .stay else planAct D d (plan l s.1)

/-- **The rule of the program.** It reads only the labels of the co-located agents. -/
noncomputable def rule : GroupRule St := fun l D d _ o s =>
  (next (o.map Prod.fst).toFinset s, act l D d (o.map Prod.fst).toFinset s)

theorem rule_eq (l D d : ℕ) (arr : Fin D → Fin D) (o : Multiset (Option ℕ × St)) (s : St) :
    rule l D d arr o s =
      (next (o.map Prod.fst).toFinset s, act l D d (o.map Prod.fst).toFinset s) := rfl

/-- **The program**: it declares in every round. -/
noncomputable def prog : GraphUniformProgram := groupProgram init rule fun _ => true

/-! ## B. The schedule -/

/-- For every label, size, margin `δ` and bound `T` there is a clock value from which the label
explores while every other label waits, with the margin `δ` before and after. -/
theorem plan_window (l N δ T : ℕ) : ∃ c₀, T ≤ c₀ ∧
    (∀ r (hr : r < (exploSeq N).length), plan l (c₀ + r) = some (exploSeq N)[r]) ∧
    ∀ l', l' ≠ l → ∀ c, c₀ ≤ c + δ → c ≤ c₀ + (exploSeq N).length + δ → plan l' c = none := by
  set L := (exploSeq N).length with hL
  set k := δ + L + T + 5 with hk
  set p := Nat.pair l (Nat.pair N k) with hp
  have hkp : k ≤ p := (Nat.right_le_pair N k).trans (Nat.right_le_pair l _)
  have h3 : ∀ q, 4 ≤ q → 3 * q ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ]; omega
  have hpp := h3 p (by omega)
  have hlog : ∀ c, 2 ^ p ≤ c → c < 2 ^ p + 2 ^ p → Nat.log 2 c = p := fun c h1 h2 =>
    Nat.log_eq_of_pow_le_of_lt_pow h1 (by rw [pow_succ]; omega)
  refine ⟨2 ^ p + p, by omega, fun r hr => ?_, fun l' hl c h1 h2 => ?_⟩
  · unfold plan
    rw [hlog _ (by omega) (by omega), ite_eq_left ⟨by omega, by rw [hp, Nat.unpair_pair]⟩]
    have : 2 ^ p + p + r - (2 ^ p + p) = r := by omega
    rw [this, hp, Nat.unpair_pair]
    simp only [Nat.unpair_pair]
    exact List.getElem?_eq_getElem hr
  · unfold plan
    rw [hlog _ (by omega) (by omega), ite_eq_right]
    rintro ⟨-, h⟩
    rw [hp, Nat.unpair_pair] at h
    exact hl h.symm

/-! ## C. One agent that meets only the third agent -/

section pure
variable {n D : ℕ} (G : PortGraph (Fin n) D)

/-- One round of an agent labelled `l` that sees the labels `O`. -/
noncomputable def move (l : ℕ) (O : Finset (Option ℕ)) (x : Fin n × St) : Fin n × St :=
  (RetraceWalk.actMove G x.1 (act l D (G.degree x.1) O x.2), next O x.2)

variable {G}

theorem move_held {l : ℕ} {O : Finset (Option ℕ)} {x : Fin n × St} (h : (comp O x.2).Nonempty) :
    (move G l O x).1 = x.1 ∧ (move G l O x).2.1 = x.2.1 := by
  unfold move act next
  rw [ite_eq_left h]
  exact ⟨rfl, ite_eq_left h⟩

theorem move_free {l : ℕ} {O : Finset (Option ℕ)} {x : Fin n × St} (h : ¬ (comp O x.2).Nonempty) :
    (move G l O x).1 = RetraceWalk.actMove G x.1 (planAct D (G.degree x.1) (plan l x.2.1)) ∧
      (move G l O x).2.1 = x.2.1 + 1 := by
  unfold move act next
  rw [ite_eq_right h]
  exact ⟨rfl, ite_eq_right h⟩

/-- An agent `x` that meets nobody but the agents of `Z`, which are all at the node `y t`. -/
def Lone (G : PortGraph (Fin n) D) (l : ℕ) (Z : Finset (Option ℕ)) (y : ℕ → Fin n)
    (x : ℕ → Fin n × St) : Prop :=
  ∀ t, x (t + 1) = move G l (if y t = (x t).1 then Z else ∅) (x t)

/-- The agent has company in round `t`. -/
def Held (Z : Finset (Option ℕ)) (y : ℕ → Fin n) (x : ℕ → Fin n × St) (t : ℕ) : Prop :=
  (comp (if y t = (x t).1 then Z else ∅) (x t).2).Nonempty

variable {l : ℕ} {Z : Finset (Option ℕ)} {y : ℕ → Fin n} {x : ℕ → Fin n × St}

theorem Held.at (h : Held Z y x t) : y t = (x t).1 := by
  by_contra hn
  unfold Held at h
  rw [ite_eq_right hn] at h
  simp [comp] at h

/-- **The third agent holds an agent only once**: from some round on the agent has company for ever, or
never again. -/
theorem hold_once (H : Lone G l Z y x) :
    ∃ T, (∀ t ≥ T, Held Z y x t) ∨ ∀ t ≥ T, ¬ Held Z y x t := by
  have hB : ∀ t, (x (t + 1)).2.2.1 = bad (if y t = (x t).1 then Z else ∅) (x t).2 := fun t => by
    rw [H t]; rfl
  have hP : ∀ t, (x (t + 1)).2.2.2 = comp (if y t = (x t).1 then Z else ∅) (x t).2 := fun t => by
    rw [H t]; rfl
  by_cases hZ : ∃ T, Z ⊆ (x T).2.2.1
  · obtain ⟨T, hT⟩ := hZ
    have hall : ∀ t ≥ T, Z ⊆ (x t).2.2.1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hT
      | succ t _ ih => rw [hB]; exact ih.trans Finset.subset_union_left
    refine ⟨T, Or.inr fun t ht ⟨a, ha⟩ => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
    split_ifs at h1 with hy
    · exact h2 (Finset.mem_union_left _ (hall t ht h1))
    · simp at h1
  · by_cases hh : ∃ T, Held Z y x T
    · obtain ⟨T, hT⟩ := hh
      refine ⟨T, Or.inl fun t ht => ?_⟩
      induction t, ht using Nat.le_induction with
      | base => exact hT
      | succ t _ ih =>
        have hat := ih.at
        have hB1 := hB t
        have hP1 := hP t
        rw [ite_eq_left hat] at hB1 hP1
        have hne : (comp Z (x t).2).Nonempty := by
          unfold Held at ih; rwa [ite_eq_left hat] at ih
        by_cases hy : y (t + 1) = (x (t + 1)).1
        · unfold Held
          rw [ite_eq_left hy]
          obtain ⟨a, ha⟩ := hne
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
          refine ⟨a, Finset.mem_sdiff.2 ⟨h1, fun h3 => ?_⟩⟩
          rcases Finset.mem_union.1 h3 with h4 | h4
          · rw [hB1] at h4; exact h2 h4
          · exact (Finset.mem_sdiff.1 h4).2 h1
        · exfalso
          refine hZ ⟨t + 1 + 1, fun a ha => ?_⟩
          rw [hB, ite_eq_right hy]
          by_cases h2 : a ∈ bad Z (x t).2
          · exact Finset.mem_union_left _ (by rw [hB1]; exact h2)
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, by simp⟩)
            rw [hP1]; exact Finset.mem_sdiff.2 ⟨ha, h2⟩
    · exact ⟨0, Or.inr fun t _ h => hh ⟨t, h⟩⟩

theorem Lone.held (H : Lone G l Z y x) {t : ℕ} (h : Held Z y x t) : (x (t + 1)).1 = (x t).1 := by
  rw [H t]; exact (move_held h).1

theorem Lone.free (H : Lone G l Z y x) {t : ℕ} (h : ¬ Held Z y x t) :
    (x (t + 1)).1 = RetraceWalk.actMove G (x t).1 (planAct D (G.degree (x t).1) (plan l (x t).2.1)) ∧
      (x (t + 1)).2.1 = (x t).2.1 + 1 := by
  rw [H t]; exact move_free h

theorem Lone.clock (H : Lone G l Z y x) {T : ℕ} (h : ∀ t ≥ T, ¬ Held Z y x t) (m : ℕ) :
    (x (T + m)).2.1 = (x T).2.1 + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, (H.free (h _ (by omega))).2, ih]; rfl

/-- **An agent that is free from some round on finds an agent of another label** that is held for ever
or free for ever from that round on. -/
theorem finds {H' : SimpleGraph (Fin n)}
    (hcomp : ∀ v w, H'.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H'.Connected) {l' : ℕ} (hl : l' ≠ l) {z : ℕ → Fin n × St}
    (Hx : Lone G l Z y x) (Hz : Lone G l' Z y z) {T : ℕ} (hx : ∀ t ≥ T, ¬ Held Z y x t)
    (hz : (∀ t ≥ T, Held Z y z t) ∨ ∀ t ≥ T, ¬ Held Z y z t) : ∃ t, (x t).1 = (z t).1 := by
  obtain ⟨c₀, hc, hw, ho⟩ := plan_window l n ((x T).2.1 + (z T).2.1) ((x T).2.1)
  set L := (exploSeq n).length with hL
  set s := T + (c₀ - (x T).2.1) with hs
  have hclk : ∀ r, (x (s + r)).2.1 = c₀ + r := fun r => by
    rw [hs, Nat.add_assoc, Hx.clock hx]; omega
  have hstay : ∀ r ≤ L, (z (s + r)).1 = (z s).1 := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [← ih (by omega), ← Nat.add_assoc]
      rcases hz with hz | hz
      · exact Hz.held (hz _ (by omega))
      · rw [(Hz.free (hz _ (by omega))).1]
        have : (z (s + r)).2.1 = (z T).2.1 + (c₀ - (x T).2.1 + r) := by
          rw [hs, Nat.add_assoc, Hz.clock hz]
        rw [this, ho l' hl _ (by omega) (by omega)]
        rfl
  have hwalk : ∀ r ≤ L, (x (s + r)).1 = RetraceWalk.follow G (x s).1 ((exploSeq n).take r) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [← Nat.add_assoc, (Hx.free (hx _ (by omega))).1, hclk, hw r hr]
      show RetraceWalk.actMove G _ (portAct D _ _) = _
      rw [actMove_portAct, ih (by omega), List.take_succ_eq_append_getElem hr,
        RetraceWalk.follow_append]
  obtain ⟨r, hr, hv⟩ := exploSeq_isUXS.2.2 n G H' hcomp hconn (by simp) (x s).1 (z s).1
  exact ⟨s + r, by rw [hwalk r hr, hstay r hr, hv]⟩

/-! ## D. Two agents that follow the program, and a third one -/

/-- What an agent at `p` sees: the label `lq` if the other agent is there, `Z` if the third one is. -/
def obs (p q y : Fin n) (lq : ℕ) (Z : Finset (Option ℕ)) : Finset (Option ℕ) :=
  (if q = p then {some lq} else ∅) ∪ (if y = p then Z else ∅)

/-- **Two agents `a`, `b` follow the program**; the third agent, with labels `Z`, is at `y t` in round `t`
(it may jump). -/
structure Duo (G : PortGraph (Fin n) D) (la lb : ℕ) (Z : Finset (Option ℕ)) (y : ℕ → Fin n)
    (a b : ℕ → Fin n × St) : Prop where
  a0 : (a 0).2 = init
  b0 : (b 0).2 = init
  ha : ∀ t, a (t + 1) = move G la (obs (a t).1 (b t).1 (y t) lb Z) (a t)
  hb : ∀ t, b (t + 1) = move G lb (obs (b t).1 (a t).1 (y t) la Z) (b t)

variable {la lb : ℕ} {a b : ℕ → Fin n × St}

theorem Duo.symm (R : Duo G la lb Z y a b) : Duo G lb la Z y b a := ⟨R.b0, R.a0, R.hb, R.ha⟩

theorem mem_obs {p q y : Fin n} (hb : some lb ∉ Z) : some lb ∈ obs p q y lb Z ↔ q = p := by
  unfold obs
  by_cases h1 : q = p <;> by_cases h2 : y = p <;> simp [h1, h2, hb]

/-- the label of the other agent is not blacklisted, and it is in the company only if it is present -/
def Fair (lb : ℕ) (a b : ℕ → Fin n × St) (t : ℕ) : Prop :=
  some lb ∉ (a t).2.2.1 ∧ (some lb ∈ (a t).2.2.2 → (b t).1 = (a t).1)

theorem Fair.notMem_bad (hb : some lb ∉ Z) {t : ℕ} (F : Fair lb a b t) :
    some lb ∉ bad (obs (a t).1 (b t).1 (y t) lb Z) (a t).2 := by
  intro h
  rcases Finset.mem_union.1 h with h | h
  · exact F.1 h
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
    exact h2 ((mem_obs hb).2 (F.2 h1))

/-- An agent that is with the other one stays, and its clock stops. -/
theorem Duo.stays (R : Duo G la lb Z y a b) (hb : some lb ∉ Z) {t : ℕ} (F : Fair lb a b t)
    (h : (b t).1 = (a t).1) : (a (t + 1)).1 = (a t).1 ∧ (a (t + 1)).2.1 = (a t).2.1 := by
  rw [R.ha t]
  exact move_held ⟨some lb, Finset.mem_sdiff.2 ⟨(mem_obs hb).2 h, F.notMem_bad hb⟩⟩

theorem Duo.fair (R : Duo G la lb Z y a b) (ha : some la ∉ Z) (hb : some lb ∉ Z) (t : ℕ) :
    Fair lb a b t ∧ Fair la b a t := by
  induction t with
  | zero =>
    unfold Fair
    rw [R.a0, R.b0]
    simp [init]
  | succ t ih =>
    obtain ⟨F1, F2⟩ := ih
    have key : (b t).1 = (a t).1 → (b (t + 1)).1 = (a (t + 1)).1 := fun h => by
      rw [(R.stays hb F1 h).1, (R.symm.stays ha F2 h.symm).1, h]
    refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
    · rw [R.ha t]; exact F1.notMem_bad hb
    · rw [R.ha t] at h
      exact key ((mem_obs hb).1 (Finset.mem_sdiff.1 h).1)
    · rw [R.hb t]; exact F2.notMem_bad ha
    · rw [R.hb t] at h
      exact (key ((mem_obs ha).1 (Finset.mem_sdiff.1 h).1).symm).symm

/-- **Two agents that met stay for ever**, and their clocks stop. -/
theorem Duo.frozen (R : Duo G la lb Z y a b) (ha : some la ∉ Z) (hb : some lb ∉ Z) {T : ℕ}
    (h : (a T).1 = (b T).1) : ∀ t ≥ T, (a t).1 = (a T).1 ∧ (b t).1 = (a T).1 ∧
      (a t).2.1 = (a T).2.1 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨rfl, h.symm, rfl⟩
  | succ t _ ih =>
    obtain ⟨F1, F2⟩ := R.fair ha hb t
    have hs : (b t).1 = (a t).1 := ih.2.1.trans ih.1.symm
    exact ⟨(R.stays hb F1 hs).1.trans ih.1, (R.symm.stays ha F2 hs.symm).1.trans ih.2.1,
      (R.stays hb F1 hs).2.trans ih.2.2⟩

/-- **The two agents meet**, whatever the third agent does. -/
theorem Duo.meet (R : Duo G la lb Z y a b) {H' : SimpleGraph (Fin n)}
    (hcomp : ∀ v w, H'.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H'.Connected) (hl : la ≠ lb) : ∃ t, (a t).1 = (b t).1 := by
  by_contra hne
  push Not at hne
  have Ha : Lone G la Z y a := fun t => by
    rw [R.ha t]; unfold obs; rw [ite_eq_right (hne t).symm, Finset.empty_union]
  have Hb : Lone G lb Z y b := fun t => by
    rw [R.hb t]; unfold obs; rw [ite_eq_right (hne t), Finset.empty_union]
  obtain ⟨T1, h1⟩ := hold_once Ha
  obtain ⟨T2, h2⟩ := hold_once Hb
  have h1' : (∀ t ≥ max T1 T2, Held Z y a t) ∨ ∀ t ≥ max T1 T2, ¬ Held Z y a t :=
    h1.imp (fun h t ht => h t ((le_max_left _ _).trans ht)) fun h t ht => h t ((le_max_left _ _).trans ht)
  have h2' : (∀ t ≥ max T1 T2, Held Z y b t) ∨ ∀ t ≥ max T1 T2, ¬ Held Z y b t :=
    h2.imp (fun h t ht => h t ((le_max_right _ _).trans ht)) fun h t ht => h t ((le_max_right _ _).trans ht)
  rcases h1' with h3 | h3
  · rcases h2' with h4 | h4
    · exact hne _ ((h3 _ le_rfl).at.symm.trans (h4 _ le_rfl).at)
    · obtain ⟨t, ht⟩ := finds hcomp hconn hl Hb Ha h4 (Or.inl h3)
      exact hne t ht.symm
  · obtain ⟨t, ht⟩ := finds hcomp hconn hl.symm Ha Hb h3 h2'
    exact hne t ht

/-! ## E. The meeting time is bounded over all moves of the third agent -/

variable (G) in
/-- The run of the two agents, computed from the moves `y` of the third one. -/
noncomputable def pair (la lb : ℕ) (Z : Finset (Option ℕ)) (u v : Fin n) (y : ℕ → Fin n) :
    ℕ → (Fin n × St) × (Fin n × St)
  | 0 => ((u, init), (v, init))
  | t + 1 =>
    (move G la (obs (pair la lb Z u v y t).1.1 (pair la lb Z u v y t).2.1 (y t) lb Z)
        (pair la lb Z u v y t).1,
      move G lb (obs (pair la lb Z u v y t).2.1 (pair la lb Z u v y t).1.1 (y t) la Z)
        (pair la lb Z u v y t).2)

theorem pair_duo (la lb : ℕ) (Z : Finset (Option ℕ)) (u v : Fin n) (y : ℕ → Fin n) :
    Duo G la lb Z y (fun t => (pair G la lb Z u v y t).1) fun t => (pair G la lb Z u v y t).2 :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Compactness**: a run whose rounds depend on one move in `Fin n` each, and that reaches `P` for every
move sequence, reaches it within a number of rounds that is the same for all move sequences. -/
theorem exists_uniform_round {X : Type} (r : (ℕ → Fin n) → ℕ → X) (x₀ : X) (f : Fin n → X → X)
    (h0 : ∀ y, r y 0 = x₀) (hs : ∀ y t, r y (t + 1) = f (y t) (r y t)) (P : X → Prop)
    (hP : ∀ y, ∃ t, P (r y t)) : ∃ K, ∀ y, ∃ t ≤ K, P (r y t) := by
  let _ : TopologicalSpace X := ⊥
  have _ : DiscreteTopology X := ⟨rfl⟩
  have hc : ∀ t, Continuous fun y => r y t := by
    intro t
    induction t with
    | zero => simp only [h0]; exact continuous_const
    | succ t ih =>
      simp only [hs]
      have h1 : Continuous fun q : Fin n × X => f q.1 q.2 := continuous_of_discreteTopology
      exact h1.comp ((continuous_apply t).prodMk ih)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun t => {y : ℕ → Fin n | P (r y t)})
    (fun t => (isOpen_discrete {q : X | P q}).preimage (hc t))
    (fun y _ => Set.mem_iUnion.2 (hP y))
  refine ⟨s.sup id, fun y => ?_⟩
  obtain ⟨t, ht, hy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ y))
  exact ⟨t, Finset.le_sup (f := id) ht, hy⟩

/-- **One bound on the meeting time** for all move sequences of the third agent. -/
theorem meet_bounded {H' : SimpleGraph (Fin n)}
    (hcomp : ∀ v w, H'.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H'.Connected) (hl : la ≠ lb) (Z : Finset (Option ℕ)) (u v : Fin n) :
    ∃ K, ∀ y, ∃ t ≤ K, (pair G la lb Z u v y t).1.1 = (pair G la lb Z u v y t).2.1 := by
  exact exists_uniform_round (pair G la lb Z u v) _
    (fun m q => (move G la (obs q.1.1 q.2.1 m lb Z) q.1, move G lb (obs q.2.1 q.1.1 m la Z) q.2))
    (fun _ => rfl) (fun _ _ => rfl) (fun q => q.1.1 = q.2.1)
    fun y => (pair_duo la lb Z u v y).meet hcomp hconn hl

/-- The states with a clock of at most `K` and labels in `L`. -/
def small (K : ℕ) (L : Finset (Option ℕ)) : Set St := {s | s.1 ≤ K ∧ s.2.1 ⊆ L ∧ s.2.2 ⊆ L}

theorem small_finite (K : ℕ) (L : Finset (Option ℕ)) : (small K L).Finite :=
  ((Set.finite_Iic K).prod (L.powerset.finite_toSet.prod L.powerset.finite_toSet)).subset
    fun _ hs => ⟨hs.1, Finset.mem_coe.2 (Finset.mem_powerset.2 hs.2.1),
      Finset.mem_coe.2 (Finset.mem_powerset.2 hs.2.2)⟩

theorem Duo.mem_small (R : Duo G la lb Z y a b) (ha : some la ∉ Z) (hb : some lb ∉ Z) {K T : ℕ}
    (hT : T ≤ K) (h : (a T).1 = (b T).1) (t : ℕ) : (a t).2 ∈ small K (insert (some lb) Z) := by
  have hO : ∀ t, obs (a t).1 (b t).1 (y t) lb Z ⊆ insert (some lb) Z := fun t => by
    unfold obs
    split_ifs <;> intro c hc <;> simp at hc ⊢ <;> tauto
  have hc : ∀ t, (a t).2.1 ≤ t := by
    intro t
    induction t with
    | zero => rw [R.a0]; exact le_rfl
    | succ t ih =>
      rw [R.ha t]
      exact (next_clock_le _ _).trans (Nat.succ_le_succ ih)
  refine ⟨?_, ?_⟩
  · rcases le_total t T with h1 | h1
    · exact (hc t).trans (h1.trans hT)
    · rw [(R.frozen ha hb h t h1).2.2]; exact (hc T).trans hT
  · induction t with
    | zero => rw [R.a0]; simp [init]
    | succ t ih =>
      rw [R.ha t]
      exact ⟨Finset.union_subset ih.1 (Finset.sdiff_subset.trans ih.2),
        Finset.sdiff_subset.trans (hO t)⟩

end pure

/-! ## F. The engine runs the pair -/

section engine
variable {w : GraphAgentInstance}

/-- The agents of a run on `w`. -/
abbrev Ag (w : GraphAgentInstance) : Type := Agent init rule (fun _ => true) w.team

/-- A synchronous run is a wake run. -/
theorem wake_of_sync {e : GroupRun init rule (fun _ => true) w.team w}
    (h : ∀ t, e.sched t = Set.univ) (hg : ∃ i, i ∈ goodTeamOf
      (p := ((groupProgram init rule fun _ => true).runAlgorithm w.team).program) (w := w)) :
    WakeRun e := by
  obtain ⟨i, hi⟩ := hg
  exact ⟨fun t j _ => by rw [h]; trivial, fun t j l _ _ => by rw [h]; trivial, 0, i, hi,
    by rw [h]; trivial⟩

variable {h : ((groupProgram init rule fun _ => true).runAlgorithm w.team).program.agents = w.team}
  {e : GroupRun init rule (fun _ => true) w.team w} {F : Set (Ag w)}

/-- What an agent sees in the run is `obs`. -/
theorem seen_eq (R : ByzRun True 1 h e F) {i j : Ag w} (hij : i ≠ j) {Z : Finset (Option ℕ)}
    {v : Fin w.n} {t : ℕ}
    (hZ : ∀ l, l ∈ Z ↔ ∃ a, a ≠ i ∧ a ≠ j ∧ some (w.labels (Fin.cast h a)) = l)
    (hv : ∀ a, a ≠ i → a ≠ j → v = agentPosition e t a) :
    ((others e t i).map Prod.fst).toFinset =
      obs (agentPosition e t i) (agentPosition e t j) v (w.labels (Fin.cast h j)) Z := by
  classical
  ext l
  have h1 : l ∈ ((others e t i).map Prod.fst).toFinset ↔
      ∃ a, (a ≠ i ∧ agentPosition e t a = agentPosition e t i) ∧
        some (w.labels (Fin.cast h a)) = l := by
    unfold others
    rw [Multiset.mem_toFinset, Multiset.map_map, Multiset.mem_map]
    refine exists_congr fun a => and_congr ?_ ?_
    · rw [Finset.mem_val, Finset.mem_filter]; simp
    · rw [← R.labels trivial t a]; rfl
  rw [h1]
  unfold obs
  rw [Finset.mem_union]
  constructor
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    by_cases haj : a = j
    · subst haj; left; rw [ite_eq_left hp]; exact Finset.mem_singleton_self _
    · right; rw [ite_eq_left ((hv a ha haj).trans hp)]; exact (hZ _).2 ⟨a, ha, haj, rfl⟩
  · rintro (hl | hl)
    · split_ifs at hl with hp
      · exact ⟨j, ⟨hij.symm, hp⟩, (Finset.mem_singleton.1 hl).symm⟩
      · simp at hl
    · split_ifs at hl with hp
      · obtain ⟨a, ha, haj, hal⟩ := (hZ l).1 hl
        exact ⟨a, ⟨ha, (hv a ha haj).symm.trans hp⟩, hal⟩
      · simp at hl

/-- The node and the state of an agent. -/
noncomputable def cfg (e : GroupRun init rule (fun _ => true) w.team w) (i : Ag w) (t : ℕ) :
    Fin w.n × St := (agentPosition e t i, (shown e t i).2)

/-- One round of an agent that follows the program is `move`. -/
theorem cfg_succ (R : ByzRun True 1 h e F) (hs : ∀ t, e.sched t = Set.univ) {i j : Ag w}
    (hij : i ≠ j) {Z : Finset (Option ℕ)} {v : Fin w.n} {t : ℕ}
    (hZ : ∀ l, l ∈ Z ↔ ∃ a, a ≠ i ∧ a ≠ j ∧ some (w.labels (Fin.cast h a)) = l)
    (hv : ∀ a, a ≠ i → a ≠ j → v = agentPosition e t a) (hf : e.FollowsStep t i) :
    cfg e i (t + 1) = move w.G (w.labels (Fin.cast h i))
      (obs (cfg e i t).1 (cfg e j t).1 v (w.labels (Fin.cast h j)) Z) (cfg e i t) := by
  obtain ⟨h1, h2⟩ := step_awake hf (by rw [hs]; trivial)
  have hd : decision e t i = (next (obs (agentPosition e t i) (agentPosition e t j) v
      (w.labels (Fin.cast h j)) Z) (shown e t i).2, act (w.labels (Fin.cast h i)) w.D
      (w.G.degree (agentPosition e t i)) (obs (agentPosition e t i) (agentPosition e t j) v
      (w.labels (Fin.cast h j)) Z) (shown e t i).2) := by
    unfold decision
    rw [R.labels trivial t i]
    rw [rule_eq, seen_eq R hij hZ hv]
    rfl
  unfold cfg
  rw [h1, h2, hd]
  rfl

/-- The labels of the agents other than `i` and `j`. -/
noncomputable def rest (h : ((groupProgram init rule fun _ => true).runAlgorithm
    w.team).program.agents = w.team) (i j : Ag w) : Finset (Option ℕ) := by
  classical
  exact (Finset.univ.filter fun a : Ag w => a ≠ i ∧ a ≠ j).image fun a => some (w.labels (Fin.cast h a))

theorem mem_rest (i j : Ag w) (l : Option ℕ) :
    l ∈ rest h i j ↔ ∃ a, a ≠ i ∧ a ≠ j ∧ some (w.labels (Fin.cast h a)) = l := by
  classical
  unfold rest
  simp [and_assoc]

theorem notMem_rest (hinj : Function.Injective w.labels) (i j : Ag w) :
    some (w.labels (Fin.cast h i)) ∉ rest h i j ∧ some (w.labels (Fin.cast h j)) ∉ rest h i j := by
  constructor <;> intro hm <;> obtain ⟨a, h1, h2, h3⟩ := (mem_rest i j _).1 hm
  · exact h1 (Fin.cast_injective h (hinj (Option.some.inj h3)))
  · exact h2 (Fin.cast_injective h (hinj (Option.some.inj h3)))

/-- The node of the third agent (of `i` if there is none). -/
noncomputable def third (e : GroupRun init rule (fun _ => true) w.team w) (i j : Ag w) (t : ℕ) :
    Fin w.n := by
  classical
  exact if hx : ∃ a, a ≠ i ∧ a ≠ j then agentPosition e t hx.choose else agentPosition e t i

theorem third_eq (h : ((groupProgram init rule fun _ => true).runAlgorithm
    w.team).program.agents = w.team) (h3 : w.team ≤ 3) {i j : Ag w} (hij : i ≠ j) (t : ℕ) (a : Ag w)
    (hi : a ≠ i) (hj : a ≠ j) : third e i j t = agentPosition e t a := by
  classical
  have hx : ∃ a, a ≠ i ∧ a ≠ j := ⟨a, hi, hj⟩
  unfold third
  rw [dite_eq_left hx]
  congr 1
  obtain ⟨h1, h2⟩ := hx.choose_spec
  have b1 := hx.choose.isLt
  have b2 := a.isLt
  have b3 := i.isLt
  have b4 := j.isLt
  rw [Fin.ne_iff_vne] at h1 h2 hi hj hij
  apply Fin.ext
  omega

/-- **The run of two agents that follow so far is the run `pair`** for the moves of the third. -/
theorem cfg_eq_pair (R : ByzRun True 1 h e F) (hs : ∀ t, e.sched t = Set.univ) (h3 : w.team ≤ 3)
    {i j : Ag w} (hij : i ≠ j) (T : ℕ) (hi : ∀ t < T, e.FollowsStep t i)
    (hj : ∀ t < T, e.FollowsStep t j) : ∀ t ≤ T,
    pair w.G (w.labels (Fin.cast h i)) (w.labels (Fin.cast h j)) (rest h i j)
      (w.start (Fin.cast h i)) (w.start (Fin.cast h j)) (third e i j) t = (cfg e i t, cfg e j t) := by
  intro t
  induction t with
  | zero =>
    intro _
    have h1 := R.start_facts i
    have h2 := R.start_facts j
    unfold cfg
    rw [h1.1, h1.2, h2.1, h2.2]
    rfl
  | succ t ih =>
    intro ht
    have hv := third_eq (e := e) h h3 hij t
    rw [cfg_succ R hs hij (mem_rest i j) hv (hi t ht),
      cfg_succ R hs hij.symm (v := third e i j t) (Z := rest h i j)
        (fun l => (mem_rest i j l).trans (exists_congr fun a => by tauto))
        (fun a h1 h2 => hv a h2 h1) (hj t ht), pair, ih (by omega)]

end engine

/-! ## G. The model -/

/-- **The program solves every admitted instance with two good agents and at most one other agent.** -/
theorem solves (alg : (FwU.model 1).Algo) (halg : alg.1 = prog) (w : GraphAgentInstance)
    (hok : parts_weakU.instanceOk (axes_weakU 1) w) (hg : w.goodCount = 2) (h3 : w.team ≤ 3) :
    (FwU.model 1).Solves alg w := by
  obtain ⟨u, hu⟩ := alg
  obtain rfl : u = prog := halg
  have hinj : Function.Injective w.labels := hok.2.1
  have hconn : w.H.Connected := hok.2.2.2.2.2.2.1 trivial
  have h2 : 2 ≤ w.team := hg ▸ w.hgoodCount
  have hag : ((groupProgram init rule fun _ => true).runAlgorithm w.team).program.agents = w.team :=
    Nat.max_eq_right w.hteam
  let g : Fin 2 → Ag w := fun a => ⟨a.val, by rw [hag]; omega⟩
  have hgood : ∀ a, g a ∈ goodTeamOf
      (p := ((groupProgram init rule fun _ => true).runAlgorithm w.team).program) (w := w) :=
    fun a => Finset.mem_filter.2 ⟨Finset.mem_univ _, by show a.val < _; rw [hg]; exact a.isLt⟩
  have hbyz : ∀ (e : GroupRun init rule (fun _ => true) w.team w), (∀ t, e.sched t = Set.univ) →
      e.conf 0 = parts_weakU.initialConf w _ hag → parts_weakU.execOk (axes_weakU 1) w hag e →
      ∃ F, ByzRun True 1 hag e F := fun e h1 h4 h5 =>
    (weak_iff 1 hag).1 ⟨wake_of_sync h1 ⟨_, hgood 0⟩, h4, h5⟩
  have hbd : ∀ q : Ag w × Ag w, ∃ A : Set St, A.Finite ∧ (q.1 ≠ q.2 →
      ∀ (e : GroupRun init rule (fun _ => true) w.team w) F, ByzRun True 1 hag e F →
        (∀ t, e.sched t = Set.univ) → ∀ t, (∀ s < t, e.FollowsStep s q.1) →
        (∀ s < t, e.FollowsStep s q.2) → (shown e t q.1).2 ∈ A) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨∅, Set.finite_empty, fun hn => absurd hij hn⟩
    have hl : w.labels (Fin.cast hag i) ≠ w.labels (Fin.cast hag j) := fun hh =>
      hij (Fin.cast_injective hag (hinj hh))
    obtain ⟨K, hK⟩ := meet_bounded w.compat hconn hl (rest hag i j) (w.start (Fin.cast hag i))
      (w.start (Fin.cast hag j))
    refine ⟨_, small_finite K (insert (some (w.labels (Fin.cast hag j))) (rest hag i j)),
      fun _ e F R hs t hi hj => ?_⟩
    obtain ⟨T, hT, hm⟩ := hK (third e i j)
    have := (pair_duo (G := w.G) _ _ (rest hag i j) (w.start (Fin.cast hag i))
      (w.start (Fin.cast hag j)) (third e i j)).mem_small (notMem_rest hinj i j).1
        (notMem_rest hinj i j).2 hT hm t
    simp only [cfg_eq_pair R hs h3 hij t hi hj t le_rfl] at this
    exact this
  refine ⟨hag, ⟨fun hn => (Assumptions.Model.Communication.Local.isNone_iff.1 hn).elim, ?_⟩,
    (fun h => by cases h), (fun h => by cases h), fun h e h1 h4 h5 => ?_⟩
  · choose A hA hmem using hbd
    refine (((Set.finite_iUnion hA).image fun s =>
      Nat.size (@Encodable.encode St Denumerable.toEncodable s)).subset ?_).bddAbove
    rintro _ ⟨r, ⟨h, e, t, i, h1, h4, h5, hf, -, rfl⟩, rfl⟩
    obtain ⟨F, R⟩ := hbyz e h1 h4 h5
    obtain ⟨a, ha⟩ : ∃ a, i ≠ g a := by
      by_cases h0 : i = g 0
      · exact ⟨1, fun h6 => by
          have := congrArg Fin.val (h0.symm.trans h6)
          exact absurd this (by show (0 : ℕ) ≠ 1; omega)⟩
      · exact ⟨0, h0⟩
    refine ⟨(shown e t i).2, Set.mem_iUnion.2 ⟨(i, g a), hmem _ ha e F R h1 t hf fun s _ =>
      R.follows s _ fun hF => R.good _ hF (hgood a)⟩, ?_⟩
    show Nat.size (@Encodable.encode St Denumerable.toEncodable (Denumerable.ofNat St _)) = _
    exact congrArg Nat.size (Denumerable.encode_ofNat _)
  · obtain ⟨F, R⟩ := hbyz e h1 h4 h5
    have hij : g 0 ≠ g 1 := fun h6 =>
      absurd (congrArg Fin.val h6) (by show (0 : ℕ) ≠ 1; omega)
    have hl : w.labels (Fin.cast hag (g 0)) ≠ w.labels (Fin.cast hag (g 1)) := fun hh =>
      hij (Fin.cast_injective hag (hinj hh))
    have hf : ∀ a t, e.FollowsStep t (g a) := fun a t =>
      R.follows t _ fun hF => R.good _ hF (hgood a)
    have D := pair_duo (G := w.G) (w.labels (Fin.cast hag (g 0))) (w.labels (Fin.cast hag (g 1)))
      (rest hag (g 0) (g 1)) (w.start (Fin.cast hag (g 0))) (w.start (Fin.cast hag (g 1)))
      (third e (g 0) (g 1))
    have hp : ∀ t, pair w.G _ _ _ _ _ (third e (g 0) (g 1)) t = (cfg e (g 0) t, cfg e (g 1) t) :=
      fun t => cfg_eq_pair R h1 h3 hij t (fun s _ => hf 0 s) (fun s _ => hf 1 s) t le_rfl
    simp only [hp] at D
    obtain ⟨T, hT⟩ := D.meet w.compat hconn hl
    have hfr := D.frozen (notMem_rest hinj _ _).1 (notMem_rest hinj _ _).2 hT
    refine ⟨T, (cfg e (g 0) T).1, fun t ht i hi => ?_, fun i _ => rfl⟩
    have hi2 : i.val < 2 := hg ▸ (Finset.mem_filter.1 hi).2
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h0
    · obtain rfl : i = g 0 := Fin.ext h0
      exact (hfr t ht).1
    · obtain rfl : i = g 1 := Fin.ext h0
      exact (hfr t ht).2.1

/-- **Two good agents gather against one weakly Byzantine agent with `n` unknown**, in the plain goal
of the model: the claim that the lower bound denies, at `f = 1`. -/
theorem claim_one : ClaimTOn (FwU.model 1) (FwU.ExactClass 1 2) .finite .finite .finite .finite := by
  let alg : (FwU.model 1).Algo := ⟨prog, groupProgram_admissible _ _ _ rfl⟩
  refine ⟨alg, 0, ⟨ringDisp 2 (by norm_num), (Covers_finite _ _ _ _).2
    ⟨(Nat.max_eq_right (by norm_num : 1 ≤ 2)).symm, ringDisp_ok_weak 1 2 (by norm_num)⟩,
    rfl, Nat.le_add_right _ _, trivial⟩, trivial, trivial, trivial, ?_⟩
  rintro w ⟨hw, hg, ht, -⟩
  have hg' : GraphAgentInstance.goodCount w = 2 := hg
  exact solves alg rfl w ((Covers_finite _ _ _ _).1 hw).2 hg' (by
    have : GraphAgentInstance.team w ≤ GraphAgentInstance.goodCount w + 1 := ht
    omega)

/-- **The lower bound is false over the families as stated.** -/
theorem not_goodQuestionOn_FwU : ¬ GoodQuestionOn FwU (fun f => f + 1) :=
  fun h => h 1 le_rfl claim_one

/-- **The reviewed obligation E1 is false at the model.** -/
theorem not_obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model :
    ¬ Previews.gathering_graphs.obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model :=
  not_goodQuestionOn_FwU

/-- **The preview of the tight weakly Byzantine row is false at the model**: its lower half is. -/
theorem not_obligation_optimal_team_weak_byzantine_at_model :
    ¬ Previews.gathering_graphs.obligation_optimal_team_weak_byzantine_at_model :=
  fun h => not_goodQuestionOn_FwU h.1.1

/-! ## The restated lower bound, with the simultaneous stop -/

/-- **An impossibility with the simultaneous stop**: for every `f ≥ 1` no algorithm that admits an
instance with exactly `k f` good and at most `f` other agents both meets the goal and has the property
`S` (the good agents declare for the first time in one common round and stop, no time bound) on every
such instance. It denies the body of `FaultBudgetRows.StrictClaimOn`, on the exact class. -/
def StrictQuestionOn (F : FaultFamily)
    (S : ∀ f, (F.model f).Algo → (F.model f).World → ℕ∞ → Prop) (k : ℕ → ℕ) : Prop :=
  ∀ f, 1 ≤ f → ¬ ∃ alg : (F.model f).Algo,
    (∃ w, (F.model f).admits alg w ∧ F.ExactClass f (k f) w) ∧
      ∀ w, (F.model f).admits alg w → F.ExactClass f (k f) w →
        (F.model f).Solves alg w ∧ S f alg w ⊤

/-- An impossibility against weakly Byzantine agents holds against strongly Byzantine ones. -/
theorem strictQuestionOn_FsUW_of_FwUW {k : ℕ → ℕ}
    (h : StrictQuestionOn FwUW FaultBudgetRows.stopFwUW k) :
    StrictQuestionOn FsUW FaultBudgetRows.stopFsUW k := by
  rintro f hf ⟨alg, ⟨w, hw, hc⟩, hs⟩
  refine h f hf ⟨alg, ⟨w, (FaultBudgetRows.admits_weak_iff_strong f alg w).2 hw, hc⟩,
    fun w hw hc => ?_⟩
  obtain ⟨h1, h2⟩ := hs w ((FaultBudgetRows.admits_weak_iff_strong f alg w).1 hw) hc
  exact ⟨FaultBudgetRows.solves_weak_of_strong f alg w h1, fun h e hw h0 hok =>
    h2 h e hw h0 (FaultBudgetRows.execOk_strong_of_weak f h e hok)⟩

/-! ## H. One synchronous round of any program, on plain data -/

section round
variable (u : GraphUniformProgram)

/-- The configurations of `K` agents of the program on `n` nodes: node, light and state. -/
abbrev Conf (n D K : ℕ) : Type := Fin K → (Fin n × u.Mem D) × Fin u.states

variable {u} {n D K : ℕ}

open Classical in
/-- What an agent sees: the lights of the co-located agents and their number, on blank boards. -/
noncomputable def viewOf (G : PortGraph (Fin n) D) (c : Conf u n D K) (i : Fin K) :
    GraphUniformView (u.Mem D) (Fin D) ℕ ℕ where
  entry := (c i).1.2.mem.entry
  degree := G.degree (c i).1.1
  arrival := fun p => if p.val < G.degree (c i).1.1 then G.rev (c i).1.1 p else p
  own := (c i).1.2
  others := (Finset.univ.filter fun a => a ≠ i ∧ (c a).1.1 = (c i).1.1).val.map fun a => (c a).1.2
  board := 0
  extra := (Finset.univ.filter fun a => (c a).1.1 = (c i).1.1).card
  node := none

/-- What an agent computes in a round. -/
noncomputable def outOf (G : PortGraph (Fin n) D) (c : Conf u n D K) (i : Fin K) :
    Fin u.states × u.Mem D × AgentAct (Fin D) := u.compute D (c i).2 (viewOf G c i)

/-- The next node, light (with the same label) and state of an agent. -/
noncomputable def nxt (G : PortGraph (Fin n) D) (c : Conf u n D K) (i : Fin K) :
    (Fin n × u.Mem D) × Fin u.states :=
  ((RetraceWalk.actMove G (c i).1.1 (outOf G c i).2.2,
    { (outOf G c i).2.1 with label := (c i).1.2.label }), (outOf G c i).1)

/-- A filter does not depend on the way its predicate is decided. -/
theorem filter_inst {α β : Type} (s : Finset α) (P : α → Prop) (d₁ d₂ : DecidablePred P)
    (g : α → β) : (@Multiset.filter α P d₁ s.val).map g = (@Finset.filter α P d₂ s).val.map g ∧
      (@Finset.filter α P d₁ s).card = (@Finset.filter α P d₂ s).card := by
  rw [Subsingleton.elim d₁ d₂]
  exact ⟨rfl, rfl⟩

/-- The view of the engine is `viewOf`. -/
theorem look_eq_viewOf (w : GraphAgentInstance) (hv : w.labelsVisible = false) (k : ℕ)
    (c : Conf u w.n w.D (max 1 k)) (i : Fin (max 1 k)) :
    collapseView ((graphAgentSystem w (u.runAlgorithm k).program).look ⟨fun _ => 0, ()⟩
      (fun j => (c j).1) i) = viewOf w.G c i := by
  classical
  have h1 : (collapseView ((graphAgentSystem w (u.runAlgorithm k).program).look ⟨fun _ => 0, ()⟩
      (fun j => (c j).1) i)).others = (viewOf w.G c i).others := by
    have := map_filterMap_id ((graphAgentSystem w (u.runAlgorithm k).program).look
      ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i).others id (fun a => (c a).1.2)
      (fun a => a ≠ i ∧ (c a).1.1 = (c i).1.1) (fun a ha => ?_)
      (fun a ha => ⟨(c a).1.2, ?_, rfl⟩) Finset.univ.val
    · rw [Multiset.map_id] at this
      exact this.trans (filter_inst Finset.univ (fun a => a ≠ i ∧ (c a).1.1 = (c i).1.1) _ _
        fun a => (c a).1.2).1
    · by_cases h1 : a = i
      · exact ite_eq_left h1
      · exact (ite_eq_right h1).trans (ite_eq_right fun h2 => ha ⟨h1, h2⟩)
    · exact (ite_eq_right ha.1).trans (ite_eq_left ha.2)
  have h2 : (collapseView ((graphAgentSystem w (u.runAlgorithm k).program).look ⟨fun _ => 0, ()⟩
      (fun j => (c j).1) i)).node = none := by
    show (if w.labelsVisible then some (w.nodeLabel (c i).1.1) else none) = none
    rw [hv]; rfl
  have h3 : (collapseView ((graphAgentSystem w (u.runAlgorithm k).program).look ⟨fun _ => 0, ()⟩
      (fun j => (c j).1) i)).extra = (viewOf w.G c i).extra := by
    exact (filter_inst Finset.univ (fun a => (c a).1.1 = (c i).1.1) _ _ fun a => a).2
  have key : ∀ a b : GraphUniformView (u.Mem w.D) (Fin w.D) ℕ ℕ, a.entry = b.entry →
      a.degree = b.degree → a.arrival = b.arrival → a.own = b.own → a.others = b.others →
      a.board = b.board → a.extra = b.extra → a.node = b.node → a = b := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6 h7 h8
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
    subst h1 h2 h3 h4 h5 h6 h7 h8
    rfl
  exact key _ _ rfl rfl rfl rfl h1 rfl h3 h2

/-- A synchronous round of the engine is `nxt`. -/
theorem step_eq_nxt (w : GraphAgentInstance) (hv : w.labelsVisible = false) (k : ℕ)
    (c : Conf u w.n w.D (max 1 k)) (i : Fin (max 1 k)) :
    Common.step (graphAgentSystem w (u.runAlgorithm k).program)
      ((u.runAlgorithm k).program.toAlgorithm w) Set.univ ⟨fun _ => 0, ()⟩ c i = nxt w.G c i := by
  have hm : ∀ A : AgentAct (Fin w.D), (graphAgentSystem w (u.runAlgorithm k).program).move
      ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i A = RetraceWalk.actMove w.G (c i).1.1 A := by
    intro A; cases A <;> rfl
  refine (ite_eq_left (Set.mem_univ i)).trans ?_
  unfold nxt outOf
  rw [← look_eq_viewOf w hv k c i]
  exact Prod.ext (Prod.ext (hm _) rfl) rfl

/-- **Two agents see the same** in two networks with constant degree `D` and symmetric port numbers,
if the agents at their nodes correspond and show the same lights. -/
theorem viewOf_agree {n' K' : ℕ} {G : PortGraph (Fin n) D} {G' : PortGraph (Fin n') D}
    (hd : ∀ v, G.degree v = D) (hd' : ∀ v, G'.degree v = D) (hr : ∀ v p, G.rev v p = p)
    (hr' : ∀ v p, G'.rev v p = p) {c : Conf u n D K} {c' : Conf u n' D K'} (g : Fin K ↪ Fin K')
    {i : Fin K} (hl : ∀ j, (c' (g j)).1.2 = (c j).1.2)
    (hp : ∀ a, (c' a).1.1 = (c' (g i)).1.1 ↔ ∃ j, g j = a ∧ (c j).1.1 = (c i).1.1) :
    viewOf G' c' (g i) = viewOf G c i := by
  classical
  have h1 : (Finset.univ.filter fun a => (c' a).1.1 = (c' (g i)).1.1) =
      (Finset.univ.filter fun a => (c a).1.1 = (c i).1.1).map g := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hp a]
    exact exists_congr fun j => and_comm
  have h2 : (Finset.univ.filter fun a => a ≠ g i ∧ (c' a).1.1 = (c' (g i)).1.1) =
      (Finset.univ.filter fun a => a ≠ i ∧ (c a).1.1 = (c i).1.1).map g := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hp a]
    constructor
    · rintro ⟨h, j, rfl, hj⟩
      exact ⟨j, ⟨fun h3 => h (congrArg g h3), hj⟩, rfl⟩
    · rintro ⟨j, ⟨h, hj⟩, rfl⟩
      exact ⟨fun h3 => h (g.injective h3), j, rfl, hj⟩
  unfold viewOf
  simp only [hd, hd', hr, hr', hl i]
  congr 1
  · rw [h2, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => hl a
  · rw [h1, Finset.card_map]

end round

/-! ## I. The networks `G_{k,m}` as instances of the engine -/

section networks
open MobilityMatters.Variants.GatheringGraphs

/-- A port graph with its nodes renamed. -/
def renamed {V : Type} {n D : ℕ} (φ : V ≃ Fin n) (G : PortGraph V D) : PortGraph (Fin n) D where
  degree x := G.degree (φ.symm x)
  degree_le x := G.degree_le _
  nbr x p := φ (G.nbr (φ.symm x) p)
  nbr_inj x p q hp hq hpq h := G.nbr_inj _ p q hp hq hpq (φ.injective h)
  rev x p := G.rev (φ.symm x) p
  rev_valid x p hp := by simpa using G.rev_valid _ p hp
  rev_spec x p hp := by simp [G.rev_spec _ p hp]

theorem actMove_renamed {V : Type} {n D : ℕ} (φ : V ≃ Fin n) (G : PortGraph V D) (x : Fin n)
    (a : AgentAct (Fin D)) : φ.symm (RetraceWalk.actMove (renamed φ G) x a) =
      RetraceWalk.actMove G (φ.symm x) a := by
  cases a with
  | leave p =>
    unfold RetraceWalk.actMove renamed
    dsimp only
    split_ifs
    · exact φ.symm_apply_apply _
    · rfl
  | stay => rfl
  | terminate => rfl

variable (C : WeakByzantine.Cfg) {m : ℕ} (hm : 4 ≤ m) (he : m % 2 = 0)

/-- `G_{k,m}` with the ports of the paper. -/
abbrev cnet : PortGraph (Fin m × Fin C.k) (3 * C.k - 1) := WeakByzantine.net C.k m C.hk C.hke hm he

/-- The names of the nodes. -/
abbrev nam (C : WeakByzantine.Cfg) (m : ℕ) : Fin m × Fin C.k ≃ Fin (m * C.k) := finProdFinEquiv

/-- `y` is in the cluster of `x` or in the next or the previous one. -/
def Near (m x y : ℕ) : Prop := y = x ∨ y = WeakByzantine.succ m x ∨ y = WeakByzantine.pred m x

theorem cnet_nbr_ne (v : Fin m × Fin C.k) (p : Fin (3 * C.k - 1)) : (cnet C hm he).nbr v p ≠ v := by
  intro h
  have h1 : WeakByzantine.cl m v.1.val (WeakByzantine.ptype C.k p.val) = v.1.val :=
    congrArg (fun x => x.1.val) h
  have h2 : WeakByzantine.ix C.k v.2.val p.val = v.2.val := congrArg (fun x => x.2.val) h
  have hv := v.2.isLt
  have hk := C.hk
  have hke := C.hke
  by_cases hp : p.val < C.k - 1
  · unfold WeakByzantine.ix WeakByzantine.partner at h2
    rw [ite_eq_left hp] at h2
    split_ifs at h2 <;> omega
  · obtain ⟨-, h3, h4⟩ := WeakByzantine.succ_pred_ne hm v.1.isLt
    unfold WeakByzantine.cl WeakByzantine.ptype at h1
    rw [ite_eq_right hp] at h1
    split_ifs at h1 <;> first | exact h3 h1 | exact h4 h1 | omega

/-- The simple graph of `G_{k,m}`. -/
def cgraph : SimpleGraph (Fin (m * C.k)) where
  Adj x y := ∃ p, (renamed (nam C m) (cnet C hm he)).nbr x p = y
  symm := ⟨by
    rintro x y ⟨p, rfl⟩
    exact ⟨_, (renamed (nam C m) (cnet C hm he)).rev_spec x p p.isLt⟩⟩
  loopless := ⟨by
    rintro x ⟨p, h⟩
    exact cnet_nbr_ne C hm he ((nam C m).symm x) p
      ((Equiv.symm_apply_apply _ _).symm.trans (congrArg (nam C m).symm h))⟩

theorem near_adj {x y : Fin m × Fin C.k} (h : Near m x.1.val y.1.val) :
    nam C m y = nam C m x ∨ (cgraph C hm he).Adj (nam C m x) (nam C m y) := by
  obtain ⟨o, ho⟩ := WeakByzantine.step_exists C.hk C.hke hm he x y h
  cases o with
  | none => left; rw [← ho]; rfl
  | some p =>
    right
    refine ⟨p, ?_⟩
    rw [← ho]
    show nam C m ((cnet C hm he).nbr ((nam C m).symm (nam C m x)) p) = _
    rw [Equiv.symm_apply_apply]; rfl

theorem near_act (v : Fin m × Fin C.k) (a : AgentAct (Fin (3 * C.k - 1))) :
    Near m v.1.val (RetraceWalk.actMove (cnet C hm he) v a).1.val := by
  cases a with
  | leave p =>
    have : RetraceWalk.actMove (cnet C hm he) v (.leave p) = (cnet C hm he).nbr v p :=
      ite_eq_left p.isLt
    rw [this]
    exact WeakByzantine.cl_cases _ _
  | stay => exact Or.inl rfl
  | terminate => exact Or.inl rfl

theorem cgraph_connected : (cgraph C hm he).Connected := by
  have hk := C.hk
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨nam C m (⟨0, by omega⟩, ⟨0, by omega⟩), fun y => ?_⟩
  have key : ∀ i (hi : i < m) (a : Fin C.k), (cgraph C hm he).Reachable
      (nam C m (⟨0, by omega⟩, ⟨0, by omega⟩)) (nam C m (⟨i, hi⟩, a)) := by
    intro i
    induction i with
    | zero =>
      intro hi a
      rcases near_adj C hm he (x := (⟨0, by omega⟩, ⟨0, by omega⟩)) (y := (⟨0, hi⟩, a))
        (Or.inl rfl) with h | h
      · rw [h]
      · exact h.reachable
    | succ i ih =>
      intro hi a
      refine (ih (by omega) a).trans ?_
      rcases near_adj C hm he (x := (⟨i, by omega⟩, a)) (y := (⟨i + 1, hi⟩, a))
        (Or.inr (Or.inl (by unfold WeakByzantine.succ; rw [ite_eq_left hi]))) with h | h
      · rw [h]
      · exact h.reachable
  have := key ((nam C m).symm y).1.val ((nam C m).symm y).1.isLt ((nam C m).symm y).2
  rwa [show (⟨((nam C m).symm y).1.val, ((nam C m).symm y).1.isLt⟩, ((nam C m).symm y).2) =
    (nam C m).symm y from rfl, Equiv.apply_symm_apply] at this

/-- The instance on `G_{k,m}` with `T` agents, the first `g` good, starts `st` and labels `lb`. -/
noncomputable def cinst (T g : ℕ) (hT : 1 ≤ T) (hg : g ≤ T) (st : ℕ → Fin m × Fin C.k)
    (lb : ℕ → ℕ) : GraphAgentInstance where
  n := m * C.k
  D := 3 * C.k - 1
  G := renamed (nam C m) (cnet C hm he)
  H := cgraph C hm he
  hAdj := Classical.decRel _
  compat := fun _ _ => ⟨fun ⟨p, h⟩ => ⟨p, p.isLt, h⟩, fun ⟨p, _, h⟩ => ⟨p, h⟩⟩
  team := T
  hteam := hT
  start := fun i => nam C m (st i.val)
  labels := fun i => lb i.val
  blackHole := nam C m (st 0)
  goodCount := g
  hgoodCount := hg
  weights := fun _ => 0
  treasure := nam C m (st 0)

theorem cinst_ok (f T g : ℕ) (hT : 1 ≤ T) (hg : g ≤ T) (h1 : 1 ≤ g) (st : ℕ → Fin m × Fin C.k)
    (lb : ℕ → ℕ) (hst : ∀ i < T, ∀ j < T, st i = st j → i = j)
    (hlb : ∀ i < T, ∀ j < T, lb i = lb j → i = j) (hlt : ∀ i < T, lb i < T) :
    parts_weakU.instanceOk (axes_weakU f) (cinst C hm he T g hT hg st lb) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ComposeFacts.countable_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · exact hT
  · intro a b hab; exact Fin.ext (hlb _ a.isLt _ b.isLt hab)
  · intro i; exact Nat.lt_of_lt_of_le (hlt _ i.isLt) (Nat.le_add_right _ _)
  · exact ⟨h1, hg, fun h => by cases h⟩
  · intro a b hab; exact Fin.ext (hst _ a.isLt _ b.isLt ((nam C m).injective hab))
  · exact cgraph_connected C hm he
  · intro _; exact cgraph_connected C hm he
  · intro _ u v huv; exact huv.symm
  · exact hT

end networks

/-! ## J. The two runs of the proof of Theorem 3.11 -/

section runs
open MobilityMatters.Variants.GatheringGraphs
variable (C : WeakByzantine.Cfg) (u : GraphUniformProgram)

/-- The configuration of round `0`. -/
def ini {n D K : ℕ} (st : ℕ → Fin n) (lb : ℕ → ℕ) : Conf u n D K := fun i =>
  ((st i.val, ⟨(u.initLight D).mem, some (lb i.val), (u.initLight D).reg⟩), u.init)

/-- The node of index `a` in the cluster `i` (the index is read modulo `k`). -/
def nd {m : ℕ} (i : Fin m) (a : ℕ) : Fin m × Fin C.k := (i, ⟨a % C.k, Nat.mod_lt _ (by have := C.hk; omega)⟩)

/-- The starts of `E`: distinct nodes of the cluster `C₀`. -/
def stE (i : ℕ) : Fin 4 × Fin C.k := nd C ⟨0, by omega⟩ i

/-- The network of `E`. -/
abbrev GrE : PortGraph (Fin (4 * C.k)) (3 * C.k - 1) :=
  renamed (nam C 4) (cnet C (le_refl 4) (by norm_num))

/-- **The run `E`**: `f + 1` good agents on `G_{k,4}`, all awake from round `0`. -/
noncomputable def confE : ℕ → Conf u (4 * C.k) (3 * C.k - 1) (max 1 (C.f + 1))
  | 0 => ini u (fun i => nam C 4 (stE C i)) id
  | s + 1 => fun i => nxt (GrE C) (confE s) i

/-- Agent 1 of `E`. -/
def zE : Fin (max 1 (C.f + 1)) := ⟨0, by omega⟩

/-- The agent `j` is with agent 1 in round `s` of `E`. -/
def With (s : ℕ) (j : Fin (max 1 (C.f + 1))) : Prop := (confE C u s j).1.1 = (confE C u s (zE C)).1.1

/-- The labels of `E'`: the Byzantine agents have the labels `1 .. f` of `E`. -/
def lbF (i : ℕ) : ℕ := if i = 0 then 0 else if i ≤ C.f then C.f + i else i - C.f

/-- The agent of `E` that an agent of `E'` copies. -/
def orig (a : Fin (max 1 (2 * C.f + 1))) : Fin (max 1 (C.f + 1)) :=
  ⟨a.val - C.f, by have := a.isLt; omega⟩

/-- Agent 1 of `E'`. -/
def zF : Fin (max 1 (2 * C.f + 1)) := ⟨0, by omega⟩

/-- The agent of `E'` that shows what the agent `j` of `E` shows. -/
def copy : Fin (max 1 (C.f + 1)) ↪ Fin (max 1 (2 * C.f + 1)) where
  toFun j := ⟨if j.val = 0 then 0 else C.f + j.val, by have := j.isLt; split_ifs <;> omega⟩
  inj' i j h := by
    have := congrArg Fin.val h
    dsimp only at this
    apply Fin.ext
    split_ifs at this <;> omega

theorem copy_zero : copy C (zE C) = zF C := rfl

theorem copy_orig {a : Fin (max 1 (2 * C.f + 1))} (ha : C.f < a.val) : copy C (orig C a) = a := by
  apply Fin.ext
  show (if a.val - C.f = 0 then 0 else C.f + (a.val - C.f)) = a.val
  split_ifs <;> omega

theorem orig_copy {j : Fin (max 1 (C.f + 1))} (hj : j.val ≠ 0) :
    orig C (copy C j) = j ∧ C.f < (copy C j).val := by
  have h : (copy C j).val = C.f + j.val := ite_eq_right hj
  refine ⟨Fin.ext ?_, by omega⟩
  show (copy C j).val - C.f = j.val
  omega

variable (τ : ℕ) (hτ : 1 ≤ τ)

/-- The network of `E'`. -/
abbrev netF : PortGraph (Fin (4 * τ + 2) × Fin C.k) (3 * C.k - 1) :=
  cnet C (m := 4 * τ + 2) (by omega) (by omega)

/-- The node of agent 1 in `E'`: it acts as in `E`. -/
noncomputable def nodeQ : ℕ → Fin (4 * τ + 2) × Fin C.k
  | 0 => nd C ⟨0, by omega⟩ 0
  | s + 1 => RetraceWalk.actMove (netF C τ hτ) (nodeQ s) (outOf (GrE C) (confE C u s) (zE C)).2.2

open Classical in
/-- The node of the Byzantine agent that copies `j`: with agent 1 exactly when `j` is in `E`. -/
noncomputable def nodeP (s : ℕ) (j : Fin (max 1 (C.f + 1))) : Fin (4 * τ + 2) × Fin C.k :=
  if With C u s j then nodeQ C u τ hτ s
  else nd C (nodeQ C u τ hτ s).1 (WeakByzantine.Cfg.altIx j.val (nodeQ C u τ hτ s).2.val)

/-- The starts of `E'`: agent 1 and the Byzantine agents (indices above `f`) in `C₀`, the other good
agents (indices `1 .. f`) in `C_{2τ+1}`. -/
def stF (i : ℕ) : Fin (4 * τ + 2) × Fin C.k :=
  if i = 0 then nd C ⟨0, by omega⟩ 0 else if i ≤ C.f then nd C ⟨2 * τ + 1, by omega⟩ i
  else nd C ⟨0, by omega⟩ (i - C.f)

/-- The network of `E'` on `Fin n`. -/
abbrev GrF : PortGraph (Fin ((4 * τ + 2) * C.k)) (3 * C.k - 1) :=
  renamed (nam C (4 * τ + 2)) (netF C τ hτ)

/-- **The run `E'`** on `G_{k,4τ+2}`: the good agents follow the program, the Byzantine agents walk on
`nodeP` and show the lights of `E`. -/
noncomputable def confF : ℕ → Conf u ((4 * τ + 2) * C.k) (3 * C.k - 1) (max 1 (2 * C.f + 1))
  | 0 => ini u (fun i => nam C (4 * τ + 2) (stF C τ hτ i)) (lbF C)
  | s + 1 => fun a =>
    if C.f < a.val then
      ((nam C (4 * τ + 2) (nodeP C u τ hτ (s + 1) (orig C a)), (confE C u (s + 1) (orig C a)).1.2),
        u.init)
    else nxt (GrF C τ hτ) (confF s) a

variable {C u τ hτ}

theorem label_E (s : ℕ) (i) : (confE C u s i).1.2.label = some i.val := by
  induction s with
  | zero => rfl
  | succ s ih => exact ih

theorem label_F (s : ℕ) (a) : (confF C u τ hτ s a).1.2.label = some (lbF C a.val) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    by_cases ha : C.f < a.val
    · unfold confF
      rw [ite_eq_left ha]
      refine (label_E (s + 1) _).trans (congrArg some ?_)
      show a.val - C.f = _
      unfold lbF
      split_ifs <;> omega
    · unfold confF
      rw [ite_eq_right ha]
      exact ih

theorem nodeP_eq_iff (s : ℕ) (j) : nodeP C u τ hτ s j = nodeQ C u τ hτ s ↔ With C u s j := by
  unfold nodeP
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · refine ⟨fun h1 => absurd (congrArg (fun x => x.2.val) h1) ?_, fun h1 => absurd h1 h⟩
    have hlt := C.altIx_lt (a := j.val) (b := (nodeQ C u τ hτ s).2.val) C.hk
      (C.lt_k (by have := j.isLt; omega))
    show WeakByzantine.Cfg.altIx _ _ % C.k ≠ _
    rw [Nat.mod_eq_of_lt hlt]
    exact WeakByzantine.Cfg.altIx_ne

theorem nodeP_fst (s : ℕ) (j) : (nodeP C u τ hτ s j).1 = (nodeQ C u τ hτ s).1 := by
  unfold nodeP; split_ifs <;> rfl

/-- The Byzantine agents walk. -/
theorem nodeP_near (s : ℕ) (j) :
    Near (4 * τ + 2) (nodeP C u τ hτ s j).1.val (nodeP C u τ hτ (s + 1) j).1.val := by
  rw [nodeP_fst, nodeP_fst]
  exact near_act C _ _ _ _

/-- The Byzantine agents are on `nodeP` and show the lights of `E`, also in round `0`. -/
theorem byz_conf (s : ℕ) {a} (ha : C.f < a.val) :
    (confF C u τ hτ s a).1 =
      (nam C (4 * τ + 2) (nodeP C u τ hτ s (orig C a)), (confE C u s (orig C a)).1.2) := by
  cases s with
  | succ s => unfold confF; rw [ite_eq_left ha]
  | zero =>
    have hlt := a.isLt
    have hfk := C.hfk
    have hW : ¬ With C u 0 (orig C a) := by
      intro h
      have h1 := congrArg (fun x => x.2.val) ((nam C 4).injective h)
      have h2 : (a.val - C.f) % C.k = 0 % C.k := h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
      omega
    have hP : nodeP C u τ hτ 0 (orig C a) = stF C τ hτ a.val := by
      unfold nodeP stF
      rw [ite_eq_right hW, ite_eq_right (by omega), ite_eq_right (by omega)]
      show nd C _ (WeakByzantine.Cfg.altIx (a.val - C.f) (0 % C.k)) = _
      rw [Nat.zero_mod]
      unfold WeakByzantine.Cfg.altIx
      rw [ite_eq_left (by omega)]
      rfl
    rw [hP]
    have hl : lbF C a.val = a.val - C.f := by
      unfold lbF; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    show ((_, (⟨_, some (lbF C a.val), _⟩ : u.Mem _)) : _ × _) = _
    rw [hl]
    rfl

/-- The cluster of agent 1 in round `s ≤ τ` is at distance at most `s` from `C₀`. -/
theorem nodeQ_cluster (s : ℕ) (hs : s ≤ τ) :
    (nodeQ C u τ hτ s).1.val ≤ s ∨ 4 * τ + 2 ≤ (nodeQ C u τ hτ s).1.val + s := by
  induction s with
  | zero => exact Or.inl le_rfl
  | succ s ih =>
    have h1 := ih (by omega)
    have h2 : Near _ _ (nodeQ C u τ hτ (s + 1)).1.val :=
      near_act C _ _ (nodeQ C u τ hτ s) (outOf (GrE C) (confE C u s) (zE C)).2.2
    have h3 := (nodeQ C u τ hτ s).1.isLt
    unfold Near WeakByzantine.succ WeakByzantine.pred at h2
    split_ifs at h2 <;> omega

/-- The cluster of another good agent in round `s ≤ τ` is at distance at most `s` from `C_{2τ+1}`. -/
theorem far_cluster (s : ℕ) (hs : s ≤ τ) {a} (h0 : a.val ≠ 0) (ha : ¬ C.f < a.val) :
    2 * τ + 1 ≤ ((nam C (4 * τ + 2)).symm (confF C u τ hτ s a).1.1).1.val + s ∧
      ((nam C (4 * τ + 2)).symm (confF C u τ hτ s a).1.1).1.val ≤ 2 * τ + 1 + s := by
  induction s with
  | zero =>
    have : (nam C (4 * τ + 2)).symm (confF C u τ hτ 0 a).1.1 = stF C τ hτ a.val :=
      Equiv.symm_apply_apply _ _
    rw [this]
    unfold stF
    rw [ite_eq_right h0, ite_eq_left (not_lt.1 ha)]
    exact ⟨le_rfl, le_rfl⟩
  | succ s ih =>
    have h1 := ih (by omega)
    have h2 : (nam C (4 * τ + 2)).symm (confF C u τ hτ (s + 1) a).1.1 = RetraceWalk.actMove
        (netF C τ hτ) ((nam C (4 * τ + 2)).symm (confF C u τ hτ s a).1.1)
        (outOf (GrF C τ hτ) (confF C u τ hτ s) a).2.2 := by
      rw [← actMove_renamed]
      conv_lhs => unfold confF
      rw [ite_eq_right ha]
      rfl
    have h3 := near_act C (m := 4 * τ + 2) (by omega) (by omega)
      ((nam C (4 * τ + 2)).symm (confF C u τ hτ s a).1.1)
      (outOf (GrF C τ hτ) (confF C u τ hτ s) a).2.2
    rw [← h2] at h3
    unfold Near WeakByzantine.succ WeakByzantine.pred at h3
    split_ifs at h3 <;> omega

/-- Agent 1 is, in round `s`, on `nodeQ` with the light and the state it has in `E`. -/
def Same (C : WeakByzantine.Cfg) (u : GraphUniformProgram) (τ : ℕ) (hτ : 1 ≤ τ) (s : ℕ) : Prop :=
  confF C u τ hτ s (zF C) =
    ((nam C (4 * τ + 2) (nodeQ C u τ hτ s), (confE C u s (zE C)).1.2), (confE C u s (zE C)).2)

/-- The other good agents do not meet agent 1 in the first `τ` rounds. -/
theorem far_apart {s : ℕ} (hs : s ≤ τ) (h : Same C u τ hτ s) {a} (h0 : a.val ≠ 0)
    (ha : ¬ C.f < a.val) : (confF C u τ hτ s a).1.1 ≠ (confF C u τ hτ s (zF C)).1.1 := by
  intro h1
  have h2 := far_cluster (u := u) (hτ := hτ) s hs h0 ha
  have h3 := nodeQ_cluster (C := C) (u := u) (hτ := hτ) s hs
  rw [h1, h] at h2
  dsimp only at h2
  rw [Equiv.symm_apply_apply] at h2
  omega

/-- **Agent 1 sees the same in both runs.** -/
theorem view_same {s : ℕ} (hs : s ≤ τ) (h : Same C u τ hτ s) :
    viewOf (GrF C τ hτ) (confF C u τ hτ s) (zF C) = viewOf (GrE C) (confE C u s) (zE C) := by
  rw [← copy_zero]
  refine viewOf_agree (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (copy C)
    (fun j => ?_) fun a => ?_
  · by_cases hj : j.val = 0
    · obtain rfl : j = zE C := Fin.ext hj
      rw [copy_zero, h]
    · obtain ⟨h1, h2⟩ := orig_copy C hj
      rw [byz_conf s h2, h1]
  · rw [copy_zero]
    by_cases h0 : a.val = 0
    · obtain rfl : a = zF C := Fin.ext h0
      exact ⟨fun _ => ⟨zE C, rfl, rfl⟩, fun _ => rfl⟩
    by_cases ha : C.f < a.val
    · have h1 : (confF C u τ hτ s a).1.1 = (confF C u τ hτ s (zF C)).1.1 ↔
          With C u s (orig C a) := by
        rw [byz_conf s ha, h, ← nodeP_eq_iff (τ := τ) (hτ := hτ)]
        exact (nam C (4 * τ + 2)).apply_eq_iff_eq
      rw [h1]
      constructor
      · exact fun h2 => ⟨_, copy_orig C ha, h2⟩
      · rintro ⟨j, rfl, h2⟩
        have hj : j.val ≠ 0 := fun h3 => h0 (ite_eq_left h3)
        rw [(orig_copy C hj).1]
        exact h2
    · refine ⟨fun h1 => absurd h1 (far_apart hs h h0 ha), ?_⟩
      rintro ⟨j, rfl, -⟩
      have hj : j.val ≠ 0 := fun h3 => h0 (ite_eq_left h3)
      exact absurd (orig_copy C hj).2 ha

/-- **The induction of the proof** (`Cfg.agree_le` of the paper's model). -/
theorem same_le (s : ℕ) (hs : s ≤ τ) : Same C u τ hτ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h := ih (by omega)
    have hv := view_same (by omega) h
    have ho : outOf (GrF C τ hτ) (confF C u τ hτ s) (zF C) =
        outOf (GrE C) (confE C u s) (zE C) := by
      unfold outOf
      rw [hv, h]
    have h1 : confF C u τ hτ (s + 1) (zF C) = nxt (GrF C τ hτ) (confF C u τ hτ s) (zF C) :=
      ite_eq_right (Nat.not_lt_zero _)
    unfold Same
    rw [h1]
    unfold nxt
    rw [ho, h]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    apply (nam C (4 * τ + 2)).symm.injective
    dsimp only
    rw [actMove_renamed, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

end runs

/-! ## K. The runs are admitted, and the contradiction -/

section final
open MobilityMatters.Variants.GatheringGraphs
variable (C : WeakByzantine.Cfg) (u : GraphUniformProgram)

/-- The instance of `E`: `f + 1` agents, all good, on `G_{k,4}`. -/
noncomputable def wE : GraphAgentInstance :=
  cinst C (le_refl 4) (by norm_num) (C.f + 1) (C.f + 1) (by omega) le_rfl (stE C) id

/-- The instance of `E'`: `f + 1` good and `f` other agents on `G_{k,4τ+2}`. -/
noncomputable def wF (τ : ℕ) (hτ : 1 ≤ τ) : GraphAgentInstance :=
  cinst C (m := 4 * τ + 2) (by omega) (by omega) (2 * C.f + 1) (C.f + 1) (by omega) (by omega)
    (stF C τ hτ) (lbF C)

theorem wE_ok : parts_weakU.instanceOk (axes_weakU C.f) (wE C) := by
  refine cinst_ok C _ _ _ _ _ _ _ (by omega) _ _ (fun i hi j hj h => ?_) (fun _ _ _ _ h => h)
    fun _ h => h
  have h1 : i % C.k = j % C.k := congrArg (fun x => x.2.val) h
  rwa [Nat.mod_eq_of_lt (C.lt_k hi), Nat.mod_eq_of_lt (C.lt_k hj)] at h1

theorem wF_ok (τ : ℕ) (hτ : 1 ≤ τ) : parts_weakU.instanceOk (axes_weakU C.f) (wF C τ hτ) := by
  have hfk := C.hfk
  refine cinst_ok C _ _ _ _ _ _ _ (by omega) _ _ (fun i hi j hj h => ?_) (fun i hi j hj h => ?_)
    fun i hi => ?_
  · have h1 : (stF C τ hτ i).1.val = (stF C τ hτ j).1.val := congrArg (fun x => x.1.val) h
    have h2 : (stF C τ hτ i).2.val = (stF C τ hτ j).2.val := congrArg (fun x => x.2.val) h
    have e : ∀ i < 2 * C.f + 1, (stF C τ hτ i).1.val = (if i = 0 then 0 else if i ≤ C.f then 2 * τ + 1
        else 0) ∧ (stF C τ hτ i).2.val = if i = 0 then 0 else if i ≤ C.f then i else i - C.f := by
      intro i hi
      unfold stF
      split_ifs
      · exact ⟨rfl, Nat.zero_mod _⟩
      · exact ⟨rfl, Nat.mod_eq_of_lt (by omega)⟩
      · exact ⟨rfl, Nat.mod_eq_of_lt (by omega)⟩
    rw [(e i hi).1, (e j hj).1] at h1
    rw [(e i hi).2, (e j hj).2] at h2
    split_ifs at h1 h2 <;> omega
  · unfold lbF at h
    split_ifs at h <;> omega
  · unfold lbF
    split_ifs <;> omega

/-- `E` as a run of the engine. -/
noncomputable def runE : GraphAgentExecution (u.runAlgorithm (wE C).team) (wE C) where
  conf := confE C u
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, ()⟩

/-- `E'` as a run of the engine. -/
noncomputable def runF (τ : ℕ) (hτ : 1 ≤ τ) :
    GraphAgentExecution (u.runAlgorithm (wF C τ hτ).team) (wF C τ hτ) where
  conf := confF C u τ hτ
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, ()⟩

theorem runE_ok (h : (u.runAlgorithm (wE C).team).program.agents = (wE C).team) :
    parts_weakU.execOk (axes_weakU C.f) (wE C) h (runE C u) := by
  refine ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => ?_, fun t i => label_E t i,
    fun i hi => hi.elim, fun _ i hi => hi.elim⟩, fun _ _ _ => rfl, (fun h => by cases h),
    fun h => by cases h⟩
  exact (step_eq_nxt (wE C) rfl _ (confE C u t) i).symm

theorem runF_ok (τ : ℕ) (hτ : 1 ≤ τ)
    (h : (u.runAlgorithm (wF C τ hτ).team).program.agents = (wF C τ hτ).team) :
    parts_weakU.execOk (axes_weakU C.f) (wF C τ hτ) h (runF C u τ hτ) := by
  refine ⟨⟨{a | C.f < a.val}, ⟨Set.toFinite _, ?_⟩, fun t i hi => ?_, fun t i => label_F t i,
    fun i hi hg => ?_, fun t i hi => ?_⟩, fun _ _ _ => rfl, (fun h => by cases h),
    fun h => by cases h⟩
  · let g : Fin C.f → Fin (max 1 (2 * C.f + 1)) := fun i => ⟨C.f + 1 + i.val, by omega⟩
    have hsub : {a : Fin (max 1 (2 * C.f + 1)) | C.f < a.val} ⊆ g '' Set.univ := by
      intro a ha
      have h1 : C.f < a.val := ha
      have h2 := a.isLt
      exact ⟨⟨a.val - (C.f + 1), by omega⟩, trivial, Fin.ext (by
        show C.f + 1 + (a.val - (C.f + 1)) = a.val
        omega)⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_image_le Set.finite_univ).trans ?_)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact le_rfl
  · have h1 : confF C u τ hτ (t + 1) i = nxt (GrF C τ hτ) (confF C u τ hτ t) i := ite_eq_right hi
    exact h1.trans (step_eq_nxt (wF C τ hτ) rfl _ (confF C u τ hτ t) i).symm
  · have h1 : i.val < C.f + 1 := (Finset.mem_filter.1 hg).2
    have h2 : C.f < i.val := hi
    omega
  · show (confF C u τ hτ (t + 1) i).1.1 = (confF C u τ hτ t i).1.1 ∨
      (cgraph C _ _).Adj (confF C u τ hτ t i).1.1 (confF C u τ hτ (t + 1) i).1.1
    rw [byz_conf t hi, byz_conf (t + 1) hi]
    exact near_adj C _ _ (nodeP_near t _)

/-- **The two instances defeat the program**: it does not stop simultaneously on both. -/
theorem not_both_stop
    (hE : FaultBudgetRows.SimultaneousStopWithin parts_weakU (axes_weakU C.f)
      (u.runAlgorithm (wE C).team) (wE C) ⊤)
    (hF : ∀ τ hτ, FaultBudgetRows.SimultaneousStopWithin parts_weakU (axes_weakU C.f)
      (u.runAlgorithm (wF C τ hτ).team) (wF C τ hτ) ⊤) : False := by
  have hf := C.hf
  have aE : (u.runAlgorithm (wE C).team).program.agents = (wE C).team :=
    Nat.max_eq_right (wE C).hteam
  obtain ⟨T, -, -, h1, h2⟩ := hE aE (runE C u)
    (wakeRun_of_FSync _ (fun _ => rfl) (Nat.le_add_left 1 C.f)).1 rfl (runE_ok C u aE)
  obtain ⟨T', -, ⟨v, hv⟩, h3, h4⟩ := hF (T + 1) (by omega) (Nat.max_eq_right (wF C _ _).hteam)
    (runF C u (T + 1) (by omega)) (wakeRun_of_FSync _ (fun _ => rfl) (Nat.le_add_left 1 C.f)).1 rfl
    (runF_ok C u _ _ _)
  have gE : zE C ∈ goodTeamOf (p := (u.runAlgorithm (wE C).team).program) (w := wE C) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.succ_pos _⟩
  have gF : zF C ∈ goodTeamOf (p := (u.runAlgorithm (wF C (T + 1) (by omega)).team).program)
      (w := wF C (T + 1) (by omega)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.succ_pos _⟩
  have hflag : ∀ s ≤ T, flagOf (algorithmOutput (runF C u (T + 1) (by omega)) s (zF C)) =
      flagOf (algorithmOutput (runE C u) s (zE C)) := by
    intro s hs
    have h := same_le (C := C) (u := u) (hτ := (by omega : 1 ≤ T + 1)) s (by omega)
    have hv := view_same (by omega) h
    have e1 : algorithmOutput (runF C u (T + 1) (by omega)) s (zF C) =
        (u.output (3 * C.k - 1)).produce (confF C u (T + 1) (by omega) s (zF C)).2
          (viewOf (GrF C (T + 1) (by omega)) (confF C u (T + 1) (by omega) s) (zF C)) :=
      congrArg ((u.output (3 * C.k - 1)).produce (confF C u (T + 1) (by omega) s (zF C)).2)
        (look_eq_viewOf (wF C (T + 1) (by omega)) rfl _ (confF C u (T + 1) (by omega) s) (zF C))
    have e2 : algorithmOutput (runE C u) s (zE C) =
        (u.output (3 * C.k - 1)).produce (confE C u s (zE C)).2
          (viewOf (GrE C) (confE C u s) (zE C)) :=
      congrArg ((u.output (3 * C.k - 1)).produce (confE C u s (zE C)).2)
        (look_eq_viewOf (wE C) rfl _ (confE C u s) (zE C))
    rw [e1, e2, hv, h]
  have hT : T' = T := by
    rcases lt_trichotomy T' T with h | h | h
    · have := h2 T' h _ gE trivial
      rw [← hflag T' h.le, (h3 _ gF).2] at this
      cases this
    · exact h
    · have := h4 T h _ gF trivial
      rw [hflag T le_rfl, (h1 _ gE).2] at this
      cases this
  subst hT
  let a : Fin (max 1 (2 * C.f + 1)) := ⟨1, by omega⟩
  have ga : a ∈ goodTeamOf (p := (u.runAlgorithm (wF C (T' + 1) (by omega)).team).program)
      (w := wF C (T' + 1) (by omega)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, show 1 < C.f + 1 by omega⟩
  exact far_apart (C := C) (u := u) (hτ := (by omega : 1 ≤ T' + 1)) (s := T') (by omega)
    (same_le T' (by omega)) (a := a) Nat.one_ne_zero (not_lt.2 hf)
    ((hv T' le_rfl a ga).trans (hv T' le_rfl _ gF).symm)

end final

/-- **[Dieudonne2014Mischief], Theorem 3.11 (p. 1:16)**: `f + 1` good agents cannot gather, "and
simultaneously declare termination and stop" (p. 1:3), against `f` weakly Byzantine agents when `n` is
unknown. The adversary may wake the agents as it likes; the proof of the paper wakes all in one round. -/
theorem strictQuestionOn_FwUW :
    StrictQuestionOn FwUW FaultBudgetRows.stopFwUW (fun f => f + 1) := by
  rintro f hf ⟨alg, -, H⟩
  let C := MobilityMatters.Variants.GatheringGraphs.WeakByzantine.paperCfg f hf
  have hE : (FwUW.model f).admits alg (wE C) :=
    ⟨(Nat.max_eq_right (wE C).hteam).symm, wE_ok C⟩
  have hF : ∀ τ hτ, (FwUW.model f).admits alg (wF C τ hτ) := fun τ hτ =>
    ⟨(Nat.max_eq_right (wF C τ hτ).hteam).symm, wF_ok C τ hτ⟩
  exact not_both_stop C alg.1
    (H (wE C) hE ⟨rfl, Nat.le_add_right _ _, trivial⟩).2
    fun τ hτ => (H (wF C τ hτ) (hF τ hτ) ⟨rfl, by
      show 2 * f + 1 ≤ f + 1 + f
      omega, trivial⟩).2

/-- **The same against strongly Byzantine agents**, which can do all that weakly Byzantine ones can. -/
theorem strictQuestionOn_FsUW :
    StrictQuestionOn FsUW FaultBudgetRows.stopFsUW (fun f => f + 1) :=
  strictQuestionOn_FsUW_of_FwUW strictQuestionOn_FwUW

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakLower
