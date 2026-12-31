module

public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared

@[expose] public section

/-!
# General lemmas for the group rule (hub task #7089)

The general forms of the lemmas shared by `StrongKnown.lean` (#7073) and `StrongUnknown.lean` (#7074),
for any rule `ru : GroupRule S` in the model of `Shared.lean`. Statements and proofs moved here from
the two files; no headline statement changes.

Sources by page ([Bouchard2016Byzantine]):
* Lemma 3.4 (p. 14): the counting step `no_two_groups`.
* Lemma 4.2 (p. 25): the nonfaulty witness `witness`.
Auxiliary facts: `lab`, `cnt`, `cnt_eq`, `nonfaulty_mem`, `first_wake`, `step_sleep`, `lookup_map`,
`pushOf_le`.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| label of an agent | `lab` | PROVED; the agent count of the run equals `w.team` |
| counting agents at a node | `cnt`, `cnt_eq` | PROVED; run `e`, round `t`, node `v`, decidable predicate `P` |
| pigeonhole for nonfaulty agents | `nonfaulty_mem` | PROVED; `R`, Finset `A`, `f + 1 ≤ A.card` |
| Lemma 4.2 (p. 25), a nonfaulty witness | `witness` | PROVED; `R`, `f + 1 ≤ κ`, decidable `P`, `κ ≤ cnt e t v P` |
| Lemma 3.4 (p. 14), counting step | `no_two_groups` | PROVED; `R`, injective labels, `K.card ≤ κ`, `f + 1 ≤ κ`, decidable `P` and `P'`, different nodes `u ≠ v` or disjoint kinds (`P x → ¬ P' x`), every nonfaulty agent counted has label in `K`, `κ ≤ cnt e t u P`, `κ ≤ cnt e t v P'` |
| first active round | `first_wake` | PROVED; `e`, agent `i`, round `t`, `i ∈ e.sched t` |
| dormant agent does not change | `step_sleep` | PROVED; `R`, agent `i ∉ F`, `i ∉ e.sched t` |
| lookup in a list of pairs | `lookup_map` | PROVED; injective `a`, `i`, list `L`, `i ∈ L` |
| stored port at most `D` | `pushOf_le` | PROVED; `D`, `d`, `arr : Fin D → Fin D`, action `a` |
-/

namespace MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetWakeModels
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared

section anyRule
variable {S : Type} [Denumerable S] {ini : S} {ru : GroupRule S} {sto : S → Bool}
  {w : GraphAgentInstance} {k : ℕ} {e : GroupRun ini ru sto k w} {weak : Prop} {f : ℕ}
  {h : ((groupProgram ini ru sto).runAlgorithm k).program.agents = w.team}
  {F : Set (Agent ini ru sto k)}

/-- the label of an agent -/
noncomputable abbrev lab (h : ((groupProgram ini ru sto).runAlgorithm k).program.agents = w.team)
    (i : Agent ini ru sto k) : ℕ := w.labels (Fin.cast h i)

/-- the number of agents at `v` that show the property `P` -/
noncomputable def cnt (e : GroupRun ini ru sto k w) (t : ℕ) (v : Fin w.n)
    (P : Option ℕ × S → Prop) [DecidablePred P] : ℕ := ((here e t v).filter P).card

/-- `cnt` as the size of a set of agents -/
theorem cnt_eq (t : ℕ) (v : Fin w.n) (P : Option ℕ × S → Prop) [DecidablePred P] :
    cnt e t v P = (Finset.univ.filter fun a => agentPosition e t a = v ∧ P (shown e t a)).card := by
  classical
  unfold cnt here
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    Finset.filter_filter]
  rfl

/-- a set of more than `f` agents has a nonfaulty member -/
theorem nonfaulty_mem (R : ByzRun weak f h e F) (A : Finset (Agent ini ru sto k))
    (hA : f + 1 ≤ A.card) : ∃ i ∈ A, i ∉ F := by
  by_contra hno
  push Not at hno
  have h1 := Set.ncard_le_ncard (show (A : Set (Agent ini ru sto k)) ⊆ F from
    fun a ha => hno a (Finset.mem_coe.1 ha)) R.small.1
  rw [Set.ncard_coe_finset] at h1
  have := R.small.2
  omega

/-- Lemma 4.2: among more than `f` agents of a kind at a node one is nonfaulty -/
theorem witness (R : ByzRun weak f h e F) {t κ : ℕ} (hκ : f + 1 ≤ κ) {v : Fin w.n}
    (P : Option ℕ × S → Prop) [DecidablePred P] (h1 : κ ≤ cnt e t v P) :
    ∃ i ∉ F, agentPosition e t i = v ∧ P (shown e t i) := by
  classical
  rw [cnt_eq] at h1
  obtain ⟨i, hi, hiF⟩ := nonfaulty_mem R _ (hκ.trans h1)
  exact ⟨i, hiF, (Finset.mem_filter.1 hi).2⟩

/-- the counting step of Lemma 3.4: two groups of `κ` agents, with nonfaulty labels in `K`, are one -/
theorem no_two_groups (R : ByzRun weak f h e F) (hinj : Function.Injective w.labels) {t κ : ℕ}
    {K : Finset ℕ} (hK : K.card ≤ κ) (hκ : f + 1 ≤ κ)
    {u v : Fin w.n} (P P' : Option ℕ × S → Prop) [DecidablePred P] [DecidablePred P']
    (hd : u ≠ v ∨ ∀ x, P x → ¬ P' x)
    (hP : ∀ i ∉ F, P (shown e t i) ∨ P' (shown e t i) → lab h i ∈ K)
    (h1 : κ ≤ cnt e t u P) (h2 : κ ≤ cnt e t v P') : False := by
  classical
  rw [cnt_eq] at h1 h2
  set A := Finset.univ.filter fun a => agentPosition e t a = u ∧ P (shown e t a) with hA
  set B := Finset.univ.filter fun a => agentPosition e t a = v ∧ P' (shown e t a) with hB
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases hd with hd | hd
    · exact hd (ha.1.symm.trans hb.1)
    · exact hd _ ha.2 hb.2
  have h3 := Finset.card_union_of_disjoint hdis
  have h4 : ((A ∪ B).filter fun a => lab h a ∈ K).card ≤ K.card :=
    Finset.card_le_card_of_injOn (fun a => lab h a) (fun a ha => (Finset.mem_filter.1 ha).2)
      (fun a _ b _ hab => Fin.cast_injective h (hinj hab))
  have h5 : ((A ∪ B).filter fun a => lab h a ∈ K).card +
      ((A ∪ B).filter fun a => ¬ lab h a ∈ K).card = (A ∪ B).card :=
    Finset.card_filter_add_card_filter_not (s := A ∪ B) (fun a => lab h a ∈ K)
  have hsum : f + 1 ≤ ((A ∪ B).filter fun a => ¬ lab h a ∈ K).card := by
    have h1' : f + 1 ≤ A.card := hκ.trans h1
    have h2' : f + 1 ≤ B.card := hκ.trans h2
    omega
  obtain ⟨i, hi, hiF⟩ := nonfaulty_mem R ((A ∪ B).filter fun a => ¬ lab h a ∈ K) hsum
  obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hi
  refine h7 (hP i hiF ?_)
  rcases Finset.mem_union.1 h6 with h6 | h6
  · exact Or.inl (Finset.mem_filter.1 h6).2.2
  · exact Or.inr (Finset.mem_filter.1 h6).2.2

/-- the first active round of an agent -/
theorem first_wake {i : Agent ini ru sto k} {t : ℕ} (hs : i ∈ e.sched t) :
    ∃ r ≤ t, i ∈ e.sched r ∧ ∀ s < r, i ∉ e.sched s := by
  classical
  have hex : ∃ r, i ∈ e.sched r := ⟨t, hs⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hs, Nat.find_spec hex, fun s hs' => Nat.find_min hex hs'⟩

/-- a dormant agent does not change -/
theorem step_sleep (R : ByzRun weak f h e F) {i} (hi : i ∉ F) {t : ℕ} (hs : i ∉ e.sched t) :
    shown e (t + 1) i = shown e t i ∧ agentPosition e (t + 1) i = agentPosition e t i := by
  unfold shown reportedLabel agentPosition
  rw [step_dormant (R.follows t i hi) hs]
  exact ⟨rfl, rfl⟩

/-- looking up a key in a list of pairs with distinct keys -/
theorem lookup_map {ι : Type*} (a b : ι → ℕ) (ha : Function.Injective a) (i : ι) (L : List ι)
    (hi : i ∈ L) : (L.map fun j => (a j, b j)).lookup (a i) = some (b i) := by
  induction L with
  | nil => exact absurd hi (by simp)
  | cons j L ih =>
    rw [List.map_cons, List.lookup_cons]
    by_cases hij : a i = a j
    · rw [ha hij]; simp
    · rw [beq_eq_false_iff_ne.2 hij]
      exact ih ((List.mem_cons.1 hi).resolve_left fun h0 => hij (congrArg a h0))

/-- a stored port is at most `D` -/
theorem pushOf_le {D : ℕ} (d : ℕ) (arr : Fin D → Fin D) (a : AgentAct (Fin D)) :
    pushOf d arr a ≤ D := by
  cases a with
  | stay => exact Nat.zero_le _
  | terminate => exact Nat.zero_le _
  | leave q =>
    show (if q.val < d then (arr q).val + 1 else 0) ≤ D
    split_ifs
    · exact (arr q).isLt
    · exact Nat.zero_le _

end anyRule

end MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule
