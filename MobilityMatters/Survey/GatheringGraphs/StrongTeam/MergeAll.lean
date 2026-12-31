module

public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.GroupTowers
public import Mathlib.Data.List.Lex

@[expose] public section

/-!
# The new MERGE brings all good agents together, for our repaired version of Algorithm GATHER

Hub task #7159 (T5). The file proves the obligation `Theorem32` of `StrongTeam/Design.lean`, exactly as it
stands there, for all `N`, `k`, `f`, all graphs and all runs `Team`: dormant agents, shared starts, Byzantine
agents that show any label and any state. The algorithm is *our repaired version of GATHER*, not the printed
one, and its MERGE is a different procedure from that of the paper; so this is not a proof of the printed
Theorem 3.2, whose hypothesis is also different (see `Theorem32`). **Theorem 4.1 (p. 34) is not proved here**,
and no row of the survey is proved or booked. No field of `Obligations` is a hypothesis; the timeline of one
agent (`Timeline.lean`, #7154) and two lemmas of `GroupTowers.lean` (#7158) are used, both proved.

Source: B22 = [Bouchard2022Polynomial]: MERGE and Theorem 3.2, p. 21 (Section 3.2, pp. 19-23).

**Notation.** The good agent `i` starts MERGE in round `M i` with count `C i`; two such rounds differ by less
than `shift`. By `Towers`, `s ≥ 5f + 2` is the largest count and `t` the last round of a good agent with it.
The *tower* on `v` is the set of good agents on `v` with `M i = t` and `C i = s`; if it is not empty it has at
least `s - f` members. `q = quorum s ≥ f + 1`, so among `q` agents that show something one is good.

**Proof.**
1. The *list* of a tower is the list of the `q` smallest labels on its node that show the census. Fewer than
   `q` members do not know all of it, since their labels are distinct and small. The ranks of the members are
   distinct, so at most a quarter of them (rounded up, with the `f` forgers) is on a tour in one round. At
   least `q` members with the full list are at home in every round up to the verdict (`mergeAll_count`,
   `mergeAll_vouch`).
2. Two towers never have the same list: a good label is on one node, so each of the `q` entries is forged on
   one of the two nodes, by different agents, and there are at most `f < q` of them (`mergeAll_low_ne`).
3. The tower with the smallest list wins. Each clause of `Beaten` needs a good witness, with a larger count, or
   a later start, or a smaller list; there is none. A member without the full list wins by `mates`.
4. No other good agent wins. Its tour passes the node of the best tower while that tower is in MERGE before its
   verdict, so it is beaten: by the count, by the round, or by the list. If it is in a tower and does not know
   the full list, then all its fellows that do are beaten, and `mates` fails.
5. In the last tour `winner` is `s` on the node of the best tower and smaller elsewhere, so each other agent
   walks to that node.
6. The winners leave with clock `syncAt`. `sync` needs a good winner with this clock, so nobody leaves before,
   and all that are there leave in the same round. The bound `syncAt + shift` is never reached.

**Edges, checked by hand before the proof.** `f = 0`: then `s ≥ 2`, `q ≥ 1`, one member at home is enough.
`f = 1`: `s ≥ 7`, `q ≥ 2`. A tower whose members have large ranks or forged labels in the list; towers of
earlier rounds or smaller counts; a Byzantine agent that shows a list, a victory or a clock: always fewer than
`q` such agents.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| Theorem 3.2, p. 21, for the new MERGE, from `Towers` | `mergeAll_theorem32 : Theorem32` | PROVED |
| one round of the new MERGE, by registers | `mergeAll_move` | PROVED; any state, any `Obs` |
| one good agent in MERGE | `mergeAll_run`, `mergeAll_only` | PROVED; `Team`, `Starts e h b`, good agent, its `TimelineHalf` |
| all good agents in MERGE | `mergeAll_set` | PROVED; `Team`, `Starts e h b`, `Towers` |
| step 1 | `mergeAll_count`, `mergeAll_regs`, `mergeAll_vouch` | PROVED; `Team`, `MergeAllSet`, a tower that is not empty |
| step 2 | `mergeAll_low_ne` | PROVED; `Team`, `MergeAllSet`, two nodes, a tower that is not empty |
| steps 3 and 4 | `mergeAll_win`, `mergeAll_lost`, `mergeAll_lose` | PROVED; `Team`, `MergeAllSet`, `MergeAllBest` |
| steps 5 and 6 | `mergeAll_winner`, `mergeAll_arrive`, `mergeAll_leave` | PROVED; `Team`, `MergeAllSet`, `MergeAllBest` |
| Theorem 3.2, p. 21, as printed | none | NOT FORMALISED |
| other fields of `Obligations` | none | not used here |

`MergeAllSet` holds after `Towers` (`mergeAll_set`) and `MergeAllBest` for some node (`mergeAll_best`), so
neither is a hypothesis of the theorem.
-/

namespace MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetModels
open MobilityMatters.Survey.GatheringGraphs.FaultBudgetRows
open MobilityMatters.Survey.GatheringGraphs.StrongTeamRows
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.Shared
open MobilityMatters.Survey.GatheringGraphs.FaultBudget.GroupRule (lab cnt cnt_eq)
open MobilityMatters.Survey.GatheringGraphs.StrongTeam.Runs
open MobilityMatters.Survey.Rendezvous

/-! ## A. Counting -/

/-- a size that has `5f + 2` agents needs more than `f` of them to vouch -/
theorem mergeAll_quorum {f s c : ℕ} (hs : 5 * f + 2 ≤ s) (hc : s ≤ c) : f + 1 ≤ quorum c := by
  unfold quorum; omega

/-- the labels up to a bound are the first ones of the sorted list -/
theorem mergeAll_take (L : Multiset ℕ) (l q : ℕ) (hq : q ≤ (L.filter (· ≤ l)).card) :
    ((L.filter (· ≤ l)).sort).take q = (L.sort).take q := by
  have h1 : L.sort = (L.filter (· ≤ l)).sort ++ (L.filter fun x => ¬ x ≤ l).sort := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Multiset.pairwise_sort _ _) ?_ ?_
    · refine List.pairwise_append.2 ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩
      intro a ha b hb
      have h2 := (Multiset.mem_filter.1 ((Multiset.mem_sort _).1 ha)).2
      have h3 := (Multiset.mem_filter.1 ((Multiset.mem_sort _).1 hb)).2
      omega
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
        Multiset.filter_add_not]
  rw [h1, List.take_append_of_le_length]
  rw [Multiset.length_sort]; exact hq

/-- **Enough members of a tower are at home and know the full list.** `A` are the good members, `E` all
agents that show the census, `lb` the labels; a quarter of the ranks is on a tour. -/
theorem mergeAll_count {α : Type*} [DecidableEq α] (A E : Finset α) (hAE : A ⊆ E) (lb : α → ℕ)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, lb a = lb b → a = b) {f s : ℕ} (hE : E.card ≤ A.card + f)
    (hA : s ≤ A.card + f) (hs : 5 * f + 2 ≤ s) (σ : ℕ) :
    quorum s ≤ (A.filter fun a => quorum s ≤ (E.filter fun x => lb x ≤ lb a).card ∧
      (E.filter fun x => lb x < lb a).card % 4 ≠ σ).card := by
  set q := quorum s with hq
  have hq1 : f + 1 ≤ q := mergeAll_quorum hs le_rfl
  have hB : (A.filter fun a => ¬ q ≤ (E.filter fun x => lb x ≤ lb a).card).card < q := by
    rcases (A.filter fun a => ¬ q ≤ (E.filter fun x => lb x ≤ lb a).card).eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.card_empty]; omega
    · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ lb h0
      refine lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) (not_le.1 (Finset.mem_filter.1 hm).2)
      exact Finset.mem_filter.2 ⟨hAE (Finset.mem_filter.1 hx).1, hmax x hx⟩
  have hrk : ∀ a ∈ A, ∀ b ∈ A, lb a < lb b →
      (E.filter fun x => lb x < lb a).card < (E.filter fun x => lb x < lb b).card := by
    intro a ha b _ hab
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2 ⟨a, ?_, ?_⟩)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨h1, h2.trans hab⟩
    · exact Finset.mem_filter.2 ⟨hAE ha, hab⟩
    · intro h1; exact absurd (Finset.mem_filter.1 h1).2 (lt_irrefl _)
  have hrk1 : ∀ a ∈ A, (E.filter fun x => lb x < lb a).card < A.card + f := by
    intro a ha
    refine lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)
      |>.2 ⟨a, hAE ha, fun h1 => absurd (Finset.mem_filter.1 h1).2 (lt_irrefl _)⟩)) hE
  have hD : (A.filter fun a => (E.filter fun x => lb x < lb a).card % 4 = σ).card ≤ (A.card + f + 3) / 4 := by
    rw [← Finset.card_range ((A.card + f + 3) / 4)]
    refine Finset.card_le_card_of_injOn (fun a => (E.filter fun x => lb x < lb a).card / 4) ?_ ?_
    · intro a ha
      have h1 := hrk1 a (Finset.mem_filter.1 ha).1
      exact Finset.mem_coe.2 (Finset.mem_range.2 (by dsimp only; omega))
    · intro a ha b hb hab
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      dsimp only at hab
      rcases lt_trichotomy (lb a) (lb b) with h1 | h1 | h1
      · have := hrk a a1 b b1 h1; omega
      · exact hinj a a1 b b1 h1
      · have := hrk b b1 a a1 h1; omega
  have hsub : A ⊆ (A.filter fun a => q ≤ (E.filter fun x => lb x ≤ lb a).card ∧
      (E.filter fun x => lb x < lb a).card % 4 ≠ σ) ∪
      ((A.filter fun a => ¬ q ≤ (E.filter fun x => lb x ≤ lb a).card) ∪
        (A.filter fun a => (E.filter fun x => lb x < lb a).card % 4 = σ)) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter, ha, true_and]
    tauto
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (A.filter fun a => ¬ q ≤ (E.filter fun x => lb x ≤ lb a).card)
    (A.filter fun a => (E.filter fun x => lb x < lb a).card % 4 = σ)
  have h3 : q = (s + 4) / 5 := rfl
  omega

/-! ## B. One round of MERGE, register by register -/

section state
variable {N D d : ℕ} {arr : Fin D → Fin D} {ob : Obs}

/-- a tour changes the way back only -/
theorem mergeAll_tour (r : ℕ) (s : St) : let x := (tour N D d arr r s).1
    x.low = s.low ∧ x.rank = s.rank ∧ x.lost = s.lost ∧ x.won = s.won ∧ x.sel = s.sel ∧ x.sidx = s.sidx := by
  unfold tour adv back
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **What one round of MERGE does to the registers.** -/
structure MergeAllMove (N : ℕ) (ob : Obs) (s x : St) : Prop where
  first : s.clk = 0 → x.low = ob.low ∧ x.rank = ob.rank
  later : s.clk ≠ 0 → x.low = s.low ∧ x.rank = s.rank
  lost_keep : s.lost = true → x.lost = true
  lost_from : x.lost = true → s.lost = true ∨
    (1 + shift N ≤ s.clk ∧ s.clk < verdictAt N ∧ ob.beaten = true)
  lost_new : 1 + shift N ≤ s.clk → s.clk < verdictAt N →
    (s.clk - (1 + shift N)) / slotLen N = s.rank % 4 → (s.clk - (1 + shift N)) % slotLen N ≤ walkLen N →
    ob.beaten = true → x.lost = true
  won_keep : s.clk ≠ verdictAt N → x.won = s.won
  won_new : s.clk = verdictAt N →
    x.won = (!s.lost && (decide (s.low.length = quorum s.cnt) || ob.mates))
  sel_keep : ¬ (finalAt N ≤ s.clk ∧ s.clk - finalAt N ≤ walkLen N ∧ s.won = false ∧ s.sel < ob.winner) →
    x.sel = s.sel ∧ x.sidx = s.sidx
  sel_new : finalAt N ≤ s.clk → s.clk - finalAt N ≤ walkLen N → s.won = false → s.sel < ob.winner →
    x.sel = ob.winner ∧ x.sidx = s.st.length

theorem mergeAll_move (s : St) : MergeAllMove N ob s (mergeMove N D d arr ob s).1 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  unfold mergeMove
  by_cases c0 : s.clk = 0
  · rw [ite_eq_left c0]
    constructor <;> intros <;> first | exact ⟨rfl, rfl⟩ | rfl | assumption | (exfalso; omega) | (left; assumption)
  rw [ite_eq_right c0]
  by_cases c1 : s.clk < 1 + shift N
  · rw [ite_eq_left c1]
    constructor <;> intros <;> first | exact ⟨rfl, rfl⟩ | rfl | assumption | (exfalso; omega) | (left; assumption)
  rw [ite_eq_right c1]
  by_cases c2 : s.clk < verdictAt N
  · rw [ite_eq_left c2]
    dsimp only
    by_cases c3 : (s.clk - (1 + shift N)) / slotLen N = s.rank % 4 ∧
        (s.clk - (1 + shift N)) % slotLen N < 2 * tX N
    · rw [ite_eq_left c3]
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := mergeAll_tour (N := N) (D := D) (d := d) (arr := arr)
        ((s.clk - (1 + shift N)) % slotLen N)
        (if (s.clk - (1 + shift N)) % slotLen N ≤ walkLen N then { s with lost := s.lost || ob.beaten } else s)
      constructor
      · intro h; exact absurd h c0
      · intro _; rw [t1, t2]; split_ifs <;> exact ⟨rfl, rfl⟩
      · intro h; rw [t3]; split_ifs
        · show (s.lost || ob.beaten) = true; rw [h]; rfl
        · exact h
      · intro h; rw [t3] at h; split_ifs at h
        · change (s.lost || ob.beaten) = true at h
          rcases (Bool.or_eq_true_iff).1 h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨by omega, c2, h⟩
        · exact Or.inl h
      · intro _ _ _ h1 h2; rw [t3, ite_eq_left h1]
        show (s.lost || ob.beaten) = true
        rw [h2, Bool.or_true]
      · intro _; rw [t4]; split_ifs <;> rfl
      · intro h; omega
      · intro _; rw [t5, t6]; split_ifs <;> exact ⟨rfl, rfl⟩
      · intro h; omega
    · rw [ite_eq_right c3]
      constructor <;> intros <;> first | exact ⟨rfl, rfl⟩ | rfl | assumption | (exfalso; omega) | (left; assumption)
  rw [ite_eq_right c2]
  by_cases c4 : s.clk = verdictAt N
  · rw [ite_eq_left c4]
    constructor <;> intros <;> first | exact ⟨rfl, rfl⟩ | rfl | assumption | (exfalso; omega) | (left; assumption)
  rw [ite_eq_right c4]
  by_cases c5 : s.won = true ∨ s.clk < finalAt N
  · rw [ite_eq_left c5]
    constructor <;> intros <;> first
      | exact ⟨rfl, rfl⟩ | rfl | assumption | (exfalso; omega) | (left; assumption)
      | (exfalso; rcases c5 with c5 | c5 <;> simp_all; omega)
  rw [ite_eq_right c5]
  by_cases c6 : s.clk < goAt N
  · rw [ite_eq_left c6]
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := mergeAll_tour (N := N) (D := D) (d := d) (arr := arr)
      (s.clk - finalAt N) (if s.clk - finalAt N ≤ walkLen N ∧ s.sel < ob.winner then
        { s with sel := ob.winner, sidx := s.st.length } else s)
    constructor
    · intro h; exact absurd h c0
    · intro _; rw [t1, t2]; split_ifs <;> exact ⟨rfl, rfl⟩
    · intro h; rw [t3]; split_ifs <;> exact h
    · intro h; rw [t3] at h; split_ifs at h <;> exact Or.inl h
    · intro _ h; exact absurd h c2
    · intro _; rw [t4]; split_ifs <;> rfl
    · intro h; exact absurd h c4
    · intro h; rw [t5, t6, ite_eq_right]
      · exact ⟨rfl, rfl⟩
      · intro h1
        refine h ⟨by omega, h1.1, ?_, h1.2⟩
        by_contra h2; exact c5 (Or.inl (Bool.eq_true_of_not_eq_false h2))
    · intro _ h1 _ h2; rw [t5, t6, ite_eq_left ⟨h1, h2⟩]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right c6]
  split_ifs
  all_goals
    constructor <;> intros <;> first | exact ⟨rfl, rfl⟩ | rfl | assumption | (exfalso; omega) | (left; assumption)

/-- outside Build-up and MERGE no round leads into MERGE -/
theorem mergeAll_enter {l : ℕ} {s : St} (h1 : s.ph ≠ .merge) (h2 : (step N D d arr l ob s).1.ph = .merge) :
    s.ph = .build := by
  classical
  by_contra h3
  unfold step at h2
  cases hp : s.ph <;> simp only [hp] at h2
  case merge => exact h1 hp
  case build => exact h3 hp
  case wake =>
    unfold startBlock startGroup at h2
    split_ifs at h2
  case group =>
    have h4 : ∀ x : St, x.ph = .group → ∀ r c, (searchStep N D d arr ob r c x).1.ph = .group := by
      intro x hx r c
      unfold searchStep tour adv back
      split_ifs <;> exact hx
    have h5 : ∀ x : St, x.ph = .group → ∀ c, (followStep N D d arr ob c x).1.ph = .group := by
      intro x hx c
      unfold followStep adv back
      split_ifs <;> exact hx
    unfold groupStep at h2
    dsimp only at h2
    split_ifs at h2 <;> first
      | cases h2
      | (have := h4 _ (by exact hp) _ _ |>.symm.trans h2; cases this)
      | (have := h5 _ (by exact hp) _ |>.symm.trans h2; cases this)
  case idle =>
    unfold idleStep startBlock startGroup at h2
    split_ifs at h2
    change s.ph = _ at h2; rw [hp] at h2; cases h2
  case learn =>
    unfold learnStep at h2
    dsimp only at h2
    split_ifs at h2
  case opt =>
    unfold waitStep at h2
    dsimp only at h2
    split_ifs at h2 <;> first | cases h2 | (change s.ph = _ at h2; rw [hp] at h2; cases h2)
  case pess =>
    unfold waitStep at h2
    dsimp only at h2
    split_ifs at h2 <;> first | cases h2 | (change s.ph = _ at h2; rw [hp] at h2; cases h2)
  case check =>
    unfold checkStep at h2
    dsimp only at h2
    split_ifs at h2
  case done => cases h2
  case halt => cases h2

end state

/-! ## C. All good agents in MERGE -/

section runs
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

/-- what `i` reads off its node in round `u` -/
noncomputable def mergeAllObs (h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents
    = w.team) (e : Run N k w) (u : ℕ) (i : Ag N k) : Obs :=
  obs N (lab h i) (others e u i) (S e u i)

/-- **One good agent in MERGE**, which it starts in round `M` with count `C`; `ℓ` is its last clock there. -/
structure MergeAllRun (h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents
    = w.team) (e : Run N k w) (i : Ag N k) (b : ℕ) (hf : Bool) (M ℓ C : ℕ) : Prop where
  ge : goAt N + tX N ≤ ℓ
  le : ℓ ≤ syncAt N + shift N
  start : Merging N b hf (S e M i)
  zero : (S e M i).lost = false ∧ (S e M i).won = false ∧ (S e M i).sel = 0 ∧ (S e M i).sidx = 0
  fit : ∀ r ≤ ℓ, (S e (M + r) i).ph = .merge ∧ (S e (M + r) i).clk = r ∧ (S e (M + r) i).cnt = C ∧
    TimelineMerge N (S e (M + r) i) ∧
    agentPosition e (M + r) i = timelineSpot w N (agentPosition e M i) (S e (M + r) i).st.length
  next : ∀ r ≤ ℓ, MergeAllMove N (mergeAllObs h e (M + r) i) (S e (M + r) i) (S e (M + r + 1) i)
  ends : ∀ r ≤ ℓ, mergeEnds N (mergeAllObs h e (M + r) i) (S e (M + r) i) ↔ r = ℓ
  left : Left N b hf (S e (M + ℓ + 1) i) ∧ agentPosition e (M + ℓ + 1) i = agentPosition e (M + ℓ) i

/-- the timeline of a half gives such a run -/
theorem mergeAll_run (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    {hf : Bool} {κ ℓ C : ℕ} (H : TimelineHalf e i b hf κ ℓ C) :
    MergeAllRun h e i b hf (halfStart e i b hf + groupLen N + κ + 1) ℓ C := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have ho : timelineOff N hf ≤ halfLen N := by unfold timelineOff; split_ifs <;> omega
  have hκ := H.κ_lt
  have hℓ := H.ℓ_le
  have hℓ' := H.ℓ_ge
  set M := halfStart e i b hf + groupLen N + κ + 1 with hMdef
  have hM : ∀ r, M + r = blockStart e i b + (timelineOff N hf + groupLen N + κ + 1 + r) := fun r => by
    show blockStart e i b + timelineOff N hf + groupLen N + κ + 1 + r = _; omega
  have nxt : ∀ r ≤ ℓ, ∃ a, S e (M + r + 1) i = { (mergeStep N w.D (w.G.degree (agentPosition e (M + r) i))
      ((PortGraph.mask w.G).rev (agentPosition e (M + r) i)) (mergeAllObs h e (M + r) i)
        (S e (M + r) i)).1 with age := a } := by
    intro r hr
    have h1 := (timeline_live_next T hS hi (c := timelineOff N hf + groupLen N + κ + 1 + r) (by omega)).1
    rw [← hM r] at h1
    refine ⟨(S e (M + r) i).age + 1, h1.trans ?_⟩
    unfold timelineRound
    rw [timeline_step_merge (H.merge r hr).1]
    rfl
  refine ⟨hℓ', hℓ, ?_, ?_, ?_, ?_, ?_, H.left.1, H.left.2.2⟩
  · obtain ⟨h1, h2, h3, -⟩ := H.merge 0 (Nat.zero_le _)
    rw [Nat.add_zero] at h1 h2 h3
    refine ⟨h1, h2, ?_, h3⟩
    have h6 := (timeline_live T hS hi (c := timelineOff N hf + groupLen N + κ + 1 + 0) (by omega)).1.blk_eq.1
    rwa [← hM 0] at h6
  · obtain ⟨h1, h2, -, h4, -⟩ := H.build κ le_rfl
    have h5 := (timeline_live_next T hS hi (c := timelineOff N hf + groupLen N + κ) (by omega)).1
    have h6 : blockStart e i b + (timelineOff N hf + groupLen N + κ) = halfStart e i b hf + groupLen N + κ := by
      show _ = blockStart e i b + timelineOff N hf + groupLen N + κ; omega
    rw [h6] at h5
    unfold timelineRound at h5
    rw [timeline_step_build h1] at h5
    unfold buildStep at h5
    dsimp only at h5
    rw [ite_eq_left (h2.trans h4.symm)] at h5
    rw [show M = halfStart e i b hf + groupLen N + κ + 1 from rfl, h5]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro r hr
    obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := H.merge r hr
    have h8 : agentPosition e M i = agentPosition e (halfStart e i b hf + κ) i := H.meet
    rw [h8]
    exact ⟨h1, h2, h5, h6, h7.1⟩
  · intro r hr
    obtain ⟨a, ha⟩ := nxt r hr
    have h1 := mergeAll_move (N := N) (D := w.D) (d := w.G.degree (agentPosition e (M + r) i))
      (arr := (PortGraph.mask w.G).rev (agentPosition e (M + r) i)) (ob := mergeAllObs h e (M + r) i)
      (S e (M + r) i)
    rw [ha]
    unfold mergeStep
    dsimp only
    split_ifs <;> exact ⟨h1.1, h1.2, h1.3, h1.4, h1.5, h1.6, h1.7, h1.8, h1.9⟩
  · intro r hr
    obtain ⟨a, ha⟩ := nxt r hr
    obtain ⟨m1, -, -, -, -, m6, -⟩ := H.merge r hr
    have h1 := (timeline_mergeStep (N := N) (D := w.D) (d := w.G.degree (agentPosition e (M + r) i))
      (arr := (PortGraph.mask w.G).rev (agentPosition e (M + r) i)) (ob := mergeAllObs h e (M + r) i)
      m6).2.2.2.2
    have h2 : (S e (M + r + 1) i).ph = (mergeStep N w.D (w.G.degree (agentPosition e (M + r) i))
      ((PortGraph.mask w.G).rev (agentPosition e (M + r) i)) (mergeAllObs h e (M + r) i)
        (S e (M + r) i)).1.ph := by rw [ha]
    constructor
    · intro h3
      by_contra hne
      have h4 := (H.merge (r + 1) (by omega)).1
      rcases h1 with ⟨-, h5, -⟩ | ⟨h5, -⟩
      · have h6 := h2.trans h5
        rw [show M + r + 1 = halfStart e i b hf + groupLen N + κ + 1 + (r + 1) from rfl, h4] at h6
        split_ifs at h6
      · exact h5 h3
    · intro h3
      subst h3
      rcases h1 with ⟨h5, -⟩ | ⟨-, h5, -⟩
      · exact h5
      · exfalso
        have h6 := h2.trans (h5.trans m1)
        have h7 := H.left.1.1
        change (S e (M + r + 1) i).ph = _ at h7
        rw [h6] at h7
        split_ifs at h7

/-- a good agent is in MERGE only then, up to the end of the MERGE of any good agent -/
theorem mergeAll_only (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    {hf : Bool} {κ ℓ C : ℕ} (H : TimelineHalf e i b hf κ ℓ C) {u : ℕ} (h1 : halfStart e i b hf ≤ u)
    (h2 : u ≤ halfStart e i b hf + walkLen N + 2 * groupLen N + syncAt N) (hp : (S e u i).ph = .merge) :
    ∃ r ≤ ℓ, u = halfStart e i b hf + groupLen N + κ + 1 + r := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have hκ := H.κ_lt
  have hℓ := H.ℓ_le
  have hℓ' := H.ℓ_ge
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h1
  by_cases c1 : x < groupLen N
  · rw [(H.group x c1).1] at hp; cases hp
  by_cases c2 : x < groupLen N + κ + 1
  · have h3 := (H.build (x - groupLen N) (by omega)).1
    rw [show halfStart e i b hf + groupLen N + (x - groupLen N) = halfStart e i b hf + x by omega, hp] at h3
    cases h3
  refine ⟨x - (groupLen N + κ + 1), ?_, by omega⟩
  by_contra c3
  have key : ∀ d, groupLen N + κ + 1 + ℓ + 1 + d ≤ x →
      (S e (halfStart e i b hf + (groupLen N + κ + 1 + ℓ + 1 + d)) i).ph ≠ .merge := by
    intro d
    induction d with
    | zero =>
      intro _ h3
      have h4 := H.left.1.1
      rw [show halfStart e i b hf + groupLen N + κ + 1 + ℓ + 1 =
        halfStart e i b hf + (groupLen N + κ + 1 + ℓ + 1 + 0) by omega, h3] at h4
      split_ifs at h4
    | succ d ih =>
      intro hd h3
      have ho : timelineOff N hf ≤ halfLen N := by unfold timelineOff; split_ifs <;> omega
      have hc : timelineOff N hf + (groupLen N + κ + 1 + ℓ + 1 + d) ≤
          halfLen N + groupLen N + goAt N + 2 + 3 * learnWin N := by omega
      have h4 := (timeline_live_next T hS hi hc).1
      have h5 := (timeline_live T hS hi hc).1.2.2
      have h6 : blockStart e i b + (timelineOff N hf + (groupLen N + κ + 1 + ℓ + 1 + d)) =
          halfStart e i b hf + (groupLen N + κ + 1 + ℓ + 1 + d) := by
        show _ = blockStart e i b + timelineOff N hf + _; omega
      rw [h6] at h4 h5
      have h7 := congrArg St.ph h4
      rw [show halfStart e i b hf + (groupLen N + κ + 1 + ℓ + 1 + d) + 1 =
        halfStart e i b hf + (groupLen N + κ + 1 + ℓ + 1 + (d + 1)) by omega, h3] at h7
      have h8 := mergeAll_enter (ih (by omega)) h7.symm
      have hof : timelineOff N false = 0 := rfl
      have hot : timelineOff N true = halfLen N := rfl
      rcases h5 with ⟨hq, -⟩ | ⟨-, hc', q1, q2, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq | hq, -⟩ | ⟨hq, -⟩ |
        ⟨hq, -⟩ | ⟨hq, -⟩
      · rw [h8] at hq; cases hq
      · generalize (S e (halfStart e i b hf + (groupLen N + κ + 1 + ℓ + 1 + d)) i).h2 = g at hc'
        cases g <;> cases hf <;> omega
      all_goals rw [h8] at hq; cases hq
  exact key (x - (groupLen N + κ + 1 + ℓ + 1)) (by omega)
    (by rwa [show groupLen N + κ + 1 + ℓ + 1 + (x - (groupLen N + κ + 1 + ℓ + 1)) = x by omega])

open Classical in
/-- the good members of the tower on `v` that starts MERGE in round `t` with count `s` -/
noncomputable def mergeAllTower (e : Run N k w) (M C : Ag N k → ℕ) (t s : ℕ) (v : Fin w.n) :
    Finset (Ag N k) :=
  Finset.univ.filter fun j => Good w j ∧ agentPosition e t j = v ∧ M j = t ∧ C j = s

/-- **All good agents in MERGE of one half**, after `Towers`. -/
structure MergeAllSet (h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents
    = w.team) (e : Run N k w) (f b : ℕ) (hf : Bool) (M ℓ C : Ag N k → ℕ) (t s : ℕ) : Prop where
  run : ∀ i, Good w i → MergeAllRun h e i b hf (M i) (ℓ i) (C i)
  near : ∀ i, Good w i → M i < t + shift N ∧ t < M i + shift N
  only : ∀ i, Good w i → ∀ u, t ≤ u → u ≤ t + syncAt N → (S e u i).ph = .merge → ∃ r ≤ ℓ i, u = M i + r
  big : 5 * f + 2 ≤ s
  top : ∃ i, Good w i ∧ M i = t ∧ C i = s
  max : ∀ i, Good w i → C i < s ∨ (C i = s ∧ M i ≤ t)
  size : ∀ i, Good w i → M i = t → C i = s → s ≤ (mergeAllTower e M C t s (agentPosition e t i)).card + f

theorem mergeAll_set (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {hf : Bool} {t s : ℕ}
    (hT : Towers e f b hf t s) : ∃ M ℓ C, MergeAllSet h e f b hf M ℓ C t s := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have H0 : ∀ i : Ag N k, Good w i → ∃ κ ℓ C, TimelineHalf e i b hf κ ℓ C := fun i hi =>
    timeline_half T hS hi hf
  choose! κ ℓ C H using H0
  obtain ⟨hbig, ⟨i0, g0, m0, c0⟩, hmax, hsize⟩ := hT
  have R := fun i hi => mergeAll_run T hS hi (H i hi)
  have ht0 := groupTowers_merging T g0 (H i0 g0) m0
  have hcnt : ∀ i, Good w i → (S e (halfStart e i b hf + groupLen N + κ i + 1) i).cnt = C i := fun i hi =>
    ((R i hi).fit 0 (Nat.zero_le _)).2.2.1
  have hst : ∀ i, Good w i → halfStart e i b hf ≤ halfStart e i0 b hf + walkLen N ∧
      halfStart e i0 b hf ≤ halfStart e i b hf + walkLen N := by
    intro i hi
    obtain ⟨a1, a2⟩ := (timeline_lemma41 T).1 i hi
    obtain ⟨a3, a4⟩ := (timeline_lemma41 T).1 i0 g0
    unfold halfStart blockStart
    omega
  refine ⟨fun i => halfStart e i b hf + groupLen N + κ i + 1, ℓ, C, R, ?_, ?_, hbig, ?_, ?_, ?_⟩
  · intro i hi
    have := hst i hi
    have := (H i hi).κ_lt
    have := (H i0 g0).κ_lt
    omega
  · intro i hi u h1 h2 hp
    have := hst i hi
    have := (H i0 g0).κ_lt
    exact mergeAll_only T hS hi (H i hi) (by omega) (by omega) hp
  · refine ⟨i0, g0, ht0.symm, ?_⟩
    rw [← hcnt i0 g0, ← ht0]; exact c0
  · intro i hi
    have := hmax i hi _ (R i hi).start
    rwa [hcnt i hi] at this
  · intro i hi h1 h2
    have h3 := (R i hi).start
    have h4 := hcnt i hi
    rw [h1] at h3 h4
    refine (hsize i hi h3 (h4.trans h2)).trans (Nat.add_le_add_right (Finset.card_le_card fun j hj => ?_) f)
    obtain ⟨-, a1, a2, a3, a4⟩ := Finset.mem_filter.1 hj
    have h5 := groupTowers_merging T a1 (H j a1) a3
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, a1, a2, h5.symm, ?_⟩
    rw [← hcnt j a1, ← h5]; exact a4

/-! ## D. Who vouches -/

open Classical in
theorem mergeAll_num (e : Run N k w) (u : ℕ) (i : Ag N k) (P : St → Prop) :
    num (others e u i) P = (Finset.univ.filter fun a : Ag N k =>
      (a ≠ i ∧ agentPosition e u a = agentPosition e u i) ∧ P (S e u a)).card := by
  unfold num others
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val, Finset.filter_filter]
  rfl

/-- agents on the node of `i` that show `P` are counted by `i` -/
theorem mergeAll_num_ge {u : ℕ} {i : Ag N k} {P : St → Prop} (A : Finset (Ag N k))
    (hA : ∀ a ∈ A, a ≠ i ∧ agentPosition e u a = agentPosition e u i ∧ P (S e u a)) :
    A.card ≤ num (others e u i) P := by
  classical
  rw [mergeAll_num]
  exact Finset.card_le_card fun a ha =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(hA a ha).1, (hA a ha).2.1⟩, (hA a ha).2.2⟩

/-- among more than `f` agents that show `P` one is good -/
theorem mergeAll_num_good (T : Team N f h e F) {u : ℕ} {i : Ag N k} {P : St → Prop}
    (hn : f + 1 ≤ num (others e u i) P) :
    ∃ a, Good w a ∧ a ≠ i ∧ agentPosition e u a = agentPosition e u i ∧ P (S e u a) := by
  classical
  rw [mergeAll_num] at hn
  have h1 := groupTowers_few T (Finset.univ.filter fun a : Ag N k =>
      (a ≠ i ∧ agentPosition e u a = agentPosition e u i) ∧ P (S e u a))
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.lt_of_add_lt_add_right (n := f)
    (lt_of_lt_of_le (by omega) (hn.trans h1)))
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 ha
  obtain ⟨-, ⟨h4, h5⟩, h6⟩ := Finset.mem_filter.1 h2
  exact ⟨a, h3, h4, h5, h6⟩

open Classical in
/-- all agents on `v` that show the start of MERGE with count `s` in round `t` -/
noncomputable def mergeAllCensus (e : Run N k w) (t s : ℕ) (v : Fin w.n) : Finset (Ag N k) :=
  Finset.univ.filter fun a => agentPosition e t a = v ∧ (S e t a).ph = .merge ∧ (S e t a).clk = 0 ∧
    (S e t a).cnt = s

/-- the label that an agent shows -/
noncomputable def mergeAllName (e : Run N k w) (t : ℕ) (a : Ag N k) : ℕ := (shown e t a).1.getD 0

/-- the `quorum` smallest labels of the tower on `v` -/
noncomputable def mergeAllLow (e : Run N k w) (t s : ℕ) (v : Fin w.n) : List ℕ :=
  (((mergeAllCensus e t s v).val.map (mergeAllName e t)).sort).take (quorum s)

theorem mergeAll_name (T : Team N f h e F) {a : Ag N k} (ha : Good w a) (t : ℕ) :
    mergeAllName e t a = lab h a := by
  show (reportedLabel e t a).getD 0 = _
  rw [T.run.label_true t (T.notMem ha)]; rfl

theorem mergeAll_name_inj (T : Team N f h e F) {a c : Ag N k} (ha : Good w a) (hc : Good w c) {t : ℕ}
    (hac : mergeAllName e t a = mergeAllName e t c) : a = c := by
  rw [mergeAll_name T ha, mergeAll_name T hc] at hac
  exact Fin.cast_injective h (T.inj hac)

/-- what a member of a tower reads in the first round of MERGE -/
theorem mergeAll_obs (T : Team N f h e F) {i : Ag N k} (hi : Good w i) {t s : ℕ} {v : Fin w.n}
    (hv : i ∈ mergeAllCensus e t s v) :
    (mergeAllObs h e t i).low = ((((mergeAllCensus e t s v).val.map (mergeAllName e t)).filter
      (· ≤ mergeAllName e t i)).sort).take (quorum s) ∧
    (mergeAllObs h e t i).rank =
      ((mergeAllCensus e t s v).filter fun x => mergeAllName e t x < mergeAllName e t i).card := by
  classical
  obtain ⟨-, c0, c1, c2, c3⟩ := Finset.mem_filter.1 hv
  rw [mergeAll_name T hi]
  have k1 : ((here e t v).filter fun x => Census (S e t i) x.2) =
      (mergeAllCensus e t s v).val.map (shown e t) := by
    unfold here mergeAllCensus
    rw [Multiset.filter_map, ← Finset.filter_val, Finset.filter_filter]
    unfold Census
    rw [c3]
    congr!
  rw [← c0, ← cons_others, Multiset.filter_cons_of_pos (p := fun x : Option ℕ × St => Census (S e t i) x.2) _
    (show Census (S e t i) (shown e t i).2 from ⟨c1, c2, rfl⟩), c0] at k1
  have k2 : (mergeAllCensus e t s v).val.map (mergeAllName e t) = lab h i ::ₘ
      ((others e t i).filter fun x => Census (S e t i) x.2).map (fun x => x.1.getD 0) := by
    have h1 := congrArg (Multiset.map fun x : Option ℕ × St => x.1.getD 0) k1
    rw [Multiset.map_cons, Multiset.map_map] at h1
    rw [← mergeAll_name T hi t]
    exact h1.symm
  have k3 : ((mergeAllCensus e t s v).val.map (mergeAllName e t)).filter (· ≤ lab h i) =
      lab h i ::ₘ labels (lab h i) (others e t i) (Census (S e t i)) := by
    rw [k2, Multiset.filter_cons_of_pos (p := (· ≤ lab h i)) _ (le_refl (lab h i))]
    unfold labels
    congr!
  constructor
  · rw [k3, ← c3]
    rfl
  · have k4 : (labels (lab h i) (others e t i) (Census (S e t i))).filter (· < lab h i) =
        ((mergeAllCensus e t s v).val.map (mergeAllName e t)).filter (· < lab h i) := by
      have h1 := congrArg (Multiset.filter (· < lab h i)) k3
      rw [Multiset.filter_cons_of_neg (p := (· < lab h i)) _ (lt_irrefl (lab h i)), Multiset.filter_filter] at h1
      rw [← h1]
      exact Multiset.filter_congr fun x _ => ⟨fun h2 => h2.1, fun h2 => ⟨h2, h2.le⟩⟩
    show ((labels (lab h i) (others e t i) (Census (S e t i))).filter (· < lab h i)).card = _
    rw [k4, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
    rfl

section one
variable {i : Ag N k} {b : ℕ} {hf : Bool} {M ℓ C : ℕ}

/-- the list and the rank stay after the first round -/
theorem MergeAllRun.low (R : MergeAllRun h e i b hf M ℓ C) : ∀ r, 1 ≤ r → r ≤ ℓ →
    (S e (M + r) i).low = (mergeAllObs h e M i).low ∧ (S e (M + r) i).rank = (mergeAllObs h e M i).rank := by
  intro r h1
  induction r, h1 using Nat.le_induction with
  | base => intro _; exact (R.next 0 (Nat.zero_le _)).first (R.fit 0 (Nat.zero_le _)).2.1
  | succ r h1 ih =>
    intro h2
    obtain ⟨a1, a2⟩ := ih (by omega)
    obtain ⟨a3, a4⟩ := (R.next r (by omega)).later (by rw [(R.fit r (by omega)).2.1]; omega)
    exact ⟨a3.trans a1, a4.trans a2⟩

theorem MergeAllRun.lost_mono (R : MergeAllRun h e i b hf M ℓ C) {r r' : ℕ} (hr : r ≤ r') (hr' : r' ≤ ℓ)
    (h1 : (S e (M + r) i).lost = true) : (S e (M + r') i).lost = true := by
  induction r', hr using Nat.le_induction with
  | base => exact h1
  | succ r' _ ih => exact (R.next r' (by omega)).lost_keep (ih (by omega))

/-- an agent that has lost was beaten in its tour -/
theorem MergeAllRun.lost_from (R : MergeAllRun h e i b hf M ℓ C) : ∀ r ≤ ℓ, (S e (M + r) i).lost = true →
    ∃ r', 1 + shift N ≤ r' ∧ r' < verdictAt N ∧ (mergeAllObs h e (M + r') i).beaten = true := by
  intro r
  induction r with
  | zero => intro _ h1; rw [Nat.add_zero, R.zero.1] at h1; cases h1
  | succ r ih =>
    intro hr h1
    rcases (R.next r (by omega)).lost_from h1 with h2 | h2
    · exact ih (by omega) h2
    · rw [(R.fit r (by omega)).2.1] at h2
      exact ⟨r, h2⟩

/-- the verdict stays -/
theorem MergeAllRun.won (R : MergeAllRun h e i b hf M ℓ C) {r : ℕ} (hr : r ≤ ℓ) :
    (r ≤ verdictAt N → (S e (M + r) i).won = false) ∧
    (verdictAt N < r → (S e (M + r) i).won = (S e (M + (verdictAt N + 1)) i).won) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨-, a1, -, a2, -⟩ := R.fit r hr
    exact a2.early (by rw [a1]; exact h1)
  · induction r, h1 using Nat.le_induction with
    | base => rfl
    | succ r h1 ih =>
      have h2 : verdictAt N < r := h1
      exact ((R.next r (by omega)).won_keep (by rw [(R.fit r (by omega)).2.1]; omega)).trans (ih (by omega))

/-- the node of an agent in MERGE, from the number of its moves -/
theorem MergeAllRun.spot (R : MergeAllRun h e i b hf M ℓ C) {r j : ℕ} (hr : r ≤ ℓ)
    (hj : timelineMergeLen N r (S e (M + r) i).rank (S e (M + r) i).won (S e (M + r) i).sidx = j) :
    (S e (M + r) i).st.length = j ∧ agentPosition e (M + r) i = timelineSpot w N (agentPosition e M i) j := by
  obtain ⟨-, a1, -, a2, a3⟩ := R.fit r hr
  have h1 := a2.len
  rw [a1, hj] at h1
  exact ⟨h1, a3.trans (by rw [h1])⟩

theorem MergeAllRun.at_home (R : MergeAllRun h e i b hf M ℓ C) {r : ℕ} (hr : r ≤ ℓ)
    (hj : timelineMergeLen N r (S e (M + r) i).rank (S e (M + r) i).won (S e (M + r) i).sidx = 0) :
    (S e (M + r) i).home ∧ agentPosition e (M + r) i = agentPosition e M i := by
  obtain ⟨h1, h2⟩ := R.spot hr hj
  exact ⟨⟨(R.fit r hr).1, List.length_eq_zero_iff.1 h1⟩, h2⟩

/-- who is at home on its node -/
theorem MergeAllRun.home_pos (R : MergeAllRun h e i b hf M ℓ C) {r : ℕ} (hr : r ≤ ℓ)
    (hh : (S e (M + r) i).home) : agentPosition e (M + r) i = agentPosition e M i := by
  rw [(R.fit r hr).2.2.2.2, hh.2]; rfl

end one

section all
variable {b : ℕ} {hf : Bool} {M ℓ C : Ag N k → ℕ} {t s : ℕ}

theorem MergeAllSet.long (X : MergeAllSet h e f b hf M ℓ C t s) {i : Ag N k} (hi : Good w i) :
    goAt N + tX N ≤ ℓ i ∧ verdictAt N + 1 + shift N + 2 * tX N + tX N ≤ ℓ i := by
  have := (X.run i hi).ge
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  omega

/-- a good agent that shows MERGE shows its count and its clock -/
theorem MergeAllSet.witness (X : MergeAllSet h e f b hf M ℓ C t s) {a : Ag N k} (ha : Good w a) {u : ℕ}
    (h1 : t ≤ u) (h2 : u ≤ t + syncAt N) (hp : (S e u a).ph = .merge) :
    u = M a + (S e u a).clk ∧ (S e u a).clk ≤ ℓ a ∧ (S e u a).cnt = C a := by
  obtain ⟨r, hr, rfl⟩ := X.only a ha u h1 h2 hp
  obtain ⟨-, a1, a2, -⟩ := (X.run a ha).fit r hr
  rw [a1]; exact ⟨rfl, hr, a2⟩

theorem mergeAll_tower_iff {v : Fin w.n} {a : Ag N k} : a ∈ mergeAllTower e M C t s v ↔
    Good w a ∧ agentPosition e t a = v ∧ M a = t ∧ C a = s := by
  unfold mergeAllTower
  rw [Finset.mem_filter]; exact ⟨fun x => x.2, fun x => ⟨Finset.mem_univ _, x⟩⟩

theorem mergeAll_census_iff (X : MergeAllSet h e f b hf M ℓ C t s) {v : Fin w.n} {a : Ag N k}
    (ha : Good w a) : a ∈ mergeAllCensus e t s v ↔ a ∈ mergeAllTower e M C t s v := by
  rw [mergeAll_tower_iff]
  unfold mergeAllCensus
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2, h3, h4⟩
    obtain ⟨a1, -, a3⟩ := X.witness ha le_rfl (Nat.le_add_right _ _) h2
    exact ⟨ha, h1, by omega, a3.symm.trans h4⟩
  · rintro ⟨-, h1, h2, h3⟩
    obtain ⟨a1, a2, a3, -⟩ := (X.run a ha).fit 0 (Nat.zero_le _)
    rw [Nat.add_zero, h2] at a1 a2 a3
    exact ⟨Finset.mem_univ _, h1, a1, a2, a3.trans h3⟩

/-- a tower and what its census can hold -/
theorem mergeAll_sizes (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s) {v : Fin w.n}
    (hv : (mergeAllTower e M C t s v).Nonempty) :
    mergeAllTower e M C t s v ⊆ mergeAllCensus e t s v ∧
    s ≤ (mergeAllTower e M C t s v).card + f ∧
    (mergeAllCensus e t s v).card ≤ (mergeAllTower e M C t s v).card + f := by
  classical
  refine ⟨fun a ha => (mergeAll_census_iff X (mergeAll_tower_iff.1 ha).1).2 ha, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hv
    obtain ⟨h1, h2, h3, h4⟩ := mergeAll_tower_iff.1 ha
    have h5 := X.size a h1 h3 h4
    rwa [h2] at h5
  · refine (groupTowers_few T _).trans (Nat.add_le_add_right (Finset.card_le_card fun a ha => ?_) f)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    exact (mergeAll_census_iff X h2).1 h1

/-- the member sees at least `quorum` labels up to its own -/
def MergeAllFull (e : Run N k w) (t s : ℕ) (v : Fin w.n) (a : Ag N k) : Prop :=
  quorum s ≤ ((mergeAllCensus e t s v).filter fun x => mergeAllName e t x ≤ mergeAllName e t a).card

/-- the rank and the list of a member of a tower -/
theorem mergeAll_regs (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s) {v : Fin w.n}
    {a : Ag N k} (ha : a ∈ mergeAllTower e M C t s v) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ ℓ a) :
    (S e (t + r) a).rank =
      ((mergeAllCensus e t s v).filter fun x => mergeAllName e t x < mergeAllName e t a).card ∧
    ((S e (t + r) a).upper ↔ MergeAllFull e t s v a) ∧
    ((S e (t + r) a).upper → (S e (t + r) a).low = mergeAllLow e t s v) := by
  classical
  obtain ⟨g, -, hM, hC⟩ := mergeAll_tower_iff.1 ha
  obtain ⟨a1, a2⟩ := mergeAll_obs T g ((mergeAll_census_iff X g).2 ha)
  obtain ⟨a3, a4⟩ := (X.run a g).low r h1 h2
  have a5 := ((X.run a g).fit r h2).2.2.1
  rw [hM] at a3 a4 a5
  have hu : (S e (t + r) a).upper ↔ MergeAllFull e t s v a := by
    unfold St.upper MergeAllFull
    rw [a3, a1, a5, hC, List.length_take, Multiset.length_sort, Multiset.filter_map, Multiset.card_map,
      ← Finset.filter_val, Finset.card_val]
    exact ⟨fun x => by rw [← x]; exact Nat.min_le_right _ _, fun x => Nat.min_eq_left x⟩
  refine ⟨a4.trans a2, hu, fun h3 => ?_⟩
  rw [a3, a1]
  refine mergeAll_take _ _ _ ?_
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
  exact hu.1 h3

/-- **Up to its verdict a tower always has `quorum` good members at home that show its list.** -/
theorem mergeAll_vouch (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s) {v : Fin w.n}
    (hv : (mergeAllTower e M C t s v).Nonempty) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ verdictAt N) :
    ∃ A ⊆ mergeAllTower e M C t s v, quorum s ≤ A.card ∧ ∀ a ∈ A, (S e (t + r) a).home ∧
      (S e (t + r) a).cnt = s ∧ (S e (t + r) a).clk = r ∧ (S e (t + r) a).upper ∧
      (S e (t + r) a).low = mergeAllLow e t s v ∧ agentPosition e (t + r) a = v := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  obtain ⟨c1, c2, c3⟩ := mergeAll_sizes T X hv
  refine ⟨_, Finset.filter_subset _ _, mergeAll_count _ _ c1 (mergeAllName e t) (fun a ha c hc hac =>
    mergeAll_name_inj T (mergeAll_tower_iff.1 ha).1 (mergeAll_tower_iff.1 hc).1 hac) c3 c2 X.big
    ((r - (1 + shift N)) / slotLen N), fun a ha => ?_⟩
  obtain ⟨ha, h3, h4⟩ := Finset.mem_filter.1 ha
  obtain ⟨g, hp, hM, hC⟩ := mergeAll_tower_iff.1 ha
  have hl : r ≤ ℓ a := by have := (X.long g).2; omega
  obtain ⟨r1, r2, r3⟩ := mergeAll_regs T X ha h1 hl
  have hf1 := (X.run a g).fit r hl
  have hf2 := (X.run a g).at_home hl (by
    rw [((X.run a g).won hl).1 h2, hM, r1]
    unfold timelineMergeLen
    split_ifs with q1 q2 q3 q4 q5
    · rfl
    · exact absurd q3.1.symm h4
    · rfl
    · rfl
    · exact absurd (Or.inr (by omega)) q4
    · exact absurd (Or.inr (by omega)) q4)
  rw [hM] at hf1 hf2
  exact ⟨hf2.1, hf1.2.2.1.trans hC, hf1.2.1, r2.2 h3, r3 (r2.2 h3), hf2.2.trans hp⟩

/-- **Two towers never have the same list**: a good label occurs on one node, so each entry is forged on one
of the two nodes, and there are fewer than `quorum` forgers. -/
theorem mergeAll_low_ne (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s) {u v : Fin w.n}
    (huv : u ≠ v) (hu : (mergeAllTower e M C t s u).Nonempty) :
    mergeAllLow e t s u ≠ mergeAllLow e t s v := by
  classical
  intro heq
  have hq := mergeAll_quorum X.big le_rfl
  obtain ⟨a1, a2, -⟩ := mergeAll_sizes T X hu
  have hlen : (mergeAllLow e t s u).length = quorum s := by
    unfold mergeAllLow
    rw [List.length_take, Multiset.length_sort, Multiset.card_map, Finset.card_val]
    refine Nat.min_eq_left (le_trans ?_ (Finset.card_le_card a1))
    have := X.big
    unfold quorum; omega
  have hle : ∀ x, ((mergeAllLow e t s x : List ℕ) : Multiset ℕ) ≤
      (mergeAllCensus e t s x).val.map (mergeAllName e t) := by
    intro x
    conv_rhs => rw [← Multiset.sort_eq ((mergeAllCensus e t s x).val.map (mergeAllName e t)) (· ≤ ·)]
    exact Multiset.coe_le.2 (List.take_sublist _ _).subperm
  -- the labels of the good members
  let G := fun x => (mergeAllTower e M C t s x).image (mergeAllName e t)
  let Bad := fun x => (mergeAllCensus e t s x).filter fun a => mergeAllName e t a ∉ G x
  have hbad : ∀ x, (((mergeAllLow e t s x : List ℕ) : Multiset ℕ).filter fun l => l ∉ G x).card ≤ (Bad x).card := by
    intro x
    refine (Multiset.card_le_card (Multiset.filter_le_filter _ (hle x))).trans (le_of_eq ?_)
    rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
    rfl
  have hng : ∀ x, ∀ a ∈ Bad x, ¬ Good w a := by
    intro x a ha g
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 ha
    exact b2 (Finset.mem_image_of_mem _ ((mergeAll_census_iff X g).1 b1))
  have hdisj : Disjoint (Bad u) (Bad v) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have b1 := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2.1
    have b2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2.1
    exact huv (b1.symm.trans b2)
  have hf1 : (Bad u).card + (Bad v).card ≤ f := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have h1 := groupTowers_few T (Bad u ∪ Bad v)
    have h2 : ((Bad u ∪ Bad v).filter fun j => Good w j) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun a ha => ?_
      rcases Finset.mem_union.1 ha with ha | ha
      · exact hng u a ha
      · exact hng v a ha
    rw [h2, Finset.card_empty] at h1
    omega
  have hG : ∀ l, l ∈ G u → l ∉ G v := by
    intro l h1 h2
    obtain ⟨x, hx, hxl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, hy, hyl⟩ := Finset.mem_image.1 h2
    obtain ⟨gx, px, -⟩ := mergeAll_tower_iff.1 hx
    obtain ⟨gy, py, -⟩ := mergeAll_tower_iff.1 hy
    have := mergeAll_name_inj T gx gy (hxl.trans hyl.symm)
    subst this
    exact huv (px.symm.trans py)
  have h1 := hbad u
  have h2 := hbad v
  rw [← heq] at h2
  have h3 := congrArg Multiset.card (Multiset.filter_add_not (fun l => l ∉ G u)
    ((mergeAllLow e t s u : List ℕ) : Multiset ℕ))
  rw [Multiset.card_add, Multiset.coe_card, hlen] at h3
  have h4 : (((mergeAllLow e t s u : List ℕ) : Multiset ℕ).filter fun l => ¬ l ∉ G u).card ≤
      (((mergeAllLow e t s u : List ℕ) : Multiset ℕ).filter fun l => l ∉ G v).card :=
    Multiset.card_le_card (Multiset.monotone_filter_right _ fun l hl => hG l (not_not.1 hl))
  omega

/-! ## E. One tower wins -/

/-- the tower on `v` has the smallest list -/
structure MergeAllBest (e : Run N k w) (M C : Ag N k → ℕ) (t s : ℕ) (v : Fin w.n) : Prop where
  ne : (mergeAllTower e M C t s v).Nonempty
  lt : ∀ u, (mergeAllTower e M C t s u).Nonempty → u ≠ v → mergeAllLow e t s v < mergeAllLow e t s u

theorem mergeAll_best (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s) :
    ∃ v, MergeAllBest e M C t s v := by
  classical
  obtain ⟨i, g, h1, h2⟩ := X.top
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun v => (mergeAllTower e M C t s v).Nonempty) (mergeAllLow e t s)
    ⟨agentPosition e t i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i, mergeAll_tower_iff.2 ⟨g, rfl, h1, h2⟩⟩⟩
  exact ⟨v, (Finset.mem_filter.1 hv).2, fun u hu huv =>
    lt_of_le_of_ne (hmin u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩))
      (mergeAll_low_ne T X (Ne.symm huv) (Finset.mem_filter.1 hv).2)⟩

/-- in the round of the verdict every agent is at home -/
theorem MergeAllRun.verdict_home {i : Ag N k} {M ℓ C : ℕ} (R : MergeAllRun h e i b hf M ℓ C) :
    verdictAt N ≤ ℓ ∧ (S e (M + verdictAt N) i).home ∧
      agentPosition e (M + verdictAt N) i = agentPosition e M i := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  have hl : verdictAt N ≤ ℓ := by have := R.ge; omega
  refine ⟨hl, R.at_home hl ?_⟩
  unfold timelineMergeLen
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inr (by omega))]

variable {v : Fin w.n}

/-- **No member of the best tower is ever beaten**: each clause needs a good witness. -/
theorem mergeAll_unbeaten (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {i : Ag N k} (hi : i ∈ mergeAllTower e M C t s v) {r : ℕ} (h1 : 1 ≤ r)
    (h2 : r ≤ verdictAt N) : (mergeAllObs h e (t + r) i).beaten = false := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  obtain ⟨g, hp, hM, hC⟩ := mergeAll_tower_iff.1 hi
  have hl : r ≤ ℓ i := by have := (X.long g).2; omega
  obtain ⟨-, f2, f3, -⟩ := (X.run i g).fit r hl
  rw [hM] at f2 f3
  refine decide_eq_false ?_
  unfold Beaten
  rw [f2, f3, hC]
  rintro (⟨c, hc, hq⟩ | ⟨m, hm, hq⟩ | ⟨hu, K, hK, hq⟩)
  · obtain ⟨a, ga, -, -, q1, q2⟩ := mergeAll_num_good T ((mergeAll_quorum X.big hc.le).trans hq)
    have h3 := X.witness ga (u := t + r) (by omega) (by omega) q1.1
    have h4 := X.max a ga
    omega
  · obtain ⟨a, ga, -, -, q1, q2, q3⟩ := mergeAll_num_good T ((mergeAll_quorum X.big le_rfl).trans hq)
    have h3 := X.witness ga (u := t + r) (by omega) (by omega) q1.1
    have h4 := X.max a ga
    omega
  · obtain ⟨a, ga, -, -, q1, q2, q3, q4, q5⟩ :=
      mergeAll_num_good T ((mergeAll_quorum X.big le_rfl).trans hq)
    have h3 := X.witness ga (u := t + r) (by omega) (by omega) q1.1
    have h4 : a ∈ mergeAllTower e M C t s (agentPosition e t a) :=
      mergeAll_tower_iff.2 ⟨ga, rfl, by omega, by omega⟩
    have h5 := (mergeAll_regs T X h4 h1 (by omega)).2.2 q4
    rw [(mergeAll_regs T X hi h1 hl).2.2 hu, ← q5, h5] at hK
    by_cases h6 : agentPosition e t a = v
    · rw [h6] at hK; exact lt_irrefl _ hK
    · exact lt_asymm hK (B.lt _ ⟨a, h4⟩ h6)

theorem mergeAll_not_lost (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {i : Ag N k} (hi : i ∈ mergeAllTower e M C t s v) :
    (S e (t + verdictAt N) i).lost = false := by
  obtain ⟨g, hp, hM, hC⟩ := mergeAll_tower_iff.1 hi
  by_contra h1
  have R := X.run i g
  rw [hM] at R
  obtain ⟨r, h2, h3, h4⟩ := R.lost_from _ R.verdict_home.1 (Bool.eq_true_of_not_eq_false h1)
  rw [mergeAll_unbeaten T X B hi (by omega) h3.le] at h4
  cases h4

/-- **The best tower wins.** -/
theorem mergeAll_win (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {i : Ag N k} (hi : i ∈ mergeAllTower e M C t s v) :
    (S e (t + (verdictAt N + 1)) i).won = true := by
  classical
  obtain ⟨g, hp, hM, hC⟩ := mergeAll_tower_iff.1 hi
  have R := X.run i g
  rw [hM] at R
  obtain ⟨hl, hh, hpos⟩ := R.verdict_home
  obtain ⟨-, f2, f3, -⟩ := R.fit _ hl
  have hv1 : 1 ≤ verdictAt N := by unfold verdictAt; omega
  have h1 := (R.next _ hl).won_new f2
  rw [← Nat.add_assoc, h1, mergeAll_not_lost T X B hi]
  by_cases hu : (S e (t + verdictAt N) i).upper
  · rw [decide_eq_true (show _ = _ from hu)]; rfl
  · have h2 : (mergeAllObs h e (t + verdictAt N) i).mates = true := by
      refine decide_eq_true ?_
      obtain ⟨A, hA, hq, hAP⟩ := mergeAll_vouch T X B.ne hv1 le_rfl
      rw [f2, f3, hC]
      refine hq.trans (mergeAll_num_ge A fun a ha => ?_)
      obtain ⟨q1, q2, q3, q4, -, q6⟩ := hAP a ha
      refine ⟨fun h3 => hu (h3 ▸ q4), ?_, q1, q2, q3, q4, mergeAll_not_lost T X B (hA ha)⟩
      rw [q6, hpos, hp]
    rw [h2, Bool.or_true]; rfl

/-- **Every other good agent with the full list, or of another round or size, is beaten in its tour**, at
the latest when it stands on the node of the best tower. -/
theorem mergeAll_lost (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {i : Ag N k} (g : Good w i) (hn : i ∉ mergeAllTower e M C t s v)
    (hup : M i = t → C i = s → MergeAllFull e t s (agentPosition e t i) i) :
    (S e (M i + verdictAt N) i).lost = true := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  have R := X.run i g
  obtain ⟨j, hj, hjv⟩ := timelineSpot_visits T.conn T.size (agentPosition e (M i) i) v
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (mergeAllObs h e (M i) i).rank % 4 := ⟨_, rfl⟩
  have hσ4 : σ < 4 := by omega
  have hsl : σ * slotLen N ≤ 3 * slotLen N := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨r, hr⟩ : ∃ r, r = 1 + shift N + (j + σ * slotLen N) := ⟨_, rfl⟩
  have hsub : r - (1 + shift N) = j + σ * slotLen N := by omega
  have hdiv : (r - (1 + shift N)) / slotLen N = σ := by
    rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (r - (1 + shift N)) % slotLen N = j := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hrv : r < verdictAt N := by omega
  have hl := R.verdict_home.1
  obtain ⟨-, f2, f3, -⟩ := R.fit r (by omega)
  have hrank := (R.low r (by omega) (by omega)).2
  have hpos : agentPosition e (M i + r) i = v := by
    refine (R.spot (by omega) ?_).2.trans hjv
    rw [hrank]
    unfold timelineMergeLen
    rw [ite_eq_right (by omega), ite_eq_left hrv, hdiv, hmod, ite_eq_left ⟨hσ, by omega⟩]
    unfold timelineTour
    rw [ite_eq_left hj]
  obtain ⟨hn1, hn2⟩ := X.near i g
  obtain ⟨r', hr'⟩ : ∃ r', M i + r = t + r' := ⟨M i + r - t, by omega⟩
  obtain ⟨A, hA, hq, hAP⟩ := mergeAll_vouch T X B.ne (r := r') (by omega) (by omega)
  have hne : ∀ a ∈ A, a ≠ i ∧ agentPosition e (M i + r) a = agentPosition e (M i + r) i := fun a ha =>
    ⟨fun h3 => hn (h3 ▸ hA ha), by rw [hpos, hr']; exact (hAP a ha).2.2.2.2.2⟩
  have hb : (mergeAllObs h e (M i + r) i).beaten = true := by
    refine decide_eq_true ?_
    unfold Beaten
    rw [f2, f3]
    rcases X.max i g with hlt | ⟨hCi, hle⟩
    · refine Or.inl ⟨s, hlt, hq.trans (mergeAll_num_ge A fun a ha => ⟨(hne a ha).1, (hne a ha).2, ?_⟩)⟩
      rw [hr']; exact ⟨(hAP a ha).1, (hAP a ha).2.1⟩
    · rw [hCi]
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · refine Or.inr (Or.inl ⟨r', by omega,
          hq.trans (mergeAll_num_ge A fun a ha => ⟨(hne a ha).1, (hne a ha).2, ?_⟩)⟩)
        rw [hr']; exact ⟨(hAP a ha).1, (hAP a ha).2.1, (hAP a ha).2.2.1⟩
      · obtain rfl : r = r' := by omega
        have hi : i ∈ mergeAllTower e M C t s (agentPosition e t i) := mergeAll_tower_iff.2 ⟨g, rfl, heq, hCi⟩
        have hiv : agentPosition e t i ≠ v := fun h3 => hn (by rw [h3] at hi; exact hi)
        obtain ⟨-, r2, r3⟩ := mergeAll_regs T X hi (r := r) (by omega) (by omega)
        have hu := r2.2 (hup heq hCi)
        rw [hr']
        refine Or.inr (Or.inr ⟨hu, mergeAllLow e t s v, by rw [r3 hu]; exact B.lt _ ⟨i, hi⟩ hiv,
          hq.trans (mergeAll_num_ge A fun a ha => ?_)⟩)
        have h5 := hne a ha
        rw [hr'] at h5
        obtain ⟨q1, q2, q3, q4, q5, -⟩ := hAP a ha
        exact ⟨h5.1, h5.2, q1, q2, q3, q4, q5⟩
  refine R.lost_mono (r := r + 1) (by omega) hl ((R.next r (by omega)).lost_new ?_ ?_ ?_ ?_ hb)
  · rw [f2]; omega
  · rw [f2]; exact hrv
  · rw [f2, hdiv, hrank]; exact hσ
  · rw [f2, hmod]; exact hj

/-- **No other good agent ever says that it has won.** -/
theorem mergeAll_lose (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {i : Ag N k} (g : Good w i) (hn : i ∉ mergeAllTower e M C t s v) {r : ℕ}
    (hr : r ≤ ℓ i) : (S e (M i + r) i).won = false := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  have R := X.run i g
  rcases Nat.lt_or_ge (verdictAt N) r with h1 | h1
  swap
  · exact (R.won hr).1 h1
  rw [(R.won hr).2 h1]
  obtain ⟨hl, hh, hpos⟩ := R.verdict_home
  obtain ⟨-, f2, f3, -⟩ := R.fit _ hl
  rw [← Nat.add_assoc, (R.next _ hl).won_new f2]
  by_cases hup : M i = t → C i = s → MergeAllFull e t s (agentPosition e t i) i
  · rw [mergeAll_lost T X B g hn hup]; rfl
  · obtain ⟨hM, hup⟩ := Classical.not_imp.1 hup
    obtain ⟨hC, hup⟩ := Classical.not_imp.1 hup
    have hi : i ∈ mergeAllTower e M C t s (agentPosition e t i) := mergeAll_tower_iff.2 ⟨g, rfl, hM, hC⟩
    rw [hM] at f2 f3 hh hpos ⊢
    have h2 : ¬ (S e (t + verdictAt N) i).upper := fun h3 =>
      hup ((mergeAll_regs T X hi (by omega) hl).2.1.1 h3)
    have h3 : (mergeAllObs h e (t + verdictAt N) i).mates = false := by
      refine decide_eq_false ?_
      rw [f2, f3, hC]
      intro hq
      obtain ⟨a, ga, -, q0, q1, q2, q3, q4, q5⟩ :=
        mergeAll_num_good T ((mergeAll_quorum X.big le_rfl).trans hq)
      have h4 := X.witness ga (u := t + verdictAt N) (by omega) (by omega) q1.1
      have hMa : M a = t := by omega
      have h6 := (X.run a ga).verdict_home.2.2
      rw [hMa, q0, hpos] at h6
      have ha : a ∈ mergeAllTower e M C t s (agentPosition e t i) :=
        mergeAll_tower_iff.2 ⟨ga, h6.symm, hMa, by omega⟩
      have h7 := mergeAll_lost T X B ga (fun h8 => hn (mergeAll_tower_iff.2
        ⟨g, h6.trans (mergeAll_tower_iff.1 h8).2.1, hM, hC⟩)) (fun _ _ => by
          rw [← h6]; exact (mergeAll_regs T X ha (by omega) (by omega)).2.1.1 q4)
      rw [hMa, q5] at h7
      cases h7
    rw [h3, decide_eq_false (show ¬ _ = _ from h2), Bool.or_false, Bool.and_false]

/-- a good agent that says that it has won is in the best tower -/
theorem mergeAll_won (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {a : Ag N k} (ga : Good w a) {u : ℕ} (h1 : t ≤ u) (h2 : u ≤ t + syncAt N)
    (hp : (S e u a).ph = .merge) (hw : (S e u a).won = true) : a ∈ mergeAllTower e M C t s v := by
  by_contra hn
  obtain ⟨r, hr, rfl⟩ := X.only a ga u h1 h2 hp
  rw [mergeAll_lose T X B ga hn hr] at hw
  cases hw

/-- **The winners stay at home and leave MERGE with clock `syncAt`.** -/
theorem mergeAll_stay (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {a : Ag N k} (ha : a ∈ mergeAllTower e M C t s v) : ℓ a = syncAt N ∧
    ∀ r, verdictAt N < r → r ≤ syncAt N → (S e (t + r) a).ph = .merge ∧ (S e (t + r) a).won = true ∧
      (S e (t + r) a).cnt = s ∧ (S e (t + r) a).clk = r ∧ agentPosition e (t + r) a = v := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  obtain ⟨g, hp, hM, hC⟩ := mergeAll_tower_iff.1 ha
  have R := X.run a g
  rw [hM] at R
  have hge := R.ge
  have hw : ∀ r, verdictAt N < r → r ≤ ℓ a → (S e (t + r) a).won = true := fun r h1 h2 =>
    ((R.won h2).2 h1).trans (mergeAll_win T X B ha)
  have hℓ : ℓ a = syncAt N := by
    have h1 := (R.ends _ le_rfl).2 rfl
    unfold mergeEnds at h1
    rw [ite_eq_left (hw _ (by omega) le_rfl), (R.fit _ le_rfl).2.1] at h1
    exact h1
  refine ⟨hℓ, fun r h1 h2 => ?_⟩
  have h3 : r ≤ ℓ a := by omega
  obtain ⟨f1, f2, f3, -⟩ := R.fit r h3
  refine ⟨f1, hw r h1 h3, f3.trans hC, f2, (R.at_home h3 ?_).2.trans hp⟩
  rw [hw r h1 h3]
  unfold timelineMergeLen
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inl rfl)]

/-! ## F. The others go to the winner -/

/-- a size that is vouched for is at most `winner` -/
theorem mergeAll_winner_ge {l c : ℕ} {o : Multiset (Option ℕ × St)} {x : St} (hc : 0 < c)
    (hq : quorum c ≤ num o fun x => x.ph = .merge ∧ x.won = true ∧ x.cnt = c) :
    c ≤ (obs N l o x).winner := by
  classical
  have h1 : 0 < num o fun x => x.ph = .merge ∧ x.won = true ∧ x.cnt = c :=
    lt_of_lt_of_le (by unfold quorum; omega) hq
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 h1
  obtain ⟨h2, h4⟩ := (@Multiset.mem_filter _ _ (Classical.decPred _) _ _).1 hy
  have h3 := h4.2.2
  exact Multiset.le_sup (Multiset.mem_filter.2 ⟨Multiset.mem_map.2 ⟨y, h2, h3⟩, hq⟩)

theorem mergeAll_winner_le {l m : ℕ} {o : Multiset (Option ℕ × St)} {x : St}
    (H : ∀ c, m < c → ¬ quorum c ≤ num o fun x => x.ph = .merge ∧ x.won = true ∧ x.cnt = c) :
    (obs N l o x).winner ≤ m := by
  classical
  refine Multiset.sup_le.2 fun c hc => ?_
  by_contra h1
  exact H c (not_le.1 h1) (Multiset.mem_filter.1 hc).2

/-- **After the verdict `winner` is `s` on the node of the best tower and smaller elsewhere.** -/
theorem mergeAll_winner (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {i : Ag N k} (hn : i ∉ mergeAllTower e M C t s v) {u : ℕ}
    (h1 : t + verdictAt N < u) (h2 : u ≤ t + syncAt N) :
    (agentPosition e u i = v → (mergeAllObs h e u i).winner = s) ∧
    (agentPosition e u i ≠ v → (mergeAllObs h e u i).winner < s) := by
  classical
  have hs := X.big
  have key : ∀ c, s ≤ c → quorum c ≤ num (others e u i)
      (fun x => x.ph = .merge ∧ x.won = true ∧ x.cnt = c) → c = s ∧ agentPosition e u i = v := by
    intro c hc hq
    obtain ⟨a, ga, -, q0, q1, q2, q3⟩ := mergeAll_num_good T ((mergeAll_quorum X.big hc).trans hq)
    have ha := mergeAll_won T X B ga (by omega) h2 q1 q2
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ u by omega)
    obtain ⟨-, -, b1, -, b2⟩ := (mergeAll_stay T X B ha).2 r (by omega) (by omega)
    exact ⟨q3.symm.trans b1, q0.symm.trans b2⟩
  constructor
  · intro hp
    refine le_antisymm (mergeAll_winner_le fun c hc hq => ?_) (mergeAll_winner_ge (by omega) ?_)
    · have := (key c hc.le hq).1; omega
    · obtain ⟨-, h3, -⟩ := mergeAll_sizes T X B.ne
      refine le_trans (show quorum s ≤ (mergeAllTower e M C t s v).card by unfold quorum; omega)
        (mergeAll_num_ge _ fun a ha => ?_)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ u by omega)
      obtain ⟨b1, b2, b3, -, b4⟩ := (mergeAll_stay T X B ha).2 r (by omega) (by omega)
      exact ⟨fun h4 => hn (h4 ▸ ha), b4.trans hp.symm, b1, b2, b3⟩
  · intro hp
    refine Nat.lt_of_le_pred (by omega) (mergeAll_winner_le fun c hc hq => hp (key c ?_ hq).2)
    have h4 : Nat.pred s = s - 1 := rfl
    omega

/-- before the last tour no size is selected -/
theorem MergeAllRun.sel_zero {i : Ag N k} {M ℓ C : ℕ} (R : MergeAllRun h e i b hf M ℓ C) :
    ∀ r ≤ finalAt N, (S e (M + r) i).sel = 0 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  have hge := R.ge
  intro r
  induction r with
  | zero => intro _; exact R.zero.2.2.1
  | succ r ih =>
    intro hr
    refine ((R.next r (by omega)).sel_keep ?_).1.trans (ih (by omega))
    rw [(R.fit r (by omega)).2.1]; omega

/-- **The last tour** -/
theorem mergeAll_sel (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {i : Ag N k} (g : Good w i) (hn : i ∉ mergeAllTower e M C t s v) :
    ∀ j ≤ walkLen N + 1, (S e (M i + (finalAt N + j)) i).sel ≤ s ∧
      ((S e (M i + (finalAt N + j)) i).sel = s → timelineSpot w N (agentPosition e (M i) i)
        (S e (M i + (finalAt N + j)) i).sidx = v) ∧
      ∀ j' < j, timelineSpot w N (agentPosition e (M i) i) j' = v →
        (S e (M i + (finalAt N + j)) i).sel = s := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  have R := X.run i g
  have hge := R.ge
  have hs := X.big
  obtain ⟨hn1, hn2⟩ := X.near i g
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.add_zero, R.sel_zero _ le_rfl]
    exact ⟨Nat.zero_le _, fun h1 => by omega, fun j' hj' => by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have hr : finalAt N + j ≤ ℓ i := by omega
    have hw := mergeAll_lose T X B g hn hr
    obtain ⟨hlen, hpos⟩ := R.spot (j := j) hr (by
      rw [hw]
      unfold timelineMergeLen timelineTour
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp), ite_eq_left (by omega),
        ite_eq_left (by omega)]
      omega)
    obtain ⟨w1, w2⟩ := mergeAll_winner T X B hn (u := M i + (finalAt N + j)) (by omega) (by omega)
    have hclk := (R.fit _ hr).2.1
    have hnx := R.next _ hr
    rw [show M i + (finalAt N + (j + 1)) = M i + (finalAt N + j) + 1 by omega]
    by_cases hlt : (S e (M i + (finalAt N + j)) i).sel < (mergeAllObs h e (M i + (finalAt N + j)) i).winner
    · obtain ⟨a1, a2⟩ := hnx.sel_new (by omega) (by omega) hw hlt
      rw [a1, a2, hlen, ← hpos]
      by_cases hv : agentPosition e (M i + (finalAt N + j)) i = v
      · rw [w1 hv]; exact ⟨le_rfl, fun _ => hv, fun _ _ _ => rfl⟩
      · have h3 := w2 hv
        refine ⟨h3.le, fun h4 => by omega, fun j' hj' h4 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with h5 | rfl
        · have := i3 j' h5 h4; omega
        · exact absurd (hpos.trans h4) hv
    · obtain ⟨a1, a2⟩ := hnx.sel_keep fun h3 => hlt h3.2.2.2
      rw [a1, a2]
      refine ⟨i1, i2, fun j' hj' h4 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with h5 | rfl
      · exact i3 j' h5 h4
      · rw [w1 (hpos.trans h4)] at hlt; omega

/-- **The walk to the winner**: after it each other good agent has the size `s` and stands on `v`. -/
theorem mergeAll_arrive (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {i : Ag N k} (g : Good w i) (hn : i ∉ mergeAllTower e M C t s v) {r : ℕ}
    (h1 : goAt N + tX N ≤ r) (h2 : r ≤ ℓ i) :
    (S e (M i + r) i).sel = s ∧ agentPosition e (M i + r) i = v := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  have R := X.run i g
  have key : ∀ r, finalAt N + (walkLen N + 1) ≤ r → r ≤ ℓ i → (S e (M i + r) i).sel = s ∧
      timelineSpot w N (agentPosition e (M i) i) (S e (M i + r) i).sidx = v := by
    intro r h3
    induction r, h3 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨-, a1, a2⟩ := mergeAll_sel T X B g hn (walkLen N + 1) le_rfl
      obtain ⟨j, hj, hjv⟩ := timelineSpot_visits T.conn T.size (agentPosition e (M i) i) v
      have h4 := a2 j (by omega) hjv
      exact ⟨h4, a1 h4⟩
    | succ r h3 ih =>
      intro h4
      obtain ⟨a1, a2⟩ := (R.next r (by omega)).sel_keep (by rw [(R.fit r (by omega)).2.1]; omega)
      rw [show M i + (r + 1) = M i + r + 1 by omega, a1, a2]
      exact ih (by omega)
  obtain ⟨h3, h4⟩ := key r (by omega) h2
  have h5 := (R.fit r h2).2.2.2.1.sidx
  refine ⟨h3, (R.spot (j := (S e (M i + r) i).sidx) h2 ?_).2.trans h4⟩
  rw [mergeAll_lose T X B g hn h2]
  unfold timelineMergeLen
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp; omega),
    ite_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- **All leave in one round**, that of the winners. -/
theorem mergeAll_leave (T : Team N f h e F) (X : MergeAllSet h e f b hf M ℓ C t s)
    (B : MergeAllBest e M C t s v) {i : Ag N k} (g : Good w i) : M i + ℓ i = t + syncAt N := by
  classical
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  by_cases hi : i ∈ mergeAllTower e M C t s v
  · rw [(mergeAll_stay T X B hi).1, (mergeAll_tower_iff.1 hi).2.2.1]
  have R := X.run i g
  have hge := R.ge
  have hs := X.big
  obtain ⟨hn1, hn2⟩ := X.near i g
  rcases Nat.lt_trichotomy (M i + ℓ i) (t + syncAt N) with hl | hl | hl
  · exfalso
    have h1 := (R.ends _ le_rfl).2 rfl
    unfold mergeEnds at h1
    rw [ite_eq_right (by rw [mergeAll_lose T X B g hi le_rfl]; exact Bool.false_ne_true),
      (R.fit _ le_rfl).2.1] at h1
    obtain ⟨-, h1 | h1⟩ := h1
    · obtain ⟨-, h2⟩ := of_decide_eq_true h1
      rw [(mergeAll_arrive T X B g hi hge le_rfl).1] at h2
      obtain ⟨a, ga, -, -, q1, q2, q3, q4⟩ := mergeAll_num_good T ((mergeAll_quorum X.big le_rfl).trans h2)
      have h3 := X.witness ga (by omega) hl.le q1
      have h4 := (mergeAll_tower_iff.1 (mergeAll_won T X B ga (by omega) hl.le q1 q2)).2.2.1
      omega
    · omega
  · exact hl
  · exfalso
    obtain ⟨r, hr⟩ : ∃ r, M i + r = t + syncAt N := ⟨t + syncAt N - M i, by omega⟩
    obtain ⟨a1, a2⟩ := mergeAll_arrive T X B g hi (r := r) (by omega) (by omega)
    have h1 : mergeEnds N (mergeAllObs h e (M i + r) i) (S e (M i + r) i) := by
      unfold mergeEnds
      rw [ite_eq_right (by rw [mergeAll_lose T X B g hi (by omega)]; exact Bool.false_ne_true),
        (R.fit _ (by omega)).2.1]
      refine ⟨by omega, Or.inl (decide_eq_true ?_)⟩
      rw [a1]
      refine ⟨by omega, ?_⟩
      obtain ⟨-, h3, -⟩ := mergeAll_sizes T X B.ne
      refine le_trans (show quorum s ≤ (mergeAllTower e M C t s v).card by unfold quorum; omega)
        (mergeAll_num_ge _ fun a ha => ?_)
      obtain ⟨b1, b2, b3, b4, b5⟩ := (mergeAll_stay T X B ha).2 (syncAt N) (by omega) le_rfl
      rw [a2, hr]
      exact ⟨fun h4 => hi (h4 ▸ ha), b5, b1, b2, b3, b4⟩
    have := (R.ends r (by omega)).1 h1
    omega

end all

/-- **Theorem 3.2 (p. 21)** for our repaired version of GATHER, whose MERGE is a different procedure: after
`Towers` all good agents leave MERGE in one round on one node. -/
theorem mergeAll_theorem32 : Theorem32 := by
  classical
  intro N k f w h e F T b hf t s hS hT
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := timeline_numbers N
  obtain ⟨M, ℓ, C, X⟩ := mergeAll_set T hS hT
  obtain ⟨v, B⟩ := mergeAll_best T X
  refine ⟨t + syncAt N + 1, v, fun i g => ?_⟩
  have R := X.run i g
  have h1 := mergeAll_leave T X B g
  obtain ⟨h2, h3⟩ := R.left
  rw [h1] at h2 h3
  refine ⟨h3.trans ?_, h2⟩
  by_cases hi : i ∈ mergeAllTower e M C t s v
  · exact ((mergeAll_stay T X B hi).2 (syncAt N) (by omega) le_rfl).2.2.2.2
  · rw [← h1]
    exact (mergeAll_arrive T X B g hi R.ge le_rfl).2

end runs

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design
