module

public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.Timeline

@[expose] public section

/-!
# GROUP leaves towers, for our repaired version of Algorithm GATHER

Hub task #7158 (T4). The file proves the obligation `Lemma36` of `StrongTeam/Design.lean`, exactly as it
stands there, for all `N`, `k`, `f`, all graphs and all runs `Team`: dormant agents, shared starts, Byzantine
agents that show any label and any state. The algorithm is *our repaired version of GATHER*, not the printed
one. **Theorem 4.1 (p. 34) is not proved here**, and no row of the survey is proved or booked. No field of
`Obligations` is a hypothesis; the timeline of one agent (`Timeline.lean`, #7154, proved) is used.

Source: B22 = [Bouchard2022Polynomial]: phase Build-up p. 12, Lemma 3.6 p. 18.

**Idea.** Let `s` be the largest number of agents in phase Process that a good agent has met in one round of
the half, and `t` the last round in which a good agent with this number starts MERGE. If the good agent `i`
does so, then `groupLen + 1` rounds before, in round `u`, it was on the same node with `s` agents that showed
phase Process. All but `f` of them are good. The clocks of two good agents differ by at most `P(N)`, so each
such good agent `j` is in the same half of the same block. It met `s` agents in round `u` as well, so `s` is
its largest number, and its last meeting of that size is not before `u`. It is not after `u` either, since
`t` is the last round. So `j` starts MERGE in round `t`, on the node of `i`, with the count `s`.

**Edges, checked by hand before the proof.** `f = 0`: a tower is all of its `s` agents; the least team
has two good agents and then `s = 2`. `f = 1`: the least team has 13 good agents, and `s ≥ 7`.
A Byzantine agent shows one state to all agents of its node in a round, so two good agents on one node read
the same number. Agents on one node that woke in different rounds: the offset is below `X_N`, less than the
time between two phases Process. Last block: a good agent is in the loop up to the end of every started block.

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| Lemma 3.6, p. 18, repaired, for `Towers` | `groupTowers_lemma36 : Lemma36` | PROVED |
| the half of a round of phase Process | `groupTowers_locate` | PROVED; `Team`, good agent, it shows phase Process |
| two good agents in phase Process in one round are in one half | `groupTowers_same_half` | PROVED; `Team`, both good, both in the first `groupLen` rounds of a half in that round |
| an agent starts MERGE once in a half | `groupTowers_merging` | PROVED; `Team`, good agent, its `TimelineHalf`, `Merging` in the round |
| at most `f` agents are not good | `groupTowers_few` | PROVED; `Team` |
| other fields of `Obligations` | none | not used here |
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

section groupTowers
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

/-- a good agent in phase Process is in one of the first `groupLen` rounds of the half that its state names -/
theorem groupTowers_locate (T : Team N f h e F) {i : Ag N k} (hi : Good w i) {t : ℕ}
    (hp : (S e t i).ph = .group) :
    ∃ r < groupLen N, t = halfStart e i (blk N (S e t i)) (S e t i).h2 + r := by
  obtain ⟨b, c, h1, h2⟩ := timeline_locate T (T.notMem hi) (t := t) (by rw [hp]; decide)
    (by unfold St.final; rw [hp]; decide)
  rw [h2.blk_eq.1]
  rcases h2.2.2 with ⟨-, hc, hG⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq | hq, -⟩ | ⟨hq, -⟩ |
    ⟨hq, -⟩ | ⟨hq, -⟩
  · refine ⟨_, hG.lt, ?_⟩
    show t = blockStart e i b + timelineOff N (S e t i).h2 + _
    omega
  all_goals rw [hp] at hq; cases hq

/-- two good agents that are in phase Process in one round are in the same half of the same block -/
theorem groupTowers_same_half (T : Team N f h e F) {i j : Ag N k} (hi : Good w i) (hj : Good w j)
    {b b' : ℕ} {hf hf' : Bool} {r r' : ℕ} (hr : r < groupLen N) (hr' : r' < groupLen N)
    (ht : halfStart e i b hf + r = halfStart e j b' hf' + r') : b' = b ∧ hf' = hf := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  obtain ⟨a1, a2⟩ := (timeline_lemma41 T).1 i hi
  obtain ⟨a3, a4⟩ := (timeline_lemma41 T).1 j hj
  have ho : ∀ x, timelineOff N x ≤ halfLen N := by
    intro x; unfold timelineOff; split_ifs <;> omega
  have o1 := ho hf
  have o2 := ho hf'
  have ht' : wakeAt e i + tX N + b * blockLen N + timelineOff N hf + r =
      wakeAt e j + tX N + b' * blockLen N + timelineOff N hf' + r' := ht
  have hb : b' = b := by
    rcases Nat.lt_trichotomy b b' with hl | hl | hl
    · have h1 : (b + 1) * blockLen N ≤ b' * blockLen N := Nat.mul_le_mul_right _ hl
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · exact hl.symm
    · have h1 : (b' + 1) * blockLen N ≤ b * blockLen N := Nat.mul_le_mul_right _ hl
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  subst hb
  refine ⟨rfl, ?_⟩
  have hof : timelineOff N false = 0 := rfl
  have hot : timelineOff N true = halfLen N := rfl
  cases hf <;> cases hf' <;> first | rfl | (exfalso; omega)

/-- a good agent starts MERGE in one round of a half only -/
theorem groupTowers_merging (T : Team N f h e F) {i : Ag N k} (hi : Good w i) {b : ℕ} {hf : Bool}
    {κ ℓ C : ℕ} (H : TimelineHalf e i b hf κ ℓ C) {t : ℕ} (hM : Merging N b hf (S e t i)) :
    t = halfStart e i b hf + groupLen N + κ + 1 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  obtain ⟨m1, m2, m3, m4⟩ := hM
  obtain ⟨b', c, h1, h2⟩ := timeline_locate T (T.notMem hi) (t := t) (by rw [m1]; decide)
    (by unfold St.final; rw [m1]; decide)
  have hb : b' = b := h2.blk_eq.1.symm.trans m3
  subst hb
  obtain ⟨κ', hκ, ht⟩ : ∃ κ' < groupLen N, t = halfStart e i b' hf + groupLen N + κ' + 1 := by
    rcases h2.2.2 with ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨-, hc, hb, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq | hq, -⟩ | ⟨hq, -⟩ |
      ⟨hq, -⟩ | ⟨hq, -⟩
    · rw [m1] at hq; cases hq
    · rw [m1] at hq; cases hq
    · refine ⟨_, hb, ?_⟩
      rw [m4, m2] at hc
      show t = blockStart e i b' + timelineOff N hf + _ + _ + 1
      omega
    all_goals rw [m1] at hq; cases hq
  have hℓ := H.ℓ_ge
  rcases Nat.lt_trichotomy κ' κ with hl | hl | hl
  · have h3 := (H.build (κ' + 1) hl).1
    rw [← Nat.add_assoc, ← ht, m1] at h3
    cases h3
  · rw [ht, hl]
  · have h3 := (H.merge (κ' - κ) (by omega)).2.1
    rw [show halfStart e i b' hf + groupLen N + κ + 1 + (κ' - κ) = t by omega, m2] at h3
    omega

open Classical in
/-- all but at most `f` agents of a set are good -/
theorem groupTowers_few (T : Team N f h e F) (A : Finset (Ag N k)) :
    A.card ≤ (A.filter fun j => Good w j).card + f := by
  have h1 := Finset.card_filter_add_card_filter_not (s := A) (fun j => Good w j)
  have h2 : (A.filter fun j => ¬ Good w j).card ≤ f := by
    have h3 : (A.filter fun j => ¬ Good w j) ⊆
        (goodTeamOf (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program) (w := w))ᶜ :=
      fun j hj => Finset.mem_compl.2 (Finset.mem_filter.1 hj).2
    have h4 := Finset.card_le_card h3
    rw [Finset.card_compl, good_card h] at h4
    have h5 : Fintype.card (Ag N k) = w.team := (Fintype.card_fin _).trans h
    have := T.few
    omega
  omega

/-- **Lemma 3.6 (p. 18)** for our repaired version of GATHER: after a meeting of `5f + 2` good agents in
phase Process, GROUP leaves towers. -/
theorem groupTowers_lemma36 : Lemma36 := by
  classical
  intro N k f w h e F T b hf hS hmeet
  have H0 : ∀ i : Ag N k, Good w i → ∃ κ ℓ C, TimelineHalf e i b hf κ ℓ C := fun i hi =>
    timeline_half T hS hi hf
  choose! κ ℓ C H using H0
  have hstart : ∀ i : Ag N k, Good w i →
      Merging N b hf (S e (halfStart e i b hf + groupLen N + κ i + 1) i) ∧
        (S e (halfStart e i b hf + groupLen N + κ i + 1) i).cnt = C i := by
    intro i hi
    obtain ⟨h1, h2, h3, -, h5, -⟩ := (H i hi).merge 0 (Nat.zero_le _)
    rw [Nat.add_zero] at h1 h2 h3 h5
    refine ⟨⟨h1, h2, ?_, h3⟩, h5⟩
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
    have hκ := (H i hi).κ_lt
    have ho : timelineOff N hf ≤ halfLen N := by unfold timelineOff; split_ifs <;> omega
    have h6 := (timeline_live T hS hi (c := timelineOff N hf + groupLen N + κ i + 1) (by omega)).1.blk_eq.1
    rwa [show blockStart e i b + (timelineOff N hf + groupLen N + κ i + 1) =
      halfStart e i b hf + groupLen N + κ i + 1 by
        show _ = blockStart e i b + timelineOff N hf + _ + _ + 1; omega] at h6
  -- the meeting
  obtain ⟨t0, v, hcard⟩ := hmeet
  obtain ⟨i0, hi0⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) hcard)
  obtain ⟨-, g0, p0, q0, q1, q2⟩ := Finset.mem_filter.1 hi0
  have hbig : 5 * f + 2 ≤ C i0 := by
    obtain ⟨r, hr, ht⟩ := groupTowers_locate T g0 q0
    rw [q1, q2] at ht
    refine hcard.trans (le_trans ?_ ((H i0 g0).best.2 r hr).1)
    rw [← ht, timelineMeet, cnt_eq]
    refine Finset.card_le_card fun j hj => ?_
    obtain ⟨-, -, a2, a3, -⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a2.trans p0.symm, a3⟩
  -- the largest count and the last round
  obtain ⟨i1, g1, hmax⟩ := Finset.exists_max_image
    (goodTeamOf (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program) (w := w)) C ⟨i0, g0⟩
  obtain ⟨i2, g2, hlast⟩ := Finset.exists_max_image
    ((goodTeamOf (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program) (w := w)).filter
      fun i => C i = C i1) (fun i => halfStart e i b hf + groupLen N + κ i + 1)
    ⟨i1, Finset.mem_filter.2 ⟨g1, rfl⟩⟩
  obtain ⟨g2, c2⟩ := Finset.mem_filter.1 g2
  refine ⟨halfStart e i2 b hf + groupLen N + κ i2 + 1, C i1, hbig.trans (hmax i0 g0),
    ⟨i2, g2, (hstart i2 g2).1, (hstart i2 g2).2.trans c2⟩, fun i hi t' hM => ?_, fun i hi hM hc => ?_⟩
  · have ht := groupTowers_merging T hi (H i hi) hM
    rw [ht, (hstart i hi).2]
    rcases Nat.lt_or_ge (C i) (C i1) with hl | hl
    · exact Or.inl hl
    · have hl' := le_antisymm (hmax i hi) hl
      exact Or.inr ⟨hl', hlast i (Finset.mem_filter.2 ⟨hi, hl'⟩)⟩
  · have ht := groupTowers_merging T hi (H i hi) hM
    have hCi : C i = C i1 := by rw [ht, (hstart i hi).2] at hc; exact hc
    have hm := (H i hi).best.1
    rw [timelineMeet, cnt_eq, hCi] at hm
    have hle := groupTowers_few T (Finset.univ.filter fun a : Ag N k =>
      agentPosition e (halfStart e i b hf + κ i) a = agentPosition e (halfStart e i b hf + κ i) i ∧
        (shown e (halfStart e i b hf + κ i) a).2.ph = .group)
    rw [hm] at hle
    refine hle.trans (Nat.add_le_add_right (Finset.card_le_card fun j hj => ?_) f)
    obtain ⟨hj1, gj⟩ := Finset.mem_filter.1 hj
    obtain ⟨-, pj, qj⟩ := Finset.mem_filter.1 hj1
    obtain ⟨r, hr, hu⟩ := groupTowers_locate T gj qj
    obtain ⟨e1, e2⟩ := groupTowers_same_half T hi gj (H i hi).κ_lt hr hu
    rw [e1, e2] at hu
    -- `j` met the same agents in this round
    have hsame : timelineMeet e (halfStart e j b hf + r) j = C i1 := by
      rw [← hu, timelineMeet, pj, ← hCi]
      exact (H i hi).best.1
    obtain ⟨b1, b2⟩ := (H j gj).best.2 r hr
    rw [hsame] at b1 b2
    have hCj : C j = C i1 := le_antisymm (hmax j gj) b1
    have hr1 : r ≤ κ j := by
      by_contra hn
      have := b2 (by omega)
      omega
    have hr2 := hlast j (Finset.mem_filter.2 ⟨gj, hCj⟩)
    have hκ : halfStart e j b hf + κ j = halfStart e i b hf + κ i := by omega
    have hround : halfStart e j b hf + groupLen N + κ j + 1 =
        halfStart e i b hf + groupLen N + κ i + 1 := by omega
    have hsj := hstart j gj
    have hpj := (H j gj).meet
    rw [hround] at hsj hpj
    rw [ht]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, gj, ?_, hsj.1, hsj.2.trans hCj⟩
    rw [hpj, hκ, pj]
    exact (H i hi).meet.symm

end groupTowers

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design
