module

public import MobilityMatters.Survey.GatheringGraphs.StrongTeam.Timeline
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# Lemma 3.5 for our repaired version of Algorithm GATHER: a meeting of `5f + 2` good agents

Hub task #7157 (T3). The file proves the obligation `Lemma35` of `StrongTeam/Design.lean`, exactly as it stands
there, for all `N`, `k`, `f`, all graphs and all runs `Team`: dormant agents, shared starts, and agents that are
not good and show any label and any state. The algorithm is *our repaired version of GATHER*, not the printed
one, whose Theorem 3.1 is false (R1 in `Design.lean`). **Theorem 4.1 (p. 34) is not proved here**, and no row of
the survey is proved or booked. Of the other obligations the proof uses only the first part of `Lemma41`, which
`StrongTeam/Timeline.lean` proves.

Source: B22 = [Bouchard2022Polynomial]: GROUP pp. 10-12, Lemma 3.5 p. 15 (for `f < n`; here also for `f ≥ n`)
and its Claims 1 to 4, pp. 15-17.

## The proof

Let `m` be the good agent with the smallest label, a follower, and `q` a good searcher. `X = tX N`.

1. **Mutual hold** (`groupMeet_mutual`). A good searcher on the home of `m` stays while `m` attends, and `m`
   attends while a searcher is there. So no good searcher ever removes the entry of `m` from its map
   (`groupMeet_persist`), and its target always has a label up to that of `m`.
2. **Quiet step** (`groupMeet_quiet_step`). Good searchers with one start round of the half and one home have the
   same map, as far as labels up to that of `m` go. There are at most `X n` such classes, and at most
   `(f + 1) X` such entries (`groupMeet_small`). If `f + 1 < n`, some step has no update.
3. **Quiet round** (`groupMeet_quiet_round`). Good followers of one class behave alike, and each makes at most
   `X` events in a step: it leaves its home, or makes one of `X - 1` moves. So one of `hold N = X N X + 1` rounds
   of that step, in which every good searcher stands on its target, has no event.
4. **Few nodes.** In that round each good agent is on the home of `m` or with an agent that is not good. A
   searcher: its target attends (`groupMeet_stands`). A follower at home: a searcher is there. A follower on
   its way: a follower attends there, or it has made all of EXPLO; then it is on the node of `q`, since it
   cannot pass a node where one attends (`GroupMeetFollower.pass`). So the good agents are on at most `f + 1`
   nodes, and `(5f + 1)(f + 1) + 1` good agents give `5f + 2` on one node (`groupMeet_nodes`). If
   `n ≤ f + 1`, this holds already in the first rounds of the half.

"Not good" is used in place of "faulty": an agent outside `F` that is not good may still act by the rule, and
there are at most `f` agents that are not good.

## Status

| Source | Lean name | Status, with every hypothesis |
| --- | --- | --- |
| Lemma 3.5, p. 15, repaired | `groupMeet_lemma35 : Lemma35` | PROVED (for the repaired GROUP) |
| Lemma 3.5, p. 15, as printed | none | NOT STATED |
| a window without events | `groupMeet_quiet` | PROVED; classes in `K`, monotone values up to `B`, `K.card * B < W` |
| one round of GROUP, pp. 10-12, repaired | `groupMeet_step`, `groupMeet_follow`, `groupMeet_search` | PROVED; not the last round; any `Obs` |
| a half of a follower, of a searcher | `GroupMeetFollower`, `GroupMeetSearcher` | DEFINED |
| good agents satisfy them | `groupMeet_follower`, `groupMeet_searcher` | PROVED; `Team`, `Starts e h b`, good agent, its role |
| equal classes, equal behaviour | `GroupMeetFollower.alike`, `GroupMeetSearcher.alike` | PROVED; the same observations on the same node; searchers: a common entry label `M` that stays |
| the hold, p. 16 | `groupMeet_mutual`, `groupMeet_persist` | PROVED; `Team`, `Starts e h b`, good searcher and good follower; `groupMeet_persist`: its label is at most that of the searcher |
| updates of a map, p. 17 | `groupMeet_small`, `GroupMeetSearcher.lose` | PROVED; as above, `m` has the smallest good label |
| quiet step, quiet round | `groupMeet_quiet_step`, `groupMeet_stands`, `groupMeet_quiet_round` | PROVED; `Team`, `Starts e h b`; the first two: `m` is a follower; the first: `f + 1 < w.n` |
| few nodes give a meeting | `groupMeet_nodes` | PROVED; `Team`, `Starts e h b`, a round in which all good agents are in phase Process, on at most `f + 1` nodes |
| other fields of `Obligations` | none | not used here, STATED ONLY in `Design.lean` |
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
open MobilityMatters.Survey.GatheringGraphs.StrongTeam.Labels
open MobilityMatters.Survey.Rendezvous

/-! ## A. Counting: a window longer than the number of events has a quiet round -/

/-- **A quiet round.** Every index has a value that never falls and is at most `B`; indices of one class
  have
one value. In more than `|K| B` rounds there is one in which no value changes. -/
theorem groupMeet_quiet {ι C : Type*} (K : Finset C) (cl : ι → C) (hK : ∀ i, cl i ∈ K) (Φ : ι → ℕ → ℕ)
    {B W : ℕ} (hc : ∀ i i' r, r ≤ W → cl i = cl i' → Φ i r = Φ i' r)
    (hm : ∀ i r, r < W → Φ i r ≤ Φ i (r + 1)) (hb : ∀ i r, r ≤ W → Φ i r ≤ B) (hW : K.card * B < W) :
    ∃ r < W, ∀ i, Φ i (r + 1) = Φ i r := by
  classical
  by_contra hno
  push Not at hno
  have hmono : ∀ i r r', r ≤ r' → r' ≤ W → Φ i r ≤ Φ i r' := by
    intro i r r' h1
    induction r', h1 using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ r' _ ih => intro h2; exact (ih (by omega)).trans (hm i r' (by omega))
  obtain ⟨i0, -⟩ := hno 0 (by omega)
  have hno' : ∀ r, ∃ i, r < W → Φ i (r + 1) ≠ Φ i r := fun r => by
    by_cases h : r < W
    · obtain ⟨i, hi⟩ := hno r h; exact ⟨i, fun _ => hi⟩
    · exact ⟨i0, fun h' => absurd h' h⟩
  choose g hg using hno'
  have up : ∀ r < W, Φ (g r) r < Φ (g r) (r + 1) := fun r hr =>
    lt_of_le_of_ne (hm _ r hr) (Ne.symm (hg r hr))
  obtain ⟨r, hr, r', hr', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range W) (t := K ×ˢ Finset.range B) (f := fun r => (cl (g r), Φ (g r) r))
    (by rw [Finset.card_product, Finset.card_range, Finset.card_range]; exact hW) (by
      intro r hr
      have hr := Finset.mem_range.1 (Finset.mem_coe.1 hr)
      have h1 := up r hr
      have h2 := hb (g r) (r + 1) (by omega)
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hK _,
        Finset.mem_range.2 (by show Φ (g r) r < B; omega)⟩))
  have key : ∀ r r', r < W → r' < W → r < r' → cl (g r) = cl (g r') → Φ (g r) r = Φ (g r') r' → False := by
    intro r r' hr hr' hlt h1 h2
    have h3 := up r hr
    rw [hc _ _ (r + 1) (by omega) h1] at h3
    have h4 := hmono (g r') (r + 1) r' (by omega) (by omega)
    omega
  have hr := Finset.mem_range.1 hr
  have hr' := Finset.mem_range.1 hr'
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key r r' hr hr' h h1 h2
  · exact key r' r hr' hr h h1.symm h2.symm

/-! ## B. One round of GROUP, as far as the way back, `walk` and the map go -/

section state
variable {N D d : ℕ} {arr : Fin D → Fin D} {ob : Obs}

/-- a round of GROUP before the last one: the record of the largest meeting plays no role -/
theorem groupMeet_step (s : St) (hg : s.clk + 1 ≠ groupLen N) : ∃ s1 : St, s1.st = s.st ∧ s1.walk = s.walk ∧
    s1.Z = s.Z ∧ ∀ r, r = (if s.searcher = true then
      searchStep N D d arr ob (s.clk / stepLen N) (s.clk % stepLen N) s1
      else followStep N D d arr ob (s.clk % stepLen N) s1) →
    (groupStep N D d arr ob s).1.Z = r.1.Z ∧
    (groupStep N D d arr ob s).1.walk = (if s.clk % stepLen N + 1 = stepLen N then false else r.1.walk) ∧
    (groupStep N D d arr ob s).1.st = (if s.clk % stepLen N + 1 = stepLen N then [] else r.1.st) := by
  refine ⟨if s.cnt ≤ ob.inGroup + 1 then
    { s with cnt := ob.inGroup + 1, bclk := s.clk, blen := s.st.length } else s, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · rintro r rfl
    unfold groupStep
    dsimp only
    rw [ite_eq_right hg]
    by_cases h : s.clk % stepLen N + 1 = stepLen N
    · simp only [ite_eq_left h]; exact ⟨trivial, trivial, trivial⟩
    · simp only [ite_eq_right h]; exact ⟨trivial, trivial, trivial⟩

/-- one round of a follower -/
theorem groupMeet_follow (s : St) (hs : s.searcher = false) (hg : s.clk + 1 ≠ groupLen N) {c : ℕ}
    (hc : s.clk % stepLen N = c) : let s' := (groupStep N D d arr ob s).1
    (c + 1 = stepLen N → s'.walk = false) ∧
    (c + 1 ≠ stepLen N → 5 * tX N ≤ c → c < 8 * tX N + hold N →
      (s.walk = false → s'.walk = !ob.seeker ∧ s'.st.length = s.st.length) ∧
      (s.walk = true → s'.walk = true ∧
        (c < 6 * tX N ∨ ob.host = true ∨ walkLen N ≤ s.st.length → s'.st.length = s.st.length) ∧
        (¬ (c < 6 * tX N ∨ ob.host = true ∨ walkLen N ≤ s.st.length) →
          s'.st.length = s.st.length + 1))) ∧
    (c + 1 ≠ stepLen N → 8 * tX N + hold N ≤ c →
      s'.walk = s.walk ∧ s'.st.length = s.st.length - 1) := by
  obtain ⟨s1, e1, e2, e3, key⟩ := groupMeet_step (N := N) (D := D) (d := d) (arr := arr) (ob := ob) s hg
  obtain ⟨-, k2, k3⟩ := key _ rfl
  have e0 : ¬ s.searcher = true := by rw [hs]; decide
  rw [ite_eq_right e0, hc] at k2 k3
  intro s'
  change s'.walk = _ at k2
  change s'.st = _ at k3
  refine ⟨fun h => by rw [k2, ite_eq_left h], fun h h1 h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩, fun h h1 => ?_⟩
  · rw [ite_eq_right h] at k2 k3
    unfold followStep at k2 k3
    rw [ite_eq_right (by omega), ite_eq_left h2, ite_eq_left (e2.trans h3)] at k2 k3
    exact ⟨k2, by rw [k3]; exact congrArg _ e1⟩
  · rw [ite_eq_right h] at k2 k3
    unfold followStep at k2 k3
    rw [ite_eq_right (by omega), ite_eq_left h2, ite_eq_right (by rw [e2, h3]; decide), e1] at k2 k3
    refine ⟨?_, fun h4 => ?_, fun h4 => ?_⟩
    · split_ifs at k2 <;> exact k2.trans (e2.trans h3)
    · rw [ite_eq_left h4] at k3; rw [k3, e1]
    · rw [ite_eq_right h4] at k3; rw [k3]; simp [adv, e1]
  · rw [ite_eq_right h] at k2 k3
    unfold followStep at k2 k3
    rw [ite_eq_right (by have := (timeline_numbers N).1; omega), ite_eq_right (by omega)] at k2 k3
    exact ⟨k2.trans e2, by rw [k3]; simp [back, e1]⟩

/-- one round of a searcher -/
theorem groupMeet_search (s : St) (hs : s.searcher = true) (hg : s.clk + 1 ≠ groupLen N) {c σ : ℕ}
    (hc : s.clk % stepLen N = c) (hσ : s.clk / stepLen N = σ) : let s' := (groupStep N D d arr ob s).1
    (c + 1 = stepLen N → s'.walk = false ∧ s'.Z = s.Z) ∧
    (tX N ≤ c → c < 2 * tX N → σ = 0 → s'.walk = s.walk ∧
      s'.Z = s.Z ∪ ob.hosts.image fun a => (a, s.st.length)) ∧
    (c < tX N ∨ (c < 4 * tX N ∧ (σ ≠ 0 ∨ 2 * tX N ≤ c)) → s'.walk = s.walk ∧ s'.Z = s.Z) ∧
    (4 * tX N ≤ c → c < 7 * tX N + hold N →
      (s.walk = true → s'.walk = true ∧ s'.Z = s.Z) ∧
      (s.walk = false → s.Z.Nonempty ∧ mapLabel s.Z ∉ ob.hosts →
        s'.walk = true ∧ s'.Z = s.Z.erase (mapLabel s.Z, mapIndex s.Z)) ∧
      (s.walk = false → ¬ (s.Z.Nonempty ∧ mapLabel s.Z ∉ ob.hosts) → s'.walk = false ∧ s'.Z = s.Z)) ∧
    (c + 1 ≠ stepLen N → 7 * tX N + hold N ≤ c → s'.walk = s.walk ∧ s'.Z = s.Z) := by
  obtain ⟨n1, n2, n3, -⟩ := timeline_numbers N
  obtain ⟨s1, e1, e2, e3, key⟩ := groupMeet_step (N := N) (D := D) (d := d) (arr := arr) (ob := ob) s hg
  obtain ⟨k1, k2, -⟩ := key _ rfl
  rw [ite_eq_left hs, hc, hσ] at k1 k2
  intro s'
  change s'.walk = _ at k2
  change s'.Z = _ at k1
  have back' : 7 * tX N + hold N ≤ c → (searchStep N D d arr ob σ c s1).1.walk = s.walk ∧ s'.Z = s.Z := by
    intro h1
    unfold searchStep at k1 ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)] at k1 ⊢
    exact ⟨e2, k1.trans e3⟩
  have tr : ∀ (r : ℕ) (q : St), (tour N D d arr r q).1.walk = q.walk ∧ (tour N D d arr r q).1.Z = q.Z := by
    intro r q; unfold tour; split_ifs <;> exact ⟨rfl, rfl⟩
  refine ⟨fun h => ⟨by rw [k2, ite_eq_left h], (back' (by omega)).2⟩, fun h1 h2 h3 => ?_, fun h => ?_,
    fun h1 h2 => ?_, fun h h1 => ⟨by rw [k2, ite_eq_right h]; exact (back' h1).1, (back' h1).2⟩⟩
  · rw [ite_eq_right (by omega)] at k2
    unfold searchStep at k1 k2
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h3, ite_eq_left (by omega)] at k1 k2
    rw [(tr _ _).2] at k1
    rw [(tr _ _).1] at k2
    refine ⟨k2.trans e2, k1.trans ?_⟩
    show s1.Z ∪ _ = _
    rw [e3, e1]
  · rw [ite_eq_right (by omega)] at k2
    unfold searchStep at k1 k2
    by_cases c1 : c < tX N
    · rw [ite_eq_left c1] at k1 k2; exact ⟨k2.trans e2, k1.trans e3⟩
    · obtain ⟨h1, h2⟩ := h.resolve_left c1
      rw [ite_eq_right c1] at k1 k2
      by_cases c2 : c < 3 * tX N
      · rw [ite_eq_left c2] at k1 k2
        by_cases c3 : σ = 0
        · rw [ite_eq_left c3, ite_eq_right (by omega)] at k1 k2
          rw [(tr _ _).2] at k1
          rw [(tr _ _).1] at k2
          exact ⟨k2.trans e2, k1.trans e3⟩
        · rw [ite_eq_right c3] at k1 k2; exact ⟨k2.trans e2, k1.trans e3⟩
      · rw [ite_eq_right c2, ite_eq_left h1] at k1 k2
        refine ⟨?_, ?_⟩
        · rw [k2]; split_ifs <;> exact e2
        · rw [k1]; split_ifs <;> exact e3
  · rw [ite_eq_right (by omega)] at k2
    unfold searchStep at k1 k2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2, e2, e3]
      at k1 k2
    refine ⟨fun h3 => ?_, fun h3 h4 => ?_, fun h3 h4 => ?_⟩
    · rw [ite_eq_left h3] at k1 k2; exact ⟨k2.trans (e2.trans h3), k1.trans e3⟩
    · rw [ite_eq_right (by rw [h3]; decide), ite_eq_left h4] at k1 k2; exact ⟨k2, k1⟩
    · rw [ite_eq_right (by rw [h3]; decide), ite_eq_right h4] at k1 k2
      exact ⟨k2.trans (e2.trans h3), k1.trans e3⟩

end state

/-! ## C. The rounds of a half, in the form that the proof uses

Round `σ Q + c` of a half is round `c` of step `σ`, with `Q = stepLen N`. -/

/-- a round of a step of phase Process -/
theorem groupMeet_round {N σ c c' : ℕ} (h : σ * stepLen N + c < groupLen N) (h' : c' < stepLen N) :
    σ * stepLen N + c' < groupLen N := by
  have h1 : σ < steps N := by
    by_contra h2
    have := Nat.mul_le_mul_right (stepLen N) (Nat.le_of_not_lt h2)
    unfold groupLen at h; omega
  have := Nat.mul_le_mul_right (stepLen N) (Nat.succ_le_of_lt h1)
  rw [Nat.succ_mul] at this
  unfold groupLen; omega

/-- every round is a round of a step -/
theorem groupMeet_split (N r : ℕ) : ∃ σ c, c < stepLen N ∧ r = σ * stepLen N + c := by
  have : 0 < stepLen N := by obtain ⟨n1, n2, n3, -⟩ := timeline_numbers N; omega
  exact ⟨r / stepLen N, r % stepLen N, Nat.mod_lt _ this, (Nat.div_add_mod' r _).symm⟩

/-- **A follower during a half**: `W` is `walk`, `L` the number of moves away from its home,
  `Sk r` says that
a searcher is on its node in round `r`, `Ho r` that a follower that attends is there. -/
structure GroupMeetFollower (N : ℕ) (W : ℕ → Bool) (L : ℕ → ℕ) (Sk Ho : ℕ → Prop) : Prop where
  early : ∀ σ c, c < stepLen N → σ * stepLen N + c < groupLen N → c ≤ 5 * tX N → W (σ * stepLen N + c) =
    false
  sits : ∀ r < groupLen N, W r = false → L r = 0
  len : ∀ r < groupLen N, L r ≤ walkLen N
  remain : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → 5 * tX N ≤ c → c < 8 * tX N + hold N →
    W (σ * stepLen N + c) = false → Sk (σ * stepLen N + c) → W (σ * stepLen N + c + 1) = false
  flip : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → 5 * tX N ≤ c → c < 8 * tX N + hold N →
    W (σ * stepLen N + c) = false → ¬ Sk (σ * stepLen N + c) →
      W (σ * stepLen N + c + 1) = true ∧ L (σ * stepLen N + c + 1) = 0
  stop : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → 5 * tX N ≤ c → c < 8 * tX N + hold N →
    W (σ * stepLen N + c) = true →
    (c < 6 * tX N ∨ Ho (σ * stepLen N + c) ∨ walkLen N ≤ L (σ * stepLen N + c)) →
      W (σ * stepLen N + c + 1) = true ∧ L (σ * stepLen N + c + 1) = L (σ * stepLen N + c)
  move : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → 5 * tX N ≤ c → c < 8 * tX N + hold N →
    W (σ * stepLen N + c) = true →
    ¬ (c < 6 * tX N ∨ Ho (σ * stepLen N + c) ∨ walkLen N ≤ L (σ * stepLen N + c)) →
      W (σ * stepLen N + c + 1) = true ∧ L (σ * stepLen N + c + 1) = L (σ * stepLen N + c) + 1
  back : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → 8 * tX N + hold N ≤ c →
    c + 1 < stepLen N → W (σ * stepLen N + c + 1) = W (σ * stepLen N + c) ∧
      L (σ * stepLen N + c + 1) = L (σ * stepLen N + c) - 1
  reset : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → c + 1 = stepLen N → W (σ * stepLen N + c + 1) = false

/-- **A searcher during a half**: `W` is `walk`, `Z` its map, `L` the number of moves away from its home,
  `l`
its label, and `Ho r a` says that a follower that attends shows the label `a` on its node in round `r`. -/
structure GroupMeetSearcher (N l : ℕ) (W : ℕ → Bool) (Z : ℕ → Finset (ℕ × ℕ)) (L : ℕ → ℕ)
    (Ho : ℕ → ℕ → Prop) : Prop where
  zero : W 0 = false ∧ Z 0 = ∅
  early : ∀ σ c, c < stepLen N → σ * stepLen N + c < groupLen N → c ≤ 4 * tX N → W (σ * stepLen N + c) =
    false
  lookL : ∀ c, tX N ≤ c → c < 2 * tX N → L c = c - tX N
  look : ∀ c, tX N ≤ c → c < 2 * tX N → ∀ a j, (a, j) ∈ Z (c + 1) ↔
    (a, j) ∈ Z c ∨ (j = c - tX N ∧ a ≤ l ∧ Ho c a)
  keep : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → (c < tX N ∨ (c < 4 * tX N ∧ (σ ≠ 0 ∨ 2 * tX N ≤ c))) →
    Z (σ * stepLen N + c + 1) = Z (σ * stepLen N + c)
  standL : ∀ σ c, σ * stepLen N + c < groupLen N → 4 * tX N ≤ c → c ≤ 7 * tX N + hold N →
    W (σ * stepLen N + c) = false → L (σ * stepLen N + c) = timelineIdx (Z (σ * stepLen N + c))
  gone : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → 4 * tX N ≤ c → c < 7 * tX N + hold N →
    W (σ * stepLen N + c) = true → W (σ * stepLen N + c + 1) = true ∧
      Z (σ * stepLen N + c + 1) = Z (σ * stepLen N + c)
  stand : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → 4 * tX N ≤ c → c < 7 * tX N + hold N →
    W (σ * stepLen N + c) = false →
    ((Z (σ * stepLen N + c)).Nonempty → mapLabel (Z (σ * stepLen N + c)) ≤ l ∧
      Ho (σ * stepLen N + c) (mapLabel (Z (σ * stepLen N + c)))) →
    W (σ * stepLen N + c + 1) = false ∧ Z (σ * stepLen N + c + 1) = Z (σ * stepLen N + c)
  drop : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → 4 * tX N ≤ c → c < 7 * tX N + hold N →
    W (σ * stepLen N + c) = false →
    ¬ ((Z (σ * stepLen N + c)).Nonempty → mapLabel (Z (σ * stepLen N + c)) ≤ l ∧
      Ho (σ * stepLen N + c) (mapLabel (Z (σ * stepLen N + c)))) →
    W (σ * stepLen N + c + 1) = true ∧ Z (σ * stepLen N + c + 1) =
      (Z (σ * stepLen N + c)).erase (mapLabel (Z (σ * stepLen N + c)), mapIndex (Z (σ * stepLen N + c)))
  back : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → 7 * tX N + hold N ≤ c → c + 1 < stepLen N →
    W (σ * stepLen N + c + 1) = W (σ * stepLen N + c) ∧ Z (σ * stepLen N + c + 1) = Z (σ * stepLen N + c)
  reset : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → c + 1 = stepLen N →
    W (σ * stepLen N + c + 1) = false ∧ Z (σ * stepLen N + c + 1) = Z (σ * stepLen N + c)

section follower
variable {N : ℕ} {W W' : ℕ → Bool} {L L' : ℕ → ℕ} {Sk Ho Sk' Ho' : ℕ → Prop}

/-- the number of events of a follower in a step: it leaves, and it makes its moves -/
def groupMeetPhi (W : ℕ → Bool) (L : ℕ → ℕ) (r : ℕ) : ℕ := if W r = true then L r + 1 else 0

theorem groupMeetPhi_congr {r r' : ℕ} (hW : W r = W' r') (hL : L r = L' r') :
    groupMeetPhi W L r = groupMeetPhi W' L' r' := by
  unfold groupMeetPhi
  simp only [hW, hL]

/-- **Followers of one class behave alike.** -/
theorem GroupMeetFollower.alike (A : GroupMeetFollower N W L Sk Ho) (A' : GroupMeetFollower N W' L' Sk' Ho')
    (hs : ∀ r < groupLen N, L r = L' r → (Sk r ↔ Sk' r) ∧ (Ho r ↔ Ho' r)) :
    ∀ r < groupLen N, W r = W' r ∧ L r = L' r := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  intro r
  induction r with
  | zero =>
    intro hr
    have h1 := A.early 0 0 (by omega) (by omega) (by omega)
    have h2 := A'.early 0 0 (by omega) (by omega) (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at h1 h2
    exact ⟨h1.trans h2.symm, (A.sits 0 hr h1).trans (A'.sits 0 hr h2).symm⟩
  | succ r ih =>
    intro hr
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨s1, s2⟩ := hs r (by omega) i2
    obtain ⟨σ, c, hc, rfl⟩ := groupMeet_split N r
    have both : W (σ * stepLen N + c + 1) = false → W' (σ * stepLen N + c + 1) = false →
        W (σ * stepLen N + c + 1) = W' (σ * stepLen N + c + 1) ∧
          L (σ * stepLen N + c + 1) = L' (σ * stepLen N + c + 1) := fun h1 h2 =>
      ⟨h1.trans h2.symm, (A.sits _ hr h1).trans (A'.sits _ hr h2).symm⟩
    by_cases c0 : c + 1 = stepLen N
    · exact both (A.reset σ c hr c0) (A'.reset σ c hr c0)
    by_cases c1 : c < 5 * tX N
    · exact both (A.early σ (c + 1) (by omega) hr (by omega)) (A'.early σ (c + 1) (by omega) hr (by omega))
    by_cases c2 : c < 8 * tX N + hold N
    · cases hw : W (σ * stepLen N + c) with
      | false =>
        have hw' := i1.symm.trans hw
        by_cases k : Sk (σ * stepLen N + c)
        · exact both (A.remain σ c hr (by omega) c2 hw k) (A'.remain σ c hr (by omega) c2 hw' (s1.1 k))
        · obtain ⟨a1, a2⟩ := A.flip σ c hr (by omega) c2 hw k
          obtain ⟨b1, b2⟩ := A'.flip σ c hr (by omega) c2 hw' fun h => k (s1.2 h)
          exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
      | true =>
        have hw' := i1.symm.trans hw
        by_cases k : c < 6 * tX N ∨ Ho (σ * stepLen N + c) ∨ walkLen N ≤ L (σ * stepLen N + c)
        · obtain ⟨a1, a2⟩ := A.stop σ c hr (by omega) c2 hw k
          obtain ⟨b1, b2⟩ := A'.stop σ c hr (by omega) c2 hw' (by rw [← i2, ← s2]; exact k)
          exact ⟨a1.trans b1.symm, by omega⟩
        · obtain ⟨a1, a2⟩ := A.move σ c hr (by omega) c2 hw k
          obtain ⟨b1, b2⟩ := A'.move σ c hr (by omega) c2 hw' (by rw [← i2, ← s2]; exact k)
          exact ⟨a1.trans b1.symm, by omega⟩
    · obtain ⟨a1, a2⟩ := A.back σ c hr (by omega) (by omega)
      obtain ⟨b1, b2⟩ := A'.back σ c hr (by omega) (by omega)
      exact ⟨by rw [a1, b1, i1], by omega⟩

/-- one round of a follower: no event, or one more -/
theorem GroupMeetFollower.phi_step (A : GroupMeetFollower N W L Sk Ho) {σ c : ℕ}
    (hr : σ * stepLen N + c + 1 < groupLen N) (h5 : 5 * tX N ≤ c) (h8 : c < 8 * tX N + hold N) :
    groupMeetPhi W L (σ * stepLen N + c) ≤ groupMeetPhi W L (σ * stepLen N + c + 1) ∧
    (groupMeetPhi W L (σ * stepLen N + c + 1) = groupMeetPhi W L (σ * stepLen N + c) →
      (W (σ * stepLen N + c) = false → Sk (σ * stepLen N + c)) ∧
      (W (σ * stepLen N + c) = true →
        c < 6 * tX N ∨ Ho (σ * stepLen N + c) ∨ walkLen N ≤ L (σ * stepLen N + c))) := by
  unfold groupMeetPhi
  cases hw : W (σ * stepLen N + c) with
  | false =>
    by_cases k : Sk (σ * stepLen N + c)
    · rw [A.remain σ c hr h5 h8 hw k]; simp [k]
    · obtain ⟨a1, a2⟩ := A.flip σ c hr h5 h8 hw k
      rw [a1, a2]; simp
  | true =>
    by_cases k : c < 6 * tX N ∨ Ho (σ * stepLen N + c) ∨ walkLen N ≤ L (σ * stepLen N + c)
    · obtain ⟨a1, a2⟩ := A.stop σ c hr h5 h8 hw k
      rw [a1, a2]; exact ⟨le_rfl, fun _ => ⟨fun h => Bool.noConfusion h, fun _ => k⟩⟩
    · obtain ⟨a1, a2⟩ := A.move σ c hr h5 h8 hw k
      rw [a1, a2]; simp

/-- **A follower does not pass a node where one attends**: it has left every earlier node of EXPLO in a
round in which nobody attended there. -/
theorem GroupMeetFollower.pass (A : GroupMeetFollower N W L Sk Ho) {σ p : ℕ} : ∀ c,
    σ * stepLen N + c < groupLen N → c ≤ 8 * tX N + hold N → p < L (σ * stepLen N + c) →
    ∃ c1, 6 * tX N ≤ c1 ∧ c1 < c ∧ W (σ * stepLen N + c1) = true ∧ L (σ * stepLen N + c1) = p ∧
      ¬ Ho (σ * stepLen N + c1) := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  intro c
  induction c with
  | zero =>
    intro hr _ hp
    have := A.sits _ hr (A.early σ 0 (by omega) hr (by omega)); omega
  | succ c ih =>
    intro hr h8 hp
    have hr' : σ * stepLen N + c + 1 < groupLen N := hr
    have hp' : p < L (σ * stepLen N + c + 1) := hp
    have go : p < L (σ * stepLen N + c) → ∃ c1, 6 * tX N ≤ c1 ∧ c1 < c + 1 ∧
        W (σ * stepLen N + c1) = true ∧ L (σ * stepLen N + c1) = p ∧ ¬ Ho (σ * stepLen N + c1) :=
          fun h => by
      obtain ⟨c1, a1, a2, a3⟩ := ih (by omega) (by omega) h
      exact ⟨c1, a1, by omega, a3⟩
    by_cases c1 : c < 5 * tX N
    · have := A.sits _ hr (A.early σ (c + 1) (by omega) hr (by omega)); omega
    cases hw : W (σ * stepLen N + c) with
    | false =>
      by_cases k : Sk (σ * stepLen N + c)
      · have := A.sits _ hr' (A.remain σ c hr' (by omega) (by omega) hw k); omega
      · have := (A.flip σ c hr' (by omega) (by omega) hw k).2; omega
    | true =>
      by_cases k : c < 6 * tX N ∨ Ho (σ * stepLen N + c) ∨ walkLen N ≤ L (σ * stepLen N + c)
      · have := (A.stop σ c hr' (by omega) (by omega) hw k).2
        exact go (by omega)
      · have := (A.move σ c hr' (by omega) (by omega) hw k).2
        rcases Nat.lt_or_ge p (L (σ * stepLen N + c)) with h | h
        · exact go h
        · push Not at k
          exact ⟨c, k.1, by omega, hw, by omega, k.2.1⟩

end follower

section searcher
variable {N l l' : ℕ} {W W' : ℕ → Bool} {Z Z' : ℕ → Finset (ℕ × ℕ)} {L L' : ℕ → ℕ} {Ho Ho' : ℕ → ℕ → Prop}

/-- the entries of a map with a label up to `M` -/
def groupMeetLow (M : ℕ) (Z : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := Z.filter fun p => p.1 ≤ M

/-- the target of a map with an entry of label `M` -/
theorem groupMeet_target {M j : ℕ} {Z : Finset (ℕ × ℕ)} (hj : (M, j) ∈ Z) :
    mapLabel Z ≤ M ∧ (mapLabel Z, mapIndex Z) ∈ Z := by
  have h1 : mapLabel Z ∈ {a | ∃ j, (a, j) ∈ Z} := Nat.sInf_mem ⟨M, j, hj⟩
  obtain ⟨i, hi⟩ := h1
  exact ⟨Nat.sInf_le ⟨j, hj⟩, Nat.sInf_mem (s := {j | (mapLabel Z, j) ∈ Z}) ⟨i, hi⟩⟩

/-- two maps with the same entries up to a common label have the same target -/
theorem groupMeet_target_eq {M j j' : ℕ} {Z Z' : Finset (ℕ × ℕ)} (hj : (M, j) ∈ Z) (hj' : (M, j') ∈ Z')
    (hE : ∀ a ≤ M, ∀ i, (a, i) ∈ Z ↔ (a, i) ∈ Z') :
    mapLabel Z = mapLabel Z' ∧ mapIndex Z = mapIndex Z' := by
  obtain ⟨h1, h2⟩ := groupMeet_target hj
  obtain ⟨h1', h2'⟩ := groupMeet_target hj'
  have h3 : mapLabel Z = mapLabel Z' := le_antisymm
    (Nat.sInf_le ⟨_, (hE _ h1' _).2 h2'⟩) (Nat.sInf_le ⟨_, (hE _ h1 _).1 h2⟩)
  refine ⟨h3, ?_⟩
  unfold mapIndex
  congr 1
  ext i
  rw [h3] at h1 ⊢
  exact hE _ h1 i

/-- **Within a step a searcher that still stands has kept its map.** -/
theorem GroupMeetSearcher.history (A : GroupMeetSearcher N l W Z L Ho) {σ c1 : ℕ} (h1 : 3 * tX N ≤ c1) :
    ∀ c2, c1 ≤ c2 → c2 < stepLen N → σ * stepLen N + c2 < groupLen N → W (σ * stepLen N + c2) = false →
      W (σ * stepLen N + c1) = false ∧ Z (σ * stepLen N + c1) = Z (σ * stepLen N + c2) := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  intro c2 h2
  induction c2, h2 using Nat.le_induction with
  | base => intro _ _ h; exact ⟨h, rfl⟩
  | succ c2 h2 ih =>
    intro hQ hr hw
    have hr' : σ * stepLen N + c2 + 1 < groupLen N := hr
    have hw' : W (σ * stepLen N + c2 + 1) = false := hw
    have key : W (σ * stepLen N + c2) = false ∧ Z (σ * stepLen N + c2 + 1) = Z (σ * stepLen N + c2) := by
      by_cases a1 : c2 < 4 * tX N
      · exact ⟨A.early σ c2 (by omega) (by omega) (by omega), A.keep σ c2 hr' (Or.inr ⟨a1,
        Or.inr (by omega)⟩)⟩
      by_cases a2 : c2 < 7 * tX N + hold N
      · cases h : W (σ * stepLen N + c2) with
        | true => exact absurd ((A.gone σ c2 hr' (by omega) a2 h).1.symm.trans hw') (by decide)
        | false =>
          by_cases k : (Z (σ * stepLen N + c2)).Nonempty → mapLabel (Z (σ * stepLen N + c2)) ≤ l ∧
              Ho (σ * stepLen N + c2) (mapLabel (Z (σ * stepLen N + c2)))
          · exact ⟨rfl, (A.stand σ c2 hr' (by omega) a2 h k).2⟩
          · exact absurd ((A.drop σ c2 hr' (by omega) a2 h k).1.symm.trans hw') (by decide)
      · obtain ⟨b1, b2⟩ := A.back σ c2 hr' (by omega) hQ
        exact ⟨b1.symm.trans hw', b2⟩
    obtain ⟨i1, i2⟩ := ih (by omega) (by omega) key.1
    exact ⟨i1, i2.trans key.2.symm⟩

/-- the map of the first step holds only what the searcher has read -/
theorem GroupMeetSearcher.read (A : GroupMeetSearcher N l W Z L Ho) : ∀ r ≤ 3 * tX N, ∀ a j,
    (a, j) ∈ Z r → j ≤ walkLen N ∧ Ho (tX N + j) a := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  intro r
  induction r with
  | zero => intro _ a j h; rw [A.zero.2] at h; exact absurd h (Finset.notMem_empty _)
  | succ r ih =>
    intro hr a j h
    by_cases c1 : tX N ≤ r ∧ r < 2 * tX N
    · rcases (A.look r c1.1 c1.2 a j).1 h with h | ⟨rfl, -, h⟩
      · exact ih (by omega) a j h
      · exact ⟨by omega, by rwa [show tX N + (r - tX N) = r by omega]⟩
    · have := A.keep 0 r (by omega) (by omega)
      simp only [Nat.zero_mul, Nat.zero_add] at this
      rw [this] at h
      exact ih (by omega) a j h

/-- after the tour of the first step a map only loses entries -/
theorem GroupMeetSearcher.sub_step (A : GroupMeetSearcher N l W Z L Ho) {r : ℕ} (h2 : 2 * tX N ≤ r)
    (hr : r + 1 < groupLen N) : Z (r + 1) ⊆ Z r := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  obtain ⟨σ, c, hc, rfl⟩ := groupMeet_split N r
  by_cases a0 : c + 1 = stepLen N
  · rw [(A.reset σ c hr a0).2]
  by_cases a1 : c < 4 * tX N
  · rw [A.keep σ c hr (by
      rcases Nat.eq_zero_or_pos σ with h | h
      · subst h; exact Or.inr ⟨a1, Or.inr (by omega)⟩
      · exact Or.inr ⟨a1, Or.inl (by omega)⟩)]
  by_cases a2 : c < 7 * tX N + hold N
  · cases h : W (σ * stepLen N + c) with
    | true => rw [(A.gone σ c hr (by omega) a2 h).2]
    | false =>
      by_cases k : (Z (σ * stepLen N + c)).Nonempty → mapLabel (Z (σ * stepLen N + c)) ≤ l ∧
          Ho (σ * stepLen N + c) (mapLabel (Z (σ * stepLen N + c)))
      · rw [(A.stand σ c hr (by omega) a2 h k).2]
      · rw [(A.drop σ c hr (by omega) a2 h k).2]; exact Finset.erase_subset _ _
  · rw [(A.back σ c hr (by omega) (by omega)).2]

theorem GroupMeetSearcher.sub (A : GroupMeetSearcher N l W Z L Ho) {r : ℕ} (h2 : 2 * tX N ≤ r) :
    ∀ r', r ≤ r' → r' < groupLen N → Z r' ⊆ Z r := by
  intro r' h
  induction r', h using Nat.le_induction with
  | base => intro _; exact Finset.Subset.refl _
  | succ r' h ih => intro hr; exact (A.sub_step (by omega) hr).trans (ih (by omega))

theorem groupMeetLow_card {M : ℕ} {Z Z' : Finset (ℕ × ℕ)} (hs : Z' ⊆ Z) :
    (groupMeetLow M Z').card ≤ (groupMeetLow M Z).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

/-- **An update removes an entry up to the smallest good label.** -/
theorem GroupMeetSearcher.lose (A : GroupMeetSearcher N l W Z L Ho) {M j σ : ℕ}
    (hP : ∀ r, 2 * tX N ≤ r → r < groupLen N → (M, j) ∈ Z r) : ∀ c, 3 * tX N ≤ c → c < stepLen N →
    σ * stepLen N + c < groupLen N → W (σ * stepLen N + c) = true →
    (groupMeetLow M (Z (σ * stepLen N + c))).card < (groupMeetLow M (Z (σ * stepLen N + 3 * tX N))).card
      := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  intro c h3
  induction c, h3 using Nat.le_induction with
  | base =>
    intro hQ hr hw
    exact absurd ((A.early σ _ hQ hr (by omega)).symm.trans hw) (by decide)
  | succ c h3 ih =>
    intro hQ hr hw
    have hr' : σ * stepLen N + c + 1 < groupLen N := hr
    have hw' : W (σ * stepLen N + c + 1) = true := hw
    have hsub := groupMeetLow_card (M := M) (A.sub_step (r := σ * stepLen N + c) (by omega) hr')
    cases h : W (σ * stepLen N + c) with
    | true => exact hsub.trans_lt (ih (by omega) (by omega) h)
    | false =>
      have a1 : ¬ c < 4 * tX N := fun h4 =>
        absurd ((A.early σ (c + 1) (by omega) hr (by omega)).symm.trans hw) (by decide)
      have a2 : c < 7 * tX N + hold N := by
        by_contra h5
        exact absurd (((A.back σ c hr' (by omega) hQ).1.trans h).symm.trans hw') (by decide)
      have hlt : (groupMeetLow M (Z (σ * stepLen N + c + 1))).card <
          (groupMeetLow M (Z (σ * stepLen N + c))).card := by
        by_cases k : (Z (σ * stepLen N + c)).Nonempty → mapLabel (Z (σ * stepLen N + c)) ≤ l ∧
            Ho (σ * stepLen N + c) (mapLabel (Z (σ * stepLen N + c)))
        · exact absurd ((A.stand σ c hr' (by omega) a2 h k).1.symm.trans hw') (by decide)
        · obtain ⟨b1, b2⟩ := groupMeet_target (hP (σ * stepLen N + c) (by omega) (by omega))
          rw [(A.drop σ c hr' (by omega) a2 h k).2]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.filter_subset_filter _ (Finset.erase_subset _ _), fun he => ?_⟩)
          have : (mapLabel (Z (σ * stepLen N + c)), mapIndex (Z (σ * stepLen N + c))) ∈
              groupMeetLow M (Z (σ * stepLen N + c)) := Finset.mem_filter.2 ⟨b2, b1⟩
          rw [← he] at this
          exact Finset.notMem_erase _ _ (Finset.mem_filter.1 this).1
      exact hlt.trans_le (groupMeetLow_card (A.sub (by omega) _ (by omega) (by omega)))

/-- **Searchers of one class behave alike**, as far as labels up to `M` go. -/
theorem GroupMeetSearcher.alike (A : GroupMeetSearcher N l W Z L Ho)
    (A' : GroupMeetSearcher N l' W' Z' L' Ho') {M j j' : ℕ} (hl : M ≤ l) (hl' : M ≤ l')
    (hP : ∀ r, 2 * tX N ≤ r → r < groupLen N → (M, j) ∈ Z r)
    (hP' : ∀ r, 2 * tX N ≤ r → r < groupLen N → (M, j') ∈ Z' r)
    (hs : ∀ r < groupLen N, L r = L' r → ∀ a, Ho r a ↔ Ho' r a) :
    ∀ r < groupLen N, W r = W' r ∧ ∀ a ≤ M, ∀ i, (a, i) ∈ Z r ↔ (a, i) ∈ Z' r := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  intro r
  induction r with
  | zero =>
    intro _
    rw [A.zero.1, A.zero.2, A'.zero.1, A'.zero.2]
    exact ⟨rfl, fun _ _ _ => Iff.rfl⟩
  | succ r ih =>
    intro hr
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hsr := hs r (by omega)
    obtain ⟨σ, c, hc, rfl⟩ := groupMeet_split N r
    by_cases c0 : c + 1 = stepLen N
    · obtain ⟨a1, a2⟩ := A.reset σ c hr c0
      obtain ⟨b1, b2⟩ := A'.reset σ c hr c0
      rw [a1, a2, b1, b2]; exact ⟨rfl, i2⟩
    by_cases c1 : c < 4 * tX N
    · have a1 := A.early σ (c + 1) (by omega) hr (by omega)
      have b1 := A'.early σ (c + 1) (by omega) hr (by omega)
      refine ⟨a1.trans b1.symm, ?_⟩
      by_cases c2 : σ = 0 ∧ tX N ≤ c ∧ c < 2 * tX N
      · obtain ⟨rfl, c2, c3⟩ := c2
        simp only [Nat.zero_mul, Nat.zero_add] at i2 hsr ⊢
        intro a ha i
        have := hsr ((A.lookL c c2 c3).trans (A'.lookL c c2 c3).symm) a
        rw [A.look c c2 c3, A'.look c c2 c3, i2 a ha i, this]
        have h1 : a ≤ l := by omega
        have h2 : a ≤ l' := by omega
        simp only [h1, h2]
      · have hk : c < tX N ∨ (c < 4 * tX N ∧ (σ ≠ 0 ∨ 2 * tX N ≤ c)) := by
          by_cases hσ : σ = 0
          · have : ¬ (tX N ≤ c ∧ c < 2 * tX N) := fun h => c2 ⟨hσ, h⟩
            omega
          · exact Or.inr ⟨c1, Or.inl hσ⟩
        rw [A.keep σ c hr hk, A'.keep σ c hr hk]; exact i2
    by_cases c2 : c < 7 * tX N + hold N
    · cases h : W (σ * stepLen N + c) with
      | true =>
        obtain ⟨a1, a2⟩ := A.gone σ c hr (by omega) c2 h
        obtain ⟨b1, b2⟩ := A'.gone σ c hr (by omega) c2 (i1.symm.trans h)
        rw [a1, a2, b1, b2]; exact ⟨rfl, i2⟩
      | false =>
        have h' := i1.symm.trans h
        have p1 := hP (σ * stepLen N + c) (by omega) (by omega)
        have p2 := hP' (σ * stepLen N + c) (by omega) (by omega)
        obtain ⟨t1, t2⟩ := groupMeet_target_eq p1 p2 i2
        have t3 := (groupMeet_target p1).1
        have hL : L (σ * stepLen N + c) = L' (σ * stepLen N + c) := by
          rw [A.standL σ c (by omega) (by omega) c2.le h, A'.standL σ c (by omega) (by omega) c2.le h']
          unfold timelineIdx
          rw [ite_eq_left ⟨_, p1⟩, ite_eq_left ⟨_, p2⟩, t2]
        have hH := hsr hL (mapLabel (Z (σ * stepLen N + c)))
        have hiff : ((Z (σ * stepLen N + c)).Nonempty → mapLabel (Z (σ * stepLen N + c)) ≤ l ∧
            Ho (σ * stepLen N + c) (mapLabel (Z (σ * stepLen N + c)))) ↔
            ((Z' (σ * stepLen N + c)).Nonempty → mapLabel (Z' (σ * stepLen N + c)) ≤ l' ∧
            Ho' (σ * stepLen N + c) (mapLabel (Z' (σ * stepLen N + c)))) := by
          rw [← t1, ← hH]
          exact ⟨fun k _ => ⟨by omega, (k ⟨_, p1⟩).2⟩, fun k _ => ⟨by omega, (k ⟨_, p2⟩).2⟩⟩
        by_cases k : (Z (σ * stepLen N + c)).Nonempty → mapLabel (Z (σ * stepLen N + c)) ≤ l ∧
            Ho (σ * stepLen N + c) (mapLabel (Z (σ * stepLen N + c)))
        · obtain ⟨a1, a2⟩ := A.stand σ c hr (by omega) c2 h k
          obtain ⟨b1, b2⟩ := A'.stand σ c hr (by omega) c2 h' (hiff.1 k)
          rw [a1, a2, b1, b2]; exact ⟨rfl, i2⟩
        · obtain ⟨a1, a2⟩ := A.drop σ c hr (by omega) c2 h k
          obtain ⟨b1, b2⟩ := A'.drop σ c hr (by omega) c2 h' fun k' => k (hiff.2 k')
          rw [a1, a2, b1, b2, ← t1, ← t2]
          refine ⟨rfl, fun a ha i => ?_⟩
          rw [Finset.mem_erase, Finset.mem_erase, i2 a ha i]
    · obtain ⟨a1, a2⟩ := A.back σ c hr (by omega) (by omega)
      obtain ⟨b1, b2⟩ := A'.back σ c hr (by omega) (by omega)
      rw [a1, a2, b1, b2]; exact ⟨i1, i2⟩

end searcher

/-! ## D. The good agents of a run -/

section runs
variable {N k f : ℕ} {w : GraphAgentInstance}
  {h : ((groupProgram St.init (gather N) stop).runAlgorithm k).program.agents = w.team}
  {e : Run N k w} {F : Set (Ag N k)}

/-- a searcher in phase Process is on `v` -/
def groupMeetSeek (e : Run N k w) (t : ℕ) (v : Fin w.n) : Prop :=
  ∃ x : Ag N k, agentPosition e t x = v ∧ (S e t x).seeks

/-- a follower that attends is on `v` -/
def groupMeetAttend (e : Run N k w) (t : ℕ) (v : Fin w.n) : Prop :=
  ∃ x : Ag N k, agentPosition e t x = v ∧ (S e t x).attends

/-- a follower that attends on `v` shows the label `a` -/
def groupMeetHost (e : Run N k w) (t : ℕ) (v : Fin w.n) (a : ℕ) : Prop :=
  ∃ x : Ag N k, agentPosition e t x = v ∧ (S e t x).attends ∧ (shown e t x).1.getD 0 = a

/-- the node of `i` in round `r` of a half -/
noncomputable abbrev groupMeetAt (e : Run N k w) (b : ℕ) (hf : Bool) (i : Ag N k) (r : ℕ) : Fin w.n :=
  agentPosition e (halfStart e i b hf + r) i

/-- the state of `i` in round `r` of a half -/
noncomputable abbrev groupMeetSt (e : Run N k w) (b : ℕ) (hf : Bool) (i : Ag N k) (r : ℕ) : St :=
  S e (halfStart e i b hf + r) i

theorem groupMeet_mem {t : ℕ} {i : Ag N k} {P : Option ℕ × St → Prop} (hi : ¬ P (shown e t i)) :
    (∃ y ∈ others e t i, P y) ↔ ∃ x, agentPosition e t x = agentPosition e t i ∧ P (shown e t x) := by
  classical
  unfold others
  constructor
  · rintro ⟨y, hy, hP⟩
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have hx : x ∈ Finset.univ.filter fun a => a ≠ i ∧ agentPosition e t a = agentPosition e t i := hx
    exact ⟨x, (Finset.mem_filter.1 hx).2.2, hP⟩
  · rintro ⟨x, hx, hP⟩
    have hx : x ∈ Finset.univ.filter fun a => a ≠ i ∧ agentPosition e t a = agentPosition e t i :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hi (h ▸ hP), hx⟩
    exact ⟨_, Multiset.mem_map.2 ⟨x, hx, rfl⟩, hP⟩

theorem groupMeet_seeker {t : ℕ} {i : Ag N k} (hi : ¬ (S e t i).seeks) (l : ℕ) (s : St) :
    (obs N l (others e t i) s).seeker = true ↔ groupMeetSeek e t (agentPosition e t i) := by
  simp only [obs, decide_eq_true_iff]
  exact groupMeet_mem (P := fun y => y.2.seeks) hi

theorem groupMeet_host {t : ℕ} {i : Ag N k} (hi : ¬ (S e t i).attends) (l : ℕ) (s : St) :
    (obs N l (others e t i) s).host = true ↔ groupMeetAttend e t (agentPosition e t i) := by
  simp only [obs, decide_eq_true_iff]
  exact groupMeet_mem (P := fun y => y.2.attends) hi

theorem groupMeet_hosts {t : ℕ} {i : Ag N k} (hi : ¬ (S e t i).attends) (l : ℕ) (s : St) (a : ℕ) :
    a ∈ (obs N l (others e t i) s).hosts ↔ a ≤ l ∧ groupMeetHost e t (agentPosition e t i) a := by
  classical
  have h1 := groupMeet_mem (e := e) (t := t) (i := i)
    (P := fun y => y.2.attends ∧ y.1.getD 0 = a) fun h => hi h.1
  unfold groupMeetHost
  rw [← h1]
  simp only [obs, labels, Multiset.mem_toFinset, Multiset.mem_filter, Multiset.mem_map]
  constructor
  · rintro ⟨⟨y, ⟨hy, hy'⟩, hya⟩, ha⟩; exact ⟨ha, y, hy, hy', hya⟩
  · rintro ⟨ha, y, hy, hy', hya⟩; exact ⟨⟨y, ⟨hy, hy'⟩, hya⟩, ha⟩

/-- a round of phase Process: phase, clock, half, node, role, block -/
theorem groupMeet_base (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    (hf : Bool) {r : ℕ} (hr : r < groupLen N) :
    (groupMeetSt e b hf i r).ph = .group ∧ (groupMeetSt e b hf i r).clk = r ∧
    (groupMeetSt e b hf i r).h2 = hf ∧ TimelineGroup N (groupMeetSt e b hf i r) ∧
    groupMeetAt e b hf i r = timelineSpot w N (groupMeetAt e b hf i 0) (groupMeetSt e b hf i r).st.length ∧
    (groupMeetSt e b hf i r).searcher = (S e (halfStart e i b hf) i).searcher ∧
    blk N (groupMeetSt e b hf i r) = b := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  obtain ⟨κ, ℓ, C, H⟩ := timeline_half T hS hi hf
  have ho : timelineOff N hf ≤ halfLen N := by unfold timelineOff; split_ifs <;> omega
  have hH : ∀ r, blockStart e i b + (timelineOff N hf + r) = halfStart e i b hf + r := fun r => by
    show _ = blockStart e i b + timelineOff N hf + r; omega
  have rho : ∀ r < groupLen N, (groupMeetSt e b hf i r).rho = (S e (blockStart e i b) i).rho := by
    intro r hr
    have := (timeline_const T hS hi (c := timelineOff N hf + r) (by omega)
      (Or.inr (Or.inl (by rw [hH]; exact (H.group r hr).1)))).1
    rwa [hH] at this
  obtain ⟨g1, g2, g3, g4, g5⟩ := H.group r hr
  have g0 := (H.group 0 (by omega)).2.2.1
  refine ⟨g1, g2, g3, g4, g5.1, ?_, ?_⟩
  · have r0 := rho 0 (by omega)
    have r1 := rho r hr
    change (S e (halfStart e i b hf) i).h2 = hf at g0
    change (S e (halfStart e i b hf) i).rho = _ at r0
    unfold St.searcher
    rw [r1, r0, g0, g3]
  · have h1 := (timeline_live T hS hi (c := timelineOff N hf + r) (by omega)).1.blk_eq.1
    rwa [hH] at h1

/-- the next round of phase Process -/
theorem groupMeet_next (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    (hf : Bool) {r : ℕ} (hr : r < groupLen N) : ∃ d arr, ∀ G, G = (groupStep N w.D d arr
      (obs N (lab h i) (others e (halfStart e i b hf + r) i) (groupMeetSt e b hf i r))
      (groupMeetSt e b hf i r)).1 →
    G.walk = (groupMeetSt e b hf i (r + 1)).walk ∧ G.Z = (groupMeetSt e b hf i (r + 1)).Z ∧
      G.st = (groupMeetSt e b hf i (r + 1)).st := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have ho : timelineOff N hf ≤ halfLen N := by unfold timelineOff; split_ifs <;> omega
  have hH : blockStart e i b + (timelineOff N hf + r) = halfStart e i b hf + r := by
    show _ = blockStart e i b + timelineOff N hf + r; omega
  have h1 := (timeline_live_next T hS hi (c := timelineOff N hf + r) (by omega)).1
  rw [hH] at h1
  have hR : timelineRound h e (halfStart e i b hf + r) i = groupStep N w.D _ _ _ _ :=
    timeline_step_group (groupMeet_base T hS hi hf hr).1
  rw [hR] at h1
  refine ⟨w.G.degree (agentPosition e (halfStart e i b hf + r) i),
    (PortGraph.mask w.G).rev (agentPosition e (halfStart e i b hf + r) i), ?_⟩
  rintro G rfl
  have h2 : groupMeetSt e b hf i (r + 1) = _ := h1
  rw [h2]
  exact ⟨rfl, rfl, rfl⟩

theorem groupMeet_startGroup (hf : Bool) (s : St) : (startGroup hf s).Z = ∅ := rfl

/-- in the last round of the first half an agent waits -/
theorem groupMeet_idle {b : ℕ} {s : St} (hP : TimelinePhase N b (halfLen N - 1) s) :
    s.ph = .idle ∧ s.h2 = false := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  have hof : timelineOff N false = 0 := rfl
  have hot : timelineOff N true = halfLen N := rfl
  rcases hP with ⟨hp, hc, hG⟩ | ⟨hp, hc, h1, h2, h3, h4, h5⟩ |
    ⟨hp, hc, h1, hM⟩ | ⟨hp, hh, h1, h2, h3⟩ | ⟨hp, hh, h0, h1, h2, h3⟩ |
    ⟨hp, hh, h0, h1, h2, h3⟩ | ⟨hp, hh, h0, hb, h1, h2, h3⟩ | ⟨hp, hh, h1, h2, h3⟩ |
    ⟨hp, hh, hb, h1, h2, h3⟩
  · have := hG.lt
    exfalso; cases h6 : s.h2 <;> rw [h6] at hc <;> omega
  · exfalso; cases h6 : s.h2 <;> rw [h6] at hc <;> omega
  · have := hM.le
    exfalso; cases h6 : s.h2 <;> rw [h6] at hc <;> omega
  · exact ⟨hp, hh⟩
  all_goals omega

/-- a half begins with an empty map -/
theorem groupMeet_empty (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    (hf : Bool) : (groupMeetSt e b hf i 0).Z = ∅ := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := timeline_numbers N
  cases hf with
  | false =>
    obtain ⟨s, a, h1, -⟩ := timeline_start T hS hi
    show (S e (blockStart e i b) i).Z = ∅
    rw [h1]
    unfold startBlock startGroup; rfl
  | true =>
    have hc : halfLen N - 1 ≤ halfLen N + groupLen N + goAt N + 2 + 3 * learnWin N := by omega
    have h1 := (timeline_live T hS hi hc).1
    have h2 := (timeline_live_next T hS hi hc).1
    have h3 : (S e (blockStart e i b + (halfLen N - 1)) i).ph = .idle ∧
        (S e (blockStart e i b + (halfLen N - 1)) i).h2 = false := by
      exact groupMeet_idle h1.2.2
    have h4 : blockStart e i b + (halfLen N - 1) + 1 = halfStart e i b true + 0 := by
      show _ = blockStart e i b + halfLen N + 0; omega
    rw [h4] at h2
    show (S e (halfStart e i b true + 0) i).Z = ∅
    rw [h2]
    unfold timelineRound step
    simp only [h3.1]
    unfold idleStep
    rw [ite_eq_left ⟨h3.2, by rw [h1.blk_eq.2]; omega⟩]
    exact groupMeet_startGroup _ _

/-- a round of a step, as quotient and rest -/
theorem groupMeet_divmod {N σ c : ℕ} (hc : c < stepLen N) :
    (σ * stepLen N + c) / stepLen N = σ ∧ (σ * stepLen N + c) % stepLen N = c :=
  (Nat.div_mod_unique (by omega)).2 ⟨by rw [Nat.mul_comm]; omega, hc⟩

/-- **A good follower in a half** -/
theorem groupMeet_follower (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    (hf : Bool) (hs : (S e (halfStart e i b hf) i).searcher = false) :
    GroupMeetFollower N (fun r => (groupMeetSt e b hf i r).walk) (fun r => (groupMeetSt e b hf i
      r).st.length)
      (fun r => groupMeetSeek e (halfStart e i b hf + r) (groupMeetAt e b hf i r))
      (fun r => groupMeetAttend e (halfStart e i b hf + r) (groupMeetAt e b hf i r)) := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  have fit : ∀ r < groupLen N, TimelineFollow N (r % stepLen N) (groupMeetSt e b hf i r).walk
      (groupMeetSt e b hf i r).st.length := fun r hr => by
    obtain ⟨-, g2, -, g4, -, g6, -⟩ := groupMeet_base T hS hi hf hr
    have := g4.fit.follow (g6.trans hs)
    rwa [g2] at this
  have one : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → c < stepLen N → ∃ ob : Obs,
      ((c + 1 = stepLen N → (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk = false) ∧
      (c + 1 ≠ stepLen N → 5 * tX N ≤ c → c < 8 * tX N + hold N →
        ((groupMeetSt e b hf i (σ * stepLen N + c)).walk = false →
          (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk = !ob.seeker ∧
          (groupMeetSt e b hf i (σ * stepLen N + c + 1)).st.length =
            (groupMeetSt e b hf i (σ * stepLen N + c)).st.length) ∧
        ((groupMeetSt e b hf i (σ * stepLen N + c)).walk = true →
          (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk = true ∧
          (c < 6 * tX N ∨ ob.host =
            true ∨ walkLen N ≤ (groupMeetSt e b hf i (σ * stepLen N + c)).st.length →
            (groupMeetSt e b hf i (σ * stepLen N + c + 1)).st.length =
              (groupMeetSt e b hf i (σ * stepLen N + c)).st.length) ∧
          (¬ (c < 6 * tX N ∨ ob.host =
            true ∨ walkLen N ≤ (groupMeetSt e b hf i (σ * stepLen N + c)).st.length) →
            (groupMeetSt e b hf i (σ * stepLen N + c + 1)).st.length =
              (groupMeetSt e b hf i (σ * stepLen N + c)).st.length + 1))) ∧
      (c + 1 ≠ stepLen N → 8 * tX N + hold N ≤ c → (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk =
        (groupMeetSt e b hf i (σ * stepLen N + c)).walk ∧
        (groupMeetSt e b hf i (σ * stepLen N + c + 1)).st.length =
          (groupMeetSt e b hf i (σ * stepLen N + c)).st.length - 1)) ∧
      (ob.seeker = true ↔ groupMeetSeek e (halfStart e i b hf + (σ * stepLen N + c))
        (groupMeetAt e b hf i (σ * stepLen N + c))) ∧
      ((groupMeetSt e b hf i (σ * stepLen N + c)).walk = true → (ob.host = true ↔ groupMeetAttend e
        (halfStart e i b hf + (σ * stepLen N + c)) (groupMeetAt e b hf i (σ * stepLen N + c)))) :=
          fun σ c hr hc => by
    obtain ⟨g1, g2, -, -, -, g6, -⟩ := groupMeet_base T hS hi hf (r := σ * stepLen N + c) (by omega)
    obtain ⟨d, arr, hn⟩ := groupMeet_next T hS hi hf (r := σ * stepLen N + c) (by omega)
    obtain ⟨e1, -, e3⟩ := hn _ rfl
    have R := groupMeet_follow (N := N) (D := w.D) (d := d) (arr := arr)
      (ob := obs N (lab h i) (others e (halfStart e i b hf + (σ * stepLen N + c)) i)
        (groupMeetSt e b hf i (σ * stepLen N + c))) (groupMeetSt e b hf i (σ * stepLen N + c))
      (g6.trans hs) (by rw [g2]; omega) (c := c) (by rw [g2]; exact (groupMeet_divmod hc).2)
    dsimp only at R
    rw [e1, e3] at R
    have hsk := groupMeet_seeker (e := e) (t := halfStart e i b hf + (σ * stepLen N + c)) (i := i)
      (fun hh => by have := hh.2.symm.trans (g6.trans hs); exact absurd this (by decide)) (lab h i)
      (groupMeetSt e b hf i (σ * stepLen N + c))
    have hho := fun hw : (groupMeetSt e b hf i (σ * stepLen N + c)).walk = true =>
      groupMeet_host (e := e) (t := halfStart e i b hf + (σ * stepLen N + c)) (i := i)
      (fun hh => by have := hh.2.2.symm.trans hw; exact absurd this (by decide)) (lab h i)
      (groupMeetSt e b hf i (σ * stepLen N + c))
    exact ⟨_, R, hsk, hho⟩
  constructor
  · intro σ c hc hr h5
    exact (fit _ hr).early (by rw [(groupMeet_divmod hc).2]; exact h5)
  · intro r hr hw; exact (fit r hr).sits hw
  · intro r hr; exact (groupMeet_base T hS hi hf hr).2.2.2.1.fit.len
  · intro σ c hr h5 h8 hw hk
    obtain ⟨ob, ⟨-, R, -⟩, hsk, -⟩ := one σ c hr (by omega)
    have := ((R (by omega) h5 h8).1 hw).1
    rw [hsk.2 hk] at this
    exact this
  · intro σ c hr h5 h8 hw hk
    obtain ⟨ob, ⟨-, R, -⟩, hsk, -⟩ := one σ c hr (by omega)
    obtain ⟨a1, a2⟩ := (R (by omega) h5 h8).1 hw
    rw [Bool.eq_false_iff.2 fun h => hk (hsk.1 h)] at a1
    exact ⟨a1, a2.trans ((fit _ (by omega)).sits hw)⟩
  · intro σ c hr h5 h8 hw hk
    obtain ⟨ob, ⟨-, R, -⟩, -, hho⟩ := one σ c hr (by omega)
    obtain ⟨a1, a2, -⟩ := (R (by omega) h5 h8).2 hw
    exact ⟨a1, a2 (by rw [hho hw]; exact hk)⟩
  · intro σ c hr h5 h8 hw hk
    obtain ⟨ob, ⟨-, R, -⟩, -, hho⟩ := one σ c hr (by omega)
    obtain ⟨a1, -, a2⟩ := (R (by omega) h5 h8).2 hw
    exact ⟨a1, a2 (by rw [hho hw]; exact hk)⟩
  · intro σ c hr h8 hc
    obtain ⟨ob, ⟨-, -, R⟩, -⟩ := one σ c hr (by omega)
    exact R (by omega) h8
  · intro σ c hr hc
    obtain ⟨ob, ⟨R, -⟩, -⟩ := one σ c hr (by omega)
    exact R hc

/-- **A good searcher in a half** -/
theorem groupMeet_searcher (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i : Ag N k} (hi : Good w i)
    (hf : Bool) (hs : (S e (halfStart e i b hf) i).searcher = true) :
    GroupMeetSearcher N (lab h i) (fun r => (groupMeetSt e b hf i r).walk)
      (fun r => (groupMeetSt e b hf i r).Z) (fun r => (groupMeetSt e b hf i r).st.length)
      (fun r => groupMeetHost e (halfStart e i b hf + r) (groupMeetAt e b hf i r)) := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  have fit : ∀ σ c, c < stepLen N → σ * stepLen N + c < groupLen N →
      TimelineSearch N σ c (groupMeetSt e b hf i (σ * stepLen N + c)).walk
      (groupMeetSt e b hf i (σ * stepLen N + c)).st.length (groupMeetSt e b hf i (σ * stepLen N + c)).Z :=
    fun σ c hc hr => by
      obtain ⟨-, g2, -, g4, -, g6, -⟩ := groupMeet_base T hS hi hf hr
      have := g4.fit.search (g6.trans hs)
      rwa [g2, (groupMeet_divmod hc).1, (groupMeet_divmod hc).2] at this
  have one : ∀ σ c, σ * stepLen N + c + 1 < groupLen N → c < stepLen N → ∃ ob : Obs,
      ((c + 1 = stepLen N → (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk = false ∧
        (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z = (groupMeetSt e b hf i (σ * stepLen N + c)).Z) ∧
      (tX N ≤ c → c < 2 * tX N → σ = 0 → (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk =
        (groupMeetSt e b hf i (σ * stepLen N + c)).walk ∧
        (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z =
          (groupMeetSt e b hf i (σ * stepLen N + c)).Z ∪ ob.hosts.image fun a => (a,
          (groupMeetSt e b hf i (σ * stepLen N + c)).st.length)) ∧
      (c < tX N ∨ (c < 4 * tX N ∧ (σ ≠ 0 ∨ 2 * tX N ≤ c)) →
        (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk =
        (groupMeetSt e b hf i (σ * stepLen N + c)).walk ∧
        (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z = (groupMeetSt e b hf i (σ * stepLen N + c)).Z) ∧
      (4 * tX N ≤ c → c < 7 * tX N + hold N →
        ((groupMeetSt e b hf i (σ * stepLen N + c)).walk = true →
          (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk = true ∧
          (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z = (groupMeetSt e b hf i (σ * stepLen N + c)).Z) ∧
        ((groupMeetSt e b hf i (σ * stepLen N + c)).walk = false →
          (groupMeetSt e b hf i (σ * stepLen N + c)).Z.Nonempty ∧
          mapLabel (groupMeetSt e b hf i (σ * stepLen N + c)).Z ∉ ob.hosts →
          (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk = true ∧
          (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z =
            (groupMeetSt e b hf i (σ * stepLen N + c)).Z.erase (mapLabel (groupMeetSt e b hf i (σ *
            stepLen N + c)).Z, mapIndex (groupMeetSt e b hf i (σ * stepLen N + c)).Z)) ∧
        ((groupMeetSt e b hf i (σ * stepLen N + c)).walk = false →
          ¬ ((groupMeetSt e b hf i (σ * stepLen N + c)).Z.Nonempty ∧
          mapLabel (groupMeetSt e b hf i (σ * stepLen N + c)).Z ∉ ob.hosts) →
          (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk = false ∧
            (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z =
            (groupMeetSt e b hf i (σ * stepLen N + c)).Z)) ∧
      (c + 1 ≠ stepLen N → 7 * tX N + hold N ≤ c → (groupMeetSt e b hf i (σ * stepLen N + c + 1)).walk =
        (groupMeetSt e b hf i (σ * stepLen N + c)).walk ∧
        (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z = (groupMeetSt e b hf i (σ * stepLen N + c)).Z)) ∧
      ∀ a, a ∈ ob.hosts ↔ a ≤ lab h i ∧ groupMeetHost e (halfStart e i b hf + (σ * stepLen N + c))
        (groupMeetAt e b hf i (σ * stepLen N + c)) a := fun σ c hr hc => by
    obtain ⟨g1, g2, -, -, -, g6, -⟩ := groupMeet_base T hS hi hf (r := σ * stepLen N + c) (by omega)
    obtain ⟨d, arr, hn⟩ := groupMeet_next T hS hi hf (r := σ * stepLen N + c) (by omega)
    obtain ⟨e1, e2, -⟩ := hn _ rfl
    have R := groupMeet_search (N := N) (D := w.D) (d := d) (arr := arr)
      (ob := obs N (lab h i) (others e (halfStart e i b hf + (σ * stepLen N + c)) i)
        (groupMeetSt e b hf i (σ * stepLen N + c))) (groupMeetSt e b hf i (σ * stepLen N + c))
      (g6.trans hs) (by rw [g2]; omega) (c := c) (σ := σ) (by rw [g2]; exact (groupMeet_divmod hc).2)
      (by rw [g2]; exact (groupMeet_divmod hc).1)
    dsimp only at R
    rw [e1, e2] at R
    have hho := groupMeet_hosts (e := e) (t := halfStart e i b hf + (σ * stepLen N + c)) (i := i)
      (fun hh => by have := hh.2.1.symm.trans (g6.trans hs); exact absurd this (by decide)) (lab h i)
      (groupMeetSt e b hf i (σ * stepLen N + c))
    exact ⟨_, R, hho⟩
  have cond : ∀ {Z : Finset (ℕ × ℕ)} {A : Finset ℕ} {B : ℕ → Prop} (_ : ∀ a, a ∈ A ↔ a ≤ lab h i ∧ B a),
      (Z.Nonempty ∧ mapLabel Z ∉ A) ↔ ¬ (Z.Nonempty → mapLabel Z ≤ lab h i ∧ B (mapLabel Z)) := by
    intro Z A B hA
    rw [hA]; tauto
  constructor
  · refine ⟨?_, groupMeet_empty T hS hi hf⟩
    have := (fit 0 0 (by omega) (by omega)).early (by omega)
    rwa [Nat.zero_mul] at this
  · intro σ c hc hr h4
    exact (fit σ c hc hr).early h4
  · intro c h1 h2
    have := (fit 0 c (by omega) (by omega)).look h1 (by omega)
    rw [ite_eq_left rfl, Nat.zero_mul, Nat.zero_add] at this
    refine this.trans ?_
    unfold timelineTour
    exact ite_eq_left (by omega)
  · intro c h1 h2 a j
    obtain ⟨ob, ⟨-, R, -⟩, hho⟩ := one 0 c (by omega) (by omega)
    have R := (R h1 h2 rfl).2
    have hL := (fit 0 c (by omega) (by omega)).look h1 (by omega)
    rw [ite_eq_left rfl] at hL
    unfold timelineTour at hL
    rw [ite_eq_left (by omega)] at hL
    simp only [Nat.zero_mul, Nat.zero_add] at R hho hL
    show (a, j) ∈ (groupMeetSt e b hf i (c + 1)).Z ↔ _
    rw [R, Finset.mem_union, Finset.mem_image, hL]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a', ha, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨rfl, (hho _).1 ha⟩
    · rintro ⟨rfl, ha⟩
      exact ⟨a, (hho a).2 ha, rfl⟩
  · intro σ c hr hc
    obtain ⟨ob, ⟨-, -, R, -⟩, -⟩ := one σ c hr (by omega)
    exact (R hc).2
  · intro σ c hr h4 h7 hw
    exact (fit σ c (by omega) hr).stand h4 h7 hw
  · intro σ c hr h4 h7 hw
    obtain ⟨ob, ⟨-, -, -, R, -⟩, -⟩ := one σ c hr (by omega)
    exact (R h4 h7).1 hw
  · intro σ c hr h4 h7 hw hk
    obtain ⟨ob, ⟨-, -, -, R, -⟩, hho⟩ := one σ c hr (by omega)
    exact (R h4 h7).2.2 hw fun hh => (cond hho).1 hh hk
  · intro σ c hr h4 h7 hw hk
    obtain ⟨ob, ⟨-, -, -, R, -⟩, hho⟩ := one σ c hr (by omega)
    exact (R h4 h7).2.1 hw ((cond hho).2 hk)
  · intro σ c hr h7 hc
    obtain ⟨ob, ⟨-, -, -, -, R⟩, -⟩ := one σ c hr (by omega)
    exact R (by omega) h7
  · intro σ c hr hc
    obtain ⟨ob, ⟨R, -⟩, -⟩ := one σ c hr (by omega)
    exact R hc

/-! ## E. The smallest good label, the quiet step and the quiet round -/

/-- the earliest round in which a good agent can start the half -/
noncomputable def groupMeetZero (e : Run N k w) (b : ℕ) (hf : Bool) : ℕ :=
  firstGoodWake e + tX N + b * blockLen N + if hf = true then halfLen N else 0

/-- the good agents start a half within `P(N)` rounds (Lemma 4.1) -/
theorem groupMeet_start (T : Team N f h e F) {i : Ag N k} (hi : Good w i) (b : ℕ) (hf : Bool) :
    groupMeetZero e b hf ≤ halfStart e i b hf ∧ halfStart e i b hf ≤ groupMeetZero e b hf + walkLen N := by
  obtain ⟨h1, h2⟩ := (timeline_lemma41 T).1 i hi
  unfold groupMeetZero halfStart blockStart
  omega

/-- **Few nodes, many good agents**: they meet. -/
theorem groupMeet_nodes (T : Team N f h e F) {b : ℕ} {hf : Bool} (hS : Starts e h b) {t : ℕ}
    (h1 : groupMeetZero e b hf + walkLen N ≤ t) (h2 : t < groupMeetZero e b hf + groupLen N)
    (V : Finset (Fin w.n)) (hV : V.card ≤ f + 1) (hin : ∀ i : Ag N k, Good w i → agentPosition e t i ∈ V) :
    Meets e f b hf := by
  classical
  obtain ⟨v, -, hv⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := goodTeamOf (p := ((groupProgram St.init (gather N) stop).runAlgorithm k).program) (w := w))
    (t := V) (f := fun i => agentPosition e t i) (n := 5 * f + 1) hin (by
      rw [good_card h]
      have h3 := strong_le T.many
      have h4 := Nat.mul_le_mul_right (5 * f + 1) hV
      rw [Nat.mul_comm (f + 1)] at h4
      omega)
  refine ⟨t, v, le_trans hv (Finset.card_le_card fun i hi => ?_)⟩
  obtain ⟨hg, hp⟩ := Finset.mem_filter.1 hi
  obtain ⟨s1, s2⟩ := groupMeet_start T hg b hf
  obtain ⟨g1, -, g3, -, -, -, g7⟩ := groupMeet_base T hS hg hf (r := t - halfStart e i b hf) (by omega)
  have ht : halfStart e i b hf + (t - halfStart e i b hf) = t := by omega
  unfold groupMeetSt at g1 g3 g7
  rw [ht] at g1 g3 g7
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, hp, g1, g7, g3⟩

/-- a good follower that has not left its node attends at home and shows its label -/
theorem groupMeet_home (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {m : Ag N k} (hm : Good w m)
    (hf : Bool) (hs : (S e (halfStart e m b hf) m).searcher = false) {r : ℕ} (hr : r < groupLen N)
    (hw : (groupMeetSt e b hf m r).walk = false) :
    groupMeetAt e b hf m r = groupMeetAt e b hf m 0 ∧ (groupMeetSt e b hf m r).attends ∧
      groupMeetHost e (halfStart e m b hf + r) (groupMeetAt e b hf m 0) (lab h m) := by
  obtain ⟨g1, -, -, -, g5, g6, -⟩ := groupMeet_base T hS hm hf hr
  rw [(groupMeet_follower T hS hm hf hs).sits r hr hw] at g5
  have g5 : groupMeetAt e b hf m r = groupMeetAt e b hf m 0 := g5
  have ha : (groupMeetSt e b hf m r).attends := ⟨g1, g6.trans hs, hw⟩
  refine ⟨g5, ha, m, g5, ha, ?_⟩
  show (reportedLabel e _ m).getD 0 = _
  rw [T.run.label_true _ (T.notMem hm)]; rfl

/-- **The mutual hold** (Lemma 3.5, p. 15): while a good searcher stands on the home of a good follower, the
follower attends. -/
theorem groupMeet_mutual (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i m : Ag N k} (hi : Good w i)
    (hm : Good w m) (hf : Bool) (hs : (S e (halfStart e i b hf) i).searcher = true)
    (hs' : (S e (halfStart e m b hf) m).searcher = false) {σ c : ℕ} (hr : σ * stepLen N + c < groupLen N)
    (h4 : 4 * tX N ≤ c) (h7 : c < 7 * tX N + hold N)
    (hw : (groupMeetSt e b hf i (σ * stepLen N + c)).walk = false)
    (hp : groupMeetAt e b hf i (σ * stepLen N + c) = groupMeetAt e b hf m 0) :
    groupMeetHost e (halfStart e i b hf + (σ * stepLen N + c)) (groupMeetAt e b hf m 0) (lab h m) := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  have A := groupMeet_searcher T hS hi hf hs
  have B := groupMeet_follower T hS hm hf hs'
  obtain ⟨a1, a2⟩ := groupMeet_start T hi b hf
  obtain ⟨b1, b2⟩ := groupMeet_start T hm b hf
  have key : ∀ c', halfStart e m b hf + c' ≤ halfStart e i b hf + c →
      (groupMeetSt e b hf m (σ * stepLen N + c')).walk = false := by
    intro c'
    induction c' with
    | zero => intro _; exact B.early σ 0 (by omega) (groupMeet_round hr (by omega)) (by omega)
    | succ c' ih =>
      intro hc
      have hr' : σ * stepLen N + (c' + 1) < groupLen N := groupMeet_round hr (by omega)
      by_cases h5 : c' + 1 ≤ 5 * tX N
      · exact B.early σ _ (by omega) hr' h5
      have i1 := ih (by omega)
      refine B.remain σ c' hr' (by omega) (by omega) i1 ?_
      obtain ⟨c1, hc1⟩ : ∃ c1, halfStart e m b hf + c' = halfStart e i b hf + c1 :=
        ⟨halfStart e m b hf + c' - halfStart e i b hf, by omega⟩
      have hr1 : σ * stepLen N + c1 < groupLen N := by omega
      obtain ⟨j1, j2⟩ := A.history (σ := σ) (c1 := c1) (by omega) c (by omega) (by omega) hr hw
      have l1 := A.standL σ c1 hr1 (by omega) (by omega) j1
      have l2 := A.standL σ c hr h4 h7.le hw
      obtain ⟨g1, -, -, -, g5, g6, -⟩ := groupMeet_base T hS hi hf hr1
      have g5' := (groupMeet_base T hS hi hf hr).2.2.2.2.1
      rw [l1, j2, ← l2, ← g5', hp] at g5
      have ht : halfStart e m b hf + (σ * stepLen N + c') = halfStart e i b hf + (σ * stepLen N + c1) := by
        omega
      refine ⟨i, ?_, ?_⟩
      · refine Eq.trans ?_ (groupMeet_home T hS hm hf hs' (r := σ * stepLen N + c') (by omega) i1).1.symm
        rw [ht]; exact g5
      · rw [ht]; exact ⟨g1, g6.trans hs⟩
  obtain ⟨c', hc'⟩ : ∃ c', halfStart e i b hf + c = halfStart e m b hf + c' :=
    ⟨halfStart e i b hf + c - halfStart e m b hf, by omega⟩
  have := (groupMeet_home T hS hm hf hs' (r := σ * stepLen N + c') (groupMeet_round hr (by omega))
    (key c' (by omega))).2.2
  rwa [show halfStart e m b hf + (σ * stepLen N + c') = halfStart e i b hf + (σ * stepLen N + c) by omega]
    at this

/-- **The entry of the good follower with the smallest label is never removed.** -/
theorem groupMeet_persist (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i m : Ag N k} (hi : Good w i)
    (hm : Good w m) (hf : Bool) (hs : (S e (halfStart e i b hf) i).searcher = true)
    (hs' : (S e (halfStart e m b hf) m).searcher = false) (hl : lab h m ≤ lab h i) :
    ∃ j, ∀ r, 2 * tX N ≤ r → r < groupLen N → (lab h m, j) ∈ (groupMeetSt e b hf i r).Z := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  have A := groupMeet_searcher T hS hi hf hs
  have B := groupMeet_follower T hS hm hf hs'
  obtain ⟨a1, a2⟩ := groupMeet_start T hi b hf
  obtain ⟨b1, b2⟩ := groupMeet_start T hm b hf
  obtain ⟨j, hj, hv⟩ := timelineSpot_visits (N := N) T.conn T.size (groupMeetAt e b hf i 0)
    (groupMeetAt e b hf m 0)
  suffices H : ∀ r, tX N + j + 1 ≤ r → r < groupLen N → (lab h m, j) ∈ (groupMeetSt e b hf i r).Z from
    ⟨j, fun r h2 => H r (by omega)⟩
  intro r h2
  induction r, h2 using Nat.le_induction with
  | base =>
    intro hr
    refine (A.look (tX N + j) (by omega) (by omega) _ _).2 (Or.inr ⟨by omega, hl, ?_⟩)
    have hL := A.lookL (tX N + j) (by omega) (by omega)
    have g5 := (groupMeet_base T hS hi hf (r := tX N + j) (by omega)).2.2.2.2.1
    rw [hL, show tX N + j - tX N = j by omega, hv] at g5
    rw [g5]
    obtain ⟨c', hc'⟩ : ∃ c', halfStart e i b hf + (tX N + j) = halfStart e m b hf + c' :=
      ⟨halfStart e i b hf + (tX N + j) - halfStart e m b hf, by omega⟩
    rw [hc']
    have he := B.early 0 c' (by omega) (by omega) (by omega)
    rw [Nat.zero_mul, Nat.zero_add] at he
    exact (groupMeet_home T hS hm hf hs' (by omega) he).2.2
  | succ r h2 ih =>
    intro hr
    have ih' := ih (by omega)
    clear ih
    obtain ⟨σ, c, hc, rfl⟩ := groupMeet_split N r
    by_cases c0 : c + 1 = stepLen N
    · rw [show (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z = _ from (A.reset σ c hr c0).2]; exact ih'
    by_cases c1 : c < 4 * tX N
    · by_cases c2 : σ = 0 ∧ tX N ≤ c ∧ c < 2 * tX N
      · obtain ⟨rfl, c2, c3⟩ := c2
        rw [Nat.zero_mul, Nat.zero_add] at ih' ⊢
        exact (A.look c c2 c3 _ _).2 (Or.inl ih')
      · have hk : c < tX N ∨ (c < 4 * tX N ∧ (σ ≠ 0 ∨ 2 * tX N ≤ c)) := by
          by_cases hσ : σ = 0
          · have : ¬ (tX N ≤ c ∧ c < 2 * tX N) := fun h => c2 ⟨hσ, h⟩
            omega
          · exact Or.inr ⟨c1, Or.inl hσ⟩
        rw [show (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z = _ from A.keep σ c hr hk]; exact ih'
    by_cases c2 : c < 7 * tX N + hold N
    · cases hw : (groupMeetSt e b hf i (σ * stepLen N + c)).walk with
      | true =>
        rw [show (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z =
          _ from (A.gone σ c hr (by omega) c2 hw).2]; exact ih'
      | false =>
        by_cases hk : (groupMeetSt e b hf i (σ * stepLen N + c)).Z.Nonempty →
            mapLabel (groupMeetSt e b hf i (σ * stepLen N + c)).Z ≤ lab h i ∧
            groupMeetHost e (halfStart e i b hf + (σ * stepLen N + c)) (groupMeetAt e b hf i (σ * stepLen
              N + c))
              (mapLabel (groupMeetSt e b hf i (σ * stepLen N + c)).Z)
        · rw [show (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z =
          _ from (A.stand σ c hr (by omega) c2 hw hk).2]; exact ih'
        · rw [show (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z =
          _ from (A.drop σ c hr (by omega) c2 hw hk).2]
          refine Finset.mem_erase.2 ⟨fun he => hk fun hne => ?_, ih'⟩
          obtain ⟨e1, e2⟩ := Prod.mk.inj he
          have hL := A.standL σ c (by omega) (by omega) c2.le hw
          have g5 := (groupMeet_base T hS hi hf (r := σ * stepLen N + c) (by omega)).2.2.2.2.1
          unfold timelineIdx at hL
          rw [ite_eq_left hne, ← e2] at hL
          rw [hL, hv] at g5
          rw [← e1, g5]
          exact ⟨hl, groupMeet_mutual T hS hi hm hf hs hs' (by omega) (by omega) c2 hw g5⟩
    · rw [show (groupMeetSt e b hf i (σ * stepLen N + c + 1)).Z =
      _ from (A.back σ c hr (by omega) (by omega)).2]; exact ih'

/-- the agents that are not good -/
noncomputable def groupMeetBad (N k : ℕ) (w : GraphAgentInstance) : Finset (Ag N k) := by
  classical exact Finset.univ.filter fun i => ¬ Good w i

theorem groupMeetBad_card (T : Team N f h e F) : (groupMeetBad N k w).card ≤ f := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Ag N k)))
    (fun i => Good w i)
  have h2 : (Finset.univ.filter fun i : Ag N k => Good w i).card = w.goodCount := by
    rw [← good_card h]; congr 1; ext i; simp
  have h4 : Fintype.card (Ag N k) = w.team := (Fintype.card_fin _).trans h
  rw [h2, Finset.card_univ, h4] at h1
  have := T.few
  have h3 : (groupMeetBad N k w).card = (Finset.univ.filter fun i : Ag N k => ¬ Good w i).card := by
    unfold groupMeetBad; congr
  omega

theorem groupMeet_mem_bad {i : Ag N k} : i ∈ groupMeetBad N k w ↔ ¬ Good w i := by
  classical
  unfold groupMeetBad; simp

/-- a label up to the smallest good one is shown by an agent that is not good, or by the agent with it -/
theorem groupMeet_who (T : Team N f h e F) {m x : Ag N k}
    (hmin : ∀ j, Good w j → lab h m ≤ lab h j) {t : ℕ} (hx : (shown e t x).1.getD 0 ≤ lab h m) :
    ¬ Good w x ∨ x = m := by
  by_cases hg : Good w x
  · right
    have h1 : (shown e t x).1.getD 0 = lab h x := by
      show (reportedLabel e _ x).getD 0 = _
      rw [T.run.label_true _ (T.notMem hg)]; rfl
    have h2 : lab h x = lab h m := le_antisymm (h1 ▸ hx) (hmin x hg)
    exact Fin.cast_injective h (T.inj h2)
  · exact Or.inl hg

/-- **A map has at most `(f + 1) X_N` entries up to the smallest good label.** -/
theorem groupMeet_small (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i m : Ag N k} (hi : Good w i)
    (hm : Good w m) (hmin : ∀ j, Good w j → lab h m ≤ lab h j) (hf : Bool)
    (hs : (S e (halfStart e i b hf) i).searcher = true) {r : ℕ} (h3 : 3 * tX N ≤ r) (hr : r < groupLen N) :
    (groupMeetLow (lab h m) (groupMeetSt e b hf i r).Z).card ≤ (f + 1) * tX N := by
  classical
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  have A := groupMeet_searcher T hS hi hf hs
  have hB : ((insert m (groupMeetBad N k w)) ×ˢ Finset.range (tX N)).card ≤ (f + 1) * tX N := by
    rw [Finset.card_product, Finset.card_range]
    refine Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans ?_)
    have := groupMeetBad_card T; omega
  refine le_trans (Finset.card_le_card (fun p hp => ?_)) ((Finset.card_image_le (f := fun q : Ag N k × ℕ =>
    ((shown e (halfStart e i b hf + (tX N + q.2)) q.1).1.getD 0, q.2))).trans hB)
  obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
  obtain ⟨a, j⟩ := p
  obtain ⟨hj, x, -, -, hx⟩ := A.read (3 * tX N) le_rfl a j (A.sub (by omega) r h3 hr p1)
  refine Finset.mem_image.2 ⟨(x, j), Finset.mem_product.2 ⟨?_, Finset.mem_range.2 (by omega)⟩, by
    dsimp only; rw [hx]⟩
  rcases groupMeet_who T hmin (hx.le.trans p2) with h1 | rfl
  · exact Finset.mem_insert_of_mem (groupMeet_mem_bad.2 h1)
  · exact Finset.mem_insert_self _ _

/-- the classes: the round in which the half starts, and the home -/
theorem groupMeet_class (T : Team N f h e F) {i : Ag N k} (hi : Good w i) (b : ℕ) (hf : Bool) :
    (halfStart e i b hf - groupMeetZero e b hf, groupMeetAt e b hf i 0) ∈
      Finset.range (tX N) ×ˢ (Finset.univ : Finset (Fin w.n)) := by
  obtain ⟨h1, h2⟩ := groupMeet_start T hi b hf
  exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by unfold tX; dsimp only; omega), Finset.mem_univ _⟩

/-- **The quiet step**: a step of GROUP in which no good searcher changes its map. -/
theorem groupMeet_quiet_step (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {m : Ag N k} (hm : Good w m)
    (hmin : ∀ j, Good w j → lab h m ≤ lab h j) (hf : Bool)
    (hs' : (S e (halfStart e m b hf) m).searcher = false) (hn : f + 1 < w.n) :
    ∃ σ, σ + 1 < steps N ∧ ∀ i : Ag N k, Good w i → (S e (halfStart e i b hf) i).searcher = true →
      ∀ c, 3 * tX N ≤ c → c < stepLen N → (groupMeetSt e b hf i (σ * stepLen N + c)).walk = false := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  have hst : steps N = tX N * N * (N * tX N) + 1 := rfl
  have fits : ∀ σ c, σ < steps N → c < stepLen N → σ * stepLen N + c < groupLen N := by
    intro σ c h1 h2
    have := Nat.mul_le_mul_right (stepLen N) (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    unfold groupLen; omega
  have hcard : ∀ (i : {i : Ag N k // Good w i ∧ (S e (halfStart e i b hf) i).searcher = true}) (σ : ℕ),
      σ < steps N → (groupMeetLow (lab h m) (groupMeetSt e b hf i.1 (σ * stepLen N + 3 * tX N)).Z).card ≤
        (f + 1) * tX N := fun i σ hσ =>
    groupMeet_small T hS i.2.1 hm hmin hf i.2.2 (by omega) (fits σ _ hσ (by omega))
  obtain ⟨σ, hσ, hq⟩ := groupMeet_quiet
    (ι := {i : Ag N k // Good w i ∧ (S e (halfStart e i b hf) i).searcher = true})
    (Finset.range (tX N) ×ˢ (Finset.univ : Finset (Fin w.n)))
    (fun i => (halfStart e i.1 b hf - groupMeetZero e b hf, groupMeetAt e b hf i.1 0))
    (fun i => groupMeet_class T i.2.1 b hf)
    (fun i σ => (f + 1) * tX N -
      (groupMeetLow (lab h m) (groupMeetSt e b hf i.1 (σ * stepLen N + 3 * tX N)).Z).card)
    (B := (f + 1) * tX N) (W := steps N - 1) (by
      rintro ⟨i, hi, hsi⟩ ⟨i', hi', hsi'⟩ σ hσ hcl
      obtain ⟨c1, c2⟩ := Prod.mk.inj hcl
      have a1 := groupMeet_start T hi b hf
      have a2 := groupMeet_start T hi' b hf
      have hH : halfStart e i b hf = halfStart e i' b hf := by
        dsimp only at c1; omega
      obtain ⟨j, hP⟩ := groupMeet_persist T hS hi hm hf hsi hs' (hmin i hi)
      obtain ⟨j', hP'⟩ := groupMeet_persist T hS hi' hm hf hsi' hs' (hmin i' hi')
      have hal := (groupMeet_searcher T hS hi hf hsi).alike (groupMeet_searcher T hS hi' hf hsi')
        (hmin i hi) (hmin i' hi') hP hP' (by
          intro r hr hL a
          have g := (groupMeet_base T hS hi hf hr).2.2.2.2.1
          have g' := (groupMeet_base T hS hi' hf hr).2.2.2.2.1
          dsimp only at hL c2 ⊢
          rw [g, g', hL, c2, hH]) (σ * stepLen N + 3 * tX N) (fits σ _ (by omega) (by omega))
      dsimp only
      congr 2
      ext ⟨a, l⟩
      unfold groupMeetLow
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨fun hh => ⟨(hal.2 a hh.2 l).1 hh.1, hh.2⟩, fun hh => ⟨(hal.2 a hh.2 l).2 hh.1, hh.2⟩⟩)
    (by
      intro i σ hσ
      have h1 := fits (σ + 1) (3 * tX N) (by omega) (by omega)
      have := groupMeetLow_card (M := lab h m) ((groupMeet_searcher T hS i.2.1 hf i.2.2).sub
        (r := σ * stepLen N + 3 * tX N) (by omega) ((σ + 1) * stepLen N + 3 * tX N)
        (by rw [Nat.succ_mul σ]; omega) h1)
      omega)
    (fun _ _ _ => Nat.sub_le _ _) (by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin, hst,
        Nat.add_sub_cancel]
      have h1 : w.n * (f + 1) < N * N :=
        Nat.mul_lt_mul_of_le_of_lt T.size (by have := T.size; omega) (by have := T.size; omega)
      have h2 : 0 < tX N * tX N := Nat.mul_pos (by omega) (by omega)
      calc tX N * w.n * ((f + 1) * tX N) = tX N * tX N * (w.n * (f + 1)) := by ring
        _ < tX N * tX N * (N * N) := Nat.mul_lt_mul_of_pos_left h1 h2
        _ = tX N * N * (N * tX N) := by ring)
  refine ⟨σ, by omega, fun i hi hsi c h3 hc => ?_⟩
  by_contra hw
  have hw := Bool.eq_true_of_not_eq_false hw
  obtain ⟨j, hP⟩ := groupMeet_persist T hS hi hm hf hsi hs' (hmin i hi)
  have A := groupMeet_searcher T hS hi hf hsi
  have h1 := A.lose hP c h3 hc (fits σ c (by omega) hc) hw
  have h2 := groupMeetLow_card (M := lab h m) (A.sub (r := σ * stepLen N + c) (by omega)
    ((σ + 1) * stepLen N + 3 * tX N) (by rw [Nat.succ_mul σ]; omega) (fits (σ + 1) _ (by omega) (by omega)))
  have h3 := hq ⟨i, hi, hsi⟩
  have h4 := hcard ⟨i, hi, hsi⟩ σ (by omega)
  dsimp only at h1 h2 h3 h4
  omega

/-- **In the quiet step a good searcher stands on one node**, and a follower attends there; it is not good,
or it is the good agent with the smallest label. -/
theorem groupMeet_stands (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) {i m : Ag N k} (hi : Good w i)
    (hm : Good w m) (hmin : ∀ j, Good w j → lab h m ≤ lab h j) (hf : Bool)
    (hs : (S e (halfStart e i b hf) i).searcher = true)
    (hs' : (S e (halfStart e m b hf) m).searcher = false) {σ : ℕ} (hσ : σ < steps N)
    (hq : ∀ c, 3 * tX N ≤ c → c < stepLen N → (groupMeetSt e b hf i (σ * stepLen N + c)).walk = false) :
    ∃ v, ∀ c, 4 * tX N ≤ c → c < 7 * tX N + hold N → groupMeetAt e b hf i (σ * stepLen N + c) = v ∧
      ∃ x : Ag N k, agentPosition e (halfStart e i b hf + (σ * stepLen N + c)) x = v ∧
        (S e (halfStart e i b hf + (σ * stepLen N + c)) x).attends ∧ (¬ Good w x ∨ x = m) := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  have fits : ∀ c, c < stepLen N → σ * stepLen N + c < groupLen N := by
    intro c h2
    have := Nat.mul_le_mul_right (stepLen N) (Nat.succ_le_of_lt hσ)
    rw [Nat.succ_mul] at this
    unfold groupLen; omega
  have A := groupMeet_searcher T hS hi hf hs
  obtain ⟨j, hP⟩ := groupMeet_persist T hS hi hm hf hs hs' (hmin i hi)
  have hL : ∀ c, 4 * tX N ≤ c → c < 7 * tX N + hold N → groupMeetAt e b hf i (σ * stepLen N + c) =
      groupMeetAt e b hf i (σ * stepLen N + 4 * tX N) := by
    intro c h4 h7
    have l1 := A.standL σ c (fits c (by omega)) h4 h7.le (hq c (by omega) (by omega))
    have l2 := A.standL σ (4 * tX N) (fits _ (by omega)) le_rfl (by omega) (hq _ (by omega) (by omega))
    have l3 := (A.history (σ := σ) (c1 := 4 * tX N) (by omega) c h4 (by omega) (fits c (by omega))
      (hq c (by omega) (by omega))).2
    have g := (groupMeet_base T hS hi hf (fits c (by omega))).2.2.2.2.1
    have g' := (groupMeet_base T hS hi hf (fits (4 * tX N) (by omega))).2.2.2.2.1
    rw [g, g', l1, l2, l3]
  refine ⟨_, fun c h4 h7 => ⟨hL c h4 h7, ?_⟩⟩
  have hw := hq c (by omega) (by omega)
  by_cases hk : (groupMeetSt e b hf i (σ * stepLen N + c)).Z.Nonempty →
      mapLabel (groupMeetSt e b hf i (σ * stepLen N + c)).Z ≤ lab h i ∧
      groupMeetHost e (halfStart e i b hf + (σ * stepLen N + c)) (groupMeetAt e b hf i (σ * stepLen N + c))
        (mapLabel (groupMeetSt e b hf i (σ * stepLen N + c)).Z)
  · have p := hP (σ * stepLen N + c) (by omega) (fits c (by omega))
    obtain ⟨x, x1, x2, x3⟩ := (hk ⟨_, p⟩).2
    exact ⟨x, x1.trans (hL c h4 h7), x2, groupMeet_who T hmin (x3.le.trans (groupMeet_target p).1)⟩
  · have := (A.drop σ c (fits (c + 1) (by omega)) h4 h7 hw hk).1
    exact absurd (this.symm.trans (hq (c + 1) (by omega) (by omega))) (by decide)

/-- **The quiet round** of a step: no good follower leaves its home or moves. -/
theorem groupMeet_quiet_round (T : Team N f h e F) {b : ℕ} (hS : Starts e h b) (hf : Bool) {σ : ℕ}
    (hσ : σ < steps N) : ∃ r < hold N, ∀ i : Ag N k, Good w i →
      (S e (halfStart e i b hf) i).searcher = false → ∀ c,
      halfStart e i b hf + c = groupMeetZero e b hf + 7 * tX N + r →
      ((groupMeetSt e b hf i (σ * stepLen N + c)).walk = false →
        groupMeetSeek e (halfStart e i b hf + (σ * stepLen N + c)) (groupMeetAt e b hf i (σ * stepLen N +
          c))) ∧
      ((groupMeetSt e b hf i (σ * stepLen N + c)).walk = true →
        groupMeetAttend e (halfStart e i b hf + (σ * stepLen N + c)) (groupMeetAt e b hf i (σ * stepLen N
          + c)) ∨
        walkLen N ≤ (groupMeetSt e b hf i (σ * stepLen N + c)).st.length) := by
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  have hho : hold N = tX N * N * tX N + 1 := rfl
  have fits : ∀ c, c < stepLen N → σ * stepLen N + c < groupLen N := by
    intro c h2
    have := Nat.mul_le_mul_right (stepLen N) (Nat.succ_le_of_lt hσ)
    rw [Nat.succ_mul] at this
    unfold groupLen; omega
  obtain ⟨r, hr, hq⟩ := groupMeet_quiet
    (ι := {i : Ag N k // Good w i ∧ (S e (halfStart e i b hf) i).searcher = false})
    (Finset.range (tX N) ×ˢ (Finset.univ : Finset (Fin w.n)))
    (fun i => (halfStart e i.1 b hf - groupMeetZero e b hf, groupMeetAt e b hf i.1 0))
    (fun i => groupMeet_class T i.2.1 b hf)
    (fun i r => groupMeetPhi (fun r => (groupMeetSt e b hf i.1 r).walk)
      (fun r => (groupMeetSt e b hf i.1 r).st.length)
      (σ * stepLen N + (groupMeetZero e b hf + 7 * tX N + r - halfStart e i.1 b hf)))
    (B := tX N) (W := hold N) (by
      rintro ⟨i, hi, hsi⟩ ⟨i', hi', hsi'⟩ r hr hcl
      obtain ⟨c1, c2⟩ := Prod.mk.inj hcl
      have a1 := groupMeet_start T hi b hf
      have a2 := groupMeet_start T hi' b hf
      have hH : halfStart e i b hf = halfStart e i' b hf := by
        dsimp only at c1; omega
      have hal := (groupMeet_follower T hS hi hf hsi).alike (groupMeet_follower T hS hi' hf hsi') (by
          intro r hr hL
          have g := (groupMeet_base T hS hi hf hr).2.2.2.2.1
          have g' := (groupMeet_base T hS hi' hf hr).2.2.2.2.1
          dsimp only at hL c2 ⊢
          rw [g, g', hL, c2, hH]
          exact ⟨Iff.rfl,
            Iff.rfl⟩) (σ * stepLen N + (groupMeetZero e b hf + 7 * tX N + r - halfStart e i b hf))
          (fits _ (by omega))
      dsimp only
      rw [← hH]
      exact groupMeetPhi_congr hal.1 hal.2)
    (by
      rintro ⟨i, hi, hsi⟩ r hr
      have a1 := groupMeet_start T hi b hf
      have := ((groupMeet_follower T hS hi hf hsi).phi_step (σ := σ)
        (c := groupMeetZero e b hf + 7 * tX N + r - halfStart e i b hf) (fits (_ + 1) (by omega))
        (by omega) (by omega)).1
      dsimp only
      rwa [show groupMeetZero e b hf + 7 * tX N + (r + 1) - halfStart e i b hf =
        groupMeetZero e b hf + 7 * tX N + r - halfStart e i b hf + 1 by omega])
    (by
      rintro ⟨i, hi, hsi⟩ r hr
      have a1 := groupMeet_start T hi b hf
      have := (groupMeet_follower T hS hi hf hsi).len
        (σ * stepLen N + (groupMeetZero e b hf + 7 * tX N + r - halfStart e i b hf)) (fits _ (by omega))
      dsimp only at this ⊢
      unfold groupMeetPhi
      dsimp only
      split_ifs <;> omega)
    (by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin, hho]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ T.size)))
  refine ⟨r, hr, fun i hi hsi c hc => ?_⟩
  have a1 := groupMeet_start T hi b hf
  have h1 := hq ⟨i, hi, hsi⟩
  dsimp only at h1
  rw [show groupMeetZero e b hf + 7 * tX N + (r + 1) - halfStart e i b hf = c + 1 by omega,
    show groupMeetZero e b hf + 7 * tX N + r - halfStart e i b hf = c by omega] at h1
  obtain ⟨b1, b2⟩ := ((groupMeet_follower T hS hi hf hsi).phi_step (σ := σ) (c := c)
    (fits (c + 1) (by omega)) (by omega) (by omega)).2 h1
  exact ⟨b1, fun hw => (b2 hw).resolve_left (by omega)⟩

/-- **Lemma 3.5 (p. 15), repaired.** -/
theorem groupMeet_lemma35 : Lemma35 := by
  classical
  intro N k f w h e F T b hf hS hmin hq
  obtain ⟨m, hm, hmin, hsm⟩ := hmin
  obtain ⟨q, hqg, hsq⟩ := hq
  obtain ⟨n1, n2, n3, n4, -⟩ := timeline_numbers N
  by_cases hn : w.n ≤ f + 1
  · exact groupMeet_nodes T hS le_rfl (by omega) Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hn) fun _ _ => Finset.mem_univ _
  obtain ⟨σ, hσ, hstep⟩ := groupMeet_quiet_step T hS hm hmin hf hsm (by omega)
  obtain ⟨r, hr, hround⟩ := groupMeet_quiet_round T hS hf (σ := σ) (by omega)
  have fits : ∀ c, c < stepLen N → σ * stepLen N + c < groupLen N := by
    intro c h2
    have := Nat.mul_le_mul_right (stepLen N) (Nat.succ_le_of_lt (show σ < steps N by omega))
    rw [Nat.succ_mul] at this
    unfold groupLen; omega
  obtain ⟨t, ht⟩ : ∃ t, t = groupMeetZero e b hf + σ * stepLen N + 7 * tX N + r := ⟨_, rfl⟩
  -- the clock of a good agent in round `t`
  have clock : ∀ i : Ag N k, Good w i → ∃ c, 6 * tX N < c ∧ c < 7 * tX N + hold N ∧
      halfStart e i b hf + c = groupMeetZero e b hf + 7 * tX N + r ∧
      halfStart e i b hf + (σ * stepLen N + c) = t := fun i hi => by
    have := groupMeet_start T hi b hf
    exact ⟨groupMeetZero e b hf + 7 * tX N + r - halfStart e i b hf, by omega, by omega, by omega, by omega⟩
  set V : Finset (Fin w.n) := insert (groupMeetAt e b hf m 0)
    ((groupMeetBad N k w).image fun x => agentPosition e t x) with hV
  have bad : ∀ x : Ag N k, ¬ Good w x → agentPosition e t x ∈ V := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (groupMeet_mem_bad.2 hx))
  -- a good searcher
  have seek : ∀ i : Ag N k, Good w i → (S e (halfStart e i b hf) i).searcher = true →
      agentPosition e t i ∈ V := by
    intro i hi hsi
    obtain ⟨c, c1, c2, -, c4⟩ := clock i hi
    obtain ⟨v, hv⟩ := groupMeet_stands T hS hi hm hmin hf hsi hsm (σ := σ) (by omega) (hstep i hi hsi)
    obtain ⟨h1, x, h2, h3, h4⟩ := hv c (by omega) c2
    unfold groupMeetAt at h1
    rw [c4] at h1 h2 h3
    rw [h1, ← h2]
    rcases h4 with h4 | rfl
    · exact bad x h4
    · obtain ⟨c', c1', c2', -, c4'⟩ := clock x hm
      have h5 := (groupMeet_home T hS hm hf hsm (fits c' (by omega)) (by
        show (S e _ x).walk = false; rw [c4']; exact h3.2.2)).1
      unfold groupMeetAt at h5
      rw [c4'] at h5
      rw [h5]; exact Finset.mem_insert_self _ _
  -- a good follower that has not left its home
  have stay : ∀ i : Ag N k, Good w i → (S e t i).attends → agentPosition e t i ∈ V := by
    intro i hi ha
    obtain ⟨c, c1, c2, c3, c4⟩ := clock i hi
    have g6 := (groupMeet_base T hS hi hf (fits c (by omega))).2.2.2.2.2.1
    unfold groupMeetSt at g6
    rw [c4] at g6
    have h1 := (hround i hi (g6.symm.trans ha.2.1) c c3).1
    unfold groupMeetSt groupMeetAt at h1
    rw [c4] at h1
    obtain ⟨x, x1, x2⟩ := h1 ha.2.2
    rw [← x1]
    by_cases hx : Good w x
    · obtain ⟨c', c1', c2', -, c4'⟩ := clock x hx
      have g6 := (groupMeet_base T hS hx hf (fits c' (by omega))).2.2.2.2.2.1
      unfold groupMeetSt at g6
      rw [c4'] at g6
      exact seek x hx (g6.symm.trans x2.2)
    · exact bad x hx
  refine groupMeet_nodes T hS (t := t) (by omega) (by have := fits (7 * tX N + r) (by omega); omega) V ?_ ?_
  · refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans ?_))
    exact groupMeetBad_card T
  intro i hi
  cases hsi : (S e (halfStart e i b hf) i).searcher with
  | true => exact seek i hi hsi
  | false =>
    obtain ⟨c, c1, c2, c3, c4⟩ := clock i hi
    obtain ⟨g1, -, -, -, g5, g6, -⟩ := groupMeet_base T hS hi hf (fits c (by omega))
    have hro := hround i hi hsi c c3
    cases hw : (groupMeetSt e b hf i (σ * stepLen N + c)).walk with
    | false =>
      refine stay i hi ?_
      rw [← c4]; exact ⟨g1, g6.trans hsi, hw⟩
    | true =>
      rcases hro.2 hw with ⟨x, x1, x2⟩ | hL
      · unfold groupMeetAt at x1
        rw [c4] at x1 x2
        rw [← x1]
        by_cases hx : Good w x
        · exact stay x hx x2
        · exact bad x hx
      · -- the follower is at the end of EXPLO: it has met the searcher `q`, and stands there
        obtain ⟨cq, d1, d2, -, d4⟩ := clock q hqg
        obtain ⟨v, hv⟩ := groupMeet_stands T hS hqg hm hmin hf hsq hsm (σ := σ) (by omega) (hstep q hqg hsq)
        have hq1 := (hv cq (by omega) d2).1
        unfold groupMeetAt at hq1
        rw [d4] at hq1
        obtain ⟨p, hp, hpv⟩ := timelineSpot_visits (N := N) T.conn T.size (groupMeetAt e b hf i 0) v
        have B := groupMeet_follower T hS hi hf hsi
        have hle := B.len _ (fits c (by omega))
        rcases Nat.lt_or_ge p (groupMeetSt e b hf i (σ * stepLen N + c)).st.length with hlt | hge
        · exfalso
          obtain ⟨c5, e1, e2, -, e4, e5⟩ := B.pass (σ := σ) (p := p) c (fits c (by omega)) (by omega) hlt
          have g5' := (groupMeet_base T hS hi hf (fits c5 (by omega))).2.2.2.2.1
          rw [e4, hpv] at g5'
          obtain ⟨a1, a2⟩ := groupMeet_start T hi b hf
          obtain ⟨b1, b2⟩ := groupMeet_start T hqg b hf
          obtain ⟨c6, hc6⟩ : ∃ c6, halfStart e i b hf + c5 = halfStart e q b hf + c6 :=
            ⟨halfStart e i b hf + c5 - halfStart e q b hf, by omega⟩
          obtain ⟨-, x, x1, x2, -⟩ := hv c6 (by omega) (by omega)
          rw [show halfStart e q b hf + (σ * stepLen N + c6) = halfStart e i b hf + (σ * stepLen N + c5) by
            omega] at x1 x2
          exact e5 ⟨x, x1.trans g5'.symm, x2⟩
        · rw [show (groupMeetSt e b hf i (σ * stepLen N + c)).st.length = p by omega, hpv] at g5
          unfold groupMeetAt at g5
          rw [c4] at g5
          rw [g5, ← hq1]
          exact seek q hqg hsq

end runs

end MobilityMatters.Survey.GatheringGraphs.StrongTeam.Design
