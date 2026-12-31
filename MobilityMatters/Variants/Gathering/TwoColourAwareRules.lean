module

public import MobilityMatters.Variants.Gathering.TwoColourAwareProgram
public import MobilityMatters.Variants.Gathering.TwoColourAwareSegment
public import MobilityMatters.Variants.Gathering.TwoColourSingletonPhase

@[expose] public section

/-!
# Algorithm 1 under local awareness: the rule in each phase, and one round

Source: Terai2023Gathering, Algorithm 1 (PDF p. 15) and the phase analysis of
Lemmas 9--14 (PDF pp. 17--20), under the **local-aware** reading of
`TwoColourAwareProgram.lean` (every robot sees the lights of all robots, so the
colour supports it reads are `support cfg A` and `support cfg B`).

This file reads the rule table `ruleCoreLP` in each phase (the paper's
colour-configurations), for *any* ordered longest pair `lp` of the occupied
positions, under the invariant `Inv cfg` (every occupied position lies on the
segment of the ends, and in a mixed configuration the A robots sit at the ends
only).  Under the invariant, `{lp.1, lp.2}` is the pair of ends, so every rule
is a function of the configuration alone: the midpoint of `lp` is `mid cfg`,
the nearest endpoint is one of the ends, and a robot is at its nearest
endpoint exactly when it is at an end.  Then one round `IsAwareStep` is read
robot by robot in each phase, and every new position is shown to lie in the
old LDS.

| Source item | Lean declaration | Status |
|---|---|---|
| supports are sets of occupied positions | `support_subset_seenSet`, `support_A_union_B` | PROVED |
| the unique A point (Lemma 14) | `support_eq_singleton_of_card_one`, `position_eq_onlyPoint_of_A`, `onlyPoint_A_eq_end` | PROVED |
| two colours only | `colour_eq_B_of_ne_A`, `mem_support_B_of_ne_A` | PROVED |
| the gathered configuration | `gathered_of_seenSet_eq`, `seenSet_eq_of_gathered` | PROVED |
| every longest pair is the pair of ends, in some order (from `longestPair_ends_eq`, `longestPair_of_ends_eq` of `TwoColourAwareSegment.lean`) | `lp_cases` | PROVED |
| lines 3, 10, 13, 18: gathered, every robot stays | `rule_gathered` | PROVED |
| lines 5--7: all A, three or more positions (Lemma 9) | `rule_allA_endpoint`, `rule_allA_inner`, `ends_ne_of_three` | PROVED |
| line 4: AA (Lemma 10) | `rule_AA`, `seenSet_eq_ends_of_AA` | PROVED |
| lines 8--10: all B (Lemma 12) | `rule_allB` | PROVED |
| lines 12--13, 18: one A position (Lemma 14) | `rule_oneA_A`, `rule_oneA_B` | PROVED |
| lines 14--16, 19: two A positions (Lemmas 11, 13) | `rule_twoA_A_mid`, `rule_twoA_A_stay`, `rule_twoA_B`, `support_A_eq_ends` | PROVED |
| a mixed configuration has one or two A positions | `card_A_le_two_of_mixed` | PROVED |
| one SSYNC non-rigid round in each phase | `step_idle`, `step_gathered_pos`, `step_allA_endpoint`, `step_allA_inner`, `step_AA`, `step_allB`, `step_oneA_A`, `step_oneA_B`, `step_twoA_A_mid`, `step_twoA_A_stay`, `step_twoA_B` | PROVED |
| every new position lies in the old LDS | `awareRuleLP_dest_mem_segment`, `step_mem_segment` | PROVED |
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane

variable {n : ℕ} [NeZero n]

/-! ## Part 1: support facts -/

omit [NeZero n] in
/-- The support of a colour consists of occupied positions. -/
theorem support_subset_seenSet (cfg : Config n) (c : Fin 2) : support cfg c ⊆ seenSet cfg := by
  intro x hx
  obtain ⟨j, _, hj⟩ := (mem_support_iff cfg c x).mp hx
  exact (mem_seenSet_iff cfg x).mpr ⟨j, hj⟩

omit [NeZero n] in
/-- The two supports cover the occupied positions (two colours only). -/
theorem support_A_union_B (cfg : Config n) : support cfg A ∪ support cfg B = seenSet cfg := by
  ext x
  rw [Finset.mem_union, mem_support_iff, mem_support_iff, mem_seenSet_iff]
  constructor
  · rintro (⟨j, _, hj⟩ | ⟨j, _, hj⟩) <;> exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    rcases colour_cases (cfg j).2 with hc | hc
    · exact Or.inl ⟨j, hc, hj⟩
    · exact Or.inr ⟨j, hc, hj⟩

/-- A set of one position is the singleton of its `onlyPoint`. -/
theorem support_eq_singleton_of_card_one {s : Finset P} (h : s.card = 1) : s = {onlyPoint s} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  rw [ha, onlyPoint_singleton]

/-- The chosen point of a nonempty set belongs to it. -/
theorem onlyPoint_mem {s : Finset P} (hs : s.Nonempty) : onlyPoint s ∈ s := by
  unfold onlyPoint
  rw [dite_eq_left hs]
  exact Classical.choose_spec hs

omit [NeZero n] in
/-- With one A position, every A robot is at it (Lemma 14). -/
theorem position_eq_onlyPoint_of_A {cfg : Config n} (h : (support cfg A).card = 1) {i : Fin n}
    (hi : (cfg i).2 = A) : (cfg i).1 = onlyPoint (support cfg A) :=
  position_eq_of_A (support_eq_singleton_of_card_one h) i hi

/-- A colour other than A is B (the alphabet has two colours). -/
theorem colour_eq_B_of_ne_A {c : Fin 2} (h : c ≠ A) : c = B :=
  (colour_cases c).resolve_left h

omit [NeZero n] in
/-- A robot that is not A occupies a B position. -/
theorem mem_support_B_of_ne_A {cfg : Config n} {i : Fin n} (hi : (cfg i).2 ≠ A) :
    (cfg i).1 ∈ support cfg B :=
  (mem_support_iff cfg B _).mpr ⟨i, colour_eq_B_of_ne_A hi, rfl⟩

omit [NeZero n] in
/-- One occupied position means the robots are gathered. -/
theorem gathered_of_seenSet_eq {cfg : Config n} {g : P} (h : seenSet cfg = {g}) : Gathered cfg :=
  ⟨g, fun i => Finset.mem_singleton.mp (h ▸ own_mem_seenSet cfg i)⟩

/-- Gathered robots occupy one position. -/
theorem seenSet_eq_of_gathered {cfg : Config n} {g : P} (h : ∀ i, (cfg i).1 = g) :
    seenSet cfg = {g} := by
  ext x
  rw [mem_seenSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj⟩
    rw [← hj, h j]
  · rintro rfl
    exact ⟨0, h 0⟩

/-! ## Every longest pair, under the invariant -/

/-- Under the invariant, every longest pair is the pair of ends in some order
(when the ends coincide both orders agree). -/
theorem lp_cases {cfg : Config n} (hInv : Inv cfg) {lp : P × P}
    (hlp : IsLongestPair (seenSet cfg) lp) :
    (lp.1 = (ends cfg).1 ∧ lp.2 = (ends cfg).2) ∨ (lp.1 = (ends cfg).2 ∧ lp.2 = (ends cfg).1) := by
  by_cases heq : (ends cfg).1 = (ends cfg).2
  · obtain ⟨h1, h2⟩ := longestPair_of_ends_eq hInv.1 heq hlp
    exact Or.inl ⟨h1, h2.trans heq⟩
  · exact longestPair_ends_eq hInv.1 heq hlp

/-- When the ends coincide, that end is the only occupied position. -/
theorem seenSet_eq_singleton_of_ends_eq {cfg : Config n} (hInv : Inv cfg)
    (heq : (ends cfg).1 = (ends cfg).2) : seenSet cfg = {(ends cfg).1} := by
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    have h := hInv.1 x hx
    rw [← heq, segment_same] at h
    exact Set.mem_singleton_iff.mp h
  · rintro rfl
    exact (ends_mem cfg).1

omit [NeZero n] in
/-- Without B robots the occupied positions are the A positions. -/
theorem seenSet_eq_A_of_B_empty {cfg : Config n} (hB : support cfg B = ∅) :
    seenSet cfg = support cfg A := by
  rw [← support_A_union_B, hB, Finset.union_empty]

/-- Without A robots the B support is nonempty. -/
theorem support_B_ne_empty_of_A_empty {cfg : Config n} (hA : support cfg A = ∅) :
    support cfg B ≠ ∅ := by
  intro hb
  have h := own_mem_seenSet cfg 0
  rw [← support_A_union_B, hA, hb, Finset.union_empty] at h
  exact Finset.notMem_empty _ h

/-! ## The quantities the rule table reads from an ordered pair of ends -/

/-- The midpoint of a pair of ends, in either order. -/
theorem midpoint_of_pair (p q : P) {lp : P × P}
    (h : (lp.1 = p ∧ lp.2 = q) ∨ (lp.1 = q ∧ lp.2 = p)) :
    Plane.midpoint lp.1 lp.2 = Plane.midpoint p q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Plane.midpoint_comm]

/-- The set of a pair of ends, in either order. -/
theorem pair_of_pair (p q : P) {lp : P × P}
    (h : (lp.1 = p ∧ lp.2 = q) ∨ (lp.1 = q ∧ lp.2 = p)) :
    ({lp.1, lp.2} : Finset P) = {p, q} := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Finset.pair_comm]

/-- The nearest end of the rule table is one of the two ends. -/
theorem nearLP_mem (own p q : P) {lp : P × P}
    (h : (lp.1 = p ∧ lp.2 = q) ∨ (lp.1 = q ∧ lp.2 = p)) :
    (if dist own lp.1 ≤ dist own lp.2 then lp.1 else lp.2) = p ∨
      (if dist own lp.1 ≤ dist own lp.2 then lp.1 else lp.2) = q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> split_ifs <;> simp

/-- The nearest end is at least as near as either end. -/
theorem dist_nearLP_le (own p q : P) {lp : P × P}
    (h : (lp.1 = p ∧ lp.2 = q) ∨ (lp.1 = q ∧ lp.2 = p)) :
    dist own (if dist own lp.1 ≤ dist own lp.2 then lp.1 else lp.2) ≤ dist own p ∧
      dist own (if dist own lp.1 ≤ dist own lp.2 then lp.1 else lp.2) ≤ dist own q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> split_ifs with hd <;>
    constructor <;> linarith

/-- A robot is at its nearest end exactly when it is at an end. -/
theorem own_eq_nearLP_iff (own p q : P) {lp : P × P}
    (h : (lp.1 = p ∧ lp.2 = q) ∨ (lp.1 = q ∧ lp.2 = p)) :
    own = (if dist own lp.1 ≤ dist own lp.2 then lp.1 else lp.2) ↔ own = p ∨ own = q := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> split_ifs with hd
  · refine ⟨Or.inl, fun hc => hc.elim id fun hq => ?_⟩
    subst hq
    rw [dist_self] at hd
    exact dist_le_zero.mp hd
  · refine ⟨Or.inr, fun hc => hc.elim (fun hp => ?_) id⟩
    subst hp
    exact absurd (by rw [dist_self]; exact dist_nonneg) hd
  · refine ⟨Or.inr, fun hc => hc.elim (fun hp => ?_) id⟩
    subst hp
    rw [dist_self] at hd
    exact dist_le_zero.mp hd
  · refine ⟨Or.inl, fun hc => hc.elim id fun hq => ?_⟩
    subst hq
    exact absurd (by rw [dist_self]; exact dist_nonneg) hd

/-- Under the invariant the midpoint of any longest pair is `mid cfg`. -/
theorem midpoint_lp_eq {cfg : Config n} (hInv : Inv cfg) {lp : P × P}
    (hlp : IsLongestPair (seenSet cfg) lp) : Plane.midpoint lp.1 lp.2 = mid cfg :=
  midpoint_of_pair _ _ (lp_cases hInv hlp)

/-- Under the invariant the set of any longest pair is the set of ends. -/
theorem pair_lp_eq {cfg : Config n} (hInv : Inv cfg) {lp : P × P}
    (hlp : IsLongestPair (seenSet cfg) lp) :
    ({lp.1, lp.2} : Finset P) = {(ends cfg).1, (ends cfg).2} :=
  pair_of_pair _ _ (lp_cases hInv hlp)

omit [NeZero n] in
/-- Under the invariant the midpoint of the LDS lies on the LDS. -/
theorem mid_mem_segment (cfg : Config n) : mid cfg ∈ segment ℝ (ends cfg).1 (ends cfg).2 :=
  midpoint_mem_segment _ _

/-! ## Part 2: the rule in each phase -/

section Rules

variable {cfg : Config n} (hInv : Inv cfg) {lp : P × P} (hlp : IsLongestPair (seenSet cfg) lp)
  (i : Fin n)
include hInv hlp

/-- Gathered: every destination is the robot's own position (lines 3, 10, 13, 18). -/
theorem rule_gathered (hg : Gathered cfg) : (awareRuleLP cfg i lp).2 = (cfg i).1 := by
  obtain ⟨g, hg⟩ := hg
  have hS : seenSet cfg = {g} := seenSet_eq_of_gathered hg
  have hp : (ends cfg).1 = g := Finset.mem_singleton.mp (hS ▸ (ends_mem cfg).1)
  have hq : (ends cfg).2 = g := Finset.mem_singleton.mp (hS ▸ (ends_mem cfg).2)
  have h1 : lp.1 = g := by
    rcases lp_cases hInv hlp with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, hp]
    · rw [h, hq]
  have h2 : lp.2 = g := by
    rcases lp_cases hInv hlp with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, hq]
    · rw [h, hp]
  have hown : (cfg i).1 = g := hg i
  have honly : (support cfg A).card = 1 → onlyPoint (support cfg A) = g := fun hc =>
    Finset.mem_singleton.mp (hS ▸ support_subset_seenSet cfg A
      (onlyPoint_mem (Finset.card_pos.mp (by omega))))
  simp only [awareRuleLP, ruleCoreLP, h1, h2, Plane.midpoint_self, ite_self]
  split_ifs <;> first | rfl | exact hown.symm | exact (honly ‹_›).trans hown.symm

/-- Lines 5--6: all A, three or more positions, a robot at an endpoint stays A and stays. -/
theorem rule_allA_endpoint (hB : support cfg B = ∅) (h3 : 3 ≤ (support cfg A).card)
    (hi : (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2) :
    awareRuleLP cfg i lp = ((cfg i).2, (cfg i).1) := by
  have hc1 : (support cfg A).card ≠ 1 := by omega
  have hc2 : (support cfg A).card ≠ 2 := by omega
  have hn := (own_eq_nearLP_iff (cfg i).1 _ _ (lp_cases hInv hlp)).mpr hi
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_left hB, ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hn]

/-- Line 7: an inner robot keeps its colour and heads to a nearest endpoint. -/
theorem rule_allA_inner (hB : support cfg B = ∅) (h3 : 3 ≤ (support cfg A).card)
    (hi : (cfg i).1 ≠ (ends cfg).1 ∧ (cfg i).1 ≠ (ends cfg).2) :
    (awareRuleLP cfg i lp).1 = (cfg i).2 ∧
      ((awareRuleLP cfg i lp).2 = (ends cfg).1 ∨ (awareRuleLP cfg i lp).2 = (ends cfg).2) ∧
      dist (cfg i).1 (awareRuleLP cfg i lp).2 ≤ dist (cfg i).1 (ends cfg).1 ∧
      dist (cfg i).1 (awareRuleLP cfg i lp).2 ≤ dist (cfg i).1 (ends cfg).2 := by
  have hc1 : (support cfg A).card ≠ 1 := by omega
  have hc2 : (support cfg A).card ≠ 2 := by omega
  have hcases := lp_cases hInv hlp
  have hn : ¬ (cfg i).1 = (if dist (cfg i).1 lp.1 ≤ dist (cfg i).1 lp.2 then lp.1 else lp.2) :=
    fun h => ((own_eq_nearLP_iff (cfg i).1 _ _ hcases).mp h).elim hi.1 hi.2
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_left hB, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hn]
  exact ⟨rfl, nearLP_mem _ _ _ hcases, (dist_nearLP_le _ _ _ hcases).1,
    (dist_nearLP_le _ _ _ hcases).2⟩

/-- Line 4: AA, every robot turns B and heads to the midpoint. -/
theorem rule_AA (hB : support cfg B = ∅) (h2 : (support cfg A).card = 2) :
    awareRuleLP cfg i lp = (B, mid cfg) := by
  have hc1 : (support cfg A).card ≠ 1 := by omega
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_left hB, ite_eq_right hc1, ite_eq_left h2, midpoint_lp_eq hInv hlp]

/-- Lines 8--10: all B, robots at the ends turn A, all stay. -/
theorem rule_allB (hA : support cfg A = ∅) :
    (awareRuleLP cfg i lp).2 = (cfg i).1 ∧
      (awareRuleLP cfg i lp).1 =
        (if (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2 then A else (cfg i).2) := by
  have hB := support_B_ne_empty_of_A_empty hA
  have hiff := own_eq_nearLP_iff (cfg i).1 _ _ (lp_cases hInv hlp)
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_right hB, ite_eq_left hA]
  refine ⟨rfl, ?_⟩
  by_cases h : (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]

-- `hInv`, `hlp` are kept for the uniform signature of the rule lemmas; the rule
-- does not read the LDS here.
set_option linter.unusedSectionVars false in
omit [NeZero n] in
/-- Lines 12--13: one A position, an A robot stays A and stays. -/
theorem rule_oneA_A (h1 : (support cfg A).card = 1) (hB : support cfg B ≠ ∅)
    (hi : (cfg i).2 = A) : awareRuleLP cfg i lp = (A, (cfg i).1) := by
  have hA : support cfg A ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_right hB, ite_eq_right hA, ite_eq_left hi, ite_eq_left h1, hi]

-- `hInv`, `hlp` are kept for the uniform signature of the rule lemmas; the rule
-- does not read the LDS here.
set_option linter.unusedSectionVars false in
omit [NeZero n] in
/-- Line 18: one A position, a B robot stays B and heads to the A point. -/
theorem rule_oneA_B (h1 : (support cfg A).card = 1) (hB : support cfg B ≠ ∅)
    (hi : (cfg i).2 = B) : awareRuleLP cfg i lp = (B, onlyPoint (support cfg A)) := by
  have hA : support cfg A ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  have hne : (cfg i).2 ≠ A := by rw [hi]; decide
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_right hB, ite_eq_right hA, ite_eq_right hne, ite_eq_left h1, hi]

omit [NeZero n] hlp in
/-- Two A positions in a mixed configuration are the two ends. -/
theorem support_A_eq_ends (h2 : (support cfg A).card = 2) (hB : support cfg B ≠ ∅) :
    support cfg A = {(ends cfg).1, (ends cfg).2} ∧ (ends cfg).1 ≠ (ends cfg).2 := by
  have hA : support cfg A ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  have hsub : support cfg A ⊆ {(ends cfg).1, (ends cfg).2} :=
    (hInv.2.resolve_left hB).resolve_left hA
  have hne : (ends cfg).1 ≠ (ends cfg).2 := by
    intro heq
    rw [heq, Finset.pair_eq_singleton] at hsub
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  refine ⟨Finset.eq_of_subset_of_card_le hsub ?_, hne⟩
  rw [h2]
  exact Finset.card_le_two

/-- Lines 14--16: two A positions with all B robots at the midpoint, an A robot
turns B and heads to the midpoint. -/
theorem rule_twoA_A_mid (h2 : (support cfg A).card = 2) (hB : support cfg B = {mid cfg})
    (hi : (cfg i).2 = A) : awareRuleLP cfg i lp = (B, mid cfg) := by
  have hB' : support cfg B ≠ ∅ := by rw [hB]; exact Finset.singleton_ne_empty _
  have hA : support cfg A ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  have hc1 : (support cfg A).card ≠ 1 := by omega
  have hcond : support cfg A = {lp.1, lp.2} ∧ support cfg B = {Plane.midpoint lp.1 lp.2} := by
    rw [pair_lp_eq hInv hlp, midpoint_lp_eq hInv hlp]
    exact ⟨(support_A_eq_ends hInv h2 hB').1, hB⟩
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_right hB', ite_eq_right hA, ite_eq_left hi, ite_eq_right hc1, ite_eq_left hcond, midpoint_lp_eq hInv hlp]

/-- Lines 12--16, implicit stay: otherwise an A robot stays A and stays. -/
theorem rule_twoA_A_stay (h2 : (support cfg A).card = 2) (hB : support cfg B ≠ ∅)
    (hB' : support cfg B ≠ {mid cfg}) (hi : (cfg i).2 = A) :
    awareRuleLP cfg i lp = (A, (cfg i).1) := by
  have hA : support cfg A ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  have hc1 : (support cfg A).card ≠ 1 := by omega
  have hcond : ¬ (support cfg A = {lp.1, lp.2} ∧
      support cfg B = {Plane.midpoint lp.1 lp.2}) := by
    rw [midpoint_lp_eq hInv hlp]
    exact fun h => hB' h.2
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_right hB, ite_eq_right hA, ite_eq_left hi, ite_eq_right hc1, ite_eq_right hcond, hi]

/-- Line 19: two A positions, a B robot stays B and heads to the midpoint. -/
theorem rule_twoA_B (h2 : (support cfg A).card = 2) (hB : support cfg B ≠ ∅)
    (hi : (cfg i).2 = B) : awareRuleLP cfg i lp = (B, mid cfg) := by
  have hA : support cfg A ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  have hc1 : (support cfg A).card ≠ 1 := by omega
  have hne : (cfg i).2 ≠ A := by rw [hi]; decide
  unfold awareRuleLP ruleCoreLP
  rw [ite_eq_right hB, ite_eq_right hA, ite_eq_right hne, ite_eq_right hc1, midpoint_lp_eq hInv hlp, hi]

omit [NeZero n] hlp in
/-- Under the invariant, a mixed configuration has one or two A positions. -/
theorem card_A_le_two_of_mixed (hA : support cfg A ≠ ∅) (hB : support cfg B ≠ ∅) :
    (support cfg A).card = 1 ∨ (support cfg A).card = 2 := by
  have hsub : support cfg A ⊆ {(ends cfg).1, (ends cfg).2} :=
    (hInv.2.resolve_left hB).resolve_left hA
  have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  omega

omit [NeZero n] hlp in
/-- One A position in a mixed configuration is an end. -/
theorem onlyPoint_A_eq_end (h1 : (support cfg A).card = 1) (hB : support cfg B ≠ ∅) :
    onlyPoint (support cfg A) = (ends cfg).1 ∨ onlyPoint (support cfg A) = (ends cfg).2 := by
  have hA : support cfg A ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  have hsub : support cfg A ⊆ {(ends cfg).1, (ends cfg).2} :=
    (hInv.2.resolve_left hB).resolve_left hA
  have hmem := hsub (onlyPoint_mem (Finset.card_pos.mp (by omega)))
  simpa [Finset.mem_insert, Finset.mem_singleton] using hmem

omit hlp in
/-- All A with three or more positions: the ends are distinct and inner robots exist. -/
theorem ends_ne_of_three (hB : support cfg B = ∅) (h3 : 3 ≤ (support cfg A).card) :
    (ends cfg).1 ≠ (ends cfg).2 ∧ ∃ i, (cfg i).1 ≠ (ends cfg).1 ∧ (cfg i).1 ≠ (ends cfg).2 := by
  have hS := seenSet_eq_A_of_B_empty hB
  refine ⟨fun heq => ?_, ?_⟩
  · have h := seenSet_eq_singleton_of_ends_eq hInv heq
    rw [hS] at h
    rw [h, Finset.card_singleton] at h3
    omega
  · have hlt : ({(ends cfg).1, (ends cfg).2} : Finset P).card < (support cfg A).card :=
      lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨x, hx, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨j, _, hj⟩ := (mem_support_iff cfg A x).mp hx
    refine ⟨j, ?_, ?_⟩
    · intro h; exact hnot (by rw [← hj, h]; exact Finset.mem_insert_self _ _)
    · intro h; exact hnot (by rw [← hj, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

omit hlp in
/-- AA: the occupied positions are exactly the two ends, which are distinct. -/
theorem seenSet_eq_ends_of_AA (hB : support cfg B = ∅) (h2 : (support cfg A).card = 2) :
    seenSet cfg = {(ends cfg).1, (ends cfg).2} ∧ (ends cfg).1 ≠ (ends cfg).2 := by
  have hS := seenSet_eq_A_of_B_empty hB
  have hne : (ends cfg).1 ≠ (ends cfg).2 := by
    intro heq
    have h := seenSet_eq_singleton_of_ends_eq hInv heq
    rw [hS] at h
    rw [h, Finset.card_singleton] at h2
    omega
  refine ⟨?_, hne⟩
  have hsub : ({(ends cfg).1, (ends cfg).2} : Finset P) ⊆ seenSet cfg := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (ends_mem cfg).1
    · rw [Finset.mem_singleton.mp hx]
      exact (ends_mem cfg).2
  have hcard : (seenSet cfg).card ≤ ({(ends cfg).1, (ends cfg).2} : Finset P).card := by
    rw [hS, h2, Finset.card_pair hne]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Every destination of the rule table lies on the LDS. -/
theorem awareRuleLP_dest_mem_segment :
    (awareRuleLP cfg i lp).2 ∈ segment ℝ (ends cfg).1 (ends cfg).2 := by
  have hcases := lp_cases hInv hlp
  have hown : (cfg i).1 ∈ segment ℝ (ends cfg).1 (ends cfg).2 :=
    hInv.1 _ (own_mem_seenSet cfg i)
  have hmid : Plane.midpoint lp.1 lp.2 ∈ segment ℝ (ends cfg).1 (ends cfg).2 := by
    rw [midpoint_of_pair _ _ hcases]
    exact midpoint_mem_segment _ _
  have hl1 : lp.1 ∈ segment ℝ (ends cfg).1 (ends cfg).2 := by
    rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact left_mem_segment _ _ _
    · exact right_mem_segment _ _ _
  have hl2 : lp.2 ∈ segment ℝ (ends cfg).1 (ends cfg).2 := by
    rcases hcases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · exact right_mem_segment _ _ _
    · exact left_mem_segment _ _ _
  have honly : (support cfg A).card = 1 →
      onlyPoint (support cfg A) ∈ segment ℝ (ends cfg).1 (ends cfg).2 := fun hc =>
    hInv.1 _ (support_subset_seenSet cfg A (onlyPoint_mem (Finset.card_pos.mp (by omega))))
  unfold awareRuleLP ruleCoreLP
  split_ifs <;> first | exact hown | exact hmid | exact hl1 | exact hl2 | exact honly ‹_›

end Rules

/-! ## Part 3: one round in each phase -/

section Steps

variable {δ : ℝ} {act : Set (Fin n)} {τ : Fin n → ℝ} {cfg cfg' : Config n} (hInv : Inv cfg)
  (hs : IsAwareStep δ act τ cfg cfg') (i : Fin n)
include hs

omit [NeZero n] in
/-- An inactive robot keeps its position and light. -/
theorem step_idle (hi : i ∉ act) : cfg' i = cfg i := hs.idle i hi

include hInv

/-- Gathered: nobody moves. -/
theorem step_gathered_pos (hg : Gathered cfg) : (cfg' i).1 = (cfg i).1 := by
  by_cases hi : i ∈ act
  · obtain ⟨lp, hlp, heq⟩ := hs.act i hi
    rw [heq, rule_gathered hInv hlp i hg]
    exact stopPoint_self _ _ _
  · rw [hs.idle i hi]

/-- All A, three or more positions: an active robot at an end does not change. -/
theorem step_allA_endpoint (hB : support cfg B = ∅) (h3 : 3 ≤ (support cfg A).card)
    (hi : i ∈ act) (hp : (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2) :
    cfg' i = cfg i := by
  obtain ⟨lp, hlp, heq⟩ := hs.act i hi
  rw [heq, rule_allA_endpoint hInv hlp i hB h3 hp]
  show (stopPoint (cfg i).1 (cfg i).1 (τ i) δ, (cfg i).2) = cfg i
  rw [stopPoint_self]

/-- All A, three or more positions: an active inner robot keeps its colour and
moves towards a nearest end. -/
theorem step_allA_inner (hB : support cfg B = ∅) (h3 : 3 ≤ (support cfg A).card)
    (hi : i ∈ act) (hp : (cfg i).1 ≠ (ends cfg).1 ∧ (cfg i).1 ≠ (ends cfg).2) :
    (cfg' i).2 = (cfg i).2 ∧ ∃ e, (e = (ends cfg).1 ∨ e = (ends cfg).2) ∧
      dist (cfg i).1 e ≤ dist (cfg i).1 (ends cfg).1 ∧
      dist (cfg i).1 e ≤ dist (cfg i).1 (ends cfg).2 ∧
      (cfg' i).1 = stopPoint (cfg i).1 e (τ i) δ := by
  obtain ⟨lp, hlp, heq⟩ := hs.act i hi
  obtain ⟨hc, hmem, hd1, hd2⟩ := rule_allA_inner hInv hlp i hB h3 hp
  rw [heq]
  exact ⟨hc, (awareRuleLP cfg i lp).2, hmem, hd1, hd2, rfl⟩

/-- AA: every active robot turns B and moves towards the midpoint. -/
theorem step_AA (hB : support cfg B = ∅) (h2 : (support cfg A).card = 2) (hi : i ∈ act) :
    cfg' i = (stopPoint (cfg i).1 (mid cfg) (τ i) δ, B) := by
  obtain ⟨lp, hlp, heq⟩ := hs.act i hi
  rw [heq, rule_AA hInv hlp i hB h2]

/-- All B: an active robot stays, and turns A exactly when it is at an end. -/
theorem step_allB (hA : support cfg A = ∅) (hi : i ∈ act) :
    (cfg' i).1 = (cfg i).1 ∧
      (cfg' i).2 = (if (cfg i).1 = (ends cfg).1 ∨ (cfg i).1 = (ends cfg).2 then A else (cfg i).2) := by
  obtain ⟨lp, hlp, heq⟩ := hs.act i hi
  obtain ⟨hd, hc⟩ := rule_allB hInv hlp i hA
  rw [heq]
  refine ⟨?_, hc⟩
  show stopPoint (cfg i).1 (awareRuleLP cfg i lp).2 (τ i) δ = (cfg i).1
  rw [hd, stopPoint_self]

omit [NeZero n] in
/-- One A position: an active A robot does not change. -/
theorem step_oneA_A (h1 : (support cfg A).card = 1) (hB : support cfg B ≠ ∅) (hi : i ∈ act)
    (hc : (cfg i).2 = A) : cfg' i = cfg i := by
  obtain ⟨lp, hlp, heq⟩ := hs.act i hi
  rw [heq, rule_oneA_A hInv hlp i h1 hB hc]
  show (stopPoint (cfg i).1 (cfg i).1 (τ i) δ, A) = cfg i
  rw [stopPoint_self, ← hc]

omit [NeZero n] in
/-- One A position: an active B robot stays B and moves towards the A point. -/
theorem step_oneA_B (h1 : (support cfg A).card = 1) (hB : support cfg B ≠ ∅) (hi : i ∈ act)
    (hc : (cfg i).2 = B) :
    cfg' i = (stopPoint (cfg i).1 (onlyPoint (support cfg A)) (τ i) δ, B) := by
  obtain ⟨lp, hlp, heq⟩ := hs.act i hi
  rw [heq, rule_oneA_B hInv hlp i h1 hB hc]

/-- Two A positions, all B robots at the midpoint: an active A robot turns B and
moves towards the midpoint. -/
theorem step_twoA_A_mid (h2 : (support cfg A).card = 2) (hB : support cfg B = {mid cfg})
    (hi : i ∈ act) (hc : (cfg i).2 = A) :
    cfg' i = (stopPoint (cfg i).1 (mid cfg) (τ i) δ, B) := by
  obtain ⟨lp, hlp, heq⟩ := hs.act i hi
  rw [heq, rule_twoA_A_mid hInv hlp i h2 hB hc]

/-- Two A positions, some B robot off the midpoint: an active A robot does not change. -/
theorem step_twoA_A_stay (h2 : (support cfg A).card = 2) (hB : support cfg B ≠ ∅)
    (hB' : support cfg B ≠ {mid cfg}) (hi : i ∈ act) (hc : (cfg i).2 = A) : cfg' i = cfg i := by
  obtain ⟨lp, hlp, heq⟩ := hs.act i hi
  rw [heq, rule_twoA_A_stay hInv hlp i h2 hB hB' hc]
  show (stopPoint (cfg i).1 (cfg i).1 (τ i) δ, A) = cfg i
  rw [stopPoint_self, ← hc]

/-- Two A positions: an active B robot stays B and moves towards the midpoint. -/
theorem step_twoA_B (h2 : (support cfg A).card = 2) (hB : support cfg B ≠ ∅) (hi : i ∈ act)
    (hc : (cfg i).2 = B) : cfg' i = (stopPoint (cfg i).1 (mid cfg) (τ i) δ, B) := by
  obtain ⟨lp, hlp, heq⟩ := hs.act i hi
  rw [heq, rule_twoA_B hInv hlp i h2 hB hc]

/-- In every round every new position lies in the old LDS. -/
theorem step_mem_segment : (cfg' i).1 ∈ segment ℝ (ends cfg).1 (ends cfg).2 := by
  have hown : (cfg i).1 ∈ segment ℝ (ends cfg).1 (ends cfg).2 :=
    hInv.1 _ (own_mem_seenSet cfg i)
  by_cases hi : i ∈ act
  · obtain ⟨lp, hlp, heq⟩ := hs.act i hi
    rw [heq]
    exact Convex.segment_subset (convex_segment _ _) hown
      (awareRuleLP_dest_mem_segment hInv hlp i) (stopPoint_mem_segment _ _ _ _)
  · rw [hs.idle i hi]
    exact hown

end Steps

end MobilityMatters.Variants.Gathering.TwoColourProgram
