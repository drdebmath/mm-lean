module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSim

@[expose] public section

/-!
# The covering DFS, simulation (1): what an agent reads of the co-located agents

Generic facts on `obs` and on the summary functions of the rule (`Fc`, `rk`, `sOf`, `vOf`,
`fOf`, `gpH`, `uSet`), and the ranks of the free agents.
-/

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ}

/-! ## `obs` -/

section obs
variable (C : Ctx n D k) (pos : Fin k → Fin n) (rc : Fin k → St) (i : Fin k)

/-- Membership in `obs C pos rc i`: `x` is observed by agent `i` iff some other agent `a ≠ i` stands at the same node as `i` and `x` is the pair (label, state) of `a`. -/
theorem mem_obs (x : Ag) :
    x ∈ obs C pos rc i ↔ ∃ a, a ≠ i ∧ pos a = pos i ∧ (C.lab a, rc a) = x := by
  unfold obs
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, ⟨h1, h2⟩, h3⟩

/-- An existential statement over the observed multiset `obs C pos rc i` is the same as one over the other agents `a ≠ i` co-located with `i`, applied to their (label, state) pair. -/
theorem exists_obs (P : Ag → Prop) :
    (∃ x ∈ obs C pos rc i, P x) ↔ ∃ a, a ≠ i ∧ pos a = pos i ∧ P (C.lab a, rc a) := by
  constructor
  · rintro ⟨x, hx, hp⟩
    obtain ⟨a, h1, h2, rfl⟩ := (mem_obs C pos rc i x).1 hx
    exact ⟨a, h1, h2, hp⟩
  · rintro ⟨a, h1, h2, hp⟩
    exact ⟨_, (mem_obs C pos rc i _).2 ⟨a, h1, h2, rfl⟩, hp⟩

/-- A universal statement over the observed multiset `obs C pos rc i` is the same as one over all other agents `a ≠ i` co-located with `i`, applied to their (label, state) pair. -/
theorem forall_obs (P : Ag → Prop) :
    (∀ x ∈ obs C pos rc i, P x) ↔ ∀ a, a ≠ i → pos a = pos i → P (C.lab a, rc a) := by
  constructor
  · intro h a h1 h2
    exact h _ ((mem_obs C pos rc i _).2 ⟨a, h1, h2, rfl⟩)
  · intro h x hx
    obtain ⟨a, h1, h2, rfl⟩ := (mem_obs C pos rc i x).1 hx
    exact h a h1 h2

/-- For a decidable predicate `P`, the number of observed pairs satisfying `P` equals the number of agents `a ≠ i` at the node of `i` whose (label, state) pair satisfies `P`. -/
theorem card_filter_obs (P : Ag → Prop) [DecidablePred P] :
    ((obs C pos rc i).filter P).card =
      (Finset.univ.filter (fun a => a ≠ i ∧ pos a = pos i ∧ P (C.lab a, rc a))).card := by
  unfold obs
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
  change (Finset.filter _ (Finset.filter _ _)).card = _
  rw [Finset.filter_filter]
  congr 1
  ext a
  simp [and_assoc]

/-- Counting with the agent itself: for a decidable `P`, the number of pairs satisfying `P` in the observation of `i` extended by its own pair equals the number of agents `a` (including `i`) at the node of `i` whose pair satisfies `P`. -/
theorem card_filter_cons (P : Ag → Prop) [DecidablePred P] :
    (((C.lab i, rc i) ::ₘ obs C pos rc i).filter P).card =
      (Finset.univ.filter (fun a => pos a = pos i ∧ P (C.lab a, rc a))).card := by
  rw [Multiset.filter_cons, Multiset.card_add, card_filter_obs]
  have hs : Finset.univ.filter (fun a => pos a = pos i ∧ P (C.lab a, rc a)) =
      (if P (C.lab i, rc i) then {i} else ∅) ∪
        Finset.univ.filter (fun a => a ≠ i ∧ pos a = pos i ∧ P (C.lab a, rc a)) := by
    ext a
    by_cases ha : a = i
    · subst ha; by_cases hp : P (C.lab a, rc a) <;> simp [hp]
    · by_cases hp : P (C.lab i, rc i) <;> simp [ha, hp]
  rw [hs, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro a h1 h2
    split_ifs at h1
    · simp at h1 h2; exact h2.1 h1
    · simp at h1

/-- `Fc` of the observation of `i` together with its own pair is the number of agents at the node of `i` (itself included) whose `set` flag is `false`. -/
theorem Fc_eq :
    Fc ((C.lab i, rc i) ::ₘ obs C pos rc i) =
      (Finset.univ.filter (fun a => pos a = pos i ∧ (rc a).set = false)).card := by
  unfold Fc; rw [card_filter_cons]

/-- The rank `rk` of agent `i` in its own extended observation is the number of agents at its node with `set = false` and a smaller label than `i`. -/
theorem rk_eq :
    rk (C.lab i, rc i) ((C.lab i, rc i) ::ₘ obs C pos rc i) =
      (Finset.univ.filter (fun a => pos a = pos i ∧ (rc a).set = false ∧ C.lab a < C.lab i)).card := by
  unfold rk; rw [card_filter_cons]

end obs

/-! ## The summary functions -/

section summ
variable {O : Multiset Ag}

/-- If no element of `O` has `set = true`, then `sOf O = none`. -/
theorem sOf_none (h : ¬ ∃ a ∈ O, a.2.set = true) : sOf O = none := by
  unfold sOf; rw [dite_cond_eq_false (eq_false h)]

/-- If some element of `O` has `set = true`, and every such element has state `s`, then `sOf O = some s`. -/
theorem sOf_some {s : St} (hex : ∃ a ∈ O, a.2.set = true)
    (hall : ∀ a ∈ O, a.2.set = true → a.2 = s) : sOf O = some s := by
  unfold sOf; rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [hall _ h1 h2]

/-- `sOf O` is defined exactly when some element of `O` has `set = true`. -/
theorem sOf_isSome : (sOf O).isSome = true ↔ ∃ a ∈ O, a.2.set = true := by
  unfold sOf; split_ifs with h <;> simp [h]

/-- If no element of `O` has `set = true`, a defined `cov` and `stp = false`, then `vOf O = none`. -/
theorem vOf_none (h : ¬ ∃ a ∈ O, a.2.set = true ∧ a.2.cov.isSome = true ∧ a.2.stp = false) :
    vOf O = none := by
  unfold vOf; rw [dite_cond_eq_false (eq_false h)]

/-- If some element of `O` has `set = true`, a defined `cov` and `stp = false`, and every such element has state `s`, then `vOf O = some s`. -/
theorem vOf_some {s : St} (hex : ∃ a ∈ O, a.2.set = true ∧ a.2.cov.isSome = true ∧ a.2.stp = false)
    (hall : ∀ a ∈ O, a.2.set = true → a.2.cov.isSome = true → a.2.stp = false → a.2 = s) :
    vOf O = some s := by
  unfold vOf; rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec hex
  rw [hall _ h1 h2 h3 h4]

/-- If no element of `O` has `set = false`, then `fOf O = none`. -/
theorem fOf_none (h : ¬ ∃ a ∈ O, a.2.set = false) : fOf O = none := by
  unfold fOf; rw [dite_cond_eq_false (eq_false h)]

/-- If some element of `O` has `set = false` and every such element satisfies `Q`, then `fOf O` is `some g` for a state `g` satisfying `Q`. -/
theorem fOf_prop (Q : St → Prop) (hex : ∃ a ∈ O, a.2.set = false)
    (hall : ∀ a ∈ O, a.2.set = false → Q a.2) : ∃ g, fOf O = some g ∧ Q g := by
  unfold fOf; rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  exact ⟨_, rfl, hall _ h1 h2⟩

/-- Assume every element of `O` with `set = false` has `pH` either `none` or `v`. If at least one such element has `pH = v`, then `gpH O = v`. -/
theorem gpH_eq {v : Option ℕ}
    (hall : ∀ a ∈ O, a.2.set = false → a.2.pH = none ∨ a.2.pH = v) :
    (∃ a ∈ O, a.2.set = false ∧ a.2.pH = v) → gpH O = v := by
  intro hex
  unfold gpH
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
    rcases hall _ h1 h2 with h4 | h4
    · rw [h4] at h3; simp at h3
    · exact h4
  · obtain ⟨a, ha, h1, h2⟩ := hex
    cases hv : v with
    | none => rfl
    | some x => exact absurd ⟨a, ha, h1, by rw [h2, hv]; rfl⟩ h

/-- A port `p` is in `uSet O` iff some element of `O` has `set = false`, `ob = false` and `pp = some p`. -/
theorem mem_uSet (p : ℕ) :
    p ∈ uSet O ↔ ∃ a ∈ O, a.2.set = false ∧ a.2.ob = false ∧ a.2.pp = some p := by
  unfold uSet
  simp only [Multiset.mem_toFinset, Multiset.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with hc
    · exact ⟨a, ha, hc.1, hc.2, h⟩
  · rintro ⟨a, ha, h1, h2, h3⟩
    exact ⟨a, ha, by rw [if_pos ⟨h1, h2⟩]; exact h3⟩

/-- `minU` of a multiset whose unvisited ports are the values of a finset of ports. -/
theorem minU_eq {S : Finset (Fin D)} (h : uSet O = S.image Fin.val) :
    CoverDFS.minU O = (if hS : S.Nonempty then some (S.min' hS) else none).map Fin.val := by
  unfold CoverDFS.minU
  by_cases hS : S.Nonempty
  · have hn : (uSet O).Nonempty := by rw [h]; exact hS.image _
    rw [dite_cond_eq_true (eq_true hn), dite_cond_eq_true (eq_true hS)]
    simp only [Option.map_some, Option.some.injEq]
    have := Finset.min'_image (f := Fin.val) (fun a b hab => hab) S (by rw [← h]; exact hn)
    rw [← this]
    congr 1
  · have hn : ¬ (uSet O).Nonempty := by
      rw [h, Finset.image_nonempty]; exact hS
    rw [dite_cond_eq_false (eq_false hn), dite_cond_eq_false (eq_false hS)]; rfl

end summ

/-! ## Ranks -/

section rank
variable (C : Ctx n D k)

/-- The rank of an element of `S` by label: the number of elements of smaller label. -/
theorem rank_lt (S : Finset (Fin k)) (a : Fin k) (ha : a ∈ S) :
    (S.filter (fun b => C.lab b < C.lab a)).card < S.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have := h ha
  simp at this

/-- Two elements `a`, `b` of `S` with the same label rank (the number of elements of `S` with smaller label) are equal, since labels are injective (`C.hlab`). -/
theorem rank_inj (S : Finset (Fin k)) {a b : Fin k}
    (h : (S.filter (fun c => C.lab c < C.lab a)).card = (S.filter (fun c => C.lab c < C.lab b)).card)
    (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  by_contra hne
  have hl : C.lab a ≠ C.lab b := fun h' => hne (C.hlab h')
  rcases lt_or_gt_of_ne hl with hlt | hlt
  · have : (S.filter (fun c => C.lab c < C.lab a)).card <
        (S.filter (fun c => C.lab c < C.lab b)).card := by
      apply Finset.card_lt_card
      refine ⟨fun c hc => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.trans hlt⟩
      · have := hsub (Finset.mem_filter.2 ⟨ha, hlt⟩); simp at this
    omega
  · have : (S.filter (fun c => C.lab c < C.lab b)).card <
        (S.filter (fun c => C.lab c < C.lab a)).card := by
      apply Finset.card_lt_card
      refine ⟨fun c hc => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.trans hlt⟩
      · have := hsub (Finset.mem_filter.2 ⟨hb, hlt⟩); simp at this
    omega

/-- **Every rank below `|S|` is the rank of an element of `S`.** -/
theorem rank_surj (S : Finset (Fin k)) (r : ℕ) (hr : r < S.card) :
    ∃ a ∈ S, (S.filter (fun b => C.lab b < C.lab a)).card = r := by
  have hmaps : ∀ a ∈ S, (S.filter (fun b => C.lab b < C.lab a)).card ∈ Finset.range S.card :=
    fun a ha => Finset.mem_range.2 (rank_lt C S a ha)
  have hinj : Set.InjOn (fun a => (S.filter (fun b => C.lab b < C.lab a)).card) S :=
    fun a ha b hb h => rank_inj C S h ha hb
  have himg : S.image (fun a => (S.filter (fun b => C.lab b < C.lab a)).card) =
      Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact hmaps a ha
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have : r ∈ S.image (fun a => (S.filter (fun b => C.lab b < C.lab a)).card) := by
    rw [himg]; exact Finset.mem_range.2 hr
  obtain ⟨a, ha, h⟩ := Finset.mem_image.1 this
  exact ⟨a, ha, h⟩

/-- The element of rank `0` is the element of smallest label. -/
theorem rank_zero_iff (S : Finset (Fin k)) {a a0 : Fin k} (ha : a ∈ S) (ha0 : a0 ∈ S)
    (hmin : ∀ b ∈ S, C.lab a0 ≤ C.lab b) :
    (S.filter (fun b => C.lab b < C.lab a)).card = 0 ↔ a = a0 := by
  constructor
  · intro h
    by_contra hne
    have hl : C.lab a0 < C.lab a :=
      lt_of_le_of_ne (hmin a ha) (fun h' => hne (C.hlab h').symm)
    have : a0 ∈ S.filter (fun b => C.lab b < C.lab a) := Finset.mem_filter.2 ⟨ha0, hl⟩
    rw [Finset.card_eq_zero] at h
    rw [h] at this; simp at this
  · rintro rfl
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hlt
    exact absurd (hmin b hb) (not_le.2 hlt)

end rank

end MobilityMatters.Survey.Dispersion.CoverSim
