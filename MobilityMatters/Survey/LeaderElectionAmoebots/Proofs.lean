module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.Common
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.DeterministicChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.DeterministicNone
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.RandomizedChirality
public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.StationaryChirality

@[expose] public section

/-!
# Leader election in programmable matter: the obligations over the generated models

This file states obligations of the family `leader-election-amoebots`
(`Claims.leader_election_amoebots`) over the generated models
(`Survey/LeaderElectionAmoebots/Models.lean`) and proves the ones the models can state
faithfully.

## What is proved

**Since 13 Nov 2026** (the split of the matter engine by assumption) the generic lemmas are
stated over the parts of a variant (`Assemble.Matter.Amoebot.Parts`, one meaning per assumption)
with properties of the meanings (`Atomic`, `Plain`, `Free`, …) instead of value equations on the
old engine's axes; the statements that name the old engine (the fixed-team rows `…_fixed`,
`orientation_const`, `Shape.holds_connected`) and the old forms of the restated lemmas are in
`Proofs/Engine.lean`, derived from these.

A **two-particle election protocol**, `twoProgram`, with three states (undecided,
leader, follower). It is correct under every value of the orientation axis, under the
atomic schedulers (`strong` and `sequential`: one particle per activation event, every
particle activated infinitely often), from **every** connected and physically valid start
of two particles. A particle may start expanded, which the survey's family does not even
need (`initially contracted`). Every run stays connected, and from some event on exactly
one particle, always the same one, believes that it is the leader.

* a contracted undecided particle that sees an expanded neighbour becomes a **follower**;
  otherwise it expands into an empty neighbouring node and becomes the **leader**;
* an expanded undecided particle (it has not moved yet) that sees a contracted neighbour
  at its head becomes the **leader**; if it sees an expanded neighbour there, it contracts
  into its head; if it sees no neighbour there, it contracts into its tail (where the other
  particle must be);
* a decided particle never moves again.

The protocol breaks the symmetry by **movement**, the only signal of the silent particles
of the engine. The sequential scheduler does the rest: of two undecided particles, the one
activated first moves first.

The theorem `twoProgram_solves` gives, over the **fixed-team** amoebot model of the parts of a
variant (`Assemble.Matter.Amoebot.model`; the team is the algorithm's), the claims of the three
moving variants with an atomic scheduler and constant memory, with an algorithm of **two**
particles:

* `deterministic-chirality` (row 1, [Dufoulon2021Efficient]):
  `proof_Dufoulon2021Efficient_deterministic_chirality_0_fixed`;
* `randomized-chirality` (rows 2 and 3, [Derakhshandeh2015Leader], [Daymude2017Improved]):
  `proof_Derakhshandeh2015Leader_randomized_chirality_0_fixed`,
  `proof_Daymude2017Improved_randomized_chirality_1_fixed`;
* `deterministic-none` (row 4, [Emek2019Deterministic]):
  `proof_Emek2019Deterministic_deterministic_none_0_fixed`.

The lower bound of row 10a ([Bazzi2019Stationary], §5.3, variant `stationary-chirality`,
on the instances of two particles) is proved by the paper's argument
(`proof_lb_Bazzi2019Stationary_stationary_chirality_0_fixed`, `not_solves_pair_weak`): the
weak scheduler activates two symmetric particles together, and they never break the
symmetry. The class is met (`lb_Bazzi2019Stationary_stationary_chirality_0_met_fixed`): an
algorithm solves the asymmetric start of one contracted and one expanded particle.

**Since 6 Nov 2026 the generated models are team-from-instance** (`Assemble.MatterTeam`,
`assembleT`: one rule for every positive team, the team supplied by the instance), and the
generated obligations are `ClaimT`/`QuestionT`/`QuestionOnT`. The fixed-team results of this
file are carried over to the generated models in `TeamShapes.lean`: rows 1–4 on the
**exact-two sub-family** (`ClaimT model (Bound.exact 2) …`, not the uniform generated row),
and row 10a as the generated row itself (the exact team two in the agent slot).

## What these proofs are, and what they are not

In the fixed-team model the team is the algorithm's measure (`amoebaModel.admits`), so a
`Claim` there asks for **one** team. The witness here is a team of two, and it is a real election: two
anonymous particles, in every connected start, under every activation order and every
choice of local orientations, elect exactly one leader. It is the smallest team on which
the symmetry has to be broken. It is **not** the survey's result, which is one uniform
algorithm for every `n`, with time `O(L_out + D)` (or `O(L_max)`, `O(n)`). The model cannot
tell the two apart. Three features of the model make the claims weaker than the survey's
(`verify/survey/leader-election-amoebots.md` gives the details):

* the claim is per team, not uniform in `n`;
* time is the least uniform bound in activation epochs; the two-particle protocol
  finishes within two epochs (`twoProgram_timeBound`);
* the randomized variant's model has no coins. A deterministic protocol is a randomized
  one, so the claim over the model is the stronger "with certainty" one, for two particles.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Matter
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Survey.LeaderElectionAmoebots.Models

/-! ## The protocol -/

namespace TwoParticle

/-- The other particle of a system of two. -/
def oth (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

/-- The other particle of a two-particle system is never the particle itself: `oth` swaps `0` and `1` in `Fin 2`. -/
theorem oth_ne (a : Fin 2) : oth a ≠ a := by fin_cases a <;> decide

/-- A particle in a two-particle system is never its own other particle: `a ≠ oth a`, the symmetric form of `oth_ne`. -/
theorem ne_oth (a : Fin 2) : a ≠ oth a := fun h => oth_ne a h.symm

/-- In a two-particle system, the only index different from `a` is `oth a`: if `k ≠ a`, then `k = oth a`. -/
theorem eq_oth_of_ne {a k : Fin 2} (h : k ≠ a) : k = oth a := by
  fin_cases a <;> fin_cases k <;> simp_all [oth]

/-- Applying `oth` twice returns the original particle: `oth (oth a) = a` for every `a : Fin 2`. -/
theorem oth_oth (a : Fin 2) : oth (oth a) = a := by fin_cases a <;> decide

/-- Every index in a two-particle system is either `a` itself or the other particle `oth a`. -/
theorem eq_or_eq_oth (a k : Fin 2) : k = a ∨ k = oth a := by
  by_cases h : k = a
  · exact Or.inl h
  · exact Or.inr (eq_oth_of_ne h)

/-- The six local labels, in order. -/
def dirs : List (ZMod 6) := [0, 1, 2, 3, 4, 5]

/-- Every direction `d : ZMod 6` occurs in `dirs`, the list `[0, 1, 2, 3, 4, 5]` of all six local labels. -/
theorem mem_dirs (d : ZMod 6) : d ∈ dirs := by
  revert d; decide

/-- The states: `0` undecided, `1` leader, `2` follower. The **rule** of the protocol:
the action and the new state, from the view and the state. -/
def rule (v : AmpView) (s : Fin 3) : AmpAction × Fin 3 :=
  if s = 0 then
    if ∃ d, v d = .own then
      if ∃ d, v d = .otherContracted then (.stay, 1)
      else if ∃ d, v d = .otherExpanded then (.contractHead, 0)
      else (.contractTail, 0)
    else
      if ∃ d, v d = .otherExpanded then (.stay, 2)
      else
        match dirs.find? (fun d => decide (v d = .empty)) with
        | some d => (.expand d, 1)
        | none => (.stay, 0)
  else (.stay, s)

end TwoParticle

open TwoParticle in
/-- **The two-particle election protocol**: three states, the leader is the state `1`.
It is written for a team of two particles and has legacy endpoint `2`; measured
time is proved separately. -/
def twoProgram : MatterProgram 3 1 where
  init := 0
  compute v s _ := ((rule v s).1, (rule v s).2, fun _ => none)
  leader s := s = 1
  battery _ := 0
  harvest _ := 0
  spin _ := 0
  particles := 2
  bound := 2

namespace TwoParticle

/-- The seven outcomes of the rule. -/
theorem rule_cases (v : AmpView) (s : Fin 3) :
    (s ≠ 0 ∧ rule v s = (.stay, s)) ∨
    (s = 0 ∧ (∃ d, v d = .own) ∧ (∃ d, v d = .otherContracted) ∧ rule v s = (.stay, 1)) ∨
    (s = 0 ∧ (∃ d, v d = .own) ∧ (¬ ∃ d, v d = .otherContracted) ∧
      (∃ d, v d = .otherExpanded) ∧ rule v s = (.contractHead, 0)) ∨
    (s = 0 ∧ (∃ d, v d = .own) ∧ (¬ ∃ d, v d = .otherContracted) ∧
      (¬ ∃ d, v d = .otherExpanded) ∧ rule v s = (.contractTail, 0)) ∨
    (s = 0 ∧ (¬ ∃ d, v d = .own) ∧ (∃ d, v d = .otherExpanded) ∧ rule v s = (.stay, 2)) ∨
    (s = 0 ∧ (¬ ∃ d, v d = .own) ∧ (¬ ∃ d, v d = .otherExpanded) ∧
      (∃ d, v d = .empty ∧ rule v s = (.expand d, 1))) ∨
    (s = 0 ∧ (¬ ∃ d, v d = .own) ∧ (¬ ∃ d, v d = .otherExpanded) ∧
      (∀ d, v d ≠ .empty) ∧ rule v s = (.stay, 0)) := by
  by_cases hs : s = 0
  · subst hs
    by_cases ho : ∃ d, v d = .own
    · by_cases hc : ∃ d, v d = .otherContracted
      · exact Or.inr (Or.inl ⟨rfl, ho, hc, by simp [rule, ho, hc]⟩)
      · by_cases he : ∃ d, v d = .otherExpanded
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, ho, hc, he, by simp [rule, ho, hc, he]⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ho, hc, he, by
            simp only [rule, ho, hc, he, ↓reduceIte]⟩)))
    · by_cases he : ∃ d, v d = .otherExpanded
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ho, he, by
          simp only [rule, ho, he, ↓reduceIte]⟩))))
      · cases hf : dirs.find? (fun d => decide (v d = .empty)) with
        | some d =>
          have hd : v d = .empty := by
            have := List.find?_some hf
            simpa using this
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ho, he, d, hd, ?_⟩)))))
          simp only [rule, ho, he, hf, ↓reduceIte]
        | none =>
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ho, he, ?_, ?_⟩)))))
          · intro d hd
            have := List.find?_eq_none.mp hf d (mem_dirs d)
            simp [hd] at this
          · simp only [rule, ho, he, hf, ↓reduceIte]
  · exact Or.inl ⟨hs, by simp [rule, hs]⟩

/-! ## Geometry of the lattice -/

/-- The unit vector `dirVec g` of every global direction `g : ZMod 6` is nonzero, so stepping from a node in any direction moves to a different node. -/
theorem dirVec_ne_zero : ∀ g : ZMod 6, dirVec g ≠ 0 := by decide

/-- Distinct global directions have distinct unit vectors: if `dirVec g = dirVec g'` then `g = g'`. -/
theorem dirVec_injective : ∀ g g' : ZMod 6, dirVec g = dirVec g' → g = g' := by decide

/-- For every local orientation `o`, the map `o.toGlobal` from local directions to global directions is surjective: every global direction `g` is the image of some local direction `d`. -/
theorem toGlobal_surj (o : LocalOrientation) (g : ZMod 6) : ∃ d, o.toGlobal d = g := by
  cases hf : o.flip
  · exact ⟨g - o.rot, by simp [LocalOrientation.toGlobal, hf]⟩
  · exact ⟨o.rot - g, by simp [LocalOrientation.toGlobal, hf]⟩

/-- For a local orientation `o`, the map `o.toGlobal` is injective: if local directions `d` and `d'` have the same global direction, then `d = d'`. -/
theorem toGlobal_injective (o : LocalOrientation) {d d' : ZMod 6}
    (h : o.toGlobal d = o.toGlobal d') : d = d' := by
  cases hf : o.flip
  · simpa [LocalOrientation.toGlobal, hf] using h
  · simpa [LocalOrientation.toGlobal, hf] using h

/-- For a particle `p` and a local orientation `o`, distinct local directions lead to distinct neighbouring nodes: if `p.neighbour o d = p.neighbour o d'` then `d = d'`. This combines injectivity of `o.toGlobal` and of `dirVec`, since `p.neighbour o d = p.head + dirVec (o.toGlobal d)`. -/
theorem neighbour_injective (p : Amp) (o : LocalOrientation) {d d' : ZMod 6}
    (h : p.neighbour o d = p.neighbour o d') : d = d' := by
  unfold Amp.neighbour at h
  exact toGlobal_injective o (dirVec_injective _ _ (add_left_cancel h))

/-- A neighbour in any local direction is never the particle's own head: `p.neighbour o d ≠ p.head`, because `dirVec` of the corresponding global direction is nonzero. -/
theorem neighbour_ne_head (p : Amp) (o : LocalOrientation) (d : ZMod 6) :
    p.neighbour o d ≠ p.head := by
  intro h
  unfold Amp.neighbour at h
  exact dirVec_ne_zero _ (by simpa using h)

/-- Every neighbour of the head is seen in some local direction. -/
theorem exists_neighbour_eq (p : Amp) (o : LocalOrientation) {y : Node}
    (h : lattice.Adj p.head y) : ∃ d, p.neighbour o d = y := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨d, hd⟩ := toGlobal_surj o g
  exact ⟨d, by simp [Amp.neighbour, hd]⟩

/-- Two nodes of a well-formed particle are equal or adjacent. -/
theorem occupied_eq_or_adj {p : Amp} (hp : p.WellFormed) {x y : Node}
    (hx : x ∈ p.occupied) (hy : y ∈ p.occupied) : x = y ∨ lattice.Adj x y := by
  cases ht : p.tail with
  | none =>
    rw [Amp.occupied_of_contracted p ht] at hx hy
    simp only [Finset.mem_singleton] at hx hy
    exact Or.inl (hx.trans hy.symm)
  | some t =>
    have hadj : lattice.Adj p.head t := by
      have := hp; unfold Amp.WellFormed at this; rw [ht] at this; exact this
    rw [Amp.occupied_of_expanded p t ht] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hadj
    · exact Or.inr hadj.symm
    · exact Or.inl rfl

/-! ## The view of a particle among two -/

theorem look_eq (sh : Fin 2 → Amp) (a : Fin 2) (o : LocalOrientation) (d : ZMod 6) :
    lookFrom sh (sh a) o d =
      if (sh a).neighbour o d ∈ (sh a).occupied then .own
      else if (sh a).neighbour o d ∈ (sh (oth a)).occupied then
        (if (sh (oth a)).tail = none then .otherContracted else .otherExpanded)
      else .empty := by
  classical
  set x := (sh a).neighbour o d with hxdef
  by_cases hx : x ∈ (sh a).occupied
  · simp [lookFrom, ← hxdef, hx]
  · by_cases hb : x ∈ (sh (oth a)).occupied
    · have hex : ∃ k, x ∈ (sh k).occupied := ⟨oth a, hb⟩
      have hk : Classical.choose hex = oth a := by
        apply eq_oth_of_ne
        intro hka
        exact hx (hka ▸ Classical.choose_spec hex)
      simp only [lookFrom, ← hxdef, hx, ite_false, dite_eq_left hex, hk, hb, ite_true]
    · have hex : ¬ ∃ k, x ∈ (sh k).occupied := by
        rintro ⟨k, hk⟩
        rcases eq_or_eq_oth a k with rfl | rfl
        · exact hx hk
        · exact hb hk
      simp only [lookFrom, ← hxdef, hx, ite_false, dite_eq_right hex, hb]

theorem look_own {sh : Fin 2 → Amp} {a : Fin 2} {o : LocalOrientation} {d : ZMod 6}
    (h : lookFrom sh (sh a) o d = .own) : (sh a).neighbour o d ∈ (sh a).occupied := by
  rw [look_eq] at h
  split_ifs at h with h1
  exact h1

theorem look_con {sh : Fin 2 → Amp} {a : Fin 2} {o : LocalOrientation} {d : ZMod 6}
    (h : lookFrom sh (sh a) o d = .otherContracted) :
    (sh a).neighbour o d ∈ (sh (oth a)).occupied ∧ (sh (oth a)).tail = none := by
  rw [look_eq] at h
  split_ifs at h with h1 h2 h3
  exact ⟨h2, h3⟩

theorem look_exp {sh : Fin 2 → Amp} {a : Fin 2} {o : LocalOrientation} {d : ZMod 6}
    (h : lookFrom sh (sh a) o d = .otherExpanded) :
    (sh a).neighbour o d ∈ (sh (oth a)).occupied ∧ (sh (oth a)).tail ≠ none := by
  rw [look_eq] at h
  split_ifs at h with h1 h2 h3
  exact ⟨h2, h3⟩

theorem look_empty {sh : Fin 2 → Amp} {a : Fin 2} {o : LocalOrientation} {d : ZMod 6}
    (h : lookFrom sh (sh a) o d = .empty) :
    (sh a).neighbour o d ∉ (sh a).occupied ∧ (sh a).neighbour o d ∉ (sh (oth a)).occupied := by
  rw [look_eq] at h
  split_ifs at h with h1 h2
  exact ⟨h1, h2⟩

/-- A particle sees its own tail iff it is expanded. -/
theorem exists_own_iff {sh : Fin 2 → Amp} {a : Fin 2} (o : LocalOrientation)
    (hwf : (sh a).WellFormed) :
    (∃ d, lookFrom sh (sh a) o d = .own) ↔ (sh a).tail ≠ none := by
  constructor
  · rintro ⟨d, hd⟩ ht
    have := look_own hd
    rw [Amp.occupied_of_contracted _ ht, Finset.mem_singleton] at this
    exact neighbour_ne_head _ _ _ this
  · intro ht
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp ht
    have hadj : lattice.Adj (sh a).head t := by
      have := hwf; unfold Amp.WellFormed at this; rw [ht] at this; exact this
    obtain ⟨d, hd⟩ := exists_neighbour_eq (sh a) o hadj
    refine ⟨d, ?_⟩
    rw [look_eq, ite_eq_left]
    rw [hd]; exact Amp.mem_occupied_tail _ t ht

/-- A particle sees every node of the other particle adjacent to its head, with the
other particle's shape. -/
theorem sees_adjacent {sh : Fin 2 → Amp} {a : Fin 2} (o : LocalOrientation)
    (hex : Exclusive sh) {y : Node} (hy : y ∈ (sh (oth a)).occupied)
    (hadj : lattice.Adj (sh a).head y) :
    ∃ d, lookFrom sh (sh a) o d =
      (if (sh (oth a)).tail = none then .otherContracted else .otherExpanded) := by
  obtain ⟨d, hd⟩ := exists_neighbour_eq (sh a) o hadj
  refine ⟨d, ?_⟩
  have hya : y ∉ (sh a).occupied := fun hya =>
    Finset.disjoint_left.mp (hex a (oth a) (ne_oth a)) hya hy
  rw [look_eq, hd, ite_eq_right hya, ite_eq_left hy]

/-- A contracted particle beside a particle of two nodes or one sees an empty node: the
other particle covers at most two of the three nodes of the local labels `0`, `1`, `2`. -/
theorem exists_empty {sh : Fin 2 → Amp} {a : Fin 2} (o : LocalOrientation)
    (hc : (sh a).tail = none) : ∃ d, lookFrom sh (sh a) o d = .empty := by
  by_contra hno'
  have hno : ∀ d, lookFrom sh (sh a) o d ≠ .empty := fun d hd => hno' ⟨d, hd⟩
  have hin : ∀ d, (sh a).neighbour o d ∈ (sh (oth a)).occupied := by
    intro d
    have h1 : (sh a).neighbour o d ∉ (sh a).occupied := by
      rw [Amp.occupied_of_contracted _ hc, Finset.mem_singleton]
      exact neighbour_ne_head _ _ _
    have := hno d
    rw [look_eq, ite_eq_right h1] at this
    by_contra h2
    exact this (ite_eq_right h2)
  have hsub : ({(sh a).neighbour o 0, (sh a).neighbour o 1, (sh a).neighbour o 2} : Finset Node)
      ⊆ (sh (oth a)).occupied := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact hin _
  have hcard : ({(sh a).neighbour o 0, (sh a).neighbour o 1, (sh a).neighbour o 2} :
      Finset Node).card = 3 := by
    have h01 : (sh a).neighbour o 0 ≠ (sh a).neighbour o 1 :=
      fun h => absurd (neighbour_injective _ _ h) (by decide)
    have h02 : (sh a).neighbour o 0 ≠ (sh a).neighbour o 2 :=
      fun h => absurd (neighbour_injective _ _ h) (by decide)
    have h12 : (sh a).neighbour o 1 ≠ (sh a).neighbour o 2 :=
      fun h => absurd (neighbour_injective _ _ h) (by decide)
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have := Finset.card_le_card hsub
  have := Amp.occupied_card_le (sh (oth a))
  omega


/-! ## The moves -/

theorem moveFrom_stay (c : Fin 2 → Amp) (p : Amp) (o : LocalOrientation) :
    moveFrom c p o .stay = p := rfl

theorem moveFrom_contractHead (c : Fin 2 → Amp) (p : Amp) (o : LocalOrientation) :
    moveFrom c p o .contractHead = { p with tail := none } := rfl

theorem moveFrom_contractTail (c : Fin 2 → Amp) {p : Amp} (o : LocalOrientation) {t : Node}
    (ht : p.tail = some t) : moveFrom c p o .contractTail = { head := t, tail := none } := by
  simp [moveFrom, ht]

theorem moveFrom_expand (c : Fin 2 → Amp) {p : Amp} (o : LocalOrientation) (d : ZMod 6)
    (ht : p.tail = none) (hfree : ¬ ∃ k, p.neighbour o d ∈ (c k).occupied) :
    moveFrom c p o (.expand d) = { head := p.head, tail := some (p.neighbour o d) } := by
  classical
  simp only [moveFrom, ht]
  exact ite_eq_right hfree

/-! ## The invariant -/

/-- The **invariant** of the protocol on two particles: they touch; a leader is expanded
and a follower contracted; there are never two followers; and a leader's partner is a
follower, or an undecided contracted particle beside the leader's head, which will see the
leader expanded at its next activation. -/
structure Inv (sh : Fin 2 → Amp) (st : Fin 2 → Fin 3) : Prop where
  touch : ∃ x ∈ (sh 0).occupied, ∃ y ∈ (sh 1).occupied, lattice.Adj x y
  sl : ∀ i, st i = 1 → (sh i).tail ≠ none
  sn : ∀ i, st i = 2 → (sh i).tail = none
  inn : ∀ i, st i = 2 → st (oth i) ≠ 2
  il : ∀ i, st i = 1 → st (oth i) = 2 ∨
    (st (oth i) = 0 ∧ (sh (oth i)).tail = none ∧ lattice.Adj (sh i).head (sh (oth i)).head)

theorem touch_at {sh : Fin 2 → Amp}
    (h : ∃ x ∈ (sh 0).occupied, ∃ y ∈ (sh 1).occupied, lattice.Adj x y) (a : Fin 2) :
    ∃ x ∈ (sh a).occupied, ∃ y ∈ (sh (oth a)).occupied, lattice.Adj x y := by
  fin_cases a
  · exact h
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact ⟨y, hy, x, hx, hxy.symm⟩

theorem touch_of_at {sh : Fin 2 → Amp} (a : Fin 2)
    (h : ∃ x ∈ (sh a).occupied, ∃ y ∈ (sh (oth a)).occupied, lattice.Adj x y) :
    ∃ x ∈ (sh 0).occupied, ∃ y ∈ (sh 1).occupied, lattice.Adj x y := by
  fin_cases a
  · exact h
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact ⟨y, hy, x, hx, hxy.symm⟩

/-- The invariant after one particle changes: the conditions that involve it. -/
theorem inv_update {sh : Fin 2 → Amp} {st : Fin 2 → Fin 3} (a : Fin 2) (A : Amp) (s : Fin 3)
    (hI : Inv sh st)
    (ht : ∃ x ∈ A.occupied, ∃ y ∈ (sh (oth a)).occupied, lattice.Adj x y)
    (hsl : s = 1 → A.tail ≠ none) (hsn : s = 2 → A.tail = none)
    (hina : s = 2 → st (oth a) ≠ 2) (hinb : st (oth a) = 2 → s ≠ 2)
    (hila : s = 1 → st (oth a) = 2 ∨
      (st (oth a) = 0 ∧ (sh (oth a)).tail = none ∧ lattice.Adj A.head (sh (oth a)).head))
    (hilb : st (oth a) = 1 → s = 2 ∨
      (s = 0 ∧ A.tail = none ∧ lattice.Adj (sh (oth a)).head A.head)) :
    Inv (fun i => if i = a then A else sh i) (fun i => if i = a then s else st i) := by
  have hb : oth a ≠ a := oth_ne a
  have hoo : oth (oth a) = a := oth_oth a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact touch_of_at (sh := fun i => if i = a then A else sh i) a (by simpa [hb] using ht)
  · intro i
    rcases eq_or_eq_oth a i with h | h
    · rw [h]; simpa using hsl
    · rw [h]; simpa [hb] using hI.sl (oth a)
  · intro i
    rcases eq_or_eq_oth a i with h | h
    · rw [h]; simpa using hsn
    · rw [h]; simpa [hb] using hI.sn (oth a)
  · intro i
    rcases eq_or_eq_oth a i with h | h
    · rw [h]; simpa [hb] using hina
    · rw [h]; simpa [hb, hoo] using hinb
  · intro i
    rcases eq_or_eq_oth a i with h | h
    · rw [h]; simpa [hb] using hila
    · rw [h]; simpa [hb, hoo] using hilb

/-- The view of the active particle, the action and the new state. -/
noncomputable def act (sh : Fin 2 → Amp) (st : Fin 2 → Fin 3) (a : Fin 2)
    (o : LocalOrientation) : AmpAction × Fin 3 :=
  rule (lookFrom sh (sh a) o) (st a)

/-- The **invariant is preserved** by every activation of one particle. -/
theorem inv_step {sh : Fin 2 → Amp} {st : Fin 2 → Fin 3} (a : Fin 2) (o : LocalOrientation)
    (hwf : ∀ i, (sh i).WellFormed) (hex : Exclusive sh) (hI : Inv sh st) :
    Inv (fun i => if i = a then moveFrom sh (sh a) o (act sh st a o).1 else sh i)
      (fun i => if i = a then (act sh st a o).2 else st i) := by
  set v := lookFrom sh (sh a) o with hv
  have hb : oth a ≠ a := oth_ne a
  have hoo : oth (oth a) = a := oth_oth a
  have hown := exists_own_iff (sh := sh) (a := a) o (hwf a)
  have hilb_of_expanded : (sh a).tail ≠ none → st a = 0 → st (oth a) ≠ 1 := by
    intro hexp h0 h1
    rcases hI.il (oth a) h1 with h | ⟨_, h, _⟩
    · rw [hoo, h0] at h; exact absurd h (by decide)
    · rw [hoo] at h; exact hexp h
  have hnot1 : (sh (oth a)).tail = none → st (oth a) ≠ 1 := fun h h1 => hI.sl _ h1 h
  have fin3 : ∀ s : Fin 3, s ≠ 1 → s = 0 ∨ s = 2 := by decide
  rcases rule_cases v (st a) with
    ⟨hs, hr⟩ | ⟨hs, ho, ⟨d, hd⟩, hr⟩ | ⟨hs, ho, hc, ⟨d, hd⟩, hr⟩ | ⟨hs, ho, hc, he, hr⟩ |
    ⟨hs, ho, ⟨d, hd⟩, hr⟩ | ⟨hs, ho, he, d, hd, hr⟩ | ⟨hs, ho, he, hne, hr⟩
  · -- a decided particle stays
    have h1 : act sh st a o = (.stay, st a) := hr
    rw [h1, moveFrom_stay]
    dsimp only
    have e1 : (fun i => if i = a then sh a else sh i) = sh := by
      funext i; by_cases h : i = a <;> simp [h]
    have e2 : (fun i => if i = a then st a else st i) = st := by
      funext i; by_cases h : i = a <;> simp [h]
    simp only [e1, e2]
    exact hI
  · -- expanded, sees a contracted neighbour: leader
    have h1 : act sh st a o = (.stay, 1) := hr
    rw [h1, moveFrom_stay]
    dsimp only
    obtain ⟨hx, hbc⟩ := look_con hd
    have hxb : (sh a).neighbour o d = (sh (oth a)).head := by
      rw [Amp.occupied_of_contracted _ hbc, Finset.mem_singleton] at hx; exact hx
    apply inv_update a _ _ hI (touch_at hI.touch a)
    · intro _; exact hown.mp ho
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (by decide)
    · intro _; decide
    · intro _
      rcases fin3 _ (hnot1 hbc) with h0 | h2
      · exact Or.inr ⟨h0, hbc, hxb ▸ Amp.neighbour_adj _ _ _⟩
      · exact Or.inl h2
    · intro h; exact absurd h (hnot1 hbc)
  · -- expanded, sees an expanded neighbour: contract into the head
    have h1 : act sh st a o = (.contractHead, 0) := hr
    rw [h1, moveFrom_contractHead]
    dsimp only
    obtain ⟨hx, _⟩ := look_exp hd
    apply inv_update a _ _ hI
    · exact ⟨(sh a).head, by simp [Amp.occupied], _, hx, Amp.neighbour_adj _ _ _⟩
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (by decide)
    · intro _; decide
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (hilb_of_expanded (hown.mp ho) hs)
  · -- expanded, sees nobody at its head: contract into the tail
    have h1 : act sh st a o = (.contractTail, 0) := hr
    obtain ⟨t, htl⟩ := Option.ne_none_iff_exists'.mp (hown.mp ho)
    rw [h1, moveFrom_contractTail sh o htl]
    dsimp only
    apply inv_update a _ _ hI
    · obtain ⟨x, hx, y, hy, hxy⟩ := touch_at hI.touch a
      rw [Amp.occupied_of_expanded _ t htl, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exfalso
        obtain ⟨d, hd⟩ := sees_adjacent (a := a) o hex hy hxy
        by_cases hbt : (sh (oth a)).tail = none
        · rw [ite_eq_left hbt] at hd; exact hc ⟨d, hd⟩
        · rw [ite_eq_right hbt] at hd; exact he ⟨d, hd⟩
      · exact ⟨x, by simp [Amp.occupied], y, hy, hxy⟩
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (by decide)
    · intro _; decide
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (hilb_of_expanded (hown.mp ho) hs)
  · -- contracted, sees an expanded neighbour: follower
    have h1 : act sh st a o = (.stay, 2) := hr
    rw [h1, moveFrom_stay]
    dsimp only
    have hac : (sh a).tail = none := by
      by_contra h; exact ho (hown.mpr h)
    obtain ⟨_, hbe⟩ := look_exp hd
    have hbn2 : st (oth a) ≠ 2 := fun h => hbe (hI.sn _ h)
    apply inv_update a _ _ hI (touch_at hI.touch a)
    · intro h; exact absurd h (by decide)
    · intro _; exact hac
    · intro _; exact hbn2
    · intro h; exact absurd h hbn2
    · intro h; exact absurd h (by decide)
    · intro _; exact Or.inl rfl
  · -- contracted, sees no expanded neighbour: expand and lead
    have h1 : act sh st a o = (.expand d, 1) := hr
    have hac : (sh a).tail = none := by
      by_contra h; exact ho (hown.mpr h)
    obtain ⟨hxa, hxb⟩ := look_empty hd
    have hfree : ¬ ∃ k, (sh a).neighbour o d ∈ (sh k).occupied := by
      rintro ⟨k, hk⟩
      rcases eq_or_eq_oth a k with rfl | rfl
      · exact hxa hk
      · exact hxb hk
    rw [h1, moveFrom_expand sh o d hac hfree]
    dsimp only
    obtain ⟨x, hx, y, hy, hxy⟩ := touch_at hI.touch a
    rw [Amp.occupied_of_contracted _ hac, Finset.mem_singleton] at hx
    subst hx
    have hbc : (sh (oth a)).tail = none := by
      by_contra hbt
      obtain ⟨d', hd'⟩ := sees_adjacent (a := a) o hex hy hxy
      rw [ite_eq_right hbt] at hd'
      exact he ⟨d', hd'⟩
    have hyb : y = (sh (oth a)).head := by
      rw [Amp.occupied_of_contracted _ hbc, Finset.mem_singleton] at hy; exact hy
    apply inv_update a _ _ hI
    · exact ⟨(sh a).head, by simp [Amp.occupied], y, hy, hxy⟩
    · intro _; simp
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h (by decide)
    · intro _; decide
    · intro _
      rcases fin3 _ (hnot1 hbc) with h0 | h2
      · exact Or.inr ⟨h0, hbc, hyb ▸ hxy⟩
      · exact Or.inl h2
    · intro h; exact absurd h (hnot1 hbc)
  · -- contracted with no empty neighbour: impossible
    exfalso
    have hac : (sh a).tail = none := by
      by_contra h; exact ho (hown.mpr h)
    obtain ⟨d, hd⟩ := exists_empty (sh := sh) (a := a) o hac
    exact hne d hd


/-! ## Progress of one activation -/

/-- A contracted undecided particle decides when it is activated. -/
theorem progress_contracted {sh : Fin 2 → Amp} {st : Fin 2 → Fin 3} (a : Fin 2)
    (o : LocalOrientation) (h0 : st a = 0) (hc : (sh a).tail = none) :
    (act sh st a o).2 ≠ 0 := by
  have hno : ¬ ∃ d, lookFrom sh (sh a) o d = .own := by
    rintro ⟨d, hd⟩
    have := look_own hd
    rw [Amp.occupied_of_contracted _ hc, Finset.mem_singleton] at this
    exact neighbour_ne_head _ _ _ this
  unfold act
  rcases rule_cases (lookFrom sh (sh a) o) (st a) with
    ⟨hs, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, _, hr⟩ | ⟨_, _, _, _, _, hr⟩ |
    ⟨_, _, _, hne, _⟩
  · exact absurd h0 hs
  · exact absurd ho hno
  · exact absurd ho hno
  · exact absurd ho hno
  · rw [hr]; exact (by decide : (2 : Fin 3) ≠ 0)
  · rw [hr]; exact (by decide : (1 : Fin 3) ≠ 0)
  · obtain ⟨d, hd⟩ := exists_empty (sh := sh) (a := a) o hc
    exact absurd hd (hne d)

/-- An undecided particle, when activated, decides or ends contracted. -/
theorem progress_any {sh : Fin 2 → Amp} {st : Fin 2 → Fin 3} (a : Fin 2)
    (o : LocalOrientation) (hwf : (sh a).WellFormed) (h0 : st a = 0) :
    (act sh st a o).2 ≠ 0 ∨ (moveFrom sh (sh a) o (act sh st a o).1).tail = none := by
  by_cases hc : (sh a).tail = none
  · exact Or.inl (progress_contracted a o h0 hc)
  · unfold act
    rcases rule_cases (lookFrom sh (sh a) o) (st a) with
      ⟨hs, _⟩ | ⟨_, _, _, hr⟩ | ⟨_, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩ | ⟨_, _, _, hr⟩ |
      ⟨_, _, _, _, _, hr⟩ | ⟨_, ho, _⟩
    · exact absurd h0 hs
    · rw [hr]; left; decide
    · rw [hr, moveFrom_contractHead]; right; rfl
    · obtain ⟨t, htl⟩ := Option.ne_none_iff_exists'.mp hc
      rw [hr, moveFrom_contractTail sh o htl]; right; rfl
    · rw [hr]; left; decide
    · rw [hr]; left; exact (by decide : (1 : Fin 3) ≠ 0)
    · exact absurd ((exists_own_iff o hwf).mpr hc) ho

/-- A decided particle keeps its state. -/
theorem act_decided {sh : Fin 2 → Amp} {st : Fin 2 → Fin 3} (a : Fin 2)
    (o : LocalOrientation) (h : st a ≠ 0) : (act sh st a o).2 = st a := by
  unfold act
  simp [rule, h]

/-! ## Executions -/

/-- The shapes of the particles of an execution in a round. -/
def shapes (e : Execution (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2)) (t : ℕ) :
    Fin 2 → Amp := fun i => (e.conf t i).1.1

/-- The states of the particles of an execution in a round. -/
def states (e : Execution (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2)) (t : ℕ) :
    Fin 2 → Fin 3 := fun i => (e.conf t i).2

/-- One activation event of an execution of the protocol. -/
theorem exec_succ (e : Execution (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2)) (t : ℕ)
    {a : Fin 2} (hσ : e.sched t = {a}) :
    shapes e (t + 1) = (fun i => if i = a then
        moveFrom (shapes e t) (shapes e t a) (e.adv t a)
          (act (shapes e t) (states e t) a (e.adv t a)).1 else shapes e t i) ∧
    states e (t + 1) = (fun i => if i = a then
        (act (shapes e t) (states e t) a (e.adv t a)).2 else states e t i) := by
  constructor
  · funext i
    by_cases h : i = a
    · subst h
      simp only [shapes, e.step_eq t, step, hσ, Set.mem_singleton_iff, ite_true]
      rfl
    · simp only [shapes, e.step_eq t, step, hσ, Set.mem_singleton_iff, h, ite_false]
  · funext i
    by_cases h : i = a
    · subst h
      simp only [states, e.step_eq t, step, hσ, Set.mem_singleton_iff, ite_true]
      rfl
    · simp only [states, e.step_eq t, step, hσ, Set.mem_singleton_iff, h, ite_false]

/-- The invariant holds in every round of an execution under an atomic scheduler. -/
theorem inv_exec (e : Execution (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2))
    (hseq : ∀ t, ∃ a, e.sched t = {a})
    (hwf : ∀ t i, (shapes e t i).WellFormed) (hex : ∀ t, Exclusive (shapes e t))
    (h0 : Inv (shapes e 0) (states e 0)) : ∀ t, Inv (shapes e t) (states e t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨a, hσ⟩ := hseq t
    obtain ⟨h1, h2⟩ := exec_succ e t hσ
    rw [h1, h2]
    exact inv_step a (e.adv t a) (hwf t) (hex t) ih

/-- A decided particle stays decided, in the same state. -/
theorem decided_stays (e : Execution (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2))
    (hseq : ∀ t, ∃ a, e.sched t = {a}) (i : Fin 2) (t : ℕ) (h : states e t i ≠ 0) :
    ∀ k, states e (t + k) i = states e t i := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a, hσ⟩ := hseq (t + k)
    rw [← add_assoc, (exec_succ e (t + k) hσ).2]
    by_cases hia : i = a
    · subst hia
      simp only [ite_true]
      rw [act_decided _ _ (by rw [ih]; exact h), ih]
    · simp only [hia, ite_false]
      exact ih

/-- An undecided particle that is contracted stays so until it decides. -/
theorem contracted_until_decided
    (e : Execution (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2))
    (hseq : ∀ t, ∃ a, e.sched t = {a}) (i : Fin 2) (t : ℕ)
    (h0 : states e t i = 0) (hc : (shapes e t i).tail = none) :
    ∀ k, states e (t + k) i ≠ 0 ∨
      (states e (t + k) i = 0 ∧ (shapes e (t + k) i).tail = none) := by
  intro k
  induction k with
  | zero => exact Or.inr ⟨h0, hc⟩
  | succ k ih =>
    obtain ⟨a, hσ⟩ := hseq (t + k)
    obtain ⟨h1, h2⟩ := exec_succ e (t + k) hσ
    rw [← add_assoc, h1, h2]
    by_cases hia : i = a
    · subst hia
      simp only [ite_true]
      rcases ih with hd | ⟨hz, hct⟩
      · left; rw [act_decided _ _ hd]; exact hd
      · left; exact progress_contracted _ _ hz hct
    · simp only [hia, ite_false]
      exact ih

/-- **Every particle decides by its second activation**: this is the sense of the time
bound of two epochs for `twoProgram` (in each of which every
particle is activated at least once). -/
theorem decided_by_second_activation
    (e : Execution (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2))
    (hseq : ∀ t, ∃ a, e.sched t = {a}) (hwf : ∀ t i, (shapes e t i).WellFormed)
    (i : Fin 2) {t₁ t₂ : ℕ}
    (h₁ : i ∈ e.sched t₁) (h₂ : i ∈ e.sched t₂) (hlt : t₁ < t₂) :
    states e (t₂ + 1) i ≠ 0 := by
  have single : ∀ t, i ∈ e.sched t → e.sched t = {i} := by
    intro t ht
    obtain ⟨a, ha⟩ := hseq t
    rw [ha, Set.mem_singleton_iff] at ht
    rw [ha, ht]
  -- after the first activation, the particle is decided, or undecided and contracted
  have after1 : states e (t₁ + 1) i ≠ 0 ∨
      (states e (t₁ + 1) i = 0 ∧ (shapes e (t₁ + 1) i).tail = none) := by
    obtain ⟨h1, h2⟩ := exec_succ e t₁ (single t₁ h₁)
    rw [h1, h2]
    simp only [ite_true]
    by_cases hd : states e t₁ i = 0
    · rcases progress_any (sh := shapes e t₁) i (e.adv t₁ i) (hwf t₁ i) hd with h | h
      · exact Or.inl h
      · by_cases hz : (act (shapes e t₁) (states e t₁) i (e.adv t₁ i)).2 = 0
        · exact Or.inr ⟨hz, h⟩
        · exact Or.inl hz
    · left; rw [act_decided _ _ hd]; exact hd
  obtain ⟨k, rfl⟩ : ∃ k, t₂ = t₁ + 1 + k := ⟨t₂ - (t₁ + 1), by omega⟩
  have at2 : states e (t₁ + 1 + k) i ≠ 0 ∨
      (states e (t₁ + 1 + k) i = 0 ∧ (shapes e (t₁ + 1 + k) i).tail = none) := by
    rcases after1 with hd | ⟨hz, hct⟩
    · left; rw [decided_stays e hseq i _ hd k]; exact hd
    · exact contracted_until_decided e hseq i _ hz hct k
  obtain ⟨_, h2⟩ := exec_succ e _ (single _ h₂)
  rw [h2]
  simp only [ite_true]
  rcases at2 with hd | ⟨hz, hct⟩
  · rw [act_decided _ _ hd]; exact hd
  · exact progress_contracted _ _ hz hct

/-- Under a fair atomic scheduler every particle eventually decides. -/
theorem eventually_decided (e : Execution (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2))
    (hseq : ∀ t, ∃ a, e.sched t = {a}) (hwf : ∀ t i, (shapes e t i).WellFormed)
    (hfair : e.sched.Fair) (i : Fin 2) : ∃ T, states e T i ≠ 0 := by
  obtain ⟨t₁, -, h₁⟩ := hfair i 0
  obtain ⟨t₂, ht₂, h₂⟩ := hfair i (t₁ + 1)
  exact ⟨t₂ + 1, decided_by_second_activation e hseq hwf i h₁ h₂ (by omega)⟩

/-! ## Connectivity -/

/-- Two touching well-formed particles occupy a connected set of nodes. -/
theorem connected_of_touch {sh : Fin 2 → Amp} (hwf : ∀ i, (sh i).WellFormed)
    (ht : ∃ x ∈ (sh 0).occupied, ∃ y ∈ (sh 1).occupied, lattice.Adj x y) :
    ConnectedShape (occupiedNodes sh) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := ht
  have memS : ∀ i z, z ∈ (sh i).occupied → z ∈ occupiedNodes sh := fun i z hz => ⟨i, hz⟩
  let X : occupiedNodes sh := ⟨x, memS 0 x hx⟩
  have reach : ∀ z : occupiedNodes sh, (induced (occupiedNodes sh)).Reachable X z := by
    rintro ⟨z, i, hz⟩
    have hXY : (induced (occupiedNodes sh)).Reachable X ⟨y, memS 1 y hy⟩ :=
      SimpleGraph.Adj.reachable (G := induced (occupiedNodes sh)) hxy
    fin_cases i
    · rcases occupied_eq_or_adj (hwf 0) hx hz with h | h
      · subst h; rfl
      · exact SimpleGraph.Adj.reachable (G := induced (occupiedNodes sh)) h
    · rcases occupied_eq_or_adj (hwf 1) hy hz with h | h
      · subst h; exact hXY
      · exact hXY.trans (SimpleGraph.Adj.reachable (G := induced (occupiedNodes sh)) h)
  rw [ConnectedShape, SimpleGraph.connected_iff]
  exact ⟨fun u v => (reach u).symm.trans (reach v), ⟨X⟩⟩

/-- Two particles in a connected configuration touch. -/
theorem touch_of_connected {sh : Fin 2 → Amp} (hex : Exclusive sh)
    (hc : ConnectedShape (occupiedNodes sh)) :
    ∃ x ∈ (sh 0).occupied, ∃ y ∈ (sh 1).occupied, lattice.Adj x y := by
  have memS : ∀ i z, z ∈ (sh i).occupied → z ∈ occupiedNodes sh := fun i z hz => ⟨i, hz⟩
  let u : occupiedNodes sh := ⟨(sh 0).head, memS 0 _ (Amp.mem_occupied_head _)⟩
  let v : occupiedNodes sh := ⟨(sh 1).head, memS 1 _ (Amp.mem_occupied_head _)⟩
  obtain ⟨p⟩ := hc.preconnected u v
  have hu : u ∈ {z : occupiedNodes sh | z.1 ∈ (sh 0).occupied} := Amp.mem_occupied_head _
  have hv : v ∉ {z : occupiedNodes sh | z.1 ∈ (sh 0).occupied} := by
    intro h
    exact Finset.disjoint_left.mp (hex 0 1 (by decide)) h (Amp.mem_occupied_head _)
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart _ hu hv
  obtain ⟨⟨z, i, hz⟩, ⟨z', i', hz'⟩⟩ := d.toProd
  refine ⟨d.fst.1, hd1, d.snd.1, ?_, d.adj⟩
  obtain ⟨j, hj⟩ := d.snd.2
  fin_cases j
  · exact absurd hj hd2
  · exact hj


/-! ## The election on an execution -/

/-- **The protocol elects a leader on every execution under an atomic scheduler**, from
every connected, physically valid start of two particles, and the configuration stays
connected throughout. -/
theorem elects_and_stays_connected (init : Fin 2 → Amp)
    (hconn : ConnectedShape (occupiedNodes init))
    (e : Execution (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2))
    (h0 : e.conf 0 = initialConfiguration (amoebaSystem (Fin 2)) (twoProgram.toAlgorithm 2) init)
    (hseq : IsSequential e.sched)
    (hwf : ∀ t i, (shapes e t i).WellFormed) (hex : ∀ t, Exclusive (shapes e t)) :
    StaysConnected (fun t => occupiedNodes (shapes e t)) ∧
      ExecutionGoal e twoProgram.leader := by
  have hsh0 : shapes e 0 = init := by
    funext i; simp only [shapes, h0]; rfl
  have hst0 : ∀ i, states e 0 i = 0 := by
    intro i; simp only [states, h0]; rfl
  have hI0 : Inv (shapes e 0) (states e 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsh0]; exact touch_of_connected (hsh0 ▸ hex 0) hconn
    · intro i h; rw [hst0] at h; exact absurd h (by decide)
    · intro i h; rw [hst0] at h; exact absurd h (by decide)
    · intro i h; rw [hst0] at h; exact absurd h (by decide)
    · intro i h; rw [hst0] at h; exact absurd h (by decide)
  have hI := inv_exec e hseq.1 hwf hex hI0
  refine ⟨fun t => connected_of_touch (hwf t) (hI t).touch, ?_⟩
  obtain ⟨T₀, hT₀⟩ := eventually_decided e hseq.1 hwf hseq.2 0
  obtain ⟨T₁, hT₁⟩ := eventually_decided e hseq.1 hwf hseq.2 1
  have hd0 : states e (T₀ + T₁) 0 ≠ 0 := by
    rw [decided_stays e hseq.1 0 T₀ hT₀ T₁]; exact hT₀
  have hd1 : states e (T₀ + T₁) 1 ≠ 0 := by
    rw [add_comm, decided_stays e hseq.1 1 T₁ hT₁ T₀]; exact hT₁
  set T := T₀ + T₁
  have later : ∀ t ≥ T, ∀ i, states e t i = states e T i := by
    intro t ht i
    obtain ⟨k, rfl⟩ : ∃ k, t = T + k := ⟨t - T, by omega⟩
    exact decided_stays e hseq.1 i T (by fin_cases i <;> assumption) k
  have fin3 : ∀ s : Fin 3, s ≠ 0 → s ≠ 1 → s = 2 := by decide
  -- exactly one of the two particles is the leader from round `T` on
  obtain ⟨p, hp⟩ : ∃ p : Fin 2, ∀ q, states e T q = 1 ↔ q = p := by
    by_cases h01 : states e T 0 = 1
    · refine ⟨0, fun q => ?_⟩
      fin_cases q
      · simpa using h01
      · have : states e T 1 ≠ 1 := by
          rcases (hI T).il 0 h01 with h | ⟨h, _⟩
          · intro h'; exact absurd (h.symm.trans h') (by decide)
          · exact absurd h hd1
        simpa using this
    · have h02 : states e T 0 = 2 := fin3 _ hd0 h01
      have h12 : states e T 1 ≠ 2 := (hI T).inn 0 h02
      have h11 : states e T 1 = 1 := by
        by_contra h; exact h12 (fin3 _ hd1 h)
      refine ⟨1, fun q => ?_⟩
      fin_cases q
      · simpa using h01
      · simpa using h11
  refine ⟨T, p, fun t ht q => ?_⟩
  show (e.conf t q).2 = 1 ↔ q = p
  have := later t ht q
  simp only [states] at this
  rw [this]
  exact hp q

end TwoParticle

open TwoParticle

/-! ## The election over the parts of a variant

Restated on 13 Nov 2026 over the parts of a variant (`Assemble.Matter.Amoebot.Parts`): a hypothesis
on the value of an axis (`axes.scheduler = .strong ∨ axes.scheduler = .sequential`, …) is a
property of the meaning (`P.scheduler.Atomic`, …), and a fact the old lemma used for every value
of an axis (`orientation_const`, `Shape.holds_connected`, the two values of the connectivity) is a
property every value has (`AdmitsAligned`, `Connected`, `OfStays`).  The old forms are derived in
`Proofs/Engine.lean`. -/

/-- Under an atomic scheduler and an activation that adds nothing to it, the round schedule of
an allowed run is sequential. -/
theorem sequential_of_env {P : Amoebot.Parts} (hs : P.scheduler.Atomic)
    (ha : P.activation.Plain) {n : ℕ} {S : Type} {alg : Algorithm (amoebaSystem (Fin n)) S}
    {e : Execution (amoebaSystem (Fin n)) alg} (he : Amoebot.env P e) : IsSequential e.sched :=
  (hs.2 e).mp ((ha P.scheduler e).mp he.1)

/-- **The protocol solves every instance of two particles** it admits, for the moving
variants with an atomic scheduler: every allowed run stays connected (so it meets every
connectivity condition that a connected run meets) and elects exactly one leader, and an allowed
run exists. -/
theorem twoProgram_solves (P : Amoebot.Parts)
    (hs : P.scheduler.Atomic) (ha : P.activation.Plain) (hm : P.movement.Free)
    (hor : P.orientation.AdmitsAligned) (hc : P.connectivity.OfStays)
    (hg : P.goal = Assumptions.Goal.LeaderElectionAmoebots.meaning)
    (w : MatterInstance) (hn : w.n = 2) (hconn : ConnectedShape w.occupied)
    (hpv : w.PhysicallyValid) :
    P.readings.solves twoProgram w := by
  obtain ⟨o, s, a, m, sh, c, mv, g⟩ := P
  dsimp only at hg
  subst hg
  refine ⟨?_, ?_⟩
  · -- an allowed run: the round-robin schedule, every particle with the same orientation
    have hpos : 0 < w.n := by omega
    refine ⟨execOf (twoProgram.toAlgorithm w.n) (sequentialSched w.n hpos)
      (fun _ _ => ⟨0, false⟩)
      (initialConfiguration (amoebaSystem (Fin w.n)) (twoProgram.toAlgorithm w.n)
        (fun i => w.init i)), rfl, ?_, rfl, ?_⟩
    · exact (ha s _).mpr ((hs.2 _).mpr (sequentialSched_isSequential w.n hpos))
    · intro t; exact hor
  · intro e he
    have hpv' := Amoebot.runAdmissible_physicallyValid _ hs ha.keepsAtomic twoProgram w e hpv he
    have hseq := sequential_of_env (P := ⟨o, s, a, m, sh, c, mv, _⟩) hs ha he.2
    obtain ⟨n, init, target, object, site₁, site₂, sources, cost, colour, h, α, δ⟩ := w
    simp only at hn
    subst hn
    have key := elects_and_stays_connected init hconn e he.1 hseq
      (fun t i => (hpv' t).1 i) (fun t => (hpv' t).2)
    exact ⟨hc _ _ key.1, hm _, key.2⟩

/-- The protocol is an algorithm of every variant whose memory allows every program (the
constant-memory variants). -/
theorem twoProgram_admissible (P : Amoebot.Parts) (hm : P.memory.AdmitsEvery) :
    Amoebot.Admissible P twoProgram :=
  ⟨by decide, hm _ _⟩

/-- The protocol as an algorithm of a variant whose memory allows every program. -/
def twoAlgorithm (P : Amoebot.Parts) (hm : P.memory.AdmitsEvery) : Amoebot.AlgoOf P.readings :=
  ⟨3, 1, twoProgram, twoProgram_admissible P hm⟩

/-- **The claim over an amoebot model**, with the two-particle algorithm: it uses two
particles and three states, and solves every instance it admits. -/
theorem claim_twoAlgorithm (axes : MatterAxes) (goal : MatterGoal) (P : Amoebot.Parts)
    (hs : P.scheduler.Atomic) (ha : P.activation.Plain) (hm : P.movement.Free)
    (hor : P.orientation.AdmitsAligned) (hc : P.connectivity.OfStays)
    (hg : P.goal = Assumptions.Goal.LeaderElectionAmoebots.meaning)
    (hmem : P.memory.AdmitsEvery) (t : Bound (Amoebot.model axes goal P).World)
    (ht : TimeHolds (Amoebot.model axes goal P) t (twoAlgorithm P hmem))
    (hholes : P.shape.OfConnected) (hshape : P.shape.Connected) :
    Claim (Amoebot.model axes goal P) .finite .finite .finite t := by
  refine ⟨twoAlgorithm P hmem, trivial, trivial, trivial, ht, ?_, ?_⟩
  · obtain ⟨w, hw, hsh, hpv⟩ := Amoebot.exists_line_instance 2 (by norm_num)
    exact ⟨w, hw, hholes _ hsh, hpv⟩
  rintro w ⟨hn, hsh, hpv⟩
  exact twoProgram_solves P hs ha hm hor hc hg w hn (hshape _ hsh) hpv

/-- Two epochs give each particle two activations, so both decisions and the
unique elected leader are fixed by the end of the second epoch. -/
theorem twoProgram_timeBound (P : Amoebot.Parts)
    (hs : P.scheduler.Atomic) (ha : P.activation.Plain) (hm : P.movement.Free)
    (hor : P.orientation.AdmitsAligned) (hc : P.connectivity.OfStays)
    (hg : P.goal = Assumptions.Goal.LeaderElectionAmoebots.meaning)
    (w : MatterInstance) (hn : w.n = 2) (hconn : ConnectedShape w.occupied)
    (hpv : w.PhysicallyValid) : P.readings.TimeBound twoProgram w 2 := by
  have hsol := twoProgram_solves P hs ha hm hor hc hg w hn hconn hpv
  obtain ⟨o, s, a, m, sh, c, mv, g⟩ := P
  dsimp only at hg
  subst hg
  refine ⟨hsol.1, ?_⟩
  intro e he
  have hpv' := Amoebot.runAdmissible_physicallyValid _ hs ha.keepsAtomic twoProgram w e hpv he
  have hseq : IsSequential e.sched := sequential_of_env (P := ⟨o, s, a, m, sh, c, mv, _⟩) hs ha he.2
  have htask := (hsol.2 e he).2.2
  obtain ⟨n, init, target, object, site₁, site₂, sources, cost, colour, h, α, δ⟩ := w
  simp only at hn
  subst hn
  change ExecutionGoal e twoProgram.leader at htask
  obtain ⟨L, a, hleader⟩ := htask
  constructor
  · exact ⟨L, L, le_rfl, a, hleader⟩
  · intro T hepoch
    obtain ⟨u, ⟨_, hu⟩, v, ⟨huv, hv⟩, hvT⟩ := hepoch
    change v ≤ T at hvT
    have hdec : ∀ i : Fin 2, states e T i ≠ 0 := by
      intro i
      obtain ⟨t₁, _, ht₁, ha₁⟩ := hu i
      obtain ⟨t₂, ht₂, ht₂v, ha₂⟩ := hv i
      have hd := decided_by_second_activation e hseq.1 (fun t i => (hpv' t).1 i)
        i ha₁ ha₂ (by omega)
      have heq := decided_stays e hseq.1 i (t₂ + 1) hd (T - (t₂ + 1))
      have : t₂ + 1 + (T - (t₂ + 1)) = T := by omega
      rw [this] at heq
      rw [heq]
      exact hd
    refine ⟨T, le_rfl, a, ?_⟩
    intro t ht i
    have heq := decided_stays e hseq.1 i T (hdec i) (max t L - T)
    have hsum : T + (max t L - T) = max t L := by omega
    rw [hsum] at heq
    have heq' := decided_stays e hseq.1 i T (hdec i) (t - T)
    have hsum' : T + (t - T) = t := by omega
    rw [hsum'] at heq'
    have hl := hleader (max t L) (le_max_right _ _) i
    change states e (max t L) i = 1 ↔ i = a at hl
    change states e t i = 1 ↔ i = a
    rw [heq] at hl
    rw [heq']
    exact hl

/-- The two-particle protocol has a measured bound of two epochs on every
admitted instance, and time zero outside the admitted domain. -/
theorem timeHolds_bigO_size (axes : MatterAxes) (goal : MatterGoal) (P : Amoebot.Parts)
    (hs : P.scheduler.Atomic) (ha : P.activation.Plain) (hm : P.movement.Free)
    (hor : P.orientation.AdmitsAligned) (hc : P.connectivity.OfStays)
    (hg : P.goal = Assumptions.Goal.LeaderElectionAmoebots.meaning)
    (hmem : P.memory.AdmitsEvery) (hshape : P.shape.Connected) :
    TimeHolds (Amoebot.model axes goal P)
      (.bigO fun w => (Amoebot.model axes goal P).size w)
      (twoAlgorithm P hmem) := by
  constructor
  · refine ⟨2, fun w => ?_⟩
    by_cases hadm : w.n = 2 ∧ P.shape.holds w.occupied ∧ w.PhysicallyValid
    · have hb := twoProgram_timeBound P hs ha hm hor hc hg w hadm.1
        (hshape _ hadm.2.1) hadm.2.2
      have htime := P.readings.time_le hb
      change P.readings.time twoProgram w ≤ 2 * w.config.card + 2
      omega
    · change P.readings.time twoProgram w ≤ 2 * w.config.card + 2
      simp only [Amoebot.Readings.time, Amoebot.Parts.readings, twoProgram] at *
      simp [hadm]
  · intro w hw
    exact ⟨2, twoProgram_timeBound P hs ha hm hor hc hg w hw.1
      (hshape _ hw.2.1) hw.2.2⟩

/-! ## Non-degeneracy of the witness -/

/-- The witness is **not** the one-particle solver: its team is two. -/
theorem twoAlgorithm_team (axes : MatterAxes) (goal : MatterGoal) (P : Amoebot.Parts)
    (hm : P.memory.AdmitsEvery) :
    (Amoebot.model axes goal P).agents (twoAlgorithm P hm) = 2 := rfl

/-- Two contracted particles side by side. -/
def pairInit : Fin 2 → Amp := fun i => ⟨(i.val, 0), none⟩

/-- Two contracted particles side by side: an admitted instance of every variant. -/
def pairInstance : MatterInstance where
  n := 2
  init := pairInit
  target := ∅
  object := ∅
  site₁ := 0
  site₂ := 0
  sources := ∅
  cost := 0
  colour _ := false
  h := 0
  α := 0
  δ := 0

theorem pair_connected : ConnectedShape pairInstance.occupied := by
  apply connected_of_touch (sh := pairInit) (fun i => trivial)
  exact ⟨(0, 0), by simp [pairInit, Amp.occupied], (1, 0),
    by simp [pairInit, Amp.occupied], ⟨0, by simp [dirVec]⟩⟩

theorem pair_physicallyValid : pairInstance.PhysicallyValid := by
  refine ⟨fun i => trivial, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pairInstance, pairInit, Amp.occupied]

/-- The admitted instances of the witness are not vacuous: the protocol solves the
instance of two contracted particles side by side, in the model of row 1. -/
theorem twoAlgorithm_solves_pair :
    (Amoebot.model axes_deterministic_chirality leaderElectionGoal
        parts_deterministic_chirality).admits
        (twoAlgorithm parts_deterministic_chirality
          Assumptions.Model.Memory.Constant.admitsEvery) pairInstance ∧
      (Amoebot.model axes_deterministic_chirality leaderElectionGoal
          parts_deterministic_chirality).Solves
        (twoAlgorithm parts_deterministic_chirality
          Assumptions.Model.Memory.Constant.admitsEvery) pairInstance := by
  have hpv : pairInstance.PhysicallyValid := by
    refine ⟨fun i => trivial, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pairInstance, pairInit, Amp.occupied]
  have hconn : ConnectedShape pairInstance.occupied := pair_connected
  refine ⟨⟨rfl, hconn, hpv⟩, ?_⟩
  exact twoProgram_solves _ Assumptions.Model.Scheduler.Strong.atomic
    Assumptions.Family.ScatteringAmoebots.Activation.Adversarial.plain
    Assumptions.Family.LeaderElectionAmoebots.Movement.Moving.free
    Assumptions.Model.Orientation.Chirality.admitsAligned
    Assumptions.Model.Connectivity.MayDisconnect.ofStays rfl _ rfl hconn hpv

/-! ## Row 10a: the symmetry obstruction of [Bazzi2019Stationary] under the weak scheduler

The survey's lower bound for the variant `stationary-chirality`: on a configuration with
`k`-fold rotational symmetry, fewer than `k` leaders cannot be elected by stationary
particles under the **weak** scheduler, even with chirality ([Bazzi2019Stationary], §5.3).
The obligation is stated on the instances of two particles (`QuestionOn`, team `= 2`).

The proof is the paper's: two contracted particles side by side are symmetric under the
rotation by `π`, which preserves chirality. The weak scheduler may activate both in every
round (all read, then all write), and the adversary gives the two particles the rotated
local orientations, so they see the same view. Stationary particles never change the
configuration, so the views stay equal, and the two particles go through the same states.
In every round both or neither claim the leadership. The argument does not use that the
particles of the engine are silent: two particles with the same state and the same view
write the same flags as well. -/

/-- The local orientations of the symmetric run: the second particle is rotated by `π`. -/
def symAdv : Fin 2 → LocalOrientation := fun i => if i = 0 then ⟨0, false⟩ else ⟨3, false⟩

/-- In the start of two contracted particles side by side, with the rotated orientations,
the two particles have the **same view**. -/
theorem symView :
    lookFrom pairInit (pairInit 0) (symAdv 0) =
      lookFrom pairInit (pairInit 1) (symAdv 1) := by
  funext d
  have h0 := look_eq pairInit 0 (symAdv 0) d
  have h1 := look_eq pairInit 1 (symAdv 1) d
  rw [h0, h1]
  fin_cases d <;>
    simp [oth, pairInit, symAdv, Amp.neighbour, LocalOrientation.toGlobal, Amp.occupied] <;>
    decide

/-- **No program elects a unique leader in the symmetric start** under a scheduler that allows
every fair asynchronous trace (the weak one), with an orientation that allows a common chirality
and stationary particles: the symmetric run defeats it. -/
theorem not_solves_pair_weak (P : Amoebot.Parts) (hsch : P.scheduler.AdmitsFairTraces)
    (hact : P.activation.Plain) (hor : P.orientation.OfChirality) (hmov : P.movement.Pins)
    (hg : P.goal = Assumptions.Goal.LeaderElectionAmoebots.meaning)
    {k q : ℕ} (p : MatterProgram k q) :
    ¬ P.readings.solves p pairInstance := by
  obtain ⟨o, s, a, m, sh, c, mv, g⟩ := P
  dsimp only at hg
  subst hg
  rintro ⟨-, hall⟩
  let e : Execution (amoebaSystem (Fin 2)) (p.toAlgorithm 2) :=
    execOf (p.toAlgorithm 2) (fun _ => Set.univ) (fun _ => symAdv)
      (initialConfiguration (amoebaSystem (Fin 2)) (p.toAlgorithm 2)
        (fun i => pairInstance.init i))
  have hfair : e.sched.Fair := fun _ t => ⟨t, le_rfl, trivial⟩
  have he : Amoebot.Readings.runAdmissible (Amoebot.Parts.readings
      ⟨o, s, a, m, sh, c, mv, Assumptions.Goal.LeaderElectionAmoebots.meaning⟩)
      p pairInstance e := by
    refine ⟨rfl, ?_, rfl, ?_⟩
    · exact (hact s e).mpr (hsch e hfair (Execution.isFairTrace e hfair))
    · intro t
      apply hor
      intro i; fin_cases i <;> rfl
  obtain ⟨-, hmv, htask⟩ := hall e he
  have hmv : ∀ t j, (e.conf t j).1.1 = (e.conf 0 j).1.1 := hmov _ hmv
  have hsh : ∀ t, (fun j : Fin 2 => (e.conf t j).1.1) = pairInit := by
    intro t; funext j; rw [hmv t j]; rfl
  have hsame : ∀ t, (e.conf t 0).2 = (e.conf t 1).2 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [e.step_eq t, step_active _ _ _ _ _ (show (0 : Fin 2) ∈ e.sched t from trivial),
        step_active _ _ _ _ _ (show (1 : Fin 2) ∈ e.sched t from trivial)]
      show (p.compute (lookFrom (fun j => (e.conf t j).1.1) (e.conf t 0).1.1 (symAdv 0))
          (e.conf t 0).2 (fun _ => none)).2.1 =
        (p.compute (lookFrom (fun j => (e.conf t j).1.1) (e.conf t 1).1.1 (symAdv 1))
          (e.conf t 1).2 (fun _ => none)).2.1
      have h0 : (e.conf t 0).1.1 = pairInit 0 := congrFun (hsh t) 0
      have h1 : (e.conf t 1).1.1 = pairInit 1 := congrFun (hsh t) 1
      rw [hsh t, h0, h1, symView, ih]
  apply Survey.LeaderElectionAmoebots.not_goal_of_agreeing (by decide) _ htask
  intro t a b
  show p.leader (e.conf t a).2 = p.leader (e.conf t b).2
  have : ∀ c : Fin 2, (e.conf t c).2 = (e.conf t 0).2 := by
    intro c; fin_cases c
    · rfl
    · exact (hsame t).symm
  rw [this a, this b]

/-- **The obstruction of row 10a over the parts of a variant**: under a scheduler that allows
every fair asynchronous trace, an activation that adds nothing to it, an orientation that allows
a common chirality, stationary particles, and a shape that allows every connected start, no
algorithm elects a unique leader in every instance of two particles it admits; the start of two
contracted particles side by side defeats each of them. -/
theorem questionOn_pair_weak (axes : MatterAxes) (goal : MatterGoal) (P : Amoebot.Parts)
    (hsch : P.scheduler.AdmitsFairTraces) (hact : P.activation.Plain)
    (hor : P.orientation.OfChirality) (hmov : P.movement.Pins)
    (hg : P.goal = Assumptions.Goal.LeaderElectionAmoebots.meaning)
    (hholes : P.shape.OfConnected) :
    QuestionOn (Amoebot.model axes goal P)
      (fun w => (Amoebot.model axes goal P).team w = 2)
      .finite .finite .finite .finite := by
  apply QuestionOn.of_forall
  rintro alg ⟨w, ⟨hn, -, -⟩, hw2⟩
  refine ⟨pairInstance, ⟨(hw2.symm.trans hn :), hholes _ pair_connected, pair_physicallyValid⟩,
    rfl, ?_⟩
  exact not_solves_pair_weak P hsch hact hor hmov hg alg.2.2.1

/-! ### Non-vacuity of row 10a

The class is not out of reach: a program of two stationary particles **solves** an
admitted instance of two particles, one contracted and one expanded, whatever the weak
scheduler does (`QuestionOn.Met`). The expanded particle elects itself. So the
impossibility is about the symmetric start, as in the paper, and not about the class. -/

/-- One contracted particle beside an expanded one: an asymmetric start of two. -/
def asymInit : Fin 2 → Amp := fun i => if i = 0 then ⟨(0, 0), none⟩ else ⟨(1, 0), some (2, 0)⟩

/-- The asymmetric start, as an instance. -/
def asymInstance : MatterInstance where
  n := 2
  init := asymInit
  target := ∅
  object := ∅
  site₁ := 0
  site₂ := 0
  sources := ∅
  cost := 0
  colour _ := false
  h := 0
  α := 0
  δ := 0

theorem asymInit_wf (i : Fin 2) : (asymInit i).WellFormed := by
  fin_cases i
  · trivial
  · exact ⟨0, by simp [asymInit, dirVec]⟩

/-- The program "lead iff expanded": a particle decides, at its first activation, by
whether it sees its own tail; it never moves. -/
def ownProgram : MatterProgram 3 1 where
  init := 0
  compute v s _ :=
    (.stay, (if s = 0 then (if ∃ d, v d = .own then 1 else 2) else s), fun _ => none)
  leader s := s = 1
  battery _ := 0
  harvest _ := 0
  spin _ := 0
  particles := 2
  bound := 0

theorem asymInstance_physicallyValid : asymInstance.PhysicallyValid := by
  refine ⟨asymInit_wf, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [asymInstance, asymInit, Amp.occupied]

theorem asymInstance_connected : ConnectedShape asymInstance.occupied := by
  apply connected_of_touch (sh := asymInit) asymInit_wf
  exact ⟨(0, 0), by simp [asymInit, Amp.occupied], (1, 0),
    by simp [asymInit, Amp.occupied], ⟨0, by simp [dirVec]⟩⟩

/-- The runs of "lead iff expanded" from the asymmetric start: the shapes never change,
and from some round on the expanded particle, and only it, is the leader. -/
theorem own_core (e : Execution (amoebaSystem (Fin 2)) (ownProgram.toAlgorithm 2))
    (h0 : e.conf 0 = initialConfiguration (amoebaSystem (Fin 2)) (ownProgram.toAlgorithm 2)
      asymInit)
    (hfair : e.sched.Fair) :
    StaysConnected (fun t => occupiedNodes (fun i => (e.conf t i).1.1)) ∧
      Problems.Stationary (fun t i => (e.conf t i).1.1) ∧
      ExecutionGoal e ownProgram.leader := by
  have he : e.conf 0 = _ := h0
  -- the shapes never change
  have hsh : ∀ t (i : Fin 2), (e.conf t i).1.1 = asymInit i := by
    intro t
    induction t with
    | zero => intro i; rw [he]; rfl
    | succ t ih =>
      intro i
      rw [e.step_eq t]
      by_cases hi : i ∈ e.sched t
      · rw [step_active_position _ _ _ _ _ hi]
        exact ih i
      · rw [step_inactive _ _ _ _ _ hi]; exact ih i
  have hshf : ∀ t, (fun j : Fin 2 => (e.conf t j).1.1) = asymInit := fun t =>
    funext (hsh t)
  -- the state each particle settles in: the expanded particle `1` leads
  let target : Fin 2 → Fin 3 := fun i => if i = 0 then 2 else 1
  have hown : ∀ t (i : Fin 2), (∃ d, lookFrom (fun j : Fin 2 => (e.conf t j).1.1)
      (e.conf t i).1.1 (e.adv t i) d = .own) ↔ i = 1 := by
    intro t i
    rw [hshf t, hsh t i]
    rw [exists_own_iff (sh := asymInit) (e.adv t i) (asymInit_wf i)]
    fin_cases i <;> simp [asymInit]
  have hstate : ∀ t (i : Fin 2), ((e.conf t i).2 = 0 ∨ (e.conf t i).2 = target i) ∧
      (∀ t' < t, i ∈ e.sched t' → (e.conf t i).2 = target i) := by
    intro t
    induction t with
    | zero =>
      intro i; rw [he]
      exact ⟨Or.inl rfl, fun t' h => absurd h (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro i
      obtain ⟨hcur, hprev⟩ := ih i
      rw [e.step_eq t]
      by_cases hi : i ∈ e.sched t
      · rw [step_active _ _ _ _ _ hi]
        have hval : ((ownProgram.toAlgorithm 2).compute (e.conf t i).2
            ((amoebaSystem (Fin 2)).look (e.adv t) (fun j => (e.conf t j).1) i)).1 =
            target i := by
          show (if (e.conf t i).2 = 0 then
              (if ∃ d, lookFrom (fun j => (e.conf t j).1.1) (e.conf t i).1.1 (e.adv t i) d
                = .own then 1 else 2) else (e.conf t i).2) = target i
          rcases hcur with h0 | ht
          · rw [ite_eq_left h0]
            by_cases h1 : i = 1
            · rw [ite_eq_left ((hown t i).mpr h1)]; subst h1; rfl
            · rw [ite_eq_right (fun h => h1 ((hown t i).mp h))]
              have : i = 0 := by fin_cases i <;> simp_all
              subst this; rfl
          · rw [ht]
            fin_cases i <;> simp [target]
        rw [hval]
        exact ⟨Or.inr rfl, fun _ _ _ => rfl⟩
      · rw [step_inactive _ _ _ _ _ hi]
        refine ⟨hcur, fun t' ht' hact => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h | h
        · exact hprev t' h hact
        · subst h; exact absurd hact hi
  refine ⟨fun t => ?_, ?_, ?_⟩
  · show ConnectedShape (occupiedNodes fun i : Fin 2 => (e.conf t i).1.1)
    rw [hshf t]; exact asymInstance_connected
  · intro t i
    show (e.conf t i).1.1 = (e.conf 0 i).1.1
    rw [hsh t i, hsh 0 i]
  · obtain ⟨t₀, -, h₀⟩ := hfair 0 0
    obtain ⟨t₁, -, h₁⟩ := hfair 1 0
    refine ⟨t₀ + t₁ + 1, 1, fun t ht q => ?_⟩
    show (e.conf t q).2 = 1 ↔ q = 1
    have hq : (e.conf t q).2 = target q := by
      fin_cases q
      · exact (hstate t 0).2 t₀ (by omega) h₀
      · exact (hstate t 1).2 t₁ (by omega) h₁
    rw [hq]
    fin_cases q <;> simp [target]

/-- The program "lead iff expanded" solves the asymmetric start under every weak run. -/
theorem ownProgram_solves_asym :
    parts_stationary_chirality.readings.solves ownProgram asymInstance := by
  refine ⟨?_, ?_⟩
  · let e : Execution (amoebaSystem (Fin 2)) (ownProgram.toAlgorithm 2) :=
      execOf (ownProgram.toAlgorithm 2) (fun _ => Set.univ) (fun _ _ => ⟨0, false⟩)
        (initialConfiguration (amoebaSystem (Fin 2)) (ownProgram.toAlgorithm 2)
          (fun i => asymInstance.init i))
    have hfair : e.sched.Fair := fun _ t => ⟨t, le_rfl, trivial⟩
    refine ⟨e, rfl, ?_, axes_stationary_chirality.faultsConsistent, ?_⟩
    · exact (MatterAsync.holdsRun_iff e).mpr ⟨hfair, Execution.isFairTrace e hfair⟩
    · intro t i; rfl
  · intro e he
    have hfair : e.sched.Fair := ((MatterAsync.holdsRun_iff e).mp he.2.1).1
    obtain ⟨h1, h2, h3⟩ := own_core e he.1 hfair
    exact ⟨h1, h2, h3⟩

end MobilityMatters.Survey.LeaderElectionAmoebots.Proofs
