module

public import MobilityMatters.Formalization.Bound.LeaderElectionAmoebots.SequentialStationary
public import MobilityMatters.Theorems.SilbotLesc.Safety
public import MobilityMatters.Theorems.SilbotLesc.ExistsCore
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# `leader-election-amoebots / sequential-stationary`: leader election by erosion

Hub task #945. Source: [Briones2023Asynchronous] Algorithm 1 (p. 9), Lemmas 1 and 2 (pp. 11-12),
Theorem 3 (p. 14) and Corollary 4 (p. 15), the two-dimensional case. The model is the source
runtime `Assemble/Matter/SequentialStationaryRuntime.lean` (hub task #3734).

One uniform program with four memory values elects a unique leader, never revoked, from every
connected, hole-free, contracted start of `n` particles, under every fixed tuple of local frames
and every fair sequential activation sequence, within `n + 1` epochs.

## Status

| Source | Lean | Status |
|---|---|---|
| Thm 3 p. 14 / Cor. 4 p. 15 in 2D, time `O(n)`, fair sequential activations | `obligation_Briones2023Asynchronous_sequential_stationary_0` | PROVED |
| the same, explicit bound: `n + 1` epochs | `erosion_timeBound`, `erosion_solves` | PROVED |
| Algorithm 1 p. 9, without `nbrcand` and Rule 3 (2D, p. 15) | `erosion`, `act` | DEFINED |
| erosion Rules 1 and 2 p. 10 | `IsArc`, `isArc_iff_rules` | DEFINED, PROVED |
| Lemma 1 pp. 11-12 (erosion is safe), 2D | `good_remove` | PROVED |
| Lemma 2 pp. 12-13 (some candidate can erode), 2D | `exists_arc` | PROVED |
| Thm 3 / Cor. 4 in 2D, unfair adversary: a leader within `2n` activations | `erosion_unfair` | PROVED |
| Thm 3 p. 14 in 3D (FCC lattice) | — | NOT FORMALISED (the library has the 2D lattice only) |
| `O(n)` rounds of p. 4 against the unfair adversary | — | NOT STATED (the unfair theorem counts activations) |
| optimal moves of the variant | — | NOT STATED (coordinator ruling of 23 Dec 2026: no program of the runtime moves, so the row would be vacuous) |

## Deviation: fair and unfair adversaries

The scheduler of the row is fair; the adversary of the paper is unfair ("may activate any enabled
amoebot", p. 4), so the row alone is not the paper's theorem. The program changes no memory when
the guards of Setup, Erode and DeclareLeader all fail, and `erosion_unfair` treats the unfair
adversary: if every activation is of an enabled particle as long as there is one, a unique
leader is elected within `2n` activations. "Enabled" is `Enabled`: the activation changes the
memory. The one difference to the paper's guards: line 13 stays true for the elected leader,
which would write `leader := true` again; here the leader is disabled, as in the proof of Thm 3
("the algorithm terminates").

## The program

Memory `0` is `candidate = null`, `1` is `candidate = true`, `2` is `candidate = false` and `3` is
the leader (whose `candidate` stays true). The program reads its neighbours' memories and writes
only its own. A particle in state

* `0` goes to `1` (Setup);
* `1` with no neighbour in a state other than `2` goes to `3` (DeclareLeader);
* `1` with no neighbour in state `0`, and whose neighbours in states other than `2` lie on one
  arc of one to five consecutive ports, goes to `2` (Erode).

## The proof

`Cand` is the set of nodes of the particles not in state `2`, null candidates included, as in the
proof of Thm 3. It stays finite, nonempty and simply connected (`good_remove`). While it has two
nodes or more, one of them passes the erosion rule (`exists_arc`): this is `exists_good_node` of
hub task #1989, an Euler count in place of the paper's Gauss-Bonnet argument, plus the triangle and
the edge. After the first epoch no particle is null, each further epoch erodes at least one
candidate, and the last epoch makes the single remaining candidate the leader.

`exists_epochs` repeats `exists_matterEpochs` of `Assemble/Matter/StationaryDirectionRuntime.lean`,
the runtime of another variant, to keep the import closure small.
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Rows.SequentialStationaryRemaining

open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.SequentialStationaryRuntime (Algo View pview step run elect
  GoalBy TimeBound epochTime Solves Fair Start)
open MobilityMatters.Survey.LeaderElectionAmoebots.SilbotLesc (Good Final N1 vbT vb_adj_iff
  vb_N1_eq vb_shift_injective vb_toGlobal_surj sf_closed sf_holes_remove sf_singleton
  sf_adj_succ sf_dir_ne_zero sf_cn_dir exists_good_node)

/-! ## The erosion rule on patterns of directions -/

/-- The directions of `T` form one arc of one to five consecutive directions: exactly one
direction of `T` has its successor outside `T`. -/
def IsArc (T : Finset (ZMod 6)) : Prop := (T.filter (fun d => d + 1 ∉ T)).card = 1

instance : DecidablePred IsArc := fun T =>
  inferInstanceAs (Decidable ((T.filter (fun d => d + 1 ∉ T)).card = 1))

/-- `IsArc` is Rules 1 and 2 of [Briones2023Asynchronous] p. 10 in 2D: one to five candidate
neighbours whose positions induce a connected subgraph (no proper nonempty part `A` of them is
without an edge to the rest; neighbours are adjacent when their directions are consecutive). -/
theorem isArc_iff_rules : ∀ T : Finset (ZMod 6), IsArc T ↔ (1 ≤ T.card ∧ T.card ≤ 5) ∧
    ∀ A ∈ T.powerset, A.Nonempty → A ≠ T → ∃ a ∈ A, ∃ b ∈ T \ A, b = a + 1 ∨ a = b + 1 := by
  decide +kernel

/-- An arc is an interval of directions. -/
theorem isArc_form : ∀ T : Finset (ZMod 6), IsArc T →
    ∃ d : ZMod 6, ∃ k : Fin 5, ∀ e, e ∈ T ↔ (e - d).val ≤ k.val := by
  decide +kernel

/-- An arc never uses every direction: if `T` is an `IsArc`, some direction `e` is absent from `T`. -/
theorem isArc_missing : ∀ T : Finset (ZMod 6), IsArc T → ∃ e, e ∉ T := by decide +kernel

/-- The rule does not depend on the local frame. -/
theorem isArc_image_aux : ∀ (r : ZMod 6) (f : Bool) (T : Finset (ZMod 6)),
    IsArc (T.image (LocalOrientation.toGlobal ⟨r, f⟩)) ↔ IsArc T := by
  decide +kernel

/-- Reindexing the directions of `T` by the orientation `o` preserves `IsArc` in both directions:
`T.image o.toGlobal` is an arc exactly when `T` is. -/
theorem isArc_image (o : LocalOrientation) (T : Finset (ZMod 6)) :
    IsArc (T.image o.toGlobal) ↔ IsArc T := isArc_image_aux o.rot o.flip T

/-- Pairwise consecutive directions form an arc. -/
theorem isArc_of_pairwise : ∀ T : Finset (ZMod 6), T.Nonempty →
    (∀ d ∈ T, ∀ e ∈ T, d ≠ e → e = d + 1 ∨ e = d - 1) → IsArc T := by
  decide +kernel

/-- The three smallest centred patterns are arcs: a singleton `{d}`, a consecutive pair `{d, d + 1}`,
and a triple `{d - 1, d, d + 1}` centred at `d`. -/
theorem isArc_small : ∀ d : ZMod 6, IsArc {d} ∧ IsArc {d, d + 1} ∧ IsArc {d - 1, d, d + 1} := by
  decide +kernel

/-! ## Lemmas 1 and 2 of the source in 2D -/

/-- Membership in `vbT C p`: a direction `e` occurs exactly when the neighbour node `p + dirVec e`
of `p` lies in `C`. -/
theorem mem_vbT {C : Set Node} {p : Node} {e : ZMod 6} : e ∈ vbT C p ↔ p + dirVec e ∈ C := by
  simp [vbT]

/-- `y` is a node of `S` that `r` reaches inside `S`. -/
def ReachIn (S : Set Node) (r y : Node) : Prop :=
  ∃ (hr : r ∈ S) (hy : y ∈ S), (lattice.induce S).Reachable ⟨r, hr⟩ ⟨y, hy⟩

/-- Extending a path inside `S`: if `r` reaches `x` inside `S` (`h`), `y` lies in `S` (`hy`), and `x`
is lattice-adjacent to `y` (`hxy`), then `r` reaches `y` inside `S`. -/
theorem ReachIn.step {S : Set Node} {r x y : Node} (h : ReachIn S r x) (hy : y ∈ S)
    (hxy : lattice.Adj x y) : ReachIn S r y := by
  obtain ⟨hr, hx, h⟩ := h
  exact ⟨hr, hy, h.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hxy))⟩

/-- Removing `p` keeps a connected set connected when some node of the rest reaches every other
neighbour of `p` without `p`. -/
theorem conn_remove {S : Set Node} (hS : ConnectedShape S) {p r : Node} (hr : r ∈ S \ {p})
    (hN : ∀ y ∈ S \ {p}, lattice.Adj p y → ReachIn (S \ {p}) r y) :
    ConnectedShape (S \ {p}) := by
  have hK : S ⊆ {y | y = p ∨ ReachIn (S \ {p}) r y} := by
    apply sf_closed hS hr.1
    · exact Or.inr ⟨hr, hr, SimpleGraph.Reachable.refl _⟩
    · intro x y _ hy hxK hxy
      by_cases hyp : y = p
      · exact Or.inl hyp
      · right
        rcases hxK with rfl | hx
        · exact hN y ⟨hy, hyp⟩ hxy
        · exact hx.step ⟨hy, hyp⟩ hxy
  have hreach : ∀ z : ↥(S \ {p}), (lattice.induce (S \ {p})).Reachable ⟨r, hr⟩ z := by
    rintro ⟨z, hz⟩
    rcases hK hz.1 with h | ⟨_, _, h⟩
    · exact absurd h hz.2
    · exact h
  show (lattice.induce (S \ {p})).Connected
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨r, hr⟩, hreach⟩

/-- **Lemma 1** of [Briones2023Asynchronous] (pp. 11-12) in 2D: eroding a candidate that passes
the rule keeps the candidates connected and hole-free. -/
theorem good_remove {C : Set Node} (hC : Good C) {p : Node} (hT : IsArc (vbT C p)) :
    Good (C \ {p}) := by
  obtain ⟨d, k, hk⟩ := isArc_form _ hT
  obtain ⟨o, ho⟩ := isArc_missing _ hT
  have hmem : ∀ e ∈ vbT C p, p + dirVec e ∈ C \ {p} := by
    intro e he
    refine ⟨mem_vbT.1 he, fun h => sf_dir_ne_zero e ?_⟩
    have h' : p + dirVec e = p := h
    simpa using h'
  have hd : d ∈ vbT C p := (hk d).2 (by simp)
  have harc : ∀ i : ℕ, i ≤ k.val → ReachIn (C \ {p}) (p + dirVec d) (p + dirVec (d + (i : ZMod 6))) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero]
      exact ⟨hmem d hd, hmem d hd, SimpleGraph.Reachable.refl _⟩
    | succ i ih =>
      intro hi
      have hin : d + ((i + 1 : ℕ) : ZMod 6) ∈ vbT C p := by
        rw [hk, add_sub_cancel_left, ZMod.val_natCast_of_lt (by have := k.isLt; omega)]
        exact hi
      refine (ih (by omega)).step (hmem _ hin) ?_
      have := sf_adj_succ p (d + (i : ZMod 6))
      rwa [show d + ((i + 1 : ℕ) : ZMod 6) = d + (i : ZMod 6) + 1 by push_cast; ring]
  refine ⟨hC.1.subset Set.sdiff_subset, ⟨_, hmem d hd⟩, ?_, ?_⟩
  · refine conn_remove hC.2.2.1 (hmem d hd) fun y hy hpy => ?_
    obtain ⟨e, rfl⟩ := (vb_adj_iff _ _).1 hpy
    have he := (hk e).1 (mem_vbT.2 hy.1)
    have := harc _ he
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  · exact sf_holes_remove hC.2.2.2 ((vb_adj_iff _ _).2 ⟨o, rfl⟩) fun h => ho (mem_vbT.2 h)

/-- If the neighbour set `N1 C p` is exactly the image of `S` under `e ↦ p + dirVec e`, then the
directions of those neighbours in `vbT C p` are exactly `S`. -/
theorem vbT_of_N1 {C : Set Node} {p : Node} {S : Finset (ZMod 6)}
    (h : N1 C p = (fun e => p + dirVec e) '' (S : Set (ZMod 6))) : vbT C p = S := by
  rw [vb_N1_eq] at h
  exact Finset.coe_injective ((vb_shift_injective p).image_injective h)

/-- **Lemma 2** of [Briones2023Asynchronous] (pp. 12-13) in 2D: of two or more connected and
hole-free candidates, one passes the rule. -/
theorem exists_arc {C : Set Node} (hC : Good C) (h2 : ¬ ∃ x, C = {x}) :
    ∃ p ∈ C, IsArc (vbT C p) := by
  by_cases hF : Final C
  · obtain ⟨p, hp⟩ := hC.2.1
    refine ⟨p, hp, isArc_of_pairwise _ ?_ ?_⟩
    · by_contra hne
      refine h2 ⟨p, sf_singleton hC.2.2.1 hp fun y hy hpy => hne ?_⟩
      obtain ⟨e, rfl⟩ := (vb_adj_iff _ _).1 hpy
      exact ⟨e, mem_vbT.2 hy⟩
    · intro d hd e he hde
      have hadj := hF.2 _ (mem_vbT.1 hd) _ (mem_vbT.1 he)
        fun h => hde (vb_shift_injective p h)
      obtain ⟨l, hl⟩ := (vb_adj_iff _ _).1 hadj
      rw [add_assoc] at hl
      exact sf_cn_dir d e ⟨l, add_left_cancel hl⟩
  · obtain ⟨p, hp, ⟨d, h | h⟩ | ⟨d, h, -⟩⟩ := exists_good_node hC hF
    · refine ⟨p, hp, ?_⟩
      rw [vbT_of_N1 (S := {d}) (by rw [h, Finset.coe_singleton, Set.image_singleton])]
      exact (isArc_small d).1
    · refine ⟨p, hp, ?_⟩
      rw [vbT_of_N1 (S := {d, d + 1}) (by
        rw [h, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton])]
      exact (isArc_small d).2.1
    · refine ⟨p, hp, ?_⟩
      rw [vbT_of_N1 (S := {d - 1, d, d + 1}) (by
        rw [h, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
          Set.image_insert_eq, Set.image_singleton])]
      exact (isArc_small d).2.2

/-! ## The program -/

/-- The memory of the neighbour behind the head port `d`, if there is one. -/
def nbr (v : View 4) (d : ZMod 6) : Option (Fin 4) :=
  (v (false, d)).bind fun c =>
    match c.1 with
    | .particle _ _ q => some q
    | _ => none

/-- The ports to neighbours that are not eroded (null candidates included). -/
def candDirs (v : View 4) : Finset (ZMod 6) :=
  Finset.univ.filter fun d => nbr v d ≠ none ∧ nbr v d ≠ some 2

/-- The new memory of an activated particle: Setup, DeclareLeader, Erode, or no change. -/
def act (q : Fin 4) (v : View 4) : Fin 4 :=
  if q = 0 then 1
  else if q = 1 then
    if candDirs v = ∅ then 3
    else if (∀ d, nbr v d ≠ some 0) ∧ IsArc (candDirs v) then 2
    else q
  else q

/-- **Leader election by erosion**: Algorithm 1 of [Briones2023Asynchronous] (p. 9) in 2D. -/
def erosion : Algo where
  k := 4
  init := 0
  compute q v := (act q v, fun _ => none)
  leader q := decide (q = 3)

/-! ## The global reading of an activation -/

section Global

variable {n : ℕ}

/-- The nodes of the particles that are not eroded. -/
def Cand (pos : Fin n → Node) (m : Fin n → Fin 4) : Set Node := {x | ∃ i, pos i = x ∧ m i ≠ 2}

/-- With injective positions `pos`, the node `pos i` is a candidate exactly when particle `i` is
not eroded, i.e. when `m i ≠ 2`. -/
theorem mem_cand {pos : Fin n → Node} (hpos : Function.Injective pos) {m : Fin n → Fin 4}
    {i : Fin n} : pos i ∈ Cand pos m ↔ m i ≠ 2 := by
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [← hpos hj]
  · exact fun h => ⟨i, rfl, h⟩

/-- The three actions of the program in global terms: `m` is the memory before the activation of
`i` and `a` its new value. -/
inductive Act (pos : Fin n → Node) (m : Fin n → Fin 4) (i : Fin n) : Fin 4 → Prop
  | setup : m i = 0 → Act pos m i 1
  | declare : m i = 1 → vbT (Cand pos m) (pos i) = ∅ → Act pos m i 3
  | erode : m i = 1 → (∀ j, lattice.Adj (pos i) (pos j) → m j ≠ 0) →
      IsArc (vbT (Cand pos m) (pos i)) → Act pos m i 2

/-- The invariant: good candidates, and a leader is the only candidate. -/
def Inv (pos : Fin n → Node) (m : Fin n → Fin 4) : Prop :=
  Good (Cand pos m) ∧ ∀ i, m i = 3 → Cand pos m = {pos i}

/-- Updating particle `i` from a non-eroded value (`hi : m i ≠ 2`) to another non-eroded value
(`ha : a ≠ 2`) leaves the candidate set `Cand pos m` unchanged. -/
theorem cand_update_ne {pos : Fin n → Node} {m : Fin n → Fin 4} {i : Fin n} {a : Fin 4}
    (hi : m i ≠ 2) (ha : a ≠ 2) : Cand pos (Function.update m i a) = Cand pos m := by
  ext x
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases hji : j = i
    · exact ⟨j, hj, by rwa [hji]⟩
    · exact ⟨j, hj, by rwa [Function.update_of_ne hji] at h⟩
  · rintro ⟨j, hj, h⟩
    by_cases hji : j = i
    · exact ⟨j, hj, by rwa [hji, Function.update_self]⟩
    · exact ⟨j, hj, by rwa [Function.update_of_ne hji]⟩

/-- Updating particle `i` to the eroded value `2` removes exactly its node `pos i` from the
candidate set, with injective positions `pos` ensuring no other particle occupies `pos i`. -/
theorem cand_update_two {pos : Fin n → Node} (hpos : Function.Injective pos) {m : Fin n → Fin 4}
    {i : Fin n} : Cand pos (Function.update m i 2) = Cand pos m \ {pos i} := by
  ext x
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases hji : j = i
    · rw [hji, Function.update_self] at h
      exact absurd rfl h
    · rw [Function.update_of_ne hji] at h
      exact ⟨⟨j, hj, h⟩, fun hx => hji (hpos (hj.trans hx))⟩
  · rintro ⟨⟨j, hj, h⟩, hx⟩
    have hji : j ≠ i := fun e => hx (by rw [← hj, e]; rfl)
    exact ⟨j, hj, by rwa [Function.update_of_ne hji]⟩

/-- Every action keeps the invariant. -/
theorem inv_update {pos : Fin n → Node} (hpos : Function.Injective pos) {m : Fin n → Fin 4}
    {i : Fin n} {a : Fin 4} (h : Inv pos m) (ha : Act pos m i a) :
    Inv pos (Function.update m i a) := by
  cases ha with
  | setup h0 =>
    have hC := cand_update_ne (pos := pos) (m := m) (i := i) (a := 1) (by rw [h0]; decide) (by decide)
    refine ⟨by rw [hC]; exact h.1, fun j hj => ?_⟩
    rw [hC]
    by_cases hji : j = i
    · rw [hji, Function.update_self] at hj
      exact absurd hj (by decide)
    · rw [Function.update_of_ne hji] at hj
      exact h.2 j hj
  | declare h1 hT =>
    have hC := cand_update_ne (pos := pos) (m := m) (i := i) (a := 3) (by rw [h1]; decide) (by decide)
    refine ⟨by rw [hC]; exact h.1, fun j hj => ?_⟩
    rw [hC]
    by_cases hji : j = i
    · rw [hji]
      refine sf_singleton h.1.2.2.1 ((mem_cand hpos).2 (by rw [h1]; decide)) fun y hy hpy => ?_
      obtain ⟨e, rfl⟩ := (vb_adj_iff _ _).1 hpy
      have he : e ∈ vbT (Cand pos m) (pos i) := mem_vbT.2 hy
      rw [hT] at he
      exact absurd he (Finset.notMem_empty e)
    · rw [Function.update_of_ne hji] at hj
      exact h.2 j hj
  | erode h1 _ hT =>
    have hC := cand_update_two hpos (m := m) (i := i)
    refine ⟨by rw [hC]; exact good_remove h.1 hT, fun j hj => ?_⟩
    by_cases hji : j = i
    · rw [hji, Function.update_self] at hj
      exact absurd hj (by decide)
    · rw [Function.update_of_ne hji] at hj
      have hi : pos i ∈ Cand pos m := (mem_cand hpos).2 (by rw [h1]; decide)
      rw [h.2 j hj] at hi
      exact absurd (hpos hi).symm hji

/-- Some particle can act while there is no leader. -/
theorem exists_act {pos : Fin n → Node} {m : Fin n → Fin 4}
    (h : Inv pos m) (h3 : ∀ i, m i ≠ 3) : ∃ i a, Act pos m i a := by
  by_cases h0 : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := h0
    exact ⟨i, 1, .setup hi⟩
  have hone : ∀ i, m i ≠ 2 → m i = 1 := by
    intro i hi
    have a0 : m i ≠ 0 := fun e => h0 ⟨i, e⟩
    have a3 := h3 i
    generalize m i = q at *
    revert q
    decide
  by_cases h1 : ∃ x, Cand pos m = {x}
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨i, hi, hi2⟩ : x ∈ Cand pos m := by rw [hx]; rfl
    refine ⟨i, 3, .declare (hone i hi2) ?_⟩
    rw [hx, hi]
    refine Finset.eq_empty_of_forall_notMem fun e he => sf_dir_ne_zero e ?_
    have h' : x + dirVec e = x := mem_vbT.1 he
    simpa using h'
  · obtain ⟨p, ⟨i, rfl, hi2⟩, hT⟩ := exists_arc h.1 h1
    exact ⟨i, 2, .erode (hone i hi2) (fun j _ hj => h0 ⟨j, hj⟩) hT⟩

end Global

/-! ## The program performs these actions -/

/-- A contracted amoebot (`a.tail = none`) occupies exactly its head node: `a.occupied = {a.head}`. -/
theorem occupied_contracted {a : Amp} (h : a.tail = none) : a.occupied = {a.head} := by
  simp [Amp.occupied, h]

section Bridge

variable {n : ℕ} {frame : Fin n → LocalOrientation} {c : ObjectView.Config (Fin n) (Fin 4)}

/-- The target of particle `i`'s port `(false, d)` in its frame `frame i` is the node one step
from its head in the global direction `(frame i).toGlobal d`. -/
theorem target_head (i : Fin n) (d : ZMod 6) :
    target (c.body i) (frame i) (false, d) =
      some ((c.body i).head + dirVec ((frame i).toGlobal d)) := by
  simp [target, origin]

/-- If particle `j`'s head lies in direction `d` from particle `i`'s head in `i`'s frame, then
`i`'s view `pview frame c i` reports memory `c.mem j` at port `d`, provided the bodies are
exclusive (`hex`) and every particle is contracted (`hct`). -/
theorem nbr_some (hex : Exclusive c.body) (hct : ∀ i, (c.body i).tail = none) {i j : Fin n}
    {d : ZMod 6} (h : (c.body j).head = (c.body i).head + dirVec ((frame i).toGlobal d)) :
    nbr (pview frame c i) d = some (c.mem j) := by
  have hv := ObjectView.view_reads_memory (O := ∅) hex (j := j) (target_head (frame := frame) i d)
    (by rw [occupied_contracted (hct j), h]; exact Finset.mem_singleton_self _)
  simp only [nbr, pview, hv, Option.map_some, Option.bind_some]

theorem nbr_none (hct : ∀ i, (c.body i).tail = none) {i : Fin n} {d : ZMod 6}
    (h : ∀ j, (c.body j).head ≠ (c.body i).head + dirVec ((frame i).toGlobal d)) :
    nbr (pview frame c i) d = none := by
  have hv : ObjectView.view ∅ frame c i (false, d) = some .empty := by
    unfold ObjectView.view
    rw [target_head, Option.map_some, ObjectView.cellAt_empty i _ (Set.notMem_empty _)]
    intro j hj
    rw [occupied_contracted (hct j), Finset.mem_singleton] at hj
    exact h j hj.symm
  simp only [nbr, pview, hv, Option.map_some, Option.bind_some]

/-- The candidate ports are the candidate directions, in the particle's frame. -/
theorem candDirs_image (hex : Exclusive c.body) (hct : ∀ i, (c.body i).tail = none) (i : Fin n) :
    (candDirs (pview frame c i)).image (frame i).toGlobal =
      vbT (Cand (fun j => (c.body j).head) c.mem) (c.body i).head := by
  have key : ∀ d, d ∈ candDirs (pview frame c i) ↔
      (frame i).toGlobal d ∈ vbT (Cand (fun j => (c.body j).head) c.mem) (c.body i).head := by
    intro d
    rw [mem_vbT]
    simp only [candDirs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hn
      apply h1
      apply nbr_none hct
      intro j hj
      rw [nbr_some hex hct hj] at h2
      exact hn ⟨j, hj, fun e => h2 (by rw [e])⟩
    · rintro ⟨j, hj, h⟩
      rw [nbr_some hex hct hj]
      exact ⟨by simp, fun e => h (Option.some.inj e)⟩
  ext e
  rw [Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact (key d).1 hd
  · intro he
    obtain ⟨d, rfl⟩ := vb_toGlobal_surj (frame i) e
    exact ⟨d, (key d).2 he, rfl⟩

/-- A null neighbour is seen, and only then. -/
theorem no_null_iff (hex : Exclusive c.body) (hct : ∀ i, (c.body i).tail = none) (i : Fin n) :
    (∀ d, nbr (pview frame c i) d ≠ some 0) ↔
      ∀ j, lattice.Adj (c.body i).head (c.body j).head → c.mem j ≠ 0 := by
  constructor
  · intro h j hj h0
    obtain ⟨e, he⟩ := (vb_adj_iff _ _).1 hj
    obtain ⟨d, rfl⟩ := vb_toGlobal_surj (frame i) e
    exact h d (by rw [nbr_some hex hct he, h0])
  · intro h d hd
    by_cases hj : ∃ j, (c.body j).head = (c.body i).head + dirVec ((frame i).toGlobal d)
    · obtain ⟨j, hj⟩ := hj
      rw [nbr_some hex hct hj] at hd
      exact h j ((vb_adj_iff _ _).2 ⟨_, hj⟩) (Option.some.inj hd)
    · rw [nbr_none hct fun j hj' => hj ⟨j, hj'⟩] at hd
      cases hd

/-- An activation is idle or one of the three actions. -/
theorem act_cases (hex : Exclusive c.body) (hct : ∀ i, (c.body i).tail = none) (i : Fin n) :
    act (c.mem i) (pview frame c i) = c.mem i ∨
      Act (fun j => (c.body j).head) c.mem i (act (c.mem i) (pview frame c i)) := by
  have hT := candDirs_image (frame := frame) hex hct i
  unfold act
  split_ifs with h0 h1 h2 h3
  · exact Or.inr (.setup h0)
  · refine Or.inr (.declare h1 ?_)
    rw [← hT, h2, Finset.image_empty]
  · refine Or.inr (.erode h1 ((no_null_iff hex hct i).1 h3.1) ?_)
    show IsArc (vbT (Cand (fun j => (c.body j).head) c.mem) (c.body i).head)
    rw [← hT]
    exact (isArc_image _ _).2 h3.2
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- The program performs every action that is possible. -/
theorem act_eq (hex : Exclusive c.body) (hct : ∀ i, (c.body i).tail = none) {i : Fin n}
    {a : Fin 4} (h : Act (fun j => (c.body j).head) c.mem i a) :
    act (c.mem i) (pview frame c i) = a := by
  have hT := candDirs_image (frame := frame) hex hct i
  cases h with
  | setup h0 => simp [act, h0]
  | declare h1 h2 =>
    change vbT (Cand (fun j => (c.body j).head) c.mem) (c.body i).head = ∅ at h2
    rw [h2, Finset.image_eq_empty] at hT
    simp [act, h1, hT]
  | erode h1 h2 h3 =>
    change IsArc (vbT (Cand (fun j => (c.body j).head) c.mem) (c.body i).head) at h3
    rw [← hT, isArc_image] at h3
    have hne : candDirs (pview frame c i) ≠ ∅ := by
      intro h
      rw [h] at h3
      exact absurd h3 (by decide)
    have hn := (no_null_iff (frame := frame) hex hct i).2 h2
    unfold act
    rw [ite_eq_right (by rw [h1]; decide), ite_eq_left h1, ite_eq_right hne, ite_eq_left ⟨hn, h3⟩]

end Bridge

/-! ## Runs -/

section Runs

variable {w : MatterInstance} {frame : Fin w.n → LocalOrientation} {actor : ℕ → Fin w.n}

/-- The node of a particle. -/
def posOf (w : MatterInstance) (i : Fin w.n) : Node := (w.init i).head

/-- The memories of a run of the program. -/
noncomputable def memOf (w : MatterInstance) (frame : Fin w.n → LocalOrientation)
    (actor : ℕ → Fin w.n) (t : ℕ) : Fin w.n → Fin 4 := (run erosion w frame actor t).mem

theorem posOf_injective (hw : Start w) : Function.Injective (posOf w) := by
  intro i j hij
  by_contra hne
  refine Finset.disjoint_left.mp (hw.valid.2 i j hne) (?_ : posOf w i ∈ _) ?_
  · rw [occupied_contracted (hw.contracted i)]
    exact Finset.mem_singleton_self _
  · rw [occupied_contracted (hw.contracted j), hij]
    exact Finset.mem_singleton_self _

/-- One step of the program changes the actor's memory only. -/
theorem memOf_succ (t : ℕ) : memOf w frame actor (t + 1) =
    Function.update (memOf w frame actor t) (actor t)
      (act (memOf w frame actor t (actor t)) (pview frame (run erosion w frame actor t) (actor t))) := by
  funext j
  by_cases hj : j = actor t
  · subst hj
    rw [Function.update_self]
    exact ObjectView.writeMem_self _ _ _ _ _ _
  · rw [Function.update_of_ne hj]
    exact ObjectView.writeMem_unseen hj fun s hs => by simp [erosion] at hs

theorem run_heads (t : ℕ) :
    (fun j => ((run erosion w frame actor t).body j).head) = posOf w := by
  rw [SequentialStationaryRuntime.run_body]
  rfl

/-- A step is idle or one of the three actions. -/
theorem step_cases (hw : Start w) (t : ℕ) :
    memOf w frame actor (t + 1) = memOf w frame actor t ∨
      ∃ a, Act (posOf w) (memOf w frame actor t) (actor t) a ∧
        memOf w frame actor (t + 1) = Function.update (memOf w frame actor t) (actor t) a := by
  have hb := SequentialStationaryRuntime.run_body erosion w frame actor t
  have h := act_cases (frame := frame) (c := run erosion w frame actor t)
    (by rw [hb]; exact hw.valid.2) (by rw [hb]; exact hw.contracted) (actor t)
  rw [run_heads] at h
  rw [memOf_succ]
  rcases h with h | h
  · left
    change act (memOf w frame actor t (actor t)) _ = memOf w frame actor t (actor t) at h
    rw [h, Function.update_eq_self]
  · exact Or.inr ⟨_, h, rfl⟩

/-- An activated particle performs its possible action. -/
theorem step_act (hw : Start w) {t : ℕ} {a : Fin 4}
    (h : Act (posOf w) (memOf w frame actor t) (actor t) a) :
    memOf w frame actor (t + 1) = Function.update (memOf w frame actor t) (actor t) a := by
  have hb := SequentialStationaryRuntime.run_body erosion w frame actor t
  rw [← run_heads (frame := frame) (actor := actor) t] at h
  have := act_eq (frame := frame) (c := run erosion w frame actor t)
    (by rw [hb]; exact hw.valid.2) (by rw [hb]; exact hw.contracted) h
  rw [memOf_succ]
  change act (memOf w frame actor t (actor t)) _ = a at this
  rw [this]

theorem inv_start (hw : Start w) : Inv (posOf w) (memOf w frame actor 0) := by
  have h0 : ∀ i, memOf w frame actor 0 i = 0 := fun _ => rfl
  have hC : Cand (posOf w) (memOf w frame actor 0) = w.occupied := by
    ext x
    constructor
    · rintro ⟨i, rfl, -⟩
      refine ⟨i, ?_⟩
      rw [occupied_contracted (hw.contracted i)]
      exact Finset.mem_singleton_self _
    · rintro ⟨i, hi⟩
      rw [occupied_contracted (hw.contracted i), Finset.mem_singleton] at hi
      exact ⟨i, hi.symm, by rw [h0]; decide⟩
  refine ⟨⟨?_, ?_, ?_⟩, fun i hi => absurd ((h0 i).symm.trans hi) (by decide)⟩
  · refine (Set.finite_range (posOf w)).subset ?_
    rintro x ⟨i, rfl, -⟩
    exact ⟨i, rfl⟩
  · exact ⟨posOf w ⟨0, hw.pos⟩, ⟨0, hw.pos⟩, rfl, by rw [h0]; decide⟩
  · rw [hC]
    exact hw.shape

theorem inv_run (hw : Start w) : ∀ t, Inv (posOf w) (memOf w frame actor t)
  | 0 => inv_start hw
  | t + 1 => by
    rcases step_cases (frame := frame) (actor := actor) hw t with h | ⟨a, ha, h⟩
    · rw [h]
      exact inv_run hw t
    · rw [h]
      exact inv_update (posOf_injective hw) (inv_run hw t) ha

/-- A memory property that every action keeps is kept for ever. -/
theorem persist (hw : Start w) {P : Fin 4 → Prop} (i : Fin w.n)
    (hP : ∀ (m : Fin w.n → Fin 4) (a : Fin 4), Act (posOf w) m i a → P (m i) → P a)
    {s t : ℕ} (hst : s ≤ t) (h : P (memOf w frame actor s i)) : P (memOf w frame actor t i) := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    rcases step_cases (frame := frame) (actor := actor) hw t with h | ⟨a, ha, h⟩
    · rwa [h]
    · rw [h]
      by_cases hi : i = actor t
      · subst hi
        rw [Function.update_self]
        exact hP _ a ha ih
      · rwa [Function.update_of_ne hi]

theorem nonnull_persist (hw : Start w) {i : Fin w.n} {s t : ℕ} (hst : s ≤ t)
    (h : memOf w frame actor s i ≠ 0) : memOf w frame actor t i ≠ 0 :=
  persist hw (P := fun q => q ≠ 0) i (fun m a ha _ => by cases ha <;> decide) hst h

theorem eroded_persist (hw : Start w) {i : Fin w.n} {s t : ℕ} (hst : s ≤ t)
    (h : memOf w frame actor s i = 2) : memOf w frame actor t i = 2 :=
  persist hw (P := fun q => q = 2) i (fun m a ha h => by
    cases ha with
    | setup h0 => rw [h0] at h; exact absurd h (by decide)
    | declare h1 _ => rw [h1] at h; exact absurd h (by decide)
    | erode _ _ _ => rfl) hst h

theorem leader_persist (hw : Start w) {i : Fin w.n} {s t : ℕ} (hst : s ≤ t)
    (h : memOf w frame actor s i = 3) : memOf w frame actor t i = 3 :=
  persist hw (P := fun q => q = 3) i (fun m a ha h => by
    cases ha with
    | setup h0 => rw [h0] at h; exact absurd h (by decide)
    | declare _ _ => rfl
    | erode h1 _ _ => rw [h1] at h; exact absurd h (by decide)) hst h

/-- The candidates only shrink. -/
theorem cand_anti (hw : Start w) {s t : ℕ} (hst : s ≤ t) :
    Cand (posOf w) (memOf w frame actor t) ⊆ Cand (posOf w) (memOf w frame actor s) := by
  rintro x ⟨i, hi, h⟩
  exact ⟨i, hi, fun h2 => h (eroded_persist hw hst h2)⟩

/-- A leader at time `T` is the unique leader, for ever, and no other particle ever leads. -/
theorem goalBy_of_leader (hw : Start w) {T : ℕ} {a : Fin w.n}
    (ha : memOf w frame actor T a = 3) : GoalBy (elect erosion w frame actor) T := by
  have hlead : ∀ t q, (elect erosion w frame actor).leader t q ↔ memOf w frame actor t q = 3 := by
    intro t q
    show decide (memOf w frame actor t q = 3) = true ↔ _
    exact decide_eq_true_iff
  refine ⟨a, fun t ht => (hlead t a).2 (leader_persist hw ht ha), fun t q hq => ?_⟩
  have h1 := leader_persist hw (le_max_left t T) ((hlead t q).1 hq)
  have h2 := leader_persist hw (le_max_right t T) ha
  have hI := (inv_run (frame := frame) (actor := actor) hw (max t T)).2
  exact posOf_injective hw (Set.singleton_injective ((hI q h1).symm.trans (hI a h2)))

/-! ## Epochs -/

/-- After one epoch no particle is null (Setup). -/
theorem epoch_setup (hw : Start w) {s u : ℕ}
    (h : MatterEpoch (ObjectView.Model.actorSchedule actor) s u) (i : Fin w.n) :
    memOf w frame actor u i ≠ 0 := by
  obtain ⟨r, -, hru, hr⟩ := h.2 i
  have hi : i = actor r := hr
  refine nonnull_persist hw (show r + 1 ≤ u from hru) ?_
  by_cases h0 : memOf w frame actor r i = 0
  · subst hi
    rw [step_act hw (.setup h0), Function.update_self]
    decide
  · exact nonnull_persist hw (Nat.le_succ r) h0

theorem eq_one {q : Fin 4} (h0 : q ≠ 0) (h2 : q ≠ 2) (h3 : q ≠ 3) : q = 1 := by
  revert q
  decide

/-- Without null candidates, an epoch erodes a candidate, if there are two or more. -/
theorem epoch_erode (hw : Start w) {s u : ℕ} (h0 : ∀ i, memOf w frame actor s i ≠ 0)
    (h : MatterEpoch (ObjectView.Model.actorSchedule actor) s u) :
    (Cand (posOf w) (memOf w frame actor u)).ncard ≤
      max 1 ((Cand (posOf w) (memOf w frame actor s)).ncard - 1) := by
  have hpos := posOf_injective hw
  have hG := inv_run (frame := frame) (actor := actor) hw
  by_cases h1 : ∃ x, Cand (posOf w) (memOf w frame actor s) = {x}
  · obtain ⟨x, hx⟩ := h1
    refine le_max_of_le_left ?_
    have := Set.ncard_le_ncard (cand_anti hw h.1) (hG s).1.1
    rwa [hx, Set.ncard_singleton] at this
  · obtain ⟨p, ⟨i, rfl, hi2⟩, hT⟩ := exists_arc (hG s).1 h1
    obtain ⟨r, hsr, hru, hr⟩ := h.2 i
    have hi : i = actor r := hr
    have hlt : Cand (posOf w) (memOf w frame actor u) ⊂ Cand (posOf w) (memOf w frame actor s) := by
      by_cases hrs : Cand (posOf w) (memOf w frame actor r) = Cand (posOf w) (memOf w frame actor s)
      · have hne : posOf w i ∉ Cand (posOf w) (memOf w frame actor (r + 1)) := by
          have hir : memOf w frame actor r i ≠ 2 := by
            rw [← mem_cand hpos, hrs, mem_cand hpos]
            exact hi2
          have hir3 : memOf w frame actor r i ≠ 3 := fun h3 =>
            h1 ⟨_, hrs.symm.trans ((hG r).2 i h3)⟩
          have hir1 := eq_one (nonnull_persist hw hsr (h0 i)) hir hir3
          rw [← hrs] at hT
          subst hi
          rw [step_act hw (.erode hir1 (fun j _ => nonnull_persist hw hsr (h0 j)) hT),
            cand_update_two hpos]
          exact fun hx => hx.2 rfl
        exact Set.ssubset_iff_subset_ne.2 ⟨cand_anti hw h.1, fun e =>
          hne (cand_anti hw (show r + 1 ≤ u from hru) (by rw [e]; exact (mem_cand hpos).2 hi2))⟩
      · exact (cand_anti hw hru.le).trans_ssubset
          (Set.ssubset_iff_subset_ne.2 ⟨cand_anti hw hsr, hrs⟩)
    have := Set.ncard_lt_ncard hlt (hG s).1.1
    exact le_max_of_le_right (by omega)

/-- Without null candidates, an epoch makes a single candidate the leader. -/
theorem epoch_declare (hw : Start w) {s u : ℕ} (h0 : ∀ i, memOf w frame actor s i ≠ 0)
    (hc : (Cand (posOf w) (memOf w frame actor s)).ncard ≤ 1)
    (h : MatterEpoch (ObjectView.Model.actorSchedule actor) s u) :
    ∃ a, memOf w frame actor u a = 3 := by
  have hG := inv_run (frame := frame) (actor := actor) hw
  obtain ⟨x, hx⟩ := (hG s).1.2.1
  have hxs := (Set.ncard_le_one (hG s).1.1).1 hc
  have hone : ∀ t ≥ s, Cand (posOf w) (memOf w frame actor t) = {x} := by
    intro t ht
    obtain ⟨y, hy⟩ := (hG t).1.2.1
    have hsub : ∀ z ∈ Cand (posOf w) (memOf w frame actor t), z = x :=
      fun z hz => hxs z (cand_anti hw ht hz) x hx
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 (hsub y hy ▸ hy))
  obtain ⟨a, rfl, -⟩ := hx
  obtain ⟨r, hsr, hru, hr⟩ := h.2 a
  have ha : a = actor r := hr
  refine ⟨a, leader_persist hw (show r + 1 ≤ u from hru) ?_⟩
  by_cases h3 : memOf w frame actor r a = 3
  · exact leader_persist hw (Nat.le_succ r) h3
  · have h2 : memOf w frame actor r a ≠ 2 := by
      rw [← mem_cand (posOf_injective hw), hone r hsr]
      rfl
    have h1 := eq_one (nonnull_persist hw hsr (h0 a)) h2 h3
    have hT : vbT (Cand (posOf w) (memOf w frame actor r)) (posOf w a) = ∅ := by
      rw [hone r hsr]
      refine Finset.eq_empty_of_forall_notMem fun e he => sf_dir_ne_zero e ?_
      have h' : posOf w a + dirVec e = posOf w a := mem_vbT.1 he
      simpa using h'
    subst ha
    rw [step_act hw (.declare h1 hT), Function.update_self]

theorem epochs_le {n : ℕ} {σ : RoundSchedule (Fin n)} :
    ∀ {m s T : ℕ}, MatterEpochs σ m s T → s ≤ T
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, hu, h⟩ => hu.1.trans (epochs_le h)

/-- `m + 1` epochs after the last Setup, `m + 1` candidates have become one leader. -/
theorem epochs_leader (hw : Start w) (m : ℕ) : ∀ {s T : ℕ},
    (∀ i, memOf w frame actor s i ≠ 0) →
    (Cand (posOf w) (memOf w frame actor s)).ncard ≤ m + 1 →
    MatterEpochs (ObjectView.Model.actorSchedule actor) (m + 1) s T →
    ∃ a, memOf w frame actor T a = 3 := by
  induction m with
  | zero =>
    rintro s T h0 hc ⟨u, hu, hT⟩
    obtain ⟨a, ha⟩ := epoch_declare hw h0 (by simpa using hc) hu
    exact ⟨a, leader_persist hw (epochs_le hT) ha⟩
  | succ m ih =>
    rintro s T h0 hc ⟨u, hu, hT⟩
    refine ih (fun i => nonnull_persist hw hu.1 (h0 i)) ?_ hT
    have := epoch_erode hw h0 hu
    omega

end Runs

/-- **Theorem 3 / Corollary 4** in 2D, the time bound: `n + 1` epochs. -/
theorem erosion_timeBound {w : MatterInstance} (hw : Start w) :
    TimeBound erosion w (w.n + 1) := by
  rintro frame actor - T ⟨u, hu, hT⟩
  obtain ⟨m, hm⟩ : ∃ m, w.n = m + 1 := ⟨w.n - 1, by have := hw.pos; omega⟩
  have hc : (Cand (posOf w) (memOf w frame actor u)).ncard ≤ w.n := by
    have h1 : Cand (posOf w) (memOf w frame actor u) ⊆ Set.range (posOf w) := by
      rintro x ⟨i, rfl, -⟩
      exact ⟨i, rfl⟩
    have h2 := Set.ncard_le_ncard h1 (Set.finite_range _)
    have h3 : (Set.range (posOf w)).ncard ≤ w.n := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact h2.trans h3
  obtain ⟨a, ha⟩ := epochs_leader hw m (epoch_setup hw hu) (hc.trans hm.le) (by rwa [← hm])
  exact goalBy_of_leader hw ha

/-- A fair schedule has as many consecutive epochs as wanted. -/
theorem exists_epochs {n : ℕ} {σ : RoundSchedule (Fin n)} (h : σ.Fair) (m s : ℕ) :
    ∃ T, MatterEpochs σ m s T := by
  induction m generalizing s with
  | zero => exact ⟨s, le_rfl⟩
  | succ m ih =>
    choose r hr using fun i => h i s
    obtain ⟨T, hT⟩ := ih (Finset.univ.sup r + s + 1)
    refine ⟨T, _, ⟨by omega, fun i => ⟨r i, (hr i).1, ?_, (hr i).2⟩⟩, hT⟩
    have := Finset.le_sup (f := r) (Finset.mem_univ i)
    omega

/-- **Theorem 3 / Corollary 4** in 2D: the program elects a unique leader irrevocably. -/
theorem erosion_solves {w : MatterInstance} (hw : Start w) : Solves erosion w := by
  refine ⟨SequentialStationaryRuntime.exists_fair hw.pos, fun frame actor hf => ?_⟩
  obtain ⟨T, hT⟩ := exists_epochs hf.2 (w.n + 1) 0
  exact SequentialStationaryRuntime.goalBy_irrevocable (erosion_timeBound hw frame actor hf T hT)

open Classical in
theorem erosion_epochTime {w : MatterInstance} (hw : Start w) :
    epochTime erosion w ≤ w.n + 1 := by
  unfold epochTime
  rw [dite_eq_left ⟨_, erosion_timeBound hw⟩]
  exact Nat.find_min' _ (erosion_timeBound hw)

/-- **Row** `leader-election-amoebots / sequential-stationary`, [Briones2023Asynchronous]
Theorem 3 (p. 14) / Corollary 4 (p. 15) in 2D: one constant-memory stationary program elects a
leader from every connected, hole-free, contracted start under every fair sequential schedule in
`O(n)` epochs. -/
theorem obligation_Briones2023Asynchronous_sequential_stationary_0 :
    Claims.leader_election_amoebots.obligation_Briones2023Asynchronous_sequential_stationary_0_at_model := by
  refine ⟨erosion, 1, ⟨lineInstance 1, SequentialStationaryRuntime.single_start, trivial⟩,
    trivial, trivial, ⟨⟨1, fun w hw => ?_⟩, fun w hw => ⟨w.n + 1, erosion_timeBound hw.1⟩⟩,
    fun w hw => erosion_solves hw.1⟩
  show epochTime erosion w ≤ 1 * w.n + 1
  rw [one_mul]
  exact erosion_epochTime hw.1

/-! ## The unfair adversary -/

/-- A particle is enabled when its activation changes its memory. -/
def Enabled {w : MatterInstance} (frame : Fin w.n → LocalOrientation) (c : ObjectView.Config (Fin w.n) (Fin 4))
    (i : Fin w.n) : Prop := act (c.mem i) (pview frame c i) ≠ c.mem i

/-- The unfair sequential adversary (p. 4) activates any enabled particle while there is one. -/
def Unfair (w : MatterInstance) (frame : Fin w.n → LocalOrientation) (actor : ℕ → Fin w.n) : Prop :=
  ∀ t, (∃ i, Enabled frame (run erosion w frame actor t) i) →
    Enabled frame (run erosion w frame actor t) (actor t)

/-- The number of actions a particle can still perform. -/
def credit (q : Fin 4) : ℕ := if q = 0 then 2 else if q = 1 then 1 else 0

theorem act_credit {n : ℕ} {pos : Fin n → Node} {m : Fin n → Fin 4} {i : Fin n} {a : Fin 4}
    (h : Act pos m i a) : credit a + 1 = credit (m i) := by
  cases h with
  | setup h0 => rw [h0]; rfl
  | declare h1 _ => rw [h1]; rfl
  | erode h1 _ _ => rw [h1]; rfl

/-- **Theorem 3 / Corollary 4** in 2D against the unfair sequential adversary: a unique leader,
never revoked, within `2n` activations. -/
theorem erosion_unfair {w : MatterInstance} (hw : Start w) (frame : Fin w.n → LocalOrientation)
    (actor : ℕ → Fin w.n) (h : Unfair w frame actor) :
    GoalBy (elect erosion w frame actor) (2 * w.n) := by
  have key : ∀ t, (∃ a, memOf w frame actor t a = 3) ∨
      ∃ a, Act (posOf w) (memOf w frame actor t) (actor t) a := by
    intro t
    by_cases h3 : ∃ a, memOf w frame actor t a = 3
    · exact Or.inl h3
    right
    have hb := SequentialStationaryRuntime.run_body erosion w frame actor t
    have hex : Exclusive (run erosion w frame actor t).body := by rw [hb]; exact hw.valid.2
    have hct : ∀ i, ((run erosion w frame actor t).body i).tail = none := by
      rw [hb]; exact hw.contracted
    obtain ⟨i, a, hia⟩ := exists_act (inv_run hw t) fun i hi => h3 ⟨i, hi⟩
    have hen : Enabled frame (run erosion w frame actor t) i := by
      have hne : a ≠ memOf w frame actor t i := fun e => by
        have := act_credit hia
        rw [e] at this
        omega
      rw [← run_heads (frame := frame) (actor := actor) t] at hia
      unfold Enabled
      rw [act_eq hex hct hia]
      exact hne
    rcases act_cases (frame := frame) hex hct (actor t) with h' | h'
    · exact absurd h' (h t ⟨i, hen⟩)
    · rw [run_heads] at h'
      exact ⟨_, h'⟩
  have hsum : ∀ t, (∃ a, memOf w frame actor t a = 3) ∨
      (∑ i, credit (memOf w frame actor t i)) + t ≤ 2 * w.n := by
    intro t
    induction t with
    | zero =>
      right
      have : ∀ i, credit (memOf w frame actor 0 i) = 2 := fun _ => rfl
      simp [this, mul_comm]
    | succ t ih =>
      rcases key t with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact Or.inl ⟨a, leader_persist hw (Nat.le_succ t) ha⟩
      rcases ih with ⟨b, hb⟩ | ih
      · exact Or.inl ⟨b, leader_persist hw (Nat.le_succ t) hb⟩
      right
      have e1 := Finset.add_sum_erase Finset.univ
        (fun i => credit (memOf w frame actor t i)) (Finset.mem_univ (actor t))
      have e2 := Finset.add_sum_erase Finset.univ
        (fun i => credit (memOf w frame actor (t + 1) i)) (Finset.mem_univ (actor t))
      have e3 : ∑ i ∈ Finset.univ.erase (actor t), credit (memOf w frame actor (t + 1) i) =
          ∑ i ∈ Finset.univ.erase (actor t), credit (memOf w frame actor t i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [step_act hw ha, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have e4 : credit (memOf w frame actor (t + 1) (actor t)) + 1 =
          credit (memOf w frame actor t (actor t)) := by
        rw [step_act hw ha, Function.update_self]
        exact act_credit ha
      omega
  rcases hsum (2 * w.n) with ⟨a, ha⟩ | hs
  · exact goalBy_of_leader hw ha
  rcases key (2 * w.n) with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact goalBy_of_leader hw ha
  · have h1 := act_credit ha
    have h2 := Finset.single_le_sum (f := fun i => credit (memOf w frame actor (2 * w.n) i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (actor (2 * w.n)))
    omega

end MobilityMatters.Survey.LeaderElectionAmoebots.Rows.SequentialStationaryRemaining
