module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.CompleteFsyncStrong

@[expose] public section

/-!
# `Ω(log k)` epochs on the Fibonacci starts ([Cicerone2021Gathering] Theorem 16, Corollary 17)

Subtask of hub task #708: the lemma behind row
`obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1` (constant `c = 3`).
-/

/-!
## Status (hub task #710)

| source | Lean name | status |
|---|---|---|
| [Cicerone2021Gathering] Thm 16 p.20, Cor. 17 p.21 (`c = 3`) | `fib_lower` | PROVED |

**The adversary.**  The paper's adversary keeps the nodes in "fibos" (classes of equivalent
nodes of Fibonacci sizes, equal towers) whose smallest index drops by at most two per round.
We use a coarser invariant with the same effect up to the constant: `ClassInv m`, every count
value present is held by at least `m` nodes.  From `ClassInv (4 m)` the adversary reaches
`ClassInv m` in one FSYNC round, for every rule:
* frames (engine finding E4, chosen per robot and round, fixing the robot's node) are
  transported by count-preserving swaps, so all robots on nodes of one count see the same view
  and the rule only chooses, per count value, "stay" or a target count value (Property 1 p.12);
* robots that move inside their own class are rotated along a fixed-point-free cycle of the
  class (every node receives exactly its old tower size);
* the robots arriving in a class `D` from other classes (at least `m` of them, as every class
  has at least `4 m` nodes) are spread over at most three blocks of `D`, each empty or of at
  least `m` nodes, with a constant number of arrivals per block (`seg_arith`).
A gathered configuration violates `ClassInv 2`.  The start (`k = F_ℓ` robots dispersed on
`n = F_{ℓ+1}` nodes) satisfies `ClassInv (n - k)` with `n - k = F_{ℓ-1} ≥ k / 2`; so the run
is not gathered while `2 · 4^t ≤ F_{ℓ-1}`, i.e. for `Ω(log k)` rounds (= epochs under FSYNC,
engine finding E3), which gives `log₂ k ≤ 3 · time + 3`.  The Fibonacci shape is used only for
`F_{ℓ-1} ≤ F_ℓ ≤ 2 F_{ℓ-1}`; the hypothesis `hs` (the rule gathers) only supplies `Gathers`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.CompleteFibLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## 1. The invariant -/

/-- Every count value present in the configuration is held by at least `m` nodes. -/
def ClassInv {n k : ℕ} (m : ℕ) (c : Fin k → Fin n) : Prop :=
  ∀ x : Fin n, m ≤ (Finset.univ.filter (fun y => ccount c y = ccount c x)).card

/-- `ClassInv` is monotone in its threshold: if every count value of `c` present is held by at least `m` nodes (`h : ClassInv m c`) and `m' ≤ m` (`hm`), then every such value is held by at least `m'` nodes, i.e. `ClassInv m' c`. -/
theorem ClassInv.mono {n k m m' : ℕ} {c : Fin k → Fin n} (h : ClassInv m c) (hm : m' ≤ m) :
    ClassInv m' c := fun x => le_trans hm (h x)

/-- **A gathered configuration violates `ClassInv 2`.** -/
theorem not_gathered_of_inv {n k : ℕ} {c : Fin k → Fin n} (h : ClassInv 2 c) (hk : 1 ≤ k) :
    ¬ Gathered c := by
  intro hg
  have hall : ∀ j, c j = c ⟨0, hk⟩ := fun j => hg j ⟨0, hk⟩
  have hy : ∀ y, y ≠ c ⟨0, hk⟩ → ccount c y = 0 := by
    intro y hy
    unfold ccount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact hy (hj.symm.trans (hall j))
  have hx : 0 < ccount c (c ⟨0, hk⟩) :=
    Finset.card_pos.mpr ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hsub : Finset.univ.filter (fun y => ccount c y = ccount c (c ⟨0, hk⟩)) ⊆
      {c ⟨0, hk⟩} := by
    intro y hy'
    rw [Finset.mem_singleton]
    by_contra hne
    have h1 := (Finset.mem_filter.mp hy').2
    rw [hy y hne] at h1
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_singleton] at h1
  have h2 := h (c ⟨0, hk⟩)
  omega

/-- The nodes holding `d` robots. -/
def cls {n k : ℕ} (c : Fin k → Fin n) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun y => ccount c y = d)

/-- Membership in `cls c d`: a node `y` lies in `cls c d` exactly when `ccount c y = d`, i.e. when `y` holds `d` robots of the configuration `c`. -/
theorem mem_cls {n k : ℕ} {c : Fin k → Fin n} {d : ℕ} {y : Fin n} :
    y ∈ cls c d ↔ ccount c y = d := by
  unfold cls
  simp

/-! ## 2. Arithmetic of the blocks -/

/-- `R` arrivals on `b ≥ 4 m` nodes: three blocks, each empty or of at least `m` nodes, with a
constant number of arrivals per block. -/
theorem seg_arith (b R m : ℕ) (hm : 1 ≤ m) (hb : 4 * m ≤ b) (hR : R = 0 ∨ m ≤ R) :
    ∃ L1 L2 L3 A B C : ℕ, L1 + L2 + L3 = b ∧ L1 * A + L2 * B + L3 * C = R ∧
      (L1 = 0 ∨ m ≤ L1) ∧ (L2 = 0 ∨ m ≤ L2) ∧ (L3 = 0 ∨ m ≤ L3) := by
  have hb0 : 0 < b := by omega
  obtain ⟨x, r, hr, hRe⟩ : ∃ x r, r < b ∧ R = b * x + r :=
    ⟨R / b, R % b, Nat.mod_lt _ hb0, (Nat.div_add_mod R b).symm⟩
  subst hRe
  by_cases h0 : r = 0
  · subst h0
    exact ⟨0, 0, b, 0, 0, x, by ring, by ring, Or.inl rfl, Or.inl rfl, Or.inr (by omega)⟩
  by_cases h1 : r < m
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := by
      rcases x with _ | y
      · rcases hR with h | h
        · omega
        · rw [Nat.mul_zero, Nat.zero_add] at h
          omega
      · exact ⟨y, rfl⟩
    obtain ⟨s, rfl⟩ : ∃ s, b = r + 2 * m + s := ⟨b - r - 2 * m, by omega⟩
    exact ⟨r + m, m, s, y + 2, y, y + 1, by ring, by ring, Or.inr (by omega), Or.inr le_rfl,
      Or.inr (by omega)⟩
  by_cases h2 : r + m ≤ b
  · obtain ⟨s, rfl⟩ : ∃ s, b = r + s := ⟨b - r, by omega⟩
    exact ⟨r, 0, s, x + 1, 0, x, by ring, by ring, Or.inr (by omega), Or.inl rfl,
      Or.inr (by omega)⟩
  · obtain ⟨t, rfl⟩ : ∃ t, r = 2 * m + t := ⟨r - 2 * m, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, b = 2 * m + t + s := ⟨b - (2 * m + t), by omega⟩
    exact ⟨m, t, s + m, x + 2, x + 1, x, by ring, by ring, Or.inr le_rfl, Or.inr (by omega),
      Or.inr (by omega)⟩

/-! ## 3. Rotations inside the classes -/

/-- A cyclic rotation of a finite type. -/
noncomputable def rotOf (α : Type) [Fintype α] : Equiv.Perm α :=
  ((Fintype.equivFin α).trans (finRotate _)).trans (Fintype.equivFin α).symm

/-- The cyclic rotation `rotOf α` has no fixed point when `α` has at least two elements (`h : 2 ≤ Fintype.card α`): for every `a : α`, `rotOf α a ≠ a`. -/
theorem rotOf_ne {α : Type} [Fintype α] (h : 2 ≤ Fintype.card α) (a : α) : rotOf α a ≠ a := by
  intro ha
  have hfix : finRotate (Fintype.card α) (Fintype.equivFin α a) ≠ Fintype.equivFin α a := by
    have : Fintype.equivFin α a ∈ (finRotate (Fintype.card α)).support := by
      rw [support_finRotate_of_le h]
      exact Finset.mem_univ _
    exact Equiv.Perm.mem_support.mp this
  apply hfix
  unfold rotOf at ha
  rw [Equiv.trans_apply, Equiv.symm_apply_eq, Equiv.trans_apply] at ha
  exact ha

/-- **A count-preserving permutation without fixed points** when every class has two nodes. -/
theorem exists_rot {n : ℕ} (f : Fin n → ℕ)
    (h2 : ∀ x, 2 ≤ (Finset.univ.filter (fun y => f y = f x)).card) :
    ∃ H : Equiv.Perm (Fin n), (∀ x, f (H x) = f x) ∧ ∀ x, H x ≠ x := by
  let H : Equiv.Perm (Fin n) := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (fun v => rotOf {x // f x = v})).trans (Equiv.sigmaFiberEquiv f))
  have hH : ∀ x, H x = (rotOf {y // f y = f x} ⟨x, rfl⟩).1 := fun x => rfl
  refine ⟨H, fun x => ?_, fun x hx => ?_⟩
  · rw [hH]
    exact (rotOf {y // f y = f x} ⟨x, rfl⟩).2
  · have hc : 2 ≤ Fintype.card {y // f y = f x} := by
      rw [Fintype.card_subtype]
      exact h2 x
    rw [hH] at hx
    exact rotOf_ne hc ⟨x, rfl⟩ (Subtype.ext hx)

/-! ## 4. Routing the arriving robots -/

/-- **Realising arrival numbers**: if, for every class `d`, the robots bound for `d` are as many
as the prescribed arrivals `E` on the nodes of `d`, the robots can be routed to match `E`. -/
theorem realize {n k : ℕ} (f : Fin n → ℕ) (P : Fin k → Prop) [DecidablePred P] (g : Fin k → ℕ)
    (E : Fin n → ℕ) (dflt : Fin k → Fin n)
    (h : ∀ d, (Finset.univ.filter (fun j => P j ∧ g j = d)).card =
      ∑ x ∈ Finset.univ.filter (fun x => f x = d), E x) :
    ∃ φ : Fin k → Fin n, (∀ j, P j → f (φ j) = g j) ∧
      ∀ x, (Finset.univ.filter (fun j => P j ∧ φ j = x)).card = E x := by
  have hcard : ∀ d, Fintype.card {j // P j ∧ g j = d} =
      Fintype.card (Σ y : {x // f x = d}, Fin (E y.1)) := by
    intro d
    rw [Fintype.card_subtype, h d, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_subtype _ (fun x => by simp) E
  have eqv : ∀ d, {j // P j ∧ g j = d} ≃ (Σ y : {x // f x = d}, Fin (E y.1)) :=
    fun d => Fintype.equivOfCardEq (hcard d)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → Fin k → Fin n,
      ∀ d (a : {j // P j ∧ g j = d}), ψ d a.1 = ((eqv d) a).1.1 :=
    ⟨fun d j => if hj : P j ∧ g j = d then ((eqv d) ⟨j, hj⟩).1.1 else dflt j,
      fun d a => by dsimp only; rw [dif_pos a.2]⟩
  have hφ1 : ∀ j, P j → f (ψ (g j) j) = g j := fun j hj => by
    have := hψ (g j) ⟨j, hj, rfl⟩
    dsimp only at this
    rw [this]
    exact ((eqv (g j)) ⟨j, hj, rfl⟩).1.2
  refine ⟨fun j => ψ (g j) j, hφ1, fun x => ?_⟩
  have e1 : Finset.univ.filter (fun j => P j ∧ ψ (g j) j = x) =
      Finset.univ.filter (fun j => (P j ∧ g j = f x) ∧ ψ (f x) j = x) := by
    apply Finset.filter_congr
    intro j _
    constructor
    · rintro ⟨hP, hx⟩
      have hg : g j = f x := by rw [← hφ1 j hP, hx]
      exact ⟨⟨hP, hg⟩, by rw [← hg]; exact hx⟩
    · rintro ⟨⟨hP, hg⟩, hx⟩
      exact ⟨hP, by rw [hg]; exact hx⟩
  have c0 : (Finset.univ.filter (fun j => (P j ∧ g j = f x) ∧ ψ (f x) j = x)).card =
      Fintype.card {j // (P j ∧ g j = f x) ∧ ψ (f x) j = x} :=
    (Fintype.card_subtype _).symm
  have c1 : Fintype.card {j // (P j ∧ g j = f x) ∧ ψ (f x) j = x} =
      Fintype.card {a : {j // P j ∧ g j = f x} // ψ (f x) a.1 = x} :=
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun j => P j ∧ g j = f x) (fun j => ψ (f x) j = x)).symm
  have c2 : Fintype.card {a : {j // P j ∧ g j = f x} // ψ (f x) a.1 = x} =
      Fintype.card {a : {j // P j ∧ g j = f x} // ((eqv (f x)) a).1.1 = x} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun a => by rw [hψ]))
  have c3 : Fintype.card {a : {j // P j ∧ g j = f x} // ((eqv (f x)) a).1.1 = x} =
      Fintype.card {s : Σ y : {x' // f x' = f x}, Fin (E y.1) // s.1.1 = x} :=
    Fintype.card_congr ((eqv (f x)).subtypeEquiv (fun a => Iff.rfl))
  have c4 : Fintype.card {s : Σ y : {x' // f x' = f x}, Fin (E y.1) // s.1.1 = x} =
      Fintype.card {s : Σ y : {x' // f x' = f x}, Fin (E y.1) // s.1 = ⟨x, rfl⟩} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun s => by rw [Subtype.ext_iff]))
  have c5 : Fintype.card {s : Σ y : {x' // f x' = f x}, Fin (E y.1) // s.1 = ⟨x, rfl⟩} =
      E x := by
    rw [Fintype.card_congr (Equiv.sigmaSubtype _), Fintype.card_fin]
  rw [e1, c0, c1, c2, c3, c4, c5]

/-! ## 5. The next configuration and its counts -/

/-- Robots whose class moves to another class. -/
abbrev isExt {n k : ℕ} (c : Fin k → Fin n) (md : ℕ → Option ℕ) (j : Fin k) : Prop :=
  md (ccount c (c j)) ≠ none ∧ md (ccount c (c j)) ≠ some (ccount c (c j))

/-- The count value a robot is sent to. -/
def tval {n k : ℕ} (c : Fin k → Fin n) (md : ℕ → Option ℕ) (j : Fin k) : ℕ :=
  (md (ccount c (c j))).getD 0

/-- The robots arriving in the class `d` from other classes. -/
def inflow {n k : ℕ} (c : Fin k → Fin n) (md : ℕ → Option ℕ) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun j => isExt c md j ∧ tval c md j = d)).card

/-- The arrivals on a node, block by block. -/
def segVal {n : ℕ} (S1 S2 : ℕ → Finset (Fin n)) (A B C : ℕ → ℕ) (f : Fin n → ℕ)
    (x : Fin n) : ℕ :=
  if x ∈ S1 (f x) then A (f x) else if x ∈ S2 (f x) then B (f x) else C (f x)

/-- Unfolding `segVal` on a node `x` whose count `f x` equals `d` (`h : f x = d`): `segVal S1 S2 A B C f x` is `A d` if `x ∈ S1 d`, else `B d` if `x ∈ S2 d`, else `C d`. -/
theorem segVal_eq {n : ℕ} (S1 S2 : ℕ → Finset (Fin n)) (A B C : ℕ → ℕ) (f : Fin n → ℕ)
    {x : Fin n} {d : ℕ} (h : f x = d) :
    segVal S1 S2 A B C f x = if x ∈ S1 d then A d else if x ∈ S2 d then B d else C d := by
  unfold segVal
  rw [h]

/-- The adversary's next configuration: stay, rotate inside the class, or be routed. -/
def nextC {n k : ℕ} (c : Fin k → Fin n) (md : ℕ → Option ℕ) (H : Equiv.Perm (Fin n))
    (φ : Fin k → Fin n) (j : Fin k) : Fin n :=
  if md (ccount c (c j)) = none then c j
  else if md (ccount c (c j)) = some (ccount c (c j)) then H (c j) else φ j

/-- Splitting a count along a second predicate: the number of robots `j : Fin k` satisfying `p` is the number satisfying `p ∧ q` plus the number satisfying `p ∧ ¬ q`. -/
theorem card_split {k : ℕ} (p q : Fin k → Prop) [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun j => p j ∧ q j)).card +
        (Finset.univ.filter (fun j => p j ∧ ¬ q j)).card := by
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  exact (Finset.card_filter_add_card_filter_not _).symm

/-- The robot count on a node `x` in the adversary's next configuration `nextC c md H φ`, when the rotation `H` preserves counts (`hHf : ∀ x, ccount c (H x) = ccount c x`): it is `ccount c x` if `md (ccount c x) = none` (stay), plus `ccount c x` if `md (ccount c x) = some (ccount c x)` (rotated in from inside the class), plus the number of robots `j` with `isExt c md j` routed to `x` by `φ`. -/
theorem count_next {n k : ℕ} (c : Fin k → Fin n) (md : ℕ → Option ℕ) (H : Equiv.Perm (Fin n))
    (φ : Fin k → Fin n) (hHf : ∀ x, ccount c (H x) = ccount c x) (x : Fin n) :
    ccount (nextC c md H φ) x =
      (if md (ccount c x) = none then ccount c x else 0) +
      (if md (ccount c x) = some (ccount c x) then ccount c x else 0) +
      (Finset.univ.filter (fun j => isExt c md j ∧ φ j = x)).card := by
  show (Finset.univ.filter (fun j => nextC c md H φ j = x)).card = _
  have hA := card_split (fun j => nextC c md H φ j = x) (fun j => md (ccount c (c j)) = none)
  have hB := card_split (fun j => nextC c md H φ j = x ∧ ¬ md (ccount c (c j)) = none)
    (fun j => md (ccount c (c j)) = some (ccount c (c j)))
  have T1 : (Finset.univ.filter
      (fun j => nextC c md H φ j = x ∧ md (ccount c (c j)) = none)).card =
      (if md (ccount c x) = none then ccount c x else 0) := by
    split_ifs with h
    · show _ = (Finset.univ.filter (fun j => c j = x)).card
      congr 1
      apply Finset.filter_congr
      intro j _
      constructor
      · rintro ⟨h1, h2⟩
        unfold nextC at h1
        rw [if_pos h2] at h1
        exact h1
      · intro hj
        have h2 : md (ccount c (c j)) = none := by rw [hj]; exact h
        refine ⟨?_, h2⟩
        unfold nextC
        rw [if_pos h2]
        exact hj
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro j _ ⟨h1, h2⟩
      unfold nextC at h1
      rw [if_pos h2] at h1
      apply h
      rw [← h1]
      exact h2
  have hHs : ccount c (H.symm x) = ccount c x := by
    have := hHf (H.symm x)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have T2 : (Finset.univ.filter (fun j => (nextC c md H φ j = x ∧
      ¬ md (ccount c (c j)) = none) ∧ md (ccount c (c j)) = some (ccount c (c j)))).card =
      (if md (ccount c x) = some (ccount c x) then ccount c x else 0) := by
    split_ifs with h
    · rw [← hHs]
      show _ = (Finset.univ.filter (fun j => c j = H.symm x)).card
      congr 1
      apply Finset.filter_congr
      intro j _
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        unfold nextC at h1
        rw [if_neg h2, if_pos h3] at h1
        rw [← h1, Equiv.symm_apply_apply]
      · intro hj
        have hv : ccount c (c j) = ccount c x := by rw [hj, hHs]
        have h3 : md (ccount c (c j)) = some (ccount c (c j)) := by rw [hv]; exact h
        have h2 : ¬ md (ccount c (c j)) = none := by rw [h3]; exact Option.some_ne_none _
        refine ⟨⟨?_, h2⟩, h3⟩
        unfold nextC
        rw [if_neg h2, if_pos h3, hj, Equiv.apply_symm_apply]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro j _ ⟨⟨h1, h2⟩, h3⟩
      unfold nextC at h1
      rw [if_neg h2, if_pos h3] at h1
      apply h
      have hv : ccount c (c j) = ccount c x := by rw [← h1, hHf]
      rw [← hv]
      exact h3
  have T3 : (Finset.univ.filter (fun j => (nextC c md H φ j = x ∧
      ¬ md (ccount c (c j)) = none) ∧ ¬ md (ccount c (c j)) = some (ccount c (c j)))).card =
      (Finset.univ.filter (fun j => isExt c md j ∧ φ j = x)).card := by
    congr 1
    apply Finset.filter_congr
    intro j _
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      unfold nextC at h1
      rw [if_neg h2, if_neg h3] at h1
      exact ⟨⟨h2, h3⟩, h1⟩
    · rintro ⟨⟨h2, h3⟩, h1⟩
      refine ⟨⟨?_, h2⟩, h3⟩
      unfold nextC
      rw [if_neg h2, if_neg h3]
      exact h1
  rw [hA, hB, T1, T2, T3]
  ring

/-! ## 6. The combinatorial step -/

/-- **One round of the adversary, combinatorially**: whatever the rule chooses per count value
(`md v = none`: stay; `some d`: go to a node holding `d`, another node if `d = v`), the robots
can be placed so that `ClassInv (4 m)` becomes `ClassInv m`. -/
theorem core {n k : ℕ} (c : Fin k → Fin n) (md : ℕ → Option ℕ)
    (hne : ∀ v d, md v = some d → ∃ x, ccount c x = d) (m : ℕ) (hm : 1 ≤ m)
    (hJ : ClassInv (4 * m) c) :
    ∃ c' : Fin k → Fin n, (∀ j, md (ccount c (c j)) = none → c' j = c j) ∧
      (∀ j d, md (ccount c (c j)) = some d → ccount c (c' j) = d ∧ c' j ≠ c j) ∧
      ClassInv m c' := by
  obtain ⟨H, hHf, hHne⟩ := exists_rot (ccount c) (fun x => le_trans (by omega) (hJ x))
  have hsome : ∀ j, isExt c md j → md (ccount c (c j)) = some (tval c md j) := by
    intro j hj
    unfold tval
    cases hmd : md (ccount c (c j)) with
    | none => exact absurd hmd hj.1
    | some d => rfl
  have hRcls : ∀ d, inflow c md d ≠ 0 → ∃ x, ccount c x = d := by
    intro d hd
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hd)
    obtain ⟨hX, hG⟩ := (Finset.mem_filter.mp hj).2
    exact hne _ _ (hG ▸ hsome j hX)
  have hR : ∀ d, inflow c md d = 0 ∨ m ≤ inflow c md d := by
    intro d
    rcases Nat.eq_zero_or_pos (inflow c md d) with h0 | hpos
    · exact Or.inl h0
    right
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hpos
    obtain ⟨hX0, hG0⟩ := (Finset.mem_filter.mp hj0).2
    have hsub : Finset.univ.filter (fun j => ccount c (c j) = ccount c (c j0)) ⊆
        Finset.univ.filter (fun j => isExt c md j ∧ tval c md j = d) := by
      intro j hj
      have hv : ccount c (c j) = ccount c (c j0) := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold isExt tval
      rw [hv]
      exact ⟨hX0, hG0⟩
    have hsurj : (Finset.univ.filter (fun y => ccount c y = ccount c (c j0))).card ≤
        (Finset.univ.filter (fun j => ccount c (c j) = ccount c (c j0))).card := by
      apply Finset.card_le_card_of_surjOn c
      intro y hy
      have hyv : ccount c y = ccount c (c j0) :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hpos' : 0 < ccount c y := by
        rw [hyv]
        exact Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos'
      have hjy : c j = y := (Finset.mem_filter.mp hj).2
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hjy, hyv]⟩), hjy⟩
    have h1 := hJ (c j0)
    have h2 := Finset.card_le_card hsub
    unfold inflow
    omega
  have hseg : ∀ d, ∃ S1 S2 : Finset (Fin n), ∃ A B C : ℕ, S1 ⊆ cls c d ∧
      S2 ⊆ cls c d \ S1 ∧ (S1.card = 0 ∨ m ≤ S1.card) ∧ (S2.card = 0 ∨ m ≤ S2.card) ∧
      (((cls c d \ S1) \ S2).card = 0 ∨ m ≤ ((cls c d \ S1) \ S2).card) ∧
      S1.card * A + S2.card * B + ((cls c d \ S1) \ S2).card * C = inflow c md d := by
    intro d
    by_cases hd : (cls c d).Nonempty
    · obtain ⟨x, hx⟩ := hd
      have hb : 4 * m ≤ (cls c d).card := by
        have h1 := hJ x
        rw [mem_cls] at hx
        unfold cls
        rw [← hx]
        exact h1
      obtain ⟨L1, L2, L3, A, B, C, hL, hS, h1, h2, h3⟩ :=
        seg_arith _ (inflow c md d) m hm hb (hR d)
      obtain ⟨S1, hS1, hc1⟩ :=
        Finset.exists_subset_card_eq (show L1 ≤ (cls c d).card by omega)
      obtain ⟨S2, hS2, hc2⟩ := Finset.exists_subset_card_eq
        (show L2 ≤ (cls c d \ S1).card by rw [Finset.card_sdiff_of_subset hS1]; omega)
      have hc3 : ((cls c d \ S1) \ S2).card = L3 := by
        rw [Finset.card_sdiff_of_subset hS2, Finset.card_sdiff_of_subset hS1]
        omega
      refine ⟨S1, S2, A, B, C, hS1, hS2, ?_, ?_, ?_, ?_⟩
      · rw [hc1]; exact h1
      · rw [hc2]; exact h2
      · rw [hc3]; exact h3
      · rw [hc1, hc2, hc3]; exact hS
    · have hR0 : inflow c md d = 0 := by
        by_contra hne'
        obtain ⟨x, hx⟩ := hRcls d hne'
        exact hd ⟨x, mem_cls.mpr hx⟩
      refine ⟨∅, ∅, 0, 0, 0, Finset.empty_subset _, Finset.empty_subset _, Or.inl rfl,
        Or.inl rfl, Or.inl ?_, ?_⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hd]
        rfl
      · simp [hR0]
  choose S1 S2 A B C hS1 hS2 hL1 hL2 hL3 hsum using hseg
  have hE : ∀ d, inflow c md d = ∑ x ∈ cls c d, segVal S1 S2 A B C (ccount c) x := by
    intro d
    have e0 : ∑ x ∈ cls c d, segVal S1 S2 A B C (ccount c) x =
        ∑ x ∈ cls c d, (if x ∈ S1 d then A d else if x ∈ S2 d then B d else C d) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact segVal_eq S1 S2 A B C (ccount c) (mem_cls.mp hx)
    rw [e0, Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul]
    have e1 : (cls c d).filter (fun x => x ∈ S1 d) = S1 d := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hS1 d h, h⟩⟩
    have e2 : ((cls c d).filter (fun x => x ∉ S1 d)).filter (fun x => x ∈ S2 d) = S2 d := by
      ext y
      simp only [Finset.mem_filter]
      refine ⟨fun h => h.2, fun h => ?_⟩
      exact ⟨Finset.mem_sdiff.mp (hS2 d h), h⟩
    have e3 : ((cls c d).filter (fun x => x ∉ S1 d)).filter (fun x => x ∉ S2 d) =
        (cls c d \ S1 d) \ S2 d := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_sdiff]
    rw [e1, e2, e3, ← hsum d]
    ring
  obtain ⟨φ, hφ1, hφ2⟩ := realize (ccount c) (isExt c md) (tval c md)
    (segVal S1 S2 A B C (ccount c)) c (fun d => hE d)
  refine ⟨nextC c md H φ, fun j hj => ?_, fun j d hj => ?_, ?_⟩
  · unfold nextC
    rw [if_pos hj]
  · have hnone : ¬ md (ccount c (c j)) = none := by rw [hj]; exact Option.some_ne_none _
    by_cases hd : d = ccount c (c j)
    · have hw : md (ccount c (c j)) = some (ccount c (c j)) := by rw [hj, hd]
      have e : nextC c md H φ j = H (c j) := by
        unfold nextC
        rw [if_neg hnone, if_pos hw]
      rw [e, hHf]
      exact ⟨hd.symm, hHne _⟩
    · have hX : isExt c md j := ⟨hnone, by
        rw [hj]
        intro h
        exact hd (Option.some_injective _ h)⟩
      have e : nextC c md H φ j = φ j := by
        unfold nextC
        rw [if_neg hnone, if_neg hX.2]
      have ht : tval c md j = d := by
        unfold tval
        rw [hj]
        rfl
      rw [e]
      refine ⟨by rw [hφ1 j hX, ht], fun h => hd ?_⟩
      have := hφ1 j hX
      rw [h, ht] at this
      exact this.symm
  · intro x
    have key : ∃ T : Finset (Fin n), x ∈ T ∧ m ≤ T.card ∧ ∀ y ∈ T,
        ccount c y = ccount c x ∧
          segVal S1 S2 A B C (ccount c) y = segVal S1 S2 A B C (ccount c) x := by
      have hx0 := segVal_eq S1 S2 A B C (ccount c) (rfl : ccount c x = ccount c x)
      by_cases h1 : x ∈ S1 (ccount c x)
      · refine ⟨S1 (ccount c x), h1, ?_, fun y hy => ?_⟩
        · have := Finset.card_pos.mpr ⟨x, h1⟩
          rcases hL1 (ccount c x) with h | h <;> omega
        · have hyd : ccount c y = ccount c x := mem_cls.mp (hS1 _ hy)
          refine ⟨hyd, ?_⟩
          rw [segVal_eq S1 S2 A B C (ccount c) hyd, hx0, if_pos hy, if_pos h1]
      by_cases h2 : x ∈ S2 (ccount c x)
      · refine ⟨S2 (ccount c x), h2, ?_, fun y hy => ?_⟩
        · have := Finset.card_pos.mpr ⟨x, h2⟩
          rcases hL2 (ccount c x) with h | h <;> omega
        · have hy' := Finset.mem_sdiff.mp (hS2 _ hy)
          have hyd : ccount c y = ccount c x := mem_cls.mp hy'.1
          refine ⟨hyd, ?_⟩
          rw [segVal_eq S1 S2 A B C (ccount c) hyd, hx0, if_neg hy'.2, if_pos hy, if_neg h1,
            if_pos h2]
      · have hxT : x ∈ (cls c (ccount c x) \ S1 (ccount c x)) \ S2 (ccount c x) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_cls.mpr rfl, h1⟩, h2⟩
        refine ⟨_, hxT, ?_, fun y hy => ?_⟩
        · have := Finset.card_pos.mpr ⟨x, hxT⟩
          rcases hL3 (ccount c x) with h | h <;> omega
        · have hy' := Finset.mem_sdiff.mp hy
          have hy'' := Finset.mem_sdiff.mp hy'.1
          have hyd : ccount c y = ccount c x := mem_cls.mp hy''.1
          refine ⟨hyd, ?_⟩
          rw [segVal_eq S1 S2 A B C (ccount c) hyd, hx0, if_neg hy''.2, if_neg hy'.2,
            if_neg h1, if_neg h2]
    obtain ⟨T, hxT, hT, hTy⟩ := key
    refine le_trans hT (Finset.card_le_card fun y hy => ?_)
    obtain ⟨hyd, hyE⟩ := hTy y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [count_next c md H φ hHf y, count_next c md H φ hHf x, hφ2 y, hφ2 x, hyd, hyE]

/-! ## 7. Frames -/

/-- Swapping two nodes `a` and `b` of equal count (`h : f a = f b`) preserves the count function `f`: `f (Equiv.swap a b y) = f y` for every node `y`. -/
theorem swap_count {n : ℕ} {f : Fin n → ℕ} {a b : Fin n} (h : f a = f b) (y : Fin n) :
    f (Equiv.swap a b y) = f y := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

/-- Composing a frame `ρ` with a count-preserving permutation `g` (`hg : ∀ y, ccount c (g y) = ccount c y`) does not change the strong view: `cview .strong c (ρ.trans g) = cview .strong c ρ`. -/
theorem view_trans {n k : ℕ} (c : Fin k → Fin n) (ρ g : Equiv.Perm (Fin n))
    (hg : ∀ y, ccount c (g y) = ccount c y) :
    cview .strong c (ρ.trans g) = cview .strong c ρ := by
  funext z
  show cap .strong (ccount c (g (ρ z))) = cap .strong (ccount c (ρ z))
  rw [hg]

/-- A count-preserving permutation sending the reference node `r` to the robot's node `p` and
the named node `τ` to the chosen target `q`. -/
theorem frame_pure {n : ℕ} (f : Fin n → ℕ) (p r τ q : Fin n) (hr : f r = f p)
    (hcase : (τ = r ∧ q = p) ∨ (τ ≠ r ∧ f q = f τ ∧ q ≠ p)) :
    ∃ g : Equiv.Perm (Fin n), (∀ y, f (g y) = f y) ∧ g r = p ∧ g τ = q := by
  have hg1 : ∀ y, f (Equiv.swap r p y) = f y := swap_count hr
  rcases hcase with ⟨h1, h2⟩ | ⟨hne, hf, hqp⟩
  · refine ⟨Equiv.swap r p, hg1, Equiv.swap_apply_left _ _, ?_⟩
    rw [h1, h2]
    exact Equiv.swap_apply_left _ _
  · have hpt : p ≠ Equiv.swap r p τ := by
      intro e
      apply hne
      have := congrArg (Equiv.swap r p) e
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact this.symm
    have hg2 : ∀ y, f (Equiv.swap (Equiv.swap r p τ) q y) = f y :=
      swap_count (by rw [hg1, hf])
    refine ⟨(Equiv.swap r p).trans (Equiv.swap (Equiv.swap r p τ) q), fun y => ?_, ?_, ?_⟩
    · rw [Equiv.trans_apply, hg2, hg1]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hpt (Ne.symm hqp)
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]

open Classical in
/-- A reference node of the count value `v`. -/
noncomputable def rep (w : CInstance) (c : Fin w.k → Fin w.n) (v : ℕ) : Fin w.n :=
  if h : ∃ x, ccount c x = v then h.choose else w.o

/-- The reference frame of the count value `v`. -/
noncomputable def base (w : CInstance) (c : Fin w.k → Fin w.n) (v : ℕ) : Equiv.Perm (Fin w.n) := Equiv.swap w.o (rep w c v)

/-- The node the rule names through the reference frame. -/
noncomputable def tgt (w : CInstance) (u : CRule) (c : Fin w.k → Fin w.n) (v : ℕ) : Fin w.n :=
  base w c v (w.idx (u.move w.n (cview .strong c (base w c v))))

open Classical in
/-- The rule's choice for the count value `v`: stay, or a target count value. -/
noncomputable def md (w : CInstance) (u : CRule) (c : Fin w.k → Fin w.n) (v : ℕ) :
    Option ℕ :=
  if tgt w u c v = rep w c v then none else some (ccount c (tgt w u c v))

/-- The reference node `rep w c (ccount c x)` of the count value of a node `x` holds that same count: `ccount c (rep w c (ccount c x)) = ccount c x`. -/
theorem rep_spec (w : CInstance) (c : Fin w.k → Fin w.n) (x : Fin w.n) :
    ccount c (rep w c (ccount c x)) = ccount c x := by
  have h : ∃ y, ccount c y = ccount c x := ⟨x, rfl⟩
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

/-- If the rule's choice for the count value `v` is a target `d` (`h : md w u c v = some d`), then some node `x` of `c` holds exactly `d` robots: `∃ x, ccount c x = d`. -/
theorem md_ne (w : CInstance) (u : CRule) (c : Fin w.k → Fin w.n) (v d : ℕ)
    (h : md w u c v = some d) : ∃ x, ccount c x = d := by
  unfold md at h
  by_cases ht : tgt w u c v = rep w c v
  · rw [if_pos ht] at h
    cases h
  · rw [if_neg ht] at h
    exact ⟨_, Option.some_injective _ h⟩

/-- **Frame transport** (engine finding E4): any placement obeying the rule's choices is
produced by frames that fix each robot's node. -/
theorem frames_of {w : CInstance} (u : CRule) {c c' : Fin w.k → Fin w.n}
    (h1 : ∀ j, md w u c (ccount c (c j)) = none → c' j = c j)
    (h2 : ∀ j d, md w u c (ccount c (c j)) = some d → ccount c (c' j) = d ∧ c' j ≠ c j) :
    ∃ F : Fin w.k → Equiv.Perm (Fin w.n), (∀ j, F j w.o = c j) ∧
      ∀ j, F j (w.idx (u.move w.n (cview .strong c (F j)))) = c' j := by
  have key : ∀ j, ∃ σ : Equiv.Perm (Fin w.n), σ w.o = c j ∧
      σ (w.idx (u.move w.n (cview .strong c σ))) = c' j := by
    intro j
    have hcase : (tgt w u c (ccount c (c j)) = rep w c (ccount c (c j)) ∧ c' j = c j) ∨
        (tgt w u c (ccount c (c j)) ≠ rep w c (ccount c (c j)) ∧
          ccount c (c' j) = ccount c (tgt w u c (ccount c (c j))) ∧ c' j ≠ c j) := by
      by_cases ht : tgt w u c (ccount c (c j)) = rep w c (ccount c (c j))
      · refine Or.inl ⟨ht, h1 j ?_⟩
        unfold md
        rw [if_pos ht]
      · exact Or.inr ⟨ht, h2 j _ (by unfold md; rw [if_neg ht])⟩
    obtain ⟨g, hg, hgr, hgt⟩ :=
      frame_pure (ccount c) (c j) _ _ (c' j) (rep_spec w c (c j)) hcase
    refine ⟨(base w c (ccount c (c j))).trans g, ?_, ?_⟩
    · rw [Equiv.trans_apply]
      show g (Equiv.swap w.o (rep w c (ccount c (c j))) w.o) = c j
      rw [Equiv.swap_apply_left, hgr]
    · rw [view_trans c _ g hg, Equiv.trans_apply]
      exact hgt
  choose F hF1 hF2 using key
  exact ⟨F, hF1, hF2⟩

/-- One adversary round: from `ClassInv (4 * m) c` (`hc`, with `1 ≤ m`) there are frames `F j`, each fixing the robot's node (`F j w.o = c j`), such that the positions after the rule `u` moves, `fun j => F j (w.idx (u.move w.n (cview .strong c (F j))))`, satisfy `ClassInv m`. -/
theorem step_ex (w : CInstance) (u : CRule) (m : ℕ) (hm : 1 ≤ m) (c : Fin w.k → Fin w.n)
    (hc : ClassInv (4 * m) c) :
    ∃ F : Fin w.k → Equiv.Perm (Fin w.n), (∀ j, F j w.o = c j) ∧
      ClassInv m (fun j => F j (w.idx (u.move w.n (cview .strong c (F j))))) := by
  obtain ⟨c', h1, h2, h3⟩ := core c (md w u c) (md_ne w u c) m hm hc
  obtain ⟨F, hF1, hF2⟩ := frames_of u h1 h2
  refine ⟨F, hF1, ?_⟩
  have e : (fun j => F j (w.idx (u.move w.n (cview .strong c (F j))))) = c' := funext hF2
  rw [e]
  exact h3

/-! ## 8. The adversary's execution -/

open Classical in
/-- The frames of one round (target invariant `ClassInv m`). -/
noncomputable def nextF (w : CInstance) (u : CRule) (m : ℕ) (c : Fin w.k → Fin w.n) :
    Fin w.k → Equiv.Perm (Fin w.n) :=
  if h : 1 ≤ m ∧ ClassInv (4 * m) c then Classical.choose (step_ex w u m h.1 c h.2)
  else fun j => Equiv.swap w.o (c j)

/-- The positions of the adversary's run. -/
noncomputable def runPos (w : CInstance) (u : CRule) (m0 : ℕ) : ℕ → Fin w.k → Fin w.n
  | 0 => w.start
  | t + 1 => fun j => nextF w u (m0 / 4 ^ (t + 1)) (runPos w u m0 t) j
      (w.idx (u.move w.n (cview .strong (runPos w u m0 t)
        (nextF w u (m0 / 4 ^ (t + 1)) (runPos w u m0 t) j))))

/-- The frames `nextF w u m c` fix each robot's node: for every robot `j`, `nextF w u m c j w.o = c j` (by `step_ex` when `1 ≤ m ∧ ClassInv (4 * m) c`, else by the swap of `w.o` and `c j`). -/
theorem nextF_fix (w : CInstance) (u : CRule) (m : ℕ) (c : Fin w.k → Fin w.n) (j : Fin w.k) :
    nextF w u m c j w.o = c j := by
  unfold nextF
  split_ifs with h
  · exact (Classical.choose_spec (step_ex w u m h.1 c h.2)).1 j
  · exact Equiv.swap_apply_left _ _

theorem runPos_inv (w : CInstance) (u : CRule) (m0 : ℕ) (h0 : ClassInv m0 w.start) (t : ℕ) :
    ClassInv (m0 / 4 ^ t) (runPos w u m0 t) := by
  induction t with
  | zero =>
    show ClassInv (m0 / 4 ^ 0) w.start
    rw [pow_zero, Nat.div_one]
    exact h0
  | succ t ih =>
    by_cases hm : 1 ≤ m0 / 4 ^ (t + 1)
    · have h4 : ClassInv (4 * (m0 / 4 ^ (t + 1))) (runPos w u m0 t) := by
        refine ih.mono ?_
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.mul_div_le _ _
      have e : nextF w u (m0 / 4 ^ (t + 1)) (runPos w u m0 t) =
          Classical.choose (step_ex w u _ hm _ h4) := by
        unfold nextF
        rw [dif_pos ⟨hm, h4⟩]
      rw [runPos, e]
      exact (Classical.choose_spec (step_ex w u _ hm _ h4)).2
    · have h0' : m0 / 4 ^ (t + 1) = 0 := Nat.lt_one_iff.mp (not_le.mp hm)
      rw [h0']
      intro x
      exact Nat.zero_le _

theorem run_exists (w : CInstance) (u : CRule) (m0 : ℕ) (h0 : ClassInv m0 w.start) :
    ∃ e : CExecution Models.axes_complete_fsync_strong w u,
      (∀ t, ClassInv (m0 / 4 ^ t) (e.pos t)) ∧ e.active = fun _ => Set.univ :=
  ⟨{ pos := runPos w u m0
     active := fun _ => Set.univ
     frame := fun t j => nextF w u (m0 / 4 ^ (t + 1)) (runPos w u m0 t) j
     frame_fix := fun _ j => nextF_fix w u _ _ j
     start := rfl
     step_active := fun _ _ _ => rfl
     step_idle := fun _ j hj => absurd (Set.mem_univ j) hj
     sched := fun _ => rfl }, runPos_inv w u m0 h0, rfl⟩

/-! ## 9. The start, the epochs and the bound -/

theorem ccount_inj {n k : ℕ} {s : Fin k → Fin n} (hs : Function.Injective s) (j : Fin k) :
    ccount s (s j) = 1 := by
  unfold ccount
  rw [Finset.card_eq_one]
  exact ⟨j, by ext j'; simp [hs.eq_iff]⟩

theorem ccount_none {n k : ℕ} {s : Fin k → Fin n} {x : Fin n} (hx : ∀ j, s j ≠ x) :
    ccount s x = 0 := by
  unfold ccount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  exact hx j

/-- A dispersed start with at most as many empty nodes as robots satisfies
`ClassInv (n - k)`. -/
theorem start_inv {n k : ℕ} {s : Fin k → Fin n} (hs : Function.Injective s) (hmk : n - k ≤ k) :
    ClassInv (n - k) s := by
  intro x
  by_cases hx : ∃ j, s j = x
  · obtain ⟨j, rfl⟩ := hx
    rw [ccount_inj hs j]
    have hsub : Finset.univ.image s ⊆ Finset.univ.filter (fun y => ccount s y = 1) := by
      intro y hy
      obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ccount_inj hs j'⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hs] at this
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  · simp only [not_exists] at hx
    rw [ccount_none hx]
    have hsub : Finset.univ \ Finset.univ.image s ⊆
        Finset.univ.filter (fun y => ccount s y = 0) := by
      intro y hy
      have hy' : ∀ j, s j ≠ y := by
        intro j hj
        apply (Finset.mem_sdiff.mp hy).2
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ccount_none hy'⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hs] at this
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact this

/-- Under FSYNC every round is an epoch. -/
theorem epochs_univ {k : ℕ} (T : ℕ) :
    T ≤ epochsWithin (fun _ => (Set.univ : Set (Fin k))) T := by
  unfold epochsWithin
  apply le_csSup
  · refine ⟨T, fun m hm => ?_⟩
    obtain ⟨b, hb0, hb, hbT⟩ := hm
    have : ∀ i, i ≤ m → i ≤ b i := by
      intro i
      induction i with
      | zero => intro _; omega
      | succ i ih =>
        intro hi
        have := (hb i (by omega)).1
        have := ih (by omega)
        omega
    exact le_trans (this m le_rfl) hbT
  · exact ⟨id, rfl, fun i _ => ⟨Nat.lt_succ_self i,
      fun a => ⟨i, le_rfl, Nat.lt_succ_self i, Set.mem_univ _⟩⟩, le_rfl⟩

/-- **[Cicerone2021Gathering] Theorem 16 with `c = 3`**: on a Fibonacci start, every rule that
gathers it within a uniform bound takes at least `(log₂ k - 3) / 3` epochs. -/
theorem fib_lower (u : CRule) (w : CInstance) (hadm : Function.Injective w.start)
    (hfib : Models.fibStart_complete_fsync_strong w)
    (hs : cSolves Models.axes_complete_fsync_strong u w)
    (hb : cTimeBounded Models.axes_complete_fsync_strong u w) :
    Nat.log2 w.k ≤ 3 * cTime Models.axes_complete_fsync_strong u w + 3 := by
  obtain ⟨l, hl, hk, hn⟩ := hfib
  have hnk : w.n - w.k ≤ w.k ∧ w.k ≤ 2 * (w.n - w.k) := by
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 2 := ⟨l - 2, by omega⟩
    have e1 : Nat.fib (j + 2 + 1) = Nat.fib (j + 1) + Nat.fib (j + 2) := by
      rw [show j + 2 + 1 = (j + 1) + 2 by ring]
      exact Nat.fib_add_two
    have e2 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    have e3 : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_le_fib_succ
    rw [hk, hn]
    omega
  obtain ⟨e, he, hact⟩ := run_exists w u _ (start_inv hadm hnk.1)
  have hT : ∀ e' : CExecution Models.axes_complete_fsync_strong w u,
      cEpochTime e' ≤ cTime Models.axes_complete_fsync_strong u w := by
    intro e'
    exact (Nat.sInf_mem hb e').2
  have hlow : ∀ t, 2 * 4 ^ t ≤ w.n - w.k →
      t + 1 ≤ cTime Models.axes_complete_fsync_strong u w := by
    intro t ht
    have hinv : ClassInv 2 (e.pos t) :=
      (he t).mono ((Nat.le_div_iff_mul_le (by positivity)).mpr ht)
    have hng := not_gathered_of_inv hinv w.one_le
    obtain ⟨T0, x0, hx0⟩ := hs.2 e
    have hmem := Nat.sInf_mem (s := {T | ∃ x, ∀ t, T ≤ t → ∀ j, e.pos t j = x}) ⟨T0, x0, hx0⟩
    have hgr : t + 1 ≤ cGatherRound e.pos := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hle : sInf {T | ∃ x, ∀ t, T ≤ t → ∀ j, e.pos t j = x} ≤ t :=
        Nat.lt_succ_iff.mp hlt
      obtain ⟨x, hx⟩ := hmem
      apply hng
      intro i j
      rw [hx t hle i, hx t hle j]
    have hep : cGatherRound e.pos ≤ cEpochTime e := by
      unfold cEpochTime
      rw [hact]
      exact epochs_univ _
    exact le_trans hgr (le_trans hep (hT e))
  have hpow : 2 ^ Nat.log2 w.k ≤ w.k := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by have := w.one_le; omega)
  by_cases hL : Nat.log2 w.k ≤ 3
  · omega
  · have ht := hlow (Nat.log2 w.k / 3 - 1) ?_
    · omega
    · have h1 : 2 * 4 ^ (Nat.log2 w.k / 3 - 1) = 2 ^ (2 * (Nat.log2 w.k / 3 - 1) + 1) := by
        rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm]
      have h2 : 2 ^ (2 * (Nat.log2 w.k / 3 - 1) + 1) ≤ 2 ^ (Nat.log2 w.k - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 * 2 ^ (Nat.log2 w.k - 1) = 2 ^ Nat.log2 w.k := by
        rw [← pow_succ']
        congr 1
        omega
      omega

end MobilityMatters.Survey.GatheringObliviousGraphs.CompleteFibLower
