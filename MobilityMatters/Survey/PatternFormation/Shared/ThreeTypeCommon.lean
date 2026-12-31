module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeDefs
public import MobilityMatters.Survey.PatternFormation.Shared.SnapshotEqTriple
public import MobilityMatters.Survey.PatternFormation.Shared.DistSqCoordinates

@[expose] public section

/-!
# Shared helpers of the three-robot rule files (types I and IV, types II and III)

Declarations that `AsyncDisorientedThreeTypeI` and `AsyncDisorientedThreeTypeII` both used (hub task 6500).

| Statement | Lean name | Status |
| --- | --- | --- |
| point extensionality, snapshot of three robots, multiset pair and head lemmas, pattern as a triple, side bounds, injectivity on `Fin 3` | `pt_ext`, `snapshot_triple`, `pair_cases`, `cancel_head`, `F_eq`, `aF_le`, `le_cF`, `inj3` | PROVED |
| squared distance in coordinates, reorderings of three robots, snapshot of a tuple, the remaining indices of `Fin 3` | `dsq`, `dist_eq_of_sq`, `swap12`, `swap23`, `rot3`, `snapshot_tuple`, `others3`, `third3` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three

open MobilityMatters.Plane

/-- Two points `x` and `y` of `P` are equal once their `0`- and `1`-coordinates agree (`h0` and `h1`). -/
theorem pt_ext {x y : P} (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) :
    x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- The strong snapshot of a three-robot configuration `c : Config 3` is the multiset of the positions at the three pairwise distinct indices `i`, `j` and `k`: `strongSnapshot c = {c i, c j, c k}`. The hypotheses `hij`, `hik` and `hjk` are exactly that distinctness. -/
theorem snapshot_triple (c : Config 3) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    strongSnapshot c = {c i, c j, c k} :=
  MobilityMatters.Survey.PatternFormation.Shared.strongSnapshot_eq_triple c i j k hij hik hjk

/-- Two two-element multisets that are equal have the same entries up to order: from `({p, q} : Multiset P) = {a, b}` it follows that either `a = p` and `b = q`, or `a = q` and `b = p`. -/
theorem pair_cases {p q a b : P} (h : ({p, q} : Multiset P) = {a, b}) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  have ha : a ∈ ({p, q} : Multiset P) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with ha | ha
  · rw [ha] at h
    simp only [Multiset.insert_eq_cons] at h
    have := (Multiset.cons_inj_right p).mp h
    exact Or.inl ⟨ha, (Multiset.singleton_inj.mp this).symm⟩
  · rw [ha, Multiset.pair_comm p q] at h
    simp only [Multiset.insert_eq_cons] at h
    have := (Multiset.cons_inj_right q).mp h
    exact Or.inr ⟨ha, (Multiset.singleton_inj.mp this).symm⟩

/-- A common first entry cancels from an equality of three-element multisets: if `{x, y, z} = {x, a, b}` as multisets, then the remaining pairs are equal, `{y, z} = {a, b}`. -/
theorem cancel_head {x y z a b : P} (h : ({x, y, z} : Multiset P) = {x, a, b}) :
    ({y, z} : Multiset P) = {a, b} := by
  simp only [Multiset.insert_eq_cons] at h ⊢
  exact (Multiset.cons_inj_right x).mp h

/-- A multiset `F` with `F.card = 3` is the three-element multiset of its first three entries, `fpt F 0`, `fpt F 1` and `fpt F 2` (where `fpt F i` is the `i`th entry of `F.toList`, or `0` if there is none). The hypothesis `hF` says there are exactly three entries, so these three exhaust `F`. -/
theorem F_eq (F : Multiset P) (hF : F.card = 3) : F = {fpt F 0, fpt F 1, fpt F 2} := by
  have hl : F.toList.length = 3 := by simp [hF]
  obtain ⟨a, b, c, h⟩ := List.length_eq_three.mp hl
  conv_lhs => rw [← Multiset.coe_toList F]
  simp only [fpt, h]
  rfl

/-- The shortest side `aF F` of the pattern `F` is at most each of the three pairwise distances `fd01 F`, `fd02 F` and `fd12 F`, since `aF F` is their minimum. No hypothesis on `F` is needed. -/
theorem aF_le (F : Multiset P) :
    aF F ≤ fd01 F ∧ aF F ≤ fd02 F ∧ aF F ≤ fd12 F := by
  unfold aF
  exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    min_le_right _ _⟩

/-- Each of the three pairwise distances `fd01 F`, `fd02 F` and `fd12 F` is at most the longest side `cF F` of the pattern `F`, since `cF F` is their maximum. No hypothesis on `F` is needed. -/
theorem le_cF (F : Multiset P) :
    fd01 F ≤ cF F ∧ fd02 F ≤ cF F ∧ fd12 F ≤ cF F := by
  unfold cF
  exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    le_max_right _ _⟩

/-- A configuration `c : Config 3` is injective when its values at three indices `m`, `j`, `k` that cover all of `Fin 3` (`hcov`) are pairwise distinct: `c m ≠ c j` (`h1`), `c m ≠ c k` (`h2`) and `c j ≠ c k` (`h3`). -/
theorem inj3 (c : Config 3) {m j k : Fin 3} (hcov : ∀ i, i = m ∨ i = j ∨ i = k)
    (h1 : c m ≠ c j) (h2 : c m ≠ c k) (h3 : c j ≠ c k) : Function.Injective c := by
  intro a b hab
  by_contra hne
  rcases hcov a with ha | ha | ha <;> rcases hcov b with hb | hb | hb <;>
    rw [ha, hb] at hab hne <;>
    first
    | exact hne rfl
    | exact h1 hab | exact h1 hab.symm | exact h2 hab | exact h2 hab.symm
    | exact h3 hab | exact h3 hab.symm

/-- The squared distance between `x` and `y` in coordinates: `dist x y ^ 2` is the sum of the squared differences of the `0`- and `1`-coordinates. -/
theorem dsq (x y : P) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 :=
  MobilityMatters.Survey.PatternFormation.Shared.dist_sq_coordinates x y

/-- For nonnegative `a` and `b`, equality of the squares `a ^ 2 = b ^ 2` implies equality `a = b`. -/
theorem dist_eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- Swapping the first two entries of a three-element multiset: `{a, b, c} = {b, a, c}` as multisets `Multiset P`. -/
theorem swap12 (a b c : P) : ({a, b, c} : Multiset P) = {b, a, c} := by
  simp only [Multiset.insert_eq_cons]
  exact Multiset.cons_swap a b _

/-- Swapping the last two entries of a three-element multiset: `{a, b, c} = {a, c, b}` as multisets `Multiset P`. -/
theorem swap23 (a b c : P) : ({a, b, c} : Multiset P) = {a, c, b} := by
  rw [Multiset.pair_comm b c]

/-- Cyclically rotating a three-element multiset: `{a, b, c} = {b, c, a}` as multisets `Multiset P`. -/
theorem rot3 (a b c : P) : ({a, b, c} : Multiset P) = {b, c, a} := by
  rw [swap12, swap23]

/-- The special case of `snapshot_triple` for the explicit configuration `![p, q, t]`: its strong snapshot is the three-element multiset `{p, q, t}`. -/
theorem snapshot_tuple (p q t : P) : strongSnapshot ![p, q, t] = {p, q, t} :=
  snapshot_triple ![p, q, t] 0 1 2 (by decide) (by decide) (by decide)

/-- For any index `m : Fin 3`, there are indices `j` and `k`, distinct from `m` and from each other, such that every index of `Fin 3` is one of `m`, `j` or `k`. -/
theorem others3 : ∀ m : Fin 3, ∃ j k : Fin 3, m ≠ j ∧ m ≠ k ∧ j ≠ k ∧
    ∀ i, i = m ∨ i = j ∨ i = k := by decide

/-- For distinct indices `m` and `j : Fin 3` (`m ≠ j`), there is a third index `k`, distinct from both, such that every index of `Fin 3` is one of `m`, `j` or `k`. -/
theorem third3 : ∀ m j : Fin 3, m ≠ j → ∃ k : Fin 3, m ≠ k ∧ j ≠ k ∧
    ∀ i, i = m ∨ i = j ∨ i = k := by decide

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three
