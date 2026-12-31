module

public import MobilityMatters.Survey.OnlineExploration.Models.EstimatesComplete

@[expose] public section

/-!
# Online exploration, variant `estimates-complete`: the competitive ratio `(1 + ϑ)/2` is tight

The three rows of the variant "Complete graphs, uniform weight estimates" over the model
`model_estimates_complete` ([Gehnen2025Graph], Definition 2, p. 3; one uniform announced interval
`[ℓ, ϑℓ]` on `K_n`, `s ≠ t`).

## The argument

**Upper bound (Theorem 6, Corollary 8).**  The algorithm `adaptive` follows the rule of Lemma 7
(p. 10): go to the cheapest unvisited node other than `t`, and to `t` at the end.
* `adaptive_travelled`: its walk visits every node once and ends at `t`.
* `walkWeight_sublist`: since `ϑ < 2` the triangle inequality holds, so an offline walk can be
  shortened to a Hamiltonian path from `s` to `t`.
* `forward_backward`, `half_charged`: a forward edge of that path is charged to its tail, a backward
  edge to its head; one of the two kinds covers at least half of the algorithm's moves.
* `ratio_of_half`: this gives the ratio `(1 + ϑ)/2`.

The paper's proof (p. 11) charges every forward edge.  The rule of Lemma 7 excludes `t`, so the
edge of the offline path into `t` is not charged here; the first edge, which leaves `s`, is
always forward and is counted on both sides instead, which restores the count of one half.

**Lower bound (Theorem 10).**  On `K_{2k}` the algorithm first runs with all weights `1` until it has
visited `k` nodes, the set `A`.  With weight `1` on the edges at `A` and `θ` on the others it makes
the same moves so far (`run_congr`), and then pays `θ` for every further node (`Paid.move`; a detour
through `A` costs `2 ≥ θ`).  The offline walk alternates between `A` and its complement
(`alternating`).  So the ratio is at least `(k - 2 + kθ)/(2k + 1)`, which tends to `(1 + θ)/2`.

## Declared conventions

* The lower bound is a supremum (`RNeedsAt`), as audited in hub task #300: the instance has the
  same `ϑ`, its number of nodes is chosen by the adversary.
* `adaptive` is stated by the rule of Lemma 7.  That recomputing a worst-case shortest walk gives
  the same moves (Lemma 7 itself) is NOT STATED; the row asks only for an algorithm.
* Memory and computation are unbounded, as in the paper (p. 2).

## Table

| Source | Lean name | Status |
|---|---|---|
| [Gehnen2025Graph] Theorem 6 on `K_n`, Corollary 8, pp. 10–11 | `adaptive_solves`, `adaptive_ratio_le` | PROVED |
| survey row EC1 (ratio at most `(1+ϑ)/2` for `ϑ < 2`) | `obligation_Gehnen2025Graph_estimates_complete_0` | PROVED |
| [Gehnen2025Graph] Theorem 10, p. 12, on `K_n` | `adversary`, `ratio_ge` | PROVED |
| [Gehnen2025Graph] lower bound on bipartite graphs | none | NOT STATED |
| survey row EC2 (ratio at least `(1+ϑ)/2` for `1 ≤ ϑ ≤ 2`) | `obligation_lb_Gehnen2025Graph_estimates_complete_0` | PROVED |
| survey row EC3 (tight for `ϑ < 2`) | `obligation_optimal_time_estimates_complete` | PROVED |
| [Gehnen2025Graph] Lemma 7, p. 10; Theorem 6 on other graph classes; Corollary 9; Remark 11 | none | NOT STATED |
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete

open MobilityMatters.Formalization
open MobilityMatters.Assemble.WeightEstimates

/-! ## Weights of walks -/

section Walks

variable {V : Type}

/-- The weight of a walk extended by one move. -/
theorem walkWeight_snoc (w : Sym2 V → ℝ) : ∀ (l : List V) (x y : V),
    walkWeight w ((l ++ [x]) ++ [y]) = walkWeight w (l ++ [x]) + w s(x, y)
  | [], x, y => by simp [walkWeight]
  | [a], x, y => by simp [walkWeight]
  | a :: b :: l, x, y => by
    have := walkWeight_snoc w (b :: l) x y
    simp only [List.cons_append, walkWeight] at this ⊢
    linarith

/-- A walk whose moves all weigh at least `ℓ` weighs at least `ℓ` times its number of moves. -/
theorem length_le_walkWeight {w : Sym2 V → ℝ} {R : V → V → Prop} {ℓ : ℝ}
    (hw : ∀ x y, R x y → ℓ ≤ w s(x, y)) : ∀ l : List V, l ≠ [] → l.IsChain R →
      ℓ * ((l.length : ℝ) - 1) ≤ walkWeight w l
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp [walkWeight]
  | a :: b :: l, _, hc => by
    rw [List.isChain_cons_cons] at hc
    have h1 := length_le_walkWeight hw (b :: l) (by simp) hc.2
    have h2 := hw a b hc.1
    simp only [walkWeight, List.length_cons] at h1 ⊢
    push_cast at h1 ⊢
    linarith

/-- Two weight functions that agree on the moves of a walk give it the same weight. -/
theorem walkWeight_congr {w d : Sym2 V → ℝ} {R : V → V → Prop}
    (hw : ∀ x y, R x y → w s(x, y) = d s(x, y)) : ∀ l : List V, l.IsChain R →
      walkWeight w l = walkWeight d l
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: l, hc => by
    rw [List.isChain_cons_cons] at hc
    simp only [walkWeight]
    rw [hw a b hc.1, walkWeight_congr hw (b :: l) hc.2]

/-- **Shortcuts do not cost more**: under the triangle inequality, leaving out nodes of a walk
after its first node does not increase its weight. -/
theorem walkWeight_sublist {d : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ d e)
    (htri : ∀ x y z, d s(x, z) ≤ d s(x, y) + d s(y, z)) {l₁ l₂ : List V}
    (h : l₁.Sublist l₂) : ∀ x, walkWeight d (x :: l₁) ≤ walkWeight d (x :: l₂) := by
  induction h with
  | slnil => intro x; exact le_rfl
  | @cons l₁ l₂ a h ih =>
    intro x
    refine (ih x).trans ?_
    cases l₂ with
    | nil => simp [walkWeight, h0]
    | cons z l =>
      simp only [walkWeight]
      linarith [htri x a z]
  | @cons_cons l₁ l₂ a h ih =>
    intro x
    simp only [walkWeight]
    linarith [ih a]

end Walks

/-! ## The comparison of Theorem 6 -/

section Compare

variable {V : Type} [DecidableEq V]

/-- **Forward and backward moves of an offline walk** ([Gehnen2025Graph], proof of Theorem 6,
p. 11).  `r` is the order in which the algorithm visits the nodes and `α x` what it pays when it
leaves `x`.  A forward move is charged to its tail (`F`), a backward move to its head (`B`). -/
theorem forward_backward {d : Sym2 V → ℝ} {α : V → ℝ} {r : V → ℕ} {ℓ : ℝ} {S : V → Prop}
    (hr : ∀ x y, S x → S y → x ≠ y → r x < r y → α x ≤ d s(x, y))
    (hinj : ∀ x y, S x → S y → x ≠ y → r x ≠ r y)
    (hlow : ∀ x y, x ≠ y → ℓ ≤ d s(x, y)) :
    ∀ (l : List V) (x : V), (x :: l).Nodup → (∀ z ∈ x :: l, S z) →
      ∃ F B : Finset V, F ⊆ (x :: l).toFinset ∧ B ⊆ l.toFinset ∧
        F.card + B.card = l.length ∧
        ∑ z ∈ F, α z + ((l.length : ℝ) - F.card) * ℓ ≤ walkWeight d (x :: l) ∧
        ∑ z ∈ B, α z + ((l.length : ℝ) - B.card) * ℓ ≤ walkWeight d (x :: l) := by
  intro l
  induction l with
  | nil => intro x _ _; exact ⟨∅, ∅, by simp, by simp, by simp, by simp [walkWeight],
      by simp [walkWeight]⟩
  | cons y l ih =>
    intro x hnd hS
    have hxn : x ∉ y :: l := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    have hyn : y ∉ l := (List.nodup_cons.1 hnd').1
    have hxy : x ≠ y := fun h => hxn (by simp [h])
    obtain ⟨F, B, hF, hB, hc, h1, h2⟩ := ih y hnd' (fun z hz => hS z (List.mem_cons_of_mem _ hz))
    have hSx := hS x (by simp)
    have hSy := hS y (by simp)
    have hl := hlow x y hxy
    rcases lt_or_gt_of_ne (hinj x y hSx hSy hxy) with h | h
    · have hxF : x ∉ F := fun hx => hxn (List.mem_toFinset.1 (hF hx))
      have ha := hr x y hSx hSy hxy h
      refine ⟨insert x F, B, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert _ hF
      · rw [List.toFinset_cons]; exact hB.trans (Finset.subset_insert _ _)
      · rw [Finset.card_insert_of_notMem hxF, List.length_cons]; omega
      · rw [Finset.card_insert_of_notMem hxF, Finset.sum_insert hxF]
        simp only [walkWeight, List.length_cons]
        push_cast
        linarith
      · simp only [walkWeight, List.length_cons]
        push_cast
        linarith
    · have hyB : y ∉ B := fun hy => hyn (List.mem_toFinset.1 (hB hy))
      have ha := hr y x hSy hSx hxy.symm h
      rw [Sym2.eq_swap] at ha
      refine ⟨F, insert y B, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.toFinset_cons (a := x)]; exact hF.trans (Finset.subset_insert _ _)
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert _ hB
      · rw [Finset.card_insert_of_notMem hyB, List.length_cons]; omega
      · simp only [walkWeight, List.length_cons]
        push_cast
        linarith
      · rw [Finset.card_insert_of_notMem hyB, Finset.sum_insert hyB]
        simp only [walkWeight, List.length_cons]
        push_cast
        linarith

/-- **Half of the algorithm's moves are paid by the offline walk** `s, R, t`: a set `C` of at
least half of the nodes other than `t` whose payments are covered move by move.  The move into
`t` is never charged, since the algorithm avoids `t`; the first move, which leaves `s`, is
forward and is added to both sides, so that the count still reaches one half. -/
theorem half_charged [Fintype V] {d : Sym2 V → ℝ} {α : V → ℝ} {r : V → ℕ} {ℓ : ℝ} {s t : V}
    (hst : s ≠ t)
    (hr : ∀ x y, x ≠ t → y ≠ t → x ≠ y → r x < r y → α x ≤ d s(x, y))
    (hinj : ∀ x y, x ≠ t → y ≠ t → x ≠ y → r x ≠ r y)
    (hfirst : ∀ z, z ≠ s → z ≠ t → r s < r z)
    (hlow : ∀ x y, x ≠ y → ℓ ≤ d s(x, y))
    (htwo : (∀ z, z = s ∨ z = t) → α s ≤ d s(s, t))
    (R : List V) (hnd : R.Nodup) (hs : s ∉ R) (ht : t ∉ R)
    (hall : ∀ z, z ≠ s → z ≠ t → z ∈ R) :
    ∃ C ⊆ Finset.univ.erase t, (Finset.univ.erase t).card ≤ 2 * C.card ∧
      ∑ z ∈ C, α z + (((Finset.univ.erase t).card : ℝ) - C.card) * ℓ ≤
        walkWeight d (s :: (R ++ [t])) := by
  have hE : Finset.univ.erase t = insert s R.toFinset := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, List.mem_toFinset]
    constructor
    · intro hz
      by_cases h : z = s
      · exact Or.inl h
      · exact Or.inr (hall z h hz)
    · rintro (rfl | h)
      · exact hst
      · rintro rfl; exact ht h
  have hN : (Finset.univ.erase t).card = R.length + 1 := by
    rw [hE, Finset.card_insert_of_notMem (by simpa using hs), List.toFinset_card_of_nodup hnd]
  rw [hN]
  cases R with
  | nil =>
    refine ⟨{s}, by simpa using hst, by simp, ?_⟩
    have := htwo (fun z => by
      by_contra hz
      push Not at hz
      simpa using hall z hz.1 hz.2)
    simpa [walkWeight] using this
  | cons x l =>
    have hxs : s ≠ x := fun h => hs (by simp [h])
    have hxt : x ≠ t := fun h => ht (by simp [h])
    obtain ⟨F, B, hF, hB, hc, h1, h2⟩ := forward_backward (S := fun z => z ≠ t) hr hinj hlow l x hnd
      (fun z hz h => ht (h ▸ hz))
    have hB' : B ⊆ (x :: l).toFinset := by
      rw [List.toFinset_cons]; exact hB.trans (Finset.subset_insert _ _)
    have hsF : s ∉ F := fun h => hs (List.mem_toFinset.1 (hF h))
    have hsB : s ∉ B := fun h => hs (List.mem_toFinset.1 (hB' h))
    have hfst := hr s x hst hxt hxs (hfirst x hxs.symm hxt)
    have hW : walkWeight d (x :: l) + ℓ ≤ walkWeight d ((x :: l) ++ [t]) := by
      have hne : x :: l ≠ [] := by simp
      have hdl := List.dropLast_append_getLast hne
      have hlast : (x :: l).getLast hne ≠ t := fun h => ht (h ▸ List.getLast_mem hne)
      have := walkWeight_snoc d (x :: l).dropLast ((x :: l).getLast hne) t
      rw [hdl] at this
      linarith [hlow _ _ hlast]
    have hW' : walkWeight d (s :: ((x :: l) ++ [t])) =
        d s(s, x) + walkWeight d ((x :: l) ++ [t]) := rfl
    rw [hW']
    simp only [List.length_cons]
    rcases le_total B.card F.card with h | h
    · refine ⟨insert s F, ?_, ?_, ?_⟩
      · rw [hE]; exact Finset.insert_subset_insert _ hF
      · rw [Finset.card_insert_of_notMem hsF]; omega
      · rw [Finset.card_insert_of_notMem hsF, Finset.sum_insert hsF]
        push_cast
        linarith
    · refine ⟨insert s B, ?_, ?_, ?_⟩
      · rw [hE]; exact Finset.insert_subset_insert _ hB'
      · rw [Finset.card_insert_of_notMem hsB]; omega
      · rw [Finset.card_insert_of_notMem hsB, Finset.sum_insert hsB]
        push_cast
        linarith

/-- **The ratio computation of Theorem 6** (p. 11): if half of the moves are covered and every
move weighs between `ℓ` and `θℓ`, twice the algorithm's weight is at most `1 + θ` times the
weight of the offline walk. -/
theorem ratio_of_half {E C : Finset V} {α : V → ℝ} {ℓ θ W : ℝ} (hθ : 1 ≤ θ) (hℓ : 0 ≤ ℓ)
    (hα : ∀ z ∈ E, ℓ ≤ α z ∧ α z ≤ θ * ℓ) (hC : C ⊆ E) (hcard : E.card ≤ 2 * C.card)
    (hW : ∑ z ∈ C, α z + ((E.card : ℝ) - C.card) * ℓ ≤ W) :
    2 * ∑ z ∈ E, α z ≤ (1 + θ) * W := by
  have h1 : (C.card : ℝ) * ℓ ≤ ∑ z ∈ C, α z := by
    have := Finset.card_nsmul_le_sum C α ℓ (fun z hz => (hα z (hC hz)).1)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ z ∈ E \ C, α z ≤ ((E.card : ℝ) - C.card) * (θ * ℓ) := by
    have := Finset.sum_le_card_nsmul (E \ C) α (θ * ℓ)
      (fun z hz => (hα z (Finset.mem_sdiff.1 hz).1).2)
    rw [Finset.card_sdiff_of_subset hC, nsmul_eq_mul, Nat.cast_sub (Finset.card_le_card hC)] at this
    exact this
  have h3 := Finset.sum_sdiff (f := α) hC
  have h4 : ((E.card : ℝ) - C.card) * ℓ ≤ C.card * ℓ := by
    have : (E.card : ℝ) ≤ 2 * C.card := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right (by linarith) hℓ
  have h5 := mul_le_mul_of_nonneg_left hW (by linarith : (0 : ℝ) ≤ 1 + θ)
  have h6 : 0 ≤ (θ - 1) * (∑ z ∈ C, α z - ((E.card : ℝ) - C.card) * ℓ) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Order and payments of a nearest-node walk** that ends at `t`: `r` is the order of the
visits, `α z` the weight of the move that leaves `z`. -/
theorem order_and_payments {d : Sym2 V → ℝ} {t : V} : ∀ (l : List V) (x : V),
    (x :: l).Nodup → (x :: l).getLast? = some t →
    (∀ l₁ a b l₂, x :: l = l₁ ++ a :: b :: l₂ → ∀ z ∈ l₂, z ≠ t → d s(a, b) ≤ d s(a, z)) →
    ∃ (α : V → ℝ) (r : V → ℕ),
      walkWeight d (x :: l) = ∑ z ∈ (x :: l).toFinset.erase t, α z ∧
      (∀ z ∈ x :: l, z ≠ t → ∃ y, y ≠ z ∧ α z = d s(z, y)) ∧
      (∀ z ∈ x :: l, ∀ z' ∈ x :: l, z ≠ t → z' ≠ t → z ≠ z' → r z < r z' →
        α z ≤ d s(z, z')) ∧
      (∀ z ∈ x :: l, ∀ z' ∈ x :: l, z ≠ z' → r z ≠ r z') ∧
      ∀ z ∈ l, r x < r z := by
  intro l
  induction l with
  | nil =>
    intro x _ hlast _
    obtain rfl : x = t := by simpa using hlast
    refine ⟨fun _ => 0, fun _ => 0, by simp [walkWeight], ?_, ?_, ?_, by simp⟩
    · intro z hz h; exact absurd (by simpa using hz) h
    · intro z hz z' _ h; exact absurd (by simpa using hz) h
    · intro z hz z' hz' h
      simp only [List.mem_singleton] at hz hz'
      exact absurd (hz.trans hz'.symm) h
  | cons y l ih =>
    intro x hnd hlast hg
    have hxn : x ∉ y :: l := (List.nodup_cons.1 hnd).1
    have hnd' := (List.nodup_cons.1 hnd).2
    have hlast' : (y :: l).getLast? = some t := by
      rwa [List.getLast?_cons_cons] at hlast
    have hxt : x ≠ t := by
      rintro rfl
      exact hxn (List.mem_of_getLast? hlast')
    have hxy : x ≠ y := fun h => hxn (by simp [h])
    obtain ⟨α, r, h1, h2, h3, h4, h5⟩ := ih y hnd' hlast'
      (fun l₁ a b l₂ h => hg (x :: l₁) a b l₂ (by rw [h]; rfl))
    have hne : ∀ z ∈ y :: l, z ≠ x := fun z hz h => hxn (h ▸ hz)
    refine ⟨fun z => if z = x then d s(x, y) else α z, fun z => if z = x then 0 else r z + 1,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hx' : x ∉ (y :: l).toFinset.erase t := fun h =>
        hxn (List.mem_toFinset.1 (Finset.mem_of_mem_erase h))
      rw [List.toFinset_cons (a := x), Finset.erase_insert_of_ne hxt, Finset.sum_insert hx']
      have : ∑ z ∈ (y :: l).toFinset.erase t, (if z = x then d s(x, y) else α z) =
          ∑ z ∈ (y :: l).toFinset.erase t, α z :=
        Finset.sum_congr rfl (fun z hz =>
          ite_eq_right (hne z (List.mem_toFinset.1 (Finset.mem_of_mem_erase hz))))
      rw [this, ← h1, ite_eq_left rfl]
      rfl
    · intro z hz hzt
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨y, hxy.symm, ite_eq_left rfl⟩
      · obtain ⟨y', hy', h⟩ := h2 z hz hzt
        exact ⟨y', hy', by simp only [ite_eq_right (hne z hz)]; exact h⟩
    · intro z hz z' hz' hzt hzt' hzz hlt
      rcases List.mem_cons.1 hz with rfl | hz
      · rcases List.mem_cons.1 hz' with rfl | hz'
        · exact absurd rfl hzz
        · simp only [ite_true]
          rcases List.mem_cons.1 hz' with rfl | hz'
          · exact le_rfl
          · exact hg [] z y l rfl z' hz' hzt'
      · rcases List.mem_cons.1 hz' with rfl | hz'
        · simp at hlt
        · simp only [ite_eq_right (hne z hz), ite_eq_right (hne z' hz')] at hlt ⊢
          exact h3 z hz z' hz' hzt hzt' hzz (by omega)
    · intro z hz z' hz' hzz
      rcases List.mem_cons.1 hz with rfl | hz
      · rcases List.mem_cons.1 hz' with rfl | hz'
        · exact absurd rfl hzz
        · simp [ite_eq_right (hne z' hz')]
      · rcases List.mem_cons.1 hz' with rfl | hz'
        · simp [show z ≠ z' from hzz]
        · simp only [ite_eq_right (hne z hz), ite_eq_right (hne z' hz')]
          have := h4 z hz z' hz' hzz
          omega
    · intro z hz
      simp [ite_eq_right (hne z hz)]

end Compare

/-! ## The adaptive exploration algorithm on complete graphs -/

open Classical in
/-- **The adaptive exploration algorithm on a complete graph**, by the rule of Lemma 7 (p. 10): go
to the node that is cheapest to reach among the unvisited nodes other than `t`; when only `t` is
left, go to `t`.  Only revealed weights are read. -/
noncomputable def adaptive : Algorithm where
  next K v :=
    if h : (Finset.univ.filter fun x => x ∉ v.walk ∧ x ≠ K.t).Nonempty then
      Classical.choose (Finset.exists_min_image _
        (fun x => (v.revealed s(v.walk.getLastD K.s, x)).getD 0) h)
    else K.t

/-- The current node of a nonempty walk is on the walk. -/
theorem getLastD_mem {V : Type} {h : List V} (hne : h ≠ []) (s : V) : h.getLastD s ∈ h := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact List.getLast_mem hne

/-- The choice of the algorithm, in terms of the true weights. -/
theorem adaptive_next (I : Instance) (h : List (Fin I.known.n)) (hne : h ≠ [])
    (ht : I.known.t ∉ h) :
    adaptive.next I.known (view I h) ∉ h ∧
      (∀ z, z ∉ h → z ≠ I.known.t →
        I.w s(h.getLastD I.known.s, adaptive.next I.known (view I h)) ≤
          I.w s(h.getLastD I.known.s, z)) ∧
      (adaptive.next I.known (view I h) = I.known.t → ∀ z, z ∉ h → z = I.known.t) := by
  classical
  have hrev : ∀ x, ((view I h).revealed s((view I h).walk.getLastD I.known.s, x)).getD 0 =
      I.w s(h.getLastD I.known.s, x) := by
    intro x
    show (revealed I h s(h.getLastD I.known.s, x)).getD 0 = _
    unfold revealed
    rw [ite_eq_left ⟨_, getLastD_mem hne I.known.s, by simp⟩]
    rfl
  by_cases hU : (Finset.univ.filter fun x => x ∉ (view I h).walk ∧ x ≠ I.known.t).Nonempty
  · have hdef : adaptive.next I.known (view I h) = Classical.choose (Finset.exists_min_image _
        (fun x => ((view I h).revealed s((view I h).walk.getLastD I.known.s, x)).getD 0) hU) := by
      simp only [adaptive]
      rw [dite_eq_left hU]
    have hspec := Classical.choose_spec (Finset.exists_min_image _
        (fun x => ((view I h).revealed s((view I h).walk.getLastD I.known.s, x)).getD 0) hU)
    rw [← hdef] at hspec
    obtain ⟨hm, hmin⟩ := hspec
    have hm' := (Finset.mem_filter.1 hm).2
    refine ⟨hm'.1, ?_, fun he => absurd he hm'.2⟩
    intro z hz hzt
    have := hmin z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz, hzt⟩)
    simpa only [hrev] using this
  · have hdef : adaptive.next I.known (view I h) = I.known.t := by
      simp only [adaptive]
      rw [dite_eq_right hU]
    have hall : ∀ z, z ∉ h → z = I.known.t := by
      intro z hz
      by_contra hzt
      exact hU ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz, hzt⟩⟩
    rw [hdef]
    exact ⟨ht, fun z hz hzt => absurd (hall z hz) hzt, fun _ => hall⟩

/-- **The invariant of Lemma 7**: the walk starts at `s`, repeats no node, and every move goes to a
cheapest node among those not visited before it (other than `t`). -/
structure NearestWalk (I : Instance) (h : List (Fin I.known.n)) : Prop where
  head : h.head? = some I.known.s
  nodup : h.Nodup
  greedy : ∀ l₁ a b l₂, h = l₁ ++ a :: b :: l₂ → ∀ z, z ∉ l₁ → z ≠ a → z ≠ b →
    z ≠ I.known.t → I.w s(a, b) ≤ I.w s(a, z)

/-- One step of the algorithm before it reaches `t`. -/
theorem adaptive_step (I : Instance) (hG : I.known.G = ⊤) (k : ℕ)
    (hI : NearestWalk I (run adaptive I k)) (ht : I.known.t ∉ run adaptive I k) :
    NearestWalk I (run adaptive I (k + 1)) ∧
      (run adaptive I (k + 1)).length = (run adaptive I k).length + 1 ∧
      (I.known.t ∈ run adaptive I (k + 1) → Done I.known (run adaptive I (k + 1))) := by
  have hne : run adaptive I k ≠ [] := by
    intro h; have := hI.head; simp [h] at this
  obtain ⟨h1, h2, h3⟩ := adaptive_next I _ hne ht
  have hmem := getLastD_mem hne I.known.s
  have hrun : run adaptive I (k + 1) =
      run adaptive I k ++ [adaptive.next I.known (view I (run adaptive I k))] := by
    simp only [run]
    rw [ite_eq_left]
    rw [hG, SimpleGraph.top_adj]
    exact fun h => h1 (h ▸ hmem)
  rw [hrun]
  generalize run adaptive I k = h at *
  generalize adaptive.next I.known (view I h) = v at *
  refine ⟨⟨?_, ?_, ?_⟩, by simp, ?_⟩
  · rw [List.head?_append, hI.head]; rfl
  · exact List.nodup_append.2 ⟨hI.nodup, by simp, by
      intro a ha b hb
      obtain rfl : b = v := by simpa using hb
      exact fun h => h1 (h ▸ ha)⟩
  · intro l₁ a b l₂ he z hz hza hzb hzt
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨l', c, rfl⟩
    · have he' : h ++ [v] = (l₁ ++ [a]) ++ [b] := by rw [he]; simp
      obtain ⟨hh, hv⟩ := List.append_inj' he' rfl
      obtain rfl : v = b := by simpa using hv
      have hl : h.getLastD I.known.s = a := by rw [hh]; simp
      rw [hl] at h2
      exact h2 z (by rw [hh]; simp [hz, hza]) hzt
    · have he' : h ++ [v] = (l₁ ++ a :: b :: l') ++ [c] := by rw [he]; simp
      obtain ⟨hh, -⟩ := List.append_inj' he' rfl
      exact hI.greedy l₁ a b l' hh z hz hza hzb hzt
  · intro hm
    have hv : v = I.known.t := by
      rcases List.mem_append.1 hm with h' | h'
      · exact absurd h' ht
      · exact (by simpa using h' : I.known.t = v).symm
    refine ⟨by simp [hv], fun z => ?_⟩
    by_cases hz : z ∈ h
    · exact List.mem_append_left _ hz
    · rw [h3 hv z hz, hv]; simp

/-- Until the exploration is over the walk is a nearest-node walk that avoids `t`. -/
theorem adaptive_inv (I : Instance) (hG : I.known.G = ⊤) : ∀ k,
    (∀ j ≤ k, ¬ Done I.known (run adaptive I j)) →
      NearestWalk I (run adaptive I k) ∧ I.known.t ∉ run adaptive I k ∧
        (run adaptive I k).length = k + 1
  | 0, _ => by
    refine ⟨⟨rfl, by simp [run], ?_⟩, by simpa [run] using I.known.s_ne_t.symm, rfl⟩
    intro l₁ a b l₂ h
    have := congrArg List.length h
    simp [run] at this
    omega
  | k + 1, hk => by
    obtain ⟨h1, h2, h3⟩ := adaptive_inv I hG k (fun j hj => hk j (by omega))
    obtain ⟨g1, g2, g3⟩ := adaptive_step I hG k h1 h2
    exact ⟨g1, fun h => hk (k + 1) le_rfl (g3 h), by omega⟩

/-- **The algorithm explores every complete graph.** -/
theorem adaptive_solves (I : Instance) (hG : I.known.G = ⊤) : Solves adaptive I := by
  by_contra h
  have h' : ∀ j, ¬ Done I.known (run adaptive I j) := fun j hj => h ⟨j, hj⟩
  obtain ⟨h1, -, h3⟩ := adaptive_inv I hG I.known.n (fun j _ => h' j)
  have := h1.nodup.length_le_card
  rw [h3, Fintype.card_fin] at this
  omega

/-- The travelled weight is the weight of a complete nearest-node walk from `s` to `t`. -/
theorem adaptive_travelled (I : Instance) (hG : I.known.G = ⊤) :
    ∃ H, NearestWalk I H ∧ Done I.known H ∧ travelled adaptive I = walkWeight I.w H := by
  classical
  have hs : ∃ k, Done I.known (run adaptive I k) := adaptive_solves I hG
  have hspec := Nat.find_spec hs
  refine ⟨run adaptive I (Nat.find hs), ?_, hspec, ?_⟩
  · rcases hk : Nat.find hs with _ | m
    · exact (by
        rw [hk] at hspec
        exact absurd (by simpa [run] using hspec.1) I.known.s_ne_t)
    · obtain ⟨h1, h2, -⟩ := adaptive_inv I hG m (fun j hj => Nat.find_min hs (by omega))
      exact (adaptive_step I hG m h1 h2).1
  · unfold travelled
    rw [dite_eq_left hs]

/-- An offline walk exists. -/
theorem tours_nonempty (I : Instance) :
    (walkWeight I.w '' {P | IsTour I.known P}).Nonempty :=
  ⟨_, I.known.tour, I.known.tour_spec, rfl⟩

/-- The offline optimum is at least the least weight `ℓ > 0` of an edge. -/
theorem le_opt (I : Instance) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hw : ∀ x y, I.known.G.Adj x y → ℓ ≤ I.w s(x, y)) : ℓ ≤ opt I := by
  refine le_csInf (tours_nonempty I) ?_
  rintro _ ⟨P, ⟨hs, ht, hc, -⟩, rfl⟩
  have hne : P ≠ [] := by rintro rfl; simp at hs
  have h1 := length_le_walkWeight hw P hne hc
  have h2 : 2 ≤ P.length := by
    match P, hs, ht with
    | [a], hs, ht =>
      simp at hs ht
      exact absurd (hs.symm.trans ht) I.known.s_ne_t
    | a :: b :: l, _, _ => simp
  have h3 : (2 : ℝ) ≤ P.length := by exact_mod_cast h2
  nlinarith

/-- **Theorem 6 and Corollary 8** ([Gehnen2025Graph], pp. 10–11): on a complete graph with one
uniform announced interval and `ϑ < 2`, the adaptive exploration algorithm has competitive ratio at
most `(1 + ϑ)/2`. -/
theorem adaptive_ratio_le (I : Instance) (hU : I.known.UniformComplete)
    (hq : I.known.vartheta < 2) : ratio adaptive I ≤ (1 + I.known.vartheta) / 2 := by
  classical
  obtain ⟨hG, ℓ, θ, hu⟩ := hU
  have hedge : ∀ x y : Fin I.known.n, x ≠ y → s(x, y) ∈ I.known.G.edgeSet := by
    intro x y h; rw [hG]; simpa using h
  have he := hedge _ _ I.known.s_ne_t
  have hvar : I.known.vartheta = θ := I.known.vartheta_of_uniform hu he
  rw [hvar] at hq ⊢
  have hℓ : 0 < ℓ := (hu _ he).1 ▸ I.known.lo_pos _ he
  have hθ : 1 ≤ θ := by
    have := I.known.lo_le_hi _ he
    rw [(hu _ he).1, (hu _ he).2] at this
    by_contra h
    push Not at h
    nlinarith
  have hw : ∀ x y, x ≠ y → ℓ ≤ I.w s(x, y) ∧ I.w s(x, y) ≤ θ * ℓ := by
    intro x y h
    have := I.w_mem _ (hedge x y h)
    rwa [(hu _ (hedge x y h)).1, (hu _ (hedge x y h)).2] at this
  let d : Sym2 (Fin I.known.n) → ℝ := fun e => if e.IsDiag then 0 else I.w e
  have hd : ∀ x y, x ≠ y → I.w s(x, y) = d s(x, y) := by
    intro x y h
    simp [d, h]
  have hdd : ∀ x, d s(x, x) = 0 := by intro x; simp [d]
  have h0 : ∀ e, 0 ≤ d e := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      by_cases h : x = y
      · rw [h, hdd]
      · rw [← hd x y h]; linarith [(hw x y h).1]
  have hlow : ∀ x y, x ≠ y → ℓ ≤ d s(x, y) := fun x y h => hd x y h ▸ (hw x y h).1
  have htri : ∀ x y z, d s(x, z) ≤ d s(x, y) + d s(y, z) := by
    intro x y z
    by_cases h1 : x = z
    · rw [h1, hdd]; exact add_nonneg (h0 _) (h0 _)
    by_cases h2 : x = y
    · rw [h2, hdd]; linarith
    by_cases h3 : y = z
    · rw [h3, hdd]; linarith
    have := (hw x z h1).2
    rw [hd x z h1] at this
    nlinarith [hlow x y h2, hlow y z h3]
  obtain ⟨H, hH, ⟨hlast, hall⟩, htr⟩ := adaptive_travelled I hG
  have hchain : H.IsChain (· ≠ ·) := List.Pairwise.isChain hH.nodup
  rw [walkWeight_congr hd H hchain] at htr
  obtain ⟨l, rfl⟩ : ∃ l, H = I.known.s :: l := by
    have := hH.head
    cases H with
    | nil => simp at this
    | cons a l => exact ⟨l, by simpa using this⟩
  have hlast' : (I.known.s :: l).getLast? = some I.known.t := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)] at hlast
    rw [List.getLast?_eq_some_getLast (by simp)]
    exact congrArg some hlast
  obtain ⟨α, r, a1, a2, a3, a4, a5⟩ := order_and_payments (d := d) l I.known.s hH.nodup hlast' (by
    intro l₁ a b l₂ h z hz hzt
    have hnd := hH.nodup
    rw [h] at hnd
    have hnd2 := List.nodup_append.1 hnd
    have hab := List.nodup_cons.1 hnd2.2.1
    have hb := List.nodup_cons.1 hab.2
    have e1 : a ≠ b := fun h => hab.1 (by simp [h])
    have e2 : a ≠ z := fun h => hab.1 (by simp [h, hz])
    have e3 : z ≠ b := fun h => hb.1 (h ▸ hz)
    rw [← hd a b e1, ← hd a z e2]
    exact hH.greedy l₁ a b l₂ h z
      (fun hz' => hnd2.2.2 z hz' z (by simp [hz]) rfl) e2.symm e3 hzt)
  have huniv : (I.known.s :: l).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hall v))
  rw [huniv] at a1
  have hαb : ∀ z ∈ Finset.univ.erase I.known.t, ℓ ≤ α z ∧ α z ≤ θ * ℓ := by
    intro z hz
    obtain ⟨y, hy, h⟩ := a2 z (hall z) (Finset.ne_of_mem_erase hz)
    rw [h, ← hd z y hy.symm]
    exact hw z y hy.symm
  have hkey : ∀ P, IsTour I.known P → 2 * travelled adaptive I ≤ (1 + θ) * walkWeight I.w P := by
    rintro P ⟨hs, ht, hc, hcov⟩
    rw [walkWeight_congr (R := I.known.G.Adj) (fun x y h => hd x y h.ne) P hc, htr, a1]
    obtain ⟨P', rfl⟩ : ∃ l, P = I.known.s :: l := by
      cases P with
      | nil => simp at hs
      | cons a l => exact ⟨l, by simpa using hs⟩
    have hP' : P' ≠ [] := by
      rintro rfl
      exact I.known.s_ne_t (by simpa using ht)
    have hPt : P'.getLast hP' = I.known.t := by
      rw [List.getLast?_cons, List.getLast?_eq_some_getLast hP'] at ht
      simpa using ht
    have hdl := List.dropLast_append_getLast hP'
    rw [hPt] at hdl
    set Q := P'.dropLast with hQ
    set R := (Q.filter (fun x => decide (x ≠ I.known.s ∧ x ≠ I.known.t))).dedup with hR
    have hsub : (R ++ [I.known.t]).Sublist P' := by
      rw [← hdl]
      exact ((List.dedup_sublist _).trans List.filter_sublist).append (List.Sublist.refl _)
    have hRmem : ∀ z, z ∈ R ↔ z ∈ Q ∧ z ≠ I.known.s ∧ z ≠ I.known.t := by
      intro z; rw [hR, List.mem_dedup, List.mem_filter]; simp
    obtain ⟨C, hC, hcard, hCW⟩ := half_charged (d := d) (α := α) (r := r) (ℓ := ℓ)
      I.known.s_ne_t
      (fun x y hx hy hxy => a3 x (hall x) y (hall y) hx hy hxy)
      (fun x y _ _ hxy => a4 x (hall x) y (hall y) hxy)
      (fun z hz _ => a5 z (by
        rcases List.mem_cons.1 (hall z) with h | h
        · exact absurd h hz
        · exact h))
      hlow
      (fun h => by
        obtain ⟨y, hy, h'⟩ := a2 I.known.s (hall _) I.known.s_ne_t
        rcases h y with rfl | rfl
        · exact absurd rfl hy
        · exact h'.le)
      R (List.nodup_dedup _) (fun h => ((hRmem _).1 h).2.1 rfl)
      (fun h => ((hRmem _).1 h).2.2 rfl)
      (fun z hz hzt => (hRmem z).2 ⟨by
        have := hcov z
        rw [← hdl] at this
        simpa [hz, hzt] using this, hz, hzt⟩)
    exact ratio_of_half hθ hℓ.le hαb hC hcard
      (hCW.trans (walkWeight_sublist h0 htri hsub I.known.s))
  have hopt : 0 < opt I :=
    hℓ.trans_le (le_opt I hℓ.le (fun x y h => (hw x y h.ne).1))
  have hle : 2 * travelled adaptive I / (1 + θ) ≤ opt I := by
    refine le_csInf (tours_nonempty I) ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [div_le_iff₀ (by linarith)]
    linarith [hkey P hP]
  rw [div_le_iff₀ (by linarith)] at hle
  unfold ratio
  rw [div_le_iff₀ hopt]
  linarith

/-! ## The adversary of Theorem 10 -/

/-- One step of any algorithm: it stays, or it moves along an edge. -/
theorem run_succ_cases (A : Algorithm) (I : Instance) (k : ℕ) :
    run A I (k + 1) = run A I k ∨
      ∃ v, I.known.G.Adj ((run A I k).getLastD I.known.s) v ∧
        run A I (k + 1) = run A I k ++ [v] := by
  simp only [run]
  split_ifs with h
  · exact Or.inr ⟨_, h, rfl⟩
  · exact Or.inl rfl

/-- The walk always contains its start node. -/
theorem run_ne_nil (A : Algorithm) (I : Instance) : ∀ k, run A I k ≠ []
  | 0 => by simp [run]
  | k + 1 => by
    rcases run_succ_cases A I k with h | ⟨v, -, h⟩
    · rw [h]; exact run_ne_nil A I k
    · rw [h]; simp

/-- Consecutive nodes of the walk are neighbours. -/
theorem run_isChain (A : Algorithm) (I : Instance) : ∀ k, (run A I k).IsChain I.known.G.Adj
  | 0 => by simp [run]
  | k + 1 => by
    rcases run_succ_cases A I k with h | ⟨v, hv, h⟩
    · rw [h]; exact run_isChain A I k
    · rw [h, List.isChain_append]
      refine ⟨run_isChain A I k, by simp, ?_⟩
      intro x hx y hy
      obtain rfl : v = y := by simpa using hy
      rw [List.getLastD_eq_getLast?, Option.mem_def.1 hx] at hv
      exact hv

/-- A visited node stays visited after one step. -/
theorem run_subset_succ (A : Algorithm) (I : Instance) (k : ℕ) :
    run A I k ⊆ run A I (k + 1) := by
  intro x hx
  rcases run_succ_cases A I k with h | ⟨v, -, h⟩
  · rw [h]; exact hx
  · rw [h]; exact List.mem_append_left _ hx

/-- A visited node stays visited. -/
theorem run_subset (A : Algorithm) (I : Instance) {j k : ℕ} (h : j ≤ k) :
    run A I j ⊆ run A I k := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact fun x hx => run_subset_succ A I _ (ih hx)

/-- **Indistinguishability**: two instances with the same known data whose weights agree on every
edge at a visited node give the same walk. -/
theorem run_congr (A : Algorithm) (K : Known) (w₁ w₂ : Sym2 (Fin K.n) → ℝ)
    (m₁ : ∀ e ∈ K.G.edgeSet, K.lo e ≤ w₁ e ∧ w₁ e ≤ K.hi e)
    (m₂ : ∀ e ∈ K.G.edgeSet, K.lo e ≤ w₂ e ∧ w₂ e ≤ K.hi e) : ∀ j,
    (∀ e, (∃ x ∈ run A ⟨K, w₁, m₁⟩ j, x ∈ e) → w₁ e = w₂ e) →
      run A ⟨K, w₂, m₂⟩ j = run A ⟨K, w₁, m₁⟩ j
  | 0, _ => rfl
  | j + 1, h => by
    have hprev := run_congr A K w₁ w₂ m₁ m₂ j (fun e ⟨x, hx, hxe⟩ =>
      h e ⟨x, run_subset_succ A ⟨K, w₁, m₁⟩ j hx, hxe⟩)
    have hview : view ⟨K, w₂, m₂⟩ (run A ⟨K, w₁, m₁⟩ j) =
        view ⟨K, w₁, m₁⟩ (run A ⟨K, w₁, m₁⟩ j) := by
      unfold view
      congr 1
      funext e
      unfold revealed
      by_cases he : ∃ x ∈ run A ⟨K, w₁, m₁⟩ j, x ∈ e
      · obtain ⟨x, hx, hxe⟩ := he
        rw [ite_eq_left ⟨x, hx, hxe⟩, ite_eq_left ⟨x, hx, hxe⟩]
        exact congrArg some (h e ⟨x, run_subset_succ A ⟨K, w₁, m₁⟩ j hx, hxe⟩).symm
      · rw [ite_eq_right he, ite_eq_right he]
    simp only [run]
    rw [hprev, hview]

/-- The known data of Theorem 10: `K_{2k}`, uniform interval `[1, θ]`, distinct `s` and `t`. -/
noncomputable def hardKnown (θ : ℝ) (hθ : 1 ≤ θ) (k : ℕ) (hk : 1 ≤ k) : Known where
  n := 2 * k
  G := ⊤
  connected := by
    have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.connected_top
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := ⟨0, by omega⟩
  t := ⟨2 * k - 1, by omega⟩
  s_ne_t := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega

open Classical in
/-- **The weights of Theorem 10**: an edge at a node of `A` weighs `1`, every other edge `θ`. -/
noncomputable def hardWeight {V : Type} (θ : ℝ) (A : Finset V) (e : Sym2 V) : ℝ :=
  if ∃ x ∈ A, x ∈ e then 1 else θ

/-- The weights of Theorem 10 lie in the announced interval `[1, θ]`. -/
theorem hardWeight_mem {V : Type} {θ : ℝ} (hθ : 1 ≤ θ) (A : Finset V) (e : Sym2 V) :
    1 ≤ hardWeight θ A e ∧ hardWeight θ A e ≤ θ := by
  unfold hardWeight
  split_ifs
  · exact ⟨le_rfl, hθ⟩
  · exact ⟨hθ, le_rfl⟩

/-- An edge at a node of `A` weighs `1`. -/
theorem hardWeight_one {V : Type} (θ : ℝ) {A : Finset V} {x y : V} (h : x ∈ A ∨ y ∈ A) :
    hardWeight θ A s(x, y) = 1 := by
  unfold hardWeight
  refine ite_eq_left ?_
  rcases h with h | h
  · exact ⟨x, h, by simp⟩
  · exact ⟨y, h, by simp⟩

/-- An edge between two nodes outside `A` weighs `θ`. -/
theorem hardWeight_theta {V : Type} (θ : ℝ) {A : Finset V} {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    hardWeight θ A s(x, y) = θ := by
  unfold hardWeight
  refine ite_eq_right ?_
  rintro ⟨z, hz, hze⟩
  rcases Sym2.mem_iff.1 hze with rfl | rfl
  · exact hx hz
  · exact hy hz

/-- **The alternating offline walk** `b, a₁, b₁, a₂, b₂, …, s, t` uses only edges at nodes of `A`. -/
theorem alternating {V : Type} {w : Sym2 V → ℝ} {A : Finset V} {s t : V} (hs : s ∈ A)
    (hst : s ≠ t) (hw : ∀ x y, x ∈ A ∨ y ∈ A → w s(x, y) = 1) :
    ∀ (la lb : List V), la.length = lb.length → (∀ a ∈ la, a ∈ A) → (∀ b ∈ lb, b ∉ A) →
      ∀ b, b ∉ A → ∃ P : List V, walkWeight w (b :: P) = 2 * (la.length : ℝ) + 2 ∧
        (b :: P).IsChain (· ≠ ·) ∧ (b :: P).getLast? = some t ∧
        (∀ x ∈ la, x ∈ P) ∧ ∀ x ∈ lb, x ∈ P
  | [], [], _, _, _, b, hb => by
    refine ⟨[s, t], ?_, ?_, by simp, by simp, by simp⟩
    · simp only [walkWeight]
      rw [hw b s (Or.inr hs), hw s t (Or.inl hs)]
      norm_num
    · have : b ≠ s := fun h => hb (h ▸ hs)
      simp [this, hst]
  | a :: la, b' :: lb, hl, hA, hB, b, hb => by
    have ha := hA a (by simp)
    have hb' := hB b' (by simp)
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := alternating hs hst hw la lb (by simpa using hl)
      (fun x hx => hA x (by simp [hx])) (fun x hx => hB x (by simp [hx])) b' hb'
    refine ⟨a :: b' :: P, ?_, ?_, ?_, ?_, ?_⟩
    · have : walkWeight w (b :: a :: b' :: P) =
          w s(b, a) + (w s(a, b') + walkWeight w (b' :: P)) := rfl
      rw [this, h1, hw b a (Or.inr ha), hw a b' (Or.inl ha), List.length_cons]
      push_cast
      ring
    · rw [List.isChain_cons_cons, List.isChain_cons_cons]
      exact ⟨fun h => hb (h ▸ ha), fun h => hb' (h ▸ ha), h2⟩
    · rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact h3
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · simp [h4 x hx]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · simp [h5 x hx]

open Classical in
/-- **What the walk has paid once `A` is visited**: with `m` visited nodes the walk weighs at
least `k - 2 + (m - k) θ`, and `1` more when it stands in `A`.  A detour through `A` between two
nodes outside `A` costs `2 ≥ θ`, so it is not cheaper than the direct edge. -/
def Paid {V : Type} (θ : ℝ) (k : ℕ) (A : Finset V) (h : List V) : Prop :=
  (∀ x ∈ A, x ∈ h) ∧ ∃ l x, h = l ++ [x] ∧
    (k : ℝ) - 2 + ((h.toFinset.card : ℝ) - k) * θ + (if x ∈ A then 1 else 0) ≤
      walkWeight (hardWeight θ A) h

/-- One move keeps the lower bound `Paid`. -/
theorem Paid.move {V : Type} {θ : ℝ} (hθ : 1 ≤ θ) (hθ2 : θ ≤ 2) {k : ℕ} {A : Finset V}
    {h : List V} (hp : Paid θ k A h) (v : V) : Paid θ k A (h ++ [v]) := by
  classical
  obtain ⟨hA, l, x, rfl, hW⟩ := hp
  refine ⟨fun y hy => List.mem_append_left _ (hA y hy), l ++ [x], v, rfl, ?_⟩
  rw [walkWeight_snoc]
  have hins : ((l ++ [x]) ++ [v]).toFinset = insert v (l ++ [x]).toFinset := by
    ext z; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
    tauto
  have hw := (hardWeight_mem hθ A s(x, v)).1
  by_cases hvm : v ∈ l ++ [x]
  · have hc : ((l ++ [x]) ++ [v]).toFinset.card = (l ++ [x]).toFinset.card := by
      rw [hins, Finset.insert_eq_of_mem (List.mem_toFinset.2 hvm)]
    have e1 : (if v ∈ A then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have e2 : (0 : ℝ) ≤ if x ∈ A then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    convert (by linarith : (k : ℝ) - 2 + (((l ++ [x]).toFinset.card : ℝ) - k) * θ +
      (if v ∈ A then 1 else 0) ≤ walkWeight (hardWeight θ A) (l ++ [x]) +
        hardWeight θ A s(x, v)) using 5
    exact_mod_cast (by convert hc)
  · have hc : ((l ++ [x]) ++ [v]).toFinset.card = (l ++ [x]).toFinset.card + 1 := by
      rw [hins, Finset.card_insert_of_notMem (fun h => hvm (List.mem_toFinset.1 h))]
    have hvA : v ∉ A := fun h => hvm (hA v h)
    have e : (k : ℝ) - 2 + (((l ++ [x]).toFinset.card : ℝ) + 1 - k) * θ + 0 ≤
        walkWeight (hardWeight θ A) (l ++ [x]) + hardWeight θ A s(x, v) := by
      by_cases hxA : x ∈ A
      · rw [ite_eq_left hxA] at hW
        have hW' : (k : ℝ) - 2 + (((l ++ [x]).toFinset.card : ℝ) - k) * θ + 1 ≤
          walkWeight (hardWeight θ A) (l ++ [x]) := by convert hW
        linarith
      · rw [ite_eq_right hxA] at hW
        have hW' : (k : ℝ) - 2 + (((l ++ [x]).toFinset.card : ℝ) - k) * θ + 0 ≤
          walkWeight (hardWeight θ A) (l ++ [x]) := by convert hW
        rw [hardWeight_theta θ hxA hvA]
        linarith
    rw [ite_eq_right hvA]
    have hc' : (((l ++ [x]) ++ [v]).toFinset.card : ℝ) = ((l ++ [x]).toFinset.card : ℝ) + 1 := by
      exact_mod_cast hc
    convert e using 5

/-- **The adversary of Theorem 10** ([Gehnen2025Graph], p. 12): against every algorithm that
explores all complete graphs with uniform intervals there is an instance on `K_{2k}` with
interval `[1, θ]` on which it travels at least `k - 2 + kθ`, while the optimum is at most
`2k + 1`. -/
theorem adversary (alg : Algorithm)
    (hsol : ∀ I : Instance, I.known.UniformComplete → Solves alg I)
    (θ : ℝ) (hθ : 1 ≤ θ) (hθ2 : θ ≤ 2) (k : ℕ) (hk : 1 ≤ k) :
    ∃ I : Instance, I.known.UniformComplete ∧ I.known.vartheta = θ ∧
      (k : ℝ) - 2 + k * θ ≤ travelled alg I ∧ 1 ≤ opt I ∧ opt I ≤ 2 * k + 1 := by
  classical
  set K := hardKnown θ hθ k hk with hK
  have hmem : ∀ A : Finset (Fin K.n), ∀ e ∈ K.G.edgeSet,
      K.lo e ≤ hardWeight θ A e ∧ hardWeight θ A e ≤ K.hi e := fun A e _ => hardWeight_mem hθ A e
  have hUC : K.UniformComplete := ⟨rfl, 1, θ, fun _ _ => ⟨rfl, (mul_one θ).symm⟩⟩
  have hcardV : Fintype.card (Fin K.n) = 2 * k := Fintype.card_fin _
  let J : Finset (Fin K.n) → Instance := fun A => ⟨K, hardWeight θ A, hmem A⟩
  let visited : ℕ → Finset (Fin K.n) := fun j => List.toFinset (run alg (J Finset.univ) j)
  -- the first moment with `k` visited nodes when every weight is `1`
  have hex : ∃ j, k ≤ (visited j).card := by
    obtain ⟨j, -, hj⟩ := hsol (J Finset.univ) hUC
    refine ⟨j, ?_⟩
    have : visited j = Finset.univ :=
      Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hj v))
    rw [this, Finset.card_univ, hcardV]
    omega
  obtain ⟨m, hm⟩ : ∃ m, (visited m).card = k := by
    refine ⟨Nat.find hex, le_antisymm ?_ (Nat.find_spec hex)⟩
    rcases hf : Nat.find hex with _ | j
    · have : visited 0 = {K.s} := by simp [visited, run, J]
      rw [this]; simpa using hk
    · have h1 := Nat.find_min hex (m := j) (by omega)
      have h2 : (visited (j + 1)).card ≤ (visited j).card + 1 := by
        rcases run_succ_cases alg (J Finset.univ) j with h | ⟨v, -, h⟩
        · simp only [visited, h]; omega
        · have : visited (j + 1) ⊆ insert v (visited j) := by
            intro z hz
            simp only [visited, h, List.mem_toFinset, List.mem_append, List.mem_singleton,
              Finset.mem_insert] at hz ⊢
            tauto
          exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
      omega
  set A := visited m with hA
  have hrunm : run alg (J A) m = run alg (J Finset.univ) m := by
    refine run_congr alg K _ _ (hmem Finset.univ) (hmem A) m ?_
    rintro e ⟨x, hx, hxe⟩
    have hxA : x ∈ A := List.mem_toFinset.2 hx
    unfold hardWeight
    rw [ite_eq_left ⟨x, Finset.mem_univ _, hxe⟩, ite_eq_left ⟨x, hxA, hxe⟩]
  have hAm : List.toFinset (run alg (J A) m) = A := by rw [hrunm]
  have hsA : K.s ∈ A := by
    have : K.s ∈ run alg (J Finset.univ) 0 := by simp [run, J]
    exact List.mem_toFinset.2 (run_subset alg _ (Nat.zero_le m) this)
  have hw1 : ∀ x y, (J A).known.G.Adj x y → (1 : ℝ) ≤ (J A).w s(x, y) :=
    fun x y _ => (hardWeight_mem hθ A _).1
  -- the lower bound on the walk
  have hpaid : ∀ j, m ≤ j → Paid θ k A (run alg (J A) j) := by
    intro j hj
    induction hj with
    | refl =>
      have hne := run_ne_nil alg (J A) m
      refine ⟨fun x hx => List.mem_toFinset.1 (hAm.symm.subset hx), (run alg (J A) m).dropLast,
        (run alg (J A) m).getLast hne, (List.dropLast_append_getLast hne).symm, ?_⟩
      have h1 := length_le_walkWeight hw1 _ hne (run_isChain alg (J A) m)
      have h2 : k ≤ (run alg (J A) m).length := by
        exact (hm.symm.trans (congrArg Finset.card hAm.symm)).le.trans (List.toFinset_card_le _)
      have h3 : (k : ℝ) ≤ (run alg (J A) m).length := by exact_mod_cast h2
      have hc : (List.toFinset (run alg (J A) m)).card = k := by rw [hAm, hA, hm]
      have hl : (run alg (J A) m).getLast hne ∈ A := by
        exact hAm.subset (List.mem_toFinset.2 (List.getLast_mem hne))
      have h4 : (k : ℝ) - 2 + ((k : ℝ) - k) * θ + 1 ≤
          walkWeight (hardWeight θ A) (run alg (J A) m) := by
        have : (1 : ℝ) * (((run alg (J A) m).length : ℝ) - 1) ≤
          walkWeight (hardWeight θ A) (run alg (J A) m) := h1
        rw [sub_self, zero_mul]
        linarith
      rw [ite_eq_left hl]
      convert h4 using 5
      exact_mod_cast (by convert hc)
    | @step j _ ih =>
      rcases run_succ_cases alg (J A) j with h | ⟨v, -, h⟩
      · rw [h]; exact ih
      · rw [h]; exact ih.move hθ hθ2 v
  have hvar : K.vartheta = θ :=
    K.vartheta_of_uniform (ℓ := 1) (fun _ _ => ⟨rfl, (mul_one θ).symm⟩)
      (by rw [SimpleGraph.mem_edgeSet]; exact (SimpleGraph.top_adj _ _).2 K.s_ne_t)
  refine ⟨J A, hUC, hvar, ?_, le_opt (J A) zero_le_one hw1, ?_⟩
  · have hs : ∃ j, Done (J A).known (run alg (J A) j) := hsol (J A) hUC
    have htr : travelled alg (J A) = walkWeight (J A).w (run alg (J A) (Nat.find hs)) := by
      unfold travelled
      rw [dite_eq_left hs]
    rw [htr]
    have hdone := (Nat.find_spec hs).2
    generalize Nat.find hs = j at hdone
    have hfull : List.toFinset (run alg (J A) j) = Finset.univ :=
      Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hdone v))
    have hmj : m ≤ j := by
      by_contra hlt
      have hsub : (Finset.univ : Finset (Fin K.n)) ⊆ A := by
        intro v _
        rw [← hAm]
        exact List.mem_toFinset.2 (run_subset alg (J A) (by omega : j ≤ m) (hdone v))
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, hcardV, hm] at this
      omega
    obtain ⟨-, l, x, -, hW⟩ := hpaid j hmj
    have hc : (List.toFinset (run alg (J A) j)).card = 2 * k := by
      rw [hfull, Finset.card_univ, hcardV]
    have hc' : ((List.toFinset (run alg (J A) j)).card : ℝ) = 2 * k := by exact_mod_cast hc
    have e : (0 : ℝ) ≤ if x ∈ A then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have hW' : (k : ℝ) - 2 + (2 * (k : ℝ) - k) * θ + (if x ∈ A then (1 : ℝ) else 0) ≤
        walkWeight (hardWeight θ A) (run alg (J A) j) := by
      rw [← hc']; convert hW
    show _ ≤ walkWeight (hardWeight θ A) (run alg (J A) j)
    linarith
  · -- the alternating offline walk
    have hAc : (Aᶜ).toList.length = k := by
      rw [Finset.length_toList, Finset.card_compl, hcardV, hm]; omega
    obtain ⟨b, lb, hb⟩ : ∃ b lb, (Aᶜ).toList = b :: lb := by
      cases h : (Aᶜ).toList with
      | nil => rw [h] at hAc; simp at hAc; omega
      | cons b lb => exact ⟨b, lb, rfl⟩
    have hBn : ∀ x ∈ b :: lb, x ∉ A := by
      intro x hx
      rw [← hb, Finset.mem_toList, Finset.mem_compl] at hx
      exact hx
    have hla : (A.erase K.s).toList.length = lb.length := by
      rw [Finset.length_toList, Finset.card_erase_of_mem hsA, hm]
      rw [hb, List.length_cons] at hAc
      omega
    have hlb : (lb.length : ℝ) + 1 = k := by
      rw [hb, List.length_cons] at hAc
      exact_mod_cast hAc
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := alternating (w := hardWeight θ A) hsA K.s_ne_t
      (fun x y h => hardWeight_one θ h) (A.erase K.s).toList lb hla
      (fun a ha => Finset.mem_of_mem_erase (Finset.mem_toList.1 ha))
      (fun x hx => hBn x (by simp [hx])) b (hBn b (by simp))
    have htour : IsTour K (K.s :: b :: P) := by
      refine ⟨rfl, by rw [List.getLast?_cons_cons]; exact h3, ?_, ?_⟩
      · have : (K.s :: b :: P).IsChain (· ≠ ·) := by
          rw [List.isChain_cons_cons]
          exact ⟨fun h => hBn b (by simp) (h ▸ hsA), h2⟩
        exact this.imp (fun x y h => (SimpleGraph.top_adj x y).2 h)
      · intro v
        by_cases hvs : v = K.s
        · simp [hvs]
        by_cases hvA : v ∈ A
        · have := h4 v (Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hvs, hvA⟩))
          simp [this]
        · have : v ∈ b :: lb := by
            rw [← hb, Finset.mem_toList, Finset.mem_compl]; exact hvA
          rcases List.mem_cons.1 this with rfl | h
          · simp
          · simp [h5 v h]
    have hle : opt (J A) ≤ walkWeight (hardWeight θ A) (K.s :: b :: P) := by
      refine csInf_le ⟨0, ?_⟩ ⟨_, htour, rfl⟩
      rintro _ ⟨P', ⟨hs, -, hc, -⟩, rfl⟩
      have hne : P' ≠ [] := by rintro rfl; simp at hs
      have := length_le_walkWeight (R := K.G.Adj) (ℓ := 0)
        (fun x y h => zero_le_one.trans (hw1 x y h)) P' hne hc
      simpa using this
    have hW : walkWeight (hardWeight θ A) (K.s :: b :: P) =
        hardWeight θ A s(K.s, b) + walkWeight (hardWeight θ A) (b :: P) := rfl
    rw [hW, h1, hardWeight_one θ (Or.inl hsA), hla] at hle
    linarith

/-- **Theorem 10** ([Gehnen2025Graph], p. 12), as a supremum: every algorithm that explores all
complete graphs with uniform intervals has, for every `θ ∈ [1, 2]` and `ε > 0`, an instance with
`ϑ = θ` and competitive ratio at least `(1 + θ)/2 - ε`. -/
theorem ratio_ge (alg : Algorithm)
    (hsol : ∀ I : Instance, I.known.UniformComplete → Solves alg I)
    (θ : ℝ) (hθ : 1 ≤ θ) (hθ2 : θ ≤ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ I : Instance, I.known.UniformComplete ∧ I.known.vartheta = θ ∧
      (1 + θ) / 2 - ε ≤ ratio alg I := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk0 : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 2 / ε).trans hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  rw [div_lt_iff₀ hε] at hk
  obtain ⟨I, h1, h2, h3, h4, h5⟩ := adversary alg hsol θ hθ hθ2 k hk1
  refine ⟨I, h1, h2, ?_⟩
  unfold ratio
  rw [le_div_iff₀ (by linarith)]
  refine le_trans ?_ h3
  rcases le_total ((1 + θ) / 2 - ε) 0 with hc | hc
  · have := mul_nonpos_of_nonpos_of_nonneg hc (by linarith : (0 : ℝ) ≤ opt I)
    nlinarith
  · refine (mul_le_mul_of_nonneg_left h5 hc).trans ?_
    nlinarith

/-! ## The three rows -/

/-- **Row EC1** ([Gehnen2025Graph] Theorem 6, p. 10, and Corollary 8, p. 11): on complete graphs
with uniform announced weights and `ϑ < 2`, one algorithm explores every instance with
competitive ratio at most `(1 + ϑ)/2`. -/
theorem obligation_Gehnen2025Graph_estimates_complete_0 :
    Claims.online_exploration.obligation_Gehnen2025Graph_estimates_complete_0
      model_estimates_complete model_estimates_complete_assumptions := by
  refine obligation_Gehnen2025Graph_estimates_complete_0_at_model.2
    ⟨adaptive, trivial, trivial, trivial, ?_, ?_⟩
  · obtain ⟨w, hw, hq⟩ := model_estimates_complete_admitted_world 1 le_rfl
    exact ⟨w, hw _, by show model_estimates_complete.q w < 2; rw [hq]; norm_num⟩
  · intro w _ hq
    exact ⟨adaptive_solves w.1 w.2.1, adaptive_ratio_le w.1 w.2 hq⟩

/-- **Row EC2** ([Gehnen2025Graph] Theorem 10, p. 12): for `1 ≤ ϑ ≤ 2` no algorithm that explores
every instance has a competitive ratio below `(1 + ϑ)/2` (supremum over the instances with the
same `ϑ`). -/
theorem obligation_lb_Gehnen2025Graph_estimates_complete_0 :
    Claims.online_exploration.obligation_lb_Gehnen2025Graph_estimates_complete_0
      model_estimates_complete model_estimates_complete_assumptions := by
  refine obligation_lb_Gehnen2025Graph_estimates_complete_0_at_model.2 ?_
  intro alg hsol w₀ _ hD ε hε
  obtain ⟨I, h1, h2, h3⟩ := ratio_ge alg (fun I hI => hsol ⟨I, hI⟩ trivial) _ hD.1 hD.2 ε hε
  exact ⟨⟨I, h1⟩, trivial, h2, h3⟩

/-- **Row EC3** ([Gehnen2025Graph] Corollary 8 and Theorem 10, pp. 11–12): `(1 + ϑ)/2` is the exact
competitive ratio for `ϑ < 2`. -/
theorem obligation_optimal_time_estimates_complete :
    Claims.online_exploration.obligation_optimal_time_estimates_complete
      model_estimates_complete model_estimates_complete_assumptions := by
  refine obligation_optimal_time_estimates_complete_at_model.2
    ⟨obligation_Gehnen2025Graph_estimates_complete_0_at_model.1
      obligation_Gehnen2025Graph_estimates_complete_0, ?_⟩
  intro alg hsol w₀ hw₀ hD ε hε
  exact obligation_lb_Gehnen2025Graph_estimates_complete_0_at_model.1
    obligation_lb_Gehnen2025Graph_estimates_complete_0 alg hsol w₀ hw₀ ⟨hD.1, hD.2.le⟩ ε hε

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
