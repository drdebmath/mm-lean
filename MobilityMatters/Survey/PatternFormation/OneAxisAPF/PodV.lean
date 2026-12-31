module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodRule
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Algorithm Pod certificate: class 0 (LastFix: all robots on one vertical axis) (hub task 1758, split)

See `PodRule.lean` for the rule, its classes (`podKind`), `podGood` and `podMeasure`
([Flocchini2008Arbitrary] §5.3, Algorithm Pod serialised; design note on hub task 1758).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace Pod

/-! ## Proof (hub task 1775)

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2008Arbitrary] Lemma 5.14 / App. B `LastFix`, Property 5.1: targets strictly increase with the rank | `fy_strict`, `tY_lt` | PROVED (helper) |
| the bottom and top robots are on target | `tY_bot`, `tY_top` | PROVED (helper) |
| the `LastFix` mover meets no robot on its way; ranks, `yB`, `yT` and the mover are kept | `lf_move` | PROVED (helper) |
| class 0 keeps its batch | `pod_keep_V` | PROVED |
| class 0 progresses (one fewer misplaced robot) | `pod_next_V` | PROVED |
-/

/-- In a set of width zero every robot has the abscissa `xL S`. -/
theorem V_x {S : Finset P} (hw : wd S = 0) {p : P} (hp : p ∈ S) : p 0 = xL S := by
  have h1 : xL S ≤ p 0 := lo_le hp 0
  have h2 : p 0 ≤ xR S := le_hi hp 0
  have h3 : xR S - xL S = 0 := hw
  linarith

/-- A nonempty set on one vertical axis has width zero. -/
theorem wd_of_x {S : Finset P} (a : ℝ) (hS : S.Nonempty) (h : ∀ p ∈ S, p 0 = a) : wd S = 0 := by
  obtain ⟨p, hp, hpe⟩ := exists_lo hS 0
  obtain ⟨q, hq, hqe⟩ := exists_hi hS 0
  have e1 : xL S = a := by rw [← h p hp]; exact hpe.symm
  have e2 : xR S = a := by rw [← h q hq]; exact hqe.symm
  unfold wd; rw [e1, e2, sub_self]

/-- If `p ∈ S` and `p 1` is a lower bound for the ordinate of every `q ∈ S`, then `p` attains the bottom ordinate of `S`: `yB S = p 1`. -/
theorem yB_eq {S : Finset P} {p : P} (hp : p ∈ S) (h : ∀ q ∈ S, p 1 ≤ q 1) : yB S = p 1 := by
  obtain ⟨q, hq, e⟩ := exists_lo ⟨p, hp⟩ 1
  have e' : yB S = q 1 := e.symm
  have h1 : yB S ≤ p 1 := lo_le hp 1
  exact le_antisymm h1 (by rw [e']; exact h q hq)

/-- If `p ∈ S` and `p 1` is an upper bound for the ordinate of every `q ∈ S`, then `p` attains the top ordinate of `S`: `yT S = p 1`. -/
theorem yT_eq {S : Finset P} {p : P} (hp : p ∈ S) (h : ∀ q ∈ S, q 1 ≤ p 1) : yT S = p 1 := by
  obtain ⟨q, hq, e⟩ := exists_hi ⟨p, hp⟩ 1
  have e' : yT S = q 1 := e.symm
  have h1 : p 1 ≤ yT S := le_hi hp 1
  exact le_antisymm (by rw [e']; exact h q hq) h1

/-- The ordinates of a pattern on one vertical line are strictly increasing. -/
theorem fy_strict {F : Multiset P} (hnd : F.Nodup) (hv : VerticalPattern F) {i j : ℕ}
    (hij : i < j) (hj : j < F.card) : fy F i < fy F j := by
  show ((F.map (fun q => q 1)).sort (· ≤ ·)).getD i 0 < ((F.map (fun q => q 1)).sort (· ≤ ·)).getD j 0
  have hlen : ((F.map (fun q => q 1)).sort (· ≤ ·)).length = F.card := by
    rw [Multiset.length_sort, Multiset.card_map]
  have hs : ((F.map (fun q => q 1)).sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hnd' : ((F.map (fun q => q 1)).sort (· ≤ ·)).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]
    exact hnd.map_on (fun x hx y hy h => P_ext (hv x hx y hy) h)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hle := hs.rel_get_of_lt (a := ⟨i, by omega⟩) (b := ⟨j, by omega⟩) (Fin.mk_lt_mk.mpr hij)
  simp only [List.get_eq_getElem] at hle
  refine lt_of_le_of_ne hle (fun h => ?_)
  have := (List.Nodup.getElem_inj_iff hnd').mp h
  omega

/-- For an injective configuration `c : Fin n → P`, the `y`-rank `rk` of `c i` in `Finset.univ.image c` is the number of indices `j` with `c j 1 < c i 1`, i.e. the cardinality of the filtered index set. -/
theorem rk_c {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) (i : Fin n) :
    rk (Finset.univ.image c) (c i) = (Finset.univ.filter (fun j => c j 1 < c i 1)).card := by
  unfold rk; rw [Finset.filter_image, Finset.card_image_of_injective _ hc]

/-- For an injective configuration `c : Fin n → P`, the `y`-rank of `c i` in `Finset.univ.image c` is strictly less than `n`: the indices strictly below `c i` form a proper subset of `Finset.univ`, since `i` itself is not below itself. -/
theorem rk_lt_n {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) (i : Fin n) :
    rk (Finset.univ.image c) (c i) < n := by
  rw [rk_c hc]
  calc _ < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr ⟨i, Finset.mem_univ _, by simp⟩)
    _ = n := Finset.card_fin n

/-- For an injective configuration `c : Fin n → P`, the `y`-rank is strictly monotone in the ordinate: `c i 1 < c j 1` implies `rk (Finset.univ.image c) (c i) < rk (Finset.univ.image c) (c j)`, since the indices below `c i` are a proper subset of those below `c j` (witnessed by `i`). -/
theorem rk_lt_rk {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) {i j : Fin n}
    (h : c i 1 < c j 1) : rk (Finset.univ.image c) (c i) < rk (Finset.univ.image c) (c j) := by
  rw [rk_c hc, rk_c hc]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp⟩
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact hl.trans h

/-- Property 5.1: the `LastFix` targets strictly increase with the `y`-rank. -/
theorem tY_lt {F : Multiset P} (hnd : F.Nodup) (hv : VerticalPattern F) {n : ℕ} (hn : F.card = n)
    {c : Fin n → P} (hc : Function.Injective c) {i j : Fin n} (h : c i 1 < c j 1) :
    tY F (Finset.univ.image c) (c i) < tY F (Finset.univ.image c) (c j) := by
  have hH : 0 < yT (Finset.univ.image c) - yB (Finset.univ.image c) := by
    have h1 : yB (Finset.univ.image c) ≤ c i 1 :=
      lo_le (Finset.mem_image_of_mem c (Finset.mem_univ i)) 1
    have h2 : c j 1 ≤ yT (Finset.univ.image c) :=
      le_hi (Finset.mem_image_of_mem c (Finset.mem_univ j)) 1
    linarith
  have hrj := rk_lt_n hc j
  have hr := rk_lt_rk hc h
  have hD : 0 < fy F (F.card - 1) - fy F 0 := sub_pos.mpr (fy_strict hnd hv (by omega) (by omega))
  have hf := fy_strict hnd hv hr (by omega)
  have hm := mul_lt_mul_of_pos_right (sub_lt_sub_right hf (fy F 0)) hH
  have hd := (div_lt_div_iff_of_pos_right hD).mpr hm
  unfold tY
  linarith

/-- The bottom robot is on its target. -/
theorem tY_bot {F : Multiset P} {n : ℕ} {c : Fin n → P} (hc : Function.Injective c) {i : Fin n}
    (h : c i 1 = yB (Finset.univ.image c)) : tY F (Finset.univ.image c) (c i) = c i 1 := by
  have h0 : rk (Finset.univ.image c) (c i) = 0 := by
    rw [rk_c hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    have : yB (Finset.univ.image c) ≤ c j 1 := lo_le (Finset.mem_image_of_mem c (Finset.mem_univ j)) 1
    linarith
  unfold tY; rw [h0, sub_self, zero_mul, zero_div, add_zero, h]

/-- The top robot is on its target. -/
theorem tY_top {F : Multiset P} (hnd : F.Nodup) (hv : VerticalPattern F) {n : ℕ} (hn : F.card = n)
    (h2 : 2 ≤ n) {c : Fin n → P} (hc : Function.Injective c)
    (hy : ∀ j l, c j 1 = c l 1 → j = l) {i : Fin n} (h : c i 1 = yT (Finset.univ.image c)) :
    tY F (Finset.univ.image c) (c i) = c i 1 := by
  have h0 : rk (Finset.univ.image c) (c i) = F.card - 1 := by
    rw [rk_c hc, hn]
    have e : Finset.univ.filter (fun j => c j 1 < c i 1) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hj e; rw [e] at hj; exact lt_irrefl _ hj
      · intro hj
        have hle : c j 1 ≤ yT (Finset.univ.image c) :=
          le_hi (Finset.mem_image_of_mem c (Finset.mem_univ j)) 1
        rw [← h] at hle
        exact lt_of_le_of_ne hle (fun e => hj (hy j i e))
    rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hD : 0 < fy F (F.card - 1) - fy F 0 := sub_pos.mpr (fy_strict hnd hv (by omega) (by omega))
  unfold tY
  rw [h0, mul_div_right_comm, div_self hD.ne', one_mul, ← h]
  ring

/-- A configuration of width zero, `wd S = 0`, is in class `0`: `podKind S = 0`. -/
theorem kind_of_wd {S : Finset P} (h : wd S = 0) : podKind S = 0 := by
  unfold podKind; rw [ite_eq_left h]

/-- Class `0` means width zero: `podKind S = 0` implies `wd S = 0`. -/
theorem wd_of_kind {S : Finset P} (hk : podKind S = 0) : wd S = 0 := by
  unfold podKind at hk
  by_contra h
  rw [ite_eq_right h] at hk
  split_ifs at hk

/-- On a width-zero configuration (`wd S = 0`) with a `LastFix` mover `r` (`IsLF F S r`), the move is `some (r, pt (r 0) (tY F S r))`: the unique `LastFix` mover keeps its abscissa `r 0` and goes to its target ordinate `tY F S r`. -/
theorem podMove_LF {F : Multiset P} {S : Finset P} (hw : wd S = 0) {r : P} (h : IsLF F S r) :
    podMove F S = some (r, pt (r 0) (tY F S r)) := by
  have h' : ∃ r, IsLF F S r := ⟨r, h⟩
  have e : Classical.choose h' = r := IsLF_unique hw (Classical.choose_spec h') h
  unfold podMove
  rw [ite_eq_left hw, dite_eq_left h']
  simp only [e]

/-- With a `LastFix` mover `c k`, only `k` moves, to `(c k 0, tY)`. -/
theorem tgt_LF {F : Multiset P} {n : ℕ} {c : Fin n → P} (hc : Function.Injective c)
    (hw : wd (Finset.univ.image c) = 0) {k : Fin n} (hk : IsLF F (Finset.univ.image c) (c k))
    (i : Fin n) : tgt podRule F c i true =
      if i = k then pt (c k 0) (tY F (Finset.univ.image c) (c k)) else c i := by
  show podDest F (Finset.univ.image c) (c i) = _
  rw [podDest_of_some (podMove_LF hw hk)]
  by_cases h : i = k
  · subst h; simp
  · simp [h, hc.ne h]

/-- On a width-zero image `Finset.univ.image c` (`wd … = 0`) with no `LastFix` mover (`¬ ∃ r, IsLF F (Finset.univ.image c) r`), `podMove` is `none`, so every robot stays put: `tgt podRule F c i true = c i` for every `i`. -/
theorem tgt_none {F : Multiset P} {n : ℕ} {c : Fin n → P} (hw : wd (Finset.univ.image c) = 0)
    (h : ¬ ∃ r, IsLF F (Finset.univ.image c) r) (i : Fin n) : tgt podRule F c i true = c i := by
  show podDest F (Finset.univ.image c) (c i) = c i
  apply podDest_of_none
  unfold podMove; rw [ite_eq_left hw, dite_eq_right h]

/-- **The `LastFix` move** ([Flocchini2008Arbitrary] Lemma 5.14, design note on task 1758): the
mover `c k` meets no robot on its way to its target, so moving it to any point `y` of its path keeps
the configuration on the axis, injective, with the same targets, and (before the end) the same
mover. -/
theorem lf_move {F : Multiset P} (hnd : F.Nodup) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) {c : Fin n → P} (hc : Function.Injective c)
    (hw : wd (Finset.univ.image c) = 0) {k : Fin n} (hk : IsLF F (Finset.univ.image c) (c k))
    {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hy : y = a * c k 1 + b * tY F (Finset.univ.image c) (c k))
    {c' : Fin n → P} (hc'k : c' k = pt (c k 0) y) (hc'j : ∀ j, j ≠ k → c' j = c j) :
    c k 1 ≠ tY F (Finset.univ.image c) (c k) ∧ Function.Injective c' ∧
      wd (Finset.univ.image c') = 0 ∧
      (∀ j, tY F (Finset.univ.image c') (c' j) = tY F (Finset.univ.image c) (c j)) ∧
      (y ≠ tY F (Finset.univ.image c) (c k) → IsLF F (Finset.univ.image c') (c' k)) := by
  have mem : ∀ j, c j ∈ Finset.univ.image c := fun j => Finset.mem_image_of_mem c (Finset.mem_univ j)
  have mem' : ∀ j, c' j ∈ Finset.univ.image c' :=
    fun j => Finset.mem_image_of_mem c' (Finset.mem_univ j)
  have hS : (Finset.univ.image c).Nonempty := ⟨c k, mem k⟩
  have hS' : (Finset.univ.image c').Nonempty := ⟨c' k, mem' k⟩
  have hx : ∀ j, c j 0 = xL (Finset.univ.image c) := fun j => V_x hw (mem j)
  have hyi : ∀ j l, c j 1 = c l 1 → j = l := fun j l e => hc (P_ext (by rw [hx j, hx l]) e)
  have hτ : ∀ j l, c j 1 < c l 1 →
      tY F (Finset.univ.image c) (c j) < tY F (Finset.univ.image c) (c l) :=
    fun j l h => tY_lt hnd hv hn hc h
  have hy' : y = c k 1 + b * (tY F (Finset.univ.image c) (c k) - c k 1) := by
    rw [hy, show a = 1 - b by linarith]; ring
  obtain ⟨-, hcase⟩ := hk
  have hne : c k 1 ≠ tY F (Finset.univ.image c) (c k) := by
    rcases hcase with ⟨h1, -⟩ | ⟨-, h1, -⟩
    · exact h1.ne
    · exact h1.ne'
  have h2 : 2 ≤ n := by
    by_contra h2
    have hall : ∀ j : Fin n, j = k := fun j => Fin.ext (by have := j.isLt; have := k.isLt; omega)
    obtain ⟨p, hp, hpe⟩ := exists_lo hS 1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    rw [hall j] at hpe
    exact hne (tY_bot hc hpe).symm
  have hkb : c k 1 ≠ yB (Finset.univ.image c) := fun e => hne (tY_bot hc e).symm
  have hkt : c k 1 ≠ yT (Finset.univ.image c) := fun e => hne (tY_top hnd hv hn h2 hc hyi e).symm
  -- the path of the mover is free
  have hgap : ∀ j, j ≠ k → (c j 1 < c k 1 ∧ c j 1 < y) ∨ (c k 1 < c j 1 ∧ y < c j 1) := by
    intro j hjk
    have hjk1 : c j 1 ≠ c k 1 := fun e => hjk (hyi j k e)
    rcases hcase with ⟨h1, hmax⟩ | ⟨-, h1, hmin⟩
    · have hyl : c k 1 ≤ y := by
        rw [hy']; nlinarith [mul_nonneg hb (sub_nonneg.mpr h1.le)]
      have hyu : y ≤ tY F (Finset.univ.image c) (c k) := by
        rw [hy']; nlinarith [mul_nonneg ha (sub_nonneg.mpr h1.le)]
      rcases lt_or_gt_of_ne hjk1 with h | h
      · exact Or.inl ⟨h, lt_of_lt_of_le h hyl⟩
      · refine Or.inr ⟨h, lt_of_le_of_lt hyu ?_⟩
        by_contra hh
        push Not at hh
        have := hmax (c j) (mem j) (lt_of_le_of_lt hh (hτ k j h))
        linarith
    · have hyl : tY F (Finset.univ.image c) (c k) ≤ y := by
        rw [hy']; nlinarith [mul_nonneg ha (sub_nonneg.mpr h1.le)]
      have hyu : y ≤ c k 1 := by
        rw [hy']; nlinarith [mul_nonneg hb (sub_nonneg.mpr h1.le)]
      rcases lt_or_gt_of_ne hjk1 with h | h
      · refine Or.inl ⟨h, lt_of_lt_of_le ?_ hyl⟩
        by_contra hh
        push Not at hh
        have := hmin (c j) (mem j) (lt_of_lt_of_le (hτ j k h) hh)
        linarith
      · exact Or.inr ⟨h, lt_of_le_of_lt hyu h⟩
  -- the order of the ordinates is kept
  have hord : ∀ j l, c' j 1 < c' l 1 ↔ c j 1 < c l 1 := by
    intro j l
    by_cases hj : j = k <;> by_cases hl : l = k
    · rw [hj, hl]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · rw [hj, hc'k, pt_apply1, hc'j l hl]
      rcases hgap l hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro <;> linarith
    · rw [hl, hc'k, pt_apply1, hc'j j hj]
      rcases hgap j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro <;> linarith
    · rw [hc'j j hj, hc'j l hl]
  have hyi' : ∀ j l, c' j 1 = c' l 1 → j = l := by
    intro j l e
    apply hyi
    rcases lt_trichotomy (c j 1) (c l 1) with h | h | h
    · exact absurd ((hord j l).mpr h) (by rw [e]; exact lt_irrefl _)
    · exact h
    · exact absurd ((hord l j).mpr h) (by rw [e]; exact lt_irrefl _)
  have hinj' : Function.Injective c' := fun j l e => hyi' j l (by rw [e])
  have hx' : ∀ j, c' j 0 = xL (Finset.univ.image c) := by
    intro j
    by_cases h : j = k
    · rw [h, hc'k, pt_apply0, hx k]
    · rw [hc'j j h, hx j]
  have hw' : wd (Finset.univ.image c') = 0 :=
    wd_of_x _ hS' (fun p hp => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp; exact hx' j)
  have hyB : yB (Finset.univ.image c') = yB (Finset.univ.image c) := by
    obtain ⟨p, hp, hpe⟩ := exists_lo hS 1
    obtain ⟨j0, -, rfl⟩ := Finset.mem_image.mp hp
    have e1 : yB (Finset.univ.image c) = c j0 1 := hpe.symm
    have hj0 : j0 ≠ k := fun e => hkb (by rw [← e]; exact e1.symm)
    have hmin : ∀ q ∈ Finset.univ.image c', c' j0 1 ≤ q 1 := by
      intro q hq
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hq
      refine not_lt.mp (fun h => ?_)
      have h' := (hord l j0).mp h
      have : yB (Finset.univ.image c) ≤ c l 1 := lo_le (mem l) 1
      linarith
    rw [yB_eq (mem' j0) hmin, hc'j j0 hj0, e1]
  have hyT : yT (Finset.univ.image c') = yT (Finset.univ.image c) := by
    obtain ⟨p, hp, hpe⟩ := exists_hi hS 1
    obtain ⟨j0, -, rfl⟩ := Finset.mem_image.mp hp
    have e1 : yT (Finset.univ.image c) = c j0 1 := hpe.symm
    have hj0 : j0 ≠ k := fun e => hkt (by rw [← e]; exact e1.symm)
    have hmax : ∀ q ∈ Finset.univ.image c', q 1 ≤ c' j0 1 := by
      intro q hq
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hq
      refine not_lt.mp (fun h => ?_)
      have h' := (hord j0 l).mp h
      have : c l 1 ≤ yT (Finset.univ.image c) := le_hi (mem l) 1
      linarith
    rw [yT_eq (mem' j0) hmax, hc'j j0 hj0, e1]
  have hrk : ∀ j, rk (Finset.univ.image c') (c' j) = rk (Finset.univ.image c) (c j) := by
    intro j
    rw [rk_c hinj', rk_c hc]
    exact congrArg Finset.card (Finset.filter_congr (fun l _ => hord l j))
  have htY : ∀ j, tY F (Finset.univ.image c') (c' j) = tY F (Finset.univ.image c) (c j) := by
    intro j; unfold tY; rw [hrk j, hyB, hyT]
  refine ⟨hne, hinj', hw', htY, fun hyne => ⟨mem' k, ?_⟩⟩
  rw [htY k, hc'k, pt_apply1]
  rcases hcase with ⟨h1, hmax⟩ | ⟨hall, h1, hmin⟩
  · left
    have hyl : c k 1 ≤ y := by
      rw [hy']; nlinarith [mul_nonneg hb (sub_nonneg.mpr h1.le)]
    have hyu : y ≤ tY F (Finset.univ.image c) (c k) := by
      rw [hy']; nlinarith [mul_nonneg ha (sub_nonneg.mpr h1.le)]
    refine ⟨lt_of_le_of_ne hyu hyne, ?_⟩
    intro v hv hvlt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    rw [htY j] at hvlt
    by_cases hj : j = k
    · rw [hj, hc'k, pt_apply1]
    · rw [hc'j j hj] at hvlt ⊢
      exact (hmax (c j) (mem j) hvlt).trans hyl
  · right
    have hyl : tY F (Finset.univ.image c) (c k) ≤ y := by
      rw [hy']; nlinarith [mul_nonneg ha (sub_nonneg.mpr h1.le)]
    have hyu : y ≤ c k 1 := by
      rw [hy']; nlinarith [mul_nonneg hb (sub_nonneg.mpr h1.le)]
    refine ⟨?_, lt_of_le_of_ne hyl (Ne.symm hyne), ?_⟩
    · intro v hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      rw [htY j]
      by_cases hj : j = k
      · rw [hj, hc'k, pt_apply1]; exact hyl
      · rw [hc'j j hj]; exact hall (c j) (mem j)
    · intro v hv hvlt
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      rw [htY j] at hvlt
      by_cases hj : j = k
      · rw [hj, hc'k, pt_apply1]
      · rw [hc'j j hj] at hvlt ⊢
        exact hyu.trans (hmin (c j) (mem j) hvlt)

/-- **`keep`, class 0** (LastFix: all robots on one vertical axis): every unfinished intermediate configuration of
the batch is good and gives every robot its target in `c`. -/
theorem pod_keep_V (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 0) (c' : Fin n → P) (hI : BatchInter podRule F c c') :
    podGood c' ∧ ∀ i, tgt podRule F c' i true = tgt podRule F c i true := by
  have hw : wd (Finset.univ.image c) = 0 := wd_of_kind hk
  obtain ⟨hseg, i0, hi0⟩ := hI
  by_cases hL : ∃ r, IsLF F (Finset.univ.image c) r
  swap
  · exfalso
    have e := hseg i0
    rw [tgt_none hw hL, segment_same, Set.mem_singleton_iff] at e
    rw [tgt_none hw hL] at hi0
    exact hi0 e
  obtain ⟨r, hr⟩ := hL
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr.1
  have htg := tgt_LF hc hw hr
  have hc'j : ∀ j, j ≠ k → c' j = c j := by
    intro j hj
    have e := hseg j
    rw [htg j, ite_eq_right hj, segment_same, Set.mem_singleton_iff] at e
    exact e
  have hsk := hseg k
  rw [htg k, ite_eq_left rfl] at hsk
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hsk
  have hc'k : c' k = pt (c k 0) (a * c k 1 + b * tY F (Finset.univ.image c) (c k)) := by
    rw [← hz]
    apply P_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_apply0]
      rw [← add_mul, hab, one_mul]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_apply1]
  obtain ⟨-, hinj', hw', htY, hLF⟩ := lf_move hnd hv hn hc hw hr ha hb hab rfl hc'k hc'j
  have hi0k : i0 = k := by
    by_contra h
    rw [htg i0, ite_eq_right h, hc'j i0 h] at hi0
    exact hi0 rfl
  rw [hi0k, htg k, ite_eq_left rfl] at hi0
  have hLF' := hLF (fun e => hi0 (by rw [hc'k, e]))
  have htg' := tgt_LF hinj' hw' hLF'
  refine ⟨⟨hinj', by rw [kind_of_wd hw']; norm_num⟩, fun i => ?_⟩
  rw [htg' i, htg i]
  by_cases hi : i = k
  · rw [ite_eq_left hi, ite_eq_left hi, htY k, hc'k, pt_apply0]
  · rw [ite_eq_right hi, ite_eq_right hi, hc'j i hi]

/-- **`next`, class 0** (LastFix: all robots on one vertical axis): when the batch is done, the configuration is good and of
smaller measure. -/
theorem pod_next_V (F : Multiset P) (hnd : F.Nodup) (hodd : Odd F.card) (hv : VerticalPattern F) {n : ℕ}
    (hn : F.card = n) (c : Fin n → P) (hc : Function.Injective c)
    (hk : podKind (Finset.univ.image c) = 0) (hmv : ∃ i, tgt podRule F c i true ≠ c i) :
    podGood (fun i => tgt podRule F c i true) ∧
      podMeasure F (fun i => tgt podRule F c i true) < podMeasure F c := by
  have hw : wd (Finset.univ.image c) = 0 := wd_of_kind hk
  by_cases hL : ∃ r, IsLF F (Finset.univ.image c) r
  swap
  · obtain ⟨i, hi⟩ := hmv; exact absurd (tgt_none hw hL i) hi
  obtain ⟨r, hr⟩ := hL
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr.1
  have htg := tgt_LF hc hw hr
  have hc'k : tgt podRule F c k true = pt (c k 0) (tY F (Finset.univ.image c) (c k)) := by
    rw [htg k, ite_eq_left rfl]
  have hc'j : ∀ j, j ≠ k → tgt podRule F c j true = c j := fun j hj => by
    rw [htg j, ite_eq_right hj]
  obtain ⟨hne, hinj', hw', htY, -⟩ := lf_move (c' := fun i => tgt podRule F c i true)
    (y := tY F (Finset.univ.image c) (c k)) hnd hv hn hc hw hr le_rfl zero_le_one (by norm_num)
    (by ring) hc'k hc'j
  refine ⟨⟨hinj', by rw [kind_of_wd hw']; norm_num⟩, ?_⟩
  unfold podMeasure
  rw [ite_eq_left (kind_of_wd hw'), ite_eq_left hk, Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ hinj', Finset.card_image_of_injective _ hc]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      rw [htY k, hc'k, pt_apply1]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [htY j] at hj
    by_cases h : j = k
    · exfalso; apply hj; rw [h, hc'k, pt_apply1]
    · rwa [hc'j j h] at hj

end Pod

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
