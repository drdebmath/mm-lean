module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-!
# The Gray list of the compositions of `j` into `p` parts

Source: [Feletti2026Dancing], Section 2.5 "Colored Counter and Composition Gray Codes" (pp. 7-8),
and the counter of Theorem 2 (p. 16): `n - 3` robots that are not leaders carry `k - 3` colours, and
the numbers of robots of each colour are a composition of `n - 3` into `k - 3` parts.
The list is the one of the paper, `L(j, k+1) = ⊕_{l=0}^{j} (-1)^l [L(j-l, k) ⊗ {l}]`, which it
takes from Klingsberg (its reference [34]) without a proof; the proofs here are by induction on the
number of parts. The paper starts the recursion at `k = 2`. Here it starts at `0` parts; for one
part it gives the single composition `(j)` (used by Theorem 2 at `k = 4`), and for two parts
`(j, 0), (j-1, 1), ..., (0, j)` as in the paper.

This is a file about lists only: it has no robots and no survey row, and it proves no part of
Theorem 2 beyond the counter's list.

| Source | Lean name | Status |
|---|---|---|
| Sec. 2.5, p. 8, the list `L(j, k)` and its recursion | `grayList` | DEFINED |
| Sec. 2.5, p. 8, `L(j, 2)`, the base case | `grayList_two` | PROVED |
| Sec. 2.5, p. 8, two vectors that differ by one unit moved | `MoveUnit` | DEFINED |
| Sec. 2.5, p. 8, the list has exactly the compositions, each once | `mem_grayList`, `nodup_grayList` | PROVED |
| Sec. 2.5, pp. 7-8, its length is `C(j+p-1, p-1)` | `length_grayList` | PROVED |
| Sec. 2.5, p. 8, neighbours differ by one unit moved | `isChain_grayList`, `moveUnit_getElem` | PROVED |
| Sec. 2.5, p. 8, first `(j,0,..,0)`, last `(0,..,0,j)` | `head?_grayList`, `getLast?_grayList` | PROVED |
| Thm 2, p. 16, the counter for `n` robots and `k` colours, length `C(n+k-7, k-4)` | `grayList_counter` | PROVED |
-/

@[expose] public section

namespace MobilityMatters.Survey.PatternSequences.Dancing

/-- `y` is `x` with one unit moved from a part `a` to another part `b`: one robot of colour `a`
takes colour `b` ([Feletti2026Dancing], Sec. 2.5, p. 8). -/
def MoveUnit {p : ℕ} (x y : Fin p → ℕ) : Prop :=
  ∃ a b : Fin p, a ≠ b ∧ x a = y a + 1 ∧ y b = x b + 1 ∧ ∀ i, i ≠ a → i ≠ b → y i = x i

/-- The vector with `j` in part number `c` and `0` in the others. -/
def corner (p c j : ℕ) : Fin p → ℕ := fun i => if i.val = c then j else 0

/-- The sign `(-1)^l` of the paper: the list for even `l`, its reverse for odd `l`. -/
def orient {α : Type*} (l : ℕ) (L : List α) : List α := if l % 2 = 0 then L else L.reverse

/-- The Gray list `L(j, p)` of the compositions of `j` into `p` parts
([Feletti2026Dancing], Sec. 2.5, p. 8): for `l = 0, ..., j` in this order, the list of `j - l` in
one part less, reversed for odd `l`, with last part `l`. -/
def grayList : (p : ℕ) → ℕ → List (Fin p → ℕ)
  | 0, j => if j = 0 then [fun i => i.elim0] else []
  | p + 1, j => (List.range (j + 1)).flatMap fun l =>
      (orient l (grayList p (j - l))).map fun x => Fin.snoc (α := fun _ => ℕ) x l

/-- The part of `grayList (p+1) j` whose last part is `l`. -/
def grayBlock (p j l : ℕ) : List (Fin (p + 1) → ℕ) :=
  (orient l (grayList p (j - l))).map fun x => Fin.snoc (α := fun _ => ℕ) x l

/-- The recursion of the paper. -/
theorem grayList_succ (p j : ℕ) :
    grayList (p + 1) j = (List.range (j + 1)).flatMap (grayBlock p j) := rfl

/-- Moving one unit is symmetric. -/
theorem MoveUnit.symm {p : ℕ} {x y : Fin p → ℕ} (h : MoveUnit x y) : MoveUnit y x := by
  obtain ⟨a, b, hab, ha, hb, hr⟩ := h
  exact ⟨b, a, hab.symm, hb, ha, fun i h1 h2 => (hr i h2 h1).symm⟩

/-- The two vectors of a move are different. -/
theorem MoveUnit.ne {p : ℕ} {x y : Fin p → ℕ} (h : MoveUnit x y) : x ≠ y := by
  rintro rfl
  obtain ⟨a, b, -, ha, -, -⟩ := h
  omega

/-- A move in the first parts is a move of the whole vector. -/
theorem MoveUnit.snoc {p : ℕ} {x y : Fin p → ℕ} (h : MoveUnit x y) (l : ℕ) :
    MoveUnit (Fin.snoc (α := fun _ => ℕ) x l) (Fin.snoc (α := fun _ => ℕ) y l) := by
  obtain ⟨a, b, hab, ha, hb, hr⟩ := h
  refine ⟨a.castSucc, b.castSucc, fun e => hab (Fin.castSucc_injective _ e), ?_, ?_, ?_⟩
  · simpa using ha
  · simpa using hb
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro _ _; simp
    · intro h1 h2
      simpa using hr i (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))

/-- The move between two blocks: one unit goes from part `c` to the last part. -/
theorem moveUnit_corner {p c : ℕ} (hc : c < p) (m l : ℕ) :
    MoveUnit (Fin.snoc (α := fun _ => ℕ) (corner p c (m + 1)) l)
      (Fin.snoc (α := fun _ => ℕ) (corner p c m) (l + 1)) := by
  refine ⟨(⟨c, hc⟩ : Fin p).castSucc, Fin.last p, (Fin.castSucc_lt_last _).ne, ?_, ?_, ?_⟩
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; simp [corner]
  · simp
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro _ h; exact absurd rfl h
    · intro h1 _
      have : i.val ≠ c := fun e => h1 (by congr 1; exact Fin.ext e)
      simp [corner, this]

/-- Reversing does not change the members. -/
theorem mem_orient {α : Type*} {l : ℕ} {L : List α} {x : α} : x ∈ orient l L ↔ x ∈ L := by
  unfold orient; split <;> simp

/-- Reversing does not change the length. -/
theorem length_orient {α : Type*} (l : ℕ) (L : List α) : (orient l L).length = L.length := by
  unfold orient; split <;> simp

/-- **The members of the list are exactly the compositions of `j` into `p` parts.** -/
theorem mem_grayList {p : ℕ} : ∀ {j : ℕ} {x : Fin p → ℕ}, x ∈ grayList p j ↔ ∑ i, x i = j := by
  induction p with
  | zero =>
    intro j x
    have hx : x = fun i => i.elim0 := funext fun i => i.elim0
    by_cases hj : j = 0
    · simp [grayList, hj, hx]
    · simp [grayList, hj, Ne.symm hj]
  | succ p ih =>
    intro j x
    simp only [grayList_succ, List.mem_flatMap, List.mem_range, grayBlock, List.mem_map, mem_orient]
    constructor
    · rintro ⟨l, hl, y, hy, rfl⟩
      have := ih.1 hy
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · intro h
      rw [Fin.sum_univ_castSucc] at h
      refine ⟨x (Fin.last p), by omega, fun i => x i.castSucc, ih.2 (by omega), ?_⟩
      exact Fin.snoc_init_self (α := fun _ => ℕ) x

/-- **No composition occurs twice.** -/
theorem nodup_grayList (p : ℕ) : ∀ j : ℕ, (grayList p j).Nodup := by
  induction p with
  | zero => intro j; unfold grayList; split <;> simp
  | succ p ih =>
    intro j
    rw [grayList_succ, List.nodup_flatMap]
    constructor
    · intro l _
      refine List.Nodup.map ?_ ?_
      · intro x y h
        funext i
        simpa using congrFun h i.castSucc
      · unfold orient; split
        · exact ih _
        · exact List.nodup_reverse.2 (ih _)
    · refine List.pairwise_lt_range.imp ?_
      intro a b hab x hx hy
      simp only [grayBlock, List.mem_map] at hx hy
      obtain ⟨u, -, rfl⟩ := hx
      obtain ⟨v, -, h⟩ := hy
      have := congrFun h (Fin.last p)
      simp only [Fin.snoc_last] at this
      omega

/-- The length is the sum of the lengths of the lists with one part less. -/
theorem length_grayList_succ (p j : ℕ) :
    (grayList (p + 1) j).length = ∑ l ∈ Finset.range (j + 1), (grayList p (j - l)).length := by
  rw [grayList_succ]
  induction j + 1 with
  | zero => simp
  | succ m hm =>
    rw [List.range_succ, List.flatMap_append, List.length_append, hm, Finset.sum_range_succ]
    simp [grayBlock, length_orient]

/-- **The number of compositions of `j` into `p + 1` parts is `C(j + p, p)`.** -/
theorem length_grayList (p : ℕ) : ∀ j : ℕ, (grayList (p + 1) j).length = (j + p).choose p := by
  induction p with
  | zero =>
    intro j
    rw [length_grayList_succ, Finset.sum_eq_single_of_mem j (by simp)]
    · simp [grayList]
    · intro l hl hne
      have : j - l ≠ 0 := by have := Finset.mem_range.1 hl; omega
      simp [grayList, this]
  | succ p ih =>
    intro j
    induction j with
    | zero => rw [length_grayList_succ]; simp [ih]
    | succ j hj =>
      rw [length_grayList_succ] at hj ⊢
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [hj, ih, show j + 1 + (p + 1) = (j + (p + 1)) + 1 by ring, Nat.choose_succ_succ,
        show j + 1 + p = j + (p + 1) by ring, Nat.add_comm]

/-- One part: the single composition `(j)`. -/
theorem grayList_one (j : ℕ) : grayList 1 j = [corner 1 0 j] := by
  have hl : (grayList 1 j).length = 1 := by simpa using length_grayList 0 j
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hl
  have : corner 1 0 j ∈ grayList 1 j := mem_grayList.2 (by simp [corner])
  rw [hx] at this ⊢
  rw [List.mem_singleton.1 this]

/-- The part that holds everything at the end of block `l`: the last one for even `l`, the first one
for odd `l`. -/
def endPart (p l : ℕ) : ℕ := if l % 2 = 0 then p - 1 else 0

/-- The end parts are parts. -/
theorem endPart_lt {p : ℕ} (hp : 0 < p) (l : ℕ) : endPart p l < p := by
  unfold endPart; split <;> omega

/-- What the induction carries: the list is a chain of moves from the first corner to the last. -/
structure IsGray (p j : ℕ) (L : List (Fin p → ℕ)) : Prop where
  /-- Neighbours differ by one unit moved. -/
  chain : L.IsChain MoveUnit
  /-- The first vector. -/
  head : L.head? = some (corner p 0 j)
  /-- The last vector. -/
  last : L.getLast? = some (corner p (p - 1) j)

/-- A block is a chain that starts and ends at the corners given by the parity of `l`. -/
theorem grayBlock_spec {p : ℕ} (ih : ∀ j, IsGray p j (grayList p j)) (j l : ℕ) :
    (grayBlock p j l).IsChain MoveUnit ∧
    (grayBlock p j l).head? =
      some (Fin.snoc (α := fun _ => ℕ) (corner p (endPart p (l + 1)) (j - l)) l) ∧
    (grayBlock p j l).getLast? =
      some (Fin.snoc (α := fun _ => ℕ) (corner p (endPart p l) (j - l)) l) := by
  obtain ⟨h1, h2, h3⟩ := ih (j - l)
  have key : ∀ L : List (Fin p → ℕ), L.IsChain MoveUnit →
      (L.map fun x => Fin.snoc (α := fun _ => ℕ) x l).IsChain MoveUnit := fun L hL =>
    (List.isChain_map _).2 (hL.imp fun _ _ h => h.snoc l)
  unfold grayBlock orient endPart
  by_cases hl : l % 2 = 0
  · have hl' : ¬ (l + 1) % 2 = 0 := by omega
    simp only [hl, hl', ite_true, ite_false]
    exact ⟨key _ h1, by simp [h2], by simp [h3]⟩
  · have hl' : (l + 1) % 2 = 0 := by omega
    simp only [hl, hl', ite_true, ite_false]
    refine ⟨key _ ?_, by simp [h3], by simp [h2]⟩
    exact List.isChain_reverse.2 (h1.imp fun _ _ h => h.symm)

/-- The first `m + 1` blocks together are a chain. -/
theorem grayBlocks_chain {p : ℕ} (hp : 0 < p) (ih : ∀ j, IsGray p j (grayList p j)) (j : ℕ) :
    ∀ m ≤ j, ((List.range (m + 1)).flatMap (grayBlock p j)).IsChain MoveUnit ∧
      ((List.range (m + 1)).flatMap (grayBlock p j)).head? =
        some (Fin.snoc (α := fun _ => ℕ) (corner p 0 j) 0) ∧
      ((List.range (m + 1)).flatMap (grayBlock p j)).getLast? =
        some (Fin.snoc (α := fun _ => ℕ) (corner p (endPart p m) (j - m)) m) := by
  intro m
  induction m with
  | zero =>
    intro _
    have h := grayBlock_spec ih j 0
    simpa [endPart] using h
  | succ m hm =>
    intro hmj
    obtain ⟨h1, h2, h3⟩ := hm (by omega)
    obtain ⟨g1, g2, g3⟩ := grayBlock_spec ih j (m + 1)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨List.isChain_append.2 ⟨h1, g1, ?_⟩, ?_, ?_⟩
    · intro x hx y hy
      rw [h3] at hx
      rw [g2] at hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      have e : endPart p (m + 1 + 1) = endPart p m := by
        unfold endPart; rw [show (m + 1 + 1) % 2 = m % 2 by omega]
      rw [e, show j - m = (j - (m + 1)) + 1 by omega]
      exact moveUnit_corner (endPart_lt hp m) _ _
    · rw [List.head?_append, h2]; rfl
    · rw [List.getLast?_append, g3]; rfl

/-- The three properties for every number of parts, by induction as in Sec. 2.5. -/
theorem isGray_grayList (p : ℕ) : ∀ j, IsGray (p + 1) j (grayList (p + 1) j) := by
  induction p with
  | zero => intro j; rw [grayList_one]; exact ⟨by simp, rfl, rfl⟩
  | succ p ih =>
    intro j
    obtain ⟨h1, h2, h3⟩ := grayBlocks_chain (Nat.succ_pos p) ih j j le_rfl
    rw [grayList_succ]
    refine ⟨h1, h2.trans (congrArg some ?_), h3.trans (congrArg some ?_)⟩
    · funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [corner]
      · simp [corner]
    · funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [corner]
      · have := i.isLt
        simp [corner, this.ne]

/-- **Neighbours in the list differ by one unit moved.** -/
theorem isChain_grayList (p j : ℕ) : (grayList p j).IsChain MoveUnit := by
  cases p with
  | zero => unfold grayList; split <;> simp
  | succ p => exact (isGray_grayList p j).chain

/-- **The first composition is `(j, 0, ..., 0)`.** -/
theorem head?_grayList {p : ℕ} (hp : 0 < p) (j : ℕ) :
    (grayList p j).head? = some (corner p 0 j) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact (isGray_grayList p j).head

/-- **The last composition is `(0, ..., 0, j)`.** -/
theorem getLast?_grayList {p : ℕ} (hp : 0 < p) (j : ℕ) :
    (grayList p j).getLast? = some (corner p (p - 1) j) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact (isGray_grayList p j).last

/-- The step of the counter from value `i` to value `i + 1`. -/
theorem moveUnit_getElem {p j i : ℕ} (h : i + 1 < (grayList p j).length) :
    MoveUnit (grayList p j)[i] (grayList p j)[i + 1] :=
  List.isChain_iff_getElem.1 (isChain_grayList p j) i h

/-- Two parts: `(j, 0), (j-1, 1), ..., (0, j)`, the base case of the paper (p. 8). -/
theorem grayList_two (j : ℕ) :
    grayList 2 j = (List.range (j + 1)).map fun a => ![j - a, a] := by
  rw [grayList_succ, List.map_eq_flatMap]
  congr 1
  funext l
  have : orient l [corner 1 0 (j - l)] = [corner 1 0 (j - l)] := by unfold orient; split <;> rfl
  rw [grayBlock, grayList_one, this, List.map_singleton]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp; rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [corner]

/-- **The counter of Theorem 2** ([Feletti2026Dancing], Sec. 2.5 and p. 16). For `k ≥ 4` colours and
`n ≥ 3` robots the list `grayList (k - 3) (n - 3)` has length `C(n+k-7, k-4)`, consists of all
compositions of `n - 3` into `k - 3` parts, each once, starts with `(n-3, 0, ..., 0)`, and each
vector is followed by one that differs from it by one unit moved. -/
theorem grayList_counter {n k : ℕ} (hk : 4 ≤ k) (hn : 3 ≤ n) :
    (grayList (k - 3) (n - 3)).length = (n + k - 7).choose (k - 4) ∧
    (grayList (k - 3) (n - 3)).Nodup ∧
    (∀ x : Fin (k - 3) → ℕ, x ∈ grayList (k - 3) (n - 3) ↔ ∑ i, x i = n - 3) ∧
    (grayList (k - 3) (n - 3)).head? = some (fun i => if i.val = 0 then n - 3 else 0) ∧
    (∀ (i : ℕ) (h : i + 1 < (grayList (k - 3) (n - 3)).length),
      MoveUnit (grayList (k - 3) (n - 3))[i] (grayList (k - 3) (n - 3))[i + 1]) := by
  refine ⟨?_, nodup_grayList _ _, fun x => mem_grayList, head?_grayList (by omega) _,
    fun i h => moveUnit_getElem h⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  rw [show m + 4 - 3 = m + 1 by omega, length_grayList, show n - 3 + m = n + (m + 4) - 7 by omega,
    show m + 4 - 4 = m by omega]

end MobilityMatters.Survey.PatternSequences.Dancing
