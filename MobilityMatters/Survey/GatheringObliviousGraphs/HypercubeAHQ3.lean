module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHDests
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Nat.BitIndices

@[expose] public section

/-!
# Algorithm `A_H` on `Q_3`, step 3a: a computable copy of the moves (13 Nov 2026)

Step 3 of the Lean plan of `proof/cheap-rows-2026-11-11.md` §12.6 needs finite facts about Task
T1 on `Q_3`.  Evaluating `ahFlips` itself (a union over the 48 automorphisms of `Finset`s of
functions) is far too slow for the kernel, so this file builds a copy on natural numbers and
proves it equal to `ahFlips`:

* a node of `Q_3` is `enc3 x < 8` (bit `i` = coordinate `i`), an occupied set is the 8-bit mask
  `maskOf S < 256` (`mem_iff_testBit_maskOf`, `maskOf_lt`, `card_eq_cardN`);
* an automorphism `g` is its `Code` (the values of `perm⁻¹` and of `perm`, and the mask), with
  `act_dec3`, `act_inv_dec3`; the 48 codes are the literal list `codesLit`
  (`codeOf_mem`, `exists_codeOf`);
* Figure 6 (with the fix in 4.4) is the literal `t1NLit` (`t1Table_map_toN`, by `decide`);
* `fl3All m`: the moves of every robot node at once, packed three bits per node
  (`movesN m p`, three bits: the coordinates the robot at `p` may flip);
* **`mem_ahFlips_iff_movesN`**: for `2 ≤ |S| ≤ 7`, `j ∈ ahFlips S p ↔ bit j of movesN`;
  **`movesN_of_mem_ahFlips`**: one direction for every `S`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering

/-! ## Nodes as numbers -/

/-- A node of `Q_3` as a number below `8`. -/
def enc3 (x : W 3) : ℕ := (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)

/-- A number as a node of `Q_3`. -/
def dec3 (n : ℕ) : W 3 := fun i => n.testBit i.val

/-- Decoding the encoding of a node recovers the node: for every `x : W 3`, `dec3 (enc3 x) = x`. Here `enc3` packs the coordinates `x 0`, `x 1` and `x 2` as the bits of weights `1`, `2` and `4`, and `dec3` reads bit `i` back as coordinate `i`. -/
theorem dec3_enc3 : ∀ x : W 3, dec3 (enc3 x) = x := by decide

/-- The encoding of a node of `Q_3` uses only the three bits of weights `1`, `2` and `4`, so for every `x : W 3`, `enc3 x < 8`. -/
theorem enc3_lt : ∀ x : W 3, enc3 x < 8 := by decide

/-- Encoding the decoding of a number recovers the number, under the hypothesis `n < 8` that only bits `0`, `1` and `2` can be set: for every such `n`, `enc3 (dec3 n) = n`. -/
theorem enc3_dec3 : ∀ n < 8, enc3 (dec3 n) = n := by decide

/-- The encoding `enc3 : W 3 → ℕ` is injective: distinct nodes of `Q_3` have distinct encodings, as follows from `dec3_enc3`. -/
theorem enc3_injective : Function.Injective enc3 := fun x y h => by
  rw [← dec3_enc3 x, h, dec3_enc3]

/-- Flipping coordinate `j` of a node toggles bit `j.val` in its encoding: for every `x : W 3` and `j : Fin 3`, `enc3 (flip x j) = enc3 x ^^^ 2 ^ j.val`. -/
theorem enc3_flip : ∀ (x : W 3) (j : Fin 3), enc3 (flip x j) = enc3 x ^^^ 2 ^ j.val := by
  decide

/-! ## Sets as masks -/

/-- The mask of the numbers below `8` that satisfy `P`. -/
def maskB (P : ℕ → Bool) : ℕ := (((List.range 8).filter P).map (2 ^ ·)).sum

/-- Bit `n` of `maskB P` is set exactly when `n < 8` and `P n = true`. The mask `maskB P` is the sum of `2 ^ k` over the numbers `k < 8` with `P k = true`, so no bit at or above `8` is set. -/
theorem testBit_maskB (P : ℕ → Bool) (n : ℕ) : (maskB P).testBit n ↔ n < 8 ∧ P n = true := by
  have hs : ((List.range 8).filter P).SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    exact (List.sortedLT_iff_pairwise.1 (List.sortedLT_range 8)).filter P
  rw [← Nat.mem_bitIndices, maskB, Nat.bitIndices_sum_map_two_pow hs]
  simp [List.mem_filter, List.mem_range]

/-- Every mask `maskB P` is below `256 = 2 ^ 8`, since by `testBit_maskB` only bits `n < 8` can be set in it. -/
theorem maskB_lt (P : ℕ → Bool) : maskB P < 256 :=
  Nat.lt_pow_two_of_testBit (n := 8) _ (fun i hi => by
    by_contra h
    have := (testBit_maskB P i).1 (by simpa using h)
    omega)

/-- The mask of an occupied set. -/
def maskOf (S : Finset (W 3)) : ℕ := maskB (fun n => decide (dec3 n ∈ S))

/-- The mask of an occupied set, `maskOf S`, is below `256`: it is `maskB` of the predicate testing membership of `dec3 n` in `S`, so `maskB_lt` applies. -/
theorem maskOf_lt (S : Finset (W 3)) : maskOf S < 256 := maskB_lt _

/-- A node `x` lies in the occupied set `S` exactly when bit `enc3 x` of `maskOf S` is set. -/
theorem mem_iff_testBit_maskOf (S : Finset (W 3)) (x : W 3) :
    x ∈ S ↔ (maskOf S).testBit (enc3 x) := by
  rw [maskOf, testBit_maskB, dec3_enc3]; simp [enc3_lt]

/-- Bit `n` of `maskOf S` is set exactly when `n < 8` and the node `dec3 n` lies in `S`. -/
theorem testBit_maskOf (S : Finset (W 3)) (n : ℕ) :
    (maskOf S).testBit n ↔ n < 8 ∧ dec3 n ∈ S := by
  rw [maskOf, testBit_maskB]; simp

/-- The set of a mask. -/
def setN (m : ℕ) : Finset (W 3) := Finset.univ.filter (fun x => m.testBit (enc3 x))

/-- A node `x` lies in the set of the mask `m`, `setN m`, exactly when bit `enc3 x` of `m` is set. -/
theorem mem_setN (m : ℕ) (x : W 3) : x ∈ setN m ↔ m.testBit (enc3 x) := by simp [setN]

/-- The number of nodes of a mask. -/
def cardN (m : ℕ) : ℕ := ((List.range 8).filter (fun n => m.testBit n)).length

/-- The cardinality of an occupied set `S` equals `cardN (maskOf S)`: the latter counts the numbers `n < 8` with bit `n` of `maskOf S` set, which by `testBit_maskOf` are exactly the encodings of the nodes of `S`. -/
theorem card_eq_cardN (S : Finset (W 3)) : S.card = cardN (maskOf S) := by
  have hl : (List.range 8).filter (fun n => (maskOf S).testBit n) =
      (List.range 8).filter (fun n => decide (dec3 n ∈ S)) := by
    apply List.filter_congr
    intro n hn
    have hn8 : n < 8 := List.mem_range.1 hn
    rw [Bool.eq_iff_iff, testBit_maskOf]; simp [hn8]
  rw [cardN, hl]
  have hinj : Set.InjOn dec3 {n | n < 8} := by
    intro a ha b hb h
    rw [← enc3_dec3 a ha, ← enc3_dec3 b hb, h]
  have hnd : ((List.range 8).filter (fun n => decide (dec3 n ∈ S))).Nodup :=
    (List.nodup_range).filter _
  have hS : S = (((List.range 8).filter (fun n => decide (dec3 n ∈ S))).map dec3).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · intro hx; exact ⟨enc3 x, ⟨enc3_lt x, by rwa [dec3_enc3]⟩, dec3_enc3 x⟩
    · rintro ⟨n, ⟨_, hn⟩, rfl⟩; exact hn
  conv_lhs => rw [hS]
  rw [List.toFinset_card_of_nodup]
  · simp
  · apply List.Nodup.map_on _ hnd
    intro a ha b hb h
    simp only [List.mem_filter, List.mem_range] at ha hb
    exact hinj ha.1 hb.1 h

/-! ## Automorphisms as codes -/

/-- An automorphism of `Q_3` as numbers: `s` the values of `perm⁻¹`, `f` those of `perm`, and
the mask. -/
structure Code where
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  msk : ℕ
deriving DecidableEq

/-- `perm⁻¹ k`. -/
def Code.s (c : Code) (k : ℕ) : ℕ := if k = 0 then c.s0 else if k = 1 then c.s1 else c.s2

/-- `perm k`. -/
def Code.f (c : Code) (k : ℕ) : ℕ := if k = 0 then c.f0 else if k = 1 then c.f1 else c.f2

/-- The code of an automorphism. -/
def codeOf (g : Auto 3) : Code :=
  ⟨g.perm.symm 0, g.perm.symm 1, g.perm.symm 2, g.perm 0, g.perm 1, g.perm 2, enc3 g.mask⟩

/-- The `s` field of `codeOf g` at `i.val` is the value `(g.perm.symm i).val` of `g.perm.symm`: `codeOf` stores the values of `perm.symm` at `0`, `1` and `2` in `s0`, `s1` and `s2`, and `Code.s` reads back the field for `i.val`. -/
theorem codeOf_s (g : Auto 3) (i : Fin 3) : (codeOf g).s i.val = (g.perm.symm i).val := by
  fin_cases i <;> rfl

/-- The `f` field of `codeOf g` at `i.val` is the value `(g.perm i).val` of `g.perm`: `codeOf` stores the values of `perm` at `0`, `1` and `2` in `f0`, `f1` and `f2`, and `Code.f` reads back the field for `i.val`. -/
theorem codeOf_f (g : Auto 3) (i : Fin 3) : (codeOf g).f i.val = (g.perm i).val := by
  fin_cases i <;> rfl

/-- The action of a code on a node. -/
def actN (c : Code) (n : ℕ) : ℕ :=
  enc3 (fun i => xor (n.testBit (c.s i.val)) (c.msk.testBit i.val))

/-- The action of the inverse of a code on a node. -/
def actInvN (c : Code) (n : ℕ) : ℕ :=
  enc3 (fun i => xor (n.testBit (c.f i.val)) (c.msk.testBit (c.f i.val)))

/-- For every code `c : Code` and every `n : ℕ`, `actInvN c n < 8`: `actInvN c n` is `enc3` of a node of `W 3`, and `enc3_lt` bounds every such encoding below `8`. -/
theorem actInvN_lt (c : Code) (n : ℕ) : actInvN c n < 8 := enc3_lt _

/-- The action `act g` on the decoded node `dec3 n` equals the decoding of the numeric action `actN (codeOf g) n`: `actN` applies the code of `g` to the bits of `n`, and `dec3` reads the resulting bits back as coordinates. -/
theorem act_dec3 (g : Auto 3) (n : ℕ) : act g (dec3 n) = dec3 (actN (codeOf g) n) := by
  rw [actN, dec3_enc3]
  funext i
  simp only [act, dec3, codeOf_s]
  congr 1
  have := congrFun (dec3_enc3 g.mask) i
  simp only [dec3] at this
  exact this.symm

/-- The action of the inverse automorphism `g⁻¹` on the decoded node `dec3 n` equals the decoding of the numeric inverse action `actInvN (codeOf g) n`: `actInvN` uses the `f` fields (the values of `g.perm`) of `codeOf g` and the mask at those indices. -/
theorem act_inv_dec3 (g : Auto 3) (n : ℕ) : act g⁻¹ (dec3 n) = dec3 (actInvN (codeOf g) n) := by
  rw [actInvN, dec3_enc3]
  funext i
  simp only [act, dec3, codeOf_f, inv_perm, inv_mask, Equiv.Perm.inv_def, Equiv.symm_symm]
  congr 1
  have := congrFun (dec3_enc3 g.mask) (g.perm i)
  simp only [dec3] at this
  exact this.symm

/-- The 48 automorphisms of `Q_3`, as codes. -/
def codesLit : List Code :=
  [⟨0, 1, 2, 0, 1, 2, 0⟩, ⟨0, 1, 2, 0, 1, 2, 1⟩, ⟨0, 1, 2, 0, 1, 2, 2⟩, ⟨0, 1, 2, 0, 1, 2, 3⟩,
   ⟨0, 1, 2, 0, 1, 2, 4⟩, ⟨0, 1, 2, 0, 1, 2, 5⟩, ⟨0, 1, 2, 0, 1, 2, 6⟩, ⟨0, 1, 2, 0, 1, 2, 7⟩,
   ⟨0, 2, 1, 0, 2, 1, 0⟩, ⟨0, 2, 1, 0, 2, 1, 1⟩, ⟨0, 2, 1, 0, 2, 1, 2⟩, ⟨0, 2, 1, 0, 2, 1, 3⟩,
   ⟨0, 2, 1, 0, 2, 1, 4⟩, ⟨0, 2, 1, 0, 2, 1, 5⟩, ⟨0, 2, 1, 0, 2, 1, 6⟩, ⟨0, 2, 1, 0, 2, 1, 7⟩,
   ⟨1, 0, 2, 1, 0, 2, 0⟩, ⟨1, 0, 2, 1, 0, 2, 1⟩, ⟨1, 0, 2, 1, 0, 2, 2⟩, ⟨1, 0, 2, 1, 0, 2, 3⟩,
   ⟨1, 0, 2, 1, 0, 2, 4⟩, ⟨1, 0, 2, 1, 0, 2, 5⟩, ⟨1, 0, 2, 1, 0, 2, 6⟩, ⟨1, 0, 2, 1, 0, 2, 7⟩,
   ⟨2, 0, 1, 1, 2, 0, 0⟩, ⟨2, 0, 1, 1, 2, 0, 1⟩, ⟨2, 0, 1, 1, 2, 0, 2⟩, ⟨2, 0, 1, 1, 2, 0, 3⟩,
   ⟨2, 0, 1, 1, 2, 0, 4⟩, ⟨2, 0, 1, 1, 2, 0, 5⟩, ⟨2, 0, 1, 1, 2, 0, 6⟩, ⟨2, 0, 1, 1, 2, 0, 7⟩,
   ⟨1, 2, 0, 2, 0, 1, 0⟩, ⟨1, 2, 0, 2, 0, 1, 1⟩, ⟨1, 2, 0, 2, 0, 1, 2⟩, ⟨1, 2, 0, 2, 0, 1, 3⟩,
   ⟨1, 2, 0, 2, 0, 1, 4⟩, ⟨1, 2, 0, 2, 0, 1, 5⟩, ⟨1, 2, 0, 2, 0, 1, 6⟩, ⟨1, 2, 0, 2, 0, 1, 7⟩,
   ⟨2, 1, 0, 2, 1, 0, 0⟩, ⟨2, 1, 0, 2, 1, 0, 1⟩, ⟨2, 1, 0, 2, 1, 0, 2⟩, ⟨2, 1, 0, 2, 1, 0, 3⟩,
   ⟨2, 1, 0, 2, 1, 0, 4⟩, ⟨2, 1, 0, 2, 1, 0, 5⟩, ⟨2, 1, 0, 2, 1, 0, 6⟩, ⟨2, 1, 0, 2, 1, 0, 7⟩]

/-- For every permutation `σ : Equiv.Perm (Fin 3)` and every mask node `w : W 3`, the code `codeOf ⟨σ, w⟩` of the automorphism with permutation `σ` and mask `w` belongs to the literal list `codesLit` of all `48` automorphism codes. -/
theorem codeOf_mem_aux : ∀ (σ : Equiv.Perm (Fin 3)) (w : W 3), codeOf ⟨σ, w⟩ ∈ codesLit := by
  decide +kernel

/-- For every automorphism `g : Auto 3`, `codeOf g` belongs to the literal list `codesLit`, by applying `codeOf_mem_aux` to `g.perm` and `g.mask`. -/
theorem codeOf_mem (g : Auto 3) : codeOf g ∈ codesLit := codeOf_mem_aux g.perm g.mask

/-- Every code `c` in the literal list `codesLit` is the code of some automorphism: there exist a permutation `σ : Equiv.Perm (Fin 3)` and a mask node `w : W 3` with `codeOf ⟨σ, w⟩ = c`. -/
theorem exists_codeOf_aux : ∀ c ∈ codesLit, ∃ σ : Equiv.Perm (Fin 3), ∃ w : W 3,
    codeOf ⟨σ, w⟩ = c := by
  decide +kernel

/-- Under the hypothesis `hc : c ∈ codesLit`, the code `c` is `codeOf g` for some automorphism `g : Auto 3`, obtained from the permutation and mask given by `exists_codeOf_aux`. -/
theorem exists_codeOf {c : Code} (hc : c ∈ codesLit) : ∃ g : Auto 3, codeOf g = c := by
  obtain ⟨σ, w, h⟩ := exists_codeOf_aux c hc
  exact ⟨⟨σ, w⟩, h⟩

/-- For every code `c` in `codesLit` and every `k < 3`, `c.s k < 3`: the `s` fields of the codes in `codesLit` are values of a permutation of `Fin 3`, hence below `3`. -/
theorem codesLit_s_lt : ∀ c ∈ codesLit, ∀ k < 3, c.s k < 3 := by decide +kernel

/-! ## Figure 6 as numbers -/

/-- An entry of Figure 6 as numbers: the representative's mask, the moving node, the coordinate. -/
structure E3 where
  rep : ℕ
  src : ℕ
  j : ℕ
deriving DecidableEq

/-- The mask of a list of nodes. -/
def maskL (l : List (W 3)) : ℕ := maskB (fun n => decide (dec3 n ∈ l))

/-- An entry as numbers. -/
def toN (e : T1Entry) : E3 := ⟨maskL e.rep, enc3 e.src, e.j⟩

/-- Figure 6 (with the fix in 4.4), as numbers. -/
def t1NLit : List E3 :=
  [⟨17, 0, 2⟩, ⟨20, 2, 1⟩, ⟨24, 3, 0⟩, ⟨28, 3, 0⟩, ⟨148, 7, 2⟩, ⟨21, 2, 1⟩, ⟨153, 3, 0⟩,
   ⟨149, 7, 2⟩, ⟨23, 1, 1⟩, ⟨29, 0, 2⟩, ⟨85, 6, 0⟩, ⟨105, 3, 0⟩, ⟨157, 7, 2⟩, ⟨93, 6, 2⟩,
   ⟨109, 5, 0⟩, ⟨125, 5, 0⟩, ⟨221, 7, 0⟩, ⟨189, 7, 0⟩, ⟨253, 5, 1⟩]

/-- Converting every entry of `t1Table` with `toN` (the mask as a number, `enc3` of the source node, and the coordinate `j`) yields exactly the literal list `t1NLit`. -/
theorem t1Table_map_toN : t1Table.map toN = t1NLit := by decide +kernel

/-- For every entry `e` in the literal list `t1NLit`, `e.j < 3`: the coordinate `j` of each Figure 6 entry is one of `0`, `1` or `2`. -/
theorem t1NLit_j_lt : ∀ e ∈ t1NLit, e.j < 3 := by decide

theorem t1NLit_rep_lt : ∀ e ∈ t1NLit, e.rep < 256 := by decide

theorem t1NLit_src_lt : ∀ e ∈ t1NLit, e.src < 8 := by decide

theorem emb_three (x : Fin 3 → Bool) : (emb x : W 3) = x := by
  funext i; simp [emb, i.isLt]

theorem setN_maskL (l : List (W 3)) : setN (maskL l) = l.toFinset := by
  ext x; rw [mem_setN, maskL, testBit_maskB, dec3_enc3]; simp [enc3_lt]

/-! ## The image of a mask -/

/-- The image of the mask `m` by the code `c`. -/
def imgN (c : Code) (m : ℕ) : ℕ := maskB (fun y => m.testBit (actInvN c y))

theorem testBit_eq_false_of_lt {r : ℕ} (hr : r < 256) {n : ℕ} (hn : ¬ n < 8) :
    r.testBit n = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem actSet_eq_setN_iff (g : Auto 3) (S : Finset (W 3)) {r : ℕ} (hr : r < 256) :
    actSet g S = setN r ↔ imgN (codeOf g) (maskOf S) = r := by
  have key : ∀ n, n < 8 → (dec3 n ∈ actSet g S ↔ (maskOf S).testBit (actInvN (codeOf g) n)) := by
    intro n _
    rw [mem_actSet, act_inv_dec3, mem_iff_testBit_maskOf, enc3_dec3 _ (actInvN_lt _ _)]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < 8
    · rw [Bool.eq_iff_iff, imgN, testBit_maskB, ← key n hn, h, mem_setN, enc3_dec3 n hn]
      simp [hn]
    · rw [testBit_eq_false_of_lt hr hn]
      exact testBit_eq_false_of_lt (maskB_lt _) hn
  · intro h
    ext x
    have := key (enc3 x) (enc3_lt x)
    rw [dec3_enc3] at this
    rw [this, mem_setN, ← h, imgN, testBit_maskB]
    simp [enc3_lt]

/-! ## The moves, all at once -/

/-- A fold that sets bits. -/
theorem testBit_foldr_or {α : Type*} (L : List α) (F : α → ℕ → ℕ) (Q : α → ℕ → Prop)
    (hF : ∀ x acc i, (F x acc).testBit i ↔ acc.testBit i ∨ Q x i) (a i : ℕ) :
    (L.foldr F a).testBit i ↔ a.testBit i ∨ ∃ x ∈ L, Q x i := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.foldr_cons, hF, ih]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
    exact or_congr_right or_comm

theorem testBit_ite_or (P : Prop) [Decidable P] (acc k i : ℕ) :
    (if P then acc ||| 2 ^ k else acc).testBit i ↔ acc.testBit i ∨ (P ∧ k = i) := by
  split_ifs with h
  · simp [Nat.testBit_or, Nat.testBit_two_pow, h]
  · simp [h]

/-- The contribution of one code: the moves of Figure 6 seen through it. -/
def codeMoves (m : ℕ) (c : Code) (acc : ℕ) : ℕ :=
  t1NLit.foldr (fun e acc' =>
    if imgN c m = e.rep then acc' ||| 2 ^ (3 * actInvN c e.src + c.s e.j) else acc') acc

/-- **The moves of every node of the mask `m`**, three bits per node: bit `3 q + j` is set when
the robot at `q` may flip `j`. -/
def fl3All (m : ℕ) : ℕ := codesLit.foldr (codeMoves m) 0

theorem testBit_fl3All (m i : ℕ) : (fl3All m).testBit i ↔
    ∃ c ∈ codesLit, ∃ e ∈ t1NLit, imgN c m = e.rep ∧ 3 * actInvN c e.src + c.s e.j = i := by
  rw [fl3All, testBit_foldr_or codesLit (codeMoves m)
    (fun c i => ∃ e ∈ t1NLit, imgN c m = e.rep ∧ 3 * actInvN c e.src + c.s e.j = i)]
  · simp
  · intro c acc i
    exact testBit_foldr_or t1NLit
      (fun e acc' => if imgN c m = e.rep then acc' ||| 2 ^ (3 * actInvN c e.src + c.s e.j) else acc')
      (fun e i => imgN c m = e.rep ∧ 3 * actInvN c e.src + c.s e.j = i)
      (fun e acc' i => testBit_ite_or _ acc' _ i) acc i

/-- The coordinates the robot at `p` may flip in the mask `m` (three bits). -/
def movesN (m p : ℕ) : ℕ := (fl3All m >>> (3 * p)) % 2 ^ 3

theorem testBit_movesN (m p : ℕ) {j : ℕ} (hj : j < 3) :
    (movesN m p).testBit j ↔ (fl3All m).testBit (3 * p + j) := by
  rw [movesN, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [hj, decide_true, Bool.true_and]

/-- In `Q_3` the bounding sub-cube has at most three dimensions. -/
theorem card_free_le_three (S : Finset (W 3)) : (free S).card ≤ 3 :=
  (Finset.card_le_univ _).trans (by simp)

/-- The T1 moves of one automorphism, as numbers. -/
theorem coreT1_iff (g : Auto 3) (S : Finset (W 3)) (p : W 3) (j : Fin 3) :
    g.perm j ∈ coreT1 (actSet g S) (act g p) ↔
      ∃ e ∈ t1NLit, imgN (codeOf g) (maskOf S) = e.rep ∧
        3 * actInvN (codeOf g) e.src + (codeOf g).s e.j = 3 * enc3 p + j.val := by
  simp only [coreT1, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← t1Table_map_toN]
  simp only [List.mem_map, exists_exists_and_eq_and]
  apply exists_congr; intro e
  apply and_congr_right; intro he
  have hN : toN e ∈ t1NLit := t1Table_map_toN ▸ List.mem_map_of_mem he
  have hj3 : e.j < 3 := t1NLit_j_lt _ hN
  have hr : maskL e.rep < 256 := t1NLit_rep_lt _ hN
  simp only [toN, emb_three]
  rw [List.map_id'' emb_three, ← setN_maskL, actSet_eq_setN_iff g S hr]
  apply and_congr_right; intro _
  -- the moving node and the coordinate
  have hsrc : act g p = e.src ↔ actInvN (codeOf g) (enc3 e.src) = enc3 p := by
    have hi : act g⁻¹ e.src = dec3 (actInvN (codeOf g) (enc3 e.src)) := by
      rw [← act_inv_dec3, dec3_enc3]
    constructor
    · intro h
      have hp : p = act g⁻¹ e.src := by rw [← h, act_inv_act]
      rw [hp, hi, enc3_dec3 _ (actInvN_lt _ _)]
    · intro h
      have hp : p = act g⁻¹ e.src := by rw [hi, h, dec3_enc3]
      rw [hp, act_act_inv]
  have hcoord : (g.perm j).val = e.j ↔ (codeOf g).s e.j = j.val := by
    have : (codeOf g).s e.j = (g.perm.symm ⟨e.j, hj3⟩).val := codeOf_s g ⟨e.j, hj3⟩
    rw [this]
    constructor
    · intro h
      have : g.perm j = ⟨e.j, hj3⟩ := Fin.ext h
      rw [← this]; simp
    · intro h
      have : g.perm.symm ⟨e.j, hj3⟩ = j := Fin.ext h
      rw [← this]; simp
  rw [hsrc, hcoord]
  have h1 : (codeOf g).s e.j < 3 := codesLit_s_lt _ (codeOf_mem g) _ hj3
  have h2 := actInvN_lt (codeOf g) (enc3 e.src)
  have h3 := enc3_lt p
  have h4 := j.isLt
  omega

/-- **The copy is exact on `2 ≤ |S| ≤ 7`.** -/
theorem mem_ahFlips_iff_movesN {S : Finset (W 3)} (h1 : ¬ S.card ≤ 1) (h8 : S.card ≠ 8)
    (p : W 3) (j : Fin 3) :
    j ∈ ahFlips S p ↔ (movesN (maskOf S) (enc3 p)).testBit j.val := by
  rw [mem_ahFlips_T1 h1 (card_free_le_three S) h8, testBit_movesN _ _ j.isLt, testBit_fl3All]
  simp only [coreT1_iff]
  constructor
  · rintro ⟨g, e, he, h⟩
    exact ⟨codeOf g, codeOf_mem g, e, he, h⟩
  · rintro ⟨c, hc, e, he, h⟩
    obtain ⟨g, rfl⟩ := exists_codeOf hc
    exact ⟨g, e, he, h⟩

/-- `Q_3` has eight nodes. -/
theorem card_univ_W3 : (Finset.univ : Finset (W 3)).card = 8 := by
  simp [Finset.card_univ]

/-- **Every move of `ahFlips` is in the copy**, for every occupied set of `Q_3`. -/
theorem movesN_of_mem_ahFlips {S : Finset (W 3)} {p : W 3} {j : Fin 3}
    (h : j ∈ ahFlips S p) : (movesN (maskOf S) (enc3 p)).testBit j.val := by
  by_cases h1 : S.card ≤ 1
  · rw [ahFlips_gathered h1] at h; simp at h
  by_cases h8 : S.card = 8
  · have hS : S = Finset.univ := Finset.eq_univ_of_card S (by rw [h8]; simp)
    rw [mem_ahFlips_full3 (card_free_le_three S) h8, hS] at h
    simp at h
  exact (mem_ahFlips_iff_movesN h1 h8 p j).1 h

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
