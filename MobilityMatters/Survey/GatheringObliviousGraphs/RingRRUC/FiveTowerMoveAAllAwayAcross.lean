module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Awntick
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, the pair robots step away: case AllAwayAcross

Piece of hub task 1404 (`RingRRUC.fiveTower_moveA`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` moves (the adversary picks the side).
Case: no robot of a four-node configuration can stay; ends only away from the hole, inners can move across.
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Splits a type `α` by a decidable predicate `P` into the subtype of elements satisfying `P` and the subtype of elements not satisfying `P`. The equivalence sends `x` to the left summand with proof `P x` when `P x` holds and to the right summand with proof `¬ P x` otherwise, and sends either summand back by forgetting its proof. -/
def aaacPartition {α : Type*} (P : α → Prop) [DecidablePred P] :
    α ≃ ({x // P x} ⊕ {x // ¬ P x}) where
  toFun x := if h : P x then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by by_cases h : P x <;> simp [h]
  right_inv x := by rcases x with ⟨x, h⟩ | ⟨x, h⟩ <;> simp [h]

/-- Transports `Fin m` along an equality `h : m = n` to `Fin n`. The resulting equivalence is the identity once the equality is substituted, so it only reindexes the bound. -/
def aaacCastFin {m n : ℕ} (h : m = n) : Fin m ≃ Fin n := by
  subst n
  exact Equiv.refl _

/-- Transporting `i : Fin m` along `h : m = n` with `aaacCastFin h` does not change its underlying natural number: `(aaacCastFin h i).val = i.val`. -/
private theorem aaacCastFin_val {m n : ℕ} (h : m = n) (i : Fin m) :
    (aaacCastFin h i).val = i.val := by
  cases h
  rfl

/-- Given `g : Fin k → ℕ` bounded by `2`, i.e. `∀ j, g j ≤ 2`, produces a permutation `e` of `Fin k` whose index order respects `g`: whenever `g i < g j` then `(e i).val < (e j).val`. Thus indices with smaller `g`-value come first in the `e`-ordering, grouping values `0`, `1` and `2` in that order. -/
private theorem aaacOrder {k : ℕ} (g : Fin k → ℕ) (hg : ∀ j, g j ≤ 2) :
    ∃ e : Equiv.Perm (Fin k), ∀ i j, g i < g j → (e i).val < (e j).val := by
  classical
  let P : Fin k → Prop := fun j => g j = 0
  let Q : {j // ¬ P j} → Prop := fun j => g j.val = 1
  let A := Fintype.card {j // P j}
  let B := Fintype.card {j // Q j}
  let C := Fintype.card {j // ¬ Q j}
  let p := aaacPartition P
  let q := aaacPartition Q
  let e₀ : {j // P j} ≃ Fin A := Fintype.equivFin _
  let e₁ : {j // Q j} ≃ Fin B := Fintype.equivFin _
  let e₂ : {j // ¬ Q j} ≃ Fin C := Fintype.equivFin _
  let f' : {j // ¬ P j} ≃ Fin (B + C) :=
    q.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)
  let f : Fin k ≃ Fin (A + (B + C)) :=
    p.trans ((Equiv.sumCongr e₀ f').trans finSumFinEquiv)
  have hsize : A + (B + C) = k := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr f).symm
  let e := f.trans (aaacCastFin hsize)
  have hval (j : Fin k) : (e j).val = (f j).val := aaacCastFin_val hsize (f j)
  have hA (j : Fin k) (hj : g j = 0) : (e j).val < A := by
    have hp : p j = Sum.inl ⟨j, hj⟩ := by
      have h : P j := hj
      simp [p, aaacPartition, h]
    rw [hval]
    change (finSumFinEquiv ((Equiv.sumCongr e₀ f') (p j))).val < A
    rw [hp]
    exact (e₀ ⟨j, hj⟩).isLt
  have hB (j : Fin k) (hj : g j = 1) :
      A ≤ (e j).val ∧ (e j).val < A + B := by
    have hj₀ : ¬ P j := by change g j ≠ 0; omega
    let x : {j // ¬ P j} := ⟨j, hj₀⟩
    have hx : Q x := hj
    have hp : p j = Sum.inr x := by simp [p, aaacPartition, hj₀, x]
    have hq : q x = Sum.inl ⟨x, hx⟩ := by simp [q, aaacPartition, hx]
    have hh : (f j).val = A + (e₁ ⟨x, hx⟩).val := by
      change (finSumFinEquiv ((Equiv.sumCongr e₀ f') (p j))).val = _
      rw [hp]
      change (finSumFinEquiv
        (Sum.inr (finSumFinEquiv ((Equiv.sumCongr e₁ e₂) (q x))))).val = _
      rw [hq]
      rfl
    have hlt : (e₁ ⟨x, hx⟩).val < B := (e₁ ⟨x, hx⟩).isLt
    rw [hval, hh]
    omega
  have hC (j : Fin k) (hj : g j = 2) : A + B ≤ (e j).val := by
    have hj₀ : ¬ P j := by change g j ≠ 0; omega
    let x : {j // ¬ P j} := ⟨j, hj₀⟩
    have hx : ¬ Q x := by change g j ≠ 1; omega
    have hp : p j = Sum.inr x := by simp [p, aaacPartition, hj₀, x]
    have hq : q x = Sum.inr ⟨x, hx⟩ := by simp [q, aaacPartition, hx]
    have hh : (f j).val = A + (B + (e₂ ⟨x, hx⟩).val) := by
      change (finSumFinEquiv ((Equiv.sumCongr e₀ f') (p j))).val = _
      rw [hp]
      change (finSumFinEquiv
        (Sum.inr (finSumFinEquiv ((Equiv.sumCongr e₁ e₂) (q x))))).val = _
      rw [hq]
      rfl
    rw [hval, hh]
    omega
  refine ⟨e, ?_⟩
  intro i j hij
  have hjmax := hg j
  have hi : g i = 0 ∨ g i = 1 := by omega
  have hj : g j = 1 ∨ g j = 2 := by omega
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact lt_of_lt_of_le (hA i hi) (hB j hj).1
  · have := hA i hi
    have := hC j hj
    omega
  · omega
  · exact lt_of_lt_of_le (hB i hi).2 (hC j hj)

/-- Division and remainder for a number written as `t = r + k * q`, given `hk : 0 < k`, `hr : r < k` and `ht : t = r + k * q`. Concludes `t / k = q ∧ t % k = r`. -/
private theorem aaacDivMod {k q r t : ℕ} (hk : 0 < k) (hr : r < k)
    (ht : t = r + k * q) : t / k = q ∧ t % k = r :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.tick_div_mod hk hr ht

/-- Describes one tick of the quotient-remainder clock for `t` with `hk : 0 < k`. Either the tick does not wrap, so `(t + 1) / k = t / k` and `(t + 1) % k = t % k + 1`, or it wraps, so `(t + 1) / k = t / k + 1`, `(t + 1) % k = 0` and `t % k + 1 = k`. -/
private theorem aaacTick (k t : ℕ) (hk : 0 < k) :
    ((t + 1) / k = t / k ∧ (t + 1) % k = t % k + 1) ∨
    ((t + 1) / k = t / k + 1 ∧ (t + 1) % k = 0 ∧ t % k + 1 = k) :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.tick_step k t hk

/-- Each robot takes one backward step per epoch, at its assigned rank. -/
def aaacPos {n k : ℕ} (c : Fin k → ZMod n) (e : Equiv.Perm (Fin k))
    (t : ℕ) (j : Fin k) : ZMod n :=
  c j - (↑(t / k) : ZMod n) - (if (e j).val < t % k then 1 else 0)

/-- One-step update of `aaacPos c e t j` under `hk : 0 < k`. If `(e j).val = t % k`, robot `j` is the one activated at tick `t` and its position decreases by `1`; otherwise its position is unchanged at `t + 1`. -/
private theorem aaacPos_succ {n k : ℕ} (c : Fin k → ZMod n) (e : Equiv.Perm (Fin k))
    (hk : 0 < k) (t : ℕ) (j : Fin k) :
    aaacPos c e (t + 1) j =
      if (e j).val = t % k then aaacPos c e t j - 1 else aaacPos c e t j := by
  unfold aaacPos
  rcases aaacTick k t hk with ⟨hd, hm⟩ | ⟨hd, hm, hlast⟩
  · rw [hd, hm]
    by_cases he : (e j).val = t % k
    · have hn : ¬ (e j).val < t % k := by omega
      have hl : (e j).val < t % k + 1 := by omega
      simp only [if_pos he, if_neg hn, if_pos hl, sub_zero]
    · have hl : ((e j).val < t % k + 1) ↔ ((e j).val < t % k) := by omega
      simp only [hl, if_neg he]
  · rw [hd, hm]
    have hj := (e j).isLt
    by_cases he : (e j).val = t % k
    · have hn : ¬ (e j).val < t % k := by omega
      simp only [Nat.not_lt_zero, if_false, if_pos he, if_neg hn, sub_zero,
        Nat.cast_add, Nat.cast_one, sub_sub]
    · have hl : (e j).val < t % k := by omega
      simp only [Nat.not_lt_zero, if_false, if_neg he, if_pos hl, sub_zero,
        Nat.cast_add, Nat.cast_one, sub_sub]

/-- Classifies a node `x : ZMod n` into one of three groups: group `0` when `x = 0`, group `1` when `x = 3`, and group `2` otherwise (in particular for `x = 1`). Used to order the start nodes `0`, `1` and `3`. -/
def aaacGroup {n : ℕ} (x : ZMod n) : ℕ :=
  if x = 0 then 0 else if x = 3 then 1 else 2

/-- Relative offset of `x` from `p` in `ZMod n`, defined as `x - p`, minus one extra step when `aaacGroup x < aaacGroup p` and otherwise just `x - p`. The extra step accounts for robots in an earlier `aaacGroup` having already taken a backward step. -/
def aaacOffset {n : ℕ} (p x : ZMod n) : ZMod n :=
  x - p - (if aaacGroup x < aaacGroup p then 1 else 0)

/-- On the 5-ring (`h5 : n = 5`), for `p` and `x` both in `{0, 1, 3}` with `x ≠ p`, the two nodes lie in different `aaacGroup` groups, and `aaacOffset p x` is either `1` or `3`. -/
private theorem aaacOther {n : ℕ} (h5 : n = 5) :
    ∀ p x : ZMod n, (p = 0 ∨ p = 1 ∨ p = 3) → (x = 0 ∨ x = 1 ∨ x = 3) →
      x ≠ p → aaacGroup x ≠ aaacGroup p ∧ (aaacOffset p x = 1 ∨ aaacOffset p x = 3) := by
  subst n
  rintro p x (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide

/-- On the 5-ring (`h5 : n = 5`), for every `p ∈ {0, 1, 3}` there is a node `x ∈ {0, 1, 3}` with `x ≠ p` and `aaacOffset p x = 1`, and there is (possibly a different) node `x ∈ {0, 1, 3}` with `x ≠ p` and `aaacOffset p x = 3`. -/
private theorem aaacOther_nodes {n : ℕ} (h5 : n = 5) :
    ∀ p : ZMod n, (p = 0 ∨ p = 1 ∨ p = 3) →
      (∃ x, (x = 0 ∨ x = 1 ∨ x = 3) ∧ x ≠ p ∧ aaacOffset p x = 1) ∧
      (∃ x, (x = 0 ∨ x = 1 ∨ x = 3) ∧ x ≠ p ∧ aaacOffset p x = 3) := by
  subst n
  rintro p (rfl | rfl | rfl)
  · exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩⟩
  · exact ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

/-- The occupancy mask relative to a robot's position: `z` is in the mask when `z ∈ {0, 1, 3}`, or, when `b = true`, also when `z = 4`. The flag `b` records whether a robot already stepped away onto node `4` relative to the active robot. -/
abbrev aaacMask {n : ℕ} (b : Bool) (z : ZMod n) : Prop :=
  z = 0 ∨ z = 1 ∨ z = 3 ∨ (b = true ∧ z = 4)

private theorem aaacRelative {n k : ℕ} (c : Fin k → ZMod n) (e : Equiv.Perm (Fin k))
    (t : ℕ) (a j : Fin k) (ha : (e a).val = t % k) :
    aaacPos c e t j - aaacPos c e t a =
      c j - c a - (if (e j).val < t % k then 1 else 0) := by
  have hn : ¬ (e a).val < t % k := by omega
  simp only [aaacPos, if_neg hn, sub_zero]
  abel

private theorem aaacSupport {n k : ℕ} (h5 : n = 5)
    (c : Fin k → ZMod n) (e : Equiv.Perm (Fin k)) (t : ℕ) (a : Fin k)
    (ha : (e a).val = t % k)
    (hOcc : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, c j = x)
    (horder : ∀ i j, aaacGroup (c i) < aaacGroup (c j) → (e i).val < (e j).val)
    (b : Bool) (hb : b = true ↔ ∃ j, c j = c a ∧ (e j).val < t % k) :
    ∀ x, aaacMask b (x - aaacPos c e t a) ↔ ∃ j, aaacPos c e t j = x := by
  let p := aaacPos c e t a
  have hca := (hOcc (c a)).2 ⟨a, rfl⟩
  have hsame (j : Fin k) (hj : c j = c a) :
      aaacPos c e t j - p = if (e j).val < t % k then 4 else 0 := by
    change aaacPos c e t j - aaacPos c e t a = _
    rw [aaacRelative c e t a j ha, hj, sub_self]
    have hfour : (0 : ZMod n) - 1 = 4 := by subst n; decide
    by_cases ht : (e j).val < t % k
    · simpa only [if_pos ht] using hfour
    · simp only [if_neg ht, sub_zero]
  have hother (j : Fin k) (hj : c j ≠ c a) :
      aaacPos c e t j - p = aaacOffset (c a) (c j) := by
    have hn := (aaacOther h5 _ _ hca ((hOcc (c j)).2 ⟨j, rfl⟩) hj).1
    have hcmp : (e j).val < t % k ↔ aaacGroup (c j) < aaacGroup (c a) := by
      constructor
      · intro h
        by_contra h'
        have hc : aaacGroup (c a) < aaacGroup (c j) := by omega
        have := horder a j hc
        omega
      · intro h
        simpa only [ha] using horder j a h
    change aaacPos c e t j - aaacPos c e t a = _
    rw [aaacRelative c e t a j ha]
    simp only [aaacOffset, hcmp]
  have hcancel (j : Fin k) (x : ZMod n) (h : aaacPos c e t j - p = x - p) :
      aaacPos c e t j = x := by
    simpa only [sub_add_cancel] using congrArg (fun z : ZMod n => z + p) h
  intro x
  change aaacMask b (x - p) ↔ _
  constructor
  · rintro (hx | hx | hx | ⟨hbt, hx⟩)
    · exact ⟨a, hcancel a x (by simpa only [p, sub_self] using hx.symm)⟩
    · obtain ⟨u, hu, hne, hoff⟩ := (aaacOther_nodes h5 _ hca).1
      obtain ⟨j, hj⟩ := (hOcc u).1 hu
      have hn : c j ≠ c a := by simpa only [hj] using hne
      exact ⟨j, hcancel j x (by rw [hother j hn, hj, hoff, hx])⟩
    · obtain ⟨u, hu, hne, hoff⟩ := (aaacOther_nodes h5 _ hca).2
      obtain ⟨j, hj⟩ := (hOcc u).1 hu
      have hn : c j ≠ c a := by simpa only [hj] using hne
      exact ⟨j, hcancel j x (by rw [hother j hn, hj, hoff, hx])⟩
    · obtain ⟨j, hj, ht⟩ := hb.mp hbt
      exact ⟨j, hcancel j x (by rw [hsame j hj, if_pos ht, hx])⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : c j = c a
    · by_cases ht : (e j).val < t % k
      · exact Or.inr (Or.inr (Or.inr ⟨hb.mpr ⟨j, hj, ht⟩, (hsame j hj).trans (if_pos ht)⟩))
      · exact Or.inl ((hsame j hj).trans (if_neg ht))
    · rcases (aaacOther h5 _ _ hca ((hOcc (c j)).2 ⟨j, rfl⟩) hj).2 with h | h
      · exact Or.inr (Or.inl ((hother j hj).trans h))
      · exact Or.inr (Or.inr (Or.inl ((hother j hj).trans h)))

def aaacV1 {n : ℕ} (z : ZMod n) : ℕ :=
  if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0

def aaacVReverse {n : ℕ} (z : ZMod n) : ℕ :=
  if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0

def aaacVForward {n : ℕ} (z : ZMod n) : ℕ :=
  if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0

private theorem aaacView_five {n : ℕ} (h5 : n = 5) :
    (∀ z : ZMod n, (if aaacMask false (sign true * z) then 1 else 0) = aaacV1 z) ∧
    (∀ z : ZMod n, (if aaacMask true (sign false * z) then 1 else 0) = aaacVReverse z) ∧
    (∀ z : ZMod n, (if aaacMask true (sign true * z) then 1 else 0) = aaacVForward z) := by
  subst n
  refine ⟨?_, ?_, ?_⟩ <;>
    first
    | decide
    | intro z
      fin_cases z <;> decide

private theorem aaacRead {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n)
    (p : ZMod n) (b : Bool) (hP : ∀ x, aaacMask b (x - p) ↔ ∃ j, c j = x) :
    (b = false → view .none c p true = aaacV1) ∧
    (b = true → view .none c p false = aaacVReverse) ∧
    (b = true → view .none c p true = aaacVForward) := by
  have hv (o : Bool) :
      view .none c p o = fun z => if aaacMask b (sign o * z) then 1 else 0 := by
    rw [tower5_view_indicator c (fun x => aaacMask b (x - p)) hP]
    funext z
    have h : p + sign o * z - p = sign o * z := by abel
    rw [h]
  obtain ⟨hzero, hrev, hfwd⟩ := aaacView_five h5
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    subst b
    exact (hv true).trans (funext hzero)
  · intro hb
    subst b
    exact (hv false).trans (funext hrev)
  · intro hb
    subst b
    exact (hv true).trans (funext hfwd)

private theorem aaacDest {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (j : Fin alg.robots) (o : Bool)
    (hm : alg.move n (view .none c (c j) o) = (if o then .bwd else .fwd)) :
    dest .none alg c o j = c j - 1 := by
  subst n
  cases o <;> unfold dest <;> rw [hm] <;> generalize c j = p <;>
    first
    | revert p
      decide
    | fin_cases p <;> decide

private theorem aaacMove {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (e : Equiv.Perm (Fin alg.robots))
    (t : ℕ) (a : Fin alg.robots) (ha : (e a).val = t % alg.robots)
    (hOcc : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, c j = x)
    (horder : ∀ i j, aaacGroup (c i) < aaacGroup (c j) → (e i).val < (e j).val)
    (h1 : alg.move n aaacV1 = .bwd)
    (hX : alg.move n aaacVReverse = .fwd ∨ alg.move n aaacVForward = .bwd) :
    ∃ o : Bool, dest .none alg (aaacPos c e t) o a = aaacPos c e t a - 1 := by
  by_cases hb : ∃ j, c j = c a ∧ (e j).val < t % alg.robots
  · have ht : true = true ↔ ∃ j, c j = c a ∧ (e j).val < t % alg.robots :=
      ⟨fun _ => hb, fun _ => rfl⟩
    have hv := aaacRead h5 _ _ true (aaacSupport h5 c e t a ha hOcc horder true ht)
    rcases hX with h | h
    · refine ⟨false, aaacDest h5 alg _ a false ?_⟩
      rw [hv.2.1 rfl]
      exact h
    · refine ⟨true, aaacDest h5 alg _ a true ?_⟩
      rw [hv.2.2 rfl]
      exact h
  · have hf : false = true ↔ ∃ j, c j = c a ∧ (e j).val < t % alg.robots := by
      simp [hb]
    have hv := aaacRead h5 _ _ false (aaacSupport h5 c e t a ha hOcc horder false hf)
    refine ⟨true, aaacDest h5 alg _ a true ?_⟩
    rw [hv.1 rfl]
    exact h1

private theorem aaacSeparate {n k : ℕ} (h5 : n = 5) (c : Fin k → ZMod n)
    (e : Equiv.Perm (Fin k)) (t : ℕ) (i j : Fin k) (hi : c i = 0) (hj : c j = 3) :
    aaacPos c e t i ≠ aaacPos c e t j := by
  have hne (u v : ZMod n) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
      (0 : ZMod n) - u ≠ 3 - v := by
    subst n
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  intro h
  have hc (x d : ZMod n) :
      x - (↑(t / k) : ZMod n) - d + (↑(t / k) : ZMod n) = x - d := by abel
  have hh := congrArg (fun x : ZMod n => x + (↑(t / k) : ZMod n)) h
  simp only [aaacPos, hc, hi, hj] at hh
  exact hne _ _ (by split <;> simp) (by split <;> simp) hh

/-- **The 5-ring tower start, the pair robots step away: AllAwayAcross** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_moveA_allAwayAcross
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hX : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨hall, ⟨a₀, _, _, ha₀, _⟩, ⟨a₁, ha₁⟩, ⟨a₃, ha₃⟩⟩ := hn
  let c := w.start alg.robots
  have hOcc (x : ZMod w.n) : (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, c j = x := by
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩, ⟨a₃, ha₃⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hg (j : Fin alg.robots) : aaacGroup (c j) ≤ 2 := by
    unfold aaacGroup
    split
    · omega
    · split <;> omega
  obtain ⟨e, he⟩ := aaacOrder (fun j => aaacGroup (c j)) hg
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt a₀.isLt
  let r (t : ℕ) : Fin alg.robots := e.symm ⟨t % alg.robots, Nat.mod_lt t hk⟩
  have hr (t : ℕ) : (e (r t)).val = t % alg.robots := by simp [r]
  let pos := aaacPos c e
  have hmove (t : ℕ) :
      ∃ o : Bool, dest .none alg (pos t) o (r t) = pos t (r t) - 1 :=
    aaacMove h5 alg c e t (r t) (hr t) hOcc he h1 hX
  choose orient horient using hmove
  let active (t : ℕ) : Set (Fin alg.robots) := {r t}
  have hsched : axes.scheduler.allows axes.order active := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, e.symm, fun t j htj => ?_⟩
    · intro a t
      let t' := (e a).val + alg.robots * t
      have hmul : t ≤ alg.robots * t := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right t (show 1 ≤ alg.robots from hk)
      have hge : t ≤ t' := by dsimp [t']; omega
      have hmod : t' % alg.robots = (e a).val := (aaacDivMod hk (e a).isLt rfl).2
      have hidx : (⟨t' % alg.robots, Nat.mod_lt t' hk⟩ : Fin alg.robots) = e a :=
        Fin.ext hmod
      refine ⟨t', hge, ?_⟩
      simp only [active, r, hidx, Equiv.symm_apply_apply, Set.mem_singleton_iff]
    · have hj : (⟨t % alg.robots, Nat.mod_lt t hk⟩ : Fin alg.robots) = j := Fin.ext htj
      simp only [active, r, hj]
  refine ⟨⟨pos, active, fun t _ => orient t, ?_, ?_, ?_, hsched⟩, ?_⟩
  · funext j
    simp [pos, aaacPos, c]
  · intro t j hj
    have hjr : j = r t := by simpa only [active, Set.mem_singleton_iff] using hj
    subst j
    rw [hm, horient t]
    exact (aaacPos_succ c e hk t (r t)).trans (if_pos (hr t))
  · intro t j hj
    have hjr : j ≠ r t := by simpa only [active, Set.mem_singleton_iff] using hj
    have hne : (e j).val ≠ t % alg.robots := fun h =>
      hjr (e.injective (Fin.ext (h.trans (hr t).symm)))
    exact (aaacPos_succ c e hk t j).trans (if_neg hne)
  · apply not_gathers_of_forall
    intro t hgathered
    exact aaacSeparate h5 c e t a₀ a₃ ha₀ ha₃ (hgathered a₀ a₃)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
