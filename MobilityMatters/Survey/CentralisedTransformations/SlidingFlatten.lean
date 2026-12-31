module

public import MobilityMatters.Survey.CentralisedTransformations.Goal
public import MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten.Phases
public import Mathlib.Tactic

@[expose] public section

/-!
# Centralised transformations, rotations and slidings: every connected shape flattens to a line

[Michail2019Transformation] §5, Theorem 14 (p. 29), with the move count of Theorem 15
(p. 29–30): a connected shape of `n` modules is transformed into a spanning line by rotations and
slidings, one module moving per step, in `O(n²)` moves.  Used by
`Survey/CentralisedTransformations/Rows/Sliding.lean` (hub task 763) for the upper row
`obligation_Michail2019Transformation_sliding_0_moves` and the optimality row of the variant.

**The proof is not the paper's.**  It does not use Theorem 14's Lemmas 11–13 (nor
`flatten_of_walk_removable` of `SlidingFlatten/Phases.lean`): it uses its own strategy, in which
modules are carried in pairs (two-module carriers) outside the bounding box of the shape and
assembled there into the line (`carrierBox`, `carrierPhase`).  The intermediate shapes of this run
may be disconnected; the generated model `model_sliding` does not ask for connectivity during the
run (declared deviation, audit hub task 178, `MODEL_NOTES`), so the result is weaker than
Theorem 14 on that point.

| Source | Lean name | Status |
|---|---|---|
| [Michail2019Transformation] Thm 14 (p. 29) with the count of Thm 15 (p. 29–30): any connected shape to a horizontal line in `O(n²)` moves | `flatten` | PROVED (hub task 1000; own two-module carrier strategy outside the bounding box, intermediate shapes may be disconnected, declared deviation of audit 178; not via Lemmas 11–13) |
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten

/-- The **horizontal line** of `n` modules: the cells `(k, 0)`, `k < n`. -/
def hline (n : ℕ) : Set Cell := {c | ∃ k : ℕ, k < n ∧ c = ((k : ℤ), 0)}

/-- `c` is a **run of `T` sequential moves**: at each step `t < T` one module moves from `p` to
`p'` by a rotation or a sliding (`Problems.RotationOrSlidingMove`), as in the goal
`RunGoalPlaced` of the family. -/
def SeqRun (c : ℕ → Set Cell) (T : ℕ) : Prop :=
  ∀ t < T, ∃ p p', Problems.RotationOrSlidingMove (c t) p p' ∧ c (t + 1) = insert p' (c t \ {p})

/-- `carrierRun A B k` says that `B` is reachable from `A` by a sequential run whose actual length `T` satisfies `T ≤ k`: some `c : ℕ → Set Cell` has `c 0 = A`, `c T = B` and `SeqRun c T`. -/
def carrierRun (A B : Set Cell) (k : ℕ) : Prop :=
  ∃ (c : ℕ → Set Cell) (T : ℕ), c 0 = A ∧ c T = B ∧ SeqRun c T ∧ T ≤ k

/-- `carrierBoth A B k` is `carrierRun` in both directions: `A` reaches `B` and `B` reaches `A`, each within `k` steps. -/
def carrierBoth (A B : Set Cell) (k : ℕ) : Prop :=
  carrierRun A B k ∧ carrierRun B A k

/-- The empty run stays at `A`: `carrierBoth A A 0`, witnessed by the constant sequence at `A` of length `0` in both directions. -/
private theorem carrierStay (A : Set Cell) : carrierBoth A A 0 := by
  have h : carrierRun A A 0 := ⟨fun _ => A, 0, rfl, rfl, fun _ ht => by omega, le_rfl⟩
  exact ⟨h, h⟩

/-- Concatenate runs: from `h : carrierRun A B k` and `g : carrierRun B D l`, the first run followed by the second gives `carrierRun A D (k + l)`. -/
private theorem carrierJoin {A B D : Set Cell} {k l : ℕ}
    (h : carrierRun A B k) (g : carrierRun B D l) : carrierRun A D (k + l) := by
  obtain ⟨c, T, h0, hT, hs, hk⟩ := h
  obtain ⟨d, U, g0, gU, gs, hl⟩ := g
  have hj : c T = d 0 := hT.trans g0.symm
  refine ⟨catRun c d T, T + U, ?_, ?_, catRun_steps hs gs hj, by omega⟩
  · rw [catRun_of_le (Nat.zero_le T), h0]
  · rw [catRun_add hj U, gU]

/-- The two-direction form of `carrierJoin`: from `carrierBoth A B k` and `carrierBoth B D l`, both directions of `A` to `D` are obtained within `k + l` steps. -/
private theorem carrierJoinBoth {A B D : Set Cell} {k l : ℕ}
    (h : carrierBoth A B k) (g : carrierBoth B D l) : carrierBoth A D (k + l) :=
  ⟨carrierJoin h.1 g.1, by simpa only [Nat.add_comm l k] using carrierJoin g.2 h.2⟩

/-- Relax the step bound: if `h : carrierRun A B k` and `k ≤ l`, then the same run witnesses `carrierRun A B l`. -/
private theorem carrierWeaken {A B : Set Cell} {k l : ℕ}
    (h : carrierRun A B k) (hkl : k ≤ l) : carrierRun A B l := by
  obtain ⟨c, T, h0, hT, hs, hk⟩ := h
  exact ⟨c, T, h0, hT, hs, hk.trans hkl⟩

/-- The two-direction form of `carrierWeaken`: if `h : carrierBoth A B k` and `k ≤ l`, then the same runs witness `carrierBoth A B l`. -/
private theorem carrierWeakenBoth {A B : Set Cell} {k l : ℕ}
    (h : carrierBoth A B k) (hkl : k ≤ l) : carrierBoth A B l :=
  ⟨carrierWeaken h.1 hkl, carrierWeaken h.2 hkl⟩

/-- Removing a member `p ∈ A` and inserting `p` back restores `A`: `insert p (A \ {p}) = A`. -/
private theorem carrierRestore {A : Set Cell} {p : Cell} (hp : p ∈ A) :
    insert p (A \ {p}) = A := by
  ext z
  by_cases hz : z = p
  · subst z
    simp [hp]
  · simp [hz]

/-- Inserting `p` and `q` into `A` in either order gives the same set. -/
private theorem carrierSwap (A : Set Cell) (p q : Cell) :
    insert p (insert q A) = insert q (insert p A) := by
  ext z
  simp only [Set.mem_insert_iff]
  exact or_left_comm

/-- A single rotation or sliding moves the distinguished module `p` to `q`: if `p ∉ A` and `hm : Problems.RotationOrSlidingMove (insert p A) p q`, then `carrierRun (insert p A) (insert q A) 1`. -/
private theorem carrierOne {A : Set Cell} {p q : Cell} (hp : p ∉ A)
    (hm : Problems.RotationOrSlidingMove (insert p A) p q) :
    carrierRun (insert p A) (insert q A) 1 := by
  let c : ℕ → Set Cell := fun t => if t = 0 then insert p A else insert q A
  refine ⟨c, 1, by simp [c], by simp [c], ?_, le_rfl⟩
  intro t ht
  have h : t = 0 := by omega
  subst t
  refine ⟨p, q, by simpa [c] using hm, ?_⟩
  simp [c, insert_diff_self' hp]

/-- If `hu : u ∈ Problems.unit4` and `hw` says `w` is `Problems.rot90 u` or its negative (a unit direction perpendicular to `u`), then `u` and `w` are both nonzero and `u + w` is nonzero, `w` is also a unit direction, and `u` and `-u` are each `Problems.rot90 (-w)` or its negative. -/
private theorem carrierDirections {u w : Cell} (hu : u ∈ Problems.unit4)
    (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell)) :
    u ≠ 0 ∧ w ≠ 0 ∧ u + w ≠ 0 ∧ w ∈ Problems.unit4 ∧
      u ∈ ({Problems.rot90 (-w), -Problems.rot90 (-w)} : Set Cell) ∧
      -u ∈ ({Problems.rot90 (-w), -Problems.rot90 (-w)} : Set Cell) := by
  rcases unit4_cases hu with h | h | h | h <;> subst u <;>
    rcases mem_rot90 hw with h | h <;> subst w <;>
    norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.ext_iff]

/-- A cell `q` absent from `A` and different from `p` stays absent after inserting `p`: if `q ∉ A` and `q ≠ p`, then `q ∉ insert p A`. -/
private theorem carrierFresh {A : Set Cell} {p q : Cell}
    (hq : q ∉ A) (hqp : q ≠ p) : q ∉ insert p A := by
  simp [Set.mem_insert_iff, hqp, hq]

/-- Adding a nonzero offset `u` moves `p`: if `hu : u ≠ 0`, then `p + u ≠ p`. -/
private theorem carrierAddNe (p u : Cell) (hu : u ≠ 0) : p + u ≠ p := by
  intro h
  exact hu (add_left_cancel (h.trans (add_zero p).symm))

/-- A rotation moves the distinguished module `p` to `q = p + u + w` in one step, in either
direction: `hu` says `u` is a unit direction, `hw` says `w` is `Problems.rot90 u` or its
negative, `he` fixes `q`, `hp` and `hq` say `p` and `q` are outside `A`, `ha` says the
support cell `p + u` is in `A`, and `hs` says `p + w` is outside `A`. Then
`carrierBoth (insert p A) (insert q A) 1`. -/
private theorem carrierTurn {A : Set Cell} {p q : Cell} (u w : Cell)
    (hu : u ∈ Problems.unit4)
    (hw : w ∈ ({Problems.rot90 u, -Problems.rot90 u} : Set Cell))
    (he : q = p + u + w) (hp : p ∉ A) (ha : p + u ∈ A)
    (hs : p + w ∉ A) (hq : q ∉ A) :
    carrierBoth (insert p A) (insert q A) 1 := by
  subst q
  obtain ⟨hu0, hw0, huw0, hw4, _, hperp⟩ := carrierDirections hu hw
  have hqp : p + u + w ≠ p := by
    simpa only [add_assoc] using carrierAddNe p (u + w) huw0
  have hsq : p + w ≠ p + u + w := by
    intro h
    exact carrierAddNe p u hu0 (add_right_cancel h).symm
  constructor
  · exact carrierOne hp (Or.inl
      ⟨by simp, u, hu, w, hw, Set.mem_insert_of_mem _ ha,
        carrierFresh hs (carrierAddNe p w hw0), rfl, carrierFresh hq hqp⟩)
  · apply carrierOne hq
    refine Or.inl ⟨by simp, -w, neg_unit4 hw4, -u, hperp, ?_, ?_, ?_,
      carrierFresh hp hqp.symm⟩
    · rw [show p + u + w + -w = p + u by abel]
      exact Set.mem_insert_of_mem _ ha
    · rw [show p + u + w + -u = p + w by abel]
      exact carrierFresh hs hsq
    · abel

/-- A sliding moves the distinguished module `p` to `q = p + w` in one step, in either
direction: `hw` says `w` is a unit direction, `hv` says `v` is `Problems.rot90 w` or its
negative, `he` fixes `q`, `hp` and `hq` say `p` and `q` are outside `A`, `ha` says
`p + v` is in `A`, and `hb` says `p + w + v` is in `A`. Then
`carrierBoth (insert p A) (insert q A) 1`. -/
private theorem carrierSlide {A : Set Cell} {p q : Cell} (w v : Cell)
    (hw : w ∈ Problems.unit4)
    (hv : v ∈ ({Problems.rot90 w, -Problems.rot90 w} : Set Cell))
    (he : q = p + w) (hp : p ∉ A) (ha : p + v ∈ A)
    (hb : p + w + v ∈ A) (hq : q ∉ A) :
    carrierBoth (insert p A) (insert q A) 1 := by
  subst q
  obtain ⟨hw0, _, _, _, _, hperp⟩ := carrierDirections hw hv
  have hv' : v ∈ ({Problems.rot90 (-w), -Problems.rot90 (-w)} : Set Cell) := by
    rcases unit4_cases hw with h | h | h | h <;> subst w <;>
      rcases mem_rot90 hv with h | h <;> subst v <;>
      norm_num [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
  have hn := carrierAddNe p w hw0
  have he' : p + w + -w = p := by abel
  constructor
  · exact carrierOne hp (Or.inr
      ⟨by simp, w, hw, v, hv, Set.mem_insert_of_mem _ ha, Set.mem_insert_of_mem _ hb,
        rfl, carrierFresh hq hn⟩)
  · apply carrierOne hq
    refine Or.inr ⟨by simp, -w, neg_unit4 hw, v, hv', Set.mem_insert_of_mem _ hb,
      ?_, he'.symm, carrierFresh hp hn.symm⟩
    rw [he']
    exact Set.mem_insert_of_mem _ ha

/-- The optional cap above a column: `carrierCap A x y false = A`, and
`carrierCap A x y true = insert (x, y + 1) A`, adding the cell `(x, y + 1)` when the
boolean is `true`. -/
def carrierCap (A : Set Cell) (x y : ℤ) : Bool → Set Cell
  | false => A
  | true => insert (x, y + 1) A

/-- A two-cell column at `(x, y)` over `A`, with an optional cap: it is
`insert (x, y - 1) (insert (x, y) (carrierCap A x y loaded))`, so `loaded` adds the
further cell `(x, y + 1)`. -/
def carrierColumn (A : Set Cell) (x y : ℤ) (loaded : Bool) : Set Cell :=
  insert (x, y - 1) (insert (x, y) (carrierCap A x y loaded))

/-- The rectangle `l ≤ x ≤ r`, `d ≤ y ≤ h` contains no cell of `A`: for every such
`x` and `y`, `(x, y) ∉ A`. -/
def carrierClear (A : Set Cell) (l r d h : ℤ) : Prop :=
  ∀ x y, l ≤ x → x ≤ r → d ≤ y → y ≤ h → (x, y) ∉ A

/-- Roll a column one cell east in one step, in either direction: if
`hf : carrierClear A x (x + 1) (y - 1) (y + 1)`, then `carrierBoth (carrierColumn A x y b)`
`(insert (x + 1, y) (insert (x, y) (carrierCap A x y b))) 1`. -/
private theorem carrierRoll (A : Set Cell) (x y : ℤ) (b : Bool)
    (hf : carrierClear A x (x + 1) (y - 1) (y + 1)) :
    carrierBoth (carrierColumn A x y b)
      (insert (x + 1, y) (insert (x, y) (carrierCap A x y b))) 1 := by
  cases b <;> simp only [carrierColumn, carrierCap] <;>
    apply carrierTurn (0, 1) (1, 0) <;>
    norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.ext_iff, not_or]
  all_goals (repeat' apply And.intro) <;> first | omega | (apply hf <;> omega)

/-- Move a column one cell east, in either direction, within `3` steps: if
`hf : carrierClear A x (x + 1) (y - 1) (y + 1)`, then
`carrierBoth (carrierColumn A x y b) (carrierColumn A (x + 1) y b) 3`. -/
private theorem carrierEast (A : Set Cell) (x y : ℤ) (b : Bool)
    (hf : carrierClear A x (x + 1) (y - 1) (y + 1)) :
    carrierBoth (carrierColumn A x y b) (carrierColumn A (x + 1) y b) 3 := by
  cases b
  · have h : carrierBoth
        (insert (x, y) (insert (x + 1, y) A))
        (insert (x + 1, y - 1) (insert (x + 1, y) A)) 1 := by
      apply carrierTurn (1, 0) (0, -1) <;>
        norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.ext_iff, not_or]
      all_goals (repeat' apply And.intro) <;> first | omega | (apply hf <;> omega)
    have h' : carrierBoth (insert (x + 1, y) (insert (x, y) A))
        (carrierColumn A (x + 1) y false) 1 := by
      simpa only [carrierColumn, carrierCap, carrierSwap] using h
    exact carrierWeakenBoth (carrierJoinBoth (carrierRoll A x y false hf) h') (by decide)
  · have h₁ : carrierBoth
        (insert (x, y + 1) (insert (x + 1, y) (insert (x, y) A)))
        (insert (x + 1, y + 1) (insert (x + 1, y) (insert (x, y) A))) 1 := by
      apply carrierSlide (1, 0) (0, -1) <;>
        norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.ext_iff, not_or]
      all_goals (repeat' apply And.intro) <;> first | omega | (apply hf <;> omega)
    have h₂ : carrierBoth
        (insert (x, y) (insert (x + 1, y) (insert (x + 1, y + 1) A)))
        (insert (x + 1, y - 1) (insert (x + 1, y) (insert (x + 1, y + 1) A))) 1 := by
      apply carrierTurn (1, 0) (0, -1) <;>
        norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.ext_iff, not_or]
      all_goals (repeat' apply And.intro) <;> first | omega | (apply hf <;> omega)
    have h₁' : carrierBoth
        (insert (x + 1, y) (insert (x, y) (carrierCap A x y true)))
        (insert (x, y) (insert (x + 1, y) (insert (x + 1, y + 1) A))) 1 := by
      simpa only [carrierCap, carrierSwap] using h₁
    exact carrierJoinBoth (carrierRoll A x y true hf) (carrierJoinBoth h₁' h₂)

/-- Move a column one cell north, in either direction, within `3` steps: if
`hf : carrierClear A x (x + 1) (y - 1) (y + 2)`, then
`carrierBoth (carrierColumn A x y b) (carrierColumn A x (y + 1) b) 3`. -/
private theorem carrierNorth (A : Set Cell) (x y : ℤ) (b : Bool)
    (hf : carrierClear A x (x + 1) (y - 1) (y + 2)) :
    carrierBoth (carrierColumn A x y b) (carrierColumn A x (y + 1) b) 3 := by
  have hr := carrierRoll A x y b (fun a c ha ha' hc hc' => hf a c ha ha' hc (by omega))
  have hy₁ : y + 1 - 1 = y := by omega
  have hy₂ : y + 1 + 1 = y + 2 := by omega
  cases b
  · have hs : carrierBoth
        (insert (x + 1, y) (insert (x, y) A))
        (insert (x, y + 1) (insert (x, y) A)) 1 := by
      apply carrierTurn (-1, 0) (0, 1) <;>
        norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.ext_iff, not_or]
      all_goals (repeat' apply And.intro) <;> first | omega | (apply hf <;> omega)
    have hs' : carrierBoth
        (insert (x + 1, y) (insert (x, y) (carrierCap A x y false)))
        (carrierColumn A x (y + 1) false) 1 := by
      simpa only [carrierColumn, carrierCap, hy₁, carrierSwap] using hs
    exact carrierWeakenBoth (carrierJoinBoth hr hs') (by decide)
  · have hs : carrierBoth
        (insert (x + 1, y) (insert (x, y) (insert (x, y + 1) A)))
        (insert (x + 1, y + 1) (insert (x, y) (insert (x, y + 1) A))) 1 := by
      apply carrierSlide (0, 1) (-1, 0) <;>
        norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.ext_iff, not_or]
      all_goals (repeat' apply And.intro) <;> first | omega | (apply hf <;> omega)
    have ht : carrierBoth
        (insert (x + 1, y + 1) (insert (x, y) (insert (x, y + 1) A)))
        (insert (x, y + 2) (insert (x, y) (insert (x, y + 1) A))) 1 := by
      apply carrierTurn (-1, 0) (0, 1) <;>
        norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
          Set.mem_singleton_iff, Prod.ext_iff, not_or]
      all_goals (repeat' apply And.intro) <;> first | omega | (apply hf <;> omega)
    have ht' : carrierBoth
        (insert (x + 1, y + 1) (insert (x, y) (insert (x, y + 1) A)))
        (carrierColumn A x (y + 1) true) 1 := by
      simpa only [carrierColumn, carrierCap, hy₁, hy₂, carrierSwap] using ht
    exact carrierJoinBoth hr (carrierJoinBoth hs ht')

/-- Load the cell `(x, y)` into the column at `(x + 1, y)` in one step, in either
direction: if `hp : (x, y) ∉ A`, `hs : (x, y + 1) ∉ A` and `hq : (x + 1, y + 1) ∉ A`,
then `carrierBoth (carrierColumn (insert (x, y) A) (x + 1) y false)`
`(carrierColumn A (x + 1) y true) 1`. -/
private theorem carrierLoad (A : Set Cell) (x y : ℤ)
    (hp : (x, y) ∉ A) (hs : (x, y + 1) ∉ A) (hq : (x + 1, y + 1) ∉ A) :
    carrierBoth (carrierColumn (insert (x, y) A) (x + 1) y false)
      (carrierColumn A (x + 1) y true) 1 := by
  have hh : carrierBoth
      (insert (x, y) (insert (x + 1, y - 1) (insert (x + 1, y) A)))
      (insert (x + 1, y + 1) (insert (x + 1, y - 1) (insert (x + 1, y) A))) 1 := by
    apply carrierTurn (1, 0) (0, 1) <;>
      norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.ext_iff, not_or]
    all_goals (repeat' apply And.intro) <;> first | omega | exact hp | exact hs | exact hq
  simpa only [carrierColumn, carrierCap, carrierSwap] using hh

/-- Chain unit steps of `F` along `ℤ`: if `hs` gives, for every `j < n`,
`carrierBoth (F (z + j)) (F (z + j + 1)) 3`, then
`carrierBoth (F z) (F (z + n)) (3 * n)`. -/
private theorem carrierAlong (F : ℤ → Set Cell) (z : ℤ) (n : ℕ)
    (hs : ∀ j : ℕ, j < n → carrierBoth (F (z + j)) (F (z + j + 1)) 3) :
    carrierBoth (F z) (F (z + n)) (3 * n) := by
  induction n with
  | zero => simpa using carrierStay (F z)
  | succ n ih =>
    have hh := carrierJoinBoth (ih (fun j hj => hs j (by omega))) (hs n (by omega))
    have he : z + ((n + 1 : ℕ) : ℤ) = z + (n : ℤ) + 1 := by omega
    have hn : 3 * (n + 1) = 3 * n + 3 := by omega
    simpa only [he, hn] using hh

/-- Move a column east from `l` to `r` at height `y`, in either direction: if
`hl : l ≤ r` and `hf : carrierClear A l r (y - 1) (y + 1)`, then
`carrierBoth (carrierColumn A l y b) (carrierColumn A r y b) (3 * (r - l).toNat)`. -/
private theorem carrierAcross (A : Set Cell) (l r y : ℤ) (b : Bool) (hl : l ≤ r)
    (hf : carrierClear A l r (y - 1) (y + 1)) :
    carrierBoth (carrierColumn A l y b) (carrierColumn A r y b)
      (3 * (r - l).toNat) := by
  have he : l + ((r - l).toNat : ℤ) = r := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hl)]
    omega
  have hh := carrierAlong (fun x => carrierColumn A x y b) l (r - l).toNat
    (fun j hj => carrierEast A (l + j) y b (fun x z hx hx' hz hz' =>
      hf x z (by omega) (by omega) hz hz'))
  simpa only [he] using hh

private theorem carrierAlongColumn (A : Set Cell) (x l r : ℤ) (b : Bool) (hl : l ≤ r)
    (hf : carrierClear A x (x + 1) (l - 1) (r + 1)) :
    carrierBoth (carrierColumn A x l b) (carrierColumn A x r b)
      (3 * (r - l).toNat) := by
  have he : l + ((r - l).toNat : ℤ) = r := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hl)]
    omega
  have hh := carrierAlong (fun y => carrierColumn A x y b) l (r - l).toNat
    (fun j hj => carrierNorth A x (l + j) b (fun a z ha ha' hz hz' =>
      hf a z ha ha' (by omega) (by omega)))
  simpa only [he] using hh

private theorem carrierTopRight (S : Set Cell) (hf : S.Finite) (hne : S.Nonempty) :
    ∃ x y : ℤ, (x, y) ∈ S ∧ (∀ p ∈ S, p.1 ≤ x) ∧ ∀ z > y, (x, z) ∉ S := by
  classical
  obtain ⟨r, hr⟩ := hne
  obtain ⟨p, hp, hmax⟩ := hf.toFinset.exists_max_image Prod.fst
    ⟨r, hf.mem_toFinset.mpr hr⟩
  let F := hf.toFinset.filter (fun q => q.1 = p.1)
  have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hp, rfl⟩
  obtain ⟨q, hq, hy⟩ := F.exists_max_image Prod.snd ⟨p, hpF⟩
  obtain ⟨hqS, hqx⟩ := Finset.mem_filter.mp hq
  refine ⟨q.1, q.2, hf.mem_toFinset.mp hqS, ?_, ?_⟩
  · intro z hz
    rw [hqx]
    exact hmax z (hf.mem_toFinset.mpr hz)
  · intro z hz hm
    have hmF : (q.1, z) ∈ F := Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hm, hqx⟩
    have hh : z ≤ q.2 := hy _ hmF
    omega

private theorem carrierIntermediate {α : Type*} {G : SimpleGraph α} (f : α → ℤ)
    (hf : ∀ {p q}, G.Adj p q → f q ≤ f p + 1) {p q : α}
    (w : G.Walk p q) (z : ℤ) : f p ≤ z → z ≤ f q → ∃ a, f a = z := by
  induction w with
  | @nil p =>
    intro h₁ h₂
    exact ⟨p, by omega⟩
  | @cons p r q h w ih =>
    intro h₁ h₂
    by_cases he : f p = z
    · exact ⟨p, he⟩
    · have hr := hf h
      exact ih (by omega) h₂

private theorem carrierSpan (S : Set Cell) (hc : ConnectedShape S) (hf : S.Finite)
    (f : Cell → ℤ) (hs : ∀ {p q}, grid.Adj p q → f q ≤ f p + 1)
    {p q : Cell} (hp : p ∈ S) (hq : q ∈ S) : f q - f p ≤ (S.ncard : ℤ) := by
  classical
  by_cases hle : f p ≤ f q
  · let d := (f q - f p).toNat
    have hd : (d : ℤ) = f q - f p := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hc' : (inducedGrid S).Connected := hc
    obtain ⟨w⟩ := hc'.preconnected ⟨p, hp⟩ ⟨q, hq⟩
    have hw : ∀ i : Fin (d + 1), ∃ a : ↥(hf.toFinset), f a.val = f p + (i.val : ℤ) := by
      intro i
      have hi := i.isLt
      obtain ⟨a, ha⟩ := carrierIntermediate (fun a : S => f a.val)
        (fun h => hs (show grid.Adj _ _ from h)) w (f p + (i.val : ℤ))
        (by change f p ≤ f p + (i.val : ℤ); omega)
        (by change f p + (i.val : ℤ) ≤ f q; omega)
      exact ⟨⟨a.val, hf.mem_toFinset.mpr a.property⟩, ha⟩
    choose a ha using hw
    have hinj : Function.Injective a := by
      intro i j he
      have he' := congrArg (fun r : ↥(hf.toFinset) => f r.val) he
      change f (a i).val = f (a j).val at he'
      rw [ha i, ha j] at he'
      exact Fin.ext (by omega)
    have hn : d + 1 ≤ hf.toFinset.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective a hinj
    have hcard : S.ncard = hf.toFinset.card := by
      exact Set.ncard_eq_toFinset_card S hf
    omega
  · omega

def carrierBox (X Y : ℤ) (N : ℕ) (S : Set Cell) : Prop :=
  ∀ p ∈ S, X - (N : ℤ) ≤ p.1 ∧ p.1 ≤ X + N ∧
    Y - (N : ℤ) ≤ p.2 ∧ p.2 ≤ Y + N

private theorem carrierInitialBox (S : Set Cell) (hc : ConnectedShape S) (hf : S.Finite)
    {a : Cell} (ha : a ∈ S) : carrierBox a.1 a.2 S.ncard S := by
  have hx {p q : Cell} (h : grid.Adj p q) : q.1 ≤ p.1 + 1 := by
    rcases adj_cases h with h | h | h | h <;> obtain ⟨h₁, h₂⟩ := h <;> omega
  have hy {p q : Cell} (h : grid.Adj p q) : q.2 ≤ p.2 + 1 := by
    rcases adj_cases h with h | h | h | h <;> obtain ⟨h₁, h₂⟩ := h <;> omega
  intro p hp
  have h₁ := carrierSpan S hc hf Prod.fst (fun h => hx h) ha hp
  have h₂ := carrierSpan S hc hf Prod.fst (fun h => hx h) hp ha
  have h₃ := carrierSpan S hc hf Prod.snd (fun h => hy h) ha hp
  have h₄ := carrierSpan S hc hf Prod.snd (fun h => hy h) hp ha
  exact ⟨by omega, by omega, by omega, by omega⟩

def carrierBase (X Y : ℤ) (N : ℕ) : Cell :=
  (X + (N : ℤ) + 3, Y - (N : ℤ) - 3)

def carrierHigh (Y : ℤ) (N : ℕ) : ℤ := Y + (N : ℤ) + 2

def carrierState (X Y : ℤ) (N : ℕ) (R : Set Cell) (m : ℕ) : Set Cell :=
  carrierColumn (R ∪ lineR (carrierBase X Y N) m)
    ((carrierBase X Y N).1 + (m : ℤ) + 1) (carrierHigh Y N) false

private theorem carrierMinusOne {A : Set Cell} (hf : A.Finite) {p : Cell} (hp : p ∈ A) :
    (A \ {p}).ncard + 1 = A.ncard := by
  have := hf.to_subtype
  have hn := (Set.ncard_pos hf).2 ⟨p, hp⟩
  rw [Set.ncard_sdiff_singleton_of_mem hp]
  omega

/-- Bring a pair into the rightmost column. If the top module has only a western
neighbour, slide it up that column of supports and rotate out the last support. -/
private theorem carrierDetach (S : Set Cell) (hc : ConnectedShape S) (hf : S.Finite)
    (X Y : ℤ) (N : ℕ) (hN : S.ncard = N) (h2 : 2 ≤ N) (hb : carrierBox X Y N S) :
    ∃ (R : Set Cell) (x z : ℤ), R ⊆ S ∧ R.Finite ∧ R.ncard + 2 = N ∧
      X - (N : ℤ) ≤ x ∧ x ≤ X + N ∧ Y - (N : ℤ) ≤ z ∧ z ≤ Y + N + 1 ∧
      (∀ p ∈ R, p.1 ≤ x) ∧ (∀ b ≥ z - 1, (x, b) ∉ R) ∧
      carrierRun S (carrierColumn R x z false) (2 * N + 2) := by
  classical
  have hc' : (inducedGrid S).Connected := hc
  obtain ⟨⟨a, ha⟩⟩ := hc'.nonempty
  obtain ⟨x, y, hp, hx, hy⟩ := carrierTopRight S hf ⟨a, ha⟩
  obtain ⟨hxlo, hxhi, hylo, hyhi⟩ := hb _ hp
  let A := S \ {(x, y)}
  have hAf : A.Finite := hf.subset (fun _ h => h.1)
  have hAc : A.ncard + 1 = N := (carrierMinusOne hf hp).trans hN
  have hrest : insert (x, y) A = S := carrierRestore hp
  by_cases hbelow : (x, y - 1) ∈ S
  · have hq : (x, y - 1) ∈ A := ⟨hbelow, by simp [Prod.ext_iff]⟩
    let R := A \ {(x, y - 1)}
    have hr : insert (x, y - 1) R = A := carrierRestore hq
    have hsize : R.ncard + 1 = A.ncard := carrierMinusOne hAf hq
    refine ⟨R, x, y, fun _ h => h.1.1, hAf.subset (fun _ h => h.1), by omega,
      hxlo, hxhi, hylo, by omega, fun p h => hx p h.1.1, ?_, ?_⟩
    · intro b hby h
      by_cases h₁ : b = y - 1
      · subst b
        exact h.2 (Set.mem_singleton _)
      by_cases h₂ : b = y
      · subst b
        exact h.1.2 (Set.mem_singleton _)
      exact hy b (by omega) h.1.1
    · have he : carrierColumn R x y false = S := by
        simp only [carrierColumn, carrierCap]
        rw [carrierSwap, hr, hrest]
      rw [he]
      exact carrierWeaken (carrierStay S).1 (Nat.zero_le _)
  · have hne : A.Nonempty := (Set.ncard_pos hAf).1 (by omega)
    obtain ⟨q, hq⟩ := hne
    obtain ⟨p, hpS, _, hadj⟩ :=
      exists_adj_of_ne hc hp hq.1 (fun e => hq.2 (Set.mem_singleton_iff.mpr e.symm))
    have hwest : (x - 1, y) ∈ A := by
      have hpmax := hx p hpS
      rcases adj_cases hadj with h | h | h | h
      · exact False.elim (by simp at h; omega)
      · have he : p = (x, y + 1) := Prod.ext h.1 h.2
        exact False.elim (hy _ (by omega) (he ▸ hpS))
      · have he : p = (x - 1, y) := Prod.ext h.1 h.2
        refine ⟨he ▸ hpS, ?_⟩
        simp [Prod.ext_iff]
      · have he : p = (x, y - 1) := Prod.ext h.1 h.2
        exact False.elim (hbelow (he ▸ hpS))
    have hex : ∃ j : ℕ, (x - 1, y + (j : ℤ) + 1) ∉ A := by
      refine ⟨2 * N, ?_⟩
      intro h
      have hhi := (hb _ h.1).2.2.2
      change y + ((2 * N : ℕ) : ℤ) + 1 ≤ Y + (N : ℤ) at hhi
      omega
    let k := Nat.find hex
    have hk : (x - 1, y + (k : ℤ) + 1) ∉ A := Nat.find_spec hex
    have hkb : k ≤ 2 * N := Nat.find_min' hex (by
      intro h
      have hhi := (hb _ h.1).2.2.2
      change y + ((2 * N : ℕ) : ℤ) + 1 ≤ Y + (N : ℤ) at hhi
      omega)
    have hleft (j : ℕ) (hj : j ≤ k) : (x - 1, y + (j : ℤ)) ∈ A := by
      cases j with
      | zero => simpa using hwest
      | succ j =>
        by_contra hh
        have hh' : (x - 1, y + (j : ℤ) + 1) ∉ A := by
          simpa only [Int.natCast_succ, add_assoc] using hh
        have hmin : k ≤ j := Nat.find_min' hex hh'
        omega
    have hright (j : ℕ) : (x, y + (j : ℤ)) ∉ A := by
      intro h
      cases j with
      | zero => exact h.2 (by simp)
      | succ j => exact hy _ (by omega) h.1
    have hride (j : ℕ) (hj : j ≤ k) :
        carrierRun (insert (x, y) A) (insert (x, y + (j : ℤ)) A) j := by
      induction j with
      | zero => simpa using (carrierStay (insert (x, y) A)).1
      | succ j ih =>
        have he : y + ((j + 1 : ℕ) : ℤ) = y + (j : ℤ) + 1 := by omega
        have hh : carrierBoth (insert (x, y + (j : ℤ)) A)
            (insert (x, y + ((j + 1 : ℕ) : ℤ)) A) 1 := by
          apply carrierSlide (0, 1) (-1, 0)
          · simp [Problems.unit4]
          · norm_num [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
          · refine Prod.ext ?_ ?_
            · change x = x + 0
              simp
            · change y + ((j + 1 : ℕ) : ℤ) = y + (j : ℤ) + 1
              exact he
          · exact hright j
          · simpa [sub_eq_add_neg] using hleft j (by omega)
          · change (x + 0 + (-1), y + (j : ℤ) + 1 + 0) ∈ A
            rw [show x + 0 + (-1) = x - 1 by omega,
              show y + (j : ℤ) + 1 + 0 = y + ((j + 1 : ℕ) : ℤ) by omega]
            exact hleft (j + 1) hj
          · exact hright (j + 1)
        exact carrierJoin (ih (by omega)) hh.1
    let z : ℤ := y + (k : ℤ)
    have hqA : (x - 1, z) ∈ A := hleft k le_rfl
    let R := A \ {(x - 1, z)}
    have hR : insert (x - 1, z) R = A := carrierRestore hqA
    have hsize : R.ncard + 1 = A.ncard := carrierMinusOne hAf hqA
    have hzhi : z ≤ Y + (N : ℤ) := (hb _ hqA.1).2.2.2
    have hzy : y ≤ z := by dsimp [z]; omega
    have hzlo : Y - (N : ℤ) ≤ z := by omega
    have hx' : x - 1 + 1 = x := by omega
    have hturn : carrierBoth (insert (x - 1, z) (insert (x, z) R))
        (insert (x, z + 1) (insert (x, z) R)) 1 := by
      apply carrierTurn (1, 0) (0, 1)
      · simp [Problems.unit4]
      · norm_num [Problems.rot90, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
      · apply Prod.ext <;> simp [hx']
      · simp only [Set.mem_insert_iff, not_or]
        exact ⟨fun e => by have := congrArg Prod.fst e; dsimp at this; omega,
          fun h => h.2 (Set.mem_singleton _)⟩
      · change (x - 1 + 1, z + 0) ∈ insert (x, z) R
        simp [hx']
      · change (x - 1 + 0, z + 1) ∉ insert (x, z) R
        simp only [add_zero, Set.mem_insert_iff, not_or]
        exact ⟨fun e => by have := congrArg Prod.fst e; dsimp at this; omega,
          fun h => hk h.1⟩
      · exact carrierFresh (fun h => hy _ (by omega) h.1.1)
          (fun e => by have := congrArg Prod.snd e; dsimp at this; omega)
    have he : z + 1 - 1 = z := by omega
    have hnext : carrierRun (insert (x, z) A) (carrierColumn R x (z + 1) false) 1 := by
      have hh := hturn.1
      rw [carrierSwap R (x - 1, z) (x, z), hR] at hh
      simpa only [carrierColumn, carrierCap, he, carrierSwap] using hh
    have hfirst : carrierRun S (insert (x, z) A) k := by
      simpa only [hrest, z] using hride k le_rfl
    refine ⟨R, x, z + 1, fun _ h => h.1.1, hAf.subset (fun _ h => h.1), by omega,
      hxlo, hxhi, by omega, by omega, fun p h => hx p h.1.1, ?_,
      carrierWeaken (carrierJoin hfirst hnext) (by omega)⟩
    intro b hby hr
    by_cases e : b = y
    · subst b
      exact hr.1.2 (Set.mem_singleton _)
    · exact hy b (by omega) hr.1.1

private theorem carrierStart (S : Set Cell) (hc : ConnectedShape S) (hf : S.Finite)
    (X Y : ℤ) (N : ℕ) (hN : S.ncard = N) (h2 : 2 ≤ N) (hb : carrierBox X Y N S) :
    ∃ R ⊆ S, R.Finite ∧ R.ncard + 2 = N ∧
      carrierRun S (carrierState X Y N R 0) (30 * N + 100) := by
  obtain ⟨R, x, z, hsub, hfin, hcard, hxlo, hxhi, hzlo, hzhi, hx, hz, hrun⟩ :=
    carrierDetach S hc hf X Y N hN h2 hb
  let u := carrierBase X Y N
  let H := carrierHigh Y N
  have hu : u.1 = X + (N : ℤ) + 3 := rfl
  have hH : H = Y + (N : ℤ) + 2 := rfl
  have he := carrierEast R x z false (fun a b ha ha' hb hb' hm => by
    have hxa := hx _ hm
    have e : a = x := by omega
    subst a
    exact hz b hb hm)
  have hn := carrierAlongColumn R (x + 1) z H false (by omega)
    (fun a b ha ha' hb hb' hm => by have hh := hx _ hm; change a ≤ x at hh; omega)
  have hh := carrierAcross R (x + 1) (u.1 + 1) H false (by omega)
    (fun a b ha ha' hb' hb'' hm => by have h := hx _ hm; change a ≤ x at h; omega)
  have ht := carrierJoin hrun (carrierJoin he.1 (carrierJoin hn.1 hh.1))
  have hbound : (2 * N + 2) + (3 + (3 * (H - z).toNat +
      3 * (u.1 + 1 - (x + 1)).toNat)) ≤ 30 * N + 100 := by
    have hzcast : ((H - z).toNat : ℤ) = H - z := Int.toNat_of_nonneg (by omega)
    have hxcast : ((u.1 + 1 - (x + 1)).toNat : ℤ) = u.1 + 1 - (x + 1) :=
      Int.toNat_of_nonneg (by omega)
    omega
  refine ⟨R, hsub, hfin, hcard, carrierWeaken ?_ hbound⟩
  simpa only [carrierState, lineR_zero, Set.union_empty, Nat.cast_zero, add_zero, u, H] using ht

private theorem carrierPhase (X Y : ℤ) (N m : ℕ) (R : Set Cell) (hfin : R.Finite)
    (hbox : carrierBox X Y N R) (hm : m ≤ N) (hne : R.Nonempty) :
    ∃ A ⊆ R, A.Finite ∧ A.ncard + 1 = R.ncard ∧
      carrierRun (carrierState X Y N R m) (carrierState X Y N A (m + 1)) (72 * N + 242) := by
  obtain ⟨x, y, hp, hx, hy⟩ := carrierTopRight R hfin hne
  obtain ⟨hxlo, hxhi, hylo, hyhi⟩ := hbox _ hp
  let A := R \ {(x, y)}
  have hsub : A ⊆ R := fun _ h => h.1
  let u := carrierBase X Y N
  let H := carrierHigh Y N
  let i : ℤ := u.1 + (m : ℤ) + 1
  let j : ℤ := i + 1
  have hu : u.1 = X + (N : ℤ) + 3 := rfl
  have hv : u.2 = Y - (N : ℤ) - 3 := rfl
  have hH : H = Y + (N : ℤ) + 2 := rfl
  have hi : i = u.1 + (m : ℤ) + 1 := rfl
  have hj : j = i + 1 := rfl
  let B := R ∪ lineR u m
  let D := A ∪ lineR u m
  let E := A ∪ lineR u (m + 1)
  have hB : insert (x, y) D = B := by
    change insert (x, y) (A ∪ lineR u m) = R ∪ lineR u m
    rw [← Set.insert_union, carrierRestore hp]
  have hE : insert (i, u.2) D = E := by
    change insert (i, u.2) (A ∪ lineR u m) = A ∪ lineR u (m + 1)
    rw [lineR_succ, Set.union_insert]
  have highClear (Q : Set Cell) (hq : Q ⊆ R) (s : ℕ) (a b : ℤ)
      (hb : H - 1 ≤ b) : (a, b) ∉ Q ∪ lineR u s := by
    rintro (h | h)
    · have hh := (hbox _ (hq h)).2.2.2
      change b ≤ Y + (N : ℤ) at hh
      omega
    · have hh := (lineR_bound h).2.2
      change b = u.2 at hh
      omega
  have sourceClear (Q : Set Cell) (hq : Q ⊆ R) (a b : ℤ)
      (ha : x + 1 ≤ a) (hb : y - 1 ≤ b) : (a, b) ∉ Q ∪ lineR u m := by
    rintro (h | h)
    · have hh := hx _ (hq h)
      change a ≤ x at hh
      omega
    · have hh := (lineR_bound h).2.2
      change b = u.2 at hh
      omega
  have destClear (s : ℕ) (hs : s ≤ m + 1) (a b : ℤ)
      (ha : j ≤ a) : (a, b) ∉ A ∪ lineR u s := by
    rintro (h | h)
    · have hh := (hbox _ (hsub h)).2.1
      change a ≤ X + (N : ℤ) at hh
      omega
    · have hh := (lineR_bound h).2.1
      change a ≤ u.1 + (s : ℤ) at hh
      omega
  have he₁ := carrierAcross B (x + 1) i H false (by omega)
    (fun a b _ _ hb _ => highClear R (fun _ h => h) m a b hb)
  have he₂ := carrierAlongColumn B (x + 1) y H false (by omega)
    (fun a b ha _ hb _ => sourceClear R (fun _ h => h) a b ha hb)
  have hload : carrierBoth (carrierColumn B (x + 1) y false)
      (carrierColumn D (x + 1) y true) 1 := by
    rw [← hB]
    apply carrierLoad
    · rintro (h | h)
      · exact h.2 (Set.mem_singleton _)
      · have hh := (lineR_bound h).1
        change u.1 < x at hh
        omega
    · rintro (h | h)
      · exact hy _ (by omega) h.1
      · have hh := (lineR_bound h).1
        change u.1 < x at hh
        omega
    · exact sourceClear A hsub _ _ (by omega) (by omega)
  have he₃ := carrierAlongColumn D (x + 1) y H true (by omega)
    (fun a b ha _ hb _ => sourceClear A hsub a b ha hb)
  have he₄ := carrierAcross D (x + 1) j H true (by omega)
    (fun a b _ _ hb _ => highClear A hsub m a b hb)
  have he₅ := carrierAlongColumn D j u.2 H true (by omega)
    (fun a b ha _ _ _ => destClear m (by omega) a b ha)
  have hunload : carrierBoth (carrierColumn E j u.2 false)
      (carrierColumn D j u.2 true) 1 := by
    rw [← hE]
    change carrierBoth (carrierColumn (insert (i, u.2) D) (i + 1) u.2 false)
      (carrierColumn D (i + 1) u.2 true) 1
    apply carrierLoad <;> intro hh <;> rcases hh with hh | hh
    all_goals
      first
      | have ht := (hbox _ (hsub hh)).2.1
        change _ ≤ X + (N : ℤ) at ht
        omega
      | have ht := (lineR_bound hh).2.1
        change _ ≤ u.1 + (m : ℤ) at ht
        omega
  have he₆ := carrierAlongColumn E j u.2 H false (by omega)
    (fun a b ha _ _ _ => destClear (m + 1) le_rfl a b ha)
  have hrun := carrierJoin he₁.2 (carrierJoin he₂.2 (carrierJoin hload.1
    (carrierJoin he₃.1 (carrierJoin he₄.1 (carrierJoin he₅.2
      (carrierJoin hunload.2 he₆.1))))))
  have hj' : u.1 + ((m + 1 : ℕ) : ℤ) + 1 = j := by omega
  refine ⟨A, hsub, hfin.subset hsub, carrierMinusOne hfin hp, ?_⟩
  change carrierRun (carrierColumn B i H false)
    (carrierColumn E (u.1 + ((m + 1 : ℕ) : ℤ) + 1) H false) _
  rw [hj']
  exact carrierWeaken hrun (by omega)

private theorem carrierFinish (X Y : ℤ) (N m : ℕ) :
    carrierRun (carrierState X Y N ∅ m) (lineR (carrierBase X Y N) (m + 2))
      (12 * N + 41) := by
  let u := carrierBase X Y N
  let H := carrierHigh Y N
  let x : ℤ := u.1 + (m : ℤ) + 1
  have hx : x = u.1 + (m : ℤ) + 1 := rfl
  have hv : u.2 = Y - (N : ℤ) - 3 := rfl
  have hH : H = Y + (N : ℤ) + 2 := rfl
  let A := lineR u m
  have hf : ∀ a b : ℤ, x ≤ a → (a, b) ∉ A := by
    intro a b ha hh
    have h := (lineR_bound hh).2.1
    change a ≤ u.1 + (m : ℤ) at h
    omega
  have hdown := carrierAlongColumn A x u.2 H false (by omega)
    (fun a b ha _ _ _ => hf a b ha)
  have ht : carrierBoth (carrierColumn A x u.2 false)
      (insert (x + 1, u.2) (insert (x, u.2) A)) 1 := by
    simp only [carrierColumn, carrierCap]
    apply carrierTurn (0, 1) (1, 0) <;>
      norm_num [Problems.unit4, Problems.rot90, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.ext_iff, not_or]
    all_goals (repeat' apply And.intro) <;> first | omega | (apply hf <;> omega)
  have he : u.1 + ((m + 1 : ℕ) : ℤ) + 1 = x + 1 := by omega
  change carrierRun (carrierColumn (∅ ∪ A) x H false) _ _
  rw [Set.empty_union, show m + 2 = (m + 1) + 1 by omega,
    lineR_succ u (m + 1), lineR_succ u m, he, ← hx]
  exact carrierWeaken (carrierJoin hdown.2 ht.1) (by omega)

private theorem carrierGather (X Y : ℤ) (N k : ℕ) :
    ∀ (R : Set Cell) (m : ℕ), R.Finite → carrierBox X Y N R → R.ncard = k → m + k ≤ N →
      carrierRun (carrierState X Y N R m) (lineR (carrierBase X Y N) (m + k + 2))
        (k * (72 * N + 242) + (12 * N + 41)) := by
  induction k with
  | zero =>
    intro R m hf _ hk _
    have hr : R = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      have := (Set.ncard_pos hf).2 ⟨p, hp⟩
      omega
    subst R
    simpa using carrierFinish X Y N m
  | succ k ih =>
    intro R m hf hbox hk hm
    have hne : R.Nonempty := (Set.ncard_pos hf).1 (by omega)
    obtain ⟨A, hsub, hfA, hcard, hrun⟩ := carrierPhase X Y N m R hf hbox (by omega) hne
    have ht := ih A (m + 1) hfA (fun p h => hbox p (hsub h)) (by omega) (by omega)
    have h := carrierJoin hrun ht
    have hlen : m + 1 + k + 2 = m + (k + 1) + 2 := by omega
    rw [hlen] at h
    have hcost : (k + 1) * (72 * N + 242) + (12 * N + 41) =
        (72 * N + 242) + (k * (72 * N + 242) + (12 * N + 41)) := by
      rw [Nat.succ_mul k (72 * N + 242)] <;> ac_rfl
    rw [hcost]
    exact h

private theorem carrierLine (u : Cell) (n : ℕ) :
    lineR u n = (fun p => p + (u.1 + 1, u.2)) '' hline n := by
  ext p
  rw [mem_lineR, Set.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨((k : ℤ), 0), ⟨k, hk, rfl⟩, Prod.ext ?_ ?_⟩
    · change (k : ℤ) + (u.1 + 1) = u.1 + (k : ℤ) + 1
      omega
    · simp
  · rintro ⟨q, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨k, hk, Prod.ext ?_ ?_⟩
    · change u.1 + (k : ℤ) + 1 = (k : ℤ) + (u.1 + 1)
      omega
    · simp

/-- **[Michail2019Transformation], Theorems 14–15**: every finite connected shape of `n` modules
reaches a translate of the horizontal line of `n` modules by at most `C n² + C` rotations and
slidings. -/
theorem flatten : ∃ C : ℕ, ∀ S : Set Cell, ConnectedShape S → S.Finite →
    ∃ (c : ℕ → Set Cell) (T : ℕ) (v : Cell), c 0 = S ∧ SeqRun c T ∧
      c T = (fun x => x + v) '' hline S.ncard ∧ T ≤ C * S.ncard ^ 2 + C := by
  refine ⟨1024, ?_⟩
  intro S hc hf
  have hc' : (inducedGrid S).Connected := hc
  obtain ⟨⟨a, ha⟩⟩ := hc'.nonempty
  have hp := (Set.ncard_pos hf).2 ⟨a, ha⟩
  by_cases h1 : S.ncard = 1
  · obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp h1
    refine ⟨fun _ => S, 0, b, rfl, fun _ ht => by omega, ?_, Nat.zero_le _⟩
    rw [h1, hb]
    simpa only [hline, lineR_zero, Set.union_empty] using line_eq b 0
  · let N := S.ncard
    have h2 : 2 ≤ N := by dsimp [N]; omega
    have hb : carrierBox a.1 a.2 N S := carrierInitialBox S hc hf ha
    obtain ⟨R, hsub, hfin, hcard, hs⟩ := carrierStart S hc hf a.1 a.2 N rfl h2 hb
    have hg := carrierGather a.1 a.2 N R.ncard R 0 hfin
      (fun p h => hb p (hsub h)) rfl (by omega)
    obtain ⟨c, T, h0, hT, hm, hbound⟩ := carrierJoin hs hg
    let u := carrierBase a.1 a.2 N
    refine ⟨c, T, (u.1 + 1, u.2), h0, hm, ?_, ?_⟩
    · change c T = (fun x => x + (u.1 + 1, u.2)) '' hline N
      change c T = lineR u (0 + R.ncard + 2) at hT
      rw [hT, Nat.zero_add, hcard, carrierLine]
    · change T ≤ 1024 * N ^ 2 + 1024
      have hmul := Nat.mul_le_mul_right (72 * N + 242) (show R.ncard ≤ N by omega)
      have hsq : N ≤ N ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul_right N (show 1 ≤ N by omega)
      nlinarith [hbound, hmul, hsq]

end MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten
