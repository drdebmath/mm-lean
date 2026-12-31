module

public import MobilityMatters.Assemble.ObliviousHypercubeGathering
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Hypercubes, round robin: frame choices from four known answers (shared)

Source: [Cicerone2025Gathering] Corollary 1 p.8, §5.2 p.9.  The adversary of the three
`HypercubeUPath3EndOutHighCOutTAQOutRStayW{Far,In,Out}` branches (tasks #2106-#2108) keeps
three single robots ungathered with frames chosen from the answers `hA`, `hE`, `hC`, `hQ` of
the rule.  This module holds the view-transport lemmas and `knownChoices`, which were
copied verbatim in those three files (deduplicated by task #4954).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, frames of the adversary from the answers `hA`, `hE`, `hC`, `hQ` | `knownChoices` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- Flipping a coordinate moves the word. -/
theorem flipNe {d : ℕ} (p : (Fin d → Bool)) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at hi

/-- Two flips of one word agree only along the same coordinate. -/
theorem flipIndex {d : ℕ} {p : (Fin d → Bool)} {i j : Fin d}
    (h : flipR p i = flipR p j) : i = j := by
  by_contra hn
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp, hn] at hi

/-- The destination of a move along local coordinate `j` is the flip along `π j`. -/
theorem destFlip {d : ℕ} (p : (Fin d → Bool)) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  funext l
  simp [hdest, hframe, unitW, flipR, Equiv.symm_apply_eq]

/-- A robot at `flipR o j` moving along a local coordinate other than `π⁻¹ j` does not reach `o`. -/
theorem destAvoidBack {d : ℕ} (o : (Fin d → Bool)) (π : Equiv.Perm (Fin d))
    {x i j : Fin d} (hj : π i = j) (hxi : x ≠ i) :
    hdest (flipR o j) π (some x) ≠ o := by
  rw [destFlip]
  intro h
  apply hxi
  apply π.injective
  rw [hj]
  exact flipIndex (h.trans (flipR_flipR o j).symm)

/-- Two injective lists of coordinates are related by a permutation. -/
theorem extendCoordinates {α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ v w : Fin n → α, Function.Injective v → Function.Injective w →
      ∃ π : Equiv.Perm α, ∀ i, π (v i) = w i := by
  induction n with
  | zero =>
    intro v w hv hw
    exact ⟨1, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro v w hv hw
    have hs : Function.Injective (fun i : Fin n => i.succ) := by
      intro i j h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change i.val + 1 = j.val + 1 at h'
      omega
    obtain ⟨π, hπ⟩ := ih (fun i => v i.succ) (fun i => w i.succ)
      (hv.comp hs) (hw.comp hs)
    refine ⟨π.trans (Equiv.swap (π (v 0)) (w 0)), ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Equiv.swap_apply_left _ _
    · change Equiv.swap (π (v 0)) (w 0) (π (v j.succ)) = w j.succ
      have h₁ : π (v j.succ) ≠ π (v 0) := by
        intro h
        have h' := congrArg Fin.val (hv (π.injective h))
        change j.val + 1 = 0 at h'
        omega
      have h₂ : π (v j.succ) ≠ w 0 := by
        rw [hπ j]
        intro h
        have h' := congrArg Fin.val (hw h)
        change j.val + 1 = 0 at h'
        omega
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, hπ j]

/-- A permutation sending three distinct coordinates to three prescribed distinct ones. -/
theorem coordinatesThree {d : ℕ} {a b f i j k : Fin d}
    (hab : a ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π b = j ∧ π f = k := by
  obtain ⟨π, hπ⟩ := extendCoordinates 3 ![a, b, f] ![i, j, k]
    (by
      intro x y h
      fin_cases x <;> fin_cases y <;>
        first
        | rfl
        | exact (hab h).elim
        | exact (hab h.symm).elim
        | exact (hfa h).elim
        | exact (hfa h.symm).elim
        | exact (hfb h).elim
        | exact (hfb h.symm).elim)
    (by
      intro x y h
      fin_cases x <;> fin_cases y <;>
        first
        | rfl
        | exact (hij h).elim
        | exact (hij h.symm).elim
        | exact (hki h).elim
        | exact (hki h.symm).elim
        | exact (hkj h).elim
        | exact (hkj h.symm).elim)
  exact ⟨π, hπ 0, hπ 1, hπ 2⟩

/-- The hypercube automorphism sending `y` to `o` and relabelling coordinates by `π`. -/
def moveOrigin {d : ℕ} (y o : (Fin d → Bool)) (π : Equiv.Perm (Fin d))
    (p : (Fin d → Bool)) : (Fin d → Bool) :=
  fun l => xor (o l) (xor (y (π.symm l)) (p (π.symm l)))

/-- `moveOrigin y o π` sends `y` to `o`. -/
theorem moveOriginBase {d : ℕ} (y o : (Fin d → Bool)) (π : Equiv.Perm (Fin d)) :
    moveOrigin y o π y = o := by
  funext l
  exact (by decide : ∀ a b : Bool, xor a (xor b b) = a) _ _

/-- `moveOrigin` turns a flip along `j` into a flip along `π j`. -/
theorem moveOriginFlip {d : ℕ} (y o : (Fin d → Bool)) (π : Equiv.Perm (Fin d))
    (p : (Fin d → Bool)) (j : Fin d) :
    moveOrigin y o π (flipR p j) = flipR (moveOrigin y o π p) (π j) := by
  funext l
  have hl : (π.symm l = j) ↔ (l = π j) := by
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg π h
    · intro h
      simpa only [Equiv.symm_apply_apply] using congrArg π.symm h
  simp only [moveOrigin, flipR, hl]
  exact (by decide : ∀ a b c e : Bool,
    xor a (xor b (xor c e)) = xor (xor a (xor b c)) e) _ _ _ _

/-- `moveOrigin` is injective. -/
theorem moveOriginInj {d : ℕ} (y o : (Fin d → Bool)) (π : Equiv.Perm (Fin d)) :
    Function.Injective (moveOrigin y o π) := by
  intro p q h
  funext l
  have hl := congrFun h (π l)
  simp only [moveOrigin, Equiv.symm_apply_apply] at hl
  have cancel : ∀ a b c : Bool, xor a b = xor a c → b = c := by decide
  exact cancel _ _ _ (cancel _ _ _ hl)

/-- `moveOrigin` carries the frame `1` at `p` to the frame `π` at its image. -/
theorem moveOriginFrame {d : ℕ} (y o : (Fin d → Bool)) (π : Equiv.Perm (Fin d))
    (p z : (Fin d → Bool)) :
    hframe (moveOrigin y o π p) π z = moveOrigin y o π (hframe p 1 z) := by
  funext l
  change xor (xor (o l) (xor (y (π.symm l)) (p (π.symm l)))) (z (π.symm l)) =
    xor (o l) (xor (y (π.symm l)) (xor (p (π.symm l)) (z (π.symm l))))
  exact (by decide : ∀ a b c e : Bool,
    xor (xor a (xor b c)) e = xor a (xor b (xor c e))) _ _ _ _

/-- Without multiplicity detection the view reads occupancy (0 or 1). -/
theorem viewOccupancy {d k : ℕ} (c : Fin k → (Fin d → Bool)) (p : (Fin d → Bool))
    (π : Equiv.Perm (Fin d)) (z : (Fin d → Bool)) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [this]

/-- Occupancy of the image of a two-robot configuration. -/
theorem occMapTwo {α β : Type*} (F : α → β) (p q : α) (x : β) :
    (∃ j : Fin 2, F (![p, q] j) = x) ↔ F p = x ∨ F q = x := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- Occupancy of the image of a three-robot configuration. -/
theorem occMapThree {α β : Type*} (F : α → β) (p q r : α) (x : β) :
    (∃ j : Fin 3, F (![p, q, r] j) = x) ↔ F p = x ∨ F q = x ∨ F r = x := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- Occupancy of a three-robot configuration. -/
theorem occThree {α : Type*} (p q r x : α) :
    (∃ j : Fin 3, ![p, q, r] j = x) ↔ p = x ∨ q = x ∨ r = x :=
  occMapThree id p q r x

/-- Equivalent conditions give the same 0/1 occupancy. -/
theorem occupancyCongr {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) : (if P then 1 else 0 : ℕ) = (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (hp ∘ h.mpr)]

/-- Views are invariant under the automorphism `moveOrigin`: a three-robot view with frame `π` equals the reference view with frame `1`. -/
theorem viewTransport {d k : ℕ} (y o : (Fin d → Bool)) (π : Equiv.Perm (Fin d))
    (c : Fin k → (Fin d → Bool)) (v p q r : (Fin d → Bool))
    (hp : p = moveOrigin y o π v)
    (ho : ∀ x, (p = x ∨ q = x ∨ r = x) ↔ ∃ j, moveOrigin y o π (c j) = x) :
    hview .none ![p, q, r] p π = hview .none c v 1 := by
  funext z
  have hx : hframe p π z = moveOrigin y o π (hframe v 1 z) := by
    rw [hp, moveOriginFrame]
  simp only [viewOccupancy]
  apply occupancyCongr
  rw [occThree, hx, ho]
  simp only [(moveOriginInj y o π).eq_iff]

/-- The node reached by the robot at `p` with frame `π`, the others at `q` and `r`. -/
def nextWord {d : ℕ} (u : HRule) (p q r : (Fin d → Bool))
    (π : Equiv.Perm (Fin d)) : (Fin d → Bool) :=
  hdest p π (u.move d (hview .none ![p, q, r] p π))

/-- The answer of the rule at the distance-two pair view `y`, `flipR (flipR y a) b` (frame `1`). -/
def pairAnswer {d : ℕ} (u : HRule) (y : (Fin d → Bool)) (a b : Fin d) : Option (Fin d) :=
  u.move d (hview .none ![y, flipR (flipR y a) b] y 1)

/-- The frames the round-robin adversary needs: an active robot can be kept off the node `o` in the adjacent-pair, endpoint, centre and outside situations, and at a distance-two pair it moves as `m`. -/
structure FrameChoices {d : ℕ} (u : HRule) (m : Option (Fin d)) : Prop where
  adjacent : ∀ (p : (Fin d → Bool)) (i : Fin d), ∃ π, nextWord u p (flipR p i) p π ≠ p
  pair : ∀ (p q r : (Fin d → Bool)) (i j : Fin d), i ≠ j →
    (∀ x, (p = x ∨ q = x ∨ r = x) ↔ p = x ∨ flipR (flipR p i) j = x) →
    ∃ π, nextWord u p q r π = hdest p π m
  endpoint : ∀ (o : (Fin d → Bool)) (i j : Fin d), i ≠ j →
    ∃ π, nextWord u (flipR o i) (flipR o j) o π ≠ o
  centre : ∀ (o : (Fin d → Bool)) (i j : Fin d), i ≠ j →
    ∃ π, nextWord u (flipR o i) (flipR (flipR o i) j) o π ≠ o
  outside : ∀ (o : (Fin d → Bool)) (i j k : Fin d), i ≠ j → k ≠ i → k ≠ j →
    ∃ π, nextWord u (flipR o k) (flipR (flipR o i) j) o π ≠ o

/-- **Frame choices from four known answers.** The adjacent-pair answer `hA`, endpoint answer `hE`, centre answer `hC` and disjoint-coordinate answer `hQ` of the rule `u` give the frames of `FrameChoices` (with the distance-two pair answer as parameter). Shared by the `RStayW{Far,In,Out}` branches of [Cicerone2025Gathering] Corollary 1 p.8. -/
theorem knownChoices (u : HRule) {d : ℕ} (y : (Fin d → Bool))
    (a b e f g : Fin d) (hab : a ≠ b) (hea : e ≠ a) (hfa : f ≠ a) (hfb : f ≠ b)
    (hgf : g ≠ f)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) =
      some g) : FrameChoices u (pairAnswer u y a b) := by
  constructor
  · intro p i
    let π := Equiv.swap a i
    have ha : π a = i := Equiv.swap_apply_left _ _
    have hv := viewTransport y p π ![y, flipR y a] y p (flipR p i) p
      (by rw [moveOriginBase]) (by
        intro x
        simp only [occMapTwo, moveOriginFlip, moveOriginBase, ha]
        tauto)
    refine ⟨π, ?_⟩
    rw [nextWord, hv, hA, destFlip, ha]
    exact flipNe p i
  · intro p q r i j hij ho
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hv := viewTransport y p π ![y, flipR (flipR y a) b] y p q r
      (by rw [moveOriginBase]) (by
        intro x
        simpa only [occMapTwo, moveOriginFlip, moveOriginBase, ha, hb] using ho x)
    exact ⟨π, by rw [nextWord, hv, pairAnswer]⟩
  · intro o i j hij
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hv := viewTransport y o π ![flipR y a, y, flipR y b] (flipR y a)
      (flipR o i) (flipR o j) o
      (by rw [moveOriginFlip, moveOriginBase, ha]) (by
        intro x
        simp only [occMapThree, moveOriginFlip, moveOriginBase, ha, hb]
        tauto)
    refine ⟨π, ?_⟩
    rw [nextWord, hv, hE]
    exact destAvoidBack o π ha hea
  · intro o i j hij
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hv := viewTransport y (flipR o i) π ![flipR y a, y, flipR y b] y
      (flipR o i) (flipR (flipR o i) j) o
      (by rw [moveOriginBase]) (by
        intro x
        simp only [occMapThree, moveOriginFlip, moveOriginBase, ha, hb, flipR_flipR]
        tauto)
    refine ⟨π, ?_⟩
    rw [nextWord, hv, hC]
    exact destAvoidBack o π ha hfa
  · intro o i j k hij hki hkj
    obtain ⟨π, ha, hb, hf⟩ := coordinatesThree hab hfa hfb hij hki hkj
    have hv := viewTransport y o π ![flipR y f, y, flipR (flipR y a) b] (flipR y f)
      (flipR o k) (flipR (flipR o i) j) o
      (by rw [moveOriginFlip, moveOriginBase, hf]) (by
        intro x
        simp only [occMapThree, moveOriginFlip, moveOriginBase, ha, hb, hf]
        tauto)
    refine ⟨π, ?_⟩
    rw [nextWord, hv, hQ]
    exact destAvoidBack o π hf hgf

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices
