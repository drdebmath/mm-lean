module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Algorithm `A_H` on hypercubes, step 1: the cube and its automorphisms (13 Nov 2026)

Step 1 of the Lean plan of `proof/cheap-rows-2026-11-11.md` §12.6 for rows 19, 21, 22 of
`gathering-oblivious-graphs` (variant `hypercube-rr`, [Cicerone2025Gathering] §5).

* **Words** `W d = Fin d → Bool` (the nodes of `Q_d`, as in the engine
  `Assemble/ObliviousHypercubeGathering.lean`), and `flip x j`, the neighbour of `x` across the
  coordinate `j`.
* **Automorphisms** `Auto d`: a permutation `perm` of the coordinates and a mask; it acts by
  `x ↦ (x ∘ perm⁻¹) ⊕ mask` (`act`).  `Auto d` is a finite group and `act` a group action by
  permutations of the words (`act_mul`, `act_one`, `actPerm`); `act g (flip x j) =
  flip (act g x) (perm g j)` (`act_flip`).  The engine's frame `hframe p π` is `act ⟨π, p⟩`
  (`hframe_eq_act`).
* **The minimum bounding sub-cube** of an occupied set `S`: its free coordinates `free S` (those
  on which two nodes of `S` differ) and `inQb S x` (`x` agrees with `S` off the free coordinates);
  both are equivariant (`free_image`, `inQb_image`), so `b = |free S|` is invariant.
* **Symmetrisation** `sym core`: from any rule `core : Finset (W d) → W d → Finset (Fin d)` (the
  coordinates a robot at `p` may flip when the occupied set is `S`), the union over all
  automorphisms `g` of `perm g⁻¹ '' core (g S) (g p)`.  It is equivariant whatever `core` is
  (`sym_image`): this is how `A_H` is "defined equivariantly" in step 2.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The words of `Q_d`. -/
abbrev W (d : ℕ) := Fin d → Bool

variable {d : ℕ}

/-- The neighbour of `x` across the coordinate `j` (as the engine's `hframe x 1 (unitW j)`). -/
def flip (x : W d) (j : Fin d) : W d := fun i => xor (x i) (unitW j i)

/-- Flipping `x` across coordinate `j` and then reading the value at that same coordinate `j` toggles the bit: the result is `!x j`, the Boolean negation of the original value. -/
@[simp] theorem flip_apply_self (x : W d) (j : Fin d) : flip x j j = !x j := by
  simp [flip, unitW]

/-- If `i ≠ j`, flipping `x` across coordinate `j` leaves the value at the distinct coordinate `i` unchanged, so `flip x j i = x i`. -/
theorem flip_apply_ne (x : W d) {i j : Fin d} (h : i ≠ j) : flip x j i = x i := by
  simp [flip, unitW, h]

/-- Flipping `x` across coordinate `j` twice restores the original word: `flip (flip x j) j = x`. -/
@[simp] theorem flip_flip (x : W d) (j : Fin d) : flip (flip x j) j = x := by
  funext i; simp [flip]

/-- Flipping `x` across any coordinate `j` produces a word different from `x`, since the value at coordinate `j` is toggled. -/
theorem flip_ne (x : W d) (j : Fin d) : flip x j ≠ x := by
  intro h; have := congrFun h j; simp at this

/-- For a fixed word `x`, the map sending a coordinate `j` to `flip x j` is injective: distinct coordinates give distinct neighbours of `x`. -/
theorem flip_injective (x : W d) : Function.Injective (flip x) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  rw [flip_apply_self, flip_apply_ne x hij] at this
  simp at this

/-! ## Automorphisms -/

/-- An **automorphism** of `Q_d`: `x ↦ (x ∘ perm⁻¹) ⊕ mask`. -/
@[ext] structure Auto (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  mask : W d

/-- `Auto d` as a product (for its finiteness). -/
def Auto.equivProd : Auto d ≃ Equiv.Perm (Fin d) × W d where
  toFun g := (g.perm, g.mask)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Auto d) := Fintype.ofEquiv _ Auto.equivProd.symm

instance : DecidableEq (Auto d) := Auto.equivProd.injective.decidableEq

/-- The action of an automorphism on the words. -/
def act (g : Auto d) (x : W d) : W d := fun i => xor (x (g.perm.symm i)) (g.mask i)

instance : Mul (Auto d) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun i => xor (h.mask (g.perm.symm i)) (g.mask i)⟩⟩

instance : One (Auto d) := ⟨⟨1, fun _ => false⟩⟩

instance : Inv (Auto d) := ⟨fun g => ⟨g.perm⁻¹, fun i => g.mask (g.perm i)⟩⟩

/-- The inverse of the identity permutation on `Fin d` is the identity, so applying it to any coordinate `i` returns `i` unchanged. -/
@[simp] theorem perm_one_symm (i : Fin d) : (1 : Equiv.Perm (Fin d)).symm i = i := rfl

/-- The coordinate permutation of a product `g * h` of automorphisms is the product of their coordinate permutations, `g.perm * h.perm`. -/
@[simp] theorem mul_perm (g h : Auto d) : (g * h).perm = g.perm * h.perm := rfl
@[simp] theorem mul_mask (g h : Auto d) (i : Fin d) :
    (g * h).mask i = xor (h.mask (g.perm.symm i)) (g.mask i) := rfl
/-- The identity automorphism of `Auto d` has the identity permutation of `Fin d` as its coordinate permutation. -/
@[simp] theorem one_perm : (1 : Auto d).perm = 1 := rfl
@[simp] theorem one_mask (i : Fin d) : (1 : Auto d).mask i = false := rfl
@[simp] theorem inv_perm (g : Auto d) : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] theorem inv_mask (g : Auto d) (i : Fin d) : g⁻¹.mask i = g.mask (g.perm i) := rfl

instance : Group (Auto d) where
  mul_assoc a b c := by
    ext i
    · simp [mul_assoc]
    · simp [Equiv.Perm.mul_def]
  one_mul a := by ext i <;> simp
  mul_one a := by ext i <;> simp
  inv_mul_cancel a := by
    ext i
    · simp
    · simp [Equiv.Perm.inv_def]

/-- The action of `act` respects multiplication in `Auto d`: acting by `g * h` on a word `x` is the same as acting first by `h` and then by `g`. -/
@[simp] theorem act_mul (g h : Auto d) (x : W d) : act (g * h) x = act g (act h x) := by
  funext i; simp [act, Equiv.Perm.mul_def]

/-- The identity automorphism acts trivially on words: `act 1 x = x` for every word `x`. -/
@[simp] theorem act_one (x : W d) : act 1 x = x := by
  funext i; simp [act]

/-- Acting by `g` and then by its inverse `g⁻¹` cancels out: `act g⁻¹ (act g x) = x` for every automorphism `g` and word `x`. -/
@[simp] theorem act_inv_act (g : Auto d) (x : W d) : act g⁻¹ (act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- Acting by the inverse `g⁻¹` and then by `g` cancels out: `act g (act g⁻¹ x) = x` for every automorphism `g` and word `x`. -/
@[simp] theorem act_act_inv (g : Auto d) (x : W d) : act g (act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_injective (g : Auto d) : Function.Injective (act g) := by
  intro x y h; simpa using congrArg (act g⁻¹) h

/-- The action as a permutation of the words. -/
def actPerm (g : Auto d) : Equiv.Perm (W d) where
  toFun := act g
  invFun := act g⁻¹
  left_inv := act_inv_act g
  right_inv := act_act_inv g

/-- **Automorphisms commute with flips**: `g (x ⊕ e_j) = g x ⊕ e_{perm g j}`. -/
theorem act_flip (g : Auto d) (x : W d) (j : Fin d) :
    act g (flip x j) = flip (act g x) (g.perm j) := by
  funext i
  simp only [act, flip, unitW]
  have : (g.perm.symm i = j) ↔ (i = g.perm j) := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  by_cases h : i = g.perm j
  · simp [h]
  · have h' : g.perm.symm i ≠ j := fun e => h (this.1 e)
    simp [h, h', Bool.xor_comm]

/-- The engine's frame of a robot at `p` is the automorphism `⟨π, p⟩`. -/
theorem hframe_eq_act (p : W d) (π : Equiv.Perm (Fin d)) : hframe p π = act ⟨π, p⟩ := by
  funext z i; simp [hframe, act, Bool.xor_comm]

@[simp] theorem act_frame_zero (p : W d) (π : Equiv.Perm (Fin d)) :
    act (⟨π, p⟩ : Auto d) (fun _ => false) = p := by
  funext i; simp [act]

/-- `act g` on a finset. -/
def actSet (g : Auto d) (S : Finset (W d)) : Finset (W d) := S.image (act g)

@[simp] theorem mem_actSet (g : Auto d) (S : Finset (W d)) (x : W d) :
    x ∈ actSet g S ↔ act g⁻¹ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    simpa using hy
  · intro h
    exact Finset.mem_image.2 ⟨_, h, by simp⟩

theorem act_mem_actSet (g : Auto d) (S : Finset (W d)) (x : W d) :
    act g x ∈ actSet g S ↔ x ∈ S := by simp

@[simp] theorem actSet_mul (g h : Auto d) (S : Finset (W d)) :
    actSet (g * h) S = actSet g (actSet h S) := by
  ext x; simp [mul_inv_rev]

@[simp] theorem actSet_one (S : Finset (W d)) : actSet 1 S = S := by
  ext x; simp

@[simp] theorem actSet_inv_actSet (g : Auto d) (S : Finset (W d)) :
    actSet g⁻¹ (actSet g S) = S := by
  rw [← actSet_mul, inv_mul_cancel, actSet_one]

@[simp] theorem card_actSet (g : Auto d) (S : Finset (W d)) : (actSet g S).card = S.card :=
  Finset.card_image_of_injective _ (act_injective g)

/-! ## The minimum bounding sub-cube -/

/-- The **free coordinates** of `S`: those on which two nodes of `S` differ.  The minimum
bounding sub-cube `Q_b` of `S` is spanned by them, `b = |free S|`. -/
def free (S : Finset (W d)) : Finset (Fin d) :=
  Finset.univ.filter (fun i => ∃ u ∈ S, ∃ v ∈ S, u i ≠ v i)

/-- `free` is monotone: a coordinate on which two nodes of `S` differ is one on which two nodes
of `T ⊇ S` differ. -/
theorem free_mono {S T : Finset (W d)} (h : S ⊆ T) : free S ⊆ free T := by
  intro i hi
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨u, hu, v, hv, e⟩ := hi
  exact ⟨u, h hu, v, h hv, e⟩

/-- `x` lies in the minimum bounding sub-cube of `S`: it agrees with every node of `S` off the
free coordinates. -/
def inQb (S : Finset (W d)) (x : W d) : Prop := ∀ i, i ∉ free S → ∀ v ∈ S, x i = v i

instance (S : Finset (W d)) (x : W d) : Decidable (inQb S x) := by
  unfold inQb; infer_instance

theorem act_apply_perm (g : Auto d) (x : W d) (i : Fin d) :
    act g x (g.perm i) = xor (x i) (g.mask (g.perm i)) := by
  simp [act]

/-- **The free coordinates are equivariant.** -/
theorem free_actSet (g : Auto d) (S : Finset (W d)) :
    free (actSet g S) = (free S).image g.perm := by
  ext i
  obtain ⟨i, rfl⟩ := g.perm.surjective i
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    refine ⟨act g⁻¹ u, (mem_actSet g S u).1 hu, act g⁻¹ v, (mem_actSet g S v).1 hv, ?_⟩
    intro e; apply h
    have hu' : u = act g (act g⁻¹ u) := by simp
    have hv' : v = act g (act g⁻¹ v) := by simp
    rw [hu', hv', act_apply_perm, act_apply_perm, e]
  · rintro ⟨u, hu, v, hv, h⟩
    refine ⟨act g u, (act_mem_actSet g S u).2 hu, act g v, (act_mem_actSet g S v).2 hv, ?_⟩
    rw [act_apply_perm, act_apply_perm]
    intro e; apply h
    cases hu : u i <;> cases hv : v i <;> simp_all

/-- **The dimension `b` of the bounding sub-cube is invariant.** -/
theorem card_free_actSet (g : Auto d) (S : Finset (W d)) :
    (free (actSet g S)).card = (free S).card := by
  rw [free_actSet]; exact Finset.card_image_of_injective _ g.perm.injective

/-- **The bounding sub-cube is equivariant.** -/
theorem inQb_actSet (g : Auto d) (S : Finset (W d)) (x : W d) :
    inQb (actSet g S) (act g x) ↔ inQb S x := by
  unfold inQb
  rw [free_actSet]
  constructor
  · intro h i hi v hv
    have := h (g.perm i) (by
      simp only [Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]; exact hi)
      (act g v) ((act_mem_actSet g S v).2 hv)
    rw [act_apply_perm, act_apply_perm] at this
    cases hx : x i <;> cases hv' : v i <;> simp_all
  · intro h i hi v hv
    obtain ⟨i, rfl⟩ := g.perm.surjective i
    have hi' : i ∉ free S := by
      intro hm; exact hi (Finset.mem_image.2 ⟨i, hm, rfl⟩)
    have hv0 := (mem_actSet g S v).1 hv
    have := h i hi' _ hv0
    have hv' : v = act g (act g⁻¹ v) := by simp
    rw [hv', act_apply_perm, act_apply_perm, this]

/-! ## Symmetrisation -/

/-- The **symmetrisation** of a rule `core` (the coordinates a robot at `p` may flip when the
occupied set is `S`): the union, over every automorphism `g`, of the moves `core` prescribes in
the image `g S`, pulled back by `g`. -/
def sym (core : Finset (W d) → W d → Finset (Fin d)) (S : Finset (W d)) (p : W d) :
    Finset (Fin d) :=
  Finset.univ.biUnion (fun g : Auto d => (core (actSet g S) (act g p)).image g.perm.symm)

theorem mem_sym (core : Finset (W d) → W d → Finset (Fin d)) (S : Finset (W d)) (p : W d)
    (j : Fin d) : j ∈ sym core S p ↔ ∃ g : Auto d, g.perm j ∈ core (actSet g S) (act g p) := by
  simp only [sym, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨g, i, hi, rfl⟩; exact ⟨g, by simpa using hi⟩
  · rintro ⟨g, hg⟩; exact ⟨g, _, hg, by simp⟩

/-- **The symmetrisation is equivariant**, whatever the rule: the moves at `h p` in `h S` are the
images by `h` of the moves at `p` in `S`. -/
theorem sym_actSet (core : Finset (W d) → W d → Finset (Fin d)) (h : Auto d)
    (S : Finset (W d)) (p : W d) :
    sym core (actSet h S) (act h p) = (sym core S p).image h.perm := by
  ext j
  obtain ⟨j, rfl⟩ := h.perm.surjective j
  rw [Finset.mem_image]
  simp only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  rw [mem_sym, mem_sym]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g * h, ?_⟩
    simpa [Equiv.Perm.mul_apply] using hg
  · rintro ⟨g, hg⟩
    refine ⟨g * h⁻¹, ?_⟩
    have e1 : (g * h⁻¹).perm (h.perm j) = g.perm j := by simp [Equiv.Perm.mul_apply]
    rw [e1, actSet_mul, actSet_inv_actSet, act_mul, act_inv_act]
    exact hg

/-- A rule that is already equivariant equals its symmetrisation. -/
theorem sym_eq_of_equivariant (core : Finset (W d) → W d → Finset (Fin d))
    (hc : ∀ g S p, core (actSet g S) (act g p) = (core S p).image g.perm)
    (S : Finset (W d)) (p : W d) : sym core S p = core S p := by
  ext j
  rw [mem_sym]
  constructor
  · rintro ⟨g, hg⟩
    rw [hc, Finset.mem_image] at hg
    obtain ⟨i, hi, e⟩ := hg
    rwa [g.perm.injective e] at hi
  · intro hj; exact ⟨1, by simpa using hj⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
