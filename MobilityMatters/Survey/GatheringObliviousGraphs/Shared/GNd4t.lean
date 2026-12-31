module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SigDir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TwDir
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Nd4Dir

@[expose] public section

/-!
# Shared: the automorphism `gG (sig τ) y (tw D t)` acts on nodes coded along four directions

The definitions `gT, nd4, act, sig, tw, gG, actT` and the proofs of `g_nd4` and `g_nd4T` that
three hypercube files (`HypercubeUPath3ClawStayQLeafRCommonTStar`, `…RShiftTIn`, `…RShiftTStay`)
each carried, stated once.  Those files now define their local names as `abbrev`s of these
definitions and their local `g_nd4`, `g_nd4T`, `sig_dir` as one-line applications of the theorems
here.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Cor. 1 p.8 lassos (no survey claim) | `g_nd4` | PROVED |
| helper of [Cicerone2025Gathering] Cor. 1 p.8 lassos (no survey claim) | `g_nd4T` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd4t

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (Wd)

/-- The automorphism `v ↦ y ⊕ σ (y ⊕ v)` of `Q_d`. -/
def gT {d : ℕ} (σ : Equiv.Perm (Fin d)) (y v : Wd d) : Wd d :=
  fun l => xor (y l) (xor (y (σ.symm l)) (v (σ.symm l)))

/-- The node `y ⊕ Σ_{m i} e_{D i}` coded by `m`. -/
def nd4 {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) (m : Fin 4 → Bool) : Wd d :=
  fun l => xor (y l) (decide (∃ i, m i = true ∧ D i = l))

/-- The action of a permutation of the four directions on the codes. -/
def act (τ : Equiv.Perm (Fin 4)) (m : Fin 4 → Bool) : Fin 4 → Bool := fun j => m (τ.symm j)

open Classical in
/-- The frame acting on the directions `D` as `τ` acts on `0, 1, 2, 3`. -/
noncomputable def sig {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (τ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin d) :=
  τ.extendDomain (Equiv.ofInjective _ hinj)

/-- The offset word of a code. -/
def tw {d : ℕ} (D : Fin 4 → Fin d) (t : Fin 4 → Bool) : Wd d :=
  fun l => decide (∃ i, t i = true ∧ D i = l)

/-- The automorphism `v ↦ T ⊕ y ⊕ σ (y ⊕ v)` of `Q_d`. -/
def gG {d : ℕ} (σ : Equiv.Perm (Fin d)) (y T v : Wd d) : Wd d :=
  fun l => xor (T l) (gT σ y v l)

/-- Permute the four directions by `τ`, then translate by `t`. -/
def actT (τ : Equiv.Perm (Fin 4)) (t m : Fin 4 → Bool) : Fin 4 → Bool :=
  fun j => xor (act τ m j) (t j)

theorem sig_dir {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (τ : Equiv.Perm (Fin 4)) (i : Fin 4) : sig hinj τ (D i) = D (τ i) :=
  SigDir.sig_dir_aux hinj τ i

theorem g_nd4 {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D) (τ : Equiv.Perm (Fin 4))
    (y : Wd d) (m : Fin 4 → Bool) :
    gT (sig hinj τ) y (nd4 y D m) = nd4 y D (act τ m) := by
  funext l
  have key : (∃ i, m i = true ∧ D i = (sig hinj τ).symm l) ↔
      (∃ j, m (τ.symm j) = true ∧ D j = l) := by
    constructor
    · rintro ⟨i, hi, hl⟩
      refine ⟨τ i, by simpa using hi, ?_⟩
      rw [← sig_dir hinj, hl, Equiv.apply_symm_apply]
    · rintro ⟨j, hj, hl⟩
      refine ⟨τ.symm j, hj, ?_⟩
      rw [Equiv.eq_symm_apply, sig_dir hinj, Equiv.apply_symm_apply, hl]
  simp only [gT, nd4, act]
  by_cases h1 : ∃ i, m i = true ∧ D i = (sig hinj τ).symm l
  · have h2 := key.mp h1
    cases y l <;> cases y ((sig hinj τ).symm l) <;> simp [h1, h2]
  · have h2 : ¬ ∃ j, m (τ.symm j) = true ∧ D j = l := fun h => h1 (key.mpr h)
    cases y l <;> cases y ((sig hinj τ).symm l) <;> simp only [h1, h2] <;> decide

/-- **The automorphism `gG` acts on codes**: it sends the node coded by `m` to the node coded by
`actT τ t m`. -/
theorem g_nd4T {d : ℕ} {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (τ : Equiv.Perm (Fin 4)) (t : Fin 4 → Bool) (y : Wd d) (m : Fin 4 → Bool) :
    gG (sig hinj τ) y (tw D t) (nd4 y D m) = nd4 y D (actT τ t m) := by
  funext l
  have h1 := congrFun (g_nd4 hinj τ y m) l
  show xor (tw D t l) (gT (sig hinj τ) y (nd4 y D m) l) = _
  rw [h1]
  by_cases hl : ∃ j, D j = l
  · obtain ⟨j, rfl⟩ := hl
    have e1 : tw D t (D j) = t j := TwDir.tw_dir_aux hinj t j
    have e2 : ∀ m' : Fin 4 → Bool, nd4 y D m' (D j) = xor (y (D j)) (m' j) :=
      fun m' => Nd4Dir.nd4_dir_aux hinj y m' j
    rw [e1, e2, e2]
    simp only [actT]
    generalize act τ m j = x
    generalize t j = s
    generalize y (D j) = q
    revert x s q
    decide
  · push Not at hl
    have e3 : tw D t l = false := by simp [tw, hl]
    have e4 : ∀ m' : Fin 4 → Bool, nd4 y D m' l = y l := fun m' => by simp [nd4, hl]
    rw [e3, e4, e4]
    simp

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd4t
