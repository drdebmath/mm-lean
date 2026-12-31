module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Coordinate automorphisms act on four-direction codes

Shared proof of the helper `g_nd`, which was repeated (task #5091) in
`HypercubeUPath3ClawOutQLeafRLeafWStayXBack` and `HypercubeUPath3ClawOutQLeafRLeafWStayXStay`.
Each file defines its own `gA`, `nd`, `act`; they are definitionally `gAS`, `ndS`, `actS` below
(same bodies). Each file's `sig hinj τ` is passed as the coordinate permutation `σ`, together with
the two facts the proof uses (`sig_symm_dir`, `sig_symm_out`), which each file already proves.

No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering] Corollary 1 p.8 (helper only) | `g_nd_of_dir` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.GNd

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (Wd)

/-- The automorphism `v ↦ t ⊕ σ (y ⊕ v)` of `Q_d` (same body as each file's `gA`). -/
def gAS {d : ℕ} (σ : Equiv.Perm (Fin d)) (y t v : Wd d) : Wd d :=
  fun l => xor (t l) (xor (y (σ.symm l)) (v (σ.symm l)))

/-- The node of the code `c` along the four directions `D` (same body as each file's `nd`). -/
def ndS {d : ℕ} (y : Wd d) (D : Fin 4 → Fin d) (c : Fin 4 → Bool) : Wd d :=
  fun l => xor (y l) (decide (∃ i, D i = l ∧ c i = true))

/-- The automorphism `s ⊕ τ` of the code cube (same body as each file's `act`). -/
def actS (s : Fin 4 → Bool) (τ : Equiv.Perm (Fin 4)) (c : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i => xor (s i) (c (τ.symm i))

/-- **On coded nodes, a coordinate automorphism acts on the codes.** If the coordinate permutation
`σ` permutes the four directions `D` as `τ` does (`hdir`) and fixes all other coordinates
(`hout`), then the automorphism with `σ` that sends `y` to the node of `s` acts as `actS s τ` on
the codes. The proof compares the two words on the four directions and off them. -/
theorem g_nd_of_dir {d : ℕ} (y : Wd d) {D : Fin 4 → Fin d} (hinj : Function.Injective D)
    (σ : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin 4))
    (hdir : ∀ i, σ.symm (D i) = D (τ.symm i))
    (hout : ∀ l, (¬ ∃ i, D i = l) → σ.symm l = l)
    (s c : Fin 4 → Bool) :
    gAS σ y (ndS y D s) (ndS y D c) = ndS y D (actS s τ c) := by
  have bitD : ∀ (c : Fin 4 → Bool) (j : Fin 4), decide (∃ i, D i = D j ∧ c i = true) = c j := by
    intro c j
    cases h : c j
    · simp only [decide_eq_false_iff_not, not_exists, not_and]
      intro i hi; rw [hinj hi, h]; simp
    · simp only [decide_eq_true_eq]; exact ⟨j, rfl, h⟩
  funext l
  by_cases hl : ∃ i, D i = l
  · obtain ⟨i, rfl⟩ := hl
    simp only [gAS, ndS, hdir, bitD]
    simp only [actS]
    cases y (D i) <;> cases y (D (τ.symm i)) <;> cases s i <;> cases c (τ.symm i) <;> rfl
  · have h0 : ∀ c : Fin 4 → Bool, decide (∃ i, D i = l ∧ c i = true) = false := by
      intro c; simp only [decide_eq_false_iff_not]; rintro ⟨i, hi, -⟩; exact hl ⟨i, hi⟩
    simp only [gAS, ndS, hout l hl, h0]
    cases y l <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.GNd
