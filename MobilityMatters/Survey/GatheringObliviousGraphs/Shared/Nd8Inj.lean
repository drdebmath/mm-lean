module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GNd8

@[expose] public section

/-!
# Shared proof of `nd8_inj` for the cube of `y` along `a, b, e`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9.  The eight
`HypercubeUPath3ClawSide…` files each define the same code table `tb` and node map `nd8`
locally and prove that `nd8 y a b e` is injective with the same argument.  This file proves it
once, abstractly over the bit table `tb` (only that codes are determined by their bits is needed).

| Source | Lean name | Status |
| --- | --- | --- |
| helper for Corollary 1 p.8 | `Nd8Inj.nd8_inj_gen` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Nd8Inj

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (Wd dir3)
open MobilityMatters.Survey.GatheringObliviousGraphs.GNd8 (bBg bBg_dir)

/-- **Distinct codes give distinct nodes**: for pairwise distinct `a, b, e` and a bit table `tb`
that separates codes, `n ↦ y` with the coordinates of the bits of `n` flipped is injective. -/
theorem nd8_inj_gen {d : ℕ} (tb : Fin 8 → Fin 3 → Bool)
    (htb : ∀ n n' : Fin 8, (∀ j, tb n j = tb n' j) → n = n') (y : Wd d)
    {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) :
    Function.Injective (fun n : Fin 8 => fun l : Fin d => xor (y l) (bBg tb a b e n l)) := by
  intro n n' h
  apply htb
  intro j
  have := congrFun h (dir3 a b e j)
  simp only [bBg_dir tb hab hea heb] at this
  revert this
  cases y (dir3 a b e j) <;> simp

end MobilityMatters.Survey.GatheringObliviousGraphs.Nd8Inj
