module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Shared proof of `g_nd8` for the cube of `y` along `a, b, e`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9 (the hypercube
round-robin lassos).  The eight `HypercubeUPath3ClawSide…` files each define the same
code table `tb`, its inverse `enc`, `cmb`, `hatT`, `bB`, `nd8` locally.  This file proves the
statement once, abstractly over `tb` and `enc` (only `tb (enc v) i = v i` is needed).

| Source | Lean name | Status |
| --- | --- | --- |
| helper for the lassos of Corollary 1 p.8 | `GNd8.g_nd8_gen` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.GNd8

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (Wd dir3 sig sig_dir gG)

/-- The offset of a code on a coordinate, for an arbitrary bit table `tb`. -/
def bBg {d : ℕ} (tb : Fin 8 → Fin 3 → Bool) (a b e : Fin d) (n : Fin 8) (l : Fin d) : Bool :=
  xor (decide (l = a) && tb n 0) (xor (decide (l = b) && tb n 1) (decide (l = e) && tb n 2))

theorem bBg_dir {d : ℕ} (tb : Fin 8 → Fin 3 → Bool) {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a)
    (heb : e ≠ b) (n : Fin 8) (j : Fin 3) : bBg tb a b e n (dir3 a b e j) = tb n j := by
  fin_cases j <;> simp [bBg, dir3, hab, Ne.symm hab, hea, Ne.symm hea, heb, Ne.symm heb]

theorem bBg_out {d : ℕ} (tb : Fin 8 → Fin 3 → Bool) {a b e : Fin d} (n : Fin 8) {l : Fin d}
    (hl : ∀ j, dir3 a b e j ≠ l) : bBg tb a b e n l = false := by
  have ha : ¬ l = a := fun h => hl 0 (by simp [dir3, h])
  have hb : ¬ l = b := fun h => hl 1 (by simp [dir3, h])
  have he : ¬ l = e := fun h => hl 2 (by simp [dir3, h])
  simp [bBg, ha, hb, he]

theorem sig_symm_dir_g {d : ℕ} {a b e : Fin d} (hinj : Function.Injective (dir3 a b e))
    (τ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (sig hinj τ).symm (dir3 a b e j) = dir3 a b e (τ.symm j) := by
  rw [Equiv.symm_apply_eq, sig_dir, Equiv.apply_symm_apply]

/-- **The automorphism `gG (sig hinj τ) (node m) y` sends the node of code `n` to the node of code
`m ⊕ τ n`**, for any bit table `tb` with a right inverse `enc` (`tb (enc v) i = v i`). -/
theorem g_nd8_gen {d : ℕ} (tb : Fin 8 → Fin 3 → Bool) (enc : (Fin 3 → Bool) → Fin 8)
    (htb : ∀ (v : Fin 3 → Bool) (i : Fin 3), tb (enc v) i = v i) (y : Wd d)
    {a b e : Fin d} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hinj : Function.Injective (dir3 a b e)) (τ : Equiv.Perm (Fin 3)) (m n : Fin 8) :
    gG (sig hinj τ) (fun l => xor (y l) (bBg tb a b e m l)) y
        (fun l => xor (y l) (bBg tb a b e n l)) =
      fun l => xor (y l) (bBg tb a b e
        (enc (fun i => xor (tb m i) (tb (enc (fun i => tb n (τ.symm i))) i))) l) := by
  funext l
  simp only [gG]
  by_cases hl : ∃ j, dir3 a b e j = l
  · obtain ⟨j, rfl⟩ := hl
    simp only [sig_symm_dir_g, bBg_dir tb hab hea heb, htb]
    cases y (dir3 a b e j) <;> cases y (dir3 a b e (τ.symm j)) <;> cases tb m j <;>
      cases tb n (τ.symm j) <;> rfl
  · simp only [not_exists] at hl
    have hl' : ∀ j, dir3 a b e j ≠ (sig hinj τ).symm l := by
      intro j h
      apply hl (τ j)
      rw [← sig_dir hinj, h, Equiv.apply_symm_apply]
    rw [bBg_out tb _ hl, bBg_out tb _ hl, bBg_out tb _ hl']
    simp

end MobilityMatters.Survey.GatheringObliviousGraphs.GNd8
