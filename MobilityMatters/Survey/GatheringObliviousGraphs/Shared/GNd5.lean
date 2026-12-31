module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Shared proof of `g_nd5` for the five nodes of S1 under the frames `1` and `swap b e`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (the hypercube round-robin
lassos through the path, the claw and S1).  The files `HypercubeUPath3ClawOutQStayROntoNBackFStay`
and `HypercubeUPath3ClawOutQStayROntoNStayFrozen` each define the same automorphism `gT`, node
table `nd5`, frames `frP` and code action `hat2` locally and proved `g_nd5` with the same proof.
This file proves it once (task 5093), with `nd5`, `frP`, `hat2` unfolded and abstractly over the
automorphism family `G`, using only the three facts both files prove about `gT`: `G 1 y` is the
identity, `G σ y` fixes `y`, and `G σ y` sends a step along `j` to a step along `σ j`.
The old names `g_nd5` in both files are now one-line applications.  No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper for the lassos of Corollary 1 p.8 | `GNd5.g_nd5_swap_gen` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.GNd5

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (Wd flipR)

/-- **The two frames on the five nodes**: for any family `G σ y` of maps that is the identity for
`σ = 1`, fixes `y` and sends a step along `j` to a step along `σ j`, the map for the frame
`![1, swap b e] p` sends the node of code `n` among `y, y + a, y + b, y + e, y + a + g` to the
node of code `![![0, 1, 2, 3, 4], ![0, 1, 3, 2, 4]] p n`, provided `a ≠ b`, `e ≠ a`, `g ≠ b`
and `g ≠ e`. -/
theorem g_nd5_swap_gen {d : ℕ} (G : Equiv.Perm (Fin d) → Wd d → Wd d → Wd d) (y : Wd d)
    (hone : ∀ v, G 1 y v = v) (hself : ∀ σ, G σ y y = y)
    (hflipR : ∀ σ v j, G σ y (flipR v j) = flipR (G σ y v) (σ j))
    {a b e g : Fin d} (hab : a ≠ b) (hea : e ≠ a) (hgb : g ≠ b) (hge : g ≠ e)
    (p : Fin 2) (n : Fin 5) :
    G ((![1, Equiv.swap b e] : Fin 2 → Equiv.Perm (Fin d)) p) y
        ((![y, flipR y a, flipR y b, flipR y e, flipR (flipR y a) g] : Fin 5 → Wd d) n) =
      (![y, flipR y a, flipR y b, flipR y e, flipR (flipR y a) g] : Fin 5 → Wd d)
        ((![![0, 1, 2, 3, 4], ![0, 1, 3, 2, 4]] : Fin 2 → Fin 5 → Fin 5) p n) := by
  have hflip : ∀ σ j, G σ y (flipR y j) = flipR y (σ j) := fun σ j => by
    rw [hflipR, hself]
  fin_cases p
  · fin_cases n <;> exact hone _
  · fin_cases n
    · exact hself _
    · show G (Equiv.swap b e) y (flipR y a) = flipR y a
      rw [hflip, Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hea)]
    · show G (Equiv.swap b e) y (flipR y b) = flipR y e
      rw [hflip, Equiv.swap_apply_left]
    · show G (Equiv.swap b e) y (flipR y e) = flipR y b
      rw [hflip, Equiv.swap_apply_right]
    · show G (Equiv.swap b e) y (flipR (flipR y a) g) = flipR (flipR y a) g
      rw [hflipR, hflip, Equiv.swap_apply_of_ne_of_ne hab (Ne.symm hea),
        Equiv.swap_apply_of_ne_of_ne hgb hge]

end MobilityMatters.Survey.GatheringObliviousGraphs.GNd5
