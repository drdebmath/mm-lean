module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Shared: the distance-two pair move keeps the pair apart (hypercube, round robin)

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper for #1455) | `tn_pair_guard_core` | PROVED |

One proof body for `tn_pair_guard`, repeated in `HypercubeUPath3EndOutHighCOutTNPair` and
`HypercubeUPath3EndOutHighCOutTFQOutRCentreBX` (task #6751); both are now applications of
`tn_pair_guard_core`, with the helpers `tnp_hframe_eq_iff`, `tnp_perm`.  The local `flipR` is the
same definition as in those files.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TnPairGuardCommon

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word with one coordinate flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A frame word lands on `q` exactly when it is `q ⊕ p` read back through `π`. -/
theorem tnp_hframe_eq_iff {d : ℕ} (p q v : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    hframe p π v = q ↔ ∀ m, v m = xor (p (π m)) (q (π m)) := by
  rw [funext_iff]
  constructor
  · intro h m
    have h1 := h (π m)
    simp only [hframe, Equiv.symm_apply_apply] at h1
    rw [← h1]
    cases p (π m) <;> cases v m <;> rfl
  · intro h l
    have h1 := h (π.symm l)
    simp only [Equiv.apply_symm_apply] at h1
    simp only [hframe, h1]
    cases p l <;> cases q l <;> rfl

/-- Two permuted coordinates: some permutation sends `a, e` to `i, j`. -/
theorem tnp_perm {d : ℕ} {a e i j : Fin d} (hea : e ≠ a) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π e = j := by
  refine ⟨Equiv.swap (Equiv.swap a i e) j * Equiv.swap a i, ?_, ?_⟩
  · have hne : Equiv.swap a i e ≠ i := by
      intro h
      have : Equiv.swap a i e = Equiv.swap a i a := by rw [h, Equiv.swap_apply_left]
      exact hea ((Equiv.swap a i).injective this)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) hij]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- **The distance-two pair move keeps the pair apart** ([Cicerone2025Gathering], Corollary 1
p.8; helper for #1455). Hypotheses: `hea : e ≠ a`, and `hD`: in the reference view, of a robot
at `y` in the two-robot configuration `![y, y ⊕ e_a ⊕ e_e]` (`flipR (flipR y a) e`), read with
no multiplicity detection (`.none`) through the identity frame `1`, the rule `u` answers
neither `some a` nor `some e` (it stays or flips a coordinate other than `a, e`).

Conclusion: for any two words `x, z` that differ in exactly two coordinates (Hamming distance
two), the adversary has a frame `π` such that the robot at `x`, seeing the two-robot
configuration `![x, z]` through `π`, moves to a node `w = hdest x π (u.move …)` that still
differs from `z` in at least two coordinates. Proof: `π` (from `tnp_perm`) sends `a, e` to the
two differing coordinates `i, j`; by `tnp_hframe_eq_iff` the view equals the reference view, so
the answer is `none` (then `w = x`) or `some k` with `k ∉ {a, e}`, and the flipped coordinate
`π k` lies outside `{i, j}`, so `w` still differs from `z` at `i` and `j`. -/
theorem tn_pair_guard_core (u : HRule) {d : ℕ} (y : Fin d → Bool) (a e : Fin d) (hea : e ≠ a)
    (hD : ¬ (u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some a ∨ u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some e)) :
    ∀ (x z : Fin d → Bool), (Finset.univ.filter (fun l => x l ≠ z l)).card = 2 →
    ∃ π : Equiv.Perm (Fin d),
      let w := hdest x π (u.move d (hview .none ![x, z] x π))
      2 ≤ (Finset.univ.filter (fun l => w l ≠ z l)).card := by
  intro x z hcard
  obtain ⟨i, j, hij, hD2⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨π, hπa, hπe⟩ := tnp_perm hea hij
  have hmem : ∀ l, x l ≠ z l ↔ (l = i ∨ l = j) := by
    intro l
    have := congrArg (fun s => l ∈ s) hD2
    simpa using this
  -- the difference pattern read through `π` is that of `a, e`
  have hpat : ∀ m, xor (x (π m)) (z (π m)) = xor (y m) (flipR (flipR y a) e m) := by
    intro m
    have hR : xor (y m) (flipR (flipR y a) e m) = xor (decide (m = a)) (decide (m = e)) := by
      simp only [flipR]
      cases y m <;> cases decide (m = a) <;> cases decide (m = e) <;> rfl
    rw [hR]
    by_cases hma : m = a
    · subst hma
      have hx : x (π m) ≠ z (π m) := (hmem _).mpr (Or.inl hπa)
      have hme : ¬ m = e := fun h => hea h.symm
      simp only [decide_true, hme, decide_false]
      revert hx; cases x (π m) <;> cases z (π m) <;> simp
    · by_cases hme : m = e
      · subst hme
        have hx : x (π m) ≠ z (π m) := (hmem _).mpr (Or.inr hπe)
        simp only [decide_true, hma, decide_false]
        revert hx; cases x (π m) <;> cases z (π m) <;> simp
      · have hx : ¬ x (π m) ≠ z (π m) := by
          rw [hmem]
          rintro (h | h)
          · exact hma (π.injective (h.trans hπa.symm))
          · exact hme (π.injective (h.trans hπe.symm))
        have hx' : x (π m) = z (π m) := not_not.mp hx
        simp only [hma, hme, decide_false, hx', Bool.xor_self]
  have hV : hview .none ![x, z] x π = hview .none ![y, flipR (flipR y a) e] y 1 := by
    funext v
    simp only [hview, hcount]
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq_comm, tnp_hframe_eq_iff, eq_comm (a := Matrix.vecCons y _ k), tnp_hframe_eq_iff]
    fin_cases k
    · simp
    · simp only [Equiv.Perm.one_apply]
      exact forall_congr' (fun m => iff_of_eq (congrArg (v m = ·) (hpat m)))
  refine ⟨π, ?_⟩
  dsimp only
  rw [hV]
  rcases hm : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) with _ | k
  · simp only [hdest]
    exact hcard.ge
  · rw [hm] at hD
    have hka : k ≠ a := fun h => hD (Or.inl (by rw [h]))
    have hke : k ≠ e := fun h => hD (Or.inr (by rw [h]))
    calc 2 = (Finset.univ.filter (fun l => x l ≠ z l)).card := hcard.symm
      _ ≤ _ := by
        apply Finset.card_le_card
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        have hl' : π.symm l ≠ k := by
          intro h
          rcases (hmem l).mp hl with h1 | h1
          · exact hka (π.injective (by rw [← h, Equiv.apply_symm_apply, h1, hπa]))
          · exact hke (π.injective (by rw [← h, Equiv.apply_symm_apply, h1, hπe]))
        simp only [hdest, hframe, unitW, hl', decide_false, Bool.xor_false]
        exact hl

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TnPairGuardCommon
