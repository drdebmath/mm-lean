module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.TraversalClaim

@[expose] public section

/-!
# The `Ω(w²)` lower bound for width-`w` fractional tree traversal (piece Q4)

Hub task #7528, for the lower half of #405. Source: [Cosson2025Asynchronous] v2 Thm 2.2 (p. 5), which cites Bubeck,
Coester, Rabani, arXiv 2211.05753v2. That paper states the bound in running text (Sec. 1, p. 1; Sec. 3.6, p. 11), for
layered graphs and randomized algorithms. The hard tree here is an ADAPTATION of its Sec. 3.6 to layered trees with
unit edges and fractional algorithms (see `TraversalClaim.lean`).

| Source | Lean | status |
|---|---|---|
| constants `C_w ≥ (w/180)²` with Claim(w) | `exists_copyBound` | PROVED |
| Cos25 Thm 2.2, from BCR23 Sec. 3.6 | `fractionalTraversalLower` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LayeredTree

/-- For every width `w` there are constants `C ≥ (w/180)²` and `D ≥ 1` for which Claim(w) holds. -/
theorem exists_copyBound (w : ℕ) (hw : 1 ≤ w) : ∃ (C : ℝ) (D : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
    ((w : ℝ) / 180) ^ 2 ≤ C ∧ ∀ W N : ℕ, CopyBound W N w C D := by
  induction w, hw using Nat.le_induction with
  | base => exact ⟨1, 1, le_rfl, le_rfl, by norm_num, copy_one⟩
  | succ w hw ih =>
    obtain ⟨C, D, hC, hD, hwC, hcopy⟩ := ih
    obtain ⟨m, k, hm, hCm, hk, hCk, hgain⟩ := gain C hC
    have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hroot : (w : ℝ) / 180 ≤ √C := (le_abs_self _).trans (Real.abs_le_sqrt hwC)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpos : (0 : ℝ) < k + 3 * m * m := by positivity
    refine ⟨C * m * (3 * m + eabs m 0 / 2) / (k + 3 * m * m), k * D + 3 * m * m * D, ?_, ?_, ?_,
      fun W N => copy_succ hw (hcopy W N) (by linarith) hm hCm (Nat.mul_pos hk hD) ?_ rfl ?_⟩
    · linarith [Real.sqrt_nonneg C]
    · have := Nat.mul_pos hk hD
      omega
    · refine le_trans ?_ hgain
      push_cast
      nlinarith [hwC, hroot, hw']
    · push_cast
      exact mul_le_mul_of_nonneg_right hCk (Nat.cast_nonneg D)
    · push_cast
      rw [show (k : ℝ) * D + 3 * m * m * D = (k + 3 * m * m) * D by ring, ← mul_assoc,
        div_mul_cancel₀ _ hpos.ne']
      ring

/-- **[Cosson2025Asynchronous] Theorem 2.2**, from BCR23 Sec. 3.6: the competitive ratio of width-`w` fractional tree
traversal is `Ω(w²)`. -/
theorem fractionalTraversalLower : BCR23.FractionalTraversalLower := by
  refine ⟨1 / 32400, by norm_num, fun w hw x hx => ?_⟩
  obtain ⟨C, D, hC, hD, hwC, hcopy⟩ := exists_copyBound w hw
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hctx : Ctx w D w [] ∅ (fun _ => 0) 0 (C * (1 : ℕ) * D) := by
    constructor <;> simp [IsLayer]
  have hLB := hcopy w D 1 [] ∅ (fun _ => 0) 0 le_rfl hctx (by simp)
    fun t _ => LB.stop _ _ fun u _ => by simp [mix]
  rw [Finset.union_empty] at hLB
  have hV : mix ∅ (fun _ => 0) (fun _ => 0 + C * ((1 : ℕ) : ℝ) * D) [] = C * D := by simp [mix]
  obtain ⟨I, h1, h2, h3, h4⟩ := LB.exists_instance hw x hx hLB (by rw [hV]; positivity)
  rw [hV] at h4
  refine ⟨I, h1, h2, le_trans ?_ h4⟩
  have h3' : (I.depth : ℝ) ≤ D := by exact_mod_cast h3
  calc 1 / 32400 * (w : ℝ) ^ 2 * I.depth = ((w : ℝ) / 180) ^ 2 * I.depth := by ring
    _ ≤ C * D := mul_le_mul hwC h3' (Nat.cast_nonneg _) (by linarith)

end MobilityMatters.Survey.CollaborativeExploration.LayeredTree
