module

public import MobilityMatters.Survey.TreasureHunt.Advice.TreeAddress

@[expose] public section

/-!
# Averaging the retained vertices over one common coloring index

Part of the shared coloring proof for hub task #3180.

For a coloring index `s`, a node `v` of depth `≤ D` is retained when the colors `h s` of its
address agree with those of the treasure's address at every step below `depth v`.  The nodes
whose address equals the treasure's prefix are at most one per depth (`Coordinates.unique`),
so at most `D + 1`; every other node of depth `≤ D` has a step `i` with two different ports
`x ≠ y < 2 e < 2 ^ m` (`Coordinates.bound`, and `depth treasure = D`), so at most
`2 m + 1` indices retain it.  Swapping the two sums (`Finset.sum_comm`), the retained sets over
the `N` indices have total size `≤ N (D + 1) + (2 m + 1) n`, with `n = e + 1` on a tree
(`IsTree.card_edgeFinset`); an index no worse than the average has at most
`D + 1 + n / 2 ^ b` retained nodes, and `2 ^ b C ≥ 16 (e + 1)`, `C ≥ 4 D`, `D ≥ 3` give
twice that `≤ C`.

| Source | Lean | Status |
|---|---|---|
| [Miller2015Tradeoffs] Thm 4.1 p.14, alternative argument | `sparse_row` | PROVED |
| arithmetic of the average | `retain_arith`, `pow_log_mul` | PROVED |
| `n = e + 1` on a tree | `tree_card_eq` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceTreeCore

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Survey.TreasureHunt.AdviceWalk

/-- Retain only vertices whose whole address agrees in color with the corresponding
prefix of the treasure address. -/
def Retained (w : GraphAgentInstance) (a : Coordinates w) (D : ℕ)
    (test : ℕ → ℕ → Bool) (v : Fin w.n) : Prop :=
  depth w v ≤ D ∧ ∀ i < depth w v, test i (a.port v i) = true

/-- A tree has one node more than edges. -/
theorem tree_card_eq (W : GraphAgentInstance) (ht : W.H.IsTree) :
    W.n = instanceEdges W + 1 := by
  classical
  have h := ht.card_edgeFinset
  rw [Fintype.card_fin] at h
  unfold instanceEdges
  convert h.symm using 3
  ext x
  simp only [SimpleGraph.mem_edgeFinset]

/-- `2 ^ (log₂(e / C) + 5) · C ≥ 16 (e + 1)`. -/
theorem pow_log_mul (e C : ℕ) (hC : 0 < C) :
    16 * (e + 1) ≤ 2 ^ (Nat.log 2 (e / C) + 5) * C := by
  have h1 : e / C < 2 ^ (Nat.log 2 (e / C) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : e < C * (e / C + 1) := Nat.lt_mul_div_succ e hC
  have h3 : C * (e / C + 1) ≤ C * 2 ^ (Nat.log 2 (e / C) + 1) := Nat.mul_le_mul_left _ h1
  have h4 : 2 ^ (Nat.log 2 (e / C) + 5) = 16 * 2 ^ (Nat.log 2 (e / C) + 1) := by
    rw [show Nat.log 2 (e / C) + 5 = (Nat.log 2 (e / C) + 1) + 4 by omega, pow_add]
    ring
  rw [h4]
  calc 16 * (e + 1) ≤ 16 * (C * 2 ^ (Nat.log 2 (e / C) + 1)) := by omega
    _ = 16 * 2 ^ (Nat.log 2 (e / C) + 1) * C := by ring

/-- The arithmetic of the average. -/
theorem retain_arith (X D C e r k n : ℕ) (hk : 0 < k) (hr : 0 < r) (hD : 3 ≤ D)
    (hDC : 4 * D ≤ C) (hn : n = e + 1) (hre : 16 * (e + 1) ≤ r * C)
    (hle : r * k * X ≤ r * k * (D + 1) + k * n) : 2 * X ≤ C := by
  have h1 : r * X ≤ r * (D + 1) + n := by
    have : k * (r * X) ≤ k * (r * (D + 1) + n) := by
      calc k * (r * X) = r * k * X := by ring
        _ ≤ r * k * (D + 1) + k * n := hle
        _ = k * (r * (D + 1) + n) := by ring
    exact Nat.le_of_mul_le_mul_left this hk
  have h2 : r * (16 * D + 16) ≤ r * (7 * C) := Nat.mul_le_mul_left _ (by omega)
  have h3 : r * (16 * X) ≤ r * (8 * C) := by nlinarith
  have := Nat.le_of_mul_le_mul_left h3 hr
  omega

/-- An index for which a full traversal of the retained tree fits in the budget. -/
theorem sparse_row (w : GraphAgentInstance × ℕ) (hr : MillerTreeRange w)
    (hc : 4 * millerD w ≤ w.2) (a : Coordinates w.1) :
    let m := Nat.log 2 (millerE w) + 2
    let b := Nat.log 2 (millerE w / w.2) + 5
    let N := 2 ^ b * (2 * m + 1)
    ∀ h : ℕ → ℕ → ℕ, (∀ x y : ℕ, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ((Finset.range N).filter (fun s => h s x = h s y)).card ≤ 2 * m + 1) →
    ∃ s < N, ∃ F : Finset (Fin w.1.n), 2 * F.card ≤ w.2 ∧
      ∀ v, Retained w.1 a (millerD w)
        (fun i x => decide (h s x = h s (a.port w.1.treasure i))) v → v ∈ F := by
  classical
  intro m b N h hcol
  have hm : m = Nat.log 2 (millerE w) + 2 := rfl
  have hb : b = Nat.log 2 (millerE w / w.2) + 5 := rfl
  have hNd : N = 2 ^ b * (2 * m + 1) := rfl
  obtain ⟨⟨hD3, _, _⟩, ht⟩ := hr
  have hdt : depth w.1 w.1.treasure = millerD w := rfl
  have h2e : 2 * instanceEdges w.1 < 2 ^ m := by
    have h1 : instanceEdges w.1 < 2 ^ (Nat.log 2 (instanceEdges w.1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 2 ^ m = 2 ^ (Nat.log 2 (instanceEdges w.1) + 1) * 2 := by
      rw [hm, ← pow_succ]
      rfl
    omega
  let P : ℕ → Fin w.1.n → Prop := fun s v =>
    Retained w.1 a (millerD w) (fun i x => decide (h s x = h s (a.port w.1.treasure i))) v
  let R : ℕ → Finset (Fin w.1.n) := fun s => Finset.univ.filter (P s)
  let A : Finset (Fin w.1.n) := Finset.univ.filter (fun v =>
    depth w.1 v ≤ millerD w ∧ ∀ i < depth w.1 v, a.port v i = a.port w.1.treasure i)
  -- each node is retained by few indices, unless it lies on the treasure's address
  have hv : ∀ v : Fin w.1.n, ((Finset.range N).filter (fun s => P s v)).card ≤
      (if v ∈ A then N else 0) + (2 * m + 1) := by
    intro v
    by_cases hA : v ∈ A
    · simp only [hA, ite_true]
      have := Finset.card_filter_le (Finset.range N) (fun s => P s v)
      rw [Finset.card_range] at this
      omega
    · simp only [hA, ite_false, zero_add]
      by_cases hd : depth w.1 v ≤ millerD w
      · have hex : ∃ i < depth w.1 v, a.port v i ≠ a.port w.1.treasure i := by
          by_contra hc
          push Not at hc
          exact hA (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, hc⟩)
        obtain ⟨i, hi, hne⟩ := hex
        have hx := a.bound v i hi
        have hy := a.bound w.1.treasure i (by rw [hdt]; omega)
        refine le_trans (Finset.card_le_card ?_) (hcol _ _ (by omega) (by omega) hne)
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
        obtain ⟨_, hall⟩ := hs2
        refine Finset.mem_filter.2 ⟨hs1, ?_⟩
        have := hall i hi
        simpa using this
      · have : (Finset.range N).filter (fun s => P s v) = ∅ := by
          apply Finset.filter_false_of_mem
          intro s _ hP
          obtain ⟨hd', _⟩ := hP
          exact hd hd'
        rw [this, Finset.card_empty]
        omega
  -- at most one node per depth agrees with the treasure's address
  have hAc : A.card ≤ millerD w + 1 := by
    have := Finset.card_le_card_of_injOn (fun v => depth w.1 v) (t := Finset.range (millerD w + 1))
      (by
        intro v hv
        have hv' : v ∈ A := Finset.mem_coe.1 hv
        simp only [A, Finset.mem_filter] at hv'
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
      (by
        intro u hu v hv huv
        have hu' : u ∈ A := Finset.mem_coe.1 hu
        have hv' : v ∈ A := Finset.mem_coe.1 hv
        simp only [A, Finset.mem_filter] at hu' hv'
        obtain ⟨_, _, hagu⟩ := hu'
        obtain ⟨_, _, hagv⟩ := hv'
        have huv' : depth w.1 u = depth w.1 v := huv
        exact a.unique u v huv' fun i hi => (hagu i hi).trans (hagv i (by omega)).symm)
    simpa using this
  have hsum : ∑ s ∈ Finset.range N, (R s).card =
      ∑ v : Fin w.1.n, ((Finset.range N).filter (fun s => P s v)).card := by
    simp only [R, Finset.card_filter]
    exact Finset.sum_comm
  have hA' : ∑ v : Fin w.1.n, (if v ∈ A then N else 0) = A.card * N := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 2
    ext v
    simp
  have htot : ∑ s ∈ Finset.range N, (R s).card ≤
      N * (millerD w + 1) + (2 * m + 1) * w.1.n := by
    rw [hsum]
    calc ∑ v : Fin w.1.n, ((Finset.range N).filter (fun s => P s v)).card
        ≤ ∑ v : Fin w.1.n, ((if v ∈ A then N else 0) + (2 * m + 1)) :=
          Finset.sum_le_sum fun v _ => hv v
      _ = A.card * N + w.1.n * (2 * m + 1) := by
          rw [Finset.sum_add_distrib, hA', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ ≤ N * (millerD w + 1) + (2 * m + 1) * w.1.n := by
          have := Nat.mul_le_mul_right N hAc
          nlinarith
  have hN : 0 < N := by rw [hNd]; positivity
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.range N)
    (f := fun s => N * (R s).card) (g := fun _ => N * (millerD w + 1) + (2 * m + 1) * w.1.n)
    ⟨0, Finset.mem_range.2 hN⟩ (by
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Nat.mul_le_mul_left N htot)
  refine ⟨s, Finset.mem_range.1 hs, R s, ?_, fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  have hC : 0 < w.2 := by omega
  have hre : 16 * (instanceEdges w.1 + 1) ≤ 2 ^ b * w.2 := pow_log_mul _ _ hC
  have hn := tree_card_eq w.1 ht
  rw [hNd] at hle
  exact retain_arith (R s).card (millerD w) w.2 (instanceEdges w.1) (2 ^ b) (2 * m + 1) w.1.n
    (by omega) (by positivity) hD3 hc hn hre hle

end MobilityMatters.Survey.TreasureHunt.AdviceTreeCore
