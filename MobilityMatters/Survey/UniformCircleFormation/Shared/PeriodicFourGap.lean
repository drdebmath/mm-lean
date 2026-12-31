module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasSum
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasCosCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasTheta0

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the clockwise gaps of a period-4 set (shared)

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.2.24 and 5.2.28 pp. 50-52 (setup). Cleanup #6736: one proof behind `p4e_gapw` (AsyncPreRegularCoverPeriodicFourEnd.lean) and `p4s_gap` (AsyncPreRegularCoverPeriodicFourSED.lean).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.2.24, 5.2.28 (gaps of a period-4 set are its angles, four consecutive sum to `2π/m`) | `ucf_p4_gap` | PROVED |
| (helper) squared norm in coordinates | `ucf_p4_normsq` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The squared norm of a point of the plane in coordinates. -/
theorem ucf_p4_normsq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]

/-- For `|S| = 4m` and the angle sequence of `y` fixed by the rotation by 4: the clockwise gaps are the angles of the sequence, the clockwise angle from `y` to its `4j`-th clockwise point is `j · 2π/m` (`4j < |S|`), and four consecutive angles sum to `2π/m`. -/
theorem ucf_p4_gap {S : Finset P} {m : ℕ} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hm : S.card = 4 * m) {y : P} (hy : y ∈ S) (hB4 : (alphaSeq S y).rotate 4 = alphaSeq S y) :
    (∀ l, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      theta S (cwSeq S y l) (cwSeq S y (l + 1))) ∧
    (∀ j, 4 * j < S.card → cw (center S) y (cwSeq S y (4 * j)) = j * (2 * Real.pi / m)) ∧
    theta S (cwSeq S y 0) (cwSeq S y (0 + 1)) + theta S (cwSeq S y 1) (cwSeq S y (1 + 1)) +
      theta S (cwSeq S y 2) (cwSeq S y (2 + 1)) + theta S (cwSeq S y 3) (cwSeq S y (3 + 1)) =
        2 * Real.pi / m := by
  have hzS : ∀ l, cwSeq S y l ∈ S := fun l => fc_seq_mem hy l
  have hnext : ∀ l, cwSeq S y (l + 1) ≠ cwSeq S y l := by
    intro l
    have he : (S.erase (cwSeq S y l)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hzS l)]; omega
    rw [fc_seq_succ S y l]
    exact Finset.ne_of_mem_erase (fc_next_spec he).1
  have hzc : ∀ l, cwSeq S y l ≠ center S := fun l =>
    fc_ne_center hC (hzS l) (hzS (l + 1)) (hnext l).symm
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ l, w l = cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = theta S (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hwpos : ∀ l, 0 < w l := by
    intro l
    rw [hw]
    refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hnext l ?_)
    exact (fc_inj hC (hzS l) (hzS (l + 1)) h0.symm).symm
  have hwlt : ∀ l, w l < 2 * Real.pi := fun l => by rw [hw]; exact (fc_cw_mem _ _ _).2
  have ht0 : ∀ l, 0 ≤ t l := fun l => by rw [ht]; exact EuclideanGeometry.angle_nonneg _ _ _
  have htpi : ∀ l, t l ≤ Real.pi := fun l => by
    rw [ht]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hcos : ∀ l, Real.cos (w l) = Real.cos (t l) := by
    intro l
    rw [hw, ht]
    exact (ucf_cos_cw (hzc l) (hzc (l + 1))).symm
  have hper : ∀ l, cwSeq S y (l + S.card) = cwSeq S y l := by
    intro l
    rw [← ucf_seq_mod hC hy (l + S.card), Nat.add_mod_right, ucf_seq_mod hC hy l]
  have hrot : ∀ l, (alphaSeq S y).rotate (l + 4) = (alphaSeq S y).rotate l := by
    intro l
    rw [show l + 4 = 4 + l by omega, ← List.rotate_rotate, hB4]
  have hpos : 0 < S.card := by omega
  have ht4 : ∀ l, t (l + 4) = t l := by
    intro l
    rw [ht, ht, fc_seq_succ S y (l + 4), fc_seq_succ S y l]
    apply ucf_theta0 hpos
    rw [ucf_alpha_rot hC hy, ucf_alpha_rot hC hy, hrot]
  have htN : ∀ l, t (l + S.card) = t l := by
    intro l
    rw [ht, ht, show l + S.card + 1 = l + 1 + S.card by omega, hper, hper]
  have hwt : ∀ l, w l ≤ Real.pi → w l = t l := fun l h =>
    Real.injOn_cos ⟨(hwpos l).le, h⟩ ⟨ht0 l, htpi l⟩ (hcos l)
  have hsumN : ∑ l ∈ Finset.range S.card, w l = 2 * Real.pi := by
    rw [← ucf_cw_sum hC hy (by omega)]
    exact Finset.sum_congr rfl (fun l _ => hw l)
  have hle : ∀ l < S.card, w l ≤ Real.pi := by
    intro l hl
    by_contra hgt
    push Not at hgt
    have hc2 : t l = 2 * Real.pi - w l := by
      apply Real.injOn_cos ⟨ht0 l, htpi l⟩ ⟨by linarith [hwlt l], by linarith⟩
      rw [Real.cos_two_pi_sub, hcos]
    obtain ⟨l', hl'N, hl'ne, htl'⟩ : ∃ l', l' < S.card ∧ l' ≠ l ∧ t l' = t l := by
      by_cases h4 : l + 4 < S.card
      · exact ⟨l + 4, h4, by omega, ht4 l⟩
      · refine ⟨l + 4 - S.card, by omega, by omega, ?_⟩
        rw [← htN (l + 4 - S.card), show l + 4 - S.card + S.card = l + 4 by omega, ht4]
    have hpair : 2 * Real.pi ≤ w l + w l' := by
      by_cases hw' : w l' ≤ Real.pi
      · rw [hwt l' hw', htl', hc2]; linarith
      · push Not at hw'; linarith
    have hlm : l ∈ Finset.range S.card := Finset.mem_range.2 hl
    have hl'm : l' ∈ (Finset.range S.card).erase l :=
      Finset.mem_erase.2 ⟨hl'ne, Finset.mem_range.2 hl'N⟩
    have hne : (((Finset.range S.card).erase l).erase l').Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hl'm, Finset.card_erase_of_mem hlm,
        Finset.card_range]; omega
    have hrest : 0 < ∑ i ∈ ((Finset.range S.card).erase l).erase l', w i :=
      Finset.sum_pos (fun i _ => hwpos i) hne
    rw [← Finset.add_sum_erase (Finset.range S.card) w hlm,
      ← Finset.add_sum_erase ((Finset.range S.card).erase l) w hl'm] at hsumN
    linarith
  have hwall : ∀ l, w l = t l := by
    intro l
    have hmod : w l = w (l % S.card) := by
      rw [hw, hw, fc_seq_succ S y l, fc_seq_succ S y (l % S.card), ucf_seq_mod hC hy l]
    apply hwt
    rw [hmod]
    exact hle _ (Nat.mod_lt _ hpos)
  have hw4 : ∀ l, w (l + 4) = w l := fun l => by rw [hwall, hwall, ht4]
  have hw4j : ∀ i r, w (4 * i + r) = w r := by
    intro i r
    induction i with
    | zero => simp
    | succ i ih => rw [show 4 * (i + 1) + r = 4 * i + r + 4 by ring, hw4, ih]
  have hsum4 : ∀ i, ∑ l ∈ Finset.range (4 * i), w l = i * (w 0 + w 1 + w 2 + w 3) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h0 : w (4 * i) = w 0 := by simpa using hw4j i 0
      rw [show 4 * (i + 1) = 4 * i + 3 + 1 by ring, Finset.sum_range_succ,
        show 4 * i + 3 = 4 * i + 2 + 1 by ring, Finset.sum_range_succ,
        show 4 * i + 2 = 4 * i + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, h0, hw4j i 1,
        show 4 * i + 1 + 1 = 4 * i + 2 by ring, hw4j i 2,
        show 4 * i + 2 + 1 = 4 * i + 3 by ring, hw4j i 3]
      push_cast; ring
  have hs : (m : ℝ) * (w 0 + w 1 + w 2 + w 3) = 2 * Real.pi := by
    rw [← hsum4 m, ← hm, hsumN]
  have hm0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    exact_mod_cast this.ne'
  have hs' : w 0 + w 1 + w 2 + w 3 = 2 * Real.pi / m := by
    rw [eq_div_iff hm0]; linear_combination hs
  refine ⟨fun l => by rw [← hw l, ← ht l]; exact hwall l, fun j hj => ?_, ?_⟩
  · have e : ∑ l ∈ Finset.range (4 * j), cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
        ∑ l ∈ Finset.range (4 * j), w l := Finset.sum_congr rfl (fun l _ => (hw l).symm)
    rw [ucf_cw_partial hC hy (4 * j) hj, e, hsum4 j, hs']
  · rw [← ht 0, ← ht 1, ← ht 2, ← ht 3, ← hwall 0, ← hwall 1, ← hwall 2, ← hwall 3]
    exact hs'

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
