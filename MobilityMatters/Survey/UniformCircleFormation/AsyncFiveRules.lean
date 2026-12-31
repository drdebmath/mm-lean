module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedOrbit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedBiPairHalfTurn

@[expose] public section

/-!
# Uniform circle formation in ASYNC, five robots: the modified walker and finish rules

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.4.2 (pp. 72-73) and the proof of
Theorem 5.4.3 (pp. 73-74). Subtask of #731.

For `n = 5` the algorithm of §4.2 is kept except for the walkers and the finish set (p. 73).
`walkersOnSEC5` adds the four walker cases of p. 73 to `walkersOnSEC`, read on the footprints
(`fiveWalker`, as `stdWalker`); `finishSet5` adds the two finish-set cases of p. 74 to `finishSet`
(`fiveFinish`, as `stdFinish`).

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, walkers for `n = 5` (p. 73) | `walkersOnSEC5`, `fiveWalker` | DEFINITION |
| Thm 5.4.3, finish set for `n = 5` (p. 74) | `finishSet5`, `fiveFinish` | DEFINITION |
| Lemma 5.4.2 | `five_antipodal_reach` | PROVED |
| helper: the two points around an antipode | `far_pair_core` | PROVED |

Proof of Lemma 5.4.2 (pp. 72-73). The antipode `a` of `y` is on `SEC` and not a point of `S`;
its clockwise successor `w` and predecessor `u` in `S` both reach `a`, are consecutive
(`cwNext S u = w`), and differ from `y`, since otherwise `S` would lie in a closed half-disk.
All analogy classes are singletons (`lcl_uni_class`). If `u`, `w` are both non-movable, the pair
around the antipode of `w` contains a third point `u₁ ∉ {u, w}`; if it is also non-movable,
`u, w, u₁` are pairwise consecutive (Prop. 4.1.17, `lcl_nonmovable_singletons_consecutive`), a
clockwise 3-cycle among five points, which `fc_seq_rank` excludes.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

noncomputable section

/-- The points of `S` antipodal to some point of `S`. -/
def antipodalPts (S : Finset P) : Finset P := S.filter fun x => ∃ y ∈ S, Antipodal S x y

/-- The Bi-aperiodic walker case for `n = 5` (p. 73): exactly one satisfied point and two
antipodal analogous points. -/
def FiveBiWalkerCase (T : Finset P) : Prop :=
  IsBiAperiodic T ∧ (T.filter (Satisfied T)).card = 1 ∧
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ mu T x = mu T y ∧ Antipodal T x y

/-- The walkers of a Valid set of five points on `SEC` (p. 73): Uni-aperiodic with no antipodal
pair, the movable point reaching the antipode of another point with the smallest angle sequence
(Lemma 5.4.2); with one antipodal pair, the point consecutive to both; with two pairs, the point
antipodal to no other; Bi-aperiodic with one satisfied point and two antipodal analogous points,
the two analogous points that are not antipodal. Otherwise the walkers of `walkersOnSEC`. -/
def walkersOnSEC5 (T : Finset P) : Finset P :=
  if T.card = 5 ∧ IsUniAperiodic T then
    if antipodalPts T = ∅ then
      pickClass T fun C => IsMovable T C ∧ ∃ x ∈ C, ∃ y ∈ T, y ≠ x ∧ Reachable T x (antipode T y)
    else if (antipodalPts T).card = 2 then
      T.filter fun x => x ∉ antipodalPts T ∧ ∀ y ∈ antipodalPts T, Consecutive T x y
    else if (antipodalPts T).card = 4 then T \ antipodalPts T
    else walkersOnSEC T
  else if T.card = 5 ∧ FiveBiWalkerCase T then
    T.filter fun x => x ∉ antipodalPts T ∧ ∃ y ∈ T, y ≠ x ∧ mu T y = mu T x
  else walkersOnSEC T

/-- The walkers for `n = 5`, read on the footprints as `stdWalker` (p. 29). -/
def fiveWalker : WalkerRule := fun S => S.filter fun x => foot S x ∈ walkersOnSEC5 (footSet S)

/-- A point `q ≠ p` of `T = E(S) ∪ P` whose antipode the point `p` of `P` can reach (p. 74). -/
def FiveUniCand (S T Pr : Finset P) (q : P) : Prop :=
  q ∈ T ∧ ∀ p ∈ Pr, q ≠ p ∧ Reachable T p (antipode S q)

/-- The Uni-aperiodic finish point for `n = 5` (p. 74): the antipode of the candidate with the
lexicographically smallest angle sequence in `T`. -/
def FiveUniFinishPt (S T Pr : Finset P) (z : P) : Prop :=
  ∃ q, FiveUniCand S T Pr q ∧ z = antipode S q ∧ ∀ q', FiveUniCand S T Pr q' → mu T q ≤ mu T q'

/-- The Bi-aperiodic finish case for `n = 5` (p. 74): `P` has two non-consecutive points and the
two consecutive analogous points of `T = E(S) ∪ P` are not satisfied. -/
def FiveBiFinishCase (T Pr : Finset P) : Prop :=
  IsBiAperiodic T ∧ Pr.card = 2 ∧ (∀ x ∈ Pr, ∀ y ∈ Pr, ¬ Consecutive T x y) ∧
    ∀ x ∈ T, ∀ y ∈ T, Consecutive T x y → mu T x = mu T y → ¬ Satisfied T x ∧ ¬ Satisfied T y

/-- The finish set for `n = 5` (p. 74), with `P` the principal relocation of `I(S)`. -/
def finishSet5 (S : Finset P) : Finset P :=
  let Pr := principalReloc S
  let T := extPts S ∪ Pr
  if S.card = 5 ∧ IsUniAperiodic T ∧ Pr.card = 1 ∧ ∃ q, FiveUniCand S T Pr q then
    (if h : ∃! z, FiveUniFinishPt S T Pr z then {Classical.choose h.exists} else finishSet S)
  else if S.card = 5 ∧ FiveBiFinishCase T Pr then
    (if h : ∃! R', IsRelocation S R' ∧ R'.card = 2 ∧
        (∀ x ∈ R', ∀ y ∈ R', x ≠ y → Antipodal S x y) ∧ IsAnalogyClass (extPts S ∪ R') R'
      then Classical.choose h.exists else finishSet S)
  else finishSet S

/-- The finish rule for `n = 5`, as `stdFinish` with `finishSet5`. -/
def fiveFinish : FinishRule := fun S x =>
  if h : ∃! y, ∃ g, IsFinishCorr S g (finishSet5 S) ∧ g x = y then Classical.choose h.exists
  else x

/-- The clockwise successor `w` and predecessor `u` in `S` of the antipode `a` of `y`: both reach
`a`, they are consecutive and neither is `y` (else `S` is a Half-disk). -/
theorem far_pair_core {S : Finset P} (hS : IsValid S) (hon : ∀ x ∈ S, OnSEC S x)
    (hna : ∀ x ∈ S, ∀ y ∈ S, ¬ Antipodal S x y) {y a : P} (hy : y ∈ S)
    (hac' : a - center S = -(y - center S)) :
    ∃ u ∈ S, ∃ w ∈ S, u ≠ y ∧ w ≠ y ∧ u ≠ w ∧ cwNext S u = w ∧
      Reachable S u a ∧ Reachable S w a := by
  have hr := ft_radius_pos hS
  have hC := hS.2.1
  have hH := hS.2.2.1
  have hpi := Real.pi_pos
  have hyc : y ≠ center S := fc_sec_ne hr (hon y hy)
  have hac : a ≠ center S := by
    intro h
    rw [h, sub_self, eq_comm, neg_eq_zero, sub_eq_zero] at hac'
    exact hyc hac'
  have hnorm : ∀ z ∈ S, ‖z - center S‖ = ‖a - center S‖ := by
    intro z hz
    rw [hac', norm_neg, ← dist_eq_norm, ← dist_eq_norm]
    exact (hon z hz).trans (hon y hy).symm
  have haS : a ∉ S := by
    intro haS
    exact hna y hy a haS ⟨hon y hy, hon a haS, by rw [hac', neg_neg]⟩
  have hpiy : cw (center S) a y = Real.pi := by
    have h := mht_cw_pi hac
    rwa [show center S - (a - center S) = y by rw [hac']; abel] at h
  have hne : S.Nonempty := ⟨y, hy⟩
  obtain ⟨w, hw, hwmin⟩ := Finset.exists_min_image S (cw (center S) a) hne
  obtain ⟨u, hu, humax⟩ := Finset.exists_max_image S (cw (center S) a) hne
  have hinj : ∀ p ∈ S, ∀ q ∈ S, cw (center S) a p = cw (center S) a q → p = q :=
    fun p hp q hq h => fc_theta_inj hC hp hq h
  have hwpos : 0 < cw (center S) a w := by
    rcases (fc_cw_mem (center S) a w).1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply haS
      have : a = w := mlg_eq_of_cw (p := a) (hnorm w hw).symm (by rw [fc_cw_self]; exact h)
      rw [this]
      exact hw
  have hwlt : ∀ e ∈ S, e ≠ w → cw (center S) a w < cw (center S) a e :=
    fun e he hew => lt_of_le_of_ne (hwmin e he) (fun h => hew (hinj w hw e he h).symm)
  have hult : ∀ e ∈ S, e ≠ u → cw (center S) a e < cw (center S) a u :=
    fun e he heu => lt_of_le_of_ne (humax e he) (fun h => heu (hinj e he u hu h))
  obtain ⟨e0, he0, he0w⟩ := Finset.exists_mem_ne (show 1 < S.card by have := hS.1; omega) w
  have huw : u ≠ w := by
    intro h
    have h1 := hwlt e0 he0 he0w
    have h2 := humax e0 he0
    rw [h] at h2
    linarith
  have hupos : 0 < cw (center S) a u := lt_of_lt_of_le hwpos (hwmin u hu)
  have hcwu : ∀ z ∈ S, z ≠ u →
      cw (center S) u z = cw (center S) a z - cw (center S) a u + 2 * Real.pi := by
    intro z hz hzu
    have h1 := hult z hz hzu
    have h2 := (fc_cw_mem (center S) a z).1
    have h3 := (fc_cw_mem (center S) a u).2
    rw [fc_cw_trans (center S) a u z,
      fc_tm_neg (d := cw (center S) a z - cw (center S) a u) (by linarith) (by linarith)]
  have hnext : cwNext S u = w := by
    refine fc_next_eq hC (Finset.mem_erase.2 ⟨huw.symm, hw⟩) (fun z hz => ?_)
    have hzS := Finset.mem_of_mem_erase hz
    have hzu := Finset.ne_of_mem_erase hz
    rw [hcwu w hw huw.symm, hcwu z hzS hzu]
    linarith [hwmin z hzS]
  have hreach_u : Reachable S u a := by
    unfold Reachable SameSector
    left
    intro e he
    have heS := Finset.mem_of_mem_erase he
    have heu := Finset.ne_of_mem_erase he
    have h3 := (fc_cw_mem (center S) a u).2
    rw [hcwu e heS heu, fc_cw_trans (center S) a u a, fc_cw_self,
      fc_tm_neg (d := 0 - cw (center S) a u) (by linarith) (by linarith)]
    linarith [hwmin e heS]
  have hreach_w : Reachable S w a := by
    unfold Reachable SameSector
    right
    intro e he
    exact hwlt e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)
  have hwy : w ≠ y := by
    intro hwy
    apply hH
    refine ⟨-(a - center S), neg_ne_zero.2 (sub_ne_zero.2 hac), fun z hz => ?_⟩
    have hzc : z ≠ center S := fc_sec_ne hr (hon z hz)
    have hs := ft_sin_cw hac hzc
    have hge : Real.pi ≤ cw (center S) a z := by rw [← hpiy, ← hwy]; exact hwmin z hz
    have hlt := (fc_cw_mem (center S) a z).2
    have hsin : Real.sin (cw (center S) a z) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := cw (center S) a z - Real.pi)
        (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
    have hneg : cross (-(a - center S)) (z - center S) = -cross (a - center S) (z - center S) := by
      simp only [cross, PiLp.neg_apply]; ring
    rw [hneg, ← hs]
    exact mul_nonpos_iff.2 (Or.inr ⟨hsin, mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩)
  have huy : u ≠ y := by
    intro huy
    apply hH
    refine ⟨a - center S, sub_ne_zero.2 hac, fun z hz => ?_⟩
    have hzc : z ≠ center S := fc_sec_ne hr (hon z hz)
    have hs := ft_sin_cw hac hzc
    have hle : cw (center S) a z ≤ Real.pi := by rw [← hpiy, ← huy]; exact humax z hz
    have h0 := (fc_cw_mem (center S) a z).1
    have hsin : 0 ≤ Real.sin (cw (center S) a z) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hle
    have hm := mul_nonneg hsin (mul_nonneg (norm_nonneg
      (⟨(a - center S).ofLp 0, (a - center S).ofLp 1⟩ : ℂ)) (norm_nonneg
      (⟨(z - center S).ofLp 0, (z - center S).ofLp 1⟩ : ℂ)))
    rw [hs] at hm
    linarith
  exact ⟨u, hu, w, hw, huy, hwy, huw, hnext, hreach_u, hreach_w⟩

/-- Lemma 5.4.2: a Uni-aperiodic set of five points on `SEC` without antipodal pairs has a
movable point that can reach the antipode of another point. -/
theorem five_antipodal_reach {S : Finset P} (hcard : S.card = 5) (hS : IsValid S)
    (hU : IsUniAperiodic S) (hon : ∀ x ∈ S, OnSEC S x)
    (hna : ∀ x ∈ S, ∀ y ∈ S, ¬ Antipodal S x y) :
    ∃ x ∈ S, IsMovable S {x} ∧ ∃ y ∈ S, y ≠ x ∧ Reachable S x (antipode S y) := by
  have hcl : ∀ x ∈ S, analogyClass S x = {x} := fun x hx => lcl_uni_class hS hU hx
  have hC := hS.2.1
  have hpair : ∀ y ∈ S, ∃ u ∈ S, ∃ w ∈ S, u ≠ y ∧ w ≠ y ∧ u ≠ w ∧ cwNext S u = w ∧
      Reachable S u (antipode S y) ∧ Reachable S w (antipode S y) :=
    fun y hy => far_pair_core hS hon hna hy (by unfold antipode; abel)
  obtain ⟨y0, hy0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨u, hu, w, hw, huy, hwy, huw, hnext, hru, hrw⟩ := hpair y0 hy0
  by_cases hmu : IsMovable S {u}
  · exact ⟨u, hu, hmu, y0, hy0, huy.symm, hru⟩
  by_cases hmw : IsMovable S {w}
  · exact ⟨w, hw, hmw, y0, hy0, hwy.symm, hrw⟩
  obtain ⟨u1, hu1, w1, hw1, hu1w, hw1w, -, hnext1, hru1, hrw1⟩ := hpair w hw
  by_cases hmu1 : IsMovable S {u1}
  · exact ⟨u1, hu1, hmu1, w, hw, hu1w.symm, hru1⟩
  by_cases hmw1 : IsMovable S {w1}
  · exact ⟨w1, hw1, hmw1, w, hw, hw1w.symm, hrw1⟩
  exfalso
  have hu1u : u1 ≠ u := by
    intro h
    rw [h] at hnext1
    exact hw1w (hnext1.symm.trans hnext)
  have c2 := lcl_nonmovable_singletons_consecutive hS hon hw hu1 (hcl w hw) (hcl u1 hu1) hmw hmu1
    hu1w.symm
  have c3 := lcl_nonmovable_singletons_consecutive hS hon hu hu1 (hcl u hu) (hcl u1 hu1) hmu hmu1
    hu1u.symm
  have h3 : cwNext S u1 = u := c3.2.resolve_left (by rw [hnext]; exact fun h => hu1w h.symm)
  have h2 : cwNext S w = u1 := c2.2.resolve_right (by rw [h3]; exact fun h => huw h)
  have hcyc : cwSeq S u 3 = u := by
    show cwNext S (cwNext S (cwNext S u)) = u
    rw [hnext, h2, h3]
  have hrank := fc_seq_rank hC hu 3 (by omega)
  rw [hcyc, fc_cw_self] at hrank
  have hemp : (S.filter fun z => cw (center S) u z < 0) = ∅ :=
    Finset.filter_eq_empty_iff.2 (fun z _ => not_lt.2 (fc_cw_mem _ _ _).1)
  rw [hemp] at hrank
  simp at hrank

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
