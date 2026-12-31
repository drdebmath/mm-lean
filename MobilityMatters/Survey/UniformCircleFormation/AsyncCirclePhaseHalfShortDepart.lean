module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CexStoppointSelf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortLineDest

@[expose] public section

/-!
# Departure from the principal line

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_depart` | PROVED |
| Procedure Half-disk p. 36: only the closest robot of the long ray moves | `hsdep_unique`, `hsdep_step` | PROVED |

Proof. Let `u` be the first time after `t` at which some position differs from the positions at
`t`. Up to `u - 1` the configuration is that of `t`, so (`hsdep_step`) every *Look* of a robot
`j ≠ i` commands staying (`halfShort_line_dest`; `j` is not the closest robot of the long ray,
since two robots on one open ray at the same distance from the centre coincide and positions are
injective), and every other event keeps the end of the pending *Move* of each robot and moves it
along its pending segment (`pc_other`). Robot `i` is never waiting before `u`, since its pending
end differs from its position. Such a `u` exists: otherwise the invariant holds for ever, and the
arrival of `i` given by fairness puts `i` on its pending end `pcPend r t i`, which differs from its
position at `t`. At `u` only `i` has moved, along its pending segment, and its pending end is kept.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A *Move* from `p` towards `p` stops at `p` for every stop parameter `τ` and `δ`: `stopPoint p p τ δ = p`. The stop point lies in the segment `[p, p]`, which is the singleton `{p}`. -/
theorem hsdep_stop_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  exact MobilityMatters.Survey.UniformCircleFormation.Shared.stopPoint_self_shared p τ δ

/-- A robot that is idle at event `s` has its pending *Move* end equal to its current position: if `(r.state s).phase i = .idle` then `pcPend r s i = r.posAt s i`. -/
theorem hsdep_idle_pend {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) (i : Fin n)
    (h : (r.state s).phase i = .idle) : pcPend r s i = r.posAt s i := by
  unfold pcPend pcPendS
  rw [h]
  rfl

/-- Only robot `i` is the closest robot of the long ray. -/
theorem hsdep_unique {n : ℕ} {target : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n target)} {t : ℕ}
    (hI : Function.Injective (r.posAt t)) {v : P} {k : ℕ} {i : Fin n} {q : P}
    (hturn : HalfShortTurn r t v k i q) :
    ∀ j, j ≠ i → ¬ ClosestIn (cfgAt r t) (rayPts (cfgAt r t) v 1) (r.posAt t j) := by
  intro j hj hc
  have L := hturn.line
  have mem : ∀ z ∈ rayPts (cfgAt r t) v 1,
      ∃ a : ℝ, 0 < a ∧ z = center (cfgAt r t) + a • v := by
    intro z hz
    unfold rayPts at hz
    rw [Finset.mem_filter] at hz
    obtain ⟨a, ha⟩ := L.on_line z hz.1
    refine ⟨a, ?_, ha⟩
    have h3 := hz.2.2
    rw [ha, add_sub_cancel_left, hs_dot_smul_right, hs_dot_self, L.unit_axis] at h3
    norm_num at h3
    exact h3
  obtain ⟨a, ha, hxa⟩ := mem _ hc.1
  obtain ⟨b, hb, hyb⟩ := mem _ hturn.closest.1
  have e1 : dist (r.posAt t j) (center (cfgAt r t)) = a := by
    rw [hxa, hs_dist_line _ _ _ L.unit_axis, abs_of_pos ha]
  have e2 : dist (r.posAt t i) (center (cfgAt r t)) = b := by
    rw [hyb, hs_dist_line _ _ _ L.unit_axis, abs_of_pos hb]
  have h1 := hc.2 _ hturn.closest.1
  have h2 := hturn.closest.2 _ hc.1
  rw [e1, e2] at h1 h2
  have hab : a = b := le_antisymm h1 h2
  apply hj
  apply hI
  rw [hxa, hyb, hab]

/-- One event while the configuration is that of `t` and the pending ends are those of `t`. -/
theorem hsdep_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t))
    {t : ℕ} {v : P} {k : ℕ} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v k i q)
    (s : ℕ) (hpos : r.posAt s = r.posAt t) (hpend : ∀ j, pcPend r s j = pcPend r t j) :
    (∀ j, j ≠ i → r.posAt (s + 1) j = r.posAt t j ∧ pcPend r (s + 1) j = pcPend r t j) ∧
      r.posAt (s + 1) i ∈ segment ℝ (r.posAt t i) (pcPend r t i) ∧
      pcPend r (s + 1) i = pcPend r t i := by
  have hcard : 5 ≤ (cfgAt r t).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hI t), Finset.card_univ, Fintype.card_fin]
    exact hn
  have hnc := hsdep_unique (hI t) hturn
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases hl : r.ev s = .look j ∧ (r.state s).phase j = .idle
    · obtain ⟨hp, -, D, hD, τ, hτ⟩ := pc_look hT r s j hl.2 hl.1
      have hcfg : cfgAt r s = cfgAt r t := by unfold cfgAt; rw [hpos]
      have hx : r.posAt t j ∈ cfgAt r t := by
        unfold cfgAt
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      rw [hcfg, hpos, halfShort_line_dest hcard hturn.line W Fs Cr hx, ite_eq_right (hnc j hj),
        Set.mem_singleton_iff] at hD
      refine ⟨hp.trans (congrFun hpos j), ?_⟩
      rw [hτ, hD, congrFun hpos j, hsdep_stop_self, hturn.others_frozen j hj]
    · obtain ⟨h1, h2⟩ := pc_other r s j hl
      rw [hpend j, hturn.others_frozen j hj, congrFun hpos j, segment_same,
        Set.mem_singleton_iff] at h2
      exact ⟨h2, h1.trans (hpend j)⟩
  · have hni : (r.state s).phase i ≠ .idle := by
      intro h
      have h0 := hsdep_idle_pend r s i h
      rw [hpend i, congrFun hpos i] at h0
      exact hturn.pending_ne h0
    obtain ⟨h1, h2⟩ := pc_other r s i (fun h => hni h.2)
    rw [hpend i, congrFun hpos i] at h2
    exact ⟨h2, h1.trans (hpend i)⟩

/-- Lemma 5.3.6 (Flocchini2017Uniform, pp. 61–62): departure from the principal line. Assume `5 ≤ n`, a generic specification `hT`, an asynchronous event run `r` with injective positions at every time and fairness `hF`, and a half-short turn `hturn` of robot `i` at time `t`. Then there is a time `u > t` such that: the positions are those of `t` at every `s` with `t ≤ s < u`; at `u` every robot `j ≠ i` is at its position of `t` with its pending end equal to its position; robot `i` has moved to a point of the segment from its position at `t` to its pending end at `t`, different from its position at `t`; and its pending end is unchanged. -/
theorem halfShort_depart {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair)
    {t : ℕ} {v : P} {k : ℕ} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v k i q) :
    ∃ u, t < u ∧
      (∀ s, t ≤ s → s < u → r.posAt s = r.posAt t) ∧
      (∀ j, j ≠ i → r.posAt u j = r.posAt t j ∧ pcPend r u j = r.posAt u j) ∧
      r.posAt u i ∈ segment ℝ (r.posAt t i) (pcPend r t i) ∧
      r.posAt u i ≠ r.posAt t i ∧ pcPend r u i = pcPend r t i := by
  classical
  have hstep := hsdep_step hn hT r hI hturn
  have inv : ∀ N, (∀ s, t < s → s ≤ N → r.posAt s = r.posAt t) →
      ∀ m, t + m ≤ N → ∀ j, pcPend r (t + m) j = pcPend r t j := by
    intro N hN m
    induction m with
    | zero => intro _ j; rfl
    | succ m ih =>
      intro hm j
      have hp : r.posAt (t + m) = r.posAt t := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, Nat.add_zero]
        · exact hN _ (by omega) (by omega)
      obtain ⟨ho, -, hi⟩ := hstep (t + m) hp (ih (by omega))
      rw [show t + (m + 1) = t + m + 1 by omega]
      by_cases hj : j = i
      · rw [hj]; exact hi
      · exact (ho j hj).2
  have hex : ∃ s, t < s ∧ r.posAt s ≠ r.posAt t := by
    by_contra hne
    push Not at hne
    obtain ⟨c, hc, hev, y, hy⟩ := hF i t
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    have hpc := inv (t + d) (fun s h1 _ => hne s h1) d le_rfl i
    obtain ⟨h1, h2, -⟩ := pc_complete r (t + d) i hev hy
    have h3 := congrFun (hne (t + d + 1) (by omega)) i
    rw [h1, ← h2, hpc] at h3
    exact hturn.pending_ne h3
  obtain ⟨u, hu, hmin⟩ : ∃ u, (t < u ∧ r.posAt u ≠ r.posAt t) ∧
      ∀ s, t < s → s < u → r.posAt s = r.posAt t :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s h1 h2 => by
      by_contra h
      exact Nat.find_min hex h2 ⟨h1, h⟩⟩
  obtain ⟨d, rfl⟩ : ∃ d, u = t + d + 1 := ⟨u - t - 1, by omega⟩
  have hp0 : r.posAt (t + d) = r.posAt t := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.add_zero]
    · exact hmin _ (by omega) (by omega)
  have hpd := inv (t + d) (fun s h1 h2 => hmin s h1 (by omega)) d le_rfl
  obtain ⟨ho, hseg, hpi⟩ := hstep (t + d) hp0 hpd
  refine ⟨t + d + 1, by omega, ?_, fun j hj => ⟨(ho j hj).1, ?_⟩, hseg, ?_, hpi⟩
  · intro s h1 h2
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
    · exact hmin s h h2
  · rw [(ho j hj).2, (ho j hj).1]
    exact hturn.others_frozen j hj
  · intro h
    apply hu.2
    funext j
    by_cases hj : j = i
    · rw [hj]; exact h
    · exact (ho j hj).1

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
