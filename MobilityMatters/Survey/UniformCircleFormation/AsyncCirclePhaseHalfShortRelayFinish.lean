module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CexStoppointSelf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortRelayGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortLineDest

@[expose] public section

/-!
# Freeze the two-robot short ray after arrival

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_relay_finish` | PROVED |

Proof. Once the short mover `i` stands on the negative endpoint `c - (R/3) v`, its pending end is
that endpoint, so every robot except the positive mover `j` has its pending end on its position.
While this holds and `j` has a pending end off its position (`hsrf_step`): `j` is not waiting
(`hsrf_idle_pend`), so `pc_other` keeps its pending end and moves it along its pending segment,
which stays inside the positive radial segment (`Wbtw` transitivity). Any other robot either is
moved along its trivial pending segment (`pc_other`), or performs a *Look* while waiting; then the
configuration is the `HalfShortLine` with two robots on the negative ray
(`halfShort_relay_on_line`), the robot is not the closest robot of the long ray, so
`halfShort_line_dest` commands it to stay, and the non-rigid stop towards its own position is its
position. So `HalfShortRelayAt` is kept. By fairness `j` completes a *Move* at some `c ≥ s`; at
the first time the pending end of `j` equals its position, or at `c + 1` (`pc_complete`), every
pending end equals the position, so the swarm is frozen (`pc_frozen_iff`), and
`halfShort_relay_on_line` gives the line with two robots on the negative ray.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Helpers -/

/-- A non-rigid stop from a position towards itself ends at that position: the segment from `p` to `p` is the singleton `{p}`, so `stopPoint p p τ δ = p`. -/
theorem hsrf_stop_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  exact MobilityMatters.Survey.UniformCircleFormation.Shared.stopPoint_self_shared p τ δ

/-- A waiting robot's pending end is its position (as `hsdep_idle_pend`). -/
theorem hsrf_idle_pend {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (s : ℕ) (i : Fin n)
    (h : (r.state s).phase i = .idle) : pcPend r s i = r.posAt s i := by
  unfold pcPend pcPendS
  rw [h]
  rfl

/-- One event after the short mover has arrived, while the positive mover still has a pending end
off its position. -/
theorem hsrf_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ k, Function.Injective (r.posAt k))
    {t : ℕ} {x : Fin n → P} {v : P} {i j : Fin n} {c : P} {R a side : ℝ}
    (hG : HalfShortRelayGeometry x v i j c R a)
    (hAt : HalfShortRelayAt r t x v i j c R a side)
    (hon : r.posAt t i = c - (R / 3) • v)
    (hj : pcPend r t j ≠ r.posAt t j) :
    HalfShortRelayAt r (t + 1) x v i j c R a side ∧ r.posAt (t + 1) i = c - (R / 3) • v ∧
      pcPend r (t + 1) j = pcPend r t j := by
  have hline := halfShort_relay_on_line r hG hAt hon
  have hcard : 5 ≤ (cfgAt r t).card := by
    unfold cfgAt
    rw [Finset.card_image_of_injective _ (hI t), Finset.card_univ, Fintype.card_fin]
    exact hn
  have hjidle : (r.state t).phase j ≠ .idle := fun h => hj (hsrf_idle_pend r t j h)
  have stay : ∀ k, k ≠ j → pcPend r t k = r.posAt t k →
      r.posAt (t + 1) k = r.posAt t k ∧ pcPend r (t + 1) k = r.posAt t k := by
    intro k hkj hk
    by_cases hl : r.ev t = .look k ∧ (r.state t).phase k = .idle
    · obtain ⟨hp, -, D, hD, τ, hτ⟩ := pc_look hT r t k hl.2 hl.1
      rw [halfShort_line_dest hcard hline.1 W Fs Cr (hsr_mem_cfg.2 ⟨k, rfl⟩),
        ite_eq_right (hline.2 k hkj), Set.mem_singleton_iff] at hD
      refine ⟨hp, ?_⟩
      rw [hτ, hD, hsrf_stop_self]
    · obtain ⟨h1, h2⟩ := pc_other r t k hl
      rw [hk, segment_same, Set.mem_singleton_iff] at h2
      exact ⟨h2, h1.trans hk⟩
  have hi := stay i hG.movers_ne ((hAt.short_done hon).trans hon.symm)
  obtain ⟨hjp, hjs⟩ := pc_other r t j (fun h => hjidle h.2)
  have w1 := mem_segment_iff_wbtw.1 hAt.positive_pos
  have w2 := mem_segment_iff_wbtw.1 hAt.positive_pending
  have w3 := mem_segment_iff_wbtw.1 hjs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hi.1.trans hon, hjp⟩
  · rw [hi.1]
    exact hAt.short_pos
  · rw [hi.2]
    exact hAt.short_pos
  · intro _
    rw [hi.2, hon]
  · exact (w1.trans_right (w2.trans_left w3)).mem_segment
  · rw [hjp]
    exact (w2.trans_left_right w3).mem_segment
  · intro k hki hkj
    obtain ⟨hx, hp⟩ := hAt.fixed k hki hkj
    obtain ⟨h1, h2⟩ := stay k hkj hp
    exact ⟨h1.trans hx, by rw [h2, h1]⟩

/-- Every pending end on its position, and the relay geometry: frozen on the line. -/
theorem hsrf_good {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target))
    {u : ℕ} {x : Fin n → P} {v : P} {i j : Fin n} {c : P} {R a side : ℝ}
    (hG : HalfShortRelayGeometry x v i j c R a)
    (hAt : HalfShortRelayAt r u x v i j c R a side)
    (hon : r.posAt u i = c - (R / 3) • v)
    (hj : pcPend r u j = r.posAt u j) :
    FrozenAt r u ∧ HalfShortLine (cfgAt r u) v 2 := by
  refine ⟨(pc_frozen_iff r u).2 fun k => ?_, (halfShort_relay_on_line r hG hAt hon).1⟩
  by_cases hki : k = i
  · subst hki
    rw [hAt.short_done hon, hon]
  by_cases hkj : k = j
  · subst hkj
    exact hj
  exact (hAt.fixed k hki hkj).2

/-! ## Main statement -/

/-- Flocchini2017Uniform, Lemma 5.3.6: if `n ≥ 5`, the run is injective and fair, `HalfShortRelayAt` holds at `s` and the short mover `i` already stands on `c - (R/3) • v`, then at some `u ≥ s` the swarm is frozen (`FrozenAt r u`) and the configuration is a `HalfShortLine` with two robots on the negative ray. Proved by induction with `hsrf_step` until the positive mover `j` completes a *Move*, then `hsrf_good`. -/
theorem halfShort_relay_finish {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ k, Function.Injective (r.posAt k)) (hF : r.Fair)
    {s : ℕ} {x : Fin n → P} {v : P} {i j : Fin n} {c : P} {R a side : ℝ}
    (hG : HalfShortRelayGeometry x v i j c R a)
    (hAt : HalfShortRelayAt r s x v i j c R a side)
    (hon : r.posAt s i = c - (R / 3) • v) :
    ∃ u, s ≤ u ∧ FrozenAt r u ∧ HalfShortLine (cfgAt r u) v 2 := by
  have key : ∀ m, (∃ u, s ≤ u ∧ FrozenAt r u ∧ HalfShortLine (cfgAt r u) v 2) ∨
      (HalfShortRelayAt r (s + m) x v i j c R a side ∧
        r.posAt (s + m) i = c - (R / 3) • v) := by
    intro m
    induction m with
    | zero => exact Or.inr ⟨hAt, hon⟩
    | succ m ih =>
      rcases ih with h | ⟨hA, ho⟩
      · exact Or.inl h
      by_cases hj : pcPend r (s + m) j = r.posAt (s + m) j
      · exact Or.inl ⟨s + m, by omega, hsrf_good r hG hA ho hj⟩
      · obtain ⟨h1, h2, -⟩ := hsrf_step hn hT r hI hG hA ho hj
        exact Or.inr ⟨h1, h2⟩
  obtain ⟨c0, hc0, hcc⟩ := hF j s
  obtain ⟨hev, y, hy⟩ := hcc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc0
  rcases key d with h | ⟨hA, ho⟩
  · exact h
  by_cases hj : pcPend r (s + d) j = r.posAt (s + d) j
  · exact ⟨s + d, by omega, hsrf_good r hG hA ho hj⟩
  obtain ⟨h1, h2, h3⟩ := hsrf_step hn hT r hI hG hA ho hj
  obtain ⟨hc1, hc2, -⟩ := pc_complete r (s + d) j hev hy
  refine ⟨s + d + 1, by omega, hsrf_good r hG h1 h2 ?_⟩
  rw [h3, hc1, hc2]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
