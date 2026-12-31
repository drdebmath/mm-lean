module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialStill
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeave

@[expose] public section

/-!
# Half-disk exit into a Co-radial configuration with non-frozen legs

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.5 pp. 59-61 and Lemma 5.3.6 p. 63 | `half_exit_coRadial_freezes` | PROVED (case split on the first non-Co-radial time; pieces #5143 `half_exit_coRadial_still`, #5144 `half_exit_coRadial_leave`) |
| Flocchini2017Uniform, Lemma 5.3.4 p. 60 (continuation from its invariant) | `hxc_rif_freezes` | PROVED (local copy of the tail of `radial_interior_freezes`, started from `rifInv`) |

If the swarm stays Co-radial forever after `t4`, piece #5143 gives a frozen, non-Central,
non-Half-disk Co-radial time and `co_radial_freezes` (Lemma 5.3.5 from a frozen start) concludes.
Otherwise, at the first non-Co-radial time `t1`, piece #5144 gives the invariant `rifInv` of
Lemma 5.3.4 and `hxc_rif_freezes` concludes.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The continuation of `radial_interior_freezes` (Lemma 5.3.4, p. 60), started from its
invariant `rifInv` at `t0` instead of from clean `EarlyRadial` legs (local copy of
`AsyncCirclePhaseRadial.lean`, the part after `hinit`). -/
theorem hxc_rif_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t0 : ℕ}
    (hinit0 : rifInv (center (cfgAt r t0)) (radius (cfgAt r t0)) (r.posAt t0) (r.posAt t0)
      (pcPend r t0)) :
    ∃ t, t0 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  obtain ⟨c, hc⟩ : ∃ c, center (cfgAt r t0) = c := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, radius (cfgAt r t0) = R := ⟨_, rfl⟩
  have hinit : rifInv c R (r.posAt t0) (r.posAt t0) (pcPend r t0) := by
    rw [← hc, ← hRd]; exact hinit0
  have hn0 : 0 < n := by omega
  have hne0 : (cfgAt r t0).Nonempty := ⟨_, rif_mem r t0 ⟨0, hn0⟩⟩
  have hR : 0 < R := by
    rw [← hRd]
    exact radius_pos (rif_mem r t0 ⟨0, hn0⟩) (rif_mem r t0 ⟨1, by omega⟩)
      (fun h => absurd (hI t0 h) (Fin.ne_of_val_ne (by norm_num)))
  have hexit : ∃ t, t0 ≤ t ∧ rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t) ∧
      ∀ k, R / 3 ≤ dist (r.posAt t k) c := by
    by_contra hno
    push Not at hno
    have H : ∀ t, t0 ≤ t → rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hinit
      | succ t ht ih => exact rif_step_geo ih (rif_run_step hn hT r hI hc hRd hR ih (hno t ht ih))
    choose T hTx using fun i =>
      rif_robot_exits hn hT r hI hF hc hRd hR H (fun t ht => hno t ht (H t ht)) i
    obtain ⟨k, hk⟩ := hno (t0 + ∑ i, T i) (by omega) (H _ (by omega))
    have hle : T k ≤ ∑ i, T i :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (T j)) (Finset.mem_univ k)
    have := hTx k (t0 + ∑ i, T i) (by omega)
    linarith
  obtain ⟨t, ht, hinv, hall⟩ := hexit
  refine ⟨t, ht, ?_, ?_⟩
  · rw [pc_frozen_iff]
    intro i
    by_cases hi : R / 3 ≤ dist (r.posAt t0 i) c
    · obtain ⟨h1, h2⟩ := hinv.2.1 i hi
      rw [h1, h2]
    · by_contra hne
      have := (hinv.2.2 i (lt_of_not_ge hi)).2.2 hne
      linarith [hall i]
  · obtain ⟨hcS, -⟩ := rif_inv_sed r hc hRd hne0 hR hinv
    have hcard : (cfgAt r t).card = n := rif_card r (hI t)
    obtain ⟨-, hh, hco⟩ :=
      rif_class (fun z hz => rif_cfg r t hz) (fun j => rif_mem r t j) hcS hinv.1
    right; right
    by_cases hv : IsValid (cfgAt r t)
    · left; exact hv
    · right; exact ⟨by omega, hco, hh, hv⟩

/-- Lemma 5.3.5 (pp. 59-61) from a non-frozen Co-radial Half-disk exit time `t4` (Lemma 5.3.6,
p. 63): pending legs may be refill legs, started lateral legs or ray-changing `EarlyRadial` legs.
The swarm later freezes in a Regular, Pre-regular, Valid or Invalid configuration. -/
theorem half_exit_coRadial_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t4 : ℕ}
    (hx : HalfExitAt r t4) (hco : IsCoRadial (cfgAt r t4)) :
    ∃ t, t4 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  classical
  by_cases hall : ∀ t, t4 ≤ t → IsCoRadial (cfgAt r t)
  · obtain ⟨T, hT4, hz, hc, hh⟩ := half_exit_coRadial_still hn hT r hI hF hx hall
    obtain ⟨t, hTt, hres⟩ := co_radial_freezes hn hR hC hT r hI hF hz hc hh (hall T hT4)
    exact ⟨t, hT4.trans hTt, hres⟩
  · have hex : ∃ t, t4 ≤ t ∧ ¬ IsCoRadial (cfgAt r t) := by
      push Not at hall; exact hall
    obtain ⟨h41, hnco⟩ := Nat.find_spec hex
    have hco1 : ∀ t, t4 ≤ t → t < Nat.find hex → IsCoRadial (cfgAt r t) := fun t h1 h2 =>
      Classical.byContradiction fun h => Nat.find_min hex h2 ⟨h1, h⟩
    obtain ⟨t, ht, hres⟩ :=
      hxc_rif_freezes hn hT r hI hF (half_exit_coRadial_leave hn hT r hI hx h41 hco1 hnco)
    exact ⟨t, h41.trans ht, hres⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
