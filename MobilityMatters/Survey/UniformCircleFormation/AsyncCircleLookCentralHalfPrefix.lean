module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInv

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk prefix and first exit

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.4–5.3.6, pp. 59–63 | `centralHalf_prefix` | PROVED from the invariant contracts of `AsyncCircleLookCentralHalfInv` (#1080) |

Proof notes. By induction on the time after `start`, either the invariant `CentralHalfInv` holds
and every state so far is Half-disk (`centralHalf_inv_start`, `centralHalf_inv_step`), or the
first non-Half-disk state has been certified (`centralHalf_inv_exit`). In the first case the Look
at `t` is safe (`centralHalf_inv_safe`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Follow Half-disk procedures up to the first exit, or prove safety of the final Look. -/
theorem centralHalf_prefix {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path)
    (start t : ℕ) (hst : start ≤ t)
    (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hstart : CentralHalfStart r path start) :
    centralHalfSafe r path t ∨
      ∃ u ≤ t, start < u ∧ (∀ s, start ≤ s → s < u → IsHalfDisk (cfgAt r s)) ∧
        CentralHalfExit r path u := by
  have key : ∀ m, start + m ≤ t →
      (CentralHalfInv r path start (start + m) ∧
        ∀ s, start ≤ s → s ≤ start + m → IsHalfDisk (cfgAt r s)) ∨
      ∃ u ≤ start + m, start < u ∧ (∀ s, start ≤ s → s < u → IsHalfDisk (cfgAt r s)) ∧
        CentralHalfExit r path u := by
    intro m
    induction m with
    | zero =>
      intro h
      have hi := centralHalf_inv_start hn r path laws start (hD start (by omega)) hstart
      refine Or.inl ⟨hi, fun s h1 h2 => ?_⟩
      have hs : s = start := by omega
      subst hs
      exact hi.2.1
    | succ m ih =>
      intro h
      rcases ih (by omega) with ⟨hi, hpre⟩ | ⟨u, hu, hsu, hpre, hex⟩
      · have hD' : ∀ u, start + m ≤ u → u ≤ start + m + 1 → ∀ i j, i ≠ j →
            Disjoint (path u i) (path u j) := fun u _ h2 => hD u (by omega)
        by_cases hh : IsHalfDisk (cfgAt r (start + m + 1))
        · refine Or.inl ⟨centralHalf_inv_step hn r path laws start _ hD' hi hh, fun s h1 h2 => ?_⟩
          rcases Nat.lt_or_ge s (start + m + 1) with h3 | h3
          · exact hpre s h1 (by omega)
          · have : s = start + m + 1 := by omega
            rw [this]; exact hh
        · exact Or.inr ⟨start + m + 1, le_rfl, by omega, fun s h1 h2 => hpre s h1 (by omega),
            centralHalf_inv_exit hn r path laws start _ hD' hi hh⟩
      · exact Or.inr ⟨u, by omega, hsu, hpre, hex⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst
  rcases key m le_rfl with ⟨hi, -⟩ | h
  · exact Or.inl (centralHalf_inv_safe hn r path laws start _ (hD _ le_rfl) hi)
  · exact Or.inr h

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
