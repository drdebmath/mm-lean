module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInv
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfHandoff

@[expose] public section

/-!
# UCF ASYNC (#1272): continue the Half-disk run after first SED/3 entry

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.4–5.3.6, pp. 59–63, continuation | `halfDisk_transfer_continue` | PROVED |

Proof notes. The event induction of `centralHalf_prefix`, started from the supplied invariant
`CentralHalfInv r path start start` instead of `CentralHalfStart` (so the start may be unfrozen).
By induction on the time after `start`, either the invariant holds (`centralHalf_inv_step` while
the configuration stays Half-disk), or the first non-Half-disk state `u ≤ t` is a certified exit
(`centralHalf_inv_exit`). In the first case the Look at `t` is safe (`centralHalf_inv_safe`); in
the second, `centralHalf_handoff` from `u` gives safety at `t` or an entry at or before `t`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem halfDisk_transfer_continue {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (laws : CentralHalfPathLaws r W Fs Cr path) (start t : ℕ)
    (hst : start ≤ t)
    (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hstate : CentralHalfInv r path start start) :
    centralHalfSafe r path t ∨ ∃ u ≤ t, centralHalfEntry r path u := by
  have key : ∀ m, start + m ≤ t →
      CentralHalfInv r path start (start + m) ∨
        ∃ u ≤ start + m, CentralHalfExit r path u := by
    intro m
    induction m with
    | zero => intro _; exact Or.inl hstate
    | succ m ih =>
      intro h
      rcases ih (by omega) with hi | ⟨u, hu, hex⟩
      · have hD' : ∀ u, start + m ≤ u → u ≤ start + m + 1 → ∀ i j, i ≠ j →
            Disjoint (path u i) (path u j) := fun u _ h2 => hD u (by omega)
        by_cases hh : IsHalfDisk (cfgAt r (start + m + 1))
        · exact Or.inl (centralHalf_inv_step hn r path laws start _ hD' hi hh)
        · exact Or.inr ⟨start + m + 1, le_rfl,
            centralHalf_inv_exit hn r path laws start _ hD' hi hh⟩
      · exact Or.inr ⟨u, by omega, hex⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst
  rcases key m le_rfl with hi | ⟨u, hu, hex⟩
  · exact Or.inl (centralHalf_inv_safe hn r path laws start _ (hD _ le_rfl) hi)
  · exact centralHalf_handoff hn r path laws u (start + m) hu
      (fun s hs => hD s hs) hex

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
