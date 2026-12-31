module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLiveAux
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertLiveEpoch

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the run settles once every robot is placed (S7 dynamics)

Piece of hub task #3420 (`FinalRun.final_sight`, S7 in the run of #3401), [Bhagat2024Fat]
Lemma 3.16, §3.5-3.6 (pp. 92-93).  `settle`: after the pivots `a`, `b` are ready at
`t₀` (`Arranged.ArrangedReady`), from a time `t` at which every robot other than the pivots is
placed (`vertFam`), within `24` epochs there is a time `t'` at which both pivots show `pivot` or
`free` and every other robot shows `vertex`.  No robot is below `L_p` any more (`ArrangedAt`), so
with a fresh view no expansion starts (`pivotRule`, `freeRule`: `lowS = ∅`); a running expansion
(`expRule`, `vertexRule`, `cEmove`, `cPemove`, `cExpanded`, `expandedRule`) ends; a stale pivot
*Look* is used up within one epoch.  Tools: `Arranged.arranged_holds_of_ready`,
`Arranged.placed_mono`, `Arranged.ar_col_step`, `Arranged.ar_snap`, `Bridge.compute_gRule`.
`FinalRun` then places every robot on `S(t')` (last clause of `ArrangedAt`) and concludes.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.16, §3.5-3.6 (the run settles on `S(t*)`) | `settle` | PROVED (within 7 of the 24 epochs) |

Proof (hub task #3627).  Placed robots stay placed (`fs_vert`).  If no pivot shows an expansion colour
at `t`, no robot shows `expand moving` (`PhaseCertLiveAux.emove_exp_cert`), so `t' = t`.  Otherwise
`PhaseCertLiveEpoch.expansion_progress` gives, within 7 epochs, a time at which both pivots show
`pivot`, `prefree` or `free` and no robot shows a moving colour.  The state with every robot placed
and one pivot stuck at `expansion` is unreachable (`PhaseCertNoDead.no_dead_state`, used there).
The conclusion allows the colour `prefree` of the repaired program (#3721) for a waiting pivot.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.FinalSettle

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- Helper: a placed robot stays placed. -/
theorem fs_vert {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k) {t t' : ℕ}
    (htt : t ≤ t') (h : colAt r t l ∈ vertFam) : colAt r t' l ∈ vertFam := by
  induction t', htt using Nat.le_induction with
  | base => exact h
  | succ t' _ ih => exact ar_placed_step r d hadm t' l ih

/-- Helper: consecutive epochs end no earlier than they start. -/
theorem fs_le {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (C : Set (Fin k)) :
    ∀ m s T, r.EpochsOn C m s T → s ≤ T
  | 0, _, _, h => h
  | m + 1, _, _, ⟨u, h1, h2⟩ => h1.1.trans (fs_le r C m u _ h2)

/-- Helper: the first `m` of `m + n` consecutive epochs. -/
theorem fs_prefix {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (C : Set (Fin k)) (n : ℕ) :
    ∀ m s T, r.EpochsOn C (m + n) s T → ∃ v ≤ T, r.EpochsOn C m s v
  | 0, s, T, h => ⟨s, fs_le r C _ s T h, le_refl s⟩
  | m + 1, s, T, h => by
    rw [Nat.succ_add] at h
    obtain ⟨u, h1, h2⟩ := h
    obtain ⟨v, hv, h3⟩ := fs_prefix r C n m u T h2
    exact ⟨v, hv, u, h1, h3⟩

/-- Helper: a placed colour other than `expand moving` is `vertex`. -/
theorem fs_vertex : ∀ c : Col, c ∈ vertFam → c ≠ cEmove → c = cVertex := by
  unfold vertFam; decide

/-- **The run settles within 24 epochs once every robot is placed** ([Bhagat2024Fat]
Lemma 3.16): both pivots `pivot` or `free`, every other robot `vertex`. -/
theorem settle
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hall : ∀ l, l ≠ a → l ≠ b → colAt r t l ∈ vertFam) :
    ∀ T, r.EpochsOn d.crashedᶜ 24 t T → ∃ t', t ≤ t' ∧ t' ≤ T ∧
      (colAt r t' a = cPivot ∨ colAt r t' a = cPrefree ∨ colAt r t' a = cFree) ∧
      (colAt r t' b = cPivot ∨ colAt r t' b = cPrefree ∨ colAt r t' b = cFree) ∧
      ∀ l, l ≠ a → l ≠ b → colAt r t' l = cVertex := by
  intro T hT
  by_cases hx : colAt r t a ∈ ArrangedInv.expFam ∨ colAt r t b ∈ ArrangedInv.expFam
  · obtain ⟨v, hvT, hv⟩ := fs_prefix r d.crashedᶜ 17 7 t T hT
    obtain ⟨t', h1, h2, -, ⟨hq, hqa, hqb⟩, -, -⟩ :=
      PhaseCertLiveEpoch.expansion_progress k inst hk hinj hfat r d hadm a b t₀ hR.1 t ht hx
        t v le_rfl hv
    refine ⟨t', h1, h2.trans hvT, hqa, hqb, fun l hla hlb =>
      fs_vertex _ (fs_vert r d hadm l h1 (hall l hla hlb)) fun he => hq l ?_⟩
    rw [he]; decide
  · have hA := arranged_holds_of_ready k inst hk hinj hfat r d hadm a b hU t₀ hR t ht
    refine ⟨t, le_rfl, fs_le r _ _ _ _ hT,
      PhaseCertLiveAux.wait_of hA.2.1 fun h => hx (Or.inl h),
      PhaseCertLiveAux.wait_of hA.2.2.1 fun h => hx (Or.inr h),
      fun l hla hlb => fs_vertex _ (hall l hla hlb) fun he => hx ?_⟩
    exact PhaseCertLiveAux.emove_exp_cert k inst hk hinj hfat r d hadm a b hU t₀
      (ar_ready r a b t₀ hR) t ht l he

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.FinalSettle
