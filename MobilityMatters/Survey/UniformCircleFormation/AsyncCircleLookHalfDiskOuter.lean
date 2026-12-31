module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterPreRegular
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterStep
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuterContinue

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk phase with no robot in `SED/3`

Subtask of `halfDisk_look_or_entry` (AsyncCircleLookHalfDisk, hub task #987). The hypotheses
`pos_mem` … `looked` are the fields of `LookPathLaws`. Before a robot reaches `SED/3`,
the Half-disk transfer state describes the pending radial and off-line transfers. The first
entry may occur during an off-line transfer, with its remaining path still pending.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6 (Half-disk), pp. 61–63 | `halfDisk_outer_look_or_entry` | PROVED (from #1327-#1330) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Lemma 5.3.6 from a frozen Half-disk start with no robot in `SED/3`. -/
theorem halfDisk_outer_look_or_entry {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P)
    (pos_mem : ∀ u i, r.posAt u i ∈ path u i)
    (idle : ∀ u i, (r.state u).phase i = .idle → path u i = {r.posAt u i})
    (frozen : ∀ u, FrozenAt r u ↔ ∀ i, path u i = {r.posAt u i})
    (shrink : ∀ u i, ¬ (r.ev u = .look i ∧ (r.state u).phase i = .idle) →
      path (u + 1) i ⊆ path u i)
    (fresh : ∀ u i, (r.state u).phase i = .idle → r.ev u = .look i →
      r.posAt (u + 1) i = r.posAt u i ∧
        ∃ d ∈ genDest W Fs Cr (cfgAt r u) (r.posAt u i),
          path (u + 1) i ⊆ segment ℝ (r.posAt u i) d)
    (moving : ∀ u i d, (r.state u).phase i = .moving d → path u i = segment ℝ (r.posAt u i) d)
    (looked : ∀ u i a cf, (r.state u).phase i = .looked a cf →
      path u i = segment ℝ (r.posAt u i)
        ((PlaneAlgo.system axes_async (localAlgo n tg)).move a cf i
          ((PlaneAlgo.algorithm axes_async (localAlgo n tg)).compute ((r.state u).conf i).2
            ((PlaneAlgo.system axes_async (localAlgo n tg)).look a cf i)).2.2))
    (u0 t : ℕ) (hu : u0 ≤ t) (hF : FrozenAt r u0)
    (hreg : ¬ IsRegular (cfgAt r u0)) (hpre : ¬ IsPreRegular (cfgAt r u0))
    (hcen : ¬ IsCentral (cfgAt r u0)) (hhalf : IsHalfDisk (cfgAt r u0))
    (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hout : ∀ k, ¬ InSED3 (cfgAt r u0) (r.posAt u0 k)) :
    (∀ i, (r.state t).phase i = .idle → r.ev t = .look i →
        ∀ j, j ≠ i → Disjoint (path (t + 1) i) (path t j)) ∨
      ∃ u ≤ t,
        (¬ IsRegular (cfgAt r u) ∧ ¬ IsPreRegular (cfgAt r u) ∧ ¬ IsCentral (cfgAt r u) ∧
          ¬ IsHalfDisk (cfgAt r u) ∧ ¬ IsCoRadial (cfgAt r u) ∧
          (∀ i, path u i = {r.posAt u i} ∨
            InInt3 (cfgAt r u) (r.posAt u i) ∧ path u i ⊆ {x | InSED3 (cfgAt r u) x}) ∧
          ∀ i j, i ≠ j → ∀ x ∈ path u i, ∀ y ∈ path u j,
            ¬ SameRay ℝ (x - center (cfgAt r u)) (y - center (cfgAt r u))) ∨
        (FrozenAt r u ∧ (IsRegular (cfgAt r u) ∨ IsPreRegular (cfgAt r u))) := by
  classical
  have _ : ¬ IsRegular (cfgAt r u0) ∧ ¬ IsPreRegular (cfgAt r u0) := ⟨hreg, hpre⟩
  change centralHalfSafe r path t ∨ ∃ u ≤ t, centralHalfEntry r path u
  let laws : CentralHalfPathLaws r W Fs Cr path :=
    ⟨pos_mem, idle, frozen, shrink, fresh, moving, looked⟩
  have hinj (s : ℕ) (hs : s ≤ t) : Function.Injective (r.posAt s) := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hD s hs i j hne) (pos_mem s i) (hij ▸ pos_mem s j)
  have hmem (s : ℕ) (z : P) : z ∈ cfgAt r s ↔ ∃ i, r.posAt s i = z := by
    simp [cfgAt]
  have hinit : HalfDiskTransferState r path u0 := by
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have hi := (hmem u0 _).2 ⟨i, rfl⟩
    have hj := (hmem u0 _).2 ⟨j, rfl⟩
    have hρ : 0 < radius (cfgAt r u0) :=
      radius_pos hi hj (fun h => hij (hinj u0 hu h))
    obtain ⟨e₁, he₁, e₂, he₂, hab⟩ := chg_halfDisk_antipodal ⟨_, hi⟩ hρ hhalf
    obtain ⟨a, rfl⟩ := (hmem u0 e₁).1 he₁
    obtain ⟨b, rfl⟩ := (hmem u0 e₂).1 he₂
    have hsing := (frozen u0).1 hF
    exact ⟨hhalf, hcen, hρ, a, b, hab, hsing a, hsing b, fun k => Or.inl (hsing k)⟩
  have hexclude (s : ℕ) (hs : s ≤ t) (hstate : HalfDiskTransferState r path s) :
      ¬ IsPreRegular (cfgAt r s) := by
    have hcard : (cfgAt r s).card = n := by
      unfold cfgAt
      rw [Finset.card_image_of_injective _ (hinj s hs), Finset.card_univ, Fintype.card_fin]
    exact halfDisk_outer_not_preRegular (by simpa only [hcard] using hn) hstate.1
  have advance : ∀ m, u0 + m ≤ t →
      (HalfDiskTransferState r path (u0 + m) ∧
        ∀ k, ¬ InSED3 (cfgAt r (u0 + m)) (r.posAt (u0 + m) k)) ∨
      (centralHalfSafe r path t ∨ ∃ u ≤ t, centralHalfEntry r path u) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Or.inl (by simpa only [Nat.add_zero] using And.intro hinit hout)
    | succ m ih =>
      intro hNext
      have hNow : u0 + m ≤ t := by omega
      rcases ih hNow with ⟨hstate, hOutside⟩ | hDone
      · have hstateNext := halfDisk_transfer_step hn r path laws (u0 + m)
          (hD _ hNow) (hD _ hNext) hstate hOutside (hexclude _ hNow hstate)
        by_cases hInside : ∃ k, InSED3 (cfgAt r (u0 + m + 1)) (r.posAt (u0 + m + 1) k)
        · have hInner := halfDisk_transfer_to_inner_inv r path (u0 + m + 1)
            (pos_mem _) (hD _ hNext) hstateNext hInside
          exact Or.inr (halfDisk_transfer_continue hn r path laws _ t hNext hD hInner)
        · exact Or.inl ⟨hstateNext, fun k hk => hInside ⟨k, hk⟩⟩
      · exact Or.inr hDone
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu
  rcases advance m le_rfl with ⟨hstate, hOutside⟩ | hDone
  · exact Or.inl (halfDisk_transfer_look_safe hn r path laws _ (hD _ le_rfl) hstate hOutside
      (hexclude _ le_rfl hstate))
  · exact hDone

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
