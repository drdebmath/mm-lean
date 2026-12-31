module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfPrefix
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfHandoff
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookHalfDiskOuter

@[expose] public section

/-!
# ASYNC uniform circle formation: Half-disk phase

Subtask of `early_look_or_entry` (AsyncCircleLookEarly). The hypotheses `pos_mem` … `looked`
are the fields of `LookPathLaws`; the conclusion is `LookPathsSafe r path t ∨
∃ u ≤ t, InnerDiskEntry r path u ∨ MatchingEntry r u` with those definitions unfolded
(they live in the parent file, which imports this one).

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6 (Half-disk), pp. 61–63 | `halfDisk_look_or_entry` | PROVED |
| engine support | `hd_start` | PROVED |

Proof notes. If some robot `c` stands in `SED/3` at the frozen start, every path is a singleton and
the start is a `CentralHalfStart` (left branch; antipodal anchors from `chg_halfDisk_antipodal`),
so the Half-disk prefix and hand-off of the Central chain (#1009: `centralHalf_prefix`,
`centralHalf_handoff`) give the conclusion. Otherwise no robot is in `SED/3` and subtask #1272
(`halfDisk_outer_look_or_entry`) applies.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A frozen Half-disk start with a robot `c` in `SED/3` is a `CentralHalfStart` (left branch). -/
theorem hd_start {n : ℕ} (hn : 5 ≤ n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (pos_mem : ∀ u i, r.posAt u i ∈ path u i)
    (frozen : ∀ u, FrozenAt r u ↔ ∀ i, path u i = {r.posAt u i}) (u0 : ℕ)
    (hD : ∀ i j, i ≠ j → Disjoint (path u0 i) (path u0 j)) (hF : FrozenAt r u0)
    (hcen : ¬ IsCentral (cfgAt r u0)) (hhalf : IsHalfDisk (cfgAt r u0))
    (c : Fin n) (hc : InSED3 (cfgAt r u0) (r.posAt u0 c)) : CentralHalfStart r path u0 := by
  classical
  have hsing := (frozen u0).1 hF
  have hI := chh_injective r path pos_mem u0 hD
  have hmem : ∀ z, z ∈ cfgAt r u0 ↔ ∃ a, r.posAt u0 a = z := by
    intro z; simp [cfgAt]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hρ : 0 < radius (cfgAt r u0) :=
    radius_pos ((hmem _).2 ⟨_, rfl⟩) ((hmem _).2 ⟨_, rfl⟩) (fun h => h01 (hI h))
  have hSn : (cfgAt r u0).Nonempty := ⟨_, (hmem _).2 ⟨c, rfl⟩⟩
  obtain ⟨e1, he1, e2, he2, hA⟩ := chg_halfDisk_antipodal hSn hρ hhalf
  obtain ⟨a, rfl⟩ := (hmem e1).1 he1
  obtain ⟨b, rfl⟩ := (hmem e2).1 he2
  unfold CentralHalfStart
  dsimp only
  exact ⟨hhalf, hcen, hρ, ⟨a, b, hA⟩, c, fun j _ => hsing j, Or.inl ⟨hsing c, hc⟩⟩

/-- Lemma 5.3.6 from a frozen Half-disk start: Looks stay safe until an inner-disk or matching entry. -/
theorem halfDisk_look_or_entry {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
    (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j)) :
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
  by_cases hin : ∃ k, InSED3 (cfgAt r u0) (r.posAt u0 k)
  · obtain ⟨c, hc⟩ := hin
    let laws : CentralHalfPathLaws r W Fs Cr path :=
      ⟨pos_mem, idle, frozen, shrink, fresh, moving, looked⟩
    have hstart : CentralHalfStart r path u0 :=
      hd_start hn r path pos_mem frozen u0 (hD u0 hu) hF hcen hhalf c hc
    change centralHalfSafe r path t ∨ ∃ u ≤ t, centralHalfEntry r path u
    rcases centralHalf_prefix hn r path laws u0 t hu hD hstart with
      hsafe | ⟨u, hut, _, _, hexit⟩
    · exact Or.inl hsafe
    · exact centralHalf_handoff hn r path laws u t hut hD hexit
  · push_neg at hin
    exact halfDisk_outer_look_or_entry hn r path pos_mem idle frozen shrink fresh moving looked
      u0 t hu hF hreg hpre hcen hhalf hD hin

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
