module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralRadial

@[expose] public section

/-!
# ASYNC uniform circle formation: Central phase

Subtask of `early_look_or_entry` (AsyncCircleLookEarly). The hypotheses `pos_mem` … `looked`
are the fields of `LookPathLaws`; the conclusion is `LookPathsSafe r path t ∨
∃ u ≤ t, InnerDiskEntry r path u ∨ MatchingEntry r u` with those definitions unfolded
(they live in the parent file, which imports this one).

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6 (Central), p. 61 | `central_look_or_entry` | PROVED |
| procedure Central, p. 36 (static part: only the centre robot moves; Looks before it leaves the centre are safe) | `CentralStillInv`, `central_look_or_entry` | PROVED |

Proof: while the robot `c` at the centre has not left it, the configuration is the frozen Central one,
so every other robot keeps a singleton path and `c` a path in a radius `[centre, d]` towards a point
`d` of `SEC/3` co-radial with no other robot; Looks are then safe. At the first time `c` is off the
centre the proof hands over to the two subtasks (Half-disk or not).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A point of the segment `[o, d]` lies on the ray from `o` through `d`. -/
theorem central_sameRay_of_mem_segment {o d x : P} (hx : x ∈ segment ℝ o d) :
    SameRay ℝ (d - o) (x - o) := by
  rw [segment_eq_image'] at hx
  obtain ⟨θ, hθ, rfl⟩ := hx
  rw [add_sub_cancel_left]
  exact SameRay.sameRay_nonneg_smul_right (d - o) hθ.1

/-- The invariant of the static part of procedure Central: every robot other than `c` keeps a
path inside its `u0` position, and the path of `c` lies in a radius `[centre, d]` towards a
Central destination. -/
def CentralStillInv {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (u0 : ℕ) (c : Fin n) (s : ℕ) : Prop :=
  (∀ j, j ≠ c → path s j ⊆ {r.posAt u0 j}) ∧
    ∃ d, (d = center (cfgAt r u0) ∨ d ∈ centralDest (cfgAt r u0) (center (cfgAt r u0))) ∧
      path s c ⊆ segment ℝ (center (cfgAt r u0)) d

/-- Lemma 5.3.6 from a frozen Central start: Looks stay safe until an inner-disk or matching entry. -/
theorem central_look_or_entry {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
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
    (hcen : IsCentral (cfgAt r u0))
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
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp
    (show center (cfgAt r u0) ∈ Finset.univ.image (r.posAt u0) from hcen)
  have hinj : ∀ i j, r.posAt u0 i = r.posAt u0 j → i = j := by
    intro i j h
    by_contra hij
    exact Set.disjoint_left.mp (hD u0 hu i j hij) (pos_mem u0 i) (by rw [h]; exact pos_mem u0 j)
  have hne : ∀ j, j ≠ c → r.posAt u0 j ≠ center (cfgAt r u0) := fun j hj h =>
    hj (hinj j c (h.trans hc.symm))
  have hmem : ∀ j, r.posAt u0 j ∈ cfgAt r u0 := fun j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hgen_other : ∀ x, x ≠ center (cfgAt r u0) → genDest W Fs Cr (cfgAt r u0) x = {x} := by
    intro x hx
    rw [genDest, genStep, ite_eq_right hreg, ite_eq_right hpre, ite_eq_left hcen, centralDest, ite_eq_right hx, orStay,
      ite_eq_left (Set.singleton_nonempty x)]
  have hgen_c : ∀ y ∈ genDest W Fs Cr (cfgAt r u0) (center (cfgAt r u0)),
      y = center (cfgAt r u0) ∨ y ∈ centralDest (cfgAt r u0) (center (cfgAt r u0)) := by
    intro y hy
    rw [genDest, genStep, ite_eq_right hreg, ite_eq_right hpre, ite_eq_left hcen, orStay] at hy
    split_ifs at hy with hne'
    · exact Or.inr hy
    · exact Or.inl (Set.mem_singleton_iff.mp hy)
  have hposI : ∀ s, CentralStillInv r path u0 c s → ∀ j, j ≠ c → r.posAt s j = r.posAt u0 j :=
    fun s hI j hj => Set.mem_singleton_iff.mp (hI.1 j hj (pos_mem s j))
  have hcfgI : ∀ s, CentralStillInv r path u0 c s → r.posAt s c = center (cfgAt r u0) →
      cfgAt r s = cfgAt r u0 := by
    intro s hI hsc
    have hfun : r.posAt s = r.posAt u0 := funext fun j => by
      by_cases hj : j = c
      · rw [hj, hsc, hc]
      · exact hposI s hI j hj
    show Finset.univ.image (r.posAt s) = Finset.univ.image (r.posAt u0)
    rw [hfun]
  have hstep : ∀ s, CentralStillInv r path u0 c s → r.posAt s c = center (cfgAt r u0) →
      CentralStillInv r path u0 c (s + 1) := by
    intro s hI hsc
    have hpos := hposI s hI
    have hcfg := hcfgI s hI hsc
    have hb : ∀ k, path (s + 1) k ⊆ path s k ∨ ∃ d' ∈ genDest W Fs Cr (cfgAt r u0) (r.posAt s k),
        path (s + 1) k ⊆ segment ℝ (r.posAt s k) d' := by
      intro k
      by_cases hk : r.ev s = .look k ∧ (r.state s).phase k = .idle
      · obtain ⟨-, d', hd', hsub⟩ := fresh s k hk.2 hk.1
        rw [hcfg] at hd'
        exact Or.inr ⟨d', hd', hsub⟩
      · exact Or.inl (shrink s k hk)
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases hb j with h | ⟨d', hd', hsub⟩
      · exact h.trans (hI.1 j hj)
      · rw [hpos j hj] at hd' hsub
        rw [hgen_other _ (hne j hj)] at hd'
        rw [Set.mem_singleton_iff.mp hd', segment_same] at hsub
        exact hsub
    · rcases hb c with h | ⟨d', hd', hsub⟩
      · obtain ⟨d, hd, hsd⟩ := hI.2
        exact ⟨d, hd, h.trans hsd⟩
      · rw [hsc] at hd' hsub
        exact ⟨d', hgen_c d' hd', hsub⟩
  have hI0 : CentralStillInv r path u0 c u0 := by
    refine ⟨fun j _ => ((frozen u0).mp hF j).subset, center (cfgAt r u0), Or.inl rfl, ?_⟩
    rw [segment_same, ← hc]
    exact ((frozen u0).mp hF c).subset
  have hInv : ∀ k, (∀ s, u0 ≤ s → s < u0 + k → r.posAt s c = center (cfgAt r u0)) →
      CentralStillInv r path u0 c (u0 + k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hI0
    | succ k ih =>
      intro h
      have hk := ih (fun s hs hlt => h s hs (by omega))
      exact hstep (u0 + k) hk (h (u0 + k) (by omega) (by omega))
  by_cases hex : ∃ s, u0 ≤ s ∧ s ≤ t ∧ r.posAt s c ≠ center (cfgAt r u0)
  · obtain ⟨h0u, hut, hmv⟩ := Nat.find_spec hex
    have hmin : ∀ s, u0 ≤ s → s < Nat.find hex → r.posAt s c = center (cfgAt r u0) := by
      intro s hs hlt
      by_contra hne'
      exact Nat.find_min hex hlt ⟨hs, by omega, hne'⟩
    have hlt : u0 < Nat.find hex := by
      rcases Nat.eq_or_lt_of_le h0u with h | h
      · exfalso
        rw [← h] at hmv
        exact hmv hc
      · exact h
    have hIs : ∀ s, u0 ≤ s → s ≤ Nat.find hex → CentralStillInv r path u0 c s := by
      intro s hs hs1
      have h := hInv (s - u0) (fun s' hs' hlt' => hmin s' hs' (by omega))
      rwa [Nat.add_sub_cancel' hs] at h
    have hstill : ∀ s, u0 ≤ s → s ≤ Nat.find hex → ∀ j, j ≠ c →
        r.posAt s j = r.posAt u0 j ∧ path s j = {r.posAt u0 j} := by
      intro s hs hs1 j hj
      have hI := hIs s hs hs1
      have hp : r.posAt s j = r.posAt u0 j := hposI s hI j hj
      exact ⟨hp, Set.Subset.antisymm (hI.1 j hj)
        (Set.singleton_subset_iff.mpr (by rw [← hp]; exact pos_mem s j))⟩
    obtain ⟨d, hd, hsd⟩ := (hIs (Nat.find hex) h0u le_rfl).2
    have hdc : d ∈ centralDest (cfgAt r u0) (center (cfgAt r u0)) := by
      rcases hd with hd | hd
      · exfalso
        apply hmv
        have h := hsd (pos_mem _ c)
        rw [hd, segment_same] at h
        exact Set.mem_singleton_iff.mp h
      · exact hd
    rw [centralDest, ite_eq_left rfl] at hdc
    obtain ⟨hd3, hdray⟩ := hdc
    by_cases hh : IsHalfDisk (cfgAt r (Nat.find hex))
    · exact central_pending_halfDisk_look_or_entry hn r path pos_mem idle frozen shrink fresh
        moving looked u0 t hF hreg hpre hcen hD c (Nat.find hex) hlt hut d hc hd3 hdray hstill
        hmin hmv hsd hh
    · exact central_pending_radial_look_or_entry hn r path pos_mem idle frozen shrink fresh
        moving looked u0 t hF hreg hpre hcen hD c (Nat.find hex) hlt hut d hc hd3 hdray hstill
        hmin hmv hsd hh
  · push Not at hex
    left
    have hIt : CentralStillInv r path u0 c t := by
      have h := hInv (t - u0) (fun s hs hlt => hex s hs (by omega))
      rwa [Nat.add_sub_cancel' hu] at h
    have hsc := hex t hu le_rfl
    have hcfg := hcfgI t hIt hsc
    intro i hidle hlook j hji
    obtain ⟨-, d', hd', hsub⟩ := fresh t i hidle hlook
    rw [hcfg] at hd'
    rw [Set.disjoint_left]
    intro x hx hxj
    have hx' := hsub hx
    by_cases hic : i = c
    · rw [hic, hsc] at hd' hx'
      have hjc : j ≠ c := hic ▸ hji
      by_cases hxo : x = center (cfgAt r u0)
      · exact Set.disjoint_left.mp (hD t le_rfl c j hjc.symm)
          (by rw [hxo, ← hsc]; exact pos_mem t c) hxj
      · rcases hgen_c d' hd' with h | h
        · rw [h, segment_same] at hx'
          exact hxo (Set.mem_singleton_iff.mp hx')
        · rw [centralDest, ite_eq_left rfl] at h
          have hxj' : x = r.posAt u0 j := Set.mem_singleton_iff.mp (hIt.1 j hjc hxj)
          apply h.2 (r.posAt u0 j) (hmem j) (hne j hjc)
          rw [← hxj']
          exact central_sameRay_of_mem_segment hx'
    · rw [hposI t hIt i hic] at hd' hx'
      rw [hgen_other _ (hne i hic), Set.mem_singleton_iff] at hd'
      rw [hd', segment_same, Set.mem_singleton_iff] at hx'
      have hxi : x ∈ path t i := by rw [hx', ← hposI t hIt i hic]; exact pos_mem t i
      exact Set.disjoint_left.mp (hD t le_rfl i j (Ne.symm hji)) hxi hxj


end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

