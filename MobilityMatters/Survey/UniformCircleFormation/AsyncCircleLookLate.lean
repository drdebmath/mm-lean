module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookEarly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookInDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookFinishLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleMatchingGeometry

@[expose] public section

/-!
# ASYNC uniform circle formation: collision freedom after the first early phase

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.3–5.3.4 and 5.3.8–5.3.10 | `inner_disk_look_or_matching` | PROVED (strong induction on later `InnerDiskEntry` checkpoints, dispatching to `look_during_inner_disk` #977, `look_during_cautious` #978, `look_during_finish_line` #979; standard axioms only) |
| Flocchini2017Uniform, Lemmas 5.3.1–5.3.2 and 5.2.34 | `matching_look_from_frozen` | PROVED (Regular: stationary run; Pre-regular: `preRegular_matching_segment_envelope` #980; standard axioms only) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- If the run is frozen at time `u`, the segments from each robot position to a point `d i` are pairwise disjoint, and from any state whose positions lie on these segments every generated destination stays on its own segment, then all Look paths up to `t ≥ u` are safe. The proof shows by induction that every Look path stays in its robot's segment, so paths of distinct robots are disjoint. -/
private theorem look_safe_of_segment_envelope {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    {u t : ℕ} (hu : u ≤ t) (hfu : FrozenAt r u) (d : Fin n → P)
    (hsep : ∀ i j, i ≠ j →
      Disjoint (segment ℝ (r.posAt u i) (d i)) (segment ℝ (r.posAt u j) (d j)))
    (hstep : ∀ s, (∀ i, r.posAt s i ∈ segment ℝ (r.posAt u i) (d i)) →
      ∀ i, genDest W Fs Cr (cfgAt r s) (r.posAt s i) ⊆ segment ℝ (r.posAt u i) (d i)) :
    LookPathsSafe r path t := by
  classical
  have hbound : ∀ k, ∀ i, path (u + k) i ⊆ segment ℝ (r.posAt u i) (d i) := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [Nat.add_zero, (hpath.frozen u).mp hfu i]
      exact Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _)
    | succ k ih =>
      intro i
      rw [Nat.add_succ]
      by_cases hlook : r.ev (u + k) = .look i ∧ (r.state (u + k)).phase i = .idle
      · obtain ⟨_, dest, hdest, hsub⟩ := hpath.fresh (u + k) i hlook.2 hlook.1
        have hp j := ih j (hpath.pos_mem (u + k) j)
        exact hsub.trans ((convex_segment _ _).segment_subset (hp i) (hstep (u + k) hp i hdest))
      · exact (hpath.shrink (u + k) i hlook).trans (ih i)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
  intro i _ _ j hji
  change Disjoint (path (u + (k + 1)) i) (path (u + k) j)
  exact (hsep i j hji.symm).mono (hbound (k + 1) i) (hbound k j)

/-- If the run is frozen at time `u ≤ t` in a Regular configuration and the Look paths of distinct robots are disjoint at `u`, then all Look paths up to `t` are safe. Special case of `look_safe_of_segment_envelope` with the stationary envelope `d = r.posAt u`, since a Regular configuration generates no movement. -/
private theorem look_safe_of_frozen_regular {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    {u t : ℕ} (hu : u ≤ t) (hfu : FrozenAt r u)
    (hD : ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hReg : IsRegular (cfgAt r u)) :
    LookPathsSafe r path t := by
  apply look_safe_of_segment_envelope r path hpath hu hfu (r.posAt u)
  · intro i j hij
    simpa only [segment_same, ← (hpath.frozen u).mp hfu i, ← (hpath.frozen u).mp hfu j]
      using hD i j hij
  · intro s hpos i
    have hp : r.posAt s = r.posAt u := by
      funext j
      simpa only [segment_same, Set.mem_singleton_iff] using hpos j
    have hc : cfgAt r s = cfgAt r u := by simp only [cfgAt, hp]
    rw [hc, hp]
    simp [genDest, genStep, hReg, orStay]


/-- If a configuration `S` is not Regular, Pre-regular, Central, Half-disk or Co-radial, has no point in the inner disk, and `cautiousJob W Fs S = none`, then `S` is valid and ready and some interior point is off the finish line, so the finish-line phase applies. -/
private theorem finish_entry_of_no_cautious (W : WalkerRule) (Fs : FinishRule) (S : Finset P)
    (hReg : ¬ IsRegular S) (hPre : ¬ IsPreRegular S) (hCentral : ¬ IsCentral S)
    (hHalf : ¬ IsHalfDisk S) (hCo : ¬ IsCoRadial S)
    (hinside : ¬ ∃ x ∈ S, InInt3 S x) (hjob : cautiousJob W Fs S = none) :
    IsValid S ∧ IsReady S ∧ ∃ x ∈ intPts S, ¬ OnFinishLine Fs S x := by
  classical
  by_cases hready : IsValid S ∧ IsReady S
  · by_cases hoff : ∃ x ∈ intPts S, ¬ OnFinishLine Fs S x
    · exact ⟨hready.1, hready.2, hoff⟩
    · by_cases hwalk : intPts S ⊆ W S <;>
        simp [cautiousJob, hReg, hPre, hCentral, hHalf, hCo, hinside, hready, hoff, hwalk] at hjob
  · by_cases hwaiting : IsValid S ∧ IsWaiting S
    · have hnotReady : ¬ IsReady S := fun h => hready ⟨hwaiting.1, h⟩
      by_cases hwalk : intPts S ⊆ W S <;>
        simp [cautiousJob, hReg, hPre, hCentral, hHalf, hCo, hinside, hnotReady, hwaiting, hwalk]
          at hjob
    · simp [cautiousJob, hReg, hPre, hCentral, hHalf, hCo, hinside, hready, hwaiting] at hjob

/-- The inner-disk, radial cautious and finish-line phases keep Looks safe up to a
frozen entry to the matching phase. -/
theorem inner_disk_look_or_matching {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {tg : View .none → P}
    (hT : GenSpec tg W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (t : ℕ) (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (u : ℕ) (hu : u ≤ t) (hentry : InnerDiskEntry r path u) :
    LookPathsSafe r path t ∨ ∃ v, u ≤ v ∧ v ≤ t ∧ MatchingEntry r v := by
  classical
  have go : ∀ k s, t - s = k → s ≤ t → InnerDiskEntry r path s →
      LookPathsSafe r path t ∨ ∃ v, s ≤ v ∧ v ≤ t ∧ MatchingEntry r v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro s hks hs hentry'
      have hresume : ∀ v, s < v → v ≤ t → InnerDiskEntry r path v →
          LookPathsSafe r path t ∨ ∃ w, v ≤ w ∧ w ≤ t ∧ MatchingEntry r w := by
        intro v hsv hvt hv
        exact ih (t - v) (by omega) v rfl hvt hv
      by_cases hinside : ∃ x ∈ cfgAt r s, InInt3 (cfgAt r s) x
      · exact look_during_inner_disk hn hR hC hT r path hpath t hD s hs hentry' hinside hresume
      have hclass := hentry'
      rcases hclass with ⟨hReg, hPre, hCentral, hHalf, hCo, hpaths, _⟩
      have hfrozen : FrozenAt r s := by
        apply (hpath.frozen s).mpr
        intro i
        rcases hpaths i with hsingle | ⟨hinterior, _⟩
        · exact hsingle
        · exact (hinside ⟨r.posAt s i, Finset.mem_image_of_mem _ (Finset.mem_univ _),
            hinterior⟩).elim
      cases hjob : cautiousJob W Fs (cfgAt r s) with
      | none =>
        obtain ⟨hvalid, hready, hoff⟩ :=
          finish_entry_of_no_cautious W Fs (cfgAt r s) hReg hPre hCentral hHalf hCo hinside hjob
        exact look_during_finish_line hn hR hC hT r path hpath t hD s hs hentry'
          hfrozen hvalid hready hinside hoff hresume
      | some job =>
        obtain ⟨dir, M⟩ := job
        exact look_during_cautious hn hR hC hT r path hpath t hD s hs hentry'
          hfrozen dir M hjob hresume
  exact go (t - u) u rfl hu hentry

/-- Starting frozen in a Regular or Pre-regular configuration, paths stay on
the disjoint segments to the vertices of the fixed supporting polygon. -/
theorem matching_look_from_frozen {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (t : ℕ) (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (u : ℕ) (hu : u ≤ t) (hentry : MatchingEntry r u) :
    LookPathsSafe r path t := by
  obtain ⟨hfrozen, hRegular | hPre⟩ := hentry
  · exact look_safe_of_frozen_regular r path hpath hu hfrozen (hD u hu) hRegular
  · have hp : Function.Injective (r.posAt u) := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hD u hu i j hne) (hpath.pos_mem u i)
        (hij.symm ▸ hpath.pos_mem u j)
    obtain ⟨d, hsep, hstay⟩ :=
      preRegular_matching_segment_envelope hn W Fs Cr (r.posAt u) hp hPre
    exact look_safe_of_segment_envelope r path hpath hu hfrozen d hsep
      (fun s hpos => hstay (r.posAt s) hpos)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
