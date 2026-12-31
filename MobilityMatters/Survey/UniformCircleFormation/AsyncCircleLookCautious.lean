module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookEarly
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousEvents

@[expose] public section

/-!
# Looks during radial cautious moves

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemmas 5.3.3 and 5.3.8–5.3.9, pp. 57–64 | `look_during_cautious` | PROVED (via subtasks #994–#996, now sorry-free; standard axioms only) |

The initial radial tracks stay disjoint through the cautious prefix. The first Pre-regular
successor is frozen by interception. On arrival of all movers, a nonmatching frozen
successor supplies an inner-disk checkpoint for the remaining finite prefix.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

theorem look_during_cautious {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {tg : View .none → P}
    (hT : GenSpec tg W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (hpath : LookPathLaws r W Fs Cr path)
    (t : ℕ) (hD : ∀ s ≤ t, ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (u : ℕ) (hu : u ≤ t) (hentry : InnerDiskEntry r path u)
    (hfrozen : FrozenAt r u) (dir : Bool) (M : Finset P)
    (hjob : cautiousJob W Fs (cfgAt r u) = some (dir, M))
    (hresume : ∀ v, u < v → v ≤ t → InnerDiskEntry r path v →
      LookPathsSafe r path t ∨ ∃ w, v ≤ w ∧ w ≤ t ∧ MatchingEntry r w) :
    LookPathsSafe r path t ∨ ∃ v, u ≤ v ∧ v ≤ t ∧ MatchingEntry r v := by
  classical
  have hI : ∀ s ≤ t, Function.Injective (r.posAt s) := by
    intro s hs i j heq
    by_contra hij
    have hj := hpath.pos_mem s j
    rw [← heq] at hj
    exact Set.disjoint_left.1 (hD s hs i j hij) (hpath.pos_mem s i) hj
  have hcard : (cfgAt r u).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ (hI u hu)]
  obtain ⟨hM, hr, hbound⟩ := cautious_job_boundary hn hR hcard hjob
  let movers := Finset.univ.filter fun i : Fin n => r.posAt u i ∈ M
  have hmovers : movers.image (r.posAt u) = M := by
    ext x
    simp only [movers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hM hx)
      exact ⟨i, hx, rfl⟩
  have hjob₀ : cautiousJob W Fs (cfgAt r u) = some (dir, movers.image (r.posAt u)) := by
    rw [hmovers]
    exact hjob
  obtain ⟨_, _, hcen, _, _, _, hsep⟩ := hentry
  have htrackD : ∀ i j, i ≠ j →
      Disjoint (cautiousTrack (cfgAt r u) (r.posAt u) dir movers i)
        (cautiousTrack (cfgAt r u) (r.posAt u) dir movers j) := by
    intro i j hij
    apply cautious_tracks_disjoint hr _ _ hij
    · exact fun a b hab => hsep a b hab _ (hpath.pos_mem u a) _ (hpath.pos_mem u b)
    · intro a ha
      apply hcen
      unfold IsCentral
      rw [← ha]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hadd {s : ℕ} (hs : s ≤ t) (hp : CautiousPrefix W Fs r u s dir movers)
      (htrack : ∀ i, path s i ⊆ cautiousTrack (cfgAt r u) (r.posAt u) dir movers i)
      (i : Fin n) : path (s + 1) i ⊆ cautiousTrack (cfgAt r u) (r.posAt u) dir movers i := by
    by_cases hlook : r.ev s = .look i ∧ (r.state s).phase i = .idle
    · obtain ⟨_, d, hd, hl⟩ := hpath.fresh s i hlook.2 hlook.1
      exact hl.trans (cautious_look_track hp hr (hI s hs) (htrack i (hpath.pos_mem s i)) hd)
    · exact (hpath.shrink s i hlook).trans (htrack i)
  have hinv : ∀ s, u ≤ s → s ≤ t →
      (∃ v, u < v ∧ v ≤ s ∧ (InnerDiskEntry r path v ∨ MatchingEntry r v)) ∨
        (CautiousPrefix W Fs r u s dir movers ∧
          ∀ i, path s i ⊆ cautiousTrack (cfgAt r u) (r.posAt u) dir movers i) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hus hst
      by_cases heq : s = u
      · subst s
        refine Or.inr ⟨⟨le_rfl, ?_⟩, ?_⟩
        · intro v huv hvu
          obtain rfl : v = u := le_antisymm hvu huv
          exact ⟨hjob₀, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
        · intro i
          rw [(hpath.frozen u).mp hfrozen i]
          exact Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _)
      · obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
        have huv : u ≤ v := by omega
        have hvt : v ≤ t := by omega
        rcases ih v (Nat.lt_succ_self _) huv hvt with ⟨w, huw, hwv, hw⟩ | ⟨hp, htrack⟩
        · exact Or.inl ⟨w, huw, hwv.trans (Nat.le_succ _), hw⟩
        have hnext := hadd hvt hp htrack
        have hgeom := cautious_radial_geometry hn hR (r.posAt u) (r.posAt (v + 1)) dir movers
          (hI u hu) hjob₀ (fun i => hnext i (hpath.pos_mem (v + 1) i))
        obtain ⟨hc, hrad, hfeet, hstill, hncen, hnhalf, hnco, hsepn, hjobn⟩ := hgeom
        by_cases hpre : IsPreRegular (cfgAt r (v + 1))
        · have hf := hC.intercept hT r hfrozen hp
            (fun w hw => hI w (hw.trans hst)) hpre
          exact Or.inl ⟨v + 1, by omega, le_rfl, Or.inr ⟨hf, Or.inr hpre⟩⟩
        have harrival := cautious_arrival_or_annulus hC hT r hfrozen hp
          (fun w hw => hI w (hw.trans hvt)) hr hbound
        by_cases ha : ∀ i ∈ movers,
            r.posAt (v + 1) i = cautiousEndpoint (cfgAt r u) dir (r.posAt u i)
        · have hf := harrival.1 ha
          refine Or.inl ⟨v + 1, by omega, le_rfl, ?_⟩
          by_cases hreg : IsRegular (cfgAt r (v + 1))
          · exact Or.inr ⟨hf, Or.inl hreg⟩
          have hsing := (hpath.frozen (v + 1)).mp hf
          refine Or.inl ⟨hreg, hpre, hncen, hnhalf, hnco, fun i => Or.inl (hsing i), ?_⟩
          intro i j hij x hx y hy
          rw [hsing i, Set.mem_singleton_iff] at hx
          rw [hsing j, Set.mem_singleton_iff] at hy
          rw [hx, hy]
          exact hsepn i j hij
        change center (cfgAt r (v + 1)) = center (cfgAt r u) at hc
        change radius (cfgAt r (v + 1)) = radius (cfgAt r u) at hrad
        have hbranch : cfgAt r (v + 1) = cfgAt r u ∨ ¬ IsReady (cfgAt r (v + 1)) := by
          rcases harrival.2 ha with hsame | ⟨i, hlo, hhi⟩
          · exact Or.inl (congrArg (fun a : Fin n → P => Finset.univ.image a) hsame)
          · right
            intro hready
            have hmem : r.posAt (v + 1) i ∈ cfgAt r (v + 1) :=
              Finset.mem_image_of_mem _ (Finset.mem_univ i)
            rcases hready.1 _ hmem with hon | hin
            · unfold OnSEC at hon
              rw [hc, hrad] at hon
              exact (ne_of_lt hhi) hon
            · unfold InSED3 at hin
              rw [hc, hrad] at hin
              exact (not_le_of_gt hlo) hin
        push Not at ha
        refine Or.inr ⟨⟨by omega, ?_⟩, hnext⟩
        intro w huw hw
        by_cases hwv : w ≤ v
        · exact hp.2 w huw hwv
        · have he : w = v + 1 := by omega
          subst w
          exact ⟨hjobn hbranch hpre ha, hc, hrad, hfeet, hstill⟩
  rcases hinv t hu le_rfl with ⟨v, huv, hvt, hv⟩ | ⟨hp, htrack⟩
  · rcases hv with he | hm
    · rcases hresume v huv hvt he with hs | ⟨w, hvw, hwt, hw⟩
      · exact Or.inl hs
      · exact Or.inr ⟨w, huv.le.trans hvw, hwt, hw⟩
    · exact Or.inr ⟨v, huv.le, hvt, hm⟩
  · exact Or.inl (fun i _ _ j hij =>
      (htrackD i j hij.symm).mono (hadd le_rfl hp htrack i) (htrack j))

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
