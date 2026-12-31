module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousEvents
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCautiousGeometry

@[expose] public section

/-!
# Uniform circle formation in ASYNC: one cautious move ends

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.1.1 and §5.2. Subtask of #1268.

The proof is the direction-generic form of the proof of `waiting_moves_walkers_foot`
(`AsyncCirclePhaseWalkWalkers`): every robot stays on the segment from its start to the endpoint
of its radial path, with its pending end between its position and that endpoint; after each event
either the movers have arrived (frozen), or the configuration is unchanged, or some robot lies in
the open annulus (so the configuration is not Ready); `cautious_radial_geometry` then keeps the
job unless the configuration is Pre-regular, which `CritOk.intercept` freezes. With the job kept
at every later time, `cautious_move_completes` gives the arrival.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.1.1, one cautious move from a frozen start | `cautious_phase_end` | PROVED (CONDITIONAL: `RulesOk` and `CritOk`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- One cautious move from a frozen start (Lemma 5.1.1 with the job kept along the move): a fair
collision-free run freezes later either Pre-regular (intercepted by `CritOk.intercept`) or with
every mover at the endpoint of its radial path and every other robot where it was. -/
theorem cautious_phase_end {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t : ℕ} (hz : FrozenAt r t)
    {dir : Bool} {movers : Finset (Fin n)}
    (hjob : cautiousJob W Fs (cfgAt r t) = some (dir, movers.image (r.posAt t))) :
    ∃ t', t ≤ t' ∧ FrozenAt r t' ∧ (IsPreRegular (cfgAt r t') ∨
      ∀ i, r.posAt t' i = if i ∈ movers then
        (if dir then foot else antiFoot) (cfgAt r t) (r.posAt t i) else r.posAt t i) := by
  classical
  let I := cfgAt r t
  let E (i : Fin n) := if i ∈ movers then cautiousEndpoint I dir (r.posAt t i) else r.posAt t i
  let track (s : ℕ) := ∀ i, r.posAt s i ∈ segment ℝ (r.posAt t i) (E i) ∧
    pcPend r s i ∈ segment ℝ (r.posAt s i) (E i)
  let done (s : ℕ) := t ≤ s ∧ FrozenAt r s ∧ (IsPreRegular (cfgAt r s) ∨
      ∀ i, r.posAt s i = if i ∈ movers then
        (if dir then foot else antiFoot) (cfgAt r t) (r.posAt t i) else r.posAt t i)
  change ∃ s, done s
  have hmem (s : ℕ) (i : Fin n) : r.posAt s i ∈ cfgAt r s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hcard (s : ℕ) : (cfgAt r s).card = n := by
    simp [cfgAt, Finset.card_image_of_injective _ (hI s)]
  obtain ⟨-, hr, hlo⟩ := cautious_job_boundary hn hR (hcard t) hjob
  have hce (x : P) : cautiousEndpoint I dir x = (if dir then foot else antiFoot) I x := by
    cases dir <;> rfl
  have hEm (i : Fin n) (hi : i ∈ movers) : E i = cautiousEndpoint I dir (r.posAt t i) := by
    simp [E, hi]
  have hEn (i : Fin n) (hi : i ∉ movers) : E i = r.posAt t i := by simp [E, hi]
  have hfinish (s : ℕ) (hts : t ≤ s) (hs : track s)
      (harr : ∀ i ∈ movers, r.posAt s i = cautiousEndpoint I dir (r.posAt t i)) : done s := by
    have hEpos (i : Fin n) : r.posAt s i = E i := by
      by_cases hi : i ∈ movers
      · rw [hEm i hi]; exact harr i hi
      · have hx := (hs i).1
        rw [hEn i hi]
        rwa [hEn i hi, segment_same, Set.mem_singleton_iff] at hx
    have hfrozen : FrozenAt r s := by
      apply (pc_frozen_iff r s).mpr
      intro i
      have hp := (hs i).2
      rwa [← hEpos i, segment_same, Set.mem_singleton_iff] at hp
    refine ⟨hts, hfrozen, Or.inr fun i => ?_⟩
    rw [hEpos i]
    by_cases hi : i ∈ movers
    · rw [hEm i hi, ite_eq_left hi, hce]
    · rw [hEn i hi, ite_eq_right hi]
  have htrack₀ : track t := by
    intro i
    rw [(pc_frozen_iff r t).mp hz i]
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  by_contra hfail
  -- Unless an allowed outcome occurs, the same cautious job remains active after every event.
  have hpref (k : ℕ) : CautiousPrefix W Fs r t (t + k) dir movers ∧ track (t + k) := by
    induction k with
    | zero =>
      rw [Nat.add_zero]
      refine ⟨⟨le_rfl, ?_⟩, htrack₀⟩
      intro s hs hst
      have he : s = t := le_antisymm hst hs
      subst s
      exact ⟨hjob, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
    | succ k ih =>
      let s := t + k
      change CautiousPrefix W Fs r t (s + 1) dir movers ∧ track (s + 1)
      obtain ⟨hp, hs⟩ := ih
      have hts : t ≤ s := Nat.le_add_right _ _
      obtain ⟨hjobs, _, _, hfeet, _⟩ := hp.2 s hts le_rfl
      have htrack : track (s + 1) := by
        intro i
        obtain ⟨hx, he⟩ := hs i
        have step : r.posAt (s + 1) i ∈ segment ℝ (r.posAt s i) (E i) ∧
            pcPend r (s + 1) i ∈ segment ℝ (r.posAt (s + 1) i) (E i) := by
          by_cases hL : r.ev s = .look i ∧ (r.state s).phase i = .idle
          · obtain ⟨hpos', _, D, hD, τ, hpD⟩ := pc_look hT r s i hL.2 hL.1
            rw [genDest_eq_cautiousDest hjobs] at hD
            obtain ⟨hseg, hsel⟩ := pc_segment_spec hD
            have hDs : D ∈ segment ℝ (r.posAt s i) (E i) := by
              by_cases heq : D = r.posAt s i
              · rw [heq]; exact left_mem_segment ℝ _ _
              · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (hsel heq).1
                have hi : i ∈ movers := hI s hji ▸ hj
                have hend : pcEnd (cfgAt r s) dir (r.posAt s i) = E i := by
                  rw [hEm i hi]
                  cases dir
                  · simp only [pcEnd, cautiousEndpoint, Bool.false_eq_true, ↓reduceIte]
                    exact (hfeet i hi).2
                  · simp only [pcEnd, cautiousEndpoint, ↓reduceIte]
                    exact (hfeet i hi).1
                rw [hend] at hseg
                exact hseg
            rw [hpos', hpD]
            exact ⟨left_mem_segment ℝ _ _, (convex_segment _ _).segment_subset
              (left_mem_segment ℝ _ _) hDs (stopPoint_mem_segment _ _ _ _)⟩
          · obtain ⟨hp', hx'⟩ := pc_other r s i hL
            rw [hp']
            exact ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) he hx',
              mem_segment_iff_wbtw.mpr
                ((mem_segment_iff_wbtw.mp he).trans_left_right (mem_segment_iff_wbtw.mp hx'))⟩
        exact ⟨(convex_segment _ _).segment_subset hx (right_mem_segment ℝ _ _) step.1, step.2⟩
      have hnext : t ≤ s + 1 := hts.trans (Nat.le_succ s)
      have hna : ¬ ∀ i ∈ movers, r.posAt (s + 1) i = cautiousEndpoint I dir (r.posAt t i) :=
        fun ha => hfail ⟨s + 1, hfinish _ hnext htrack ha⟩
      have hg := cautious_radial_geometry hn hR (r.posAt t) (r.posAt (s + 1)) dir movers
        (hI t) hjob (fun i => (htrack i).1)
      dsimp only at hg
      obtain ⟨hc', hd', hf, hstay, -, -, -, -, hjobnext⟩ := hg
      have hc : center (cfgAt r (s + 1)) = center I := hc'
      have hd : radius (cfgAt r (s + 1)) = radius I := hd'
      have halt := (cautious_arrival_or_annulus hC hT r hz hp (fun v _ => hI v) hr hlo).2 hna
      have hnpre : ¬ IsPreRegular (cfgAt r (s + 1)) := by
        intro hpre
        have hfrozen := hC.intercept hT r hz hp (fun v _ => hI v) hpre
        exact hfail ⟨s + 1, hnext, hfrozen, Or.inl hpre⟩
      have hsome : ∃ i ∈ movers, r.posAt (s + 1) i ≠ cautiousEndpoint I dir (r.posAt t i) := by
        by_contra h
        exact hna fun i hi => by_contra fun hne => h ⟨i, hi, hne⟩
      have hSI : cfgAt r (s + 1) = I ∨ ¬ IsReady (cfgAt r (s + 1)) := by
        rcases halt with heq | ⟨i, hlow, hhigh⟩
        · left
          change Finset.univ.image (r.posAt (s + 1)) = Finset.univ.image (r.posAt t)
          rw [heq]
        · right
          intro hready
          rcases hready.1 _ (hmem _ i) with he | he
          · change dist (r.posAt (s + 1) i) (center (cfgAt r (s + 1))) =
              radius (cfgAt r (s + 1)) at he
            rw [hc, hd] at he
            exact hhigh.ne he
          · change dist (r.posAt (s + 1) i) (center (cfgAt r (s + 1))) ≤
              radius (cfgAt r (s + 1)) / 3 at he
            rw [hc, hd] at he
            exact (not_le_of_gt hlow) he
      have hjob' : cautiousJob W Fs (cfgAt r (s + 1)) =
          some (dir, movers.image (r.posAt (s + 1))) := hjobnext hSI hnpre hsome
      refine ⟨⟨hnext, ?_⟩, htrack⟩
      intro v htv hv
      rcases eq_or_lt_of_le hv with he | hlt
      · subst v
        exact ⟨hjob', hc, hd, hf, hstay⟩
      · exact hp.2 v htv (Nat.lt_succ_iff.mp hlt)
  have hp (s : ℕ) (hs : t ≤ s) : CautiousPrefix W Fs r t s dir movers := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    exact (hpref k).1
  obtain ⟨s, hs, harr⟩ := cautious_move_completes hC hT r hI hF hz hp
  have htrack : track s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    exact (hpref k).2
  exact hfail ⟨s, hfinish s hs htrack fun i hi => (harr i hi).trans (hce _).symm⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
