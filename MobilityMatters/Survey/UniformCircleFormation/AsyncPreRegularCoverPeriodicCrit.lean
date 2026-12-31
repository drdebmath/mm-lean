module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularIntercept
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupPcritJobFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.PcritRcEqCommon
public import MobilityMatters.Survey.UniformCircleFormation.Shared.PcritTrackCommon

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Periodic critical rule (Thm 5.2.29)

Source: [Flocchini2017Uniform] (arXiv version), §5.2 Lemmas 5.2.14, 5.2.23-5.2.28 and Thm 5.2.29 pp. 44-53, §4.2.1 pp. 33-34, §5.1 pp. 37-40.
Subtask of #1090 (#1068 C). The finite-stops obligation of `ClassCover 3` is derived in
`AsyncPreRegularCoverPeriodic` (via `bi_finite_stops`) from the finite envelope stated here.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.29 | `exists_periodic_crit` | PROVED (finiteness `periodic_completions_finite`, Lemmas 5.2.14/5.2.23/5.2.26/5.2.28, proved in subtask #1120 and its pieces) |
| §4.2.1/§5.1 the class rule from the current configuration | `pcrit_ck` | DEFINITION |
| §5.1 the rule is constant along one cautious move | `pcrit_const` | PROVED |
| radial completions: frame image, relabelling along rays | `pcrit_rc_frame`, `pcrit_rc_eq` | PROVED (in `Shared/PcritRcEqCommon`) |
| §4.2.1 a cautious move keeps each mover on its ray in `[R/3, R]` | `pcrit_track` | PROVED |
| equivariance of the selected cautious job | `pcrit_job_frame` | PROVED (in `Shared/DupPcritJobFrame`, with `pcrit_rc_frame_mp`, `pcrit_ray`, `pcrit_window`) |

The class rule `pcrit_ck S` is the union of the Pre-regular radial completions
(`radialCompletions S M`) of the moving class `M` selected by `cautiousJob` in the CURRENT
configuration (empty if that family is infinite or no cautious job is selected). Along one
cautious move the centre, the radius, the rays of the movers and the positions of the other robots
do not change (`CautiousPrefix`), so the radial completions, and hence `pcrit_ck`, are recomputed
identically at every instant (`pcrit_rc_eq`, `pcrit_const`): the envelope is the value at the
frozen start. The configuration formed at `t + 1` keeps every non-mover still and every mover on
its ray at a distance in `[R/3, R]` (`pcrit_track`, both directions: Move All to SEC, `dir = true`,
moves outwards to `R`; Move Walkers to SEC/3, `dir = false`, moves inwards to `R/3`), so a
Pre-regular configuration formed there is a radial completion and lies in the critical set as
soon as the completions are finite: this finiteness is `periodic_completions_finite` (Thm 5.2.29
with Lemmas 5.2.14, 5.2.23, 5.2.26, 5.2.28), the stub of subtask #1120. Where the paper says
that no Pre-regular configuration can be formed, the at most one or two completions of its
lemmas are simply taken as critical points. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## The union of a family of completions -/

/-- The points of the sets of a family. -/
def pcritPts (A : Set (Finset P)) : Set P := {x | ∃ T ∈ A, x ∈ T}

/-- The points of a family of sets, as a finite set (empty if there are infinitely many). -/
def pcritOf (A : Set (Finset P)) : Finset P :=
  if h : (pcritPts A).Finite then h.toFinset else ∅

/-- If the family `A` of finite point sets is finite (`hA`) and `T ∈ A` (`hT`), then every point of `T` lies in `pcritOf A`, the finite set of points occurring in some member of `A`. -/
theorem pcrit_cover {A : Set (Finset P)} (hA : A.Finite) {T : Finset P} (hT : T ∈ A) :
    T ⊆ pcritOf A := by
  have hfin : (pcritPts A).Finite := by
    refine (hA.biUnion fun T _ => T.finite_toSet).subset ?_
    intro x hx
    simp only [pcritPts, Set.mem_ofPred_eq] at hx
    obtain ⟨T, hT, hx⟩ := hx
    exact Set.mem_biUnion hT (Finset.mem_coe.2 hx)
  intro x hx
  rw [pcritOf, dite_eq_left hfin, Set.Finite.mem_toFinset]
  simp only [pcritPts, Set.mem_ofPred_eq]
  exact ⟨T, hT, hx⟩

/-- If every member `T` of the family `A` is empty (`h`), then `pcritOf A = ∅`: the family contributes no points. -/
theorem pcrit_of_empty {A : Set (Finset P)} (h : ∀ T ∈ A, T = ∅) : pcritOf A = ∅ := by
  have hU : pcritPts A = ∅ := by
    ext x
    simp only [pcritPts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨T, hT, hx⟩
    rw [h T hT] at hx
    exact Finset.notMem_empty x hx
  unfold pcritOf
  split_ifs with hf
  · ext x
    simp only [Set.Finite.mem_toFinset, hU, Set.mem_empty_iff_false, Finset.notMem_empty]
  · rfl

/-- `pcritOf` commutes with applying the frame `F`'s local map `F.toLocal` to every member of the family `A`: the points of the image family are the image of the points of `A`. -/
theorem pcrit_of_frame (F : Frame) (A : Set (Finset P)) :
    pcritOf ((fun T => T.image F.toLocal) '' A) = (pcritOf A).image F.toLocal := by
  have hU : pcritPts ((fun T => T.image F.toLocal) '' A) = F.toLocal '' pcritPts A := by
    ext y
    simp only [pcritPts, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, ⟨T, hT, hx⟩, rfl⟩
    · rintro ⟨x, ⟨T, hT, hx⟩, rfl⟩
      exact ⟨_, ⟨T, hT, rfl⟩, Finset.mem_image_of_mem _ hx⟩
  have hfi : (F.toLocal '' pcritPts A).Finite ↔ (pcritPts A).Finite :=
    Set.finite_image_iff (frame_injective F).injOn
  unfold pcritOf
  by_cases h : (pcritPts A).Finite
  · have h' : (pcritPts ((fun T => T.image F.toLocal) '' A)).Finite := by
      rw [hU]; exact hfi.2 h
    rw [dite_eq_left h', dite_eq_left h]
    ext y
    rw [Set.Finite.mem_toFinset, hU, Finset.mem_image]
    simp only [Set.mem_image, Set.Finite.mem_toFinset]
  · have h' : ¬ (pcritPts ((fun T => T.image F.toLocal) '' A)).Finite := by
      rw [hU]; exact mt hfi.1 h
    rw [dite_eq_right h', dite_eq_right h, Finset.image_empty]

/-! ## The class rule -/

/-- The Periodic class rule: the points of the Pre-regular radial completions of the moving class
selected in the current configuration. -/
def pcrit_ck (S : Finset P) : Finset P :=
  (cautiousJob stdWalker stdFinish S).elim ∅ fun o => pcritOf (radialCompletions S o.2)

/-- If `cautiousJob stdWalker stdFinish S = some (dir, M)` (`h`), then the class rule at `S` is exactly `pcritOf (radialCompletions S M)`, the points of the Pre-regular radial completions of the selected moving class `M`. -/
theorem pcrit_ck_of_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    pcrit_ck S = pcritOf (radialCompletions S M) := by
  unfold pcrit_ck
  rw [h]
  try rfl

/-- The class rule at the empty configuration is empty: `pcrit_ck ∅ = ∅`. -/
theorem pcrit_ck_nil : pcrit_ck ∅ = ∅ := by
  unfold pcrit_ck
  cases cautiousJob stdWalker stdFinish ∅ with
  | none => rfl
  | some o =>
    refine pcrit_of_empty fun T hT => ?_
    simp only [radialCompletions, Set.mem_ofPred_eq] at hT
    obtain ⟨-, g, -, rfl, -⟩ := hT
    exact Finset.image_empty g

/-! ## Equivariance -/

/-- The class rule is equivariant under a frame: `pcrit_ck (S.image F.toLocal) = (pcrit_ck S).image F.toLocal`, with no nonemptiness hypothesis (the empty case is `pcrit_ck_nil`). -/
theorem pcrit_ck_frame (F : Frame) (S : Finset P) :
    pcrit_ck (S.image F.toLocal) = (pcrit_ck S).image F.toLocal := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.image_empty, pcrit_ck_nil, Finset.image_empty]
  unfold pcrit_ck
  rw [pcrit_job_frame F hS]
  cases cautiousJob stdWalker stdFinish S with
  | none => exact (Finset.image_empty _).symm
  | some o => exact (congrArg pcritOf (pcrit_rc_frame F hS o.2)).trans (pcrit_of_frame F _)

/-! ## Radial completions along a cautious move -/

/-- A configuration whose non-movers stayed and whose movers lie on their rays in `[R/3, R]` is a
radial completion (when it is Pre-regular). -/
theorem pcrit_mem_rc {n : ℕ} {a b : Fin n → P} (ha : Function.Injective a)
    (hb : Function.Injective b) (movers : Finset (Fin n)) (hst : ∀ i ∉ movers, b i = a i)
    (hray : ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
      b i - center (Finset.univ.image a) = κ • (a i - center (Finset.univ.image a)) ∧
      radius (Finset.univ.image a) / 3 ≤ dist (b i) (center (Finset.univ.image a)) ∧
      dist (b i) (center (Finset.univ.image a)) ≤ radius (Finset.univ.image a))
    (hpre : IsPreRegular (Finset.univ.image b)) :
    Finset.univ.image b ∈ radialCompletions (Finset.univ.image a) (movers.image a) := by
  simp only [radialCompletions, Set.mem_ofPred_eq]
  have hφ : ∀ i, pcritRe a b (a i) = b i := pcritRe_apply ha b
  refine ⟨hpre, pcritRe a b, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    simp only [hφ] at hxy
    rw [hb hxy]
  · rw [Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp only [Function.comp_apply, hφ]
  · intro x hx hxM
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have hi : i ∉ movers := fun h => hxM (Finset.mem_image_of_mem a h)
    simp only [hφ]
    exact hst i hi
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    simp only [hφ]
    exact hray i hi

/-! ## Invariants of a cautious prefix -/

/-- The class rule is recomputed identically at every instant of a cautious prefix. -/
theorem pcrit_const {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) :
    pcrit_ck (cfgAt r s) = pcrit_ck (cfgAt r start) := by
  have hPs := hP.2 s h1 h2
  have hP0 := hP.2 start le_rfl (h1.trans h2)
  dsimp only at hPs hP0
  obtain ⟨hjob, hcen, hrad, -, hstill⟩ := hPs
  rw [pcrit_ck_of_job hjob, pcrit_ck_of_job hP0.1]
  exact congrArg pcritOf (pcrit_rc_eq (hI s h2) (hI start (h1.trans h2)) movers hcen hrad hstill
    fun i hi => pcrit_ray hP h1 h2 hi)

/-- The configuration after one more event: the non-movers did not move, and every mover lies on
its ray from the centre at a distance in `[R/3, R]` (as in `intercept_of_cover`). -/
theorem pcrit_track {n : ℕ} (hn : 5 < n) {Cr : CritRule} {tg : View .none → P}
    (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s)) :
    (∀ i ∉ movers, r.posAt (t + 1) i = r.posAt start i) ∧
      ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
        r.posAt (t + 1) i - center (cfgAt r start) =
          κ • (r.posAt start i - center (cfgAt r start)) ∧
        radius (cfgAt r start) / 3 ≤ dist (r.posAt (t + 1) i) (center (cfgAt r start)) ∧
        dist (r.posAt (t + 1) i) (center (cfgAt r start)) ≤ radius (cfgAt r start) :=
  pcrit_track_shared hn hT r hF hp hI

/-- Thm 5.2.29 (Lemmas 5.2.14, 5.2.23-5.2.28 and Thm 5.2.29 pp. 44-53): a Periodic critical rule, equivariant, whose
values along one cautious move from a frozen start of class 3 stay in one finite set, and which
covers every Pre-regular configuration formed by the move. -/
theorem exists_periodic_crit : ∃ Ck : CritRule,
    (∀ (F : Frame) (S : Finset P), ¬ IsCoRadial S → ucfClass S = 3 →
      Ck (S.image F.toLocal) = (Ck S).image F.toLocal) ∧
    ∀ n, 5 < n → ∀ Cr : CritRule,
      (∀ S, ¬ IsCoRadial S → ucfClass S = 3 → Cr S = crHalf S ∪ Ck S) →
      ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
      ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start : ℕ} {dir : Bool}
        {movers : Finset (Fin n)}, FrozenAt r start → ucfClass (cfgAt r start) = 3 →
        (∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t, Function.Injective (r.posAt s)) → Ck (cfgAt r t) ⊆ B) ∧
        ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t + 1, Function.Injective (r.posAt s)) →
          IsPreRegular (cfgAt r (t + 1)) →
          ∀ s, start ≤ s → s ≤ t → cfgAt r (t + 1) ⊆ Cr (cfgAt r s) := by
  refine ⟨pcrit_ck, fun F S _ _ => pcrit_ck_frame F S, ?_⟩
  intro n hn Cr hCr tg hG r start dir movers hF hk
  refine ⟨⟨pcrit_ck (cfgAt r start), fun hP hI => ?_⟩, ?_⟩
  · rw [pcrit_const hP hI hP.1 le_rfl]
  intro t hP hI hpre s h1 h2
  have hIt : ∀ u ≤ t, Function.Injective (r.posAt u) := fun u hu => hI u (by omega)
  have hPs := hP.2 s h1 h2
  have hP0 := hP.2 start le_rfl hP.1
  dsimp only at hPs hP0
  have hks : ucfClass (cfgAt r s) = 3 := (ucfClass_prefix hP hIt h1 h2).trans hk
  rw [hCr _ (pcd_job hPs.1).2 hks, pcrit_const hP hIt h1 h2, pcrit_ck_of_job hP0.1]
  refine Finset.Subset.trans ?_ Finset.subset_union_right
  have hinj0 := hI start (by omega)
  have hcard : 5 < (cfgAt r start).card := by
    rw [cfgAt, Finset.card_image_of_injective _ hinj0, Finset.card_univ, Fintype.card_fin]
    exact hn
  refine pcrit_cover (periodic_completions_finite hcard (pcd_job hP0.1).2 hk hP0.1) ?_
  obtain ⟨hst, hray⟩ := pcrit_track hn hG r hF hP hI
  exact pcrit_mem_rc hinj0 (hI (t + 1) le_rfl) movers hst hray hpre

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
