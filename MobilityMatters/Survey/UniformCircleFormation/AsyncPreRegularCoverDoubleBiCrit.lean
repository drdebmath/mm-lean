module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicCrit

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Double-biangular critical rule (Thm 5.2.22)

Source: [Flocchini2017Uniform] (arXiv version), §5.2 Lemmas 5.2.14, 5.2.20, 5.2.21 and Thm 5.2.22 pp. 44-50, §4.2.1 pp. 33-34, §5.1 pp. 37-40.
Subtask of #1090 (#1068 C). The finite-stops obligation of `ClassCover 2` is derived in
`AsyncPreRegularCoverPeriodic` (via `bi_finite_stops`) from the finite envelope stated here.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.22 | `exists_doubleBiangular_crit` | PROVED (from `doubleBi_segCompletions_finite` and `exists_doubleBiangular_crit8`, subtask #1127) |
| §4.2.1/§5.1 the class rule from the current configuration (`n ≠ 8`) | `dbc_seg` | DEFINITION |
| equivariance of the rule | `dbc_seg_frame` | PROVED |
| §4.2.1 each robot advances monotonically along its trajectory | `dbc_track` | PROVED |
| the trajectory completions only shrink along the move | `dbc_sc_sub` | PROVED |
| a formed Pre-regular configuration is a trajectory completion | `dbc_mem_sc` | PROVED |

The class rule is `Ck8 S` on sets of eight points (the continuum case of Lemma 5.2.21, rule of
subtask #1127) and `dbc_seg S` otherwise: the points of the Pre-regular completions
(`segCompletions S M dir`) of the moving class `M` selected by `cautiousJob` in the CURRENT
configuration, each mover moving along its trajectory from its current position to its endpoint
(`foot`, Move All to SEC, `dir = true`; `antiFoot`, Move Walkers to SEC/3, `dir = false`, both
directions handled), the other robots still. Along one cautious move the centre, the radius, the
endpoints of the movers and the positions of the other robots do not change (`CautiousPrefix`)
and every mover advances monotonically (`dbc_track`), so the completions computed at a later
instant are among those of the frozen start (`dbc_sc_sub`): the envelope is the value at the
start. A Pre-regular configuration formed at `t + 1` is a completion at every instant `s` of the
move (`dbc_mem_sc`), hence lies in the critical set as soon as the completions are finite, which
is `doubleBi_segCompletions_finite` (Thm 5.2.22 for `n ≥ 12`, Lemmas 5.2.14, 5.2.20, 5.2.21: at
most one completion each; the paper's "no Pre-regular configuration" cases are simply taken as
critical points). Odd `n` needs nothing special here. Axioms: propext, Classical.choice,
Quot.sound (this file uses only class-neutral declarations of
`AsyncPreRegularCoverPeriodicCrit`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## The class rule for `n ≠ 8`: completions along the trajectories -/

/-- The class rule away from `n = 8`: the points of the Pre-regular completions, along their
trajectories, of the moving class selected in the current configuration. -/
def dbc_seg (S : Finset P) : Finset P :=
  (cautiousJob stdWalker stdFinish S).elim ∅ fun o => pcritOf (segCompletions S o.2 o.1)

/-- If the cautious job of `S` is `some (dir, M)`, then `dbc_seg S` is the critical set of the completions `segCompletions S M dir`. -/
theorem dbc_seg_of_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    dbc_seg S = pcritOf (segCompletions S M dir) := by
  unfold dbc_seg
  rw [h]
  try rfl

/-- The class rule `dbc_seg` gives the empty set on the empty configuration. -/
theorem dbc_seg_nil : dbc_seg ∅ = ∅ := by
  unfold dbc_seg
  cases cautiousJob stdWalker stdFinish ∅ with
  | none => rfl
  | some o =>
    refine pcrit_of_empty fun T hT => ?_
    simp only [segCompletions, Set.mem_ofPred_eq] at hT
    obtain ⟨-, g, -, rfl, -⟩ := hT
    exact Finset.image_empty g

/-- One direction of equivariance of trajectory completions: for a nonempty `S`, a frame `F` maps a completion `T` of `S` with movers `M` to a completion of the image of `S` with the image of `M`, in the same direction. -/
theorem dbc_sc_frame_mp (F : Frame) {S M T : Finset P} {dir : Bool} (hS : S.Nonempty)
    (hT : T ∈ segCompletions S M dir) :
    T.image F.toLocal ∈ segCompletions (S.image F.toLocal) (M.image F.toLocal) dir := by
  simp only [segCompletions, Set.mem_ofPred_eq] at hT ⊢
  obtain ⟨hpre, g, hinj, rfl, hoff, hon⟩ := hT
  refine ⟨(isPreRegular_frame F _).2 hpre, fun y => F.toLocal (g (F.toGlobal y)), ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    simp only [Frame.toGlobal_toLocal] at hab
    rw [hinj (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (frame_injective F hab)]
  · rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp only [Function.comp_apply, Frame.toGlobal_toLocal]
  · intro y hy hyM
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hxM : x ∉ M := fun h => hyM (Finset.mem_image_of_mem _ h)
    simp only [Frame.toGlobal_toLocal, hoff x hx hxM]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have h := hon x hx
    have e : (if dir then foot (S.image F.toLocal) (F.toLocal x)
        else antiFoot (S.image F.toLocal) (F.toLocal x)) =
        F.toLocal (if dir then foot S x else antiFoot S x) := by
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte, antiFoot_frame F hS]
      · simp only [↓reduceIte, foot_frame F hS]
    simp only [Frame.toGlobal_toLocal]
    rw [e, frame_segment]
    exact Set.mem_image_of_mem _ h

/-- Trajectory completions are equivariant under a frame: the completions of the image configuration and movers are the images of the completions (`S` nonempty). -/
theorem dbc_sc_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) (dir : Bool) :
    segCompletions (S.image F.toLocal) (M.image F.toLocal) dir =
      (fun T => T.image F.toLocal) '' segCompletions S M dir := by
  ext T'
  constructor
  · intro h
    have h2 := dbc_sc_frame_mp (invFrame F) (hS.image F.toLocal) h
    rw [image_invFrame, image_invFrame] at h2
    refine ⟨_, h2, ?_⟩
    show (T'.image (invFrame F).toLocal).image F.toLocal = T'
    rw [Finset.image_image, show F.toLocal ∘ (invFrame F).toLocal = id from
      funext (toLocal_invFrame F), Finset.image_id]
  · rintro ⟨T, hT, rfl⟩
    exact dbc_sc_frame_mp F hS hT

/-- The rule `dbc_seg` is equivariant: applying it to the image of `S` under a frame gives the image of `dbc_seg S`. -/
theorem dbc_seg_frame (F : Frame) (S : Finset P) :
    dbc_seg (S.image F.toLocal) = (dbc_seg S).image F.toLocal := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.image_empty, dbc_seg_nil, Finset.image_empty]
  unfold dbc_seg
  rw [pcrit_job_frame F hS]
  cases cautiousJob stdWalker stdFinish S with
  | none => exact (Finset.image_empty _).symm
  | some o => exact (congrArg pcritOf (dbc_sc_frame F hS o.2 o.1)).trans (pcrit_of_frame F _)

/-! ## Completions along a cautious move -/

/-- If the larger family is finite, `pcritOf` is monotone. -/
theorem dbc_pcrit_sub {A A' : Set (Finset P)} (hA' : A'.Finite) (h : A ⊆ A') :
    pcritOf A ⊆ pcritOf A' := by
  intro x hx
  unfold pcritOf at hx
  split_ifs at hx with hf
  · rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨T, hT, hxT⟩ : ∃ T ∈ A, x ∈ T := hx
    exact pcrit_cover hA' (h hT) hxT
  · exact absurd hx (Finset.notMem_empty x)

/-- A configuration whose non-movers stayed and whose movers advanced along their trajectories
is a trajectory completion (when it is Pre-regular). -/
theorem dbc_mem_sc {n : ℕ} {a b : Fin n → P} (ha : Function.Injective a)
    (hb : Function.Injective b) (movers : Finset (Fin n)) (dir : Bool) (E : Fin n → P)
    (hE : ∀ i ∈ movers, (if dir then foot (Finset.univ.image a) (a i)
      else antiFoot (Finset.univ.image a) (a i)) = E i)
    (hst : ∀ i ∉ movers, b i = a i) (hseg : ∀ i ∈ movers, b i ∈ segment ℝ (a i) (E i))
    (hpre : IsPreRegular (Finset.univ.image b)) :
    Finset.univ.image b ∈ segCompletions (Finset.univ.image a) (movers.image a) dir := by
  simp only [segCompletions, Set.mem_ofPred_eq]
  have hφ : ∀ i, pcritRe a b (a i) = b i := pcritRe_apply ha b
  refine ⟨hpre, pcritRe a b, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [hφ, hφ] at hxy
    rw [hb hxy]
  · rw [Finset.image_image]
    exact Finset.image_congr fun i _ => by simp only [Function.comp_apply, hφ]
  · intro x hx hxM
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have hi : i ∉ movers := fun h => hxM (Finset.mem_image_of_mem a h)
    rw [hφ, hst i hi]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [hφ, hE i hi]
    exact hseg i hi

/-- Later in the move the trajectory completions can only shrink. -/
theorem dbc_sc_sub {n : ℕ} {a b : Fin n → P} (ha : Function.Injective a)
    (hb : Function.Injective b) (movers : Finset (Fin n)) (dir : Bool) (E : Fin n → P)
    (hEa : ∀ i ∈ movers, (if dir then foot (Finset.univ.image a) (a i)
      else antiFoot (Finset.univ.image a) (a i)) = E i)
    (hEb : ∀ i ∈ movers, (if dir then foot (Finset.univ.image b) (b i)
      else antiFoot (Finset.univ.image b) (b i)) = E i)
    (hst : ∀ i ∉ movers, b i = a i) (hseg : ∀ i ∈ movers, b i ∈ segment ℝ (a i) (E i)) :
    segCompletions (Finset.univ.image b) (movers.image b) dir ⊆
      segCompletions (Finset.univ.image a) (movers.image a) dir := by
  intro T hT
  simp only [segCompletions, Set.mem_ofPred_eq] at hT ⊢
  obtain ⟨hpre, g, hinj, rfl, hoff, hon⟩ := hT
  have hφ : ∀ i, pcritRe a b (a i) = b i := pcritRe_apply ha b
  refine ⟨hpre, fun x => g (pcritRe a b x), ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    simp only [hφ] at hxy
    have := hinj (Finset.mem_coe.2 (Finset.mem_image_of_mem b (Finset.mem_univ i)))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem b (Finset.mem_univ j))) hxy
    rw [hb this]
  · rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp only [Function.comp_apply, hφ]
  · intro x hx hxM
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have hi : i ∉ movers := fun h => hxM (Finset.mem_image_of_mem a h)
    have hbi : b i ∉ movers.image b := by
      intro h
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
      exact hi (hb hji ▸ hj)
    simp only [hφ]
    rw [hoff (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i)) hbi, hst i hi]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have h := hon (b i) (Finset.mem_image_of_mem b hi)
    rw [hEb i hi] at h
    simp only [hφ]
    rw [hEa i hi]
    exact (convex_segment _ _).segment_subset (hseg i hi) (right_mem_segment ℝ _ _) h

/-- The endpoint of the trajectory of robot `i` in the cautious move started at `start` (its own
position for a non-mover). -/
def dbcEnd {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (start : ℕ) (dir : Bool) (movers : Finset (Fin n)) (i : Fin n) : P :=
  if i ∈ movers then icvEndpoint (cfgAt r start) dir (r.posAt start i) else r.posAt start i

/-- §4.2.1: along one cautious move every robot advances monotonically along its trajectory: at
any instant `s` of the move it lies between its start and its endpoint, and the configuration
after the next event lies between its position at `s` and the endpoint. -/
theorem dbc_track {n : ℕ} {Cr : CritRule} {tg : View .none → P}
    (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t + 1)
    (i : Fin n) :
    r.posAt s i ∈ segment ℝ (r.posAt start i) (dbcEnd r start dir movers i) ∧
      r.posAt (t + 1) i ∈ segment ℝ (r.posAt s i) (dbcEnd r start dir movers i) := by
  obtain ⟨hst, hpre⟩ := hp
  have hEm : ∀ i ∈ movers,
      icvEndpoint (cfgAt r start) dir (r.posAt start i) = dbcEnd r start dir movers i :=
    fun i hi => (ite_eq_left hi).symm
  have F1 : ∀ u, start ≤ u → u ≤ t → ∀ i D,
      D ∈ genDest stdWalker stdFinish Cr (cfgAt r u) (r.posAt u i) →
      D ∈ segment ℝ (r.posAt u i) (dbcEnd r start dir movers i) := by
    intro u h1 h2 i D hD
    obtain ⟨hjob, -, -, hfeet, -⟩ := hpre u h1 h2
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := icv_dest_segment_spec hD
    by_cases hDx : D = r.posAt u i
    · subst hDx
      exact left_mem_segment ℝ _ _
    obtain ⟨hxM, -⟩ := hsel hDx
    have hi : i ∈ movers := by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxM
      exact hI u h2 hji ▸ hj
    have hEi : icvEndpoint (cfgAt r u) dir (r.posAt u i) = dbcEnd r start dir movers i := by
      rw [← hEm i hi]
      obtain ⟨hf, hfa⟩ := hfeet i hi
      unfold icvEndpoint
      split_ifs
      · exact hf
      · exact hfa
    rw [hEi] at hseg
    exact hseg
  have hstep : ∀ u, start ≤ u → u ≤ t → ∀ i,
      icvPend r u i ∈ segment ℝ (r.posAt u i) (dbcEnd r start dir movers i) →
      r.posAt (u + 1) i ∈ segment ℝ (r.posAt u i) (dbcEnd r start dir movers i) ∧
        icvPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) (dbcEnd r start dir movers i) := by
    intro u h1 h2 i h
    by_cases hL : r.ev u = .look i ∧ (r.state u).phase i = .idle
    · obtain ⟨hx, D, hD, hpend⟩ := icv_look hT r u i hL.2 hL.1
      have hDseg := F1 u h1 h2 i D hD
      rw [hx]
      exact ⟨left_mem_segment ℝ _ _,
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg hpend⟩
    · obtain ⟨hpe, hpos⟩ := icv_other r u i hL
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h hpos, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp h).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  have hrun : ∀ b, start ≤ b →
      icvPend r b i ∈ segment ℝ (r.posAt b i) (dbcEnd r start dir movers i) →
      ∀ k, b + k ≤ t + 1 →
        r.posAt (b + k) i ∈ segment ℝ (r.posAt b i) (dbcEnd r start dir movers i) ∧
          icvPend r (b + k) i ∈ segment ℝ (r.posAt (b + k) i) (dbcEnd r start dir movers i) := by
    intro b hb hpb k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero]
      exact ⟨left_mem_segment ℝ _ _, hpb⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1', h2'⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := hstep (b + k) (by omega) (by omega) i h2'
      exact ⟨(convex_segment _ _).segment_subset h1' (right_mem_segment ℝ _ _) h3, h4⟩
  have hP0 : icvPend r start i ∈ segment ℝ (r.posAt start i) (dbcEnd r start dir movers i) := by
    rw [(icv_frozen_iff r start).1 hF i]
    exact left_mem_segment ℝ _ _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨hA, hB⟩ := hrun start le_rfl hP0 k (by omega)
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le (show start + k ≤ t + 1 by omega)
  have hC := (hrun (start + k) (by omega) hB k' (by omega)).1
  rw [← hk'] at hC
  exact ⟨hA, hC⟩

/-- If the positions at instant `s` of the run are injective, the configuration `cfgAt r s` has exactly `n` points. -/
theorem dbc_card {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {s : ℕ} (h : Function.Injective (r.posAt s)) : (cfgAt r s).card = n := by
  rw [cfgAt, Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

/-- The endpoints recomputed at an instant of the move are those of the start. -/
theorem dbc_end_prefix {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) :
    ∀ i ∈ movers, (if dir then foot (Finset.univ.image (r.posAt s)) (r.posAt s i)
      else antiFoot (Finset.univ.image (r.posAt s)) (r.posAt s i)) =
        dbcEnd r start dir movers i := by
  intro i hi
  have hPs := hP.2 s h1 h2
  dsimp only at hPs
  obtain ⟨-, -, -, hfeet, -⟩ := hPs
  obtain ⟨hf, hfa⟩ := hfeet i hi
  unfold cfgAt at hf hfa
  rw [dbcEnd, ite_eq_left hi, icvEndpoint, hf, hfa]
  rfl

/-- Thm 5.2.22 (Lemmas 5.2.14, 5.2.20, 5.2.21 and Thm 5.2.22 pp. 44-50): a Double-biangular critical rule, equivariant, whose
values along one cautious move from a frozen start of class 2 stay in one finite set, and which
covers every Pre-regular configuration formed by the move. -/
theorem exists_doubleBiangular_crit : ∃ Ck : CritRule,
    (∀ (F : Frame) (S : Finset P), ¬ IsCoRadial S → ucfClass S = 2 →
      Ck (S.image F.toLocal) = (Ck S).image F.toLocal) ∧
    ∀ n, 5 < n → ∀ Cr : CritRule,
      (∀ S, ¬ IsCoRadial S → ucfClass S = 2 → Cr S = crHalf S ∪ Ck S) →
      ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
      ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start : ℕ} {dir : Bool}
        {movers : Finset (Fin n)}, FrozenAt r start → ucfClass (cfgAt r start) = 2 →
        (∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t, Function.Injective (r.posAt s)) → Ck (cfgAt r t) ⊆ B) ∧
        ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t + 1, Function.Injective (r.posAt s)) →
          IsPreRegular (cfgAt r (t + 1)) →
          ∀ s, start ≤ s → s ≤ t → cfgAt r (t + 1) ⊆ Cr (cfgAt r s) := by
  obtain ⟨Ck8, h8frame, h8run⟩ := exists_doubleBiangular_crit8
  refine ⟨fun S => if S.card = 8 then Ck8 S else dbc_seg S, ?_, ?_⟩
  · intro F S hC hk
    have hcard : (S.image F.toLocal).card = S.card :=
      Finset.card_image_of_injective _ (frame_injective F)
    dsimp only
    by_cases h8 : S.card = 8
    · rw [ite_eq_left (hcard.trans h8), ite_eq_left h8]
      exact h8frame F S hC hk h8
    · rw [ite_eq_right (fun h => h8 (hcard.symm.trans h)), ite_eq_right h8]
      exact dbc_seg_frame F S
  intro n hn Cr hCr tg hG r start dir movers hF hk
  by_cases h8 : n = 8
  · subst h8
    obtain ⟨⟨B, hB⟩, hcov⟩ := h8run Cr (fun S hC hk h8 => by
      rw [hCr S hC hk]
      dsimp only
      rw [ite_eq_left h8]) hG r hF hk
    refine ⟨⟨B, fun {t} hP hI => ?_⟩, hcov⟩
    dsimp only
    rw [ite_eq_left (dbc_card r (hI t le_rfl))]
    exact hB hP hI
  have hCk : ∀ u, Function.Injective (r.posAt u) →
      (fun S => if S.card = 8 then Ck8 S else dbc_seg S) (cfgAt r u) = dbc_seg (cfgAt r u) := by
    intro u hu
    dsimp only
    rw [ite_eq_right (by rw [dbc_card r hu]; exact h8)]
  have h5 : ∀ u, Function.Injective (r.posAt u) → 5 < (cfgAt r u).card := by
    intro u hu
    rw [dbc_card r hu]
    exact hn
  have hn8 : ∀ u, Function.Injective (r.posAt u) → (cfgAt r u).card ≠ 8 := by
    intro u hu
    rw [dbc_card r hu]
    exact h8
  refine ⟨⟨dbc_seg (cfgAt r start), fun {t} hP hI => ?_⟩, ?_⟩
  · have hinjt := hI t le_rfl
    have hinj0 := hI start hP.1
    have hPt := hP.2 t hP.1 le_rfl
    have hP0 := hP.2 start le_rfl hP.1
    dsimp only at hPt hP0
    rw [hCk t hinjt, dbc_seg_of_job hPt.1, dbc_seg_of_job hP0.1]
    refine dbc_pcrit_sub (doubleBi_segCompletions_finite (h5 start hinj0) (hn8 start hinj0)
      (pcd_job hP0.1).2 hk hP0.1) ?_
    exact dbc_sc_sub hinj0 hinjt movers dir (dbcEnd r start dir movers)
      (dbc_end_prefix hP le_rfl hP.1) (dbc_end_prefix hP hP.1 le_rfl) hPt.2.2.2.2
      (fun i _ => (dbc_track hG r hF hP hI hP.1 (by omega) i).1)
  intro t hP hI hpre s h1 h2
  have hIt : ∀ u ≤ t, Function.Injective (r.posAt u) := fun u hu => hI u (by omega)
  have hinjs := hI s (by omega)
  have hPs := hP.2 s h1 h2
  dsimp only at hPs
  have hks : ucfClass (cfgAt r s) = 2 := (ucfClass_prefix hP hIt h1 h2).trans hk
  rw [hCr _ (pcd_job hPs.1).2 hks, hCk s hinjs, dbc_seg_of_job hPs.1]
  refine Finset.Subset.trans ?_ Finset.subset_union_right
  refine pcrit_cover (doubleBi_segCompletions_finite (h5 s hinjs) (hn8 s hinjs)
    (pcd_job hPs.1).2 hks hPs.1) ?_
  refine dbc_mem_sc hinjs (hI (t + 1) le_rfl) movers dir (dbcEnd r start dir movers)
    (dbc_end_prefix hP h1 h2) (fun i hi => ?_)
    (fun i _ => (dbc_track hG r hF hP hIt h1 (by omega) i).2) hpre
  have h := (dbc_track hG r hF hP hIt h1 (by omega) i).2
  rw [dbcEnd, ite_eq_right hi, ← hPs.2.2.2.2 i hi, segment_same, Set.mem_singleton_iff] at h
  exact h

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
