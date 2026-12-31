module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.StdFootsetFrame
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicCrit

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the Biangular critical rule (Thm 5.2.19)

Source: [Flocchini2017Uniform] (arXiv version), §5.2 Lemmas 5.2.14, 5.2.17, 5.2.18 and Thm 5.2.19
pp. 44-46, §4.2.1 pp. 33-34, §5.1 pp. 37-40. Subtask of #1089 (#1068 B). The finite-stops
obligation of `ClassCover 1` is derived in `AsyncPreRegularCoverBi` (`bi_finite_stops`) from the
finite envelope stated here.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.19 | `exists_biangular_crit` | PROVED (uses `biangular_completions`, subtask #1128 and its subtasks #1285-#1289: Lemmas 5.2.14/5.2.17/5.2.18 and the case-(c) characterisation p. 46) |
| §4.2.1/§5.1 the class rule from the current configuration | `bic_ck`, `bic_rule` | DEFINITION |
| §4.2.1 a move to `SEC` is monotone along the rays; robots on `SEC` stay | `bic_mono`, `bic_sec`, `bic_ray_mono` | PROVED |
| §5.1 finite envelope: the rule stays inside its value at the frozen start | `bic_sub` | PROVED |
| case (c): no mover passes `D = max r_P d_max` (farthest-first, `D` critical) | `bic_inv` | PROVED |
| case (c): the rule is constant along the move | `bic_const_inf` | PROVED |
| case (c): a Pre-regular set formed by the move is the slide to `D` | `bic_formed` | PROVED |
| cover of the Pre-regular sets formed by the move | `bic_cover` | PROVED |
| equivariance of the rule | `bic_ck_frame` | PROVED |

The class rule `bic_ck S` is `footSet S` together with, for the job `(dir, M)` selected by
`cautiousJob` in the CURRENT configuration and its moving points `M' = biMov S M dir` (for a move
to `SEC` the points of `M` strictly inside `SEC`; the Lean `selectC` returns all of `S` in case
(c), and a robot on `SEC` is its own foot and never moves, `bic_sec`): the points of the
Pre-regular radial completions of `M'` (`radialCompletions S M'`) when there are finitely many
(cases (a), (b) of Thm 5.2.19, and the walkers branch `dir = false`), otherwise (case (c)) the
slide `biSlide S M' D` of `M'` along its rays to `D = max r_P d_max` (`biRP`, `biDmax`).

Finite case: along one cautious move the centre, the radius, the rays and feet of the movers and
the other robots do not change (`CautiousPrefix`), a move to `SEC` is monotone outward along the
rays (`bic_mono`), so the completions at a later instant are among those at the start
(`bic_rc_sub_s`; equal for a move inward, `pcrit_rc_eq`), the rule only shrinks (`bic_sub`), and a
Pre-regular configuration at `t + 1` is a radial completion at every instant of the prefix
(`bic_mem_rc_s`). Case (c): only the movers nearest to the centre move, to the nearest critical
point; the slide point at distance `D < R` on each inner mover's ray is critical, so no mover
passes `D`, and a mover at `D` could move only when all inner movers are at `D`, a Pre-regular set
where no cautious job is selected (`bic_inv`, an induction over the events of the prefix with the
track lemmas `icv_*`). Hence the inner movers stay inside `SEC`, `d_max` stays in
`[d_max(start), D]`, `max r_P d_max` stays `D` (no Zeno creep) and the rule is constant
(`bic_const_inf`). A Pre-regular set formed at `t + 1` has all inner movers at one common
distance `lam ≥ r_P` (`biangular_completions`), at least their start distances and at most `D`,
so `lam = D` and the set is the slide to `D` (`bic_formed`). The envelope is the value of the rule
at the frozen start. `footSet S` is included as the brief asks (it is constant along a move,
`bic_foot_const`); the cover does not need it. The geometric dichotomy is `biangular_completions`
(stub of subtask #1128, restubbed on 24 Nov 2026 with `biMov` after the first stub was shown
false). Axioms: propext, Classical.choice, Quot.sound (and `sorryAx` from the #1128 stub
`biangular_completions` until it is proved).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## The class rule -/

/-- The Biangular rule for the moving class `M`: the points of the Pre-regular radial completions
when they are finitely many, otherwise the slide of `M` to `max r_P d_max`. -/
def bic_rule (S M : Finset P) : Finset P :=
  if (radialCompletions S M).Finite then pcritOf (radialCompletions S M)
  else biSlide S M (max (biRP S M) (biDmax S M))

/-- The Biangular class rule: the footprints and the rule of the moving class selected in the
current configuration. -/
def bic_ck (S : Finset P) : Finset P :=
  footSet S ∪ (cautiousJob stdWalker stdFinish S).elim ∅ fun o => bic_rule S (biMov S o.2 o.1)

/-- If `cautiousJob stdWalker stdFinish S = some (dir, M)`, the Biangular class rule `bic_ck S` is the footprints `footSet S` together with `bic_rule S (biMov S M dir)`: the rule for the moving class `M` selected in the current configuration, after discarding the points of `M` that do not move (for `dir = true`, those on `SEC`). -/
theorem bic_ck_of_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    bic_ck S = footSet S ∪ bic_rule S (biMov S M dir) := by
  unfold bic_ck
  rw [h]
  try rfl

/-- The Biangular class rule of the empty configuration is empty: `bic_ck ∅ = ∅`. Both the footprints and the rule of any job selected for `∅` are empty. -/
theorem bic_ck_nil : bic_ck ∅ = ∅ := by
  unfold bic_ck
  have hf : footSet (∅ : Finset P) = ∅ := Finset.image_empty _
  rw [hf, Finset.empty_union]
  cases cautiousJob stdWalker stdFinish ∅ with
  | none => rfl
  | some o =>
    show bic_rule ∅ (biMov ∅ o.2 o.1) = ∅
    unfold bic_rule
    split_ifs
    · refine pcrit_of_empty fun T hT => ?_
      simp only [radialCompletions, Set.mem_ofPred_eq] at hT
      obtain ⟨-, g, -, rfl, -⟩ := hT
      exact Finset.image_empty g
    · exact Finset.image_empty _

/-! ## Equivariance -/

/-- Equivariance of the slide under a frame: if `S` is nonempty, sliding `M` along its rays from the centre of `SED(S)` to the distance `F.scale * lam` in the local coordinates of `F` is the image under `F.toLocal` of sliding `M` to the distance `lam` in the original configuration. The hypothesis `hS : S.Nonempty` fixes the centre and radius used by the frame lemmas. -/
theorem bic_slide_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) (lam : ℝ) :
    biSlide (S.image F.toLocal) (M.image F.toLocal) (F.scale * lam) =
      (biSlide S M lam).image F.toLocal := by
  unfold biSlide
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp only [Function.comp_apply, center_frame F hS, (frame_injective F).mem_finset_image]
  split_ifs
  · rw [frame_dist, mul_div_mul_left _ _ F.scale_pos.ne', frame_lineMap]
  · rfl

open Pointwise in
/-- Equivariance of the Pre-regular slide distances under a frame: if `S` is nonempty, the set `biLams` of distances `lam` in `[radius S / 3, radius S]` at which the slide of `M` is Pre-regular, computed in the local coordinates of `F`, is `F.scale • biLams S M`, i.e. every such distance is scaled by `F.scale`. -/
theorem bic_lams_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    biLams (S.image F.toLocal) (M.image F.toLocal) = F.scale • biLams S M := by
  have hs := F.scale_pos
  ext l
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  obtain ⟨m, rfl⟩ : ∃ m, l = F.scale * m := ⟨F.scale⁻¹ * l, by field_simp⟩
  rw [smul_eq_mul, inv_mul_cancel_left₀ hs.ne']
  simp only [biLams, Set.mem_ofPred_eq]
  rw [bic_slide_frame F hS, isPreRegular_frame, radius_frame F hS, mul_div_assoc]
  have k : ∀ x y : ℝ, F.scale * x ≤ F.scale * y ↔ x ≤ y := fun x y =>
    ⟨fun h => le_of_mul_le_mul_left h hs, fun h => mul_le_mul_of_nonneg_left h hs.le⟩
  rw [k, k]

open Pointwise in
/-- Equivariance of `biRP` under a frame: if `S` is nonempty, the least Pre-regular slide distance `biRP` of `M`, computed in the local coordinates of `F`, is `F.scale * biRP S M`. -/
theorem bic_rp_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    biRP (S.image F.toLocal) (M.image F.toLocal) = F.scale * biRP S M := by
  unfold biRP
  rw [bic_lams_frame F hS, Real.sInf_smul_of_nonneg F.scale_pos.le, smul_eq_mul]

open Pointwise in
/-- Equivariance of `biDmax` under a frame: if `S` is nonempty, the largest distance of a point of `M` from the centre of `SED(S)`, computed in the local coordinates of `F`, is `F.scale * biDmax S M`. -/
theorem bic_dmax_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    biDmax (S.image F.toLocal) (M.image F.toLocal) = F.scale * biDmax S M := by
  unfold biDmax
  have e : (fun y => dist y (center (S.image F.toLocal))) ''
      ((M.image F.toLocal : Finset P) : Set P) =
      F.scale • ((fun x => dist x (center S)) '' (M : Set P)) := by
    rw [← Set.image_smul, Finset.coe_image, Set.image_image, Set.image_image, center_frame F hS]
    simp only [frame_dist, smul_eq_mul]
  rw [e, Real.sSup_smul_of_nonneg F.scale_pos.le, smul_eq_mul]

/-- Finiteness of the radial completions is preserved by a frame: if `S` is nonempty, the Pre-regular radial completions `radialCompletions` of `M` in the local coordinates of `F` are finite if and only if those of `S` and `M` are finite. The frame map `F.toLocal` is injective, so it carries the completions of one configuration bijectively onto those of the other. -/
theorem bic_rc_fin_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    (radialCompletions (S.image F.toLocal) (M.image F.toLocal)).Finite ↔
      (radialCompletions S M).Finite := by
  rw [pcrit_rc_frame F hS M]
  exact Set.finite_image_iff (Finset.image_injective (frame_injective F)).injOn

/-- Equivariance of the Biangular rule under a frame: if `S` is nonempty, `bic_rule` of the local images of `S` and `M` under `F` is the image under `F.toLocal` of `bic_rule S M`. In the finite case this uses the finiteness equivalence for `radialCompletions` and the equivariance of `pcritOf`; in the infinite case it uses the equivariance of `biRP`, `biDmax` and the slide to `max (biRP S M) (biDmax S M)`. -/
theorem bic_rule_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    bic_rule (S.image F.toLocal) (M.image F.toLocal) = (bic_rule S M).image F.toLocal := by
  unfold bic_rule
  by_cases h : (radialCompletions S M).Finite
  · rw [ite_eq_left ((bic_rc_fin_frame F hS M).2 h), ite_eq_left h, pcrit_rc_frame F hS M,
      pcrit_of_frame]
  · rw [ite_eq_right (mt (bic_rc_fin_frame F hS M).1 h), ite_eq_right h, bic_rp_frame F hS,
      bic_dmax_frame F hS, ← mul_max_of_nonneg _ _ F.scale_pos.le, bic_slide_frame F hS]

/-- Thin application of the shared `ucf_footSet_frame` (`Shared/StdFootsetFrame.lean`). -/
theorem bic_footSet_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    footSet (S.image F.toLocal) = (footSet S).image F.toLocal :=
  ucf_footSet_frame F hS

/-- Equivariance of the moving class under a frame: if `S` is nonempty, the points of `M` that actually move, `biMov` (for `dir = true` those strictly inside `SEC`, for `dir = false` all of `M`), computed in the local coordinates of `F`, are the image under `F.toLocal` of `biMov S M dir`. -/
theorem bic_mov_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) (dir : Bool) :
    biMov (S.image F.toLocal) (M.image F.toLocal) dir = (biMov S M dir).image F.toLocal := by
  have k : ∀ x y : ℝ, F.scale * x < F.scale * y ↔ x < y := fun x y =>
    ⟨fun h => lt_of_mul_lt_mul_left h F.scale_pos.le,
      fun h => mul_lt_mul_of_pos_left h F.scale_pos⟩
  cases dir
  · have e : ∀ A B : Finset P, biMov A B false = B := fun A B => by simp [biMov]
    rw [e, e]
  · unfold biMov
    ext y
    simp only [↓reduceIte, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hd⟩
      rw [center_frame F hS, frame_dist, radius_frame F hS, k] at hd
      exact ⟨x, ⟨hx, hd⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rw [center_frame F hS, frame_dist, radius_frame F hS, k]
      exact hd

/-- Equivariance of the Biangular class rule under a frame: for every configuration `S` (empty or not), `bic_ck` of the local image of `S` under `F` is the image under `F.toLocal` of `bic_ck S`. The empty case uses `bic_ck_nil`; otherwise it combines the equivariance of `footSet`, of the selected cautious job, and of `bic_rule` and `biMov`. -/
theorem bic_ck_frame (F : Frame) (S : Finset P) :
    bic_ck (S.image F.toLocal) = (bic_ck S).image F.toLocal := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.image_empty, bic_ck_nil, Finset.image_empty]
  unfold bic_ck
  rw [Finset.image_union, bic_footSet_frame F hS, pcrit_job_frame F hS]
  cases cautiousJob stdWalker stdFinish S with
  | none =>
    show _ ∪ ∅ = _ ∪ Finset.image _ ∅
    rw [Finset.image_empty]
  | some o =>
    show _ ∪ bic_rule _ (biMov _ (o.2.image F.toLocal) o.1) =
      _ ∪ (bic_rule S (biMov S o.2 o.1)).image F.toLocal
    rw [bic_mov_frame F hS, bic_rule_frame F hS]

/-! ## Helpers on rays and slides -/

/-- The movers strictly inside `SEC` at time `u` (in a move to `SEC` the movers on `SEC` stay). -/
def bicM {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (u : ℕ) (movers : Finset (Fin n)) : Finset (Fin n) :=
  movers.filter fun j => dist (r.posAt u j) (center (cfgAt r u)) < radius (cfgAt r u)

/-- Membership in `bicM r u movers`: a robot index `j` is in `bicM` at time `u` if and only if `j ∈ movers` and its current position `r.posAt u j` lies strictly inside `SEC`, i.e. `dist (r.posAt u j) (center (cfgAt r u)) < radius (cfgAt r u)`. Robots of `movers` on `SEC` are excluded, since they do not move in a move to `SEC`. -/
theorem bic_mem_M {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {u : ℕ} {movers : Finset (Fin n)} {j : Fin n} :
    j ∈ bicM r u movers ↔ j ∈ movers ∧ dist (r.posAt u j) (center (cfgAt r u)) < radius (cfgAt r u) :=
  Finset.mem_filter

/-- The moving class of an image configuration: for `dir = true`, `biMov S (X.image f) true` keeps exactly the images `f j` of those indices `j ∈ X` whose position `f j` is strictly inside `SEC` (distance from `center S` less than `radius S`), i.e. it is `(X.filter fun j => dist (f j) (center S) < radius S).image f`. -/
theorem bic_mov_img {n : ℕ} (S : Finset P) (X : Finset (Fin n)) (f : Fin n → P) :
    biMov S (X.image f) true = (X.filter fun j => dist (f j) (center S) < radius S).image f := by
  unfold biMov
  ext y
  simp only [↓reduceIte, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h⟩
    exact ⟨j, ⟨hj, h⟩, rfl⟩
  · rintro ⟨j, ⟨hj, h⟩, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, h⟩

theorem bic_mov_cfg {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {u : ℕ} {movers : Finset (Fin n)} :
    biMov (cfgAt r u) (movers.image (r.posAt u)) true = (bicM r u movers).image (r.posAt u) :=
  bic_mov_img _ _ _

theorem bic_mov_false (S M : Finset P) : biMov S M false = M := by
  simp [biMov]

/-- The slide distance of case (c) at the start of a move. -/
abbrev bicD {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (start : ℕ) (movers : Finset (Fin n)) : ℝ :=
  max (biRP (cfgAt r start) ((bicM r start movers).image (r.posAt start)))
    (biDmax (cfgAt r start) ((bicM r start movers).image (r.posAt start)))

/-- The end of the track of robot `i` in case (c): the slide point at distance `D` for a mover
strictly inside `SEC`, its own start position otherwise. -/
def bicEnd {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (start : ℕ) (movers : Finset (Fin n)) (i : Fin n) : P :=
  if i ∈ bicM r start movers then
    icvRay (center (cfgAt r start)) (r.posAt start i) (bicD r start movers)
  else r.posAt start i

theorem bic_ray_seg (c a : P) {A B L : ℝ} (h1 : A ≤ L) (h2 : L ≤ B) :
    icvRay c a L ∈ segment ℝ (icvRay c a A) (icvRay c a B) := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have hL : L = A := le_antisymm (h ▸ h2) h1
    rw [hL]
    exact left_mem_segment ℝ _ _
  · have hBA : B - A ≠ 0 := by linarith
    refine ⟨(B - L) / (B - A), (L - A) / (B - A), div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq hBA]
      ring
    · have key : (B - L) / (B - A) * (A / dist a c) + (L - A) / (B - A) * (B / dist a c) =
          L / dist a c := by
        field_simp
        ring
      have hpq : (B - L) / (B - A) + (L - A) / (B - A) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hBA]
        ring
      unfold icvRay
      calc ((B - L) / (B - A)) • (c + (A / dist a c) • (a - c)) +
            ((L - A) / (B - A)) • (c + (B / dist a c) • (a - c))
          = ((B - L) / (B - A) + (L - A) / (B - A)) • c +
            ((B - L) / (B - A) * (A / dist a c) + (L - A) / (B - A) * (B / dist a c)) •
              (a - c) := by module
        _ = c + (L / dist a c) • (a - c) := by rw [hpq, key, one_smul]

theorem bic_seg_L {c a z : P} (ha : a ≠ c) {D : ℝ} (hD : dist a c ≤ D)
    (hz : z ∈ segment ℝ a (icvRay c a D)) :
    ∃ L, z = icvRay c a L ∧ dist a c ≤ L ∧ L ≤ D := by
  obtain ⟨L, hL, -, h1, h2⟩ := icv_seg_H (s := 1) (Or.inl rfl) (icv_ray_self ha).symm rfl
    dist_nonneg (dist_nonneg.trans hD) (by linarith) hz
  exact ⟨L, hL, by linarith, by linarith⟩

theorem bic_le_dmax {S M : Finset P} {x : P} (hx : x ∈ M) : dist x (center S) ≤ biDmax S M :=
  le_csSup ((M.finite_toSet.image _).bddAbove) ⟨x, Finset.mem_coe.2 hx, rfl⟩

theorem bic_rp_le {S M : Finset P} (hR : 0 ≤ radius S) : biRP S M ≤ radius S := by
  unfold biRP
  rcases (biLams S M).eq_empty_or_nonempty with h | ⟨l, hl⟩
  · rw [h, Real.sInf_empty]
    exact hR
  · exact (csInf_le ⟨0, fun x hx => (div_nonneg hR (by norm_num)).trans hx.1⟩ hl).trans hl.2.1

theorem bic_job_npre {S : Finset P} {o : Bool × Finset P}
    (h : cautiousJob stdWalker stdFinish S = some o) : ¬ IsPreRegular S := by
  intro hp
  unfold cautiousJob at h
  dsimp only at h
  split_ifs at h

theorem bic_slide_eq {n : ℕ} {a b : Fin n → P} (hb : Function.Injective b)
    (ha : Function.Injective a) (movers : Finset (Fin n))
    (hc : center (Finset.univ.image b) = center (Finset.univ.image a))
    (hst : ∀ i ∉ movers, b i = a i)
    (hray : ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
      b i - center (Finset.univ.image a) = κ • (a i - center (Finset.univ.image a)))
    (hca : ∀ i, a i ≠ center (Finset.univ.image a)) (lam : ℝ) :
    biSlide (Finset.univ.image b) (movers.image b) lam =
      biSlide (Finset.univ.image a) (movers.image a) lam := by
  unfold biSlide
  rw [Finset.image_image, Finset.image_image, hc]
  apply Finset.image_congr
  intro i _
  simp only [Function.comp_apply, hb.mem_finset_image, ha.mem_finset_image]
  split_ifs with hi
  · obtain ⟨κ, hκ, he⟩ := hray i hi
    have hd := dist_pos.2 (hca i)
    have hbi : b i = icvRay (center (Finset.univ.image a)) (a i)
        (κ * dist (a i) (center (Finset.univ.image a))) := by
      unfold icvRay
      rw [mul_div_cancel_right₀ _ hd.ne']
      exact sub_eq_iff_eq_add'.1 he
    rw [hbi, icv_ray_tr (hca i) (mul_pos hκ hd) lam]
    try rfl
  · rw [hst i hi]

theorem bic_cfg_slide {n : ℕ} {a b : Fin n → P} (ha : Function.Injective a)
    (movers : Finset (Fin n)) (lam : ℝ)
    (hm : ∀ j ∈ movers, b j = icvRay (center (Finset.univ.image a)) (a j) lam)
    (hn : ∀ j ∉ movers, b j = a j) :
    Finset.univ.image b = biSlide (Finset.univ.image a) (movers.image a) lam := by
  unfold biSlide
  rw [Finset.image_image]
  apply Finset.image_congr
  intro j _
  simp only [Function.comp_apply, ha.mem_finset_image]
  split_ifs with hj
  · exact hm j hj
  · exact hn j hj

/-! ## Invariants of a cautious prefix -/

theorem bic_basic {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (i : Fin n) :
    r.posAt start i ≠ center (cfgAt r start) ∧
      radius (cfgAt r start) / 3 ≤ dist (r.posAt start i) (center (cfgAt r start)) ∧
      dist (r.posAt start i) (center (cfgAt r start)) ≤ radius (cfgAt r start) := by
  obtain ⟨hjob0, -⟩ := hp.2 start le_rfl hp.1
  have hjf := icv_job_facts hjob0
  have hmem : r.posAt start i ∈ cfgAt r start := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨fun h => hjf.1 ?_, not_lt.mp (hjf.2 _ hmem), (isSED_center ⟨_, hmem⟩).1 _ hmem⟩
  unfold IsCentral
  rw [← h]
  exact hmem

theorem bic_D_le {n : ℕ} (hn : 5 < n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hp : CautiousPrefix stdWalker stdFinish r start t dir movers) :
    bicD r start movers ≤ radius (cfgAt r start) ∧ 0 ≤ bicD r start movers ∧
      ∀ i ∈ bicM r start movers, dist (r.posAt start i) (center (cfgAt r start)) ≤ bicD r start movers := by
  have hbas := bic_basic hp
  have hR : 0 ≤ radius (cfgAt r start) := dist_nonneg.trans (hbas ⟨0, by omega⟩).2.2
  have hdm : biDmax (cfgAt r start) ((bicM r start movers).image (r.posAt start)) ≤ radius (cfgAt r start) := by
    refine Real.sSup_le ?_ hR
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (hbas j).2.2
  refine ⟨max_le (bic_rp_le hR) hdm, le_max_of_le_right (Real.sSup_nonneg ?_),
    fun i hi => le_max_of_le_right (bic_le_dmax (Finset.mem_image_of_mem _ hi))⟩
  rintro _ ⟨x, -, rfl⟩
  exact dist_nonneg

/-- The footprints do not change along a cautious move. -/
theorem bic_foot_const {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    {u : ℕ} (h1 : start ≤ u) (h2 : u ≤ t) :
    footSet (cfgAt r u) = footSet (cfgAt r start) := by
  have hPu := hp.2 u h1 h2
  dsimp only at hPu
  obtain ⟨-, hcen, hrad, hmov, hstill⟩ := hPu
  show (Finset.univ.image (r.posAt u)).image (foot (cfgAt r u)) =
    (Finset.univ.image (r.posAt start)).image (foot (cfgAt r start))
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro i _
  simp only [Function.comp_apply]
  by_cases hi : i ∈ movers
  · exact (hmov i hi).1
  · rw [hstill i hi]
    unfold foot
    rw [hcen, hrad]

/-! ## Tracks of a cautious move -/

theorem bic_E_true (S : Finset P) (a : P) :
    icvEndpoint S true a = icvRay (center S) a (radius S) := by
  rw [icv_endpoint_eq, ite_eq_left rfl]
  rfl

theorem bic_ann {S : Finset P} {o : Bool × Finset P}
    (h : cautiousJob stdWalker stdFinish S = some o) {x : P} (hx : x ∈ S) :
    radius S / 3 ≤ dist x (center S) ∧ dist x (center S) ≤ radius S :=
  ⟨not_lt.mp ((icv_job_facts h).2 _ hx), (isSED_center ⟨_, hx⟩).1 _ hx⟩

/-- More moving points give more radial completions. -/
theorem bic_rc_mono {S X Y : Finset P} (hXY : X ⊆ Y)
    (hY : ∀ y ∈ Y, y ∈ S ∧ radius S / 3 ≤ dist y (center S) ∧ dist y (center S) ≤ radius S) :
    radialCompletions S X ⊆ radialCompletions S Y := by
  intro T hT
  simp only [radialCompletions, Set.mem_ofPred_eq] at hT ⊢
  obtain ⟨hpre, g, hinj, hTg, hfix, hray⟩ := hT
  refine ⟨hpre, g, hinj, hTg, fun x hx hxY => hfix x hx fun h => hxY (hXY h), fun y hy => ?_⟩
  by_cases hyX : y ∈ X
  · exact hray y hyX
  · obtain ⟨hyS, h1, h2⟩ := hY y hy
    have hg := hfix y hyS hyX
    refine ⟨1, one_pos, by rw [hg, one_smul], ?_, ?_⟩
    · rw [hg]
      exact h1
    · rw [hg]
      exact h2

theorem bic_pcrit_mono {A B : Set (Finset P)} (hB : B.Finite) (h : A ⊆ B) :
    pcritOf A ⊆ pcritOf B := by
  intro x hx
  unfold pcritOf at hx
  split_ifs at hx with hA
  · rw [Set.Finite.mem_toFinset] at hx
    simp only [pcritPts, Set.mem_ofPred_eq] at hx
    obtain ⟨T, hT, hxT⟩ := hx
    exact pcrit_cover hB (h hT) hxT
  · simp at hx

/-- Along a cautious prefix every robot moves monotonically along its track: at any later instant
it lies between its current position and the end of its track. -/
theorem bic_mono {n : ℕ} {Cr : CritRule} {tg : View .none → P}
    (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) {u v : ℕ} (h1 : start ≤ u) (huv : u ≤ v)
    (hv : v ≤ t + 1) (i : Fin n) :
    r.posAt v i ∈ segment ℝ (r.posAt u i)
      (if i ∈ movers then icvEndpoint (cfgAt r start) dir (r.posAt start i)
        else r.posAt start i) := by
  obtain ⟨E, hE⟩ : ∃ E : Fin n → P, E = fun i =>
      if i ∈ movers then icvEndpoint (cfgAt r start) dir (r.posAt start i)
      else r.posAt start i := ⟨_, rfl⟩
  have hEm : ∀ i ∈ movers, E i = icvEndpoint (cfgAt r start) dir (r.posAt start i) := by
    intro i hi; rw [hE]; exact ite_eq_left hi
  have F1 : ∀ u, start ≤ u → u ≤ t → ∀ i D,
      D ∈ genDest stdWalker stdFinish Cr (cfgAt r u) (r.posAt u i) →
      D ∈ segment ℝ (r.posAt u i) (E i) := by
    intro u h1 h2 i D hD
    obtain ⟨hjob, -, -, hfeet, -⟩ := hp.2 u h1 h2
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := icv_dest_segment_spec hD
    by_cases hDx : D = r.posAt u i
    · subst hDx
      exact left_mem_segment ℝ _ _
    obtain ⟨hxM, -⟩ := hsel hDx
    have hi : i ∈ movers := by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxM
      exact hI u h2 hji ▸ hj
    have hEi : icvEndpoint (cfgAt r u) dir (r.posAt u i) = E i := by
      rw [hEm i hi]
      obtain ⟨hf, hfa⟩ := hfeet i hi
      unfold icvEndpoint
      split_ifs
      · exact hf
      · exact hfa
    rw [hEi] at hseg
    exact hseg
  have hstep : ∀ u, start ≤ u → u ≤ t → ∀ i,
      icvPend r u i ∈ segment ℝ (r.posAt u i) (E i) →
      r.posAt (u + 1) i ∈ segment ℝ (r.posAt u i) (E i) ∧
        icvPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) (E i) := by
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
  have hinvk : ∀ k, start + k ≤ t + 1 → ∀ i,
      (∀ k' ≤ k, r.posAt (start + k) i ∈ segment ℝ (r.posAt (start + k') i) (E i)) ∧
        icvPend r (start + k) i ∈ segment ℝ (r.posAt (start + k) i) (E i) := by
    intro k
    induction k with
    | zero =>
      intro _ i
      refine ⟨fun k' hk' => ?_, ?_⟩
      · rw [Nat.le_zero.1 hk']
        exact left_mem_segment ℝ _ _
      · rw [Nat.add_zero, (icv_frozen_iff r start).1 hF i]
        exact left_mem_segment ℝ _ _
    | succ k ih =>
      intro hk i
      obtain ⟨h1, h2⟩ := ih (by omega) i
      obtain ⟨h3, h4⟩ := hstep (start + k) (Nat.le_add_right _ _) (by omega) i h2
      refine ⟨fun k' hk' => ?_, h4⟩
      rcases Nat.lt_or_ge k' (k + 1) with hlt | hge
      · exact (convex_segment _ _).segment_subset (h1 k' (by omega)) (right_mem_segment ℝ _ _) h3
      · rw [show k' = k + 1 by omega]
        exact left_mem_segment ℝ _ _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le huv
  have h := (hinvk (k + m) (by omega) i).1 k (by omega)
  rw [add_assoc]
  subst hE
  exact h

/-- In a move to `SEC`, a robot on `SEC` does not move any more. -/
theorem bic_sec {n : ℕ} {Cr : CritRule} {tg : View .none → P}
    (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hp : CautiousPrefix stdWalker stdFinish r start t true movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) {u v : ℕ} (h1 : start ≤ u) (huv : u ≤ v)
    (hv : v ≤ t + 1) {i : Fin n}
    (hR : radius (cfgAt r start) ≤ dist (r.posAt u i) (center (cfgAt r start))) :
    r.posAt v i = r.posAt u i := by
  have hbas := bic_basic hp i
  have hm := bic_mono hT r hF hp hI h1 huv hv i
  have hm0 := bic_mono hT r hF hp hI le_rfl h1 (by omega) i
  by_cases hi : i ∈ movers
  · rw [ite_eq_left hi, bic_E_true] at hm hm0
    obtain ⟨L, hL, hL1, hL2⟩ := bic_seg_L hbas.1 hbas.2.2 hm0
    have hLR : L = radius (cfgAt r start) := by
      rw [hL, icv_ray_dist_c hbas.1 (dist_nonneg.trans hL1)] at hR
      linarith
    rw [hL, hLR, segment_same, Set.mem_singleton_iff] at hm
    rw [hm, hL, hLR]
  · rw [ite_eq_right hi] at hm hm0
    rw [segment_same, Set.mem_singleton_iff] at hm0
    rw [hm0, segment_same, Set.mem_singleton_iff] at hm
    rw [hm, hm0]

/-- In a move to `SEC`, a mover moves outward along its ray. -/
theorem bic_ray_mono {n : ℕ} {Cr : CritRule} {tg : View .none → P}
    (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hp : CautiousPrefix stdWalker stdFinish r start t true movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) {u v : ℕ} (h1 : start ≤ u) (huv : u ≤ v)
    (hv : v ≤ t + 1) {i : Fin n} (hi : i ∈ movers) :
    ∃ Lu Lv, r.posAt u i = icvRay (center (cfgAt r start)) (r.posAt start i) Lu ∧
      r.posAt v i = icvRay (center (cfgAt r start)) (r.posAt start i) Lv ∧
      dist (r.posAt start i) (center (cfgAt r start)) ≤ Lu ∧ Lu ≤ Lv ∧
      Lv ≤ radius (cfgAt r start) := by
  have hbas := bic_basic hp i
  have hm := bic_mono hT r hF hp hI h1 huv hv i
  have hm0 := bic_mono hT r hF hp hI le_rfl h1 (by omega) i
  rw [ite_eq_left hi, bic_E_true] at hm hm0
  obtain ⟨Lu, hLu, hLu1, hLu2⟩ := bic_seg_L hbas.1 hbas.2.2 hm0
  rw [hLu] at hm
  obtain ⟨Lv, hLv, -, h3, h4⟩ := icv_seg_H (s := 1) (Or.inl rfl) rfl rfl
    (dist_nonneg.trans hLu1) (dist_nonneg.trans hbas.2.2) (by linarith) hm
  exact ⟨Lu, Lv, hLu, hLv, hLu1, by linarith, by linarith⟩

/-- The radial completions of the moving points at a later instant are among those at the start
(they are equal for a move inward). -/
theorem bic_rc_sub_s {n : ℕ} {Cr : CritRule} {tg : View .none → P}
    (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) {s : ℕ} (hs1 : start ≤ s) (hs2 : s ≤ t) :
    radialCompletions (cfgAt r s) (biMov (cfgAt r s) (movers.image (r.posAt s)) dir) ⊆
      radialCompletions (cfgAt r start)
        (biMov (cfgAt r start) (movers.image (r.posAt start)) dir) := by
  have hPs := hp.2 s hs1 hs2
  dsimp only at hPs
  obtain ⟨hjob, hcen, hrad, -, hstill⟩ := hPs
  have hinjs := hI s hs2
  have hinj0 := hI start (hs1.trans hs2)
  cases dir
  · rw [bic_mov_false, bic_mov_false]
    exact (pcrit_rc_eq hinjs hinj0 movers hcen hrad hstill
      fun i hi => pcrit_ray hp hs1 hs2 hi).le
  · rw [bic_mov_cfg, bic_mov_cfg]
    have hst : ∀ i ∉ bicM r start movers, r.posAt s i = r.posAt start i := by
      intro i hi
      by_cases him : i ∈ movers
      · have hR : radius (cfgAt r start) ≤ dist (r.posAt start i) (center (cfgAt r start)) :=
          not_lt.mp fun h => hi (bic_mem_M.2 ⟨him, h⟩)
        exact bic_sec hT r hF hp hI le_rfl hs1 (by omega) hR
      · exact hstill i him
    refine Set.Subset.trans (bic_rc_mono ?_ ?_) (pcrit_rc_sub hinjs hinj0 (bicM r start movers)
      hcen hrad hst fun i hi => pcrit_ray hp hs1 hs2 (bic_mem_M.1 hi).1)
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hjm, hjd⟩ := bic_mem_M.1 hj
      refine Finset.mem_image_of_mem _ (bic_mem_M.2 ⟨hjm, ?_⟩)
      by_contra h
      have he := bic_sec hT r hF hp hI le_rfl hs1 (by omega) (not_lt.mp h)
      rw [he, hcen, hrad] at hjd
      exact h hjd
    · intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      have hmem : r.posAt s j ∈ cfgAt r s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact ⟨hmem, bic_ann hjob hmem⟩

/-- A configuration at `t + 1` that is Pre-regular is a radial completion of the moving points at
every instant of the prefix. -/
theorem bic_mem_rc_s {n : ℕ} (hn : 5 < n) {Cr : CritRule} {tg : View .none → P}
    (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s)) (hpre : IsPreRegular (cfgAt r (t + 1)))
    {s : ℕ} (hs1 : start ≤ s) (hs2 : s ≤ t) :
    cfgAt r (t + 1) ∈
      radialCompletions (cfgAt r s) (biMov (cfgAt r s) (movers.image (r.posAt s)) dir) := by
  have hIt : ∀ u ≤ t, Function.Injective (r.posAt u) := fun u hu => hI u (by omega)
  obtain ⟨hst, hray⟩ := pcrit_track hn hT r hF hp hI
  have hPs := hp.2 s hs1 hs2
  dsimp only at hPs
  obtain ⟨-, hcen, hrad, -, hstill⟩ := hPs
  cases dir
  · have e : radialCompletions (cfgAt r s) (movers.image (r.posAt s)) =
        radialCompletions (cfgAt r start) (movers.image (r.posAt start)) :=
      pcrit_rc_eq (hI s (by omega)) (hI start (by omega)) movers hcen hrad hstill
        fun i hi => pcrit_ray hp hs1 hs2 hi
    rw [bic_mov_false, e]
    exact pcrit_mem_rc (hI start (by omega)) (hI (t + 1) le_rfl) movers hst hray hpre
  · rw [bic_mov_cfg]
    refine pcrit_mem_rc (hI s (by omega)) (hI (t + 1) le_rfl) (bicM r s movers) ?_ ?_ hpre
    · intro i hi
      by_cases him : i ∈ movers
      · have hR : radius (cfgAt r start) ≤ dist (r.posAt s i) (center (cfgAt r start)) := by
          rw [← hcen, ← hrad]
          exact not_lt.mp fun h => hi (bic_mem_M.2 ⟨him, h⟩)
        exact bic_sec hT r hF hp hIt hs1 (by omega) le_rfl hR
      · rw [hst i him, hstill i him]
    · intro i hi
      have him := (bic_mem_M.1 hi).1
      obtain ⟨Lu, Lv, hLu, hLv, h1, h2, -⟩ :=
        bic_ray_mono hT r hF hp hIt hs1 (show s ≤ t + 1 by omega) le_rfl him
      have hbas := bic_basic hp i
      have hd0 := dist_pos.2 hbas.1
      have hLu0 : 0 < Lu := lt_of_lt_of_le hd0 h1
      have hLn : Lu ≠ 0 := hLu0.ne'
      obtain ⟨-, -, -, hκ1, hκ2⟩ := hray i him
      refine ⟨Lv / Lu, div_pos (by linarith) hLu0, ?_, ?_, ?_⟩
      · show r.posAt (t + 1) i - center (cfgAt r s) = (Lv / Lu) • (r.posAt s i - center (cfgAt r s))
        rw [hcen, hLu, hLv]
        unfold icvRay
        rw [add_sub_cancel_left, add_sub_cancel_left, smul_smul]
        congr 1
        rw [div_mul_div_comm, mul_comm Lv Lu, mul_div_mul_left _ _ hLn]
      · show radius (cfgAt r s) / 3 ≤ dist (r.posAt (t + 1) i) (center (cfgAt r s))
        rw [hcen, hrad]
        exact hκ1
      · show dist (r.posAt (t + 1) i) (center (cfgAt r s)) ≤ radius (cfgAt r s)
        rw [hcen, hrad]
        exact hκ2

/-- Case (c) of `biangular_completions` at the start of the move, for the movers inside `SEC`. -/
theorem bic_case_c {n : ℕ} (hn : 5 < n) {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {movers : Finset (Fin n)}
    (hp : CautiousPrefix stdWalker stdFinish r start t true movers)
    (hI0 : Function.Injective (r.posAt start)) (hk : ucfClass (cfgAt r start) = 1)
    (hinf : ¬ (radialCompletions (cfgAt r start)
      ((bicM r start movers).image (r.posAt start))).Finite) :
    bicD r start movers < radius (cfgAt r start) ∧
      (∀ g : P → P, Set.InjOn g (cfgAt r start) → IsPreRegular ((cfgAt r start).image g) →
        (∀ x ∈ cfgAt r start, x ∉ (bicM r start movers).image (r.posAt start) → g x = x) →
        (∀ x ∈ (bicM r start movers).image (r.posAt start), ∃ k : ℝ, 0 < k ∧
          g x - center (cfgAt r start) = k • (x - center (cfgAt r start)) ∧
          radius (cfgAt r start) / 3 ≤ dist (g x) (center (cfgAt r start)) ∧
          dist (g x) (center (cfgAt r start)) ≤ radius (cfgAt r start)) →
        ∃ lam : ℝ, ∀ x ∈ (bicM r start movers).image (r.posAt start),
          dist (g x) (center (cfgAt r start)) = lam) ∧
      ∀ lam : ℝ, bicD r start movers ≤ lam → lam ≤ radius (cfgAt r start) →
        IsPreRegular (biSlide (cfgAt r start) ((bicM r start movers).image (r.posAt start)) lam) := by
  obtain ⟨hjob0, -⟩ := hp.2 start le_rfl hp.1
  have hcard : 5 < (cfgAt r start).card := by
    rw [cfgAt, Finset.card_image_of_injective _ hI0, Finset.card_univ, Fintype.card_fin]
    exact hn
  have h := (biangular_completions hcard (pcd_job hjob0).2 hk hjob0).resolve_left
    (by rw [bic_mov_cfg]; exact hinf)
  rw [bic_mov_cfg] at h
  exact h.2

/-- In case (c), while every robot is on its track, the rule is the slide to `D`. -/
theorem bic_ck_at {n : ℕ} (hn : 5 < n) {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ}
    {movers : Finset (Fin n)} (hp : CautiousPrefix stdWalker stdFinish r start t true movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    (hDlt : bicD r start movers < radius (cfgAt r start))
    (hinf : ¬ (radialCompletions (cfgAt r start)
      ((bicM r start movers).image (r.posAt start))).Finite)
    {u : ℕ} (h1 : start ≤ u) (h2 : u ≤ t)
    (hu : ∀ j, r.posAt u j ∈ segment ℝ (r.posAt start j) (bicEnd r start movers j)) :
    bic_ck (cfgAt r u) = footSet (cfgAt r start) ∪
      biSlide (cfgAt r start) ((bicM r start movers).image (r.posAt start))
        (bicD r start movers) := by
  have hPu := hp.2 u h1 h2
  dsimp only at hPu
  obtain ⟨hjob, hcen, hrad, -, -⟩ := hPu
  have hinj0 := hI start (h1.trans h2)
  have hinju := hI u h2
  have hbas := bic_basic hp
  obtain ⟨-, hD0, hDge⟩ := bic_D_le hn hp
  have hst : ∀ i ∉ bicM r start movers, r.posAt u i = r.posAt start i := by
    intro i hi
    have h := hu i
    rw [bicEnd, ite_eq_right hi, segment_same, Set.mem_singleton_iff] at h
    exact h
  have hLj : ∀ j ∈ bicM r start movers, ∃ L, r.posAt u j =
      icvRay (center (cfgAt r start)) (r.posAt start j) L ∧
      dist (r.posAt start j) (center (cfgAt r start)) ≤ L ∧ L ≤ bicD r start movers := by
    intro j hj
    have h := hu j
    rw [bicEnd, ite_eq_left hj] at h
    exact bic_seg_L (hbas j).1 (hDge j hj) h
  have hray : ∀ i ∈ bicM r start movers, ∃ κ : ℝ, 0 < κ ∧ r.posAt u i - center (cfgAt r start) =
      κ • (r.posAt start i - center (cfgAt r start)) :=
    fun i hi => pcrit_ray hp h1 h2 (bic_mem_M.1 hi).1
  have hMu : bicM r u movers = bicM r start movers := by
    ext j
    rw [bic_mem_M, bic_mem_M, hcen, hrad]
    constructor
    · rintro ⟨hj, hd⟩
      refine ⟨hj, ?_⟩
      by_contra hc
      have hj' : j ∉ bicM r start movers := fun h => hc (bic_mem_M.1 h).2
      rw [hst j hj'] at hd
      exact hc hd
    · rintro ⟨hj, hd⟩
      refine ⟨hj, ?_⟩
      obtain ⟨L, hL, hL1, hL2⟩ := hLj j (bic_mem_M.2 ⟨hj, hd⟩)
      rw [hL, icv_ray_dist_c (hbas j).1 (dist_nonneg.trans hL1)]
      linarith
  have hrc : radialCompletions (cfgAt r u) ((bicM r start movers).image (r.posAt u)) =
      radialCompletions (cfgAt r start) ((bicM r start movers).image (r.posAt start)) :=
    pcrit_rc_eq hinju hinj0 _ hcen hrad hst hray
  have hsl : ∀ lam, biSlide (cfgAt r u) ((bicM r start movers).image (r.posAt u)) lam =
      biSlide (cfgAt r start) ((bicM r start movers).image (r.posAt start)) lam :=
    fun lam => bic_slide_eq hinju hinj0 _ hcen hst hray (fun i => (hbas i).1) lam
  have hrp : biRP (cfgAt r u) ((bicM r start movers).image (r.posAt u)) =
      biRP (cfgAt r start) ((bicM r start movers).image (r.posAt start)) := by
    unfold biRP biLams
    simp only [hsl, hrad]
  have hdj : ∀ j ∈ bicM r start movers, dist (r.posAt start j) (center (cfgAt r start)) ≤
      dist (r.posAt u j) (center (cfgAt r u)) ∧
      dist (r.posAt u j) (center (cfgAt r u)) ≤ bicD r start movers := by
    intro j hj
    obtain ⟨L, hL, hL1, hL2⟩ := hLj j hj
    rw [hcen, hL, icv_ray_dist_c (hbas j).1 (dist_nonneg.trans hL1)]
    exact ⟨hL1, hL2⟩
  have hdm1 : biDmax (cfgAt r start) ((bicM r start movers).image (r.posAt start)) ≤
      biDmax (cfgAt r u) ((bicM r start movers).image (r.posAt u)) := by
    have hnn : 0 ≤ biDmax (cfgAt r u) ((bicM r start movers).image (r.posAt u)) :=
      Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact dist_nonneg)
    refine Real.sSup_le ?_ hnn
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (hdj j hj).1.trans (bic_le_dmax (Finset.mem_image_of_mem _ hj))
  have hdm2 : biDmax (cfgAt r u) ((bicM r start movers).image (r.posAt u)) ≤
      bicD r start movers := by
    refine Real.sSup_le ?_ hD0
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (hdj j hj).2
  rw [bic_ck_of_job hjob, bic_foot_const hp h1 h2, bic_mov_cfg, hMu]
  congr 1
  unfold bic_rule
  rw [hrc, ite_eq_right hinf, hrp, hsl]
  congr 1
  exact le_antisymm (max_le (le_max_left _ _) hdm2) (max_le_max le_rfl hdm1)

/-- Case (c): along the prefix every robot stays on its track from its start position to
`bicEnd` (a mover never passes the slide distance `D`, a mover on `SEC` stays), and so does its
pending destination. -/
theorem bic_inv {n : ℕ} (hn : 5 < n) {Cr : CritRule}
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = 1 → Cr S = crHalf S ∪ bic_ck S)
    {tg : View .none → P} (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ}
    {movers : Finset (Fin n)} (hF : FrozenAt r start) (hk : ucfClass (cfgAt r start) = 1)
    (hp : CautiousPrefix stdWalker stdFinish r start t true movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    (hinf : ¬ (radialCompletions (cfgAt r start)
      ((bicM r start movers).image (r.posAt start))).Finite) :
    ∀ k, start + k ≤ t + 1 → ∀ i,
      r.posAt (start + k) i ∈ segment ℝ (r.posAt start i) (bicEnd r start movers i) ∧
        icvPend r (start + k) i ∈
          segment ℝ (r.posAt (start + k) i) (bicEnd r start movers i) := by
  have hinj0 : Function.Injective (r.posAt start) := hI start hp.1
  obtain ⟨hDlt, -, hG2⟩ := bic_case_c hn hp hinj0 hk hinf
  obtain ⟨hDR, hD0, hDge⟩ := bic_D_le hn hp
  have hbas := bic_basic hp
  have hEm : ∀ i ∈ bicM r start movers, bicEnd r start movers i =
      icvRay (center (cfgAt r start)) (r.posAt start i) (bicD r start movers) := by
    intro i hi
    rw [bicEnd, ite_eq_left hi]
  have hEn : ∀ u j, j ∉ bicM r start movers →
      r.posAt u j ∈ segment ℝ (r.posAt start j) (bicEnd r start movers j) →
      r.posAt u j = r.posAt start j := by
    intro u j hj h
    rw [bicEnd, ite_eq_right hj, segment_same, Set.mem_singleton_iff] at h
    exact h
  have hpos : ∀ u j, j ∈ bicM r start movers →
      r.posAt u j ∈ segment ℝ (r.posAt start j) (bicEnd r start movers j) →
      ∃ L, r.posAt u j = icvRay (center (cfgAt r start)) (r.posAt start j) L ∧
        dist (r.posAt start j) (center (cfgAt r start)) ≤ L ∧ L ≤ bicD r start movers := by
    intro u j hj h
    rw [hEm j hj] at h
    exact bic_seg_L (hbas j).1 (hDge j hj) h
  -- the commands issued in the prefix stay on the tracks
  have F1 : ∀ u, start ≤ u → u ≤ t →
      (∀ j, r.posAt u j ∈ segment ℝ (r.posAt start j) (bicEnd r start movers j)) →
      ∀ i Dd, Dd ∈ genDest stdWalker stdFinish Cr (cfgAt r u) (r.posAt u i) →
        Dd ∈ segment ℝ (r.posAt u i) (bicEnd r start movers i) := by
    intro u h1 h2 hu i Dd hD
    have hPu := hp.2 u h1 h2
    dsimp only at hPu
    obtain ⟨hjob, hcen, hrad, -, hstill⟩ := hPu
    rw [genDest_eq_cautiousDest hjob] at hD
    obtain ⟨hseg, hsel⟩ := icv_dest_segment_spec hD
    by_cases hDx : Dd = r.posAt u i
    · rw [hDx]
      exact left_mem_segment ℝ _ _
    obtain ⟨hxM, hfar⟩ := hsel hDx
    rw [ite_eq_left rfl] at hfar
    have him : i ∈ movers := by
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hxM
      exact hI u h2 hji ▸ hj
    by_cases hi : i ∈ bicM r start movers
    swap
    · exfalso
      have hpu := hEn u i hi (hu i)
      have hdR : dist (r.posAt start i) (center (cfgAt r start)) = radius (cfgAt r start) :=
        le_antisymm (hbas i).2.2 (not_lt.mp fun h => hi (bic_mem_M.2 ⟨him, h⟩))
      have hEi : icvEndpoint (cfgAt r u) true (r.posAt u i) = r.posAt u i := by
        rw [bic_E_true, hcen, hrad, hpu, ← hdR, icv_ray_self (hbas i).1]
      rw [hEi, segment_same, Set.mem_singleton_iff] at hseg
      exact hDx hseg
    obtain ⟨Lx, hxL, hLx1, hLx2⟩ := hpos u i hi (hu i)
    have hρ := dist_pos.2 (hbas i).1
    have hLxpos : 0 < Lx := lt_of_lt_of_le hρ hLx1
    rw [hEm i hi]
    rcases lt_or_ge Lx (bicD r start movers) with hlt | hge
    · have hck := bic_ck_at hn r hp hI hDlt hinf h1 h2 hu
      have hcls : ucfClass (cfgAt r u) = 1 := (ucfClass_prefix hp hI h1 h2).trans hk
      have hCu := hCr _ (pcd_job hjob).2 hcls
      have hq : icvRay (center (cfgAt r start)) (r.posAt start i) (bicD r start movers) ∈
          Cr (cfgAt r u) := by
        rw [hCu, hck]
        refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.2 ⟨r.posAt start i,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        rw [ite_eq_left (Finset.mem_image_of_mem _ hi)]
        rfl
      have hEu : icvEndpoint (cfgAt r u) true (r.posAt u i) =
          icvRay (center (cfgAt r start)) (r.posAt start i) (radius (cfgAt r start)) := by
        rw [icv_endpoint_eq, ite_eq_left rfl, hcen, hrad, hxL, icv_ray_tr (hbas i).1 hLxpos]
      have hw : icvRay (center (cfgAt r start)) (r.posAt start i) (bicD r start movers) ∈
          pathCritical (cfgAt r u) (Cr (cfgAt r u)) (icvEndpoint (cfgAt r u) true (r.posAt u i))
            (r.posAt u i) := by
        refine icv_pc_ray hq ?_
        rw [hcen, hxL]
        exact icv_ray_onRay hLxpos hD0
      have hwE : dist (icvRay (center (cfgAt r start)) (r.posAt start i) (bicD r start movers))
          (icvEndpoint (cfgAt r u) true (r.posAt u i)) <
          dist (r.posAt u i) (icvEndpoint (cfgAt r u) true (r.posAt u i)) := by
        rw [hEu, hxL, icv_ray_dist (hbas i).1, icv_ray_dist (hbas i).1,
          abs_of_nonpos (by linarith : bicD r start movers - radius (cfgAt r start) ≤ 0),
          abs_of_nonpos (by linarith : Lx - radius (cfgAt r start) ≤ 0)]
        linarith
      have hmin := icv_min hD hDx hw hwE
      rw [hEu] at hseg
      rw [hxL] at hseg hmin ⊢
      obtain ⟨L, hL, -, hL1, hL2⟩ := icv_seg_H (s := 1) (Or.inl rfl) rfl rfl hLxpos.le
        (by linarith) (by linarith) hseg
      rw [hL, icv_ray_dist (hbas i).1, icv_ray_dist (hbas i).1,
        abs_of_nonpos (by linarith : Lx - L ≤ 0),
        abs_of_nonpos (by linarith : Lx - bicD r start movers ≤ 0)] at hmin
      rw [hL]
      exact bic_ray_seg _ _ (by linarith) (by linarith)
    · exfalso
      have hall : ∀ j ∈ bicM r start movers, r.posAt u j =
          icvRay (center (cfgAt r start)) (r.posAt start j) (bicD r start movers) := by
        intro j hj
        obtain ⟨Lj, hjL, hLj1, hLj2⟩ := hpos u j hj (hu j)
        have hf := hfar (r.posAt u j) (Finset.mem_image_of_mem _ (bic_mem_M.1 hj).1)
        rw [hcen, hxL, hjL, icv_ray_dist_c (hbas i).1 hLxpos.le,
          icv_ray_dist_c (hbas j).1 (dist_nonneg.trans hLj1)] at hf
        rw [hjL, le_antisymm hLj2 (by linarith)]
      have hslide : cfgAt r u = biSlide (cfgAt r start)
          ((bicM r start movers).image (r.posAt start)) (bicD r start movers) :=
        bic_cfg_slide hinj0 _ _ hall fun j hj => hEn u j hj (hu j)
      have hpre : IsPreRegular (cfgAt r u) := by
        rw [hslide]
        exact hG2 _ le_rfl hDR
      exact bic_job_npre hjob hpre
  -- one event of the prefix
  have hstep : ∀ u, start ≤ u → u ≤ t →
      (∀ j, r.posAt u j ∈ segment ℝ (r.posAt start j) (bicEnd r start movers j)) → ∀ i,
      icvPend r u i ∈ segment ℝ (r.posAt u i) (bicEnd r start movers i) →
      r.posAt (u + 1) i ∈ segment ℝ (r.posAt u i) (bicEnd r start movers i) ∧
        icvPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) (bicEnd r start movers i) := by
    intro u h1 h2 hu i h
    by_cases hL : r.ev u = .look i ∧ (r.state u).phase i = .idle
    · obtain ⟨hx, Dd, hD, hpend⟩ := icv_look hT r u i hL.2 hL.1
      have hDseg := F1 u h1 h2 hu i Dd hD
      rw [hx]
      exact ⟨left_mem_segment ℝ _ _,
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hDseg hpend⟩
    · obtain ⟨hpe, hpo⟩ := icv_other r u i hL
      rw [hpe]
      refine ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) h hpo, ?_⟩
      exact mem_segment_iff_wbtw.mpr
        ((mem_segment_iff_wbtw.mp h).trans_left_right (mem_segment_iff_wbtw.mp hpo))
  intro k
  induction k with
  | zero =>
    intro _ i
    rw [Nat.add_zero, (icv_frozen_iff r start).1 hF i]
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  | succ k ih =>
    intro hk' i
    have hu : ∀ j, r.posAt (start + k) j ∈
        segment ℝ (r.posAt start j) (bicEnd r start movers j) :=
      fun j => (ih (by omega) j).1
    obtain ⟨h1, h2⟩ := ih (by omega) i
    obtain ⟨h3, h4⟩ := hstep (start + k) (Nat.le_add_right _ _) (by omega) hu i h2
    exact ⟨(convex_segment _ _).segment_subset h1 (right_mem_segment ℝ _ _) h3, h4⟩

theorem bic_inv_at {n : ℕ} (hn : 5 < n) {Cr : CritRule}
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = 1 → Cr S = crHalf S ∪ bic_ck S)
    {tg : View .none → P} (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ}
    {movers : Finset (Fin n)} (hF : FrozenAt r start) (hk : ucfClass (cfgAt r start) = 1)
    (hp : CautiousPrefix stdWalker stdFinish r start t true movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    (hinf : ¬ (radialCompletions (cfgAt r start)
      ((bicM r start movers).image (r.posAt start))).Finite)
    {u : ℕ} (h1 : start ≤ u) (h2 : u ≤ t + 1) :
    ∀ j, r.posAt u j ∈ segment ℝ (r.posAt start j) (bicEnd r start movers j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact fun j => (bic_inv hn hCr hT r hF hk hp hI hinf k h2 j).1

/-- Case (c): the class rule is recomputed identically at every instant of a cautious prefix. -/
theorem bic_const_inf {n : ℕ} (hn : 5 < n) {Cr : CritRule}
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = 1 → Cr S = crHalf S ∪ bic_ck S)
    {tg : View .none → P} (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ}
    {movers : Finset (Fin n)} (hF : FrozenAt r start) (hk : ucfClass (cfgAt r start) = 1)
    (hp : CautiousPrefix stdWalker stdFinish r start t true movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s))
    (hinf : ¬ (radialCompletions (cfgAt r start)
      ((bicM r start movers).image (r.posAt start))).Finite)
    {u : ℕ} (h1 : start ≤ u) (h2 : u ≤ t) :
    bic_ck (cfgAt r u) = bic_ck (cfgAt r start) := by
  have hDlt := (bic_case_c hn hp (hI start (h1.trans h2)) hk hinf).1
  rw [bic_ck_at hn r hp hI hDlt hinf h1 h2 (bic_inv_at hn hCr hT r hF hk hp hI hinf h1 (by omega)),
    bic_ck_at hn r hp hI hDlt hinf le_rfl (h1.trans h2)
      (bic_inv_at hn hCr hT r hF hk hp hI hinf le_rfl (by omega))]

/-- Case (c): a Pre-regular configuration formed at `t + 1` is the slide of the movers inside
`SEC` to `D`. -/
theorem bic_formed {n : ℕ} (hn : 5 < n) {Cr : CritRule}
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = 1 → Cr S = crHalf S ∪ bic_ck S)
    {tg : View .none → P} (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ}
    {movers : Finset (Fin n)} (hF : FrozenAt r start) (hk : ucfClass (cfgAt r start) = 1)
    (hp : CautiousPrefix stdWalker stdFinish r start t true movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s))
    (hinf : ¬ (radialCompletions (cfgAt r start)
      ((bicM r start movers).image (r.posAt start))).Finite)
    (hpre : IsPreRegular (cfgAt r (t + 1))) :
    cfgAt r (t + 1) = biSlide (cfgAt r start) ((bicM r start movers).image (r.posAt start))
      (bicD r start movers) := by
  have hIt : ∀ s ≤ t, Function.Injective (r.posAt s) := fun s hs => hI s (by omega)
  have hu := bic_inv_at hn hCr hT r hF hk hp hIt hinf (hp.1.trans (Nat.le_succ t)) le_rfl
  have hinj0 : Function.Injective (r.posAt start) := hI start (by have := hp.1; omega)
  have hinjb : Function.Injective (r.posAt (t + 1)) := hI (t + 1) le_rfl
  obtain ⟨-, hG1, -⟩ := bic_case_c hn hp hinj0 hk hinf
  obtain ⟨hDR, hD0, hDge⟩ := bic_D_le hn hp
  have hbas := bic_basic hp
  have hR0 : 0 ≤ radius (cfgAt r start) := dist_nonneg.trans (hbas ⟨0, by omega⟩).2.2
  have hst : ∀ j ∉ bicM r start movers, r.posAt (t + 1) j = r.posAt start j := by
    intro j hj
    have h := hu j
    rw [bicEnd, ite_eq_right hj, segment_same, Set.mem_singleton_iff] at h
    exact h
  have hLm : ∀ j ∈ bicM r start movers, ∃ L, r.posAt (t + 1) j =
      icvRay (center (cfgAt r start)) (r.posAt start j) L ∧
      dist (r.posAt start j) (center (cfgAt r start)) ≤ L ∧ L ≤ bicD r start movers := by
    intro j hj
    have h := hu j
    rw [bicEnd, ite_eq_left hj] at h
    exact bic_seg_L (hbas j).1 (hDge j hj) h
  choose! L hL using hLm
  have hφ : ∀ i, pcritRe (r.posAt start) (r.posAt (t + 1)) (r.posAt start i) =
      r.posAt (t + 1) i := pcritRe_apply hinj0 _
  have himg : (cfgAt r start).image (pcritRe (r.posAt start) (r.posAt (t + 1))) =
      cfgAt r (t + 1) := by
    show (Finset.univ.image (r.posAt start)).image _ = Finset.univ.image (r.posAt (t + 1))
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ => hφ i
  obtain ⟨lam, hlam⟩ := hG1 (pcritRe (r.posAt start) (r.posAt (t + 1)))
    (by
      intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      simp only [hφ] at hxy
      rw [hinjb hxy])
    (by rw [himg]; exact hpre)
    (by
      intro x hx hxM
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      have hi : i ∉ bicM r start movers := fun h => hxM (Finset.mem_image_of_mem _ h)
      rw [hφ, hst i hi])
    (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, h2, h3⟩ := hL i hi
      have hρ := dist_pos.2 (hbas i).1
      rw [hφ, h1, icv_ray_dist_c (hbas i).1 (dist_nonneg.trans h2)]
      refine ⟨L i / dist (r.posAt start i) (center (cfgAt r start)),
        div_pos (lt_of_lt_of_le hρ h2) hρ, ?_, by linarith [(hbas i).2.1], by linarith⟩
      unfold icvRay
      rw [add_sub_cancel_left])
  have hLl : ∀ j ∈ bicM r start movers, L j = lam := by
    intro j hj
    have h := hlam (r.posAt start j) (Finset.mem_image_of_mem _ hj)
    rwa [hφ, (hL j hj).1, icv_ray_dist_c (hbas j).1 (dist_nonneg.trans (hL j hj).2.1)] at h
  have key : ∀ j ∈ bicM r start movers, L j = bicD r start movers := by
    intro j hj
    have hslide : cfgAt r (t + 1) =
        biSlide (cfgAt r start) ((bicM r start movers).image (r.posAt start)) lam :=
      bic_cfg_slide hinj0 _ lam (fun i hi => by rw [(hL i hi).1, hLl i hi]; try rfl) hst
    have hlamS : lam ∈ biLams (cfgAt r start) ((bicM r start movers).image (r.posAt start)) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← hLl j hj]; linarith [(hbas j).2.1, (hL j hj).2.1]
      · rw [← hLl j hj]; linarith [(hL j hj).2.2]
      · rw [← hslide]; exact hpre
    have hl0 : 0 ≤ lam := by
      rw [← hLl j hj]; exact dist_nonneg.trans (hL j hj).2.1
    have k1 : biRP (cfgAt r start) ((bicM r start movers).image (r.posAt start)) ≤ lam :=
      csInf_le ⟨0, fun x hx => (div_nonneg hR0 (by norm_num)).trans hx.1⟩ hlamS
    have k2 : biDmax (cfgAt r start) ((bicM r start movers).image (r.posAt start)) ≤ lam := by
      refine Real.sSup_le ?_ hl0
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact (hL i hi).2.1.trans (le_of_eq (hLl i hi))
    have k3 : bicD r start movers ≤ lam := max_le k1 k2
    linarith [(hL j hj).2.2, hLl j hj]
  exact bic_cfg_slide hinj0 _ _ (fun j hj => by rw [(hL j hj).1, key j hj]; try rfl) hst

/-- The finite envelope: along a cautious prefix the class rule stays inside its value at the
frozen start. -/
theorem bic_sub {n : ℕ} (hn : 5 < n) {Cr : CritRule}
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = 1 → Cr S = crHalf S ∪ bic_ck S)
    {tg : View .none → P} (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start) (hk : ucfClass (cfgAt r start) = 1)
    (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) {u : ℕ} (h1 : start ≤ u) (h2 : u ≤ t) :
    bic_ck (cfgAt r u) ⊆ bic_ck (cfgAt r start) := by
  have hP0 := hp.2 start le_rfl (h1.trans h2)
  have hPu := hp.2 u h1 h2
  dsimp only at hP0 hPu
  have hinj0 := hI start (h1.trans h2)
  have hcard : 5 < (cfgAt r start).card := by
    rw [cfgAt, Finset.card_image_of_injective _ hinj0, Finset.card_univ, Fintype.card_fin]
    exact hn
  by_cases hfin : (radialCompletions (cfgAt r start)
      (biMov (cfgAt r start) (movers.image (r.posAt start)) dir)).Finite
  · have hsub := bic_rc_sub_s hT r hF hp hI h1 h2
    rw [bic_ck_of_job hPu.1, bic_ck_of_job hP0.1, bic_foot_const hp h1 h2]
    refine Finset.union_subset_union (Finset.Subset.refl _) ?_
    unfold bic_rule
    rw [ite_eq_left (hfin.subset hsub), ite_eq_left hfin]
    exact bic_pcrit_mono hfin hsub
  · obtain ⟨hdir, -⟩ := (biangular_completions hcard (pcd_job hP0.1).2 hk hP0.1).resolve_left hfin
    subst hdir
    rw [bic_mov_cfg] at hfin
    rw [bic_const_inf hn hCr hT r hF hk hp hI hfin h1 h2]

/-- The cover: a Pre-regular configuration formed at `t + 1` lies in the class rule at every
instant of the prefix. -/
theorem bic_cover {n : ℕ} (hn : 5 < n) {Cr : CritRule}
    (hCr : ∀ S, ¬ IsCoRadial S → ucfClass S = 1 → Cr S = crHalf S ∪ bic_ck S)
    {tg : View .none → P} (hT : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo n tg)) {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hF : FrozenAt r start) (hk : ucfClass (cfgAt r start) = 1)
    (hp : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s)) (hpre : IsPreRegular (cfgAt r (t + 1)))
    {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) :
    cfgAt r (t + 1) ⊆ bic_ck (cfgAt r s) := by
  have hIt : ∀ u ≤ t, Function.Injective (r.posAt u) := fun u hu => hI u (by omega)
  have hP0 := hp.2 start le_rfl (h1.trans h2)
  have hPs := hp.2 s h1 h2
  dsimp only at hP0 hPs
  have hinj0 := hIt start (h1.trans h2)
  have hcard : 5 < (cfgAt r start).card := by
    rw [cfgAt, Finset.card_image_of_injective _ hinj0, Finset.card_univ, Fintype.card_fin]
    exact hn
  by_cases hfin : (radialCompletions (cfgAt r start)
      (biMov (cfgAt r start) (movers.image (r.posAt start)) dir)).Finite
  · have hsub := bic_rc_sub_s hT r hF hp hIt h1 h2
    rw [bic_ck_of_job hPs.1]
    refine Finset.Subset.trans ?_ Finset.subset_union_right
    unfold bic_rule
    rw [ite_eq_left (hfin.subset hsub)]
    exact pcrit_cover (hfin.subset hsub) (bic_mem_rc_s hn hT r hF hp hI hpre h1 h2)
  · obtain ⟨hdir, -⟩ := (biangular_completions hcard (pcd_job hP0.1).2 hk hP0.1).resolve_left hfin
    subst hdir
    rw [bic_mov_cfg] at hfin
    have hDlt := (bic_case_c hn hp hinj0 hk hfin).1
    rw [bic_ck_at hn r hp hIt hDlt hfin h1 h2
      (bic_inv_at hn hCr hT r hF hk hp hIt hfin h1 (by omega)),
      bic_formed hn hCr hT r hF hk hp hI hfin hpre]
    exact Finset.subset_union_right

/-- Thm 5.2.19 (Lemmas 5.2.14, 5.2.17, 5.2.18): a Biangular critical rule, equivariant, whose
values along one cautious move from a frozen Biangular start stay in one finite set, and which
covers every Pre-regular configuration formed by the move. -/
theorem exists_biangular_crit : ∃ Ck : CritRule,
    (∀ (F : Frame) (S : Finset P), ¬ IsCoRadial S → ucfClass S = 1 →
      Ck (S.image F.toLocal) = (Ck S).image F.toLocal) ∧
    ∀ n, 5 < n → ∀ Cr : CritRule,
      (∀ S, ¬ IsCoRadial S → ucfClass S = 1 → Cr S = crHalf S ∪ Ck S) →
      ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
      ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start : ℕ} {dir : Bool}
        {movers : Finset (Fin n)}, FrozenAt r start → ucfClass (cfgAt r start) = 1 →
        (∃ B : Finset P, ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t, Function.Injective (r.posAt s)) → Ck (cfgAt r t) ⊆ B) ∧
        ∀ {t : ℕ}, CautiousPrefix stdWalker stdFinish r start t dir movers →
          (∀ s ≤ t + 1, Function.Injective (r.posAt s)) →
          IsPreRegular (cfgAt r (t + 1)) →
          ∀ s, start ≤ s → s ≤ t → cfgAt r (t + 1) ⊆ Cr (cfgAt r s) := by
  refine ⟨bic_ck, fun F S _ _ => bic_ck_frame F S, ?_⟩
  intro n hn Cr hCr tg hG r start dir movers hF hk
  refine ⟨⟨bic_ck (cfgAt r start), fun hP hI => bic_sub hn hCr hG r hF hk hP hI hP.1 le_rfl⟩, ?_⟩
  intro t hP hI hpre s h1 h2
  have hIt : ∀ u ≤ t, Function.Injective (r.posAt u) := fun u hu => hI u (by omega)
  have hPs := hP.2 s h1 h2
  dsimp only at hPs
  have hks : ucfClass (cfgAt r s) = 1 := (ucfClass_prefix hP hIt h1 h2).trans hk
  rw [hCr _ (pcd_job hPs.1).2 hks]
  exact Finset.Subset.trans (bic_cover hn hCr hG r hF hk hP hI hpre h1 h2)
    Finset.subset_union_right

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
