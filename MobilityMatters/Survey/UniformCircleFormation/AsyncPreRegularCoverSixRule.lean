module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicCrit

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the n = 6 critical rule `sixRule` (Lemma 5.2.31)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1123 (n = 6 Aperiodic critical rule, companion continuum).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 critical points (current configuration) | `sixRule` | DEFINITION |
| similarity invariance | `sixRule_frame` | PROVED |

Proof of `sixRule_frame`: a frame `F` carries the cautious job (`pcrit_job_frame`) and the radial
completions (`pcrit_rc_frame`) of `S` to those of `S.image F.toLocal`; marked edges go to marked
edges (`marked_frame`, `seg_of_ends`), rays to rays (`sr_onRay`), distances scale by `F.scale`
(`frame_dist`), so the non-companion, companion and laggard completions are the images
(`sr_nc_frame`, `sr_comp_frame`, `sr_lag_frame`), the levels scale (`sr_levels_frame`), `sixLow`
and `sixHigh` scale and `sixRatio` is unchanged (`Real.sInf_smul_of_nonneg`), the chain levels
scale and the chain points are the images (`sr_pts_frame`); finiteness and the finite unions go
through the injective image (`sr_finSup_frame`, `sr_finPts_frame`). The hypotheses `hC`, `h4`
are not needed (`S = ∅` gives `sixRule ∅ = ∅`, `sr_nil`). Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The points of `A` lie on one marked edge of a supporting polygon of `T` (companions, §5.2
p. 40: the two points of a marked edge). -/
def OnMarkedEdge (T A : Finset P) : Prop :=
  ∃ (o : P) (ρ φ : ℝ) (p j : ℕ), IsMarkedSupporting T o ρ φ p ∧
    ∀ z ∈ A, z ∈ segment ℝ (polyVertex o ρ φ T.card (2 * j + p))
      (polyVertex o ρ φ T.card (2 * j + p + 1))

/-- Radial completions in which the moved points are not companions (Lemma 5.2.31, first case
of `A = {r0, r1}`: Lemmas 5.2.7, 5.2.3, Obs 5.2.13). -/
def sixNonCompanion (S M : Finset P) : Set (Finset P) :=
  {T | T ∈ radialCompletions S M ∧ ¬ OnMarkedEdge T (T \ (S \ M))}

/-- Radial completions in which the moved points are companions (the continuum of
Lemma 5.2.30). -/
def sixCompanion (S M : Finset P) : Set (Finset P) :=
  {T | T ∈ radialCompletions S M ∧ OnMarkedEdge T (T \ (S \ M))}

/-- Radial completions reached from `S` by the Cautious Move order (§4.2.1): only the movers
farthest from the endpoints of their paths move, forwards, and none goes past the level of a
mover (the paper's `{c}` case and the "wait at the same distance" case of Lemma 5.2.31, computed
from the current configuration). -/
def sixLaggard (S M : Finset P) (dir : Bool) : Set (Finset P) :=
  {T | T ∈ radialCompletions S M ∧ ∃ g : P → P, T = S.image g ∧ (∀ x ∈ S, x ∉ M → g x = x) ∧
    ∀ x ∈ M, OnRay (center S) x (g x) ∧ (g x ≠ x →
      if dir then (∀ y ∈ M, dist x (center S) ≤ dist y (center S)) ∧
          dist x (center S) < dist (g x) (center S) ∧
          ∃ y ∈ M, dist (g x) (center S) ≤ dist y (center S)
      else (∀ y ∈ M, dist y (center S) ≤ dist x (center S)) ∧
          dist (g x) (center S) < dist x (center S) ∧
          ∃ y ∈ M, dist y (center S) ≤ dist (g x) (center S))}

/-- The levels (distances from the centre of `SED`) of the mover `m` in the companion
completions: the interval `aa'` (or `bb'`) of Lemma 5.2.30. -/
def sixLevels (S M : Finset P) (m : P) : Set ℝ :=
  {u | ∃ T ∈ sixCompanion S M, ∃ p ∈ T \ (S \ M), p ≠ center S ∧ OnRay (center S) m p ∧
    u = dist p (center S)}

/-- The lowest level of the continuum: `|xb|` in Lemma 5.2.31 (`c0 = b`). -/
def sixLow (S M : Finset P) : ℝ := sInf ((fun m => sInf (sixLevels S M m)) '' (M : Set P))

/-- The highest level of the continuum: `|xa'|` (start of the chain towards `SEC/3`). -/
def sixHigh (S M : Finset P) : ℝ := sSup ((fun m => sSup (sixLevels S M m)) '' (M : Set P))

/-- The ratio `|xa| / |xb|` of Lemma 5.2.31 (the ratio of the geometric chain `c_i`). -/
def sixRatio (S M : Finset P) : ℝ :=
  sSup ((fun m => sInf (sixLevels S M m)) '' (M : Set P)) / sixLow S M

/-- The levels of the chain `c0 = b, c1, ..., c_{k+1} = f1` of Lemma 5.2.31 (geometric with
ratio `|xa| / |xb|`), from below for Move All to SEC and from above for Move Walkers to SEC/3,
within the window `[radius / 3, radius]`. -/
def sixChainLevels (S M : Finset P) : Set ℝ :=
  ({u | ∃ i : ℕ, u = sixLow S M * sixRatio S M ^ i} ∪
      {u | ∃ i : ℕ, u = sixHigh S M / sixRatio S M ^ i}) ∩
    Set.Icc (radius S / 3) (radius S)

/-- The chain points on the rays of the movers. -/
def sixChainPts (S M : Finset P) : Set P :=
  {q | ∃ m ∈ M, ∃ l ∈ sixChainLevels S M,
    q = center S + (l / dist m (center S)) • (m - center S)}

/-- A finite set of points, or nothing. -/
def sixFinPts (X : Set P) : Finset P := if h : X.Finite then h.toFinset else ∅

/-- The union of a finite family of configurations, or nothing. -/
def sixFinSup (X : Set (Finset P)) : Finset P := if h : X.Finite then h.toFinset.sup id else ∅

/-- The n = 6 critical rule (Lemma 5.2.31, companion continuum), a function of the current
configuration: empty unless the selected cautious job has infinitely many Pre-regular radial
completions; then the still points, the non-companion completions, the Cautious-Move-reachable
completions and the chain points. -/
def sixRule (S : Finset P) : Finset P :=
  match cautiousJob stdWalker stdFinish S with
  | some (dir, M) =>
    if (radialCompletions S M).Finite then ∅
    else (S \ M) ∪ sixFinSup (sixNonCompanion S M) ∪ sixFinSup (sixLaggard S M dir) ∪
      sixFinPts (sixChainPts S M)
  | none => ∅

/-! ## Helpers: transport of the ingredients through a frame -/

/-- The frame map `F.toLocal` preserves affine combinations on a ray: the point `c + t • (x - c)` on the line through `c` and `x` is sent to `F.toLocal c + t • (F.toLocal x - F.toLocal c)`, with the same scalar `t`. No hypothesis on `F`, `c`, `x` or `t` is needed. -/
theorem sr_ray (F : Frame) (c x : P) (t : ℝ) :
    F.toLocal (c + t • (x - c)) = F.toLocal c + t • (F.toLocal x - F.toLocal c) := by
  have h := toLocal_sub' F (c + t • (x - c)) c
  rw [add_sub_cancel_left, map_smul, ← toLocal_sub'] at h
  rw [← h]
  abel

/-- Forward transport of `OnRay` along a frame: if `y` lies on the ray from `c` through `x`, then `F.toLocal y` lies on the ray from `F.toLocal c` through `F.toLocal x`, with the same witnessing scalar. This is the forward direction used in `sr_onRay`. -/
theorem sr_onRay_mp (F : Frame) {c x y : P} (h : OnRay c x y) :
    OnRay (F.toLocal c) (F.toLocal x) (F.toLocal y) := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, sr_ray F c x t⟩

/-- `OnRay` is preserved and reflected by a frame: `OnRay (F.toLocal c) (F.toLocal x) (F.toLocal y)` holds if and only if `OnRay c x y` holds. The reflection uses the same statement for `invFrame F`. -/
theorem sr_onRay (F : Frame) {c x y : P} :
    OnRay (F.toLocal c) (F.toLocal x) (F.toLocal y) ↔ OnRay c x y := by
  refine ⟨fun h => ?_, sr_onRay_mp F⟩
  have h' := sr_onRay_mp (invFrame F) h
  simpa only [invFrame_toLocal] using h'

/-- The point set of a marked supporting polygon is nonempty: if `IsMarkedSupporting T o ρ φ p`, then `T.card ≠ 0`. The proof uses the edge pair at index `0` supplied by the marked-supporting data. -/
theorem sr_card_ne {T : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ}
    (hM : IsMarkedSupporting T o ρ φ p) : T.card ≠ 0 := by
  intro h0
  have hE := (hM.2.2 0).1
  rw [Finset.card_eq_zero] at h0
  subst h0
  simp [EdgePair] at hE

/-- Forward transport of `OnMarkedEdge` along a frame: if the points of `A` lie on one marked edge of a supporting polygon of `T`, then the points of `A.image F.toLocal` lie on one marked edge of a supporting polygon of `T.image F.toLocal`. The new centre `F.toLocal o` and radius `F.scale * ρ` are given directly; `sr_card_ne` supplies the nonemptiness hypothesis of `marked_frame`, which gives the transported angles and edge index; the edge segments are transported by `seg_of_ends`. -/
theorem sr_ome_mp (F : Frame) {T A : Finset P} (h : OnMarkedEdge T A) :
    OnMarkedEdge (T.image F.toLocal) (A.image F.toLocal) := by
  obtain ⟨o, ρ, φ, p, j, hM, hA⟩ := h
  obtain ⟨φ', p', hM', hE⟩ := marked_frame F hM (sr_card_ne hM)
  obtain ⟨j', hj⟩ := hE j
  refine ⟨F.toLocal o, F.scale * ρ, φ', p', j', hM', ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
  rw [Finset.card_image_of_injective _ (frame_injective F), (seg_of_ends F hj).1]
  exact Set.mem_image_of_mem _ (hA w hw)

/-- `OnMarkedEdge` is preserved and reflected by a frame: `OnMarkedEdge (T.image F.toLocal) (A.image F.toLocal)` holds if and only if `OnMarkedEdge T A` holds. The reflection uses the same statement for `invFrame F`. -/
theorem sr_ome (F : Frame) {T A : Finset P} :
    OnMarkedEdge (T.image F.toLocal) (A.image F.toLocal) ↔ OnMarkedEdge T A := by
  refine ⟨fun h => ?_, sr_ome_mp F⟩
  have h' := sr_ome_mp (invFrame F) h
  rwa [image_invFrame, image_invFrame] at h'

/-- Set difference commutes with the injective frame image: the points of `T.image F.toLocal` outside `S.image F.toLocal \ M.image F.toLocal` are exactly the frame images of the points of `T \ (S \ M)`. Injectivity of `F.toLocal` is used for both differences. -/
theorem sr_moved (F : Frame) (T S M : Finset P) :
    T.image F.toLocal \ (S.image F.toLocal \ M.image F.toLocal) =
      (T \ (S \ M)).image F.toLocal := by
  rw [Finset.image_sdiff _ _ (frame_injective F), Finset.image_sdiff _ _ (frame_injective F)]

/-- The non-companion radial completions transport through a frame: for `hS : S.Nonempty`, `sixNonCompanion (S.image F.toLocal) (M.image F.toLocal)` equals the image under `T ↦ T.image F.toLocal` of `sixNonCompanion S M`. Radial completions are transported by `pcrit_rc_frame` and the moved-point set by `sr_moved`; the `¬ OnMarkedEdge` condition is transported by `sr_ome`. -/
theorem sr_nc_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    sixNonCompanion (S.image F.toLocal) (M.image F.toLocal) =
      (fun T => T.image F.toLocal) '' sixNonCompanion S M := by
  ext T'
  constructor
  · rintro ⟨hrc, hne⟩
    rw [pcrit_rc_frame F hS M] at hrc
    obtain ⟨T, hT, rfl⟩ := hrc
    refine ⟨T, ⟨hT, fun h => hne ?_⟩, rfl⟩
    rw [sr_moved]
    exact sr_ome_mp F h
  · rintro ⟨T, ⟨hT, hne⟩, rfl⟩
    refine ⟨pcrit_rc_frame_mp F hS hT, fun h => hne ?_⟩
    rw [sr_moved] at h
    exact (sr_ome F).1 h

/-- The companion radial completions transport through a frame: for `hS : S.Nonempty`, `sixCompanion (S.image F.toLocal) (M.image F.toLocal)` equals the image under `T ↦ T.image F.toLocal` of `sixCompanion S M`. Radial completions are transported by `pcrit_rc_frame` and the moved-point set by `sr_moved`; the `OnMarkedEdge` condition is transported by `sr_ome`. -/
theorem sr_comp_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    sixCompanion (S.image F.toLocal) (M.image F.toLocal) =
      (fun T => T.image F.toLocal) '' sixCompanion S M := by
  ext T'
  constructor
  · rintro ⟨hrc, hne⟩
    rw [pcrit_rc_frame F hS M] at hrc
    obtain ⟨T, hT, rfl⟩ := hrc
    refine ⟨T, ⟨hT, ?_⟩, rfl⟩
    rw [sr_moved] at hne
    exact (sr_ome F).1 hne
  · rintro ⟨T, ⟨hT, hne⟩, rfl⟩
    refine ⟨pcrit_rc_frame_mp F hS hT, ?_⟩
    rw [sr_moved]
    exact sr_ome_mp F hne

/-- Forward transport of a laggard completion along a frame: for `hS : S.Nonempty`, if `T ∈ sixLaggard S M dir`, then `T.image F.toLocal ∈ sixLaggard (S.image F.toLocal) (M.image F.toLocal) dir`. The witnessing displacement is conjugated by `F`, the centre is transported by `center_frame`, and all distances are scaled by `F.scale`, preserving the `dir`-dependent ordering and strictness conditions. -/
theorem sr_lag_mp (F : Frame) {S M T : Finset P} (hS : S.Nonempty) {dir : Bool}
    (hT : T ∈ sixLaggard S M dir) :
    T.image F.toLocal ∈ sixLaggard (S.image F.toLocal) (M.image F.toLocal) dir := by
  obtain ⟨hrc, g, rfl, hoff, hon⟩ := hT
  refine ⟨pcrit_rc_frame_mp F hS hrc, fun y => F.toLocal (g (F.toGlobal y)), ?_, ?_, ?_⟩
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
    obtain ⟨hray, hmv⟩ := hon x hx
    simp only [Frame.toGlobal_toLocal, center_frame F hS]
    refine ⟨sr_onRay_mp F hray, fun hne => ?_⟩
    have hne' : g x ≠ x := fun h => hne (by rw [h])
    have key := hmv hne'
    have hs := F.scale_pos
    simp only [Finset.forall_mem_image, Finset.exists_mem_image, frame_dist]
    cases dir
    · rw [ite_eq_right Bool.false_ne_true] at key ⊢
      obtain ⟨h1, h2, y, hy, h3⟩ := key
      exact ⟨fun z hz => mul_le_mul_of_nonneg_left (h1 z hz) hs.le,
        mul_lt_mul_of_pos_left h2 hs, y, hy, mul_le_mul_of_nonneg_left h3 hs.le⟩
    · rw [ite_eq_left rfl] at key ⊢
      obtain ⟨h1, h2, y, hy, h3⟩ := key
      exact ⟨fun z hz => mul_le_mul_of_nonneg_left (h1 z hz) hs.le,
        mul_lt_mul_of_pos_left h2 hs, y, hy, mul_le_mul_of_nonneg_left h3 hs.le⟩

/-- The laggard radial completions transport through a frame: for `hS : S.Nonempty`, `sixLaggard (S.image F.toLocal) (M.image F.toLocal) dir` equals the image under `T ↦ T.image F.toLocal` of `sixLaggard S M dir`. The inclusion of the left side in the image applies `sr_lag_mp` to `invFrame F`; the inclusion of the image in the left side is `sr_lag_mp F`. -/
theorem sr_lag_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) (dir : Bool) :
    sixLaggard (S.image F.toLocal) (M.image F.toLocal) dir =
      (fun T => T.image F.toLocal) '' sixLaggard S M dir := by
  ext T'
  constructor
  · intro h
    have h2 := sr_lag_mp (invFrame F) (hS.image F.toLocal) h
    rw [image_invFrame, image_invFrame] at h2
    refine ⟨_, h2, ?_⟩
    show (T'.image (invFrame F).toLocal).image F.toLocal = T'
    rw [Finset.image_image, show F.toLocal ∘ (invFrame F).toLocal = id from
      funext (toLocal_invFrame F), Finset.image_id]
  · rintro ⟨T, hT, rfl⟩
    exact sr_lag_mp F hS hT

/-- The mover levels transport through a frame up to scaling: for `hS : S.Nonempty`, `sixLevels (S.image F.toLocal) (M.image F.toLocal) (F.toLocal m)` equals the image under `u ↦ F.scale * u` of `sixLevels S M m`. Companion completions are transported by `sr_comp_frame`, the moved-point set by `sr_moved`, rays by `sr_onRay`, and distances by `frame_dist`. -/
theorem sr_levels_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) (m : P) :
    sixLevels (S.image F.toLocal) (M.image F.toLocal) (F.toLocal m) =
      (fun u => F.scale * u) '' sixLevels S M m := by
  ext u'
  constructor
  · rintro ⟨T', hT', p', hp', hpc, hray, rfl⟩
    rw [sr_comp_frame F hS M] at hT'
    obtain ⟨T, hT, rfl⟩ := hT'
    rw [sr_moved] at hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    rw [center_frame F hS] at hpc hray ⊢
    refine ⟨dist p (center S), ⟨T, hT, p, hp, fun h => hpc (by rw [h]),
      (sr_onRay F).1 hray, rfl⟩, ?_⟩
    rw [frame_dist]
  · rintro ⟨u, ⟨T, hT, p, hp, hpc, hray, rfl⟩, rfl⟩
    refine ⟨T.image F.toLocal, ?_, F.toLocal p, ?_, ?_, ?_, ?_⟩
    · rw [sr_comp_frame F hS M]
      exact ⟨T, hT, rfl⟩
    · rw [sr_moved]
      exact Finset.mem_image_of_mem _ hp
    · rw [center_frame F hS]
      exact fun h => hpc (frame_injective F h)
    · rw [center_frame F hS]
      exact sr_onRay_mp F hray
    · rw [center_frame F hS, frame_dist]

open Pointwise in
theorem sr_sInf (F : Frame) (X : Set ℝ) :
    sInf ((fun u => F.scale * u) '' X) = F.scale * sInf X := by
  show sInf ((fun u => F.scale • u) '' X) = F.scale • sInf X
  rw [Set.image_smul, Real.sInf_smul_of_nonneg F.scale_pos.le]

open Pointwise in
theorem sr_sSup (F : Frame) (X : Set ℝ) :
    sSup ((fun u => F.scale * u) '' X) = F.scale * sSup X := by
  show sSup ((fun u => F.scale • u) '' X) = F.scale • sSup X
  rw [Set.image_smul, Real.sSup_smul_of_nonneg F.scale_pos.le]

theorem sr_img (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) (Φ : Set ℝ → ℝ)
    (hΦ : ∀ X, Φ ((fun u => F.scale * u) '' X) = F.scale * Φ X) :
    (fun m => Φ (sixLevels (S.image F.toLocal) (M.image F.toLocal) m)) '' ↑(M.image F.toLocal) =
      (fun u => F.scale * u) '' ((fun m => Φ (sixLevels S M m)) '' ↑M) := by
  rw [Finset.coe_image, Set.image_image, Set.image_image]
  refine Set.image_congr ?_
  intro m _
  simp only [sr_levels_frame F hS M m, hΦ]

theorem sr_low (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    sixLow (S.image F.toLocal) (M.image F.toLocal) = F.scale * sixLow S M := by
  unfold sixLow
  rw [sr_img F hS M sInf (sr_sInf F), sr_sInf]

theorem sr_high (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    sixHigh (S.image F.toLocal) (M.image F.toLocal) = F.scale * sixHigh S M := by
  unfold sixHigh
  rw [sr_img F hS M sSup (sr_sSup F), sr_sSup]

theorem sr_ratio (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    sixRatio (S.image F.toLocal) (M.image F.toLocal) = sixRatio S M := by
  unfold sixRatio
  rw [sr_img F hS M sInf (sr_sInf F), sr_sSup, sr_low F hS M,
    mul_div_mul_left _ _ F.scale_pos.ne']

theorem sr_chain_iff (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) (u : ℝ) :
    F.scale * u ∈ sixChainLevels (S.image F.toLocal) (M.image F.toLocal) ↔
      u ∈ sixChainLevels S M := by
  have hs := F.scale_pos
  have e1 : ∀ i : ℕ, (F.scale * u = F.scale * sixLow S M * sixRatio S M ^ i ↔
      u = sixLow S M * sixRatio S M ^ i) := fun i => by
    rw [mul_assoc]
    exact mul_right_inj' hs.ne'
  have e2 : ∀ i : ℕ, (F.scale * u = F.scale * sixHigh S M / sixRatio S M ^ i ↔
      u = sixHigh S M / sixRatio S M ^ i) := fun i => by
    rw [mul_div_assoc]
    exact mul_right_inj' hs.ne'
  have e3 : F.scale * radius S / 3 ≤ F.scale * u ↔ radius S / 3 ≤ u := by
    rw [mul_div_assoc]
    exact ⟨fun h => le_of_mul_le_mul_left h hs, fun h => mul_le_mul_of_nonneg_left h hs.le⟩
  have e4 : F.scale * u ≤ F.scale * radius S ↔ u ≤ radius S :=
    ⟨fun h => le_of_mul_le_mul_left h hs, fun h => mul_le_mul_of_nonneg_left h hs.le⟩
  unfold sixChainLevels
  rw [sr_low F hS M, sr_high F hS M, sr_ratio F hS M, radius_frame F hS]
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, e1, e2, e3, e4]

theorem sr_chain_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    sixChainLevels (S.image F.toLocal) (M.image F.toLocal) =
      (fun u => F.scale * u) '' sixChainLevels S M := by
  have hs0 := F.scale_pos.ne'
  ext v
  constructor
  · intro h
    have e : F.scale * (v / F.scale) = v := by field_simp
    refine ⟨v / F.scale, (sr_chain_iff F hS M _).1 ?_, e⟩
    rwa [e]
  · rintro ⟨u, hu, rfl⟩
    exact (sr_chain_iff F hS M u).2 hu

theorem sr_pts_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    sixChainPts (S.image F.toLocal) (M.image F.toLocal) = F.toLocal '' sixChainPts S M := by
  have hs0 := F.scale_pos.ne'
  ext q'
  constructor
  · rintro ⟨m', hm', l', hl', rfl⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
    rw [sr_chain_frame F hS M] at hl'
    obtain ⟨l, hl, rfl⟩ := hl'
    refine ⟨_, ⟨m, hm, l, hl, rfl⟩, ?_⟩
    rw [sr_ray, center_frame F hS, frame_dist, mul_div_mul_left _ _ hs0]
  · rintro ⟨q, ⟨m, hm, l, hl, rfl⟩, rfl⟩
    refine ⟨F.toLocal m, Finset.mem_image_of_mem _ hm, F.scale * l, ?_, ?_⟩
    · rw [sr_chain_frame F hS M]
      exact ⟨l, hl, rfl⟩
    · rw [sr_ray, center_frame F hS, frame_dist, mul_div_mul_left _ _ hs0]

theorem sr_finSup_frame (F : Frame) (X : Set (Finset P)) :
    sixFinSup ((fun T => T.image F.toLocal) '' X) = (sixFinSup X).image F.toLocal := by
  unfold sixFinSup
  have hinj : Set.InjOn (fun T : Finset P => T.image F.toLocal) X :=
    (Finset.image_injective (frame_injective F)).injOn
  by_cases h : X.Finite
  · rw [dite_eq_left (h.image _), dite_eq_left h]
    ext y
    rw [Finset.mem_sup, Finset.mem_image]
    constructor
    · rintro ⟨T', hT', hy⟩
      obtain ⟨T, hT, rfl⟩ := (Set.Finite.mem_toFinset _).1 hT'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, Finset.mem_sup.2 ⟨T, (Set.Finite.mem_toFinset _).2 hT, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨T, hT, hxT⟩ := Finset.mem_sup.1 hx
      exact ⟨T.image F.toLocal, (Set.Finite.mem_toFinset _).2
        ⟨T, (Set.Finite.mem_toFinset _).1 hT, rfl⟩, Finset.mem_image_of_mem _ hxT⟩
  · rw [dite_eq_right (mt (Set.finite_image_iff hinj).1 h), dite_eq_right h, Finset.image_empty]

theorem sr_finPts_frame (F : Frame) (X : Set P) :
    sixFinPts (F.toLocal '' X) = (sixFinPts X).image F.toLocal := by
  unfold sixFinPts
  by_cases h : X.Finite
  · rw [dite_eq_left (h.image _), dite_eq_left h]
    ext y
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_image]
  · rw [dite_eq_right (mt (Set.finite_image_iff (frame_injective F).injOn).1 h), dite_eq_right h,
      Finset.image_empty]

theorem sr_of_job {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) :
    sixRule S = if (radialCompletions S M).Finite then ∅
      else (S \ M) ∪ sixFinSup (sixNonCompanion S M) ∪ sixFinSup (sixLaggard S M dir) ∪
        sixFinPts (sixChainPts S M) := by
  unfold sixRule
  rw [h]

theorem sr_of_none {S : Finset P} (h : cautiousJob stdWalker stdFinish S = none) :
    sixRule S = ∅ := by
  unfold sixRule
  rw [h]

theorem sr_nil : sixRule ∅ = ∅ := by
  rcases hj : cautiousJob stdWalker stdFinish (∅ : Finset P) with _ | ⟨dir, M⟩
  · exact sr_of_none hj
  · rw [sr_of_job hj, ite_eq_left]
    refine Set.finite_empty.subset fun T hT => ?_
    obtain ⟨hpre, g, -, rfl, -⟩ := hT
    exact absurd hpre.1 (by simp)

theorem sr_rc_fin (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    (radialCompletions (S.image F.toLocal) (M.image F.toLocal)).Finite ↔
      (radialCompletions S M).Finite := by
  rw [pcrit_rc_frame F hS M]
  exact Set.finite_image_iff (Finset.image_injective (frame_injective F)).injOn

/-- `sixRule` commutes with similarities on class-4 non-Co-radial sets. -/
theorem sixRule_frame (F : Frame) (S : Finset P) (hC : ¬ IsCoRadial S) (h4 : ucfClass S = 4) :
    sixRule (S.image F.toLocal) = (sixRule S).image F.toLocal := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.image_empty, sr_nil, Finset.image_empty]
  rcases hj : cautiousJob stdWalker stdFinish S with _ | ⟨dir, M⟩
  · have h' : cautiousJob stdWalker stdFinish (S.image F.toLocal) = none := by
      rw [pcrit_job_frame F hS, hj]
      rfl
    rw [sr_of_none h', sr_of_none hj, Finset.image_empty]
  · have h' : cautiousJob stdWalker stdFinish (S.image F.toLocal) =
        some (dir, M.image F.toLocal) := by
      rw [pcrit_job_frame F hS, hj]
      rfl
    rw [sr_of_job h', sr_of_job hj]
    by_cases hf : (radialCompletions S M).Finite
    · rw [ite_eq_left ((sr_rc_fin F hS M).2 hf), ite_eq_left hf, Finset.image_empty]
    · rw [ite_eq_right (mt (sr_rc_fin F hS M).1 hf), ite_eq_right hf, Finset.image_union,
        Finset.image_union, Finset.image_union, Finset.image_sdiff _ _ (frame_injective F),
        sr_nc_frame F hS M, sr_lag_frame F hS M dir, sr_finSup_frame, sr_finSup_frame,
        sr_pts_frame F hS M, sr_finPts_frame]

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
