module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularIntercept
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupPcritJobFrame
public import MobilityMatters.Survey.UniformCircleFormation.Shared.PcritRcEqCommon
public import MobilityMatters.Survey.UniformCircleFormation.Shared.PcritTrackCommon

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the radial-completion critical rule (class-neutral)

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 Procedure Cautious Move pp. 33-34,
§5.1 pp. 37-40 (Thm 5.1.2: a formable Pre-regular configuration taken as critical points).
Subtask of #1111 (#1091). Class-neutral: also usable by #1110 (Periodic, same reduction).

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.1.2 critical set = the formable Pre-regular configurations | `radialRule` | DEFINITION |
| similarity invariance | `radialRule_frame` | PROVED |
| disk, rays and non-movers kept along a cautious prefix | `radialCompletions_prefix` | PROVED |
| §4.2.1: one event step of a cautious move stays on the tracks | `radialCompletions_step` | PROVED |

Proofs. `rad_job_frame`: the cautious job of Algorithm UCF commutes with similarities
(`walkerEquivariant_stdWalker`, `finishEquivariant_stdFinish` and the `*_frame` lemmas);
`rad_rc_frame`: the radial completions of the image are the images of the radial completions;
the finite union transfers (`rad_of_frame`). Along a `CautiousPrefix` the centre, radius and
non-movers are kept and a mover stays on its ray (equal footprints, `rad_ray`), so relabelling the
robots gives the same completions (`rad_rc_eq`). The step: by the event facts of
`AsyncPreRegularIntercept` (`icv_look`, `icv_other`, `icv_dest_segment_spec`) every robot stays on
the segment from its start position to its track endpoint (`rad_track`); a cautious job has no point
strictly inside `SED/3` (`icv_job_facts`), so both directions stay in the window `[R/3, R]`
(`rad_window`). The lemmas `rad_job_frame`, `rad_rc_frame_mp`, `rad_ray`, `rad_window` are thin applications of the
`pcrit_*` lemmas of `Shared/DupPcritJobFrame`, shared with `AsyncPreRegularCoverPeriodicCrit` (#1110).
Axioms: propext, Classical.choice, Quot.sound (plus those of the imported #1120 stubs, if any).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The cautious job selected by Algorithm UCF commutes with similarities. -/
theorem rad_job_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) :
    cautiousJob stdWalker stdFinish (S.image F.toLocal) =
      (cautiousJob stdWalker stdFinish S).map (fun o => (o.1, o.2.image F.toLocal)) := pcrit_job_frame F hS

/-- A radial completion is preserved by a frame. Given `hS : S.Nonempty` and `hT : T ∈ radialCompletions S M`, the image `T.image F.toLocal` lies in `radialCompletions (S.image F.toLocal) (M.image F.toLocal)`: the transported witness keeps points outside `M.image F.toLocal` fixed and moves each point of `M.image F.toLocal` along its ray from the frame image of the centre of `S`, with distances scaled by `F.scale_pos` and hence still in the corresponding `[radius / 3, radius]` window. -/
theorem rad_rc_frame_mp (F : Frame) {S M T : Finset P} (hS : S.Nonempty)
    (hT : T ∈ radialCompletions S M) :
    T.image F.toLocal ∈ radialCompletions (S.image F.toLocal) (M.image F.toLocal) := pcrit_rc_frame_mp F hS hT

/-- The radial completions of the frame image are exactly the frame images of the radial completions. For `hS : S.Nonempty`, `radialCompletions (S.image F.toLocal) (M.image F.toLocal)` equals the image of `radialCompletions S M` under `T ↦ T.image F.toLocal`. Thin application of the shared `pcrit_rc_frame`. -/
theorem rad_rc_frame (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) :
    radialCompletions (S.image F.toLocal) (M.image F.toLocal) =
      (fun T => T.image F.toLocal) '' radialCompletions S M := pcrit_rc_frame F hS M

/-- Relabelling of positions: `a i ↦ b i` (other points are fixed). -/
def radRe {n : ℕ} (a b : Fin n → P) (x : P) : P := pcritRe a b x

/-- Relabelling sends a position occupied by robot `i` to that robot's new position (thin application of `pcritRe_apply`). -/
theorem radRe_apply {n : ℕ} {a : Fin n → P} (ha : Function.Injective a) (b : Fin n → P)
    (i : Fin n) : radRe a b (a i) = b i := pcritRe_apply ha b i

/-- Relabelling the robots along their rays does not create new radial completions (thin application of `pcrit_rc_sub`). -/
theorem rad_rc_sub {n : ℕ} {a b : Fin n → P} (hb : Function.Injective b)
    (ha : Function.Injective a) (movers : Finset (Fin n))
    (hc : center (Finset.univ.image b) = center (Finset.univ.image a))
    (hR : radius (Finset.univ.image b) = radius (Finset.univ.image a))
    (hst : ∀ i ∉ movers, b i = a i)
    (hray : ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
      b i - center (Finset.univ.image a) = κ • (a i - center (Finset.univ.image a))) :
    radialCompletions (Finset.univ.image b) (movers.image b) ⊆
      radialCompletions (Finset.univ.image a) (movers.image a) :=
  pcrit_rc_sub hb ha movers hc hR hst hray

/-- Relabelling robots along their rays, with the same centre and radius, gives the same radial completions (thin application of `pcrit_rc_eq`). -/
theorem rad_rc_eq {n : ℕ} {a b : Fin n → P} (hb : Function.Injective b)
    (ha : Function.Injective a) (movers : Finset (Fin n))
    (hc : center (Finset.univ.image b) = center (Finset.univ.image a))
    (hR : radius (Finset.univ.image b) = radius (Finset.univ.image a))
    (hst : ∀ i ∉ movers, b i = a i)
    (hray : ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
      b i - center (Finset.univ.image a) = κ • (a i - center (Finset.univ.image a))) :
    radialCompletions (Finset.univ.image b) (movers.image b) =
      radialCompletions (Finset.univ.image a) (movers.image a) :=
  pcrit_rc_eq hb ha movers hc hR hst hray

/-- A configuration whose non-movers stayed and whose movers lie on their rays in `[R/3, R]` is a
radial completion (when it is Pre-regular). -/
theorem rad_mem_rc {n : ℕ} {a b : Fin n → P} (ha : Function.Injective a)
    (hb : Function.Injective b) (movers : Finset (Fin n)) (hst : ∀ i ∉ movers, b i = a i)
    (hray : ∀ i ∈ movers, ∃ κ : ℝ, 0 < κ ∧
      b i - center (Finset.univ.image a) = κ • (a i - center (Finset.univ.image a)) ∧
      radius (Finset.univ.image a) / 3 ≤ dist (b i) (center (Finset.univ.image a)) ∧
      dist (b i) (center (Finset.univ.image a)) ≤ radius (Finset.univ.image a))
    (hpre : IsPreRegular (Finset.univ.image b)) :
    Finset.univ.image b ∈ radialCompletions (Finset.univ.image a) (movers.image a) := by
  simp only [radialCompletions, Set.mem_ofPred_eq]
  have hφ : ∀ i, radRe a b (a i) = b i := radRe_apply ha b
  refine ⟨hpre, radRe a b, ?_, ?_, ?_, ?_⟩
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

/-- A mover stays on its initial ray (as `bi_ray` of `AsyncPreRegularCoverBi`). -/
theorem rad_ray {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) {i : Fin n} (hi : i ∈ movers) :
    ∃ κ : ℝ, 0 < κ ∧
      r.posAt s i - center (cfgAt r start) = κ • (r.posAt start i - center (cfgAt r start)) := pcrit_ray hP h1 h2 hi

/-- The window of a cautious move. `dir = true` (Move All to SEC): from `d ∈ [R/3, R]` outwards
to `R`; `dir = false` (Move Walkers to SEC/3): from `d` inwards to `R/3`. Both stay in
`[R/3, R]`. -/
theorem rad_window {dir : Bool} {s R R' d L : ℝ} (hs : s = if dir then 1 else -1)
    (hR' : R' = if dir then R else R / 3) (h1 : R / 3 ≤ d) (h2 : d ≤ R)
    (hA : s * d ≤ s * L) (hB : s * L ≤ s * R') : R / 3 ≤ L ∧ L ≤ R := pcrit_window hs hR' h1 h2 hA hB

/-- The configuration after one more event: the non-movers did not move, and every mover lies on
its ray from the centre at a distance in `[R/3, R]` (as in `intercept_of_cover`). -/
theorem rad_track {n : ℕ} (hn : 5 < n) {Cr : CritRule} {tg : View .none → P}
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

/-- The finite union of a family of sets (empty when the family is infinite). -/
def radOf (A : Set (Finset P)) : Finset P :=
  if h : A.Finite then h.toFinset.sup id else ∅

/-- The finite union `radOf` commutes with a frame. For every family `A` of position sets, `radOf ((fun T => T.image F.toLocal) '' A) = (radOf A).image F.toLocal`: when `A` is finite the union of the images is the image of the union, and when `A` is infinite both sides are `∅`. -/
theorem rad_of_frame (F : Frame) (A : Set (Finset P)) :
    radOf ((fun T => T.image F.toLocal) '' A) = (radOf A).image F.toLocal := by
  unfold radOf
  by_cases h : A.Finite
  · have h' : ((fun T => T.image F.toLocal) '' A).Finite := h.image _
    rw [dite_eq_left h', dite_eq_left h]
    ext y
    rw [Finset.mem_image]
    simp only [Finset.mem_sup, Set.Finite.mem_toFinset, id_eq]
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, ⟨T, hT, hx⟩, rfl⟩
    · rintro ⟨x, ⟨T, hT, hx⟩, rfl⟩
      exact ⟨_, ⟨T, hT, rfl⟩, Finset.mem_image_of_mem _ hx⟩
  · have h' : ¬ ((fun T => T.image F.toLocal) '' A).Finite := fun h' =>
      h (Set.Finite.of_finite_image h'
        (Finset.image_injective (frame_injective F)).injOn)
    rw [dite_eq_right h', dite_eq_right h, Finset.image_empty]

/-- The empty starting set has no radial completions, so their finite union is empty: `radOf (radialCompletions ∅ M) = ∅` for every `M`. In the finite case every completion `T` of `∅` is the image of `∅` under its witness, hence `∅` itself. -/
theorem rad_of_nil (M : Finset P) : radOf (radialCompletions ∅ M) = ∅ := by
  unfold radOf
  split_ifs with h
  · refine (Finset.sup_eq_bot_iff _ _).2 ?_
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    simp only [radialCompletions, Set.mem_ofPred_eq] at hT
    obtain ⟨-, g, -, rfl, -⟩ := hT
    exact Finset.image_empty g
  · rfl

def radialRule (S : Finset P) : Finset P :=
  match cautiousJob stdWalker stdFinish S with
  | some (_, M) => if h : (radialCompletions S M).Finite then h.toFinset.sup id else ∅
  | none => ∅

/-- The radial-completion critical rule is similarity invariant away from the co-radial case. If `hC : ¬ IsCoRadial S`, then `radialRule (S.image F.toLocal) = (radialRule S).image F.toLocal`: the cautious job commutes with `F` (`rad_job_frame`), the radial completions of the image are the images of the radial completions (`rad_rc_frame`), and `radOf` commutes with the frame (`rad_of_frame`); the empty set is handled separately. -/
theorem radialRule_frame (F : Frame) (S : Finset P) (hC : ¬ IsCoRadial S) :
    radialRule (S.image F.toLocal) = (radialRule S).image F.toLocal := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.image_empty]
    have h0 : radialRule ∅ = ∅ := by
      unfold radialRule
      cases cautiousJob stdWalker stdFinish ∅ with
      | none => rfl
      | some o => exact rad_of_nil o.2
    rw [h0, Finset.image_empty]
  unfold radialRule
  rw [rad_job_frame F hS]
  cases cautiousJob stdWalker stdFinish S with
  | none => exact (Finset.image_empty _).symm
  | some o =>
    show radOf (radialCompletions (S.image F.toLocal) (o.2.image F.toLocal)) =
      (radOf (radialCompletions S o.2)).image F.toLocal
    rw [rad_rc_frame F hS o.2]
    exact rad_of_frame F _

/-- Along a cautious prefix the radial completions do not change. If `hP : CautiousPrefix stdWalker stdFinish r start t dir movers`, positions are injective up to `t` (`hI`), and `start ≤ s ≤ t`, then `radialCompletions (cfgAt r s) (movers.image (r.posAt s)) = radialCompletions (cfgAt r start) (movers.image (r.posAt start))`. The prefix keeps the centre and radius fixed, keeps non-movers in place, and keeps each mover on its initial ray (`rad_ray`), so this is `rad_rc_eq`. -/
theorem radialCompletions_prefix {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {start t : ℕ} {dir : Bool}
    {movers : Finset (Fin n)} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t, Function.Injective (r.posAt s)) {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) :
    radialCompletions (cfgAt r s) (movers.image (r.posAt s)) =
      radialCompletions (cfgAt r start) (movers.image (r.posAt start)) := by
  have hPs := hP.2 s h1 h2
  dsimp only at hPs
  obtain ⟨-, hcen, hrad, -, hstill⟩ := hPs
  exact rad_rc_eq (hI s h2) (hI start (h1.trans h2)) movers hcen hrad hstill
    fun i hi => rad_ray hP h1 h2 hi

/-- One event step past a cautious prefix lands in the radial completions of any earlier time in the prefix. Given `hn : 5 < n`, a generated specification `hG : GenSpec tg stdWalker stdFinish Cr`, a run `r` frozen at `start`, `hP : CautiousPrefix stdWalker stdFinish r start t dir movers`, injectivity of positions up to `t + 1` (`hI`), Pre-regularity of the new configuration (`hR : IsPreRegular (cfgAt r (t + 1))`), and `start ≤ s ≤ t`, the conclusion is `cfgAt r (t + 1) ∈ radialCompletions (cfgAt r s) (movers.image (r.posAt s))`: the prefix invariance reduces this to `start`, and `rad_track` gives the non-mover and ray/window facts used by `rad_mem_rc`. -/
theorem radialCompletions_step {n : ℕ} (hn : 5 < n) {Cr : CritRule} {tg : View .none → P}
    (hG : GenSpec tg stdWalker stdFinish Cr) (r : PlaneEventRun axes_async (localAlgo n tg))
    {start t : ℕ} {dir : Bool} {movers : Finset (Fin n)} (hF : FrozenAt r start)
    (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s)) (hR : IsPreRegular (cfgAt r (t + 1)))
    {s : ℕ} (h1 : start ≤ s) (h2 : s ≤ t) :
    cfgAt r (t + 1) ∈ radialCompletions (cfgAt r s) (movers.image (r.posAt s)) := by
  have hIt : ∀ u ≤ t, Function.Injective (r.posAt u) := fun u hu => hI u (by omega)
  rw [radialCompletions_prefix hP hIt h1 h2]
  obtain ⟨hst, hray⟩ := rad_track hn hG r hF hP hI
  exact rad_mem_rc (hI start (by omega)) (hI (t + 1) le_rfl) movers hst hray hR

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
