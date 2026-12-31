module

public import MobilityMatters.Formalization.Bound.PatternFormation.OpaqueObliviousCompass
public import MobilityMatters.Survey.PatternFormation.ExecutionAssumptions
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# Opaque oblivious robots with a compass: the impossibility rows (hub task #934)

The three rows of the variant "Opaque oblivious robots, ASYNC, compass", each stated as its bound
statement in `MobilityMatters.Formalization.Bound.PatternFormation.OpaqueObliviousCompass`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Bose2021Opaque] Thm 1 (§4, arXiv v4 p.7), teams `n = 3k + 2`, `k > 1` | `obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0` | PROVED |
| survey colour optimality "impossible (needs lights)", from Thm 1 | `obligation_optimal_colours_opaque_oblivious_compass` | PROVED |
| survey time optimality "impossible", from Thm 1 | `obligation_optimal_time_opaque_oblivious_compass` | PROVED |

All three rows are the same `QuestionT` on the team class `8 ≤ n ∧ n % 3 = 2`: no team-free
program of the model solves every admitted instance of the class.  This is **weaker than Thm 1**,
which gives a failing instance for every `n = 3k + 2`, `k > 1`; the proof exhibits one for
`n = 8` (`k = 2`), which suffices for the `QuestionT`.

**The proof** follows the source's (p.7, Fig. 1).  The pattern `patP` has the abscissae
`0, 2, 3, 4, 6, 7, 8, 10` on a line (the source's `P` for `k = 2`).  If a program `u` fails on
the instance that starts at `patP`, done.  Otherwise its FSYNC run with the home frames
(`Scope.homeExec`; an admitted ASYNC event run by `Compose.Parts.eventAdmitted_wrun`) stops at a
configuration `C` similar to `patP` (`home_terminating`); a similarity of the plane is affine
(`Isometry.affineIsometryOfStrictConvexSpace`), so `C` lies on a line with the pattern's
abscissae (`line_of_similar`), and every robot of `C` computes its own point (`hstay`).  The
start `C₀` of the source, built on the same line with abscissae `0, 2, 3, 4, 5, 6, 7, 9`, gives
each robot the sight of some robot of `C` (opaque robots on a line see their neighbours only:
`seesOpaque_line`, `offsets_match`), so its home run never moves (`hconst`), and `C₀` is not
similar to `patP` (least gap `1` in both, diameter `9` against `10`: `not_similar_line`).

**Model notes.**  Both runs use the home frames (origin at the robot, both axes and the unit
agreed), which every frame group of the engine admits.  The model's goal (`GoalTerminating`, set
patterns) has no collision-freedom or uniform-colour clause, so the impossibility here is about a
weaker goal than the source's, i.e. a stronger impossibility.  Movement is the model's
`.nonRigid 1`; the failing run moves no robot, and the home adversary lets every move reach its
destination, so the argument is the same under rigid moves.
-/

namespace MobilityMatters.Survey.PatternFormation.Rows.OpaqueObliviousCompassRemaining

open MobilityMatters MobilityMatters.Common MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.PatternFormation.Models
open MobilityMatters.Survey.PatternFormation.Scope (homeFrame homeAdv homeConf homeExec
  homeFrame_mem_meaning)

noncomputable section

/-! ## 1. The pattern and the start on a line, in integer abscissae (k = 2, n = 8) -/

/-- The abscissae of the pattern of [Bose2021Opaque] Thm 1 for `k = 2`. -/
def xs : Fin 8 → ℤ := ![0, 2, 3, 4, 6, 7, 8, 10]

/-- The abscissae of the start `C₀` of [Bose2021Opaque] Thm 1 for `k = 2`. -/
def qs : Fin 8 → ℤ := ![0, 2, 3, 4, 5, 6, 7, 9]

/-- The robot of the pattern whose view the robot `j` of `C₀` has. -/
def match8 : Fin 8 → Fin 8 := ![0, 1, 2, 2, 2, 2, 3, 7]

/-- On a line with abscissae `s`, robot `i` sees robot `j`: no robot strictly between. -/
def LineSees (s : Fin 8 → ℤ) (i j : Fin 8) : Prop :=
  j ≠ i ∧ ∀ l, l ≠ i → l ≠ j → ¬ (min (s i) (s j) < s l ∧ s l < max (s i) (s j))

instance (s : Fin 8 → ℤ) (i j : Fin 8) : Decidable (LineSees s i j) := by
  unfold LineSees; infer_instance

/-- The offsets of the robots that robot `i` sees on the line. -/
def offsets (s : Fin 8 → ℤ) (i : Fin 8) : Finset ℤ :=
  (Finset.univ.filter (LineSees s i)).image (fun j => s j - s i)

/-- The pattern abscissae `xs` are pairwise distinct: the eight values `0, 2, 3, 4, 6, 7, 8, 10` are all different, so `xs` is injective. -/
theorem xs_injective : Function.Injective xs := by decide

/-- The start abscissae `qs` are pairwise distinct: the eight values `0, 2, 3, 4, 5, 6, 7, 9` are all different, so `qs` is injective. -/
theorem qs_injective : Function.Injective qs := by decide

/-- **The views of `C₀` are views of the pattern** ([Bose2021Opaque] Thm 1, p.7). -/
theorem offsets_match : ∀ j, offsets qs j = offsets xs (match8 j) := by decide

/-- Reindexing the abscissae by a permutation `π` reindexes the visible offsets the same way: the offsets seen by robot `i` on the line with abscissae `s ∘ π` are exactly the offsets seen by robot `π i` on the line with abscissae `s`. This is because `LineSees` is preserved under relabelling by `π`. -/
theorem offsets_comp (s : Fin 8 → ℤ) (π : Equiv.Perm (Fin 8)) (i : Fin 8) :
    offsets (s ∘ π) i = offsets s (π i) := by
  ext d
  simp only [offsets, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, LineSees,
    Function.comp]
  constructor
  · rintro ⟨j, ⟨hji, hl⟩, rfl⟩
    refine ⟨π j, ⟨fun h => hji (π.injective h), fun l hli hlj => ?_⟩, rfl⟩
    have := hl (π.symm l) (fun h => hli (by rw [← h]; simp)) (fun h => hlj (by rw [← h]; simp))
    simpa using this
  · rintro ⟨j, ⟨hji, hl⟩, rfl⟩
    refine ⟨π.symm j, ⟨fun h => hji (by rw [← h]; simp), fun l hli hlj => ?_⟩, by simp⟩
    have := hl (π l) (fun h => hli (π.injective h))
      (fun h => hlj (by rw [← h]; simp))
    simpa using this

/-- Distinct robots of the start `C0` have abscissae differing by at least `1` in absolute value: for `a != a'`, `1 <= |qs a - qs a'|`. This least-gap fact is used to show the start on a line is injective and not similar to the pattern. -/
theorem qs_gap : ∀ a a' : Fin 8, a ≠ a' → 1 ≤ |qs a - qs a'| := by decide

/-- The start abscissae `qs` have diameter at most `9`: for all `a a' : Fin 8`, `|qs a - qs a'| <= 9`, attained by the extremes `0` and `9`. -/
theorem qs_diam : ∀ a a' : Fin 8, |qs a - qs a'| ≤ 9 := by decide

/-! ## 2. Configurations on a line of the plane -/

/-- The configuration with abscissae `s` on the line through `b` with direction `e`. -/
def lineConf (b e : P) (s : Fin 8 → ℤ) : Config 8 := fun i => b + ((s i : ℤ) : ℝ) • e

/-- Membership in the open segment between two points on a line, in coordinates. Given a nonzero direction `e`, points `b + x • e` and `b + y • e` with `x != y`, the point `b + z • e` lies in `openSegment R (b + x • e) (b + y • e)` exactly when `z` lies strictly between `x` and `y`, i.e. `min x y < z` and `z < max x y`. -/
theorem mem_openSegment_line {b e : P} (he : e ≠ 0) (x y z : ℝ) (hxy : x ≠ y) :
    b + z • e ∈ openSegment ℝ (b + x • e) (b + y • e) ↔ min x y < z ∧ z < max x y := by
  let f : ℝ →ᵃ[ℝ] P := AffineMap.lineMap b (b + e)
  have hf : ∀ t, f t = b + t • e := by
    intro t
    simp only [f, AffineMap.lineMap_apply, vsub_eq_sub, add_sub_cancel_left, vadd_eq_add]
    exact add_comm _ _
  have hinj : Function.Injective f := by
    intro s t h
    rw [hf, hf] at h
    exact smul_left_injective ℝ he (add_left_cancel h)
  rw [← hf, ← hf, ← hf, ← image_openSegment, hinj.mem_set_image, openSegment_eq_Ioo' hxy,
    Set.mem_Ioo]

/-- Opaque visibility on a line reduces to the combinatorial `LineSees` condition. Given a nonzero direction `e`, injective abscissae `s`, and `j != i`, robot `i` sees robot `j` in the configuration `lineConf b e s` exactly when `LineSees s i j` holds: `j != i` and no robot has abscissa strictly between `s i` and `s j`. -/
theorem seesOpaque_line {b e : P} (he : e ≠ 0) {s : Fin 8 → ℤ} (hs : Function.Injective s)
    (i j : Fin 8) (hji : j ≠ i) : SeesOpaque (lineConf b e s) i j ↔ LineSees s i j := by
  have hne : ((s i : ℤ) : ℝ) ≠ (s j : ℝ) := by
    exact_mod_cast fun h => hji (hs h).symm
  simp only [SeesOpaque, LineSees, lineConf]
  constructor
  · intro h
    refine ⟨hji, fun l hli hlj hb => h l hli hlj ?_⟩
    rw [mem_openSegment_line he _ _ _ hne]
    exact_mod_cast hb
  · rintro ⟨-, h⟩ l hli hlj hmem
    rw [mem_openSegment_line he _ _ _ hne] at hmem
    exact h l hli hlj (by exact_mod_cast hmem)

/-- What robot `i` has in sight, in its home frame: its own point `0` and the offsets of the
robots in sight. -/
def seenSet (pos : Config 8) (i : Fin 8) : Finset P :=
  insert 0 ((sightRobots Visibility.unlimited (fun c i j => SeesOpaque c i j) pos i).image
    (fun j => pos j - pos i))

/-- The home-frame view of robot `i` on a line configuration is its own point together with the visible offsets, as vectors along the line direction. For a nonzero direction `e` and injective abscissae `s`, `seenSet (lineConf b e s) i` equals `insert 0 ((offsets s i).image (fun d : Int => (d : R) • e))`. -/
theorem seenSet_line (b e : P) (he : e ≠ 0) (s : Fin 8 → ℤ) (hs : Function.Injective s)
    (i : Fin 8) :
    seenSet (lineConf b e s) i = insert 0 ((offsets s i).image (fun d : ℤ => (d : ℝ) • e)) := by
  have hR : sightRobots Visibility.unlimited (fun c i j => SeesOpaque c i j) (lineConf b e s) i =
      Finset.univ.filter (LineSees s i) := by
    ext j
    simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hji, -⟩, hso⟩
      exact (seesOpaque_line he hs i j hji).1 hso
    · intro h
      exact ⟨⟨h.1, trivial⟩, (seesOpaque_line he hs i j h.1).2 h⟩
  rw [seenSet, hR, offsets, Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro j _
  simp only [lineConf, Function.comp, Int.cast_sub, sub_smul]
  abel

/-! ## 3. A configuration similar to the pattern is a line configuration -/

/-- The point of the pattern with abscissa `xs m`. -/
def Ppt (m : Fin 8) : P := !₂[(xs m : ℝ), 0]

/-- The pattern of [Bose2021Opaque] Thm 1 for `k = 2` (a set of 8 points). -/
def patP : Multiset P := Finset.univ.val.map Ppt

/-- The unit vector along the first coordinate axis, written `!₂[1, 0]`, used as the direction in `Ppt_eq`: each pattern point is a scalar multiple of `E1`. -/
def E1 : P := !₂[1, 0]

/-- The pattern point `Ppt m` is the abscissa `xs m` (cast to `R`) times the unit vector `E1`, i.e. the point `(xs m, 0)` in coordinates. -/
theorem Ppt_eq (m : Fin 8) : Ppt m = (xs m : ℝ) • E1 := by
  ext k
  fin_cases k <;> simp [Ppt, E1]

/-- `Ppt` is injective: its first coordinate is `xs m`, and `xs` is injective, so distinct indices give distinct pattern points. -/
theorem Ppt_injective : Function.Injective Ppt := by
  intro m m' h
  have h0 := congrArg (fun p : P => p 0) h
  simp only [Ppt] at h0
  exact xs_injective (by exact_mod_cast (by simpa using h0))

/-- The pattern multiset `patP`, the image of `Finset.univ` under `Ppt`, has no duplicates, since `Finset.univ` has no duplicates and `Ppt` is injective. -/
theorem patP_nodup : patP.Nodup := Finset.univ.nodup.map Ppt_injective

theorem patP_card : patP.card = 8 := by simp [patP]

theorem line_of_similar {C : Config 8} (h : Specs.SimilarTo C patP) :
    ∃ b e : P, e ≠ 0 ∧ ∃ π : Equiv.Perm (Fin 8), C = lineConf b e (xs ∘ π) := by
  obtain ⟨σ, ⟨r, hr, hσ⟩, hmap⟩ := h
  set f : P → P := fun x => r⁻¹ • σ x with hfdef
  have hfi : Isometry f := Isometry.of_dist_eq fun x y => by
    simp only [f, dist_smul₀, hσ, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    field_simp
  set A := hfi.affineIsometryOfStrictConvexSpace
  have hA : ∀ x, σ x = r • A x := by
    intro x
    rw [hfi.coe_affineIsometryOfStrictConvexSpace]
    simp only [f, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hlin : ∀ t : ℝ, A (t • E1) = A 0 + t • A.linearIsometry E1 := by
    intro t
    have h1 := A.map_vsub (t • E1) 0
    simp only [vsub_eq_sub, sub_zero, LinearIsometry.map_smul] at h1
    rw [h1]
    abel
  have hσinj : Function.Injective σ := by
    intro x y hxy
    have := hσ x y
    rw [hxy, dist_self] at this
    exact dist_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hr.ne')
  have hnd : (strongSnapshot C).Nodup := by
    rw [hmap]; exact patP_nodup.map hσinj
  have hCinj : Function.Injective C := by
    intro i i' h
    exact Multiset.inj_on_of_nodup_map hnd i (Finset.mem_univ_val i) i' (Finset.mem_univ_val i') h
  have hmem : ∀ i, ∃ m, σ (Ppt m) = C i := by
    intro i
    have : C i ∈ strongSnapshot C := Multiset.mem_map_of_mem C (Finset.mem_univ_val i)
    rw [hmap, patP, Multiset.map_map] at this
    obtain ⟨m, -, hm⟩ := Multiset.mem_map.1 this
    exact ⟨m, hm⟩
  choose π0 hπ0 using hmem
  have hπinj : Function.Injective π0 := by
    intro i i' h
    apply hCinj
    rw [← hπ0 i, ← hπ0 i', h]
  let π : Equiv.Perm (Fin 8) := Equiv.ofBijective π0 (Finite.injective_iff_bijective.mp hπinj)
  refine ⟨r • A 0, r • A.linearIsometry E1, ?_, π, ?_⟩
  · refine smul_ne_zero hr.ne' ?_
    intro h0
    have := A.linearIsometry.norm_map E1
    rw [h0, norm_zero] at this
    have hE : ‖E1‖ = 1 := by simp [E1, EuclideanSpace.norm_eq]
    rw [hE] at this
    exact zero_ne_one this
  · funext i
    rw [← hπ0 i, hA, Ppt_eq, hlin, lineConf]
    simp only [Function.comp, π, Equiv.ofBijective_apply, smul_add, smul_smul]
    rw [mul_comm]

/-! ## 4. The start `C₀` is not similar to the pattern -/

theorem dist_Ppt (m m' : Fin 8) : dist (Ppt m) (Ppt m') = |((xs m - xs m' : ℤ) : ℝ)| := by
  simp only [Ppt, Compose.dist_planePoints, Int.cast_sub]

theorem dist_line (b e : P) (s : Fin 8 → ℤ) (a a' : Fin 8) :
    dist (lineConf b e s a) (lineConf b e s a') = |((s a - s a' : ℤ) : ℝ)| * ‖e‖ := by
  rw [dist_eq_norm]
  simp only [lineConf, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
    Int.cast_sub]

theorem not_similar_line (b e : P) : ¬ Specs.SimilarTo (lineConf b e qs) patP := by
  rintro ⟨τ, ⟨ρ, hρ, hτ⟩, hmap⟩
  have mem : ∀ m, ∃ a, lineConf b e qs a = τ (Ppt m) := by
    intro m
    have : τ (Ppt m) ∈ strongSnapshot (lineConf b e qs) := by
      rw [hmap]
      exact Multiset.mem_map_of_mem τ (Multiset.mem_map_of_mem Ppt (Finset.mem_univ_val m))
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 this
    exact ⟨a, ha⟩
  obtain ⟨a2, h2⟩ := mem 2
  obtain ⟨a3, h3⟩ := mem 3
  obtain ⟨a0, h0⟩ := mem 0
  obtain ⟨a7, h7⟩ := mem 7
  have e23 : |((qs a2 - qs a3 : ℤ) : ℝ)| * ‖e‖ = ρ := by
    rw [← dist_line, h2, h3, hτ, dist_Ppt]
    norm_num [xs]
  have e07 : |((qs a0 - qs a7 : ℤ) : ℝ)| * ‖e‖ = ρ * 10 := by
    rw [← dist_line, h0, h7, hτ, dist_Ppt]
    norm_num [xs]
  have hne : a2 ≠ a3 := by
    rintro rfl
    simp at e23
    linarith
  have g1 : (1 : ℝ) ≤ |((qs a2 - qs a3 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast qs_gap a2 a3 hne
  have g9 : |((qs a0 - qs a7 : ℤ) : ℝ)| ≤ 9 := by
    rw [← Int.cast_abs]; exact_mod_cast qs_diam a0 a7
  have hn := norm_nonneg e
  nlinarith

/-! ## 5. The model: worlds, solutions and the home run -/

/-- The readings of the variant's parts. -/
abbrev R := Compose.Parts.readings parts_opaque_oblivious_compass axes_opaque_oblivious_compass
  goal_opaque_oblivious_compass

/-- The program of the team of eight robots, with the pattern `patP`. -/
abbrev algOf (u : model_opaque_oblivious_compass.Algo) :
    PlaneAlgo axes_opaque_oblivious_compass 8 :=
  (u.1.run 8).at patP

theorem wf_of (start : Config 8) (hinj : Function.Injective start) :
    R.wellFormed ⟨8, ⟨start, patP⟩⟩ := by
  refine ⟨?_, trivial, patP_card, hinj, fun _ => patP_nodup⟩
  simp [TeamOk, goal_opaque_oblivious_compass, MobilityMatters.Problems.GatherAny]

/-- The world of eight robots starting at `start`, with the pattern `patP`. -/
def mkW (start : Config 8) (hinj : Function.Injective start) :
    model_opaque_oblivious_compass.World :=
  (⟨⟨8, ⟨start, patP⟩⟩, wf_of start hinj⟩ : { w : PlaneWorld // R.wellFormed w })

theorem teamOk8 : TeamOk goal_opaque_oblivious_compass.team 8 := (wf_of _ Ppt_injective).1

theorem uniformRun8 (u : model_opaque_oblivious_compass.Algo) :
    Compose.uniformRun axes_opaque_oblivious_compass goal_opaque_oblivious_compass R
      (Compose.Parts.admitsIdle parts_opaque_oblivious_compass axes_opaque_oblivious_compass
        goal_opaque_oblivious_compass rfl) u () 8 = ⟨8, u.1.run 8, u.2 8 teamOk8⟩ := by
  unfold Compose.uniformRun
  exact dite_eq_left_of_eq_true (eq_true teamOk8)

theorem events_R : R.events := by decide

theorem solves_events (u : model_opaque_oblivious_compass.Algo) (start : Config 8)
    (hinj : Function.Injective start)
    (hs : model_opaque_oblivious_compass.Solves u (mkW start hinj)) :
    (parts_opaque_oblivious_compass.events axes_opaque_oblivious_compass).solves 8 (u.1.run 8)
      ⟨8, ⟨start, patP⟩⟩ := by
  have hs' : (Compose.modelOf axes_opaque_oblivious_compass goal_opaque_oblivious_compass R).Solves
      (Compose.uniformRun axes_opaque_oblivious_compass goal_opaque_oblivious_compass R
        (Compose.Parts.admitsIdle parts_opaque_oblivious_compass axes_opaque_oblivious_compass
          goal_opaque_oblivious_compass rfl) u () 8) (mkW start hinj) := hs
  rw [uniformRun8] at hs'
  have h2 := hs'.2
  rw [ite_eq_left_of_eq_true _ _ (eq_true events_R)] at h2
  exact h2

/-- **The home run of a solved instance stops at a configuration similar to the pattern.** -/
theorem home_terminating (u : model_opaque_oblivious_compass.Algo) (start : Config 8)
    (hinj : Function.Injective start)
    (hs : model_opaque_oblivious_compass.Solves u (mkW start hinj)) :
    ∃ T, (∀ t ≥ T, ∀ i, (homeConf axes_opaque_oblivious_compass (algOf u)
        (PlaneInstance.initialConf axes_opaque_oblivious_compass (algOf u) rfl ⟨start, patP⟩)
          t i).1.1 =
        (homeConf axes_opaque_oblivious_compass (algOf u)
          (PlaneInstance.initialConf axes_opaque_oblivious_compass (algOf u) rfl ⟨start, patP⟩)
            T i).1.1) ∧
      Specs.SimilarTo (fun i => (homeConf axes_opaque_oblivious_compass (algOf u)
        (PlaneInstance.initialConf axes_opaque_oblivious_compass (algOf u) rfl ⟨start, patP⟩)
          T i).1.1) patP := by
  have hev := solves_events u start hinj hs
  have hP : (PlaneEvents.planePaths axes_opaque_oblivious_compass (algOf u)).Plain :=
    PlaneEvents.planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl)
  let W := (homeExec axes_opaque_oblivious_compass (algOf u)
    (PlaneInstance.initialConf axes_opaque_oblivious_compass (algOf u) rfl ⟨start, patP⟩)).toW hP
  have hfair : W.sched.Fair := fun _ t => ⟨t, le_rfl, trivial⟩
  have hfr : parts_opaque_oblivious_compass.framesOkRun axes_opaque_oblivious_compass
      (algOf u) W.adv :=
    PlaneUnit.withUnit_intro (fun _ _ => homeFrame_mem_meaning _ _)
      (PlaneUnit.holds_of_one _ (fun _ _ => rfl))
  have hadm := parts_opaque_oblivious_compass.eventAdmitted_wrun (by norm_num) rfl
    (PlaneAlgo.noHalt_of_axes _ rfl) W rfl hfair hfr
  have hg : Survey.PatternFormation.GoalTerminating (PlaneEventRun.posAt W.run) patP :=
    hev rfl W.run _ hadm
  have hpos : ∀ t i, PlaneEventRun.posAt W.run (3 * 8 * t) i =
      (homeConf axes_opaque_oblivious_compass (algOf u)
        (PlaneInstance.initialConf axes_opaque_oblivious_compass (algOf u) rfl ⟨start, patP⟩)
          t i).1.1 :=
    fun t i => congrArg Prod.fst (congrFun (W.run_seen (by norm_num) t) i)
  obtain ⟨T, hstop, hsim⟩ := hg
  refine ⟨T, fun t ht i => ?_, ?_⟩
  · rw [← hpos, ← hpos, hstop i _ (by omega), hstop i (3 * 8 * T) (by omega)]
  · have : (fun i => (homeConf axes_opaque_oblivious_compass (algOf u)
        (PlaneInstance.initialConf axes_opaque_oblivious_compass (algOf u) rfl ⟨start, patP⟩)
          T i).1.1) = PlaneEventRun.posAt W.run T := by
      funext i
      rw [← hpos, hstop i _ (by omega)]
    rw [this]
    exact hsim

/-! ## 6. One FSYNC step of the home run -/

theorem toLocal_home (p x : P) : (homeFrame p).toLocal x = x - p := by
  simp [Frame.toLocal, homeFrame]

theorem toGlobal_home (p u : P) : (homeFrame p).toGlobal u = p + u := by
  simp [Frame.toGlobal, homeFrame]

/-- The positions of a configuration of the engine. -/
def posOf {alg : PlaneAlgo axes_opaque_oblivious_compass 8}
    (c : Configuration (PlaneAlgo.system axes_opaque_oblivious_compass alg)
      (planeState axes_opaque_oblivious_compass.memory)) : Config 8 := fun j => (c j).1.1

/-- The destination a program computes from the view `⟨0, S⟩`. -/
def tgt (alg : PlaneAlgo axes_opaque_oblivious_compass 8) (S : Finset P) : P :=
  (alg.compute (show planeView axes_opaque_oblivious_compass.multiplicity.level
      axes_opaque_oblivious_compass.memory.access alg.c 8 from
    (View.mk 0 S : View Multiplicity.none))).2.2

theorem stopPoint_one (p D : P) (δ : ℝ) : stopPoint p D 1 δ = D := by
  unfold stopPoint
  simp

theorem view_home (pos : Config 8) (i : Fin 8) :
    (View.mk ((homeFrame (pos i)).toLocal (pos i))
      ((sightPositions Visibility.unlimited (fun c i j => SeesOpaque c i j)
        (homeFrame (pos i)) pos i).toFinset) : View Multiplicity.none) =
      View.mk 0 (seenSet pos i) := by
  rw [toLocal_home, sub_self, sightPositions, Multiset.toFinset_cons, toLocal_home, sub_self]
  simp only [seenSet, toLocal_home]
  rfl

theorem step_home_pos (alg : PlaneAlgo axes_opaque_oblivious_compass 8)
    (c : Configuration (PlaneAlgo.system axes_opaque_oblivious_compass alg)
      (planeState axes_opaque_oblivious_compass.memory)) (i : Fin 8) :
    (step (PlaneAlgo.system axes_opaque_oblivious_compass alg)
      (PlaneAlgo.algorithm axes_opaque_oblivious_compass alg) Set.univ (homeAdv c) c i).1.1 =
      posOf c i + tgt alg (seenSet (posOf c) i) := by
  refine (step_active_position _ _ _ _ _ (Set.mem_univ i)).trans ?_
  have hv := view_home (posOf c) i
  have hc : (PlaneAlgo.algorithm axes_opaque_oblivious_compass alg).compute (c i).2
      ((PlaneAlgo.system axes_opaque_oblivious_compass alg).look (homeAdv c)
        (fun j => (c j).1) i) =
      alg.compute (show planeView axes_opaque_oblivious_compass.multiplicity.level
        axes_opaque_oblivious_compass.memory.access alg.c 8 from
        (View.mk ((homeFrame (posOf c i)).toLocal (posOf c i))
          ((sightPositions Visibility.unlimited (fun c i j => SeesOpaque c i j)
            (homeFrame (posOf c i)) (posOf c) i).toFinset) : View Multiplicity.none)) :=
    rfl
  rw [hc, hv]
  change stopPoint (posOf c i) ((homeFrame (posOf c i)).toGlobal
    (tgt alg (seenSet (posOf c) i))) 1 1 = _
  rw [stopPoint_one, toGlobal_home]

/-! ## 7. The obstruction -/

/-- **[Bose2021Opaque] Thm 1 for `n = 8`**: every program of the model fails on some instance
of eight robots with the pattern `patP`. -/
theorem exists_unsolved (u : model_opaque_oblivious_compass.Algo) :
    ∃ start : Config 8, ∃ hinj : Function.Injective start,
      ¬ model_opaque_oblivious_compass.Solves u (mkW start hinj) := by
  by_cases hA : model_opaque_oblivious_compass.Solves u (mkW Ppt Ppt_injective)
  swap
  · exact ⟨Ppt, Ppt_injective, hA⟩
  obtain ⟨T, hstop, hsim⟩ := home_terminating u Ppt Ppt_injective hA
  set cA := homeConf axes_opaque_oblivious_compass (algOf u)
    (PlaneInstance.initialConf axes_opaque_oblivious_compass (algOf u) rfl ⟨Ppt, patP⟩) with hcA
  have hstay : ∀ i, tgt (algOf u) (seenSet (posOf (cA T)) i) = 0 := by
    intro i
    have h1 := hstop (T + 1) (by omega) i
    have h2 := step_home_pos (algOf u) (cA T) i
    have h3 : cA (T + 1) = step (PlaneAlgo.system axes_opaque_oblivious_compass (algOf u))
        (PlaneAlgo.algorithm axes_opaque_oblivious_compass (algOf u)) Set.univ
        (homeAdv (cA T)) (cA T) := rfl
    rw [h3, h2] at h1
    exact add_eq_left.1 h1
  obtain ⟨b, e, he, π, hC⟩ := line_of_similar hsim
  have hstay' : ∀ j, tgt (algOf u) (seenSet (lineConf b e qs) j) = 0 := by
    intro j
    have hxπ : Function.Injective (xs ∘ π) := xs_injective.comp π.injective
    rw [seenSet_line b e he qs qs_injective, offsets_match, ← π.apply_symm_apply (match8 j),
      ← offsets_comp, ← seenSet_line b e he _ hxπ, ← hC]
    exact hstay _
  have hqinj : Function.Injective (lineConf b e qs) := by
    intro a a' h
    have := dist_line b e qs a a'
    rw [h, dist_self] at this
    have hpos : 0 < ‖e‖ := norm_pos_iff.2 he
    by_contra hne
    have := qs_gap a a' hne
    have h1 : (1 : ℝ) ≤ |((qs a - qs a' : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast this
    nlinarith
  refine ⟨lineConf b e qs, hqinj, fun hB => ?_⟩
  obtain ⟨T', -, hsim'⟩ := home_terminating u (lineConf b e qs) hqinj hB
  set cB := homeConf axes_opaque_oblivious_compass (algOf u)
    (PlaneInstance.initialConf axes_opaque_oblivious_compass (algOf u) rfl
      ⟨lineConf b e qs, patP⟩) with hcB
  have hconst : ∀ t, posOf (cB t) = lineConf b e qs := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i
      have h3 : cB (t + 1) = step (PlaneAlgo.system axes_opaque_oblivious_compass (algOf u))
          (PlaneAlgo.algorithm axes_opaque_oblivious_compass (algOf u)) Set.univ
          (homeAdv (cB t)) (cB t) := rfl
      show posOf (cB (t + 1)) i = _
      rw [posOf, h3, step_home_pos, ih, hstay', add_zero]
  apply not_similar_line b e
  rw [← hconst T']
  exact hsim'

/-! ## 8. The rows -/

/-- The row's `QuestionT`, at the variant's model. -/
theorem questionT_opaque_oblivious_compass :
    QuestionT model_opaque_oblivious_compass
      (Bound.atLeast (fun w => if 8 ≤ model_opaque_oblivious_compass.team w ∧
        model_opaque_oblivious_compass.team w % 3 = 2 then 0
        else model_opaque_oblivious_compass.team w + 1)) .finite .finite .finite := by
  refine QuestionT.of_forall fun u C _ => ?_
  obtain ⟨start, hinj, hns⟩ := exists_unsolved u
  refine ⟨mkW start hinj, ⟨?_, ?_⟩, hns⟩
  · show (Compose.uniformRun axes_opaque_oblivious_compass goal_opaque_oblivious_compass R
      (Compose.Parts.admitsIdle parts_opaque_oblivious_compass axes_opaque_oblivious_compass
        goal_opaque_oblivious_compass rfl) u () 8).1 = 8
    rw [uniformRun8]
  · show (if 8 ≤ 8 ∧ 8 % 3 = 2 then 0 else 8 + 1) ≤ 8
    norm_num

/-- Row 22, [Bose2021Opaque] Thm 1 (§4 p.7) on the team class `n = 3k + 2`, `k > 1`. -/
theorem obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0 :
    Claims.pattern_formation.obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0_at_model :=
  questionT_opaque_oblivious_compass

/-- Row 23, colour optimality "impossible (needs lights)": the same `QuestionT`. -/
theorem obligation_optimal_colours_opaque_oblivious_compass :
    Claims.pattern_formation.obligation_optimal_colours_opaque_oblivious_compass_at_model :=
  questionT_opaque_oblivious_compass

/-- Row 24, time optimality "impossible": the same `QuestionT`. -/
theorem obligation_optimal_time_opaque_oblivious_compass :
    Claims.pattern_formation.obligation_optimal_time_opaque_oblivious_compass_at_model :=
  questionT_opaque_oblivious_compass

end

end MobilityMatters.Survey.PatternFormation.Rows.OpaqueObliviousCompassRemaining
