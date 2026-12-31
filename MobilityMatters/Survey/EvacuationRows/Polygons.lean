module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Techniques.Trajectories.Polyline
public import MobilityMatters.Techniques.Trajectories.TriangleFrontier
public import MobilityMatters.Survey.EvacuationPolygons
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Hits
public import MobilityMatters.Survey.Evacuation.Models.SquareBoundaryTwoWireless
public import MobilityMatters.Survey.Evacuation.Models.SquareManyWireless
public import MobilityMatters.Survey.Evacuation.Models.TriangleManyWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.SquareManyWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TriangleManyWireless

@[expose] public section

/-!
# The triangle and the square over the generated models of `evacuation`

Two pieces, and the rows they discharge.

* **The corner adversary** (`corner_adversary`).  Let a team start at a point `c`, at
  distance at least `ρ > 0` from every exit of a finite set `V` of candidate exits, and
  let the runs of the exits agree while no robot has reached the exit of either run (the
  found clause of the generated causality condition `CommOk`, which holds for every
  communication model).  If every robot reaches the exit by `T`, take the exit `v₀` of
  `V` found **first**: its finder is at `v₀` at the time `F ≥ ρ` in the run of every
  other exit `v`, and must still walk to `v`; hence `ρ + dist v₀ v ≤ T` for every
  `v ∈ V`.  With the vertices of the unit equilateral triangle seen from its centroid
  (`ρ = √3/3`, sides `1`) this is the bound `1 + √3/3` of [Czyzowicz2015Wireless] for any
  number of wireless robots; with the corners of the unit square seen from its centre
  (`ρ = √2/2`, and the corner opposite to `v₀` at `√2`) it is their `3√2/2`.

* **The polygon tours** (`polyTour`).  From its start (the centroid, or a point of the
  boundary for the boundary variants), every robot walks to a vertex and then
  once around the boundary, at unit speed, whatever the exit is; the motion is a
  `Polyline.poly`.  The tour of the triangle takes `1 + 3 = 4`, the tour of the square
  `2 + 4 = 6`.  They are the solvers that make the two lower bounds non-vacuous, and the
  weakened discharges of the rows whose generated measure is unconstrained.

**The start.**  Since the repair of the assembler (5 November 2026) `Family.Domain.Triangle.meaning.ok`
and `Family.Domain.Square.meaning.ok` pin the start at the **centroid**, as the survey's axis values say.
The lower bounds below use only those starts (`triangle_centroid_lower`,
`square_centre_lower`); the tours solve every instance from every start of the domain,
in particular from the centroid.
-/

namespace MobilityMatters.Survey.EvacuationRows.Polygons

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Polyline

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Distances -/

/-- The Euclidean distance between the coordinate points `!₂[a, b]` and `!₂[c, d]` in `E` is the square root of the sum of the squared coordinate differences. There are no hypotheses: this is the coordinate formula for `dist` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_pt (a b c d : ℝ) :
    dist (!₂[a, b] : E) !₂[c, d] = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- The square of `Real.sqrt 3` is `3`, since `3` is nonnegative. -/
theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
/-- The square of `Real.sqrt 2` is `2`, since `2` is nonnegative. -/
theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- If `r` is nonnegative, `dist p q` is `Real.sqrt x`, and `x = r ^ 2`, then `dist p q = r`. The nonnegativity hypothesis `hr` is what allows `Real.sqrt_sq` to recover `r` from `r ^ 2`. -/
theorem dist_of_sq {p q : E} {r x : ℝ} (hr : 0 ≤ r) (hd : dist p q = Real.sqrt x)
    (hx : x = r ^ 2) : dist p q = r := by
  rw [hd, hx, Real.sqrt_sq hr]

/-- The distance between `triangleA = !₂[0, 0]` and `triangleB = !₂[1, 0]` is `1`: the first side of the unit equilateral triangle has length `1`. -/
theorem dist_AB : dist triangleA triangleB = 1 :=
  dist_of_sq zero_le_one (dist_pt _ _ _ _) (by norm_num)
/-- The distance between `triangleB = !₂[1, 0]` and `triangleC = !₂[1 / 2, Real.sqrt 3 / 2]` is `1`: the second side of the unit equilateral triangle has length `1`, using `sqrt3_sq` to simplify `(Real.sqrt 3) ^ 2`. -/
theorem dist_BC : dist triangleB triangleC = 1 :=
  dist_of_sq zero_le_one (dist_pt _ _ _ _) (by nlinarith [sqrt3_sq])
/-- The distance between `triangleC = !₂[1 / 2, Real.sqrt 3 / 2]` and `triangleA = !₂[0, 0]` is `1`: the third side of the unit equilateral triangle has length `1`, using `sqrt3_sq` to simplify `(Real.sqrt 3) ^ 2`. -/
theorem dist_CA : dist triangleC triangleA = 1 :=
  dist_of_sq zero_le_one (dist_pt _ _ _ _) (by nlinarith [sqrt3_sq])

/-- `Real.sqrt 3 / 3` is nonnegative, as the quotient of the nonnegative square root by the positive constant `3`. -/
theorem sqrt3_div3_nonneg : (0 : ℝ) ≤ Real.sqrt 3 / 3 := by positivity

/-- The distance from `triangleCentroid = !₂[1 / 2, Real.sqrt 3 / 6]` to `triangleA = !₂[0, 0]` is `Real.sqrt 3 / 3`: the centroid is at distance `Real.sqrt 3 / 3` from each vertex of the unit equilateral triangle. -/
theorem dist_GA : dist triangleCentroid triangleA = Real.sqrt 3 / 3 :=
  dist_of_sq sqrt3_div3_nonneg (dist_pt _ _ _ _) (by nlinarith [sqrt3_sq])
/-- The distance from `triangleCentroid = !₂[1 / 2, Real.sqrt 3 / 6]` to `triangleB = !₂[1, 0]` is `Real.sqrt 3 / 3`, the same centroid-to-vertex distance as in `dist_GA`. -/
theorem dist_GB : dist triangleCentroid triangleB = Real.sqrt 3 / 3 :=
  dist_of_sq sqrt3_div3_nonneg (dist_pt _ _ _ _) (by nlinarith [sqrt3_sq])
/-- The distance from `triangleCentroid = !₂[1 / 2, Real.sqrt 3 / 6]` to `triangleC = !₂[1 / 2, Real.sqrt 3 / 2]` is `Real.sqrt 3 / 3`, the same centroid-to-vertex distance as in `dist_GA`. -/
theorem dist_GC : dist triangleCentroid triangleC = Real.sqrt 3 / 3 :=
  dist_of_sq sqrt3_div3_nonneg (dist_pt _ _ _ _) (by nlinarith [sqrt3_sq])

/-- The corners of the unit square. -/
def sq0 : E := !₂[0, 0]
/-- The corner `!₂[1, 0]` of the unit square: the lower-right corner, between `sq0 = !₂[0, 0]` and `sq2 = !₂[1, 1]`. -/
def sq1 : E := !₂[1, 0]
/-- The corner `!₂[1, 1]` of the unit square: the upper-right corner, opposite `sq0 = !₂[0, 0]` and adjacent to `sq1 = !₂[1, 0]` and `sq3 = !₂[0, 1]`. No hypotheses. -/
def sq2 : E := !₂[1, 1]
/-- The corner `!₂[0, 1]` of the unit square: the upper-left corner, opposite `sq1 = !₂[1, 0]` and adjacent to `sq2 = !₂[1, 1]` and `sq0 = !₂[0, 0]`. No hypotheses. -/
def sq3 : E := !₂[0, 1]

/-- The number `Real.sqrt 2 / 2` is nonnegative. There are no hypotheses; this is the nonnegativity needed to take the square root in `dist_centre_corner`. -/
theorem sqrt2_div2_nonneg : (0 : ℝ) ≤ Real.sqrt 2 / 2 := by positivity

/-- For `a, b ∈ {0, 1}` (the hypotheses `ha` and `hb`), the corner `!₂[a, b]` is one of the four corners of the unit square, and its distance from `squareCentroid = !₂[1/2, 1/2]` is `Real.sqrt 2 / 2`, half the diagonal. The hypotheses only restrict `a` and `b` to the corner coordinates. -/
theorem dist_centre_corner (a b : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    dist squareCentroid (!₂[a, b] : E) = Real.sqrt 2 / 2 := by
  refine dist_of_sq sqrt2_div2_nonneg (dist_pt _ _ _ _) ?_
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> nlinarith [sqrt2_sq]

/-- The diagonal from `sq0 = !₂[0, 0]` to `sq2 = !₂[1, 1]` has length `Real.sqrt 2`. There are no hypotheses. -/
theorem dist_sq02 : dist sq0 sq2 = Real.sqrt 2 :=
  dist_of_sq (Real.sqrt_nonneg 2) (dist_pt _ _ _ _) (by nlinarith [sqrt2_sq])
/-- The diagonal from `sq1 = !₂[1, 0]` to `sq3 = !₂[0, 1]` has length `Real.sqrt 2`. There are no hypotheses. -/
theorem dist_sq13 : dist sq1 sq3 = Real.sqrt 2 :=
  dist_of_sq (Real.sqrt_nonneg 2) (dist_pt _ _ _ _) (by nlinarith [sqrt2_sq])
/-- The side from `sq0 = !₂[0, 0]` to `sq1 = !₂[1, 0]`, along the bottom of the unit square, has length `1`. There are no hypotheses. -/
theorem dist_sq01 : dist sq0 sq1 = 1 := dist_of_sq zero_le_one (dist_pt _ _ _ _) (by norm_num)
/-- The side from `sq1 = !₂[1, 0]` to `sq2 = !₂[1, 1]`, along the right of the unit square, has length `1`. There are no hypotheses. -/
theorem dist_sq12 : dist sq1 sq2 = 1 := dist_of_sq zero_le_one (dist_pt _ _ _ _) (by norm_num)
/-- The side from `sq2 = !₂[1, 1]` to `sq3 = !₂[0, 1]`, along the top of the unit square, has length `1`. There are no hypotheses. -/
theorem dist_sq23 : dist sq2 sq3 = 1 := dist_of_sq zero_le_one (dist_pt _ _ _ _) (by norm_num)
/-- The side from `sq3 = !₂[0, 1]` to `sq0 = !₂[0, 0]`, along the left of the unit square, has length `1`. There are no hypotheses. -/
theorem dist_sq30 : dist sq3 sq0 = 1 := dist_of_sq zero_le_one (dist_pt _ _ _ _) (by norm_num)

/-! ## The corner adversary -/

/-- **The corner adversary.**  See the module docstring. -/
theorem corner_adversary {k : ℕ} (hk : 0 < k) {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (v : ι → E) (c : E) {ρ T : ℝ} (hρ0 : 0 < ρ) (run : ι → Fin k → ℝ → E)
    (start : ∀ a ∈ S, ∀ i, run a i 0 = c) (speed : ∀ a ∈ S, ∀ i, SpeedBounded 1 (run a i))
    (hρ : ∀ a ∈ S, ρ ≤ dist c (v a))
    (agree : ∀ a ∈ S, ∀ b ∈ S, ∀ s, 0 ≤ s →
      (∀ j u, 0 ≤ u → u ≤ s → run a j u ≠ v a) →
      (∀ j u, 0 ≤ u → u ≤ s → run b j u ≠ v b) → ∀ i, run a i s = run b i s)
    (solve : ∀ a ∈ S, ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ run a i t = v a) :
    ∃ a₀ ∈ S, ∀ b ∈ S, ρ + dist (v a₀) (v b) ≤ T := by
  classical
  have hex : ∀ a ∈ S, ∃ F : ℝ, 0 ≤ F ∧ (∃ i, run a i F = v a) ∧
      ∀ i t, 0 ≤ t → run a i t = v a → F ≤ t := fun a ha =>
    team_hit_spec hk (speed a ha) (fun i => by
      obtain ⟨t, ht0, -, ht⟩ := solve a ha i
      exact ⟨t, ht0, ht⟩)
  choose! F hF0 hFhit hFmin using hex
  have hFρ : ∀ a ∈ S, ρ ≤ F a := by
    intro a ha
    obtain ⟨i, hi⟩ := hFhit a ha
    have h := speed a ha i 0 (F a) le_rfl (hF0 a ha)
    rw [start a ha i, hi, one_mul, sub_zero] at h
    exact (hρ a ha).trans h
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image S F hS
  refine ⟨a₀, ha₀, fun b hb => ?_⟩
  obtain ⟨i, hi⟩ := hFhit a₀ ha₀
  have hle : F a₀ ≤ F b := hmin b hb
  have hag : run a₀ i (F a₀) = run b i (F a₀) := by
    apply agree_at_limit (speed a₀ ha₀ i) (speed b hb i) (by linarith [hFρ a₀ ha₀])
    intro s hs0 hsF
    apply agree a₀ ha₀ b hb s hs0
    · intro j u hu0 hus hu
      have := hFmin a₀ ha₀ j u hu0 hu
      linarith
    · intro j u hu0 hus hu
      have := hFmin b hb j u hu0 hu
      linarith
  rw [hi] at hag
  obtain ⟨t, ht0, htT, ht⟩ := solve b hb i
  have hFt : F b ≤ t := hFmin b hb i t ht0 ht
  have hsp := speed b hb i (F a₀) t (hF0 a₀ ha₀) (by linarith)
  rw [← hag, ht, one_mul] at hsp
  linarith [hFρ a₀ ha₀]

/-! ## The instances with the start at the centroid -/

/-- The instance of a polygon variant with `k` robots, the start `c` and the single
exit `v`; the other fields are those of `instanceOf`. -/
noncomputable def polyInstance (d : SearchDomain) (k : ℕ) (c v : E) : SearchInstance :=
  { instanceOf d .one k with start := c, hidden := v, exits := {v} }

/-- Two instances `polyInstance d k c v` and `polyInstance d k c v'` built from the same domain `d`, robot count `k` and start `c`, differing only in the exit `v` versus `v'`, have the same shape. There are no hypotheses on `d`, `k`, `c`, `v` or `v'`. -/
theorem polyInstance_sameShape (d : SearchDomain) (k : ℕ) (c v v' : E) :
    SameShape (polyInstance d k c v) (polyInstance d k c v') := by
  simp [SameShape, polyInstance]

/-- If `P.exits` is the single-exit meaning `he`, `P.robots` admits `k` robots (`hk`) with `1 ≤ k` (`hk1`), and the instance `polyInstance d k c v` satisfies the domain (`hdom`), speed-profile (`hs`) and goal-weight (`hwt`) checks of `P`, then it is `WellFormed P`. The hypothesis `_hd`, that `P.domain` is the triangle or the square meaning, is part of the statement but is not used in the proof. -/
theorem polyInstance_wf {P : Parts} {d : SearchDomain}
    (_hd : P.domain = Family.Domain.Triangle.meaning ∨ P.domain = Family.Domain.Square.meaning)
    (he : P.exits = Family.Exits.One.meaning) {k : ℕ} (hk : P.robots.ok k) (hk1 : 1 ≤ k) {c v : E}
    (hdom : P.domain.ok (polyInstance d k c v))
    (hs : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) (polyInstance d k c v).speeds)
    (hwt : P.goal.weightOk (polyInstance d k c v)) :
    WellFormed P (polyInstance d k c v) := by
  refine ⟨hk, ?_, hdom, hk1, hk1, ?_⟩
  · rw [he]; show ({v} : Finset E).card = 1; simp
  · exact ⟨by show (∅ : Finset ℕ).card ≤ _; simp, hs, hwt⟩

/-! ## The lower bound of the triangle -/

/-- The three vertices, indexed by `Fin 3`. -/
noncomputable def triV : Fin 3 → E := fun i => match i with
  | 0 => triangleA | 1 => triangleB | 2 => triangleC

theorem triV_frontier (a : Fin 3) : TriangleExit (triV a) := by
  obtain ⟨hA, hB, hC⟩ := triangleVertex_mem_frontier
  fin_cases a
  · exact hA
  · exact hB
  · exact hC

theorem triV_dist_centroid (a : Fin 3) : Real.sqrt 3 / 3 ≤ dist triangleCentroid (triV a) := by
  fin_cases a
  · exact dist_GA.ge
  · exact dist_GB.ge
  · exact dist_GC.ge

theorem triV_dist (a b : Fin 3) (h : a ≠ b) : dist (triV a) (triV b) = 1 := by
  fin_cases a <;> fin_cases b <;> simp at h <;>
    first
      | exact dist_AB | exact dist_BC | exact dist_CA
      | (rw [dist_comm]; exact dist_AB) | (rw [dist_comm]; exact dist_BC)
      | (rw [dist_comm]; exact dist_CA)

/-- **[Czyzowicz2015Wireless], lower bound `1 + √3/3`**, for any team, over the
generated model, in its strong form: every admissible algorithm that solves the admitted
instances whose start is the **centroid** has deadline at least `1 + √3/3`. -/
theorem triangle_centroid_lower (A : Models.model_triangle_many_wireless.Algo)
    (hsol : ∀ w : Models.model_triangle_many_wireless.World, w.1.start = triangleCentroid →
      Models.model_triangle_many_wireless.admits A w →
      Models.model_triangle_many_wireless.Solves A w) :
    1 + Real.sqrt 3 / 3 ≤ A.val.T := by
  have hadm : Admissible Models.parts_triangle_many_wireless A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadm
  have hk1 : 1 ≤ A.val.k := hk
  let inst : Fin 3 → SearchInstance := fun a =>
    polyInstance .triangle A.val.k triangleCentroid (triV a)
  have hwf : ∀ a, WellFormed Models.parts_triangle_many_wireless (inst a) := fun a =>
    polyInstance_wf (P := Models.parts_triangle_many_wireless) (Or.inl rfl) rfl hk hk
      ⟨triV_frontier a, rfl, Finset.mem_singleton_self _, rfl⟩ trivial (fun h => nomatch h)
  let run : Fin 3 → Fin A.val.k → ℝ → E := fun a => A.val.γ (inst a) A.val.coins
  obtain ⟨a₀, -, hbound⟩ := corner_adversary (k := A.val.k) (by omega) Finset.univ
    Finset.univ_nonempty triV triangleCentroid (ρ := Real.sqrt 3 / 3) (T := A.val.T)
    (by positivity) run
    (fun a _ i => hstart _ (hwf a) _ i)
    (fun a _ i => hspeed _ (hwf a) i)
    (fun a _ => triV_dist_centroid a)
    (by
      intro a _ b _ s hs0 hna hnb i
      by_contra hne
      obtain ⟨j, u, hu0, hus, hfound⟩ :=
        CommOk.found_of_none rfl (hcomm _ _ (hwf a) (hwf b)) (polyInstance_sameShape _ _ _ _ _) A.val.coins i s hne
      rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
      · exact hna j s' hs'0 (by linarith) hs'
      · exact hnb j s' hs'0 (by linarith) hs')
    (by
      intro a _ i
      have h : ∀ i : Fin A.val.k, i.val ∉ (inst a).faulty →
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
            ∃ e ∈ (inst a).exits, A.val.γ (inst a) A.val.coins i t = e :=
        hsol ⟨inst a, hwf a⟩ rfl rfl
      obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [inst, polyInstance, instanceOf])
      have : e = triV a := by simpa [inst, polyInstance] using he
      exact ⟨t, ht0, htT, het.trans this⟩)
  -- some other vertex is at distance `1`
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, b ≠ a₀ := ⟨a₀ + 1, by fin_cases a₀ <;> decide⟩
  have := hbound b (Finset.mem_univ _)
  rw [triV_dist a₀ b hb.symm] at this
  linarith

/-! ## The lower bound of the square -/

/-- The four corners, indexed by `Fin 4`, in cyclic order. -/
def sqV : Fin 4 → E := fun i => match i with
  | 0 => sq0 | 1 => sq1 | 2 => sq2 | 3 => sq3

theorem sqV_exit (a : Fin 4) : SquareExit (sqV a) := by
  fin_cases a <;>
  · refine ⟨fun i => ?_, 0, ?_⟩
    · fin_cases i <;> simp [sqV, sq0, sq1, sq2, sq3]
    · simp [sqV, sq0, sq1, sq2, sq3]

theorem sqV_dist_centre (a : Fin 4) : Real.sqrt 2 / 2 ≤ dist squareCentroid (sqV a) := by
  fin_cases a
  · exact (dist_centre_corner 0 0 (Or.inl rfl) (Or.inl rfl)).ge
  · exact (dist_centre_corner 1 0 (Or.inr rfl) (Or.inl rfl)).ge
  · exact (dist_centre_corner 1 1 (Or.inr rfl) (Or.inr rfl)).ge
  · exact (dist_centre_corner 0 1 (Or.inl rfl) (Or.inr rfl)).ge

theorem sqV_opposite (a : Fin 4) : dist (sqV a) (sqV (a + 2)) = Real.sqrt 2 := by
  fin_cases a
  · exact dist_sq02
  · exact dist_sq13
  · show dist sq2 sq0 = _; rw [dist_comm]; exact dist_sq02
  · show dist sq3 sq1 = _; rw [dist_comm]; exact dist_sq13

/-- **[Czyzowicz2015Wireless], lower bound `3√2/2`**, for any team, over the generated
model, in its strong form: every admissible algorithm that solves the admitted instances
whose start is the **centre** has deadline at least `3√2/2`. -/
theorem square_centre_lower (A : Models.model_square_many_wireless.Algo)
    (hsol : ∀ w : Models.model_square_many_wireless.World, w.1.start = squareCentroid →
      Models.model_square_many_wireless.admits A w →
      Models.model_square_many_wireless.Solves A w) :
    3 * Real.sqrt 2 / 2 ≤ A.val.T := by
  have hadm : Admissible Models.parts_square_many_wireless A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadm
  have hk1 : 1 ≤ A.val.k := hk
  let inst : Fin 4 → SearchInstance := fun a =>
    polyInstance .square A.val.k squareCentroid (sqV a)
  have hwf : ∀ a, WellFormed Models.parts_square_many_wireless (inst a) := fun a =>
    polyInstance_wf (P := Models.parts_square_many_wireless) (Or.inr rfl) rfl hk hk
      ⟨sqV_exit a, rfl, Finset.mem_singleton_self _, rfl⟩ trivial (fun h => nomatch h)
  let run : Fin 4 → Fin A.val.k → ℝ → E := fun a => A.val.γ (inst a) A.val.coins
  obtain ⟨a₀, -, hbound⟩ := corner_adversary (k := A.val.k) (by omega) Finset.univ
    Finset.univ_nonempty sqV squareCentroid (ρ := Real.sqrt 2 / 2) (T := A.val.T)
    (by positivity) run
    (fun a _ i => hstart _ (hwf a) _ i)
    (fun a _ i => hspeed _ (hwf a) i)
    (fun a _ => sqV_dist_centre a)
    (by
      intro a _ b _ s hs0 hna hnb i
      by_contra hne
      obtain ⟨j, u, hu0, hus, hfound⟩ :=
        CommOk.found_of_none rfl (hcomm _ _ (hwf a) (hwf b)) (polyInstance_sameShape _ _ _ _ _) A.val.coins i s hne
      rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
      · exact hna j s' hs'0 (by linarith) hs'
      · exact hnb j s' hs'0 (by linarith) hs')
    (by
      intro a _ i
      have h : ∀ i : Fin A.val.k, i.val ∉ (inst a).faulty →
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
            ∃ e ∈ (inst a).exits, A.val.γ (inst a) A.val.coins i t = e :=
        hsol ⟨inst a, hwf a⟩ rfl rfl
      obtain ⟨t, ht0, htT, e, he, het⟩ := h i (by simp [inst, polyInstance, instanceOf])
      have : e = sqV a := by simpa [inst, polyInstance] using he
      exact ⟨t, ht0, htT, het.trans this⟩)
  have := hbound (a₀ + 2) (Finset.mem_univ _)
  rw [sqV_opposite a₀] at this
  linarith

/-! ## The polygon tours -/

/-- The tour of the triangle: to the vertex `A`, then `A → B → C → A`. -/
noncomputable def triLegs : List (E × ℝ) :=
  [(triangleA, 1), (triangleB, 1), (triangleC, 1), (triangleA, 1)]

/-- The tour of the square: to the corner `(0,0)` (in the time `2 ≥ √2`), then around. -/
def sqLegs : List (E × ℝ) := [(sq0, 2), (sq1, 1), (sq2, 1), (sq3, 1), (sq0, 1)]

/-- The **polygon tour** of a team of `k` robots: every robot walks the legs `L` from the
start of the instance, whatever the exit is. -/
noncomputable def polyTour (k : ℕ) (L : List (E × ℝ)) (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ _ t => poly w.start L t
  T := T
  reports := fun w _ t => if poly w.start L t = w.hidden then some w.hidden else none

/-- **The polygon tour is admissible**, for parts whose instances start in a convex domain that
contains the waypoints, with legal legs, whose speeds are `equal`, whose goal has the common
start, whose faults are `none`, `crash` or `byzantine`, and whose randomness accepts a coin-free
strategy. -/
theorem polyTour_admissible {P : Parts} (hspeeds : P.speeds = Model.Speeds.Equal.meaning) {k : ℕ}
    (hk : P.robots.ok k)
    (L : List (E × ℝ)) (T : ℝ) {D : Set E} (hD : Convex ℝ D) (hwp : ∀ x ∈ L, x.1 ∈ D)
    (hw : ∀ w, WellFormed P w → w.start ∈ D ∧ w.domain = D ∧ Legal w.start L)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (polyTour k L T) := by
  have hrel : ∀ (w : SearchInstance) (i : Fin k),
      Reliable (fun _ t => poly w.start L t : Fin k → ℝ → E) w.hidden
        (fun _ t => if poly w.start L t = w.hidden then some w.hidden else none) i :=
    fun w i => reports_reliable (fun _ _ => rfl) i
  have hsp : ∀ (w : SearchInstance), WellFormed P w → ∀ (i : Fin k),
      SpeedBounded 1 ((polyTour k L T).γ w (polyTour k L T).coins i) := by
    intro w hw' i s t _ hst
    have := poly_speed w.start L (hw w hw').2.2 s t hst
    show dist (poly w.start L s) (poly w.start L t) ≤ 1 * (t - s)
    linarith
  have hsame : P.faults.SameStart := by
    rcases hfaults with h | h | h <;> rw [h]
    · exact Model.Faults.None.sameStart
    · exact Model.Faults.Crash.sameStart
    · exact Model.Faults.Byzantine.sameStart
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw'
    rw [hstart]
    intro r i
    exact poly_zero w.start L (hw w hw').2.2
  · intro w hw'
    rw [hspeeds]
    exact hsp w hw'
  · intro w hw' r i t _
    show poly w.start L t ∈ w.domain
    rw [(hw w hw').2.1]
    exact poly_mem hD w.start L (hw w hw').1 hwp t
  · intro w w' _ _ hshape r i s hne
    have hst : w.start = w'.start := hsame w w' hshape
    exact absurd (show poly w.start L s = poly w'.start L s by rw [hst]) hne
  · intro w _
    rcases hfaults with h | h | h <;> rw [h]
    · intro i; exact hrel w i
    · refine ⟨fun i _ => hrel w i, ?_⟩
      intro i _ t y hy
      exact (hrel w i).2 t y hy
    · intro i _; exact hrel w i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hspeeds]
    intro _ i
    rfl

/-- The polygon tour meets the goal `all` when it passes the exit by `T`, for parts whose
domain is not the line and not a closed fence, whose goal is `all` and whose movement is
one-way. -/
theorem polyTour_solves_all {axes : SearchAxes} {P : Parts} (hd : P.domain.line = false)
    (hg : P.goal = Family.Evacuation.Goal.All.meaning)
    (hmv : P.movement = Family.Patrolling.Movement.OneWay.meaning)
    (hcirc : P.domain.closedFence = false)
    {k : ℕ} (hk : P.robots.ok k) {L : List (E × ℝ)} {T : ℝ} {D : Set E}
    (hD : Convex ℝ D) (hwp : ∀ x ∈ L, x.1 ∈ D)
    (hw : ∀ w, WellFormed P w → w.start ∈ D ∧ w.domain = D ∧ Legal w.start L)
    (hcov : ∀ w, WellFormed P w → w.hidden ∈ w.exits ∧
      ∃ t, 0 ≤ t ∧ t ≤ T ∧ poly w.start L t = w.hidden)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree)
    (w : (assemble axes evacuationGoal P).World)
    -- hub task 228 (20 Nov 2026): the rays branch of the deadline (EV-rays-deadline) is not taken
    (hr : P.domain.rays = false := by rfl) :
    (assemble axes evacuationGoal P).Solves
      ⟨polyTour k L T, polyTour_admissible hspeeds hk L T hD hwp hw (by rw [hg]; rfl) hfaults
        hcoins⟩ w := by
  obtain ⟨hmem, t, ht0, htT, hpt⟩ := hcov w.1 w.2
  have hdl : P.goal.deadline P.domain P.speeds (polyTour k L T) w.1 = T := by
    rw [hg]
    simp only [Family.Evacuation.Goal.All.meaning, hd, hr, cond_false]
    cases P.domain.boundaryStart <;> cases P.domain.shapeStart <;> rfl
  change P.movement.constrain P.domain.closedFence (polyTour k L T) w.1
    (P.goal.within P.algorithm
      (withDeadline (polyTour k L T) (P.goal.deadline P.domain P.speeds (polyTour k L T) w.1)) w.1)
  rw [hdl, hmv, hcirc, hg]
  intro i _
  exact ⟨t, ht0, htT, w.1.hidden, hmem, hpt⟩

/-! ### The triangle -/

theorem unitTriangle_subset_ball : unitTriangle ⊆ Metric.closedBall triangleA 1 := by
  unfold unitTriangle
  refine convexHull_min ?_ (convex_closedBall _ _)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [Metric.mem_closedBall]
  rcases hp with rfl | rfl | rfl
  · show dist triangleA triangleA ≤ 1; simp
  · show dist triangleB triangleA ≤ 1; rw [dist_comm, dist_AB]
  · show dist triangleC triangleA ≤ 1; rw [dist_CA]

theorem triLegs_legal {s : E} (hs : s ∈ unitTriangle) : Legal s triLegs := by
  refine ⟨one_pos, ?_, one_pos, dist_AB.le, one_pos, dist_BC.le, one_pos, dist_CA.le, trivial⟩
  exact Metric.mem_closedBall.mp (unitTriangle_subset_ball hs)

theorem triLegs_mem : ∀ x ∈ triLegs, x.1 ∈ unitTriangle := by
  obtain ⟨hA, hB, hC⟩ := triangleVertices_mem_unitTriangle
  intro x hx
  simp only [triLegs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- The tour of the triangle passes every point of its boundary by the time `4`. -/
theorem triLegs_cover {s x : E} (hs : s ∈ unitTriangle) (hx : x ∈ frontier unitTriangle) :
    ∃ t, 0 ≤ t ∧ t ≤ 4 ∧ poly s triLegs t = x := by
  have hl := triLegs_legal hs
  have hl1 := hl.2.2
  have hl2 := hl1.2.2
  have hl3 := hl2.2.2
  rcases triangle_frontier_edges hx with h | h | h
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(triangleC, 1), (triangleA, 1)])
      one_pos h
    exact ⟨1 + t, by linarith, by linarith, poly_hits_tail one_pos hl1 ht0 hp⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(triangleA, 1)]) one_pos h
    exact ⟨1 + (1 + t), by linarith, by linarith,
      poly_hits_tail one_pos hl1 (by linarith) (poly_hits_tail one_pos hl2 ht0 hp)⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := []) one_pos h
    exact ⟨1 + (1 + (1 + t)), by linarith, by linarith,
      poly_hits_tail one_pos hl1 (by linarith) (poly_hits_tail one_pos hl2 (by linarith)
        (poly_hits_tail one_pos hl3 ht0 hp))⟩

theorem tri_facts {P : Parts} (hd : P.domain = Family.Domain.Triangle.meaning)
    (w : SearchInstance) (hw : WellFormed P w) :
    w.start ∈ unitTriangle ∧ w.domain = unitTriangle ∧ Legal w.start triLegs := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨-, hD, -, hs⟩ := hdom
  have hs' : w.start ∈ unitTriangle := hs ▸ triangleCentroid_mem_unitTriangle
  exact ⟨hs', hD, triLegs_legal hs'⟩

theorem tri_cover {P : Parts} (hd : P.domain = Family.Domain.Triangle.meaning)
    (w : SearchInstance) (hw : WellFormed P w) :
    w.hidden ∈ w.exits ∧ ∃ t, 0 ≤ t ∧ t ≤ 4 ∧ poly w.start triLegs t = w.hidden := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨hex, hD, hmem, hs⟩ := hdom
  have hs' : w.start ∈ unitTriangle := hs ▸ triangleCentroid_mem_unitTriangle
  exact ⟨hmem, triLegs_cover hs' hex⟩

/-- **The triangle tour of every team `k ≥ 1`** solves every instance of
`triangle-many-wireless` it admits, from every start. -/
theorem triangle_tour_all_teams (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Models.model_triangle_many_wireless.Algo,
      Models.model_triangle_many_wireless.agents A = k ∧ ∀ w,
        Models.model_triangle_many_wireless.admits A w →
          Models.model_triangle_many_wireless.Solves A w :=
  ⟨⟨polyTour k triLegs 4, polyTour_admissible (P := Models.parts_triangle_many_wireless) rfl hk
      triLegs 4 convex_unitTriangle triLegs_mem (tri_facts rfl) rfl (Or.inl rfl)
      Model.Algorithm.Deterministic.admitsCoinFree⟩, rfl,
    fun w _ => polyTour_solves_all (P := Models.parts_triangle_many_wireless)
      rfl rfl rfl rfl hk convex_unitTriangle triLegs_mem (tri_facts rfl)
      (tri_cover rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree w⟩

/-- The centroid instance of the triangle, for a team of `k`. -/
noncomputable def triWorld (k : ℕ) (hk : 1 ≤ k) : Models.model_triangle_many_wireless.World :=
  ⟨polyInstance .triangle k triangleCentroid triangleA,
    polyInstance_wf (P := Models.parts_triangle_many_wireless) (Or.inl rfl) rfl hk hk
      ⟨triangleVertex_mem_frontier.1, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)⟩

/-- `obligation_Bagheri2019Triangles_triangle_many_wireless_1`, **weakened** (the generated
obligation leaves the time unconstrained). -/
-- The row's statement before 11 Nov 2026 (G7): the time unconstrained.  The restored
-- statement (the survey's bound in the team `k`) is STATED ONLY.
theorem Bagheri2019Triangles_triangle_many_wireless_1_weakened :
    Claim Models.model_triangle_many_wireless Bound.finite Bound.finite Bound.finite Bound.finite := by
  obtain ⟨A, hAk, hA⟩ := triangle_tour_all_teams 1 le_rfl
  exact ⟨A, trivial, trivial, trivial, trivial,
    ⟨triWorld A.1.k (show 1 ≤ A.1.k by have : A.1.k = 1 := hAk; omega), rfl⟩, hA⟩

/-- **`obligation_lb_Czyzowicz2015Wireless_triangle_many_wireless_0`**: any number of
wireless robots need `1 + √3/3`, over the generated model. -/
theorem Czyzowicz2015Wireless_triangle_many_wireless_lower :
    Claims.evacuation.obligation_lb_Czyzowicz2015Wireless_triangle_many_wireless_0
      Models.model_triangle_many_wireless Models.model_triangle_many_wireless_assumptions := by
  change RNeeds Models.model_triangle_many_wireless (1 + Real.sqrt 3 / 3)
  refine RNeeds.of_attained ?_
  intro A hsol
  refine ⟨triWorld A.val.k A.property.1, ?_⟩
  change 1 + Real.sqrt 3 / 3 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  exact triangle_centroid_lower A (fun w _ hw => hsol w hw)

/-- **`obligation_optimal_time_triangle_many_wireless`, its lower half** (the generated row
before 11 Nov 2026, G7, stated only that half; it now also states the upper half `1 + √3/3`
for every team `k ≥ 8` [Bagheri2019Triangles], which is not proved, so the row is STATED
ONLY). -/
theorem optimal_time_triangle_many_wireless_weakened :
    RNeeds Models.model_triangle_many_wireless (1 + Real.sqrt 3 / 3) :=
  Czyzowicz2015Wireless_triangle_many_wireless_lower

/-! ### The square -/

theorem sq_mem_corner (a b : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (!₂[a, b] : E) ∈ unitSquare := by
  intro i
  fin_cases i
  · show a ∈ Set.Icc (0:ℝ) 1
    rcases ha with rfl | rfl <;> norm_num
  · show b ∈ Set.Icc (0:ℝ) 1
    rcases hb with rfl | rfl <;> norm_num

theorem sqLegs_mem : ∀ x ∈ sqLegs, x.1 ∈ unitSquare := by
  intro x hx
  simp only [sqLegs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact sq_mem_corner 0 0 (Or.inl rfl) (Or.inl rfl)
  · exact sq_mem_corner 1 0 (Or.inr rfl) (Or.inl rfl)
  · exact sq_mem_corner 1 1 (Or.inr rfl) (Or.inr rfl)
  · exact sq_mem_corner 0 1 (Or.inl rfl) (Or.inr rfl)
  · exact sq_mem_corner 0 0 (Or.inl rfl) (Or.inl rfl)

theorem sqLegs_legal {s : E} (hs : s ∈ unitSquare) : Legal s sqLegs := by
  refine ⟨two_pos, ?_, one_pos, dist_sq01.le, one_pos, dist_sq12.le, one_pos, dist_sq23.le,
    one_pos, dist_sq30.le, trivial⟩
  have h0 := hs 0
  have h1 := hs 1
  rw [pt_eta s, sq0, dist_pt]
  rw [show (2:ℝ) = Real.sqrt 4 by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- The tour of the square passes every point of its boundary by the time `6`. -/
theorem sqLegs_cover {s x : E} (hs : s ∈ unitSquare) (hx : SquareExit x) :
    ∃ t, 0 ≤ t ∧ t ≤ 6 ∧ poly s sqLegs t = x := by
  have hl := sqLegs_legal hs
  have hl1 := hl.2.2
  have hl2 := hl1.2.2
  have hl3 := hl2.2.2
  have hl4 := hl3.2.2
  obtain ⟨hxs, i, hi⟩ := hx
  have h0 := hxs 0
  have h1 := hxs 1
  have hseg : x ∈ segment ℝ sq0 sq1 ∨ x ∈ segment ℝ sq1 sq2 ∨ x ∈ segment ℝ sq2 sq3 ∨
      x ∈ segment ℝ sq3 sq0 := by
    simp only [segment_eq_image_lineMap]
    have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi01 with rfl | rfl <;> rcases hi with hi | hi
    · right; right; right
      refine ⟨1 - x 1, ⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
      rw [pt_eta x]; ext j; fin_cases j <;> simp [AffineMap.lineMap_apply_module, sq3, sq0, hi]
    · right; left
      refine ⟨x 1, ⟨h1.1, h1.2⟩, ?_⟩
      rw [pt_eta x]; ext j; fin_cases j <;> simp [AffineMap.lineMap_apply_module, sq1, sq2, hi]
    · left
      refine ⟨x 0, ⟨h0.1, h0.2⟩, ?_⟩
      rw [pt_eta x]; ext j; fin_cases j <;> simp [AffineMap.lineMap_apply_module, sq0, sq1, hi]
    · right; right; left
      refine ⟨1 - x 0, ⟨by linarith [h0.2], by linarith [h0.1]⟩, ?_⟩
      rw [pt_eta x]; ext j; fin_cases j <;> simp [AffineMap.lineMap_apply_module, sq2, sq3, hi]
  rcases hseg with h | h | h | h
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(sq2, 1), (sq3, 1), (sq0, 1)])
      one_pos h
    exact ⟨2 + t, by linarith, by linarith, poly_hits_tail two_pos hl1 ht0 hp⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(sq3, 1), (sq0, 1)]) one_pos h
    exact ⟨2 + (1 + t), by linarith, by linarith,
      poly_hits_tail two_pos hl1 (by linarith) (poly_hits_tail one_pos hl2 ht0 hp)⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := [(sq0, 1)]) one_pos h
    exact ⟨2 + (1 + (1 + t)), by linarith, by linarith,
      poly_hits_tail two_pos hl1 (by linarith) (poly_hits_tail one_pos hl2 (by linarith)
        (poly_hits_tail one_pos hl3 ht0 hp))⟩
  · obtain ⟨t, ht0, ht1, hp⟩ := poly_hits_head (rest := []) one_pos h
    exact ⟨2 + (1 + (1 + (1 + t))), by linarith, by linarith,
      poly_hits_tail two_pos hl1 (by linarith) (poly_hits_tail one_pos hl2 (by linarith)
        (poly_hits_tail one_pos hl3 (by linarith) (poly_hits_tail one_pos hl4 ht0 hp)))⟩

theorem sq_facts {P : Parts} (hd : P.domain = Family.Domain.Square.meaning)
    (w : SearchInstance) (hw : WellFormed P w) :
    w.start ∈ unitSquare ∧ w.domain = unitSquare ∧ Legal w.start sqLegs := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨-, hD, -, hs⟩ := hdom
  have hs' : w.start ∈ unitSquare := hs ▸ squareCentroid_mem_unitSquare
  exact ⟨hs', hD, sqLegs_legal hs'⟩

theorem sq_cover {P : Parts} (hd : P.domain = Family.Domain.Square.meaning)
    (w : SearchInstance) (hw : WellFormed P w) :
    w.hidden ∈ w.exits ∧ ∃ t, 0 ≤ t ∧ t ≤ 6 ∧ poly w.start sqLegs t = w.hidden := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨hex, hD, hmem, hs⟩ := hdom
  have hs' : w.start ∈ unitSquare := hs ▸ squareCentroid_mem_unitSquare
  exact ⟨hmem, sqLegs_cover hs' hex⟩

theorem sqb_facts {P : Parts} (hd : P.domain = Family.Domain.SquareBoundary.meaning)
    (w : SearchInstance) (hw : WellFormed P w) :
    w.start ∈ unitSquare ∧ w.domain = unitSquare ∧ Legal w.start sqLegs := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨⟨hs, -⟩, hD, -⟩ := hdom
  exact ⟨hs.1, hD, sqLegs_legal hs.1⟩

theorem sqb_cover {P : Parts} (hd : P.domain = Family.Domain.SquareBoundary.meaning)
    (w : SearchInstance) (hw : WellFormed P w) :
    w.hidden ∈ w.exits ∧ ∃ t, 0 ≤ t ∧ t ≤ 6 ∧ poly w.start sqLegs t = w.hidden := by
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨⟨hs, hex⟩, -, hmem⟩ := hdom
  exact ⟨hmem, sqLegs_cover hs.1 hex⟩

/-- **The square tour of every team `k ≥ 1`** solves every instance of
`square-many-wireless` it admits, from every start. -/
theorem square_tour_all_teams (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Models.model_square_many_wireless.Algo,
      Models.model_square_many_wireless.agents A = k ∧ ∀ w,
        Models.model_square_many_wireless.admits A w →
          Models.model_square_many_wireless.Solves A w :=
  ⟨⟨polyTour k sqLegs 6, polyTour_admissible (P := Models.parts_square_many_wireless) rfl hk
      sqLegs 6 convex_unitSquare sqLegs_mem (sq_facts rfl) rfl (Or.inl rfl)
      Model.Algorithm.Deterministic.admitsCoinFree⟩, rfl,
    fun w _ => polyTour_solves_all (P := Models.parts_square_many_wireless)
      rfl rfl rfl rfl hk convex_unitSquare sqLegs_mem (sq_facts rfl)
      (sq_cover rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree w⟩

/-- The centre instance of the square, for a team of `k`. -/
noncomputable def sqWorld (k : ℕ) (hk : 1 ≤ k) : Models.model_square_many_wireless.World :=
  ⟨polyInstance .square k squareCentroid sq0,
    polyInstance_wf (P := Models.parts_square_many_wireless) (Or.inr rfl) rfl hk hk
      ⟨sqV_exit 0, rfl, Finset.mem_singleton_self _, rfl⟩ trivial (fun h => nomatch h)⟩

/-- **`obligation_lb_Czyzowicz2015Wireless_square_many_wireless_0`**: any number of
wireless robots need `3√2/2`, over the generated model. -/
theorem Czyzowicz2015Wireless_square_many_wireless_lower :
    Claims.evacuation.obligation_lb_Czyzowicz2015Wireless_square_many_wireless_0
      Models.model_square_many_wireless Models.model_square_many_wireless_assumptions := by
  change RNeeds Models.model_square_many_wireless (3 * Real.sqrt 2 / 2)
  refine RNeeds.of_attained ?_
  intro A hsol
  refine ⟨sqWorld A.val.k A.property.1, ?_⟩
  change 3 * Real.sqrt 2 / 2 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  exact square_centre_lower A (fun w _ hw => hsol w hw)

/-- The instance of `square-boundary-two-wireless` with the start and the exit at the corner
`sq0` is well formed. -/
theorem sqbInstance_wf :
    WellFormed Models.parts_square_boundary_two_wireless (polyInstance .squareBoundary 2 sq0 sq0) := by
  refine ⟨rfl, ?_, ⟨⟨sqV_exit 0, sqV_exit 0⟩, rfl, Finset.mem_singleton_self _⟩,
    show 0 < 2 by norm_num, show 0 < 2 by norm_num, ?_, trivial, fun h => nomatch h⟩
  · show ({sq0} : Finset E).card = 1; simp
  · show (∅ : Finset ℕ).card ≤ _; simp

/-- `obligation_Czyzowicz2015Wireless_square_boundary_two_wireless_0`, **weakened** (the
generated obligation leaves the time unconstrained): the square tour of two robots solves
every instance, from every start on the boundary. -/
theorem Czyzowicz2015Wireless_square_boundary_two_wireless_0_weakened :
    Claim Models.model_square_boundary_two_wireless Bound.finite Bound.finite Bound.finite
      Bound.finite :=
  ⟨⟨polyTour 2 sqLegs 6, polyTour_admissible (P := Models.parts_square_boundary_two_wireless) rfl
      (show 2 = 2 from rfl) sqLegs 6 convex_unitSquare sqLegs_mem (sqb_facts rfl) rfl (Or.inl rfl)
      Model.Algorithm.Deterministic.admitsCoinFree⟩,
    trivial, trivial, trivial, trivial, ⟨⟨polyInstance .squareBoundary 2 sq0 sq0, sqbInstance_wf⟩, rfl⟩,
    fun w _ => polyTour_solves_all (P := Models.parts_square_boundary_two_wireless)
      rfl rfl rfl rfl (show 2 = 2 from rfl) convex_unitSquare sqLegs_mem
      (sqb_facts rfl) (sqb_cover rfl) rfl (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree w⟩

/-- Smaller values exist in the two lower-bound models: the idle algorithm, of cost `0`,
is admitted on every instance of its team. -/
theorem smaller_cost_admitted (k : ℕ) (hk : 1 ≤ k) :
    (∃ A : Models.model_triangle_many_wireless.Algo, ∀ w, w.1.k = k →
      Models.model_triangle_many_wireless.admits A w ∧
        Models.model_triangle_many_wireless.cost A w = 0) ∧
    (∃ A : Models.model_square_many_wireless.Algo, ∀ w, w.1.k = k →
      Models.model_square_many_wireless.admits A w ∧
        Models.model_square_many_wireless.cost A w = 0) := by
  refine ⟨⟨⟨idleStrategy k, idleStrategy_admissible Models.parts_triangle_many_wireless hk rfl
        (Or.inl rfl) triangle_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩,
      fun w hw => ⟨hw, ?_⟩⟩,
    ⟨⟨idleStrategy k, idleStrategy_admissible Models.parts_square_many_wireless hk rfl
        (Or.inl rfl) square_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩,
      fun w hw => ⟨hw, ?_⟩⟩⟩ <;>
  · change (idleStrategy k).dist.expect (fun _ => (idleStrategy k).T) = 0
    rw [SearchDistribution.expect_const]; rfl

end MobilityMatters.Survey.EvacuationRows.Polygons
