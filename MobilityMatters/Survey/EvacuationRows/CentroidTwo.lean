module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.Split
public import MobilityMatters.Survey.Evacuation.Models.TriangleCentroidTwoWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.TriangleCentroidTwoWireless

@[expose] public section

/-!
# Two wireless robots from the centroid of the triangle: `3/2 + √3/6`

The upper bound of [Czyzowicz2015Wireless] Theorem 2 at the centroid
(`obligation_Czyzowicz2015Wireless_triangle_centroid_two_wireless_0`), over the generated
model `triangle-centroid-two-wireless`.

**The algorithm.**  Let `y = √3/6` be the distance from the centroid `O` to the midpoint `M`
of the side `AB`.  Both robots walk from `O` to `M` (time `y`); robot `0` then walks
`M → A → C`, robot `1` walks `M → B → C` (time `1/2 + 1` each).  At the **first** time a
robot is at the exit (`BaseData.firstHit`), it broadcasts, and every robot walks straight to
the exit (`BaseData.wireless`).

**The bound.**  If some robot is at the exit `x` at the time `τ`, every robot reaches `x`
by `τ + dist (its position at τ) x` (`BaseData.wRun_reach`: the first discovery is at most
`τ`, and a robot moves at most `τ - F` in between).  With `τ` the time the walk above passes
`x`:
* `x` on `AB`, at distance `a/2` from `M`: `τ = y + a/2`, the other robot is at the
  symmetric point, at distance `a`, so `τ + a = y + 3a/2 ≤ y + 3/2`;
* `x` on `AC` (or `BC`), at distance `a` from `A` (from `B`): `τ = y + 1/2 + a`, the other
  robot is at the same height on the other side, at distance `1 - a`, so the bound is
  `y + 3/2` exactly.
This is the paper's argument.

**Admissibility** (`BaseData.wireless_admissible`): the robots start at the centroid, move
at unit speed inside the triangle, and their motion depends on the exit only after its first
discovery, whose finder is the news of `CommOk .wireless`.  The generic part (`BaseData`)
is the wireless algorithm of `Split.lean` for any family of exit-independent unit-speed
explorations, not only the split ones.
-/

namespace MobilityMatters.Survey.EvacuationRows.CentroidTwo

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationPolygons
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationRows.Polyline
open MobilityMatters.Survey.EvacuationRows.Polygons
open MobilityMatters.Survey.EvacuationRows.Split

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The wireless algorithm over any exploration -/

/-- Exit-independent unit-speed explorations of a team of `k` robots, from `c`, inside
the convex domain `D`. -/
structure BaseData (k : ℕ) where
  D : Set E
  c : E
  base : Fin k → ℝ → E
  convex : Convex ℝ D
  base_zero : ∀ i, base i 0 = c
  base_lip : ∀ i, Lip1 (base i)
  base_mem : ∀ i t, base i t ∈ D

namespace BaseData

variable {k : ℕ} (S : BaseData k)

/-- The times at which some robot is at the point `x`. -/
def hitSet (x : E) : Set ℝ := {t | 0 ≤ t ∧ ∃ i, S.base i t = x}

/-- The **first time** some robot is at `x`. -/
noncomputable def firstHit (x : E) : ℝ := sInf (S.hitSet x)

/-- The first hit time of `x` is nonnegative. Every time in `S.hitSet x` is nonnegative by the definition of `hitSet`, so the infimum `S.firstHit x` is nonnegative. -/
theorem firstHit_nonneg (x : E) : 0 ≤ S.firstHit x :=
  Real.sInf_nonneg (fun _ ht => ht.1)

/-- **The first discovery is a discovery**, and it is at most every hit time. -/
theorem firstHit_spec {x : E} (hne : (S.hitSet x).Nonempty) :
    (∃ j, S.base j (S.firstHit x) = x) ∧ ∀ t ∈ S.hitSet x, S.firstHit x ≤ t := by
  classical
  have hsp : ∀ i, SpeedBounded 1 (S.base i) := fun i => (S.base_lip i).speedBounded
  choose! a ha0 hax hamin using
    fun i (h : ∃ t, 0 ≤ t ∧ S.base i t = x) => hit_spec (hsp i) h
  obtain ⟨t₀, ht₀, j₀, hj₀⟩ := hne
  let A := Finset.univ.filter (fun i : Fin k => ∃ t, 0 ≤ t ∧ S.base i t = x)
  have hA : A.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀, ht₀, hj₀⟩⟩
  obtain ⟨i₀, hi₀A, hi₀min⟩ := A.exists_min_image a hA
  have hi₀ : ∃ t, 0 ≤ t ∧ S.base i₀ t = x := (Finset.mem_filter.mp hi₀A).2
  have hleast : IsLeast (S.hitSet x) (a i₀) := by
    refine ⟨⟨ha0 i₀ hi₀, i₀, hax i₀ hi₀⟩, ?_⟩
    rintro t ⟨ht0, i, hi⟩
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht0, hi⟩
    exact (hi₀min i hiA).trans (hamin i ⟨t, ht0, hi⟩ t ht0 hi)
  have hF : S.firstHit x = a i₀ := hleast.csInf_eq
  refine ⟨⟨i₀, ?_⟩, fun t ht => ?_⟩
  · rw [hF]; exact hax i₀ hi₀
  · rw [hF]; exact hleast.2 ht

/-- Robot `i` explores until the first discovery of `x`, then walks straight to `x`. -/
noncomputable def wRun (x : E) (i : Fin k) : ℝ → E :=
  glue (S.firstHit x) (S.base i) (go (S.base i (S.firstHit x)) x)

/-- **The wireless algorithm** over the explorations, with the deadline `T`. -/
noncomputable def wireless (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => S.wRun w.hidden i t
  T := T
  reports := fun w i t => if S.wRun w.hidden i t = w.hidden then some w.hidden else none

/-- At time `0`, robot `i` of the wireless run for exit `x` is at the common start `S.c`. Time `0` is no later than `S.firstHit x` by `firstHit_nonneg`, so `wRun` still follows `S.base i`, and `S.base i 0 = S.c`. -/
theorem wRun_zero (x : E) (i : Fin k) : S.wRun x i 0 = S.c := by
  unfold wRun
  rw [glue_before _ _ (S.firstHit_nonneg x), S.base_zero]

/-- The wireless run `S.wRun x i` for exit `x` is `Lip1`: it moves at unit speed. Before `S.firstHit x` it follows the unit-speed exploration `S.base i`, and afterwards it follows the straight walk `go` to `x`, which starts at `S.base i (S.firstHit x)`. -/
theorem wRun_lip (x : E) (i : Fin k) : Lip1 (S.wRun x i) :=
  glue_lip (S.firstHit_nonneg x) (S.base_lip i) (go_lip1 _ _) (go_zero _ _)

/-- If the exit `x` lies in the domain `S.D`, then robot `i` of the wireless run stays in `S.D` at every time `t` with `0 ≤ t`. Before `S.firstHit x` this is `S.base_mem`; afterwards it is the straight walk `go` from a point of `S.D` to `x`, which stays in `S.D` by convexity of `S.D`. -/
theorem wRun_mem {x : E} (hx : x ∈ S.D) (i : Fin k) (t : ℝ) (ht : 0 ≤ t) :
    S.wRun x i t ∈ S.D :=
  glue_mem (fun t _ => S.base_mem i t)
    (fun t _ => go_mem S.convex (S.base_mem i _) hx t) t ht

/-- **If some robot is at `x` at the time `τ`, robot `i` reaches `x` by
`τ + dist (base i τ) x`.** -/
theorem wRun_reach {x : E} {τ : ℝ} (hτ : τ ∈ S.hitSet x) (i : Fin k) :
    ∃ t, 0 ≤ t ∧ t ≤ τ + dist (S.base i τ) x ∧ S.wRun x i t = x := by
  have hF : S.firstHit x ≤ τ := (S.firstHit_spec ⟨τ, hτ⟩).2 τ hτ
  set F := S.firstHit x
  have hF0 : 0 ≤ F := S.firstHit_nonneg x
  have hmove : dist (S.base i F) (S.base i τ) ≤ τ - F := S.base_lip i F τ hF0 hF
  have htri := dist_triangle (S.base i F) (S.base i τ) x
  refine ⟨F + dist (S.base i F) x, by positivity, by linarith, glue_go_reach _ _ _⟩

/-- The instances the algorithm is run on: they start at `c`, in the domain `D`, and some
robot of the exploration passes their exit. -/
def Fits (P : Parts) : Prop :=
  ∀ w, WellFormed P w → w.start = S.c ∧ w.domain = S.D ∧ w.hidden ∈ S.D ∧
    (S.hitSet w.hidden).Nonempty

/-- **The wireless algorithm is admissible**: it starts at `c`, moves at unit speed in the
domain, ignores the random choices, and its robots change their motion only after the first
discovery of the exit, which is broadcast (`Wireless`). -/
theorem wireless_admissible {P : Parts} (hc : P.communication = Model.Communication.Wireless.meaning)
    (hf : P.faults = Model.Faults.None.meaning) (hs : P.speeds = Model.Speeds.Equal.meaning)
    (hk : P.robots.ok k) (T : ℝ) (hfit : S.Fits P)  (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (S.wireless T) := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    rw [(hfit w hw).1]
    exact S.wRun_zero _ i
  · intro w _
    rw [hs]
    exact (fun i => (S.wRun_lip _ i).speedBounded)
  · intro w hw r i t ht
    obtain ⟨-, hD, hx, -⟩ := hfit w hw
    rw [hD]
    exact S.wRun_mem hx i t ht
  · intro w w' hw hw'
    unfold Compose.CommOk
    rw [hf, hc]
    intro _ r i s hne
    have hne' : S.wRun w.hidden i s ≠ S.wRun w'.hidden i s := hne
    have key : ∀ (v : SearchInstance), WellFormed P v → S.firstHit v.hidden < s →
        ∃ j, 0 ≤ S.firstHit v.hidden ∧ S.firstHit v.hidden ≤ s ∧
          S.wRun v.hidden j (S.firstHit v.hidden) = v.hidden := by
      intro v hv hlt
      obtain ⟨-, -, -, hne⟩ := hfit v hv
      obtain ⟨⟨j, hj⟩, -⟩ := S.firstHit_spec hne
      refine ⟨j, S.firstHit_nonneg _, hlt.le, ?_⟩
      unfold wRun
      rw [glue_before _ _ le_rfl, hj]
    by_cases h1 : s ≤ S.firstHit w.hidden
    · by_cases h2 : s ≤ S.firstHit w'.hidden
      · exact absurd (by unfold wRun; rw [glue_before _ _ h1, glue_before _ _ h2]) hne'
      · obtain ⟨j, hF0, hFs, hj⟩ := key w' hw' (lt_of_not_ge h2)
        exact ⟨j, _, hF0, hFs, Or.inr ⟨hFs, _, hF0, le_rfl, hj⟩⟩
    · obtain ⟨j, hF0, hFs, hj⟩ := key w hw (lt_of_not_ge h1)
      exact ⟨j, _, hF0, hFs, Or.inl ⟨hFs, _, hF0, le_rfl, hj⟩⟩
  · intro w _
    rw [hf]
    intro i
    exact reports_reliable (fun _ _ => rfl) i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rw [hs]
    intro _ i
    rfl

end BaseData

/-! ## The two walks of the triangle -/

/-- The midpoint of the side `AB`. -/
noncomputable def midAB : E := !₂[1 / 2, 0]

/-- The distance from the centroid to the midpoint of a side, `√3/6`. -/
noncomputable def yc : ℝ := Real.sqrt 3 / 6

/-- The centroid distance `yc = Real.sqrt 3 / 6` is positive. -/
theorem yc_pos : 0 < yc := by unfold yc; positivity

/-- Robot `0`: `O → M → A → C`; robot `1`: `O → M → B → C`. -/
noncomputable def legs (i : Fin 2) : List (E × ℝ) :=
  [(midAB, yc), (if i = 0 then triangleA else triangleB, 1 / 2), (triangleC, 1)]

/-- The distance from the triangle centroid `triangleCentroid` to the midpoint `midAB` of the side `AB` is exactly `yc`. -/
theorem dist_OM : dist triangleCentroid midAB = yc :=
  dist_of_sq (le_of_lt yc_pos) (dist_pt _ _ _ _) (by unfold yc; nlinarith [sqrt3_sq])

/-- The walk `legs i`, starting at `triangleCentroid`, is legal for either robot `i : Fin 2`: its first leg goes to `midAB` in time `yc`, its second leg goes to `triangleA` if `i = 0` and to `triangleB` otherwise in time `1 / 2`, and its third leg goes to `triangleC` in time `1`, with each leg's duration at least its distance. -/
theorem legs_legal (i : Fin 2) : Legal triangleCentroid (legs i) := by
  refine ⟨yc_pos, dist_OM.le, by norm_num, ?_, one_pos, ?_, trivial⟩
  · split_ifs
    · exact (dist_of_sq (by norm_num) (dist_pt _ _ _ _) (by norm_num)).le
    · exact (dist_of_sq (by norm_num) (dist_pt _ _ _ _) (by norm_num)).le
  · split_ifs
    · exact ((dist_comm _ _).trans dist_CA).le
    · exact dist_BC.le

/-- The midpoint `midAB` of the side `AB` lies in the unit triangle `unitTriangle`. -/
theorem midAB_mem : midAB ∈ unitTriangle :=
  mem_unitTriangle_of_halfplanes (by change (0 : ℝ) ≤ 0; exact le_rfl)
    (by change (0 : ℝ) ≤ Real.sqrt 3 * (1 / 2); positivity)
    (by change (0 : ℝ) ≤ Real.sqrt 3 * (1 - 1 / 2); positivity)

/-- Every endpoint occurring in `legs i` lies in the unit triangle: the first endpoint is `midAB`, the second is `triangleA` if `i = 0` and `triangleB` otherwise, and the third is `triangleC`. -/
theorem legs_mem (i : Fin 2) : ∀ x ∈ legs i, x.1 ∈ unitTriangle := by
  obtain ⟨hA, hB, hC⟩ := triangleVertices_mem_unitTriangle
  intro x hx
  simp only [legs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact midAB_mem
  · split_ifs
    · exact hA
    · exact hB
  · exact hC

/-- The two explorations. -/
noncomputable def triBase : BaseData 2 where
  D := unitTriangle
  c := triangleCentroid
  base := fun i => poly triangleCentroid (legs i)
  convex := convex_unitTriangle
  base_zero := fun i => poly_zero _ _ (legs_legal i)
  base_lip := fun i s t _ hst => poly_speed _ _ (legs_legal i) s t hst
  base_mem := fun i => poly_mem convex_unitTriangle _ _ triangleCentroid_mem_unitTriangle
    (legs_mem i)

/-- One leg of a polyline, explicitly. -/
theorem poly_leg {p q : E} {d : ℝ} (rest : List (E × ℝ)) (hd : 0 < d) {t : ℝ} (ht0 : 0 ≤ t)
    (htd : t ≤ d) : poly p ((q, d) :: rest) t = AffineMap.lineMap p q (t / d) := by
  simp only [poly, if_pos htd, legPos]
  rw [clampUnit_of_mem (div_nonneg ht0 hd.le) ((div_le_one hd).mpr htd)]

/-- The position on the second leg, at the time `yc + a/2`. -/
theorem base_second (i : Fin 2) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    triBase.base i (yc + a / 2) =
      AffineMap.lineMap midAB (if i = 0 then triangleA else triangleB) a := by
  show poly triangleCentroid (legs i) (yc + a / 2) = _
  have hl := (legs_legal i).2.2
  unfold legs
  rw [poly_hits_tail yc_pos hl (by linarith) rfl, poly_leg _ (by norm_num) (by linarith)
    (by linarith)]
  congr 1
  ring

/-- The position on the third leg, at the time `yc + 1/2 + a`. -/
theorem base_third (i : Fin 2) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    triBase.base i (yc + (1 / 2 + a)) =
      AffineMap.lineMap (if i = 0 then triangleA else triangleB) triangleC a := by
  show poly triangleCentroid (legs i) (yc + (1 / 2 + a)) = _
  have hl := (legs_legal i).2.2
  have hl2 := hl.2.2
  unfold legs
  rw [poly_hits_tail yc_pos hl (by linarith) rfl,
    poly_hits_tail (by norm_num) hl2 ha0 rfl, poly_leg _ one_pos ha0 ha1, div_one]

/-- The affine map `AffineMap.lineMap` from `!₂[a, b]` to `!₂[c, d]`, evaluated at parameter `s`, is the coordinatewise interpolation `!₂[a + s * (c - a), b + s * (d - b)]`. -/
theorem lineMap_pt (a b c d s : ℝ) :
    AffineMap.lineMap (!₂[a, b] : E) !₂[c, d] s = !₂[a + s * (c - a), b + s * (d - b)] := by
  ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module] <;> ring

/-- If the first coordinates agree (`h1 : a = c`) and the second coordinates agree (`h2 : b = d`), then the points `!₂[a, b]` and `!₂[c, d]` are equal. -/
theorem pt_eq {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : (!₂[a, b] : E) = !₂[c, d] := by
  rw [h1, h2]

/-- For `0 ≤ a ≤ 1`, robot `0` of `triBase` at time `yc + a / 2` is at `!₂[1 / 2 - a / 2, 0]`: on its second leg from `midAB` towards `triangleA`, at fraction `a` along that leg. -/
theorem pos2_0 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    triBase.base 0 (yc + a / 2) = !₂[1 / 2 - a / 2, 0] := by
  rw [base_second 0 ha0 ha1, if_pos rfl]
  simp only [midAB, triangleA]
  rw [lineMap_pt]; exact pt_eq (by ring) (by ring)

theorem pos2_1 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    triBase.base 1 (yc + a / 2) = !₂[1 / 2 + a / 2, 0] := by
  rw [base_second 1 ha0 ha1, if_neg (by decide)]
  simp only [midAB, triangleB]
  rw [lineMap_pt]; exact pt_eq (by ring) (by ring)

theorem pos3_0 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    triBase.base 0 (yc + (1 / 2 + a)) = !₂[a / 2, a * (Real.sqrt 3 / 2)] := by
  rw [base_third 0 ha0 ha1, if_pos rfl]
  simp only [triangleA, triangleC]
  rw [lineMap_pt]; exact pt_eq (by ring) (by ring)

theorem pos3_1 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    triBase.base 1 (yc + (1 / 2 + a)) = !₂[1 - a / 2, a * (Real.sqrt 3 / 2)] := by
  rw [base_third 1 ha0 ha1, if_neg (by decide)]
  simp only [triangleB, triangleC]
  rw [lineMap_pt]; exact pt_eq (by ring) (by ring)

theorem dist_eq_of_sq' {a b c d r : ℝ} (hr : 0 ≤ r) (h : (a - c) ^ 2 + (b - d) ^ 2 = r ^ 2) :
    dist (!₂[a, b] : E) !₂[c, d] = r :=
  dist_of_sq hr (dist_pt _ _ _ _) h

/-- **Every exit of the boundary is passed by some robot at a time `τ` from which every
robot is within `3/2 + yc - τ` of it.** -/
theorem tri_cover_two {x : E} (hx : x ∈ frontier unitTriangle) :
    ∃ τ, τ ∈ triBase.hitSet x ∧ ∀ j, τ + dist (triBase.base j τ) x ≤ 3 / 2 + yc := by
  have hyc := yc_pos
  rcases triangle_frontier_edges hx with h | h | h <;>
    rw [segment_eq_image_lineMap] at h <;> obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := h
  · -- the side `AB`, at the parameter `s` from `A`
    have hx : AffineMap.lineMap triangleA triangleB s = (!₂[s, 0] : E) := by
      simp only [triangleA, triangleB]; rw [lineMap_pt]; exact pt_eq (by ring) (by ring)
    rw [hx]
    rcases le_total s (1 / 2) with hs | hs
    · -- found by robot `0` at `a = 1 - 2s`
      have e0 := pos2_0 (a := 1 - 2 * s) (by linarith) (by linarith)
      have e1 := pos2_1 (a := 1 - 2 * s) (by linarith) (by linarith)
      refine ⟨yc + (1 - 2 * s) / 2, ⟨by linarith, 0, ?_⟩, ?_⟩
      · rw [e0]; exact pt_eq (by ring) (by ring)
      · rw [Fin.forall_fin_two, e0, e1,
          dist_eq_of_sq' (r := 0) le_rfl (by ring), dist_eq_of_sq' (r := 1 - 2 * s) (by linarith) (by ring)]
        constructor <;> linarith
    · -- found by robot `1` at `a = 2s - 1`
      have e0 := pos2_0 (a := 2 * s - 1) (by linarith) (by linarith)
      have e1 := pos2_1 (a := 2 * s - 1) (by linarith) (by linarith)
      refine ⟨yc + (2 * s - 1) / 2, ⟨by linarith, 1, ?_⟩, ?_⟩
      · rw [e1]; exact pt_eq (by ring) (by ring)
      · rw [Fin.forall_fin_two, e0, e1,
          dist_eq_of_sq' (r := 2 * s - 1) (by linarith) (by ring), dist_eq_of_sq' (r := 0) le_rfl (by ring)]
        constructor <;> linarith
  · -- the side `BC`, at the parameter `s` from `B`: robot `1`
    have hx : AffineMap.lineMap triangleB triangleC s =
        (!₂[1 - s / 2, s * (Real.sqrt 3 / 2)] : E) := by
      simp only [triangleB, triangleC]; rw [lineMap_pt]; exact pt_eq (by ring) (by ring)
    rw [hx]
    have e0 := pos3_0 hs0 hs1
    have e1 := pos3_1 hs0 hs1
    refine ⟨yc + (1 / 2 + s), ⟨by linarith, 1, e1⟩, ?_⟩
    rw [Fin.forall_fin_two, e0, e1,
      dist_eq_of_sq' (r := 1 - s) (by linarith) (by ring), dist_eq_of_sq' (r := 0) le_rfl (by ring)]
    constructor <;> linarith
  · -- the side `CA`, at the parameter `s` from `C`: robot `0` at `a = 1 - s`
    have hx : AffineMap.lineMap triangleC triangleA s =
        (!₂[(1 - s) / 2, (1 - s) * (Real.sqrt 3 / 2)] : E) := by
      simp only [triangleA, triangleC]; rw [lineMap_pt]; exact pt_eq (by ring) (by ring)
    rw [hx]
    have e0 := pos3_0 (a := 1 - s) (by linarith) (by linarith)
    have e1 := pos3_1 (a := 1 - s) (by linarith) (by linarith)
    refine ⟨yc + (1 / 2 + (1 - s)), ⟨by linarith, 0, e0⟩, ?_⟩
    rw [Fin.forall_fin_two, e0, e1,
      dist_eq_of_sq' (r := 0) le_rfl (by ring), dist_eq_of_sq' (r := s) hs0 (by ring)]
    constructor <;> linarith

/-! ## The row -/

theorem tri_fits_two {P : Parts} (hd : P.domain = Family.Domain.Triangle.meaning) : triBase.Fits P := by
  intro w hw
  have hdom := hw.2.2.1
  rw [hd] at hdom
  obtain ⟨hex, hD, -, hs⟩ := hdom
  obtain ⟨τ, hτ, -⟩ := tri_cover_two hex
  exact ⟨hs, hD, isClosed_unitTriangle.frontier_subset hex, τ, hτ⟩

/-- The algorithm of the row, with its deadline `3/2 + √3/6`. -/
noncomputable def centroidAlgo : Models.model_triangle_centroid_two_wireless.Algo :=
  ⟨triBase.wireless (3 / 2 + Real.sqrt 3 / 6),
    triBase.wireless_admissible (P := Models.parts_triangle_centroid_two_wireless) rfl rfl rfl
      (show 2 = 2 from rfl) _ (tri_fits_two rfl) rfl Model.Algorithm.Deterministic.admitsCoinFree⟩

theorem centroidAlgo_cost (w : Models.model_triangle_centroid_two_wireless.World) :
    Models.model_triangle_centroid_two_wireless.cost centroidAlgo w = 3 / 2 + Real.sqrt 3 / 6 := by
  change (triBase.wireless (3 / 2 + Real.sqrt 3 / 6)).dist.expect
    (fun _ => 3 / 2 + Real.sqrt 3 / 6) = _
  rw [SearchDistribution.expect_const]

theorem centroidAlgo_solves (w : Models.model_triangle_centroid_two_wireless.World) :
    Models.model_triangle_centroid_two_wireless.Solves centroidAlgo w := by
  show ∀ i : Fin 2, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧ t ≤ 3 / 2 + Real.sqrt 3 / 6 ∧
    ∃ e ∈ w.1.exits, triBase.wRun w.1.hidden i t = e
  intro i _
  obtain ⟨hex, -, hmem, -⟩ := w.2.2.2.1
  obtain ⟨τ, hτ, hall⟩ := tri_cover_two hex
  obtain ⟨t, ht0, htT, ht⟩ := triBase.wRun_reach hτ i
  have := hall i
  unfold yc at this
  exact ⟨t, ht0, by linarith, _, hmem, ht⟩

/-- The centroid instance of the triangle with the exit at `A`, for the team of `2`. -/
noncomputable def centroidWorld : Models.model_triangle_centroid_two_wireless.World :=
  ⟨Polygons.polyInstance .triangle 2 triangleCentroid triangleA,
    Polygons.polyInstance_wf (P := Models.parts_triangle_centroid_two_wireless) (Or.inl rfl) rfl rfl
      (by norm_num) ⟨triangleVertex_mem_frontier.1, rfl, Finset.mem_singleton_self _, rfl⟩ trivial
      (fun h => nomatch h)⟩

/-- **[Czyzowicz2015Wireless] Theorem 2 at the centroid, upper bound**: two wireless robots
evacuate the triangle from its centroid by `3/2 + √3/6`, over the generated model. -/
theorem Czyzowicz2015Wireless_triangle_centroid_two_wireless_0 :
    Claims.evacuation.obligation_Czyzowicz2015Wireless_triangle_centroid_two_wireless_0
      Models.model_triangle_centroid_two_wireless
      Models.model_triangle_centroid_two_wireless_assumptions :=
  ⟨centroidAlgo, trivial, trivial, trivial, fun w => (centroidAlgo_cost w).le,
    ⟨centroidWorld, rfl⟩, fun w _ => centroidAlgo_solves w⟩

/-- **The upper half of `obligation_optimal_time_triangle_centroid_two_wireless`**: the
measure of the algorithm is exactly `3/2 + √3/6`.  The lower half (the adversary of
[Czyzowicz2015Wireless] Theorem 2) is not proved here. -/
theorem optimal_time_triangle_centroid_two_wireless_upper :
    RClaim Models.model_triangle_centroid_two_wireless Bound.finite Bound.finite Bound.finite
      (RBound.exact (3 / 2 + Real.sqrt 3 / 6)) :=
  ⟨centroidAlgo, trivial, trivial, trivial, fun w => centroidAlgo_cost w,
    ⟨centroidWorld, rfl⟩, fun w _ => centroidAlgo_solves w⟩

end MobilityMatters.Survey.EvacuationRows.CentroidTwo
