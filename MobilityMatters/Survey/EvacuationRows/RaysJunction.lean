module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.Evacuation.Models.RaysJunction
public import MobilityMatters.Formalization.Claims.Evacuation.RaysJunction
public import MobilityMatters.Techniques.Search.Star

@[expose] public section

/-!
# Evacuation on `m` rays from the junction: the rows of [Brandt2020Rays] on the generated model

Hub task 388 (follow-up of audit #228).  The variant `rays_junction` of the family `evacuation`:
`m ≥ 2` rays meet at the junction, every robot starts at the junction, the exit is at an unknown
distance `≥ 1` on an unknown ray, `m` is known (EF1), wireless communication, goal `all`.  Its
deadline is `raysBound m · d` and its measure `raysBound m` (EV-rays-deadline, hub task 228).

| source | Lean name | status |
|---|---|---|
| [Brandt2020Rays] Obs. 1 p. 4 (`s = j`, `k = m`: ratio 3) | `rays_upper` (row `obligation_Brandt2020Rays_rays_junction_0`) | PROVED |
| [Brandt2020Rays] Obs. 2 p. 4 (every `2 ≤ k ≤ m`: no ratio below 3) | `rays_lower` (row `obligation_lb_Brandt2020Rays_rays_junction_0`) | PROVED |
| optimality (tight, 3) | `rays_optimal` (row `obligation_optimal_time_rays_junction`) | PROVED |

**Upper bound** (`upperStrategy k`, `k ≥ 2`).  Robot `i` walks out along ray `i`.  If the exit lies
on the ray of some robot (`found`), that robot stands on it at the time `R = radius`; then (the
communication is wireless) every robot walks back to the junction (time `2R`) and out along the
exit's ray, reaching the exit at `3R = 3 · d`.  On the slice `rays = k` the exit's ray is the ray of
robot `ray`, so every robot evacuates by `3 d`: the claimed ratio `raysBound = 3` is met.  The
strategy is admissible on *every* well-formed instance (any `m`, any team): unit speed, in the star,
common start, causal for wireless communication, reliable reports, no coins.

**Lower bound** (the attained reading; the measure `raysBound m` depends on `m` only).  Take the two
instances of the shape of `w₀` whose exit is `q_b` = the point at distance `1` of ray `b`, `b ∈ {0,1}`.
Let `s_b` be the first time a robot stands on `q_b` in the run of instance `b`; `1 ≤ s_b ≤ c`,
`c = raysBound m`.  The two runs agree up to `min s_0 s_1` (the communication condition `CommOk`).
If `s_a ≤ s_b`, the robot that finds `q_a` stands on `q_a` at the time `s_a ≥ 1` in the run of `b`, and
it must reach `q_b` by `c`; a path of the star from one ray to another passes through the junction
(the crossing lemma), so `c ≥ 1 + 2 = 3`.  This is the argument of [Brandt2020Rays] p. 4 ("the exit
will be on the last ray explored until distance 1 … at least one robot will need a time of
`t = 3Z`").  The argument does not use `k ≤ m` (the bound holds for every team); the row's condition
`team ≤ rays` is carried by the statement, as the source states it.

The separating function and the crossing lemma (`sep`, `crossing`) and the elementary facts on
`rayPoint` are the shared lemma file `Techniques/Search/Star.lean` (hub task 447), also used by
`Survey/LinearSearch/Rays.lean` and `RaysLower.lean`; the old names of this file are kept
(`export`, and `alias` for `star_rayPoint_zero`, `star_dist_same`, `star_dist_zero`, `star_norm`).
-/

namespace MobilityMatters.Survey.EvacuationRows.RaysJunction

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Search
open MobilityMatters.Survey.Evacuation.Models
open Classical

noncomputable section

/-! ## Points of the star

The shared facts are `Techniques/Search/Star.lean` (hub task 447); the old names of this file are
kept as aliases. -/

alias star_rayPoint_zero := MobilityMatters.Techniques.Search.Star.rayPoint_zero
alias star_dist_same := MobilityMatters.Techniques.Search.Star.dist_rayPoint_same
alias star_dist_zero := MobilityMatters.Techniques.Search.Star.dist_rayPoint_zero
alias star_norm := MobilityMatters.Techniques.Search.Star.norm_rayPoint

/-- Two points of the star are at most the sum of their depths apart (through the junction). -/
lemma star_dist_le (m i j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (rayPoint m i a) (rayPoint m j b) ≤ a + b := by
  calc dist (rayPoint m i a) (rayPoint m j b)
      ≤ dist (rayPoint m i a) 0 + dist 0 (rayPoint m j b) := dist_triangle _ _ _
    _ = a + b := by
      rw [star_dist_zero, dist_comm, star_dist_zero, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The point at depth `a ≥ 0` on ray `i` lies in the star of `m` rays (`starPlane m`). -/
lemma star_mem (m i : ℕ) {a : ℝ} (ha : 0 ≤ a) : rayPoint m i a ∈ starPlane m :=
  ⟨i, a, rfl, ha⟩

/-! ## The separating function and the crossing lemma

The one copy is `Techniques/Search/Star.lean` (hub task 447), re-exported here under the old
names. -/

export MobilityMatters.Techniques.Search.Star (kap kap' kap_lt_one kap_lt_kap' kap'_lt_one cos_dich
  cos_other sep sep_continuous sep_rayPoint sep_zero eq_zero_of_sep sep_other_neg sep_self_pos
  continuousOn_of_lip crossing)

/-- **Two rays at depth `1`**: a unit-speed path of the star from the junction that stands at
depth `1` on two different rays, at the times `x ≤ y`, has `y ≥ 3`. -/
lemma three_le_of_two_rays {m : ℕ} (hm : 2 ≤ m) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s)
    (hstar : ∀ t, 0 ≤ t → g t ∈ starPlane m) (h0 : g 0 = 0) {x y : ℝ} (hx0 : 0 ≤ x)
    (hxy : x ≤ y) {a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b)
    (hgx : g x = rayPoint m a 1) (hgy : g y = rayPoint m b 1) : 3 ≤ y := by
  obtain ⟨u, hxu, huy, hgu⟩ := crossing hm hlip hstar hx0 hxy ha hb hne one_pos one_pos hgx hgy
  have h1 := hlip 0 x le_rfl hx0
  rw [h0, hgx, dist_comm, star_dist_zero, abs_of_nonneg zero_le_one] at h1
  have h2 := hlip x u hx0 hxu.le
  rw [hgx, hgu, star_dist_zero, abs_of_nonneg zero_le_one] at h2
  have h3 := hlip u y (by linarith) huy.le
  rw [hgu, hgy, dist_comm, star_dist_zero, abs_of_nonneg zero_le_one] at h3
  linarith

/-! ## The model: solving and the measure -/

/-- The measure of the model is the claimed ratio for the number of rays. -/
lemma cost_eq (alg : model_rays_junction.Algo) (w : model_rays_junction.World) :
    model_rays_junction.cost alg w = alg.1.raysBound w.1.rays := by
  have h : model_rays_junction.cost alg w =
      alg.1.dist.expect (fun _ => alg.1.raysBound w.1.rays) := rfl
  rw [h, SearchDistribution.expect_const]

/-- Solving an instance: every robot that is not faulty stands on an exit by the time
`raysBound m · d`. -/
lemma solves_iff (alg : model_rays_junction.Algo) (w : model_rays_junction.World) :
    model_rays_junction.Solves alg w ↔
      ∀ i : Fin alg.1.k, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧
        t ≤ alg.1.raysBound w.1.rays * dist w.1.start w.1.hidden ∧
        ∃ e ∈ w.1.exits, alg.1.γ w.1 alg.1.coins i t = e :=
  Iff.rfl

/-- A well-formed instance of the `rays_junction` parts satisfies the domain condition of the rays family (`Domain.Rays.meaning.ok`): at least two rays, the exit ray index, radius at least `1`, hidden point, star domain, start at the junction and the exit set. -/
lemma wf_domain {w : SearchInstance} (hw : Compose.WellFormed parts_rays_junction w) :
    Assemble.Search.Assumptions.Family.Domain.Rays.meaning.ok w := hw.2.2.1

/-- A well-formed instance of the `rays_junction` parts has no faulty robot: the faulty set is empty, since its cardinality is at most `0`. -/
lemma wf_faulty {w : SearchInstance} (hw : Compose.WellFormed parts_rays_junction w) :
    w.faulty = ∅ := by
  have h : w.faulty.card ≤ 0 := hw.2.2.2.2.2.1
  exact Finset.card_eq_zero.mp (Nat.le_zero.mp h)

/-! ## The upper bound: one ray per robot, then everybody to the exit -/

/-- After the exit is found at the time `R`: back along ray `i` to the junction (time `2R`),
then out along ray `j` to the depth `R` (time `3R`), and stay. -/
def legPos (m i j : ℕ) (R t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 2 * R then rayPoint m i (R - |t - R|) else rayPoint m j (min (t - 2 * R) R)

/-- The exit lies on the ray of a robot of the team of `k`, at the depth `radius`. -/
def found (k : ℕ) (w : SearchInstance) : Prop :=
  ∃ j : Fin k, rayPoint w.rays j w.radius = w.hidden

/-- The position of robot `i`. -/
def pos (k : ℕ) (w : SearchInstance) (i : Fin k) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if found k w then legPos w.rays i w.ray w.radius t else rayPoint w.rays i t

/-- Before the time `R` (`t ≤ R`, `R ≥ 0`), the leg position of robot `i` is still on its own ray `i` at depth `t`: `legPos m i j R t = rayPoint m i t`. -/
lemma legPos_early {m i j : ℕ} {R t : ℝ} (hR : 0 ≤ R) (ht : t ≤ R) :
    legPos m i j R t = rayPoint m i t := by
  unfold legPos
  rw [ite_eq_left (by linarith), abs_of_nonpos (by linarith)]
  congr 1; ring

/-- At the time `3 * R` (`R > 0`) the leg position is the point at depth `R` on the exit ray `j`: `legPos m i j R (3 * R) = rayPoint m j R`. -/
lemma legPos_late {m i j : ℕ} {R : ℝ} (hR : 0 < R) :
    legPos m i j R (3 * R) = rayPoint m j R := by
  unfold legPos
  rw [ite_eq_right (by linarith)]
  congr 1
  rw [min_eq_right (by linarith)]

/-- The leg path has unit speed: for `R ≥ 0` and `0 ≤ s ≤ t`, the positions at `s` and `t` are at most `t - s` apart (the return along ray `i`, the passage through the junction and the walk out along ray `j` are each 1-Lipschitz). -/
lemma legPos_lip (m i j : ℕ) {R s t : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (legPos m i j R s) (legPos m i j R t) ≤ t - s := by
  unfold legPos
  by_cases ht2 : t ≤ 2 * R
  · rw [ite_eq_left (by linarith), ite_eq_left ht2, star_dist_same]
    have := abs_abs_sub_abs_le_abs_sub (t - R) (s - R)
    have e : t - R - (s - R) = t - s := by ring
    rw [e, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - s)] at this
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · rw [ite_eq_right ht2]
    by_cases hs2 : s ≤ 2 * R
    · rw [ite_eq_left hs2]
      have ha0 : 0 ≤ R - |s - R| := by
        rw [sub_nonneg, abs_le]; constructor <;> linarith
      have ha : R - |s - R| ≤ 2 * R - s := by
        have := le_abs_self (s - R); linarith
      have hb0 : 0 ≤ min (t - 2 * R) R := le_min (by linarith) hR
      have hb : min (t - 2 * R) R ≤ t - 2 * R := min_le_left _ _
      have := star_dist_le m i j ha0 hb0
      linarith
    · rw [ite_eq_right hs2, star_dist_same]
      rw [abs_le]
      rcases le_total (s - 2 * R) R with h1 | h1 <;>
        rcases le_total (t - 2 * R) R with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, h1, h2] <;>
        constructor <;> linarith

/-- For `R ≥ 0` and `t ≥ 0`, the leg position stays in the star of `m` rays (`starPlane m`). -/
lemma legPos_mem (m i j : ℕ) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    legPos m i j R t ∈ starPlane m := by
  unfold legPos
  split_ifs with h
  · apply star_mem
    rw [sub_nonneg, abs_le]; constructor <;> linarith
  · exact star_mem m j (le_min (by linarith) hR)

/-- The position of robot `i` has unit speed: for `0 ≤ radius` and `0 ≤ s ≤ t`, `dist (pos s) (pos t) ≤ t - s`, both in the case where the exit was found (via `legPos_lip`) and where it was not (walking out along ray `i`). -/
lemma pos_lip (k : ℕ) (w : SearchInstance) (i : Fin k) (hR : 0 ≤ w.radius) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : dist (pos k w i s) (pos k w i t) ≤ t - s := by
  unfold pos
  split_ifs
  · exact legPos_lip _ _ _ hR hs hst
  · rw [star_dist_same, abs_le]; constructor <;> linarith

/-- For `0 ≤ radius` and `t ≥ 0`, the position of robot `i` lies in the star of `w.rays` rays. -/
lemma pos_mem (k : ℕ) (w : SearchInstance) (i : Fin k) (hR : 0 ≤ w.radius) {t : ℝ}
    (ht : 0 ≤ t) : pos k w i t ∈ starPlane w.rays := by
  unfold pos
  split_ifs
  · exact legPos_mem _ _ _ hR ht
  · exact star_mem _ _ ht

/-- Before a discovery, robot `i` is at the depth `t` of ray `i`. -/
lemma pos_early (k : ℕ) (w : SearchInstance) (i : Fin k) (hR : 0 ≤ w.radius) {t : ℝ}
    (h : ¬ (found k w ∧ w.radius < t)) : pos k w i t = rayPoint w.rays i t := by
  unfold pos
  by_cases hf : found k w
  · rw [ite_eq_left hf]
    exact legPos_early hR (not_lt.mp (fun hlt => h ⟨hf, hlt⟩))
  · rw [ite_eq_right hf]

/-- The finder stands on the exit at the time `R`. -/
lemma pos_finder (k : ℕ) (w : SearchInstance) (j : Fin k) (hR : 0 ≤ w.radius)
    (hj : rayPoint w.rays j w.radius = w.hidden) : pos k w j w.radius = w.hidden := by
  rw [pos_early k w j hR (fun h => lt_irrefl _ h.2), hj]

/-- The reports: a robot reports the exit when it stands on it. -/
def posReports (k : ℕ) (w : SearchInstance) : Fin k → ℝ → Option (EuclideanSpace ℝ (Fin 2)) :=
  fun i t => if pos k w i t = w.hidden then some w.hidden else none

/-- **The strategy of [Brandt2020Rays] Obs. 1** for the team `k`: each robot explores its own
ray; when the exit is found, all the robots go to it.  Its claimed ratio is `3`. -/
def upperStrategy (k : ℕ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := Set.univ
  coins := fun _ => 0
  γ := fun w _ i t => pos k w i t
  T := 3
  reports := posReports k

/-- A well-formed instance of the `rays_junction` parts has radius at least `1` (the exit is at distance `≥ 1`). -/
lemma wf_radius {w : SearchInstance} (hw : Compose.WellFormed parts_rays_junction w) :
    1 ≤ w.radius := (wf_domain hw).2.2.1

/-- The strategy `upperStrategy k` is admissible for every team `k ≥ 1` on every well-formed instance of `parts_rays_junction`: it starts at the start point (the junction), has unit speed, stays in the star, is causal for the communication condition (a difference between two instances is preceded by a robot finding the exit), reports exactly when a robot stands on the exit, and uses no coins. -/
theorem upperStrategy_admissible {k : ℕ} (hk : 1 ≤ k) :
    Compose.Admissible parts_rays_junction (upperStrategy k) := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw r i
    have hR : 0 ≤ w.radius := by linarith [wf_radius hw]
    show pos k w i 0 = w.start
    rw [pos_early k w i hR (fun h => by linarith [h.2]), star_rayPoint_zero,
      (wf_domain hw).2.2.2.2.2.1]
  · intro w hw i s t hs hst
    have hR : 0 ≤ w.radius := by linarith [wf_radius hw]
    have := pos_lip k w i hR hs hst
    show dist (pos k w i s) (pos k w i t) ≤ 1 * (t - s)
    linarith
  · intro w hw r i t ht
    have hR : 0 ≤ w.radius := by linarith [wf_radius hw]
    rw [(wf_domain hw).2.2.2.2.1]
    exact pos_mem k w i hR ht
  · intro w w' hw hw' hshape r i s hne
    have hne' : pos k w i s ≠ pos k w' i s := hne
    have hR : 0 ≤ w.radius := by linarith [wf_radius hw]
    have hR' : 0 ≤ w'.radius := by linarith [wf_radius hw']
    have hrays : w.rays = w'.rays := hshape.2.2.2.2.2.2.2.2.1
    by_cases h1 : found k w ∧ w.radius < s
    · obtain ⟨⟨j, hj⟩, hlt⟩ := h1
      refine ⟨j, w.radius, hR, hlt.le, Or.inl ⟨hlt.le, w.radius, hR, le_rfl, ?_⟩⟩
      exact pos_finder k w j hR hj
    · by_cases h2 : found k w' ∧ w'.radius < s
      · obtain ⟨⟨j, hj⟩, hlt⟩ := h2
        refine ⟨j, w'.radius, hR', hlt.le, Or.inr ⟨hlt.le, w'.radius, hR', le_rfl, ?_⟩⟩
        exact pos_finder k w' j hR' hj
      · exfalso
        apply hne'
        rw [pos_early k w i hR h1, pos_early k w' i hR' h2, hrays]
  · intro w _ i
    constructor
    · intro t ht
      have ht' : pos k w i t = w.hidden := ht
      show (if pos k w i t = w.hidden then some w.hidden else none) = some w.hidden
      rw [ite_eq_left ht']
    · intro t y ht
      have ht' : (if pos k w i t = w.hidden then some w.hidden else none) = some y := ht
      by_cases hc : pos k w i t = w.hidden
      · rw [ite_eq_left hc] at ht'
        exact (Option.some.inj ht').symm
      · rw [ite_eq_right hc] at ht'
        exact absurd ht' (by simp)
  · intro _ _ _ _ _ _
    rfl
  · intro _ _
    rfl

/-- The strategy as an algorithm of the model. -/
def upperAlg (k : ℕ) (hk : 1 ≤ k) : model_rays_junction.Algo :=
  ⟨upperStrategy k, upperStrategy_admissible hk⟩

/-- On the slice `rays = k`, the strategy evacuates every robot by `3 d`. -/
theorem upper_solves {k : ℕ} (hk : 1 ≤ k) (w : model_rays_junction.World)
    (hrays : w.1.rays = k) : model_rays_junction.Solves (upperAlg k hk) w := by
  rw [solves_iff]
  have hw : Compose.WellFormed parts_rays_junction w.1 := w.2
  obtain ⟨-, hray, hR1, hhidden, -, hstart, hmem⟩ := wf_domain hw
  have hR : 0 < w.1.radius := by linarith
  intro i _
  refine ⟨3 * w.1.radius, by linarith, ?_, w.1.hidden, hmem, ?_⟩
  · have hT : (upperAlg k hk).1.raysBound w.1.rays = 3 := rfl
    rw [hT, hstart, hhidden, dist_comm, star_dist_zero, abs_of_nonneg hR.le]
  · have hf : found k w.1 := ⟨⟨w.1.ray, by omega⟩, hhidden.symm⟩
    show pos k w.1 i (3 * w.1.radius) = w.1.hidden
    unfold pos
    rw [ite_eq_left hf, legPos_late hR, hhidden]

/-- An admitted instance of the slice `rays = k`: the star of `k` rays, the exit at depth `1` on
ray `0`. -/
def sliceInst (k : ℕ) : SearchInstance :=
  { Compose.instanceOf .rays .one k with
    rays := k, hidden := rayPoint k 0 1, exits := {rayPoint k 0 1}, domain := starPlane k }

/-- For `k ≥ 2`, the slice instance `sliceInst k` (star of `k` rays, exit at depth `1` on ray `0`) is a well-formed instance of `parts_rays_junction`. -/
lemma sliceInst_wf {k : ℕ} (hk : 2 ≤ k) : Compose.WellFormed parts_rays_junction (sliceInst k) := by
  refine ⟨show 1 ≤ k by omega, ?_, ?_, show 0 < k by omega, show 0 < k by omega, ?_, trivial, ?_⟩
  · show ({rayPoint k 0 1} : Finset _).card = 1
    simp
  · exact ⟨hk, show 0 < k by omega, le_rfl, rfl, rfl, rfl, Finset.mem_singleton_self _⟩
  · show (∅ : Finset ℕ).card ≤ 0
    simp
  · intro h
    cases h

/-! ## The lower bound: two exits at depth `1` -/

section lower

variable (alg : model_rays_junction.Algo)

/-- The instance with the shape of `w` whose exit is at depth `1` on ray `b`. -/
def exitInst (w : SearchInstance) (b : ℕ) : SearchInstance :=
  { w with hidden := rayPoint w.rays b 1, exits := {rayPoint w.rays b 1}, ray := b, radius := 1 }

/-- If `w` is well-formed and `b < w.rays`, then `exitInst w b` (the same instance with the single exit at depth `1` on ray `b`) is also well-formed. -/
lemma exitInst_wf {w : SearchInstance} (hw : Compose.WellFormed parts_rays_junction w) {b : ℕ}
    (hb : b < w.rays) : Compose.WellFormed parts_rays_junction (exitInst w b) := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := hw
  have hdom : Assemble.Search.Assumptions.Family.Domain.Rays.meaning.ok w := h3
  refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8⟩
  · show ({rayPoint w.rays b 1} : Finset _).card = 1
    simp
  · exact ⟨hdom.1, hb, le_rfl, rfl, hdom.2.2.2.2.1, hdom.2.2.2.2.2.1, Finset.mem_singleton_self _⟩

/-- Any two instances `exitInst w b` and `exitInst w b'` have the same shape (they differ only in the exit, its ray and radius), so the communication condition compares their runs. -/
lemma exitInst_shape (w : SearchInstance) (b b' : ℕ) :
    SameShape (exitInst w b) (exitInst w b') := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [exitInst]

/-- **[Brandt2020Rays] Obs. 2**: every strategy that evacuates every instance it admits claims a
ratio of at least `3` for the number of rays of every instance it admits. -/
theorem three_le_raysBound
    (hsol : ∀ w : model_rays_junction.World, model_rays_junction.admits alg w →
      model_rays_junction.Solves alg w)
    (w₀ : model_rays_junction.World) (hw₀ : model_rays_junction.admits alg w₀) :
    3 ≤ alg.1.raysBound w₀.1.rays := by
  obtain ⟨hk, hstart, hspeed, hdomain, hcomm, -, -, -⟩ :=
    (alg.2 : Compose.Admissible parts_rays_junction alg.1)
  have hk1 : 1 ≤ alg.1.k := hk
  have hwf₀ : Compose.WellFormed parts_rays_junction w₀.1 := w₀.2
  have hdom₀ := wf_domain hwf₀
  set m := w₀.1.rays with hm_def
  have hm : 2 ≤ m := hdom₀.1
  have hstart₀ : w₀.1.start = 0 := hdom₀.2.2.2.2.2.1
  have hdomain₀ : w₀.1.domain = starPlane m := hdom₀.2.2.2.2.1
  have hfaulty₀ : w₀.1.faulty = ∅ := wf_faulty hwf₀
  set c := alg.1.raysBound m with hc_def
  -- the instances and their runs
  let W : ℕ → SearchInstance := fun b => exitInst w₀.1 b
  have hwf : ∀ b, b < m → Compose.WellFormed parts_rays_junction (W b) :=
    fun b hb => exitInst_wf hwf₀ hb
  let g : ℕ → Fin alg.1.k → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun b i t => alg.1.γ (W b) alg.1.coins i t
  have hlip : ∀ b, b < m → ∀ i s t, 0 ≤ s → s ≤ t → dist (g b i s) (g b i t) ≤ t - s := by
    intro b hb i s t hs hst
    have := hspeed (W b) (hwf b hb) i s t hs hst
    linarith
  have hg0 : ∀ b, b < m → ∀ i, g b i 0 = 0 := by
    intro b hb i
    show alg.1.γ (W b) alg.1.coins i 0 = 0
    rw [hstart (W b) (hwf b hb) alg.1.coins i]
    exact hstart₀
  have hstar : ∀ b, b < m → ∀ i t, 0 ≤ t → g b i t ∈ starPlane m := by
    intro b hb i t ht
    have := hdomain (W b) (hwf b hb) alg.1.coins i t ht
    have hd : (W b).domain = starPlane m := hdomain₀
    rwa [hd] at this
  have hsolve : ∀ b, b < m → ∀ i, ∃ t, 0 ≤ t ∧ t ≤ c ∧ g b i t = rayPoint m b 1 := by
    intro b hb i
    have h := (solves_iff alg ⟨W b, hwf b hb⟩).1 (hsol ⟨W b, hwf b hb⟩ hw₀) i
      (by show i.val ∉ w₀.1.faulty; rw [hfaulty₀]; simp)
    obtain ⟨t, ht0, htc, e, he, hge⟩ := h
    have he' : e = rayPoint m b 1 := Finset.mem_singleton.1 he
    have hd : dist (W b).start (W b).hidden = 1 := by
      show dist w₀.1.start (rayPoint m b 1) = 1
      rw [hstart₀, dist_comm, star_dist_zero, abs_of_nonneg zero_le_one]
    have hrb : (W b).rays = m := rfl
    rw [hd, hrb, mul_one] at htc
    exact ⟨t, ht0, htc, hge.trans he'⟩
  -- the first discovery times
  let S : ℕ → Set ℝ := fun b => {t | 0 ≤ t ∧ ∃ i, g b i t = rayPoint m b 1}
  have hSne : ∀ b, b < m → (S b).Nonempty := by
    intro b hb
    obtain ⟨t, ht0, -, ht⟩ := hsolve b hb ⟨0, hk1⟩
    exact ⟨t, ht0, ⟨0, hk1⟩, ht⟩
  have hSbdd : ∀ b, BddBelow (S b) := fun b => ⟨0, fun t ht => ht.1⟩
  have hSclosed : ∀ b, b < m → IsClosed (S b) := by
    intro b hb
    have hS : S b = ⋃ i : Fin alg.1.k, (Set.Ici (0 : ℝ) ∩ (g b i) ⁻¹' {rayPoint m b 1}) := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ici,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, i, hi⟩; exact ⟨i, h0, hi⟩
      · rintro ⟨i, h0, hi⟩; exact ⟨h0, i, hi⟩
    rw [hS]
    apply isClosed_iUnion_of_finite
    intro i
    exact (continuousOn_of_lip (hlip b hb i)).preimage_isClosed_of_isClosed isClosed_Ici
      isClosed_singleton
  let s : ℕ → ℝ := fun b => sInf (S b)
  have hs_mem : ∀ b, b < m → s b ∈ S b := fun b hb =>
    (hSclosed b hb).csInf_mem (hSne b hb) (hSbdd b)
  have hs_le : ∀ b t, t ∈ S b → s b ≤ t := fun b t ht => csInf_le (hSbdd b) ht
  have hs_le_c : ∀ b, b < m → s b ≤ c := by
    intro b hb
    obtain ⟨t, ht0, htc, ht⟩ := hsolve b hb ⟨0, hk1⟩
    exact (hs_le b t ⟨ht0, ⟨0, hk1⟩, ht⟩).trans htc
  have hs_one : ∀ b, b < m → 1 ≤ s b := by
    intro b hb
    obtain ⟨h0, i, hi⟩ := hs_mem b hb
    have := hlip b hb i 0 (s b) le_rfl h0
    rw [hg0 b hb i, hi, dist_comm, star_dist_zero, abs_of_nonneg zero_le_one] at this
    linarith
  -- the runs agree before the first discovery
  have hagree : ∀ a b, a < m → b < m → ∀ i t, 0 ≤ t → t < s a → t < s b →
      g a i t = g b i t := by
    intro a b ha hb i t ht0 hta htb
    by_contra hne
    obtain ⟨j, u, hu0, hut, hf⟩ := Compose.CommOk.found_of_none rfl
      (hcomm (W a) (W b) (hwf a ha) (hwf b hb)) (exitInst_shape w₀.1 a b) alg.1.coins i t hne
    rcases hf with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
    · have := hs_le a s' ⟨hs'0, j, hs'⟩
      linarith
    · have := hs_le b s' ⟨hs'0, j, hs'⟩
      linarith
  have hagree_at : ∀ a b, a < m → b < m → s a ≤ s b → ∀ i, g b i (s a) = g a i (s a) := by
    intro a b ha hb hab i
    have hsa := hs_one a ha
    apply dist_le_zero.1
    apply le_of_forall_pos_le_add
    intro δ hδ
    set t := max 0 (s a - δ / 2) with ht_def
    have ht0 : 0 ≤ t := le_max_left _ _
    have hts : t < s a := max_lt (by linarith) (by linarith)
    have hst : s a - t ≤ δ / 2 := by have := le_max_right 0 (s a - δ / 2); linarith
    have h1 := hlip b hb i t (s a) ht0 hts.le
    have h2 := hlip a ha i t (s a) ht0 hts.le
    have heq := hagree a b ha hb i t ht0 hts (lt_of_lt_of_le hts hab)
    have htri := dist_triangle (g b i (s a)) (g b i t) (g a i (s a))
    rw [dist_comm] at h1
    rw [← heq] at h1 htri
    linarith
  -- the pair argument
  have key : ∀ a b, a < m → b < m → a ≠ b → s a ≤ s b → 3 ≤ c := by
    intro a b ha hb hab hle
    obtain ⟨h0, f, hf⟩ := hs_mem a ha
    have hfb : g b f (s a) = rayPoint m a 1 := by rw [hagree_at a b ha hb hle f, hf]
    obtain ⟨t, ht0, htc, ht⟩ := hsolve b hb f
    rcases le_total (s a) t with h | h
    · have := three_le_of_two_rays hm (hlip b hb f) (hstar b hb f) (hg0 b hb f) h0 h ha hb hab
        hfb ht
      linarith
    · have := three_le_of_two_rays hm (hlip b hb f) (hstar b hb f) (hg0 b hb f) ht0 h hb ha
        (Ne.symm hab) ht hfb
      linarith [hs_le_c a ha]
  rcases le_total (s 0) (s 1) with h | h
  · exact key 0 1 (by omega) (by omega) (by omega) h
  · exact key 1 0 (by omega) (by omega) (by omega) h

end lower

/-! ## The rows -/

/-- **[Brandt2020Rays] Observation 1** (p. 4): from the junction, with `k = m` robots, the
competitive ratio `3`.  For every team `k ≥ 2`, on the slice of the instances with `m = k` rays. -/
theorem rays_upper :
    Claims.evacuation.obligation_Brandt2020Rays_rays_junction_0 model_rays_junction rfl := by
  intro k hk
  have hk1 : 1 ≤ k := by omega
  refine ⟨upperAlg k hk1, fun _ => rfl, trivial, trivial, ?_, ?_⟩
  · refine ⟨⟨sliceInst k, sliceInst_wf hk⟩, rfl, ?_⟩
    show ((sliceInst k).rays : ℝ) = (k : ℝ)
    rfl
  · intro w _ hD
    have hD' : ((w.1.rays : ℕ) : ℝ) = (k : ℝ) := hD
    have hrays : w.1.rays = k := by exact_mod_cast hD'
    refine ⟨upper_solves hk1 w hrays, ?_⟩
    rw [cost_eq]
    exact le_of_eq rfl

/-- **[Brandt2020Rays] Observation 2** (p. 4): for every `2 ≤ k ≤ m`, no strategy has a
competitive ratio below `3`; the bound is attained at every admitted instance (the claimed ratio
of the model depends only on `m`). -/
theorem rays_lower :
    Claims.evacuation.obligation_lb_Brandt2020Rays_rays_junction_0 model_rays_junction rfl := by
  apply RNeedsAt.of_attained
  intro alg hsol w₀ hw₀ _
  refine ⟨w₀, hw₀, rfl, ?_⟩
  rw [cost_eq]
  exact three_le_raysBound alg hsol w₀ hw₀

/-- **The optimality of `3`** from the junction ([Brandt2020Rays] Obs. 1 and 2). -/
theorem rays_optimal :
    Claims.evacuation.obligation_optimal_time_rays_junction model_rays_junction rfl :=
  ⟨rays_upper, rays_lower⟩

end

end MobilityMatters.Survey.EvacuationRows.RaysJunction
