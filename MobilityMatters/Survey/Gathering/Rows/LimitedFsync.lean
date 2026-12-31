module

public import MobilityMatters.Formalization.Bound.Gathering.LimitedFsync
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Plane.CommonTargetContraction
public import MobilityMatters.Plane.SmallestDisk
public import MobilityMatters.Assemble.Plane.InitialDiameter

@[expose] public section

/-!
# Gathering, variant `limited_fsync`: the three audited rows (hub task 6084)

| source | Lean name | status |
|---|---|---|
| [Degener2011Tight] §6, Thm 6.14 (upper bound `O(n²)` rounds), for an own rule, see below | `obligation_Degener2011Tight_limited_fsync_0` | PROVED (zero colours, at most `512 s² + 512` rounds, `s` the number of start points) |
| [Castenow2022Unifying], `O(Δ₀²)` rounds, for the same own rule | `obligation_Castenow2022Unifying_limited_fsync_1` | PROVED (zero colours, at most `512 ⌈Δ₀⌉² + 512` rounds, `Δ₀` the diameter of the start) |
| survey optimality "colours tight, no colours" | `obligation_optimal_colours_limited_fsync` | PROVED (the lower half `0 ≤ coloursAt` is trivial) |

**Program** (`dest`, `prog`). A robot at `p` computes the centre `c` of the smallest enclosing disk of
the points it sees (its own included). If all of them are within `1/4` of `p` it goes to `c`,
otherwise to the midpoint of `p` and `c`.

**Proof.** The *depth* of a point `q` in a disk `(z, R)` is `R² - |q - z|²`.
* `edge`: robots that see each other keep seeing each other, so the start's connectivity persists.
* `depth_center`: the centre of a set in the disk has depth at least the square of the set's radius;
  `far_depth`: so a halfway move ends at depth at least `1/128`.
* `merge`, `near_apart`: near robots that see each other meet; those that do not end more than `1/2`
  apart. So one round later a near robot sees at most one point that comes from near robots, and by
  `depth_half` its new target has depth at least `1/256`.
* `two_rounds`: every two rounds the robots meet or `R²` drops by `1/256`.
* `start_radius`: a connected start on `s` points has radius at most `s`; it is also at most the
  diameter `Δ₀`; `gathers` concludes.

**Declared deviations** (audit #860).
* The rule is an own rule, not Go-To-The-Center of [Degener2011Tight] (move to the centre only as far
  as all visible robots surely stay visible), nor a protocol of [Castenow2022Unifying]. The row of
  [Degener2011Tight] asserts a program with `O(n²)` rounds; the paper's `Ω(n²)` lower bound for
  Go-To-The-Center (Thm 5.1, p. 142) is not in the row and not proved here.
* The time bound of [Castenow2022Unifying] in the initial diameter is in the generated row since
  27 Dec 2026. It is proved for the own rule only, not for the class of λ-contracting protocols.
* Starts with several robots on one point are admitted (PE1), and `size` counts distinct start points
  (PE2): both make the rows stronger than the sources.
* `.nonRigid 1`: a move has length at most 1 (`nxt_dist`), so it is always completed. Frames may be
  re-chosen at every round, with the global unit; reflections are allowed.
-/

namespace MobilityMatters.Survey.Gathering.RowsLimitedFsync

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
open MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Plane (P Frame Config PlaneAdv stopPoint visiblePositions visibleRobots
  stopPoint_eq_target_of_dist_le)
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle (IsSED isSED_nonempty center radius
  isSED_center center_frame frame_dist frame_midpoint)

/-- The squared distance, in coordinates. -/
def sq (p q : P) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

theorem sq_eq (p q : P) : sq p q = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, sq]

/-- The scalar product of `x - c` and the vector `(a, b)`. -/
def dot (x c : P) (a b : ℝ) : ℝ := (x 0 - c 0) * a + (x 1 - c 1) * b

/-- **Every closed half-plane through the centre contains a contact point.** -/
theorem sed_halfspace {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) (a b : ℝ) :
    ∃ x ∈ S, dist x c = ρ ∧ dot x c a b ≤ 0 := by
  by_contra hn
  push Not at hn
  have hS := isSED_nonempty h
  have hρ : 0 ≤ ρ := by
    obtain ⟨x, hx⟩ := hS
    exact dist_nonneg.trans (h.1 x hx)
  have key : ∀ x ∈ S, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      sq x !₂[c 0 + t * a, c 1 + t * b] < ρ ^ 2 := by
    intro x hx
    have e : ∀ t : ℝ, sq x !₂[c 0 + t * a, c 1 + t * b] =
        dist x c ^ 2 - t * (2 * dot x c a b - t * (a ^ 2 + b ^ 2)) := fun t => by
      rw [← sq_eq]; simp [sq, dot]; ring
    rcases (h.1 x hx).lt_or_eq with hlt | heq
    · have hc : Filter.Tendsto (fun t : ℝ => dist x c ^ 2 -
          t * (2 * dot x c a b - t * (a ^ 2 + b ^ 2))) (nhds 0)
          (nhds (dist x c ^ 2 - 0 * (2 * dot x c a b - 0 * (a ^ 2 + b ^ 2)))) :=
        Continuous.tendsto (by fun_prop) 0
      have hl : dist x c ^ 2 - 0 * (2 * dot x c a b - 0 * (a ^ 2 + b ^ 2)) < ρ ^ 2 := by
        have := dist_nonneg (x := x) (y := c)
        nlinarith
      filter_upwards [(hc.eventually_lt_const hl).filter_mono nhdsWithin_le_nhds] with t ht
      rw [e]; exact ht
    · have hd := hn x hx heq
      have hc : Filter.Tendsto (fun t : ℝ => 2 * dot x c a b - t * (a ^ 2 + b ^ 2)) (nhds 0)
          (nhds (2 * dot x c a b - 0 * (a ^ 2 + b ^ 2))) := Continuous.tendsto (by fun_prop) 0
      filter_upwards [(hc.eventually_const_lt (u := 0) (by linarith)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      rw [e, heq]
      have := mul_pos (Set.mem_Ioi.1 ht0) ht
      linarith
  obtain ⟨t, ht⟩ := ((Finset.eventually_all S).2 key).exists
  have hlt : S.sup' hS (fun x => dist x !₂[c 0 + t * a, c 1 + t * b]) < ρ := by
    refine (Finset.sup'_lt_iff hS).2 fun x hx => ?_
    have := ht x hx
    rw [sq_eq] at this
    exact lt_of_pow_lt_pow_left₀ 2 hρ this
  exact absurd (h.2 _ _ fun x hx => Finset.le_sup' (fun x => dist x _) hx) (not_le.2 hlt)

/-- The depth of the centre: `ρ² ≤ R² - |c - z|²` for every disk `(z, R)` around the set. -/
theorem depth_center {S : Finset P} {c z : P} {ρ M : ℝ} (h : IsSED S c ρ)
    (hS : ∀ x ∈ S, sq x z ≤ M) : ρ ^ 2 + sq c z ≤ M := by
  obtain ⟨x, hx, hc, hd⟩ := sed_halfspace h (z 0 - c 0) (z 1 - c 1)
  have h1 := hS x hx
  have h2 : sq x c = ρ ^ 2 := by rw [sq_eq, hc]
  unfold sq at *
  unfold dot at hd
  nlinarith

/-- The depth of the centre when one point `y` may lie on the outer circle and all the others have
depth at least `m`. -/
theorem depth_half {S : Finset P} {c z y : P} {ρ M m : ℝ} (h : IsSED S c ρ) (hρ : 0 < ρ)
    (hy : sq y z ≤ M) (hm : 0 ≤ m) (hS : ∀ x ∈ S, x ≠ y → sq x z ≤ M - m) :
    m / 2 + sq c z ≤ M := by
  have hs : 0 < ρ ^ 2 := by positivity
  set s := m / (4 * ρ ^ 2) with hsd
  have hs1 : 4 * (s * ρ ^ 2) = m := by rw [hsd]; field_simp
  have hs0 : 0 ≤ s := by positivity
  obtain ⟨x, hx, hc, hd⟩ := sed_halfspace h (z 0 - c 0 + s * (y 0 - c 0))
    (z 1 - c 1 + s * (y 1 - c 1))
  have h2 : sq x c = ρ ^ 2 := by rw [sq_eq, hc]
  by_cases hxy : x = y
  · subst hxy
    have e : 2 * dot x c (z 0 - c 0 + s * (x 0 - c 0)) (z 1 - c 1 + s * (x 1 - c 1)) =
        sq c z + sq x c - sq x z + 2 * (s * sq x c) := by unfold dot sq; ring
    rw [h2] at e
    linarith
  · have h1 := hS x hx hxy
    by_cases hyS : sq y c ≤ ρ ^ 2
    · have hdot : -(2 * ρ ^ 2) ≤ 2 * dot x c (y 0 - c 0) (y 1 - c 1) := by
        have : 0 ≤ (x 0 - c 0 + (y 0 - c 0)) ^ 2 + (x 1 - c 1 + (y 1 - c 1)) ^ 2 := by positivity
        unfold sq at h2 hyS
        unfold dot
        nlinarith
      have e : 2 * dot x c (z 0 - c 0 + s * (y 0 - c 0)) (z 1 - c 1 + s * (y 1 - c 1)) =
          sq c z + sq x c - sq x z + s * (2 * dot x c (y 0 - c 0) (y 1 - c 1)) := by
        unfold dot sq; ring
      have h3 := mul_le_mul_of_nonneg_left hdot hs0
      rw [h2] at e
      nlinarith
    · -- `y` is not in the set: all points have depth `m`
      have hyn : y ∉ S := fun hyS' => hyS (by
        rw [sq_eq]; exact pow_le_pow_left₀ dist_nonneg (h.1 y hyS') 2)
      have := depth_center h (M := M - m) fun x hx => hS x hx fun e => hyn (e ▸ hx)
      linarith

/-! ## One move -/

/-- The midpoint of `p` and `c`, the destination of a robot that sees a point farther than `1/4`. -/
noncomputable def half (p c : P) : P := (1 / 2 : ℝ) • (p + c)

/-- Two robots at `p`, `q` that see each other and both go halfway keep seeing each other. -/
theorem half_half {p q c d : P} (h1 : dist c q ≤ 1) (h2 : dist d p ≤ 1) :
    dist (half p c) (half q d) ≤ 1 := by
  have e : half p c - half q d = (1 / 2 : ℝ) • ((c - q) + (p - d)) := by unfold half; module
  rw [dist_eq_norm] at *
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have := norm_add_le (c - q) (p - d)
  rw [norm_sub_rev p d] at this
  linarith

/-- A robot that goes to its centre `c` keeps seeing a robot at `u` that goes halfway. -/
theorem near_half {p u c d : P} (h1 : dist c u ≤ 1 / 4) (h2 : dist c p ≤ 1 / 4)
    (h3 : dist d p ≤ 1) : dist c (half u d) ≤ 1 := by
  have e : c - half u d = (1 / 2 : ℝ) • ((c - u) + ((c - p) + (p - d))) := by unfold half; module
  rw [dist_eq_norm] at *
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have a1 := norm_add_le (c - u) ((c - p) + (p - d))
  have a2 := norm_add_le (c - p) (p - d)
  rw [norm_sub_rev p d] at a2
  linarith

/-- Two robots that do not see each other and go to centres within `1/4` stay `1/2` apart. -/
theorem near_apart {p w c d : P} (h : 1 < dist p w) (h1 : dist c p ≤ 1 / 4)
    (h2 : dist d w ≤ 1 / 4) : 1 / 2 < dist c d := by
  have a1 := dist_triangle p c w
  have a2 := dist_triangle c d w
  rw [dist_comm p c] at a1
  linarith

/-- The depth of the midpoint. -/
theorem half_depth {p c z : P} {M r : ℝ} (h1 : sq p z ≤ M) (h2 : r + sq c z ≤ M) :
    r / 2 + sq (half p c) z ≤ M := by
  have e : sq (half p c) z = (sq p z + sq c z) / 2 - sq p c / 4 := by
    simp [sq, half]; ring
  have : 0 ≤ sq p c := by unfold sq; positivity
  linarith

/-- The disk of a set with two points more than `1/4` apart has radius at least `1/8`. -/
theorem radius_far {S : Finset P} {c x y : P} {ρ : ℝ} (h : IsSED S c ρ) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : 1 / 4 < dist x y) : 1 / 8 ≤ ρ := by
  have a := dist_triangle_right x y c
  have b := h.1 x hx
  have d := h.1 y hy
  linarith

/-- A set within `r` of `p` has a disk of radius at most `r`. -/
theorem radius_near {S : Finset P} {c p : P} {ρ r : ℝ} (h : IsSED S c ρ)
    (hp : ∀ x ∈ S, dist x p ≤ r) : ρ ≤ r := h.2 p r hp

/-- **Depth after a halfway move**: `1/128`. -/
theorem far_depth {S : Finset P} {c p x y z : P} {ρ M : ℝ} (h : IsSED S c ρ) (hx : x ∈ S)
    (hy : y ∈ S) (hxy : 1 / 4 < dist x y) (hp : p ∈ S) (hS : ∀ x ∈ S, sq x z ≤ M) :
    1 / 128 + sq (half p c) z ≤ M := by
  have h1 := radius_far h hx hy hxy
  have h2 := half_depth (hS p hp) (depth_center h hS)
  nlinarith

/-! ## The rule -/

open scoped Classical in
/-- **The rule** of a robot at `p` that sees the set `S` (its own point included): to the centre of the
smallest enclosing disk when all of `S` is within `1/4` of `p`, halfway to it otherwise. -/
noncomputable def dest (p : P) (S : Finset P) : P :=
  if ∀ q ∈ S, dist q p ≤ 1 / 4 then center S else half p (center S)

variable {k : ℕ} {x : Fin k → P} {i j : Fin k}

/-- The points that robot `i` sees at radius 1, its own included. -/
noncomputable def vis (x : Fin k → P) (i : Fin k) : Finset P :=
  (Finset.univ.filter fun j => dist (x i) (x j) ≤ 1).image x

/-- One fully synchronous round. -/
noncomputable def nxt (x : Fin k → P) (i : Fin k) : P := dest (x i) (vis x i)

/-- Robot `i` sees only points within `1/4`. -/
def Near (x : Fin k → P) (i : Fin k) : Prop := ∀ q ∈ vis x i, dist q (x i) ≤ 1 / 4

theorem mem_vis {q : P} : q ∈ vis x i ↔ ∃ j, dist (x i) (x j) ≤ 1 ∧ x j = q := by simp [vis]

theorem self_mem (x : Fin k → P) (i : Fin k) : x i ∈ vis x i := mem_vis.2 ⟨i, by simp, rfl⟩

theorem vis_sed (x : Fin k → P) (i : Fin k) :
    IsSED (vis x i) (center (vis x i)) (radius (vis x i)) := isSED_center ⟨x i, self_mem x i⟩

theorem vis_one (x : Fin k → P) (i : Fin k) : ∀ q ∈ vis x i, dist q (x i) ≤ 1 := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := mem_vis.1 hq
  rwa [dist_comm]

theorem ctr_le {r : ℝ} (h : ∀ q ∈ vis x i, dist q (x i) ≤ r) {q : P} (hq : q ∈ vis x i) :
    dist (center (vis x i)) q ≤ r := by
  rw [dist_comm]
  exact ((vis_sed x i).1 q hq).trans (radius_near (vis_sed x i) h)

theorem nxt_near (h : Near x i) : nxt x i = center (vis x i) := by
  unfold nxt dest
  exact ite_eq_left h

theorem nxt_far (h : ¬ Near x i) : nxt x i = half (x i) (center (vis x i)) := by
  unfold nxt dest
  exact ite_eq_right h

theorem near_vis_sub (hi : Near x i) (hij : dist (x i) (x j) ≤ 1) : vis x i ⊆ vis x j := by
  intro q hq
  obtain ⟨l, hl, rfl⟩ := mem_vis.1 hq
  refine mem_vis.2 ⟨l, ?_, rfl⟩
  have a := hi _ hq
  have b := hi (x j) (mem_vis.2 ⟨j, hij, rfl⟩)
  have := dist_triangle_right (x j) (x l) (x i)
  linarith

/-- **Merge**: two near robots that see each other go to the same point. -/
theorem merge (hi : Near x i) (hj : Near x j) (hij : dist (x i) (x j) ≤ 1) :
    nxt x i = nxt x j := by
  have : vis x i = vis x j :=
    Finset.Subset.antisymm (near_vis_sub hi hij) (near_vis_sub hj (by rwa [dist_comm]))
  rw [nxt_near hi, nxt_near hj, this]

/-- **No visibility edge is lost** in a round. -/
theorem edge (hij : dist (x i) (x j) ≤ 1) : dist (nxt x i) (nxt x j) ≤ 1 := by
  have mi : x j ∈ vis x i := mem_vis.2 ⟨j, hij, rfl⟩
  have mj : x i ∈ vis x j := mem_vis.2 ⟨i, by rwa [dist_comm], rfl⟩
  by_cases hi : Near x i <;> by_cases hj : Near x j
  · rw [merge hi hj hij, dist_self]; norm_num
  · rw [nxt_near hi, nxt_far hj]
    exact near_half (ctr_le hi mi) (ctr_le hi (self_mem x i)) (ctr_le (vis_one x j) mj)
  · rw [dist_comm, nxt_near hj, nxt_far hi]
    exact near_half (ctr_le hj mj) (ctr_le hj (self_mem x j)) (ctr_le (vis_one x i) mi)
  · rw [nxt_far hi, nxt_far hj]
    exact half_half (ctr_le (vis_one x i) mi) (ctr_le (vis_one x j) mj)

/-- Connectivity of the distance graph at radius 1: a nonempty set of robots closed under sight is
the whole team. -/
def Conn (x : Fin k → P) : Prop :=
  ∀ A : Set (Fin k), A.Nonempty → (∀ i ∈ A, ∀ j, dist (x i) (x j) ≤ 1 → j ∈ A) → ∀ j, j ∈ A

theorem Conn.next (h : Conn x) : Conn (nxt x) :=
  fun A hA hc => h A hA fun i hi j hij => hc i hi j (edge hij)

/-! ## The depth gained in two rounds -/

variable {z : P} {M : ℝ}

theorem vis_depth (hM : ∀ i, sq (x i) z ≤ M) (i : Fin k) : ∀ q ∈ vis x i, sq q z ≤ M := by
  intro q hq
  obtain ⟨j, -, rfl⟩ := mem_vis.1 hq
  exact hM j

theorem nxt_far_depth (hM : ∀ i, sq (x i) z ≤ M) (hi : ¬ Near x i) :
    1 / 128 + sq (nxt x i) z ≤ M := by
  have h := hi
  unfold Near at h
  push Not at h
  obtain ⟨q, hq, hd⟩ := h
  rw [nxt_far hi]
  exact far_depth (vis_sed x i) hq (self_mem x i) hd (self_mem x i) (vis_depth hM i)

/-- No disk around the robots is left. -/
theorem nxt_depth (hM : ∀ i, sq (x i) z ≤ M) (i : Fin k) : sq (nxt x i) z ≤ M := by
  by_cases hi : Near x i
  · rw [nxt_near hi]
    have := depth_center (vis_sed x i) (vis_depth hM i)
    have h2 : 0 ≤ radius (vis x i) ^ 2 := by positivity
    linarith
  · have := nxt_far_depth hM hi
    linarith

/-- **Two rounds**: the robots meet after one, or every robot is at depth `1/256` after two. -/
theorem two_rounds (hc : Conn x) (hM : ∀ i, sq (x i) z ≤ M) :
    (∀ i j, nxt x i = nxt x j) ∨ ∀ i, 1 / 256 + sq (nxt (nxt x) i) z ≤ M := by
  rw [or_iff_not_imp_left]
  intro hn i
  have hcy := hc.next
  have hMy := nxt_depth hM
  obtain ⟨y, hy⟩ : ∃ y, y = nxt x := ⟨_, rfl⟩
  rw [← hy] at hn hcy hMy ⊢
  by_cases hi : Near y i
  swap
  · have := nxt_far_depth hMy hi
    linarith
  have hρ : 0 < radius (vis y i) := by
    by_contra h0
    apply hn
    have hall : ∀ q ∈ vis y i, q = center (vis y i) := fun q hq =>
      dist_le_zero.1 (((vis_sed y i).1 q hq).trans (not_lt.1 h0))
    have hA := hcy {j | y j = y i} ⟨i, rfl⟩ (fun j hj l hl => by
      have hj' : y j = y i := hj
      rw [hj'] at hl
      exact (hall _ (mem_vis.2 ⟨l, hl, rfl⟩)).trans (hall _ (self_mem y i)).symm)
    exact fun a b => (show y a = y i from hA a).trans (show y b = y i from hA b).symm
  have hfar : ∀ l, ¬ Near x l → sq (y l) z ≤ M - 1 / 128 := fun l hl => by
    have := nxt_far_depth hM hl
    rw [← hy] at this
    linarith
  -- at most one of the points seen comes from a robot that was near one round before
  obtain ⟨p0, hp0, hcl⟩ : ∃ p0, sq p0 z ≤ M ∧ ∀ q ∈ vis y i, q ≠ p0 → sq q z ≤ M - 1 / 128 := by
    by_cases h : ∃ j, Near x j ∧ y j ∈ vis y i
    · obtain ⟨j, hj, hjv⟩ := h
      refine ⟨y j, hMy j, fun q hq hne => ?_⟩
      obtain ⟨l, hl, rfl⟩ := mem_vis.1 hq
      refine hfar l fun hln => hne ?_
      have b := hi _ hq
      have c := hi _ hjv
      have d := dist_triangle_right (y l) (y j) (y i)
      rw [hy] at b c d ⊢
      refine merge hln hj (by_contra fun hd => ?_)
      have a := near_apart (not_le.1 hd) (ctr_le hln (self_mem x l)) (ctr_le hj (self_mem x j))
      rw [← nxt_near hln, ← nxt_near hj] at a
      linarith
    · refine ⟨y i, hMy i, fun q hq _ => ?_⟩
      obtain ⟨l, hl, rfl⟩ := mem_vis.1 hq
      exact hfar l fun hln => h ⟨l, hln, hq⟩
  rw [nxt_near hi]
  have := depth_half (vis_sed y i) hρ hp0 (by norm_num : (0 : ℝ) ≤ 1 / 128) hcl
  linarith

/-- Gathered robots do not move. -/
theorem const_fix (h : ∀ i j, x i = x j) (i : Fin k) : nxt x i = x i := by
  have h0 : ∀ q ∈ vis x i, dist q (x i) ≤ 0 := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := mem_vis.1 hq
    rw [h j i, dist_self]
  rw [nxt_near fun q hq => (h0 q hq).trans (by norm_num)]
  exact dist_le_zero.1 (ctr_le h0 (self_mem x i))

/-! ## The start: a connected configuration on `s` points has radius at most `s` -/

theorem start_radius (hc : Conn x) (a i : Fin k) :
    dist (x i) (x a) ≤ ((Finset.univ.image x).card : ℝ) := by
  by_contra h
  rw [not_le] at h
  have hsub : Finset.range ((Finset.univ.image x).card + 1) ⊆
      (Finset.univ.image x).image (fun q => ⌈dist q (x a)⌉₊ - 1) := by
    intro m hm
    have hm1 : (m : ℝ) ≤ ((Finset.univ.image x).card : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hm' : (m : ℝ) < dist (x i) (x a) := lt_of_le_of_lt hm1 h
    obtain ⟨j, h1, h2⟩ : ∃ j, (m : ℝ) < dist (x j) (x a) ∧ dist (x j) (x a) ≤ m + 1 := by
      by_contra hn
      push Not at hn
      have hall := hc {j | dist (x j) (x a) ≤ m} ⟨a, by simp⟩ (fun j hj l hl => by
        by_contra hlt
        have h1 := hn l (not_le.1 hlt)
        have h2 : dist (x j) (x a) ≤ m := hj
        have h3 := dist_triangle_left (x l) (x a) (x j)
        linarith) i
      exact absurd hm' (not_lt.2 hall)
    refine Finset.mem_image.2 ⟨x j, Finset.mem_image_of_mem x (Finset.mem_univ j), ?_⟩
    have h3 : ⌈dist (x j) (x a)⌉₊ = m + 1 :=
      (Nat.ceil_eq_iff (by omega)).2 ⟨by simpa using h1, by push_cast; exact h2⟩
    change ⌈dist (x j) (x a)⌉₊ - 1 = m
    omega
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at h1
  omega

/-! ## Gathering of an abstract FSYNC sequence -/

/-- A connected start on `s` distinct points has squared distances at most `s²`. -/
theorem start_sq (hc : Conn x) (i a : Fin k) :
    sq (x i) (x a) ≤ (((Finset.univ.image x).card ^ 2 : ℕ) : ℝ) := by
  rw [sq_eq]
  push_cast
  exact pow_le_pow_left₀ dist_nonneg (start_radius hc a i) 2

/-- **Gathering in `O(S)` rounds** from a connected start whose squared distances are at most `S`. -/
theorem gathers (pos : ℕ → Fin k → P) (hc : Conn (pos 0)) (hs : ∀ t, pos (t + 1) = nxt (pos t))
    {S : ℕ} (hS : ∀ i a, sq (pos 0 i) (pos 0 a) ≤ (S : ℝ)) :
    ∃ p, ∀ t ≥ 512 * S + 2, ∀ i, pos t i = p := by
  rcases isEmpty_or_nonempty (Fin k) with hE | ⟨⟨a⟩⟩
  · exact ⟨0, fun _ _ i => isEmptyElim i⟩
  have hconn : ∀ t, Conn (pos t) := by
    intro t
    induction t with
    | zero => exact hc
    | succ t ih => rw [hs]; exact ih.next
  have hstay : ∀ T, (∀ i j, pos T i = pos T j) → ∀ t ≥ T, ∀ i, pos t i = pos T i := by
    intro T h t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ t ht ih =>
      intro i
      rw [hs t, const_fix (fun a b => by rw [ih a, ih b, h a b])]
      exact ih i
  have hM : ∀ i, sq (pos 0 i) (pos 0 a) ≤ (S : ℝ) := fun i => hS i a
  have key : ∀ n : ℕ, (∀ i j, pos (2 * n) i = pos (2 * n) j) ∨
      ∀ i, sq (pos (2 * n) i) (pos 0 a) ≤ (S : ℝ) - n / 256 := by
    intro n
    induction n with
    | zero => exact Or.inr fun i => by simpa using hM i
    | succ n ih =>
      have e : pos (2 * (n + 1)) = nxt (nxt (pos (2 * n))) := by
        rw [← hs, ← hs]; rfl
      rcases ih with h | h
      · left
        intro i j
        rw [hstay _ h _ (by omega) i, hstay _ h _ (by omega) j, h i j]
      · rcases two_rounds (hconn (2 * n)) h with h' | h'
        · left
          intro i j
          rw [e, const_fix h', const_fix h', h' i j]
        · right
          intro i
          have := h' i
          rw [e]
          push_cast
          linarith
  rcases key (256 * S + 1) with h | h
  · exact ⟨pos (2 * (256 * S + 1)) a, fun t ht i => (hstay _ h t (by omega) i).trans (h i a)⟩
  · exfalso
    have h1 := h a
    have h2 : 0 ≤ sq (pos (2 * (256 * S + 1)) a) (pos 0 a) := by unfold sq; positivity
    push_cast at h1
    linarith

/-! ## The bridge to the model -/

theorem half_eq (p c : P) : half p c = midpoint ℝ p c := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, half, one_div]

/-- The rule is the same in every frame with the global unit. -/
theorem dest_frame (F : Frame) (hs : F.scale = 1) (p : P) {S : Finset P} (hS : S.Nonempty) :
    dest (F.toLocal p) (S.image F.toLocal) = F.toLocal (dest p S) := by
  have hc : (∀ q ∈ S.image F.toLocal, dist q (F.toLocal p) ≤ 1 / 4) ↔
      ∀ q ∈ S, dist q p ≤ 1 / 4 := by
    simp only [Finset.forall_mem_image, frame_dist, hs, one_mul]
  unfold dest
  rw [center_frame F hS]
  by_cases h : ∀ q ∈ S, dist q p ≤ 1 / 4
  · rw [ite_eq_left (hc.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt hc.1 h), ite_eq_right h, half_eq, half_eq, frame_midpoint]

/-- A move has length at most 1, the minimum move of the model, so it is completed. -/
theorem nxt_dist (x : Fin k → P) (i : Fin k) : dist (x i) (nxt x i) ≤ 1 := by
  have h := ctr_le (vis_one x i) (self_mem x i)
  by_cases hi : Near x i
  · rwa [nxt_near hi, dist_comm]
  · rw [nxt_far hi]
    have e : x i - half (x i) (center (vis x i)) = (1 / 2 : ℝ) • (x i - center (vis x i)) := by
      unfold half; module
    rw [dist_comm] at h
    rw [dist_eq_norm] at h ⊢
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith

theorem seen_eq (F : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (visiblePositions (.limited 1) F c i) =
      (vis c i).image F.toLocal := by
  apply Finset.ext
  intro v
  rw [Common.Multiplicity.observe_none_mem]
  simp only [visiblePositions, visibleRobots, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_vis]
  constructor
  · rintro (rfl | ⟨j, ⟨-, hj⟩, rfl⟩)
    · exact ⟨c i, ⟨i, by simp, rfl⟩, rfl⟩
    · exact ⟨c j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    by_cases h : j = i
    · subst h; exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨h, hj⟩, rfl⟩

theorem conn_of_graph {c : Config k} (h : (Survey.Scattering.visibilityGraph 1 c).Connected) :
    Conn c := by
  rintro A ⟨a, ha⟩ hcl j
  have key : ∀ u v, (Survey.Scattering.visibilityGraph 1 c).Walk u v → u ∈ A → v ∈ A := by
    intro u v w
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      intro hu
      rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj] at hadj
      refine ih (hcl _ hu _ ?_)
      rcases hadj.2 with h1 | h1
      · exact h1
      · rw [dist_comm]; exact h1
  obtain ⟨w⟩ := h.preconnected a j
  exact key a j w ha

noncomputable section

/-- **The program**, one for every team, with one light state (no colour) and no memory. -/
def prog : PlaneUniformProgram axes_limited_fsync where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), dest v.own v.seen)

/-- The program as an algorithm of the model. -/
def algo : model_limited_fsync.Algo :=
  ⟨prog, Compose.Parts.uniform_admissible parts_limited_fsync axes_limited_fsync
    goal_limited_fsync rfl prog⟩

/-- The readings of the model. -/
abbrev Rd : Compose.Readings axes_limited_fsync :=
  parts_limited_fsync.readings axes_limited_fsync goal_limited_fsync

theorem step_position {pat : Multiset P} (A : Set (Fin k))
    (adv : (PlaneAlgo.system axes_limited_fsync ((prog.run k).at pat)).Adv)
    (c : Configuration (PlaneAlgo.system axes_limited_fsync ((prog.run k).at pat))
      (planeState axes_limited_fsync.memory)) (i : Fin k) (hi : i ∈ A)
    (hs : ((show PlaneAdv k from adv).frames i).scale = 1) :
    (step _ (PlaneAlgo.algorithm axes_limited_fsync ((prog.run k).at pat)) A adv c i).1.1 =
      nxt (fun j => ((c j).1.1 : P)) i := by
  rw [step_active_position _ _ A adv c hi]
  change stopPoint (c i).1.1 ((adv.frames i).toGlobal (dest ((adv.frames i).toLocal (c i).1.1)
    (Common.Multiplicity.observe .none (visiblePositions (.limited 1) (adv.frames i)
      (fun j => ((c j).1.1 : P)) i)))) (adv.travel i) 1 = _
  have hd := (congrArg (dest ((adv.frames i).toLocal (c i).1.1))
    (seen_eq (adv.frames i) (fun j => ((c j).1.1 : P)) i)).trans
      (dest_frame (adv.frames i) hs ((c i).1.1 : P) ⟨_, self_mem (fun j => ((c j).1.1 : P)) i⟩)
  refine (congrArg (fun q => stopPoint (c i).1.1 ((adv.frames i).toGlobal q) (adv.travel i) 1)
    hd).trans ?_
  rw [Frame.toGlobal_toLocal]
  exact stopPoint_eq_target_of_dist_le one_pos (nxt_dist (fun j => ((c j).1.1 : P)) i)

/-- The start of an admitted instance is connected. -/
theorem start_conn {inst : PlaneInstance k} (hwf : Rd.wellFormed ⟨k, inst⟩) : Conn inst.start :=
  conn_of_graph ((Compose.Parts.wellFormed_iff parts_limited_fsync axes_limited_fsync goal_limited_fsync
    ⟨k, inst⟩).mp hwf).2.2.2

/-- **Every admitted run gathers** within `512 S + 2` rounds, `S` a bound on the squared distances of the start. -/
theorem run_gathers {inst : PlaneInstance k} (hwf : Rd.wellFormed ⟨k, inst⟩) {S : ℕ}
    (hS : ∀ i a, sq (inst.start i) (inst.start a) ≤ (S : ℝ)) (h : k = k)
    (e : PlaneRun axes_limited_fsync ((prog.run k).at inst.pattern))
    (hadm : Compose.Admitted Rd (prog.run k) h inst e) :
    ∃ p, ∀ t ≥ 512 * S + 2, ∀ i, (e.conf t i).1.1 = p := by
  obtain ⟨h0, hsched, hfr, hnf⟩ := hadm
  have hs : ∀ t, e.sched t = Set.univ := hsched
  have hsc : ∀ t i, ((show PlaneAdv k from e.adv t).frames i).scale = 1 :=
    (show _ ∧ (∀ t i, ((show PlaneAdv k from e.adv t).frames i).scale = 1) from hfr).2
  obtain ⟨pos, hpos⟩ : ∃ pos : ℕ → Fin k → P, ∀ t, pos t = fun i => (e.conf t i).1.1 :=
    ⟨fun t i => (e.conf t i).1.1, fun _ => rfl⟩
  have hp0 : pos 0 = inst.start := by
    rw [hpos, h0]
    rfl
  obtain ⟨p, hp⟩ := gathers pos (by rw [hp0]; exact start_conn hwf) (fun t => by
    rw [hpos (t + 1), hpos t]
    funext i
    have he := congrArg (fun c => c.1.1) (hnf t i)
    exact he.trans (step_position (e.sched t) (e.adv t) (e.conf t) i (by rw [hs t]; trivial)
      (hsc t i))) (S := S) (by rw [hp0]; exact hS)
  exact ⟨p, fun t ht i => (congrFun (hpos t) i).symm.trans (hp t ht i)⟩

theorem time_bound {inst : PlaneInstance k} (hwf : Rd.wellFormed ⟨k, inst⟩) {S : ℕ}
    (hS : ∀ i a, sq (inst.start i) (inst.start a) ≤ (S : ℝ)) :
    Compose.TimeBound Rd (prog.run k) ⟨k, inst⟩ (512 * S + 2) := by
  intro h e hadm T hT
  have hk : 0 < k := Compose.teamOk_pos (t := goal_limited_fsync.team) hwf.1
  have hs : ∀ t, e.sched t = Set.univ := hadm.2.1
  have hT' := (epochsBetween_fsync_iff hk hs).1 hT
  obtain ⟨p, hp⟩ := run_gathers hwf hS h e hadm
  exact ⟨p, fun t ht i => hp t (by omega) i⟩

/-- On every admitted instance the program gathers, in at most `512 S + 512` rounds, `S` a bound on the squared
distances of the start. -/
theorem solves_in_time_of (w : model_limited_fsync.World) {S : ℕ}
    (hS : ∀ i a, sq (w.1.2.start i) (w.1.2.start a) ≤ (S : ℝ)) :
    model_limited_fsync.Solves algo w ∧ model_limited_fsync.timeBounded algo w ∧
      model_limited_fsync.time algo w ≤ 512 * S + 512 := by
  classical
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hok : TeamOk goal_limited_fsync.team k := hwf.1
  have hev : ¬ Rd.events := fun h => absurd h.1 (by
    change ¬ (PlaneScheduler.fsync = .async); decide)
  have hrun : Compose.uniformRun axes_limited_fsync goal_limited_fsync Rd
      (parts_limited_fsync.admitsIdle axes_limited_fsync goal_limited_fsync rfl) algo () k =
        ⟨k, prog.run k, algo.2 k hok⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hok
  let M := Compose.modelOf axes_limited_fsync goal_limited_fsync Rd
  have hTB := time_bound hwf hS
  change M.Solves (Compose.uniformRun _ _ Rd _ algo () k) ⟨⟨k, inst⟩, hwf⟩ ∧
    M.timeBounded (Compose.uniformRun _ _ Rd _ algo () k) ⟨⟨k, inst⟩, hwf⟩ ∧
    M.time (Compose.uniformRun _ _ Rd _ algo () k) ⟨⟨k, inst⟩, hwf⟩ ≤
      512 * S + 512
  rw [hrun]
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · rw [ite_eq_right hev]
    intro h e h0 h1 h2 h3
    obtain ⟨p, hp⟩ := run_gathers hwf hS h e ⟨h0, h1, h2, h3⟩
    exact ⟨_, p, hp⟩
  · change if Rd.events then ∃ m, Rd.ev.timeBound k (prog.run k) ⟨k, inst⟩ m else ∃ m, Compose.TimeBound Rd (prog.run k) ⟨k, inst⟩ m
    rw [ite_eq_right hev]
    exact ⟨_, hTB⟩
  · change (if Rd.events then Compose.leastBound (Rd.ev.timeBound k (prog.run k) ⟨k, inst⟩) else
      Compose.leastBound (Compose.TimeBound Rd (prog.run k) ⟨k, inst⟩)) ≤ _
    rw [ite_eq_right hev]
    unfold Compose.leastBound
    rw [dite_eq_left ⟨_, hTB⟩]
    exact (Nat.find_min' _ hTB).trans (by omega)

/-- On every admitted instance the program gathers, in at most `512 s² + 512` rounds, `s` the number of start points. -/
theorem solves_in_time (w : model_limited_fsync.World) :
    model_limited_fsync.Solves algo w ∧ model_limited_fsync.timeBounded algo w ∧
      model_limited_fsync.time algo w ≤ 512 * model_limited_fsync.size w ^ 2 + 512 := by
  classical
  have h := solves_in_time_of w (start_sq (start_conn w.2))
  refine ⟨h.1, h.2.1, h.2.2.trans (le_of_eq ?_)⟩
  change _ = 512 * (Finset.univ.image w.1.2.start).card ^ 2 + 512
  congr!

/-- On every admitted instance the program gathers, in at most `512 ⌈Δ₀⌉² + 512` rounds, `Δ₀` the diameter of the start. -/
theorem solves_in_diameter (w : model_limited_fsync.World) :
    model_limited_fsync.Solves algo w ∧ model_limited_fsync.timeBounded algo w ∧
      model_limited_fsync.time algo w ≤ 512 * ⌈worldDelta0 w.1⌉₊ ^ 2 + 512 :=
  solves_in_time_of w fun i a => by
    rw [sq_eq]
    push_cast
    exact pow_le_pow_left₀ dist_nonneg ((dist_le_configDelta0 _ i a).trans (Nat.le_ceil _)) 2

/-! ## The rows -/

/-- The start of the non-vacuity witness: two robots at distance 1. -/
def start2 : Config 2 := fun i => EuclideanSpace.single 0 ((i : ℕ) : ℝ)

theorem start2_injective : Function.Injective start2 := by
  intro i j h
  have h0 := congrArg (fun p : P => p 0) h
  simp only [start2, PiLp.single_apply, ite_true] at h0
  exact Fin.ext (by exact_mod_cast h0)

theorem start2_connected : (Survey.Scattering.visibilityGraph 1 start2).Connected := by
  have : Nonempty (Fin 2) := ⟨0⟩
  refine ⟨fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj]
    refine ⟨hab, Or.inl ?_⟩
    change dist (start2 a) (start2 b) ≤ 1
    unfold start2
    rw [PiLp.dist_single_same, Real.dist_eq]
    fin_cases a <;> fin_cases b <;> simp

/-- The witness: two robots at distance 1. -/
def world2 : model_limited_fsync.World :=
  ⟨⟨2, ⟨start2, 0⟩⟩, by change 2 ≤ 2; omega, trivial, start2_connected⟩

/-- **Row `obligation_Degener2011Tight_limited_fsync_0`**: one program with no colour gathers every
team from every start whose distance graph at radius 1 is connected, in `O(n²)` rounds. The witness
of the class is `world2`. -/
theorem obligation_Degener2011Tight_limited_fsync_0 :
    Claims.gathering.obligation_Degener2011Tight_limited_fsync_0_at_model :=
  ⟨algo, 0, ⟨world2, Compose.composeT_admits _ _ _ _, trivial⟩, fun _ _ => le_of_eq rfl, trivial,
    ⟨⟨512, fun w _ => (solves_in_time w).2.2⟩, fun w _ => (solves_in_time w).2.1⟩,
    fun w _ => (solves_in_time w).1⟩

/-- **Row `obligation_Castenow2022Unifying_limited_fsync_1`**: the same program, in `O(Δ₀²)` rounds. -/
theorem obligation_Castenow2022Unifying_limited_fsync_1 :
    Claims.gathering.obligation_Castenow2022Unifying_limited_fsync_1_at_model :=
  ⟨algo, 0, ⟨world2, Compose.composeT_admits _ _ _ _, trivial⟩, fun _ _ => le_of_eq rfl, trivial,
    ⟨⟨512, fun w _ => (solves_in_diameter w).2.2⟩, fun w _ => (solves_in_diameter w).2.1⟩,
    fun w _ => (solves_in_diameter w).1⟩

/-- **Row `obligation_optimal_colours_limited_fsync`**: colour complexity `0` (the lower half
`0 ≤ colours` is trivial). -/
theorem obligation_optimal_colours_limited_fsync :
    Claims.gathering.obligation_optimal_colours_limited_fsync_at_model :=
  ⟨⟨algo, 0, ⟨world2, Compose.composeT_admits _ _ _ _, trivial⟩, fun _ _ => le_of_eq rfl, trivial,
    trivial, fun w _ => (solves_in_time w).1⟩,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Gathering.RowsLimitedFsync
