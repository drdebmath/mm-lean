module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialResidual
public import MobilityMatters.Survey.UniformCircleFormation.Shared.ChrCrossSelf

@[expose] public section

/-!
# ASYNC uniform circle formation: invariant of the Co-radial radial prefix

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.5, pp. 59–60 | `chr_inv_start` | PROVED |
| procedure selection (§4.2 p. 32), Theorem 5.2.5 | `chr_genDest` | PROVED |
| Flocchini2017Uniform, procedure Co-radial p. 36, Lemma 5.3.5 | `chr_inv_safe` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The unstarted Half-disk turn of robot `s`, still on the old principal line `v`: it is the
closest robot of its ray, its path lies in `SED/3`, and every other point of its path is strictly
on the side `w = ±v`, within sixty degrees, where exactly one robot `k` stands. -/
def CHRPending {n : ℕ} (S : Finset P) (x : Fin n → P) (p : Fin n → Set P) (v : P) (s : Fin n) :
    Prop :=
  cross v (x s - center S) = 0 ∧ ClosestCoRadial S (x s) ∧ p s ⊆ {q | InSED3 S q} ∧
    ∃ w : P, (w = v ∨ w = -v) ∧
      (∀ q ∈ p s, q ≠ x s → 0 < cross w (q - center S) ∧ theta S (x s) q ≤ Real.pi / 3) ∧
      ∃ k, 0 < cross w (x k - center S) ∧ ∀ j, 0 < cross w (x j - center S) → j = k

/-- The four kinds of robots in the radial prefix of procedure Co-radial: at rest; a private
robot strictly inside `SED/3` with its path in `SED/3` (first gate); the closest robot of a ray
outside `SED/3` moving radially towards `SEC/3` (second gate, including a transfer in flight on
the old line); the unstarted Half-disk turn `s`. -/
def CHRKind {n : ℕ} (S : Finset P) (x : Fin n → P) (p : Fin n → Set P) (v : P) (s i : Fin n) :
    Prop :=
  p i = {x i} ∨
    (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ p i ⊆ {q | InSED3 S q}) ∨
    (ClosestCoRadial S (x i) ∧ ¬ InSED3 S (x i) ∧ p i ⊆ segment ℝ (x i) (antiFoot S (x i))) ∨
    (i = s ∧ CHRPending S x p v s)

/-- Invariant of the radial prefix (Lemma 5.3.5): a Co-radial configuration with the old
principal line kept by two antipodal anchors, robots strictly on both sides (no robot changes
side), the overlap field of the exit, and every robot of one of the kinds `CHRKind`. -/
def CHRInv {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (u : ℕ) : Prop :=
  let S := cfgAt r u
  let x := r.posAt u
  let p := path u
  IsCoRadial S ∧ ¬ IsHalfDisk S ∧ ¬ IsCentral S ∧ 0 < radius S ∧
    (∃ k, InSED3 S (x k)) ∧
    (∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j,
      SameRay ℝ (q - center S) (q' - center S) →
        SameRay ℝ (x i - center S) (q - center S) ∧
        SameRay ℝ (x j - center S) (q' - center S)) ∧
    (∀ i q, q ∈ p i → q ≠ center S) ∧
    ∃ a b s, Antipodal S (x a) (x b) ∧
      (∃ i, 0 < cross (x a - center S) (x i - center S)) ∧
      (∃ j, cross (x a - center S) (x j - center S) < 0) ∧
      (∀ i q, q ∈ p i →
        (0 < cross (x a - center S) (x i - center S) →
          0 < cross (x a - center S) (q - center S)) ∧
        (cross (x a - center S) (x i - center S) < 0 →
          cross (x a - center S) (q - center S) < 0)) ∧
      ∀ i, CHRKind S x p (x a - center S) s i

/-- Copy of `CentralHalfTurnSide` (that definition lives in the consumer file). -/
def CHRTurnSide {n : ℕ} (S : Finset P) (x : Fin n → P) (s : Fin n) (A : Set P) : Prop :=
  ∃ w : P, w ≠ 0 ∧ cross w (x s - center S) = 0 ∧
    (∃ a b, Antipodal S (x a) (x b) ∧ cross w (x a - center S) = 0) ∧
    (∃ k, 0 < cross w (x k - center S) ∧ ∀ j, 0 < cross w (x j - center S) → j = k) ∧
    ∀ q ∈ A, SameRay ℝ (x s - center S) (q - center S) ∨
      (0 < cross w (q - center S) ∧ theta S (x s) q ≤ Real.pi / 3)

/-- Copy of `CentralHalfTurnReady` (that definition lives in the consumer file). -/
def CHRReady {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (u : ℕ) : Prop :=
  let S := cfgAt r u
  let x := r.posAt u
  let p := path u
  IsCoRadial S ∧ ¬ IsHalfDisk S ∧ 0 < radius S ∧
    (∃ i, InSED3 S (x i)) ∧
    (∃ a b, Antipodal S (x a) (x b)) ∧
    (∀ i q, q ∈ p i → q ≠ center S) ∧
    (∀ i j, i ≠ j → ∀ q ∈ p i, ∀ z ∈ p j,
      SameRay ℝ (q - center S) (z - center S) →
      SameRay ℝ (x i - center S) (q - center S) ∧
      SameRay ℝ (x j - center S) (z - center S)) ∧
    ((∀ i, p i = {x i}) ∨
      ∃ s, (∀ i, i ≠ s → p i = {x i}) ∧ ClosestCoRadial S (x s) ∧
        p s ⊆ {q | InSED3 S q} ∧ CHRTurnSide S x s (p s) ∧
        ∀ q ∈ p s, SameRay ℝ (x s - center S) (q - center S) → q = x s)

/-! ## Helpers -/

/-- The cross product with a negated left vector is the negation of the cross product: `cross (-v) w = -cross v w`. -/
theorem chr_cross_neg_left (v w : P) : cross (-v) w = -cross v w := by
  simp only [cross, WithLp.ofLp_neg, Pi.neg_apply]; ring

/-- The cross product of a vector with itself vanishes: `cross v v = 0`. -/
theorem chr_cross_self (v : P) : cross v v = 0 := ucf_cross_self v

/-- The cross product is homogeneous in the right argument: `cross v (k • w) = k * cross v w`. -/
theorem chr_cross_smul_right (k : ℝ) (v w : P) : cross v (k • w) = k * cross v w := by
  simp only [cross, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- For weights `a + b = 1`, the cross product of `v` with the affine combination `a • x + b • q`, taken relative to `c`, is the same combination of the cross products of `v` with `x - c` and `q - c`. -/
theorem chr_cross_comb (v x q c : P) {a b : ℝ} (h : a + b = 1) :
    cross v (a • x + b • q - c) = a * cross v (x - c) + b * cross v (q - c) := by
  simp only [cross, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (v.ofLp 0 * c.ofLp 1 - v.ofLp 1 * c.ofLp 0) * h

/-- A segment from a point strictly left of the line `v` to a point not strictly left of it
meets the line. -/
theorem chr_exists_cross_zero {v x q c : P} (h0 : 0 < cross v (x - c))
    (h1 : cross v (q - c) ≤ 0) : ∃ z ∈ segment ℝ x q, cross v (z - c) = 0 := by
  have hd : 0 < cross v (x - c) - cross v (q - c) := by linarith
  have hs : -cross v (q - c) / (cross v (x - c) - cross v (q - c)) +
      cross v (x - c) / (cross v (x - c) - cross v (q - c)) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
  refine ⟨(-cross v (q - c) / (cross v (x - c) - cross v (q - c))) • x +
      (cross v (x - c) / (cross v (x - c) - cross v (q - c))) • q,
    ⟨_, _, div_nonneg (by linarith) hd.le, div_nonneg h0.le hd.le, hs, rfl⟩, ?_⟩
  rw [chr_cross_comb v x q c hs]
  ring

/-- A nonzero vector on the line `v` is on the ray of `v` or of `-v`. -/
theorem chr_ray_of_cross_zero {v w : P} (hv : v ≠ 0) (hc : cross v w = 0) (hw : w ≠ 0) :
    SameRay ℝ w v ∨ SameRay ℝ w (-v) := by
  have hvv : dot v v ≠ 0 := fun h => hv (chg_zero_of hv (chr_cross_self v) h)
  have ht : dot v w / dot v v * dot v v = dot v w := div_mul_cancel₀ _ hvv
  have hw' : w = (dot v w / dot v v) • v := by
    refine sub_eq_zero.1 (chg_zero_of hv ?_ ?_)
    · simp only [cross, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hc ⊢
      linear_combination hc
    · simp only [dot, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at ht ⊢
      linear_combination -ht
  rcases lt_trichotomy (dot v w / dot v v) 0 with h | h | h
  · right
    rw [hw', show (dot v w / dot v v) • v = (-(dot v w / dot v v)) • (-v) by
      rw [neg_smul, smul_neg, neg_neg]]
    exact SameRay.sameRay_nonneg_smul_left (-v) (by linarith)
  · exfalso; apply hw; rw [hw', h, zero_smul]
  · left; rw [hw']; exact SameRay.sameRay_nonneg_smul_left v h.le

/-- On one ray, the cross product with `w` vanishes together. -/
theorem chr_cross_sameRay {w a b : P} (h : SameRay ℝ a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : cross w a = 0) : cross w b = 0 := by
  obtain ⟨r1, r2, h1, h2, he⟩ := h.exists_pos ha hb
  have : r2 * cross w b = r1 * cross w a := by
    rw [← chr_cross_smul_right, ← chr_cross_smul_right, he]
  rw [hc, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left h2.ne'

/-- For a point `y` different from the center and a nonnegative radius, the anti-footprint of `y` lies at distance `radius S / 3` from the center of `S`. -/
theorem chr_dist_antiFoot {S : Finset P} {y : P} (hy : y ≠ center S) (hr : 0 ≤ radius S) :
    dist (antiFoot S y) (center S) = radius S / 3 := by
  have hd : 0 < dist y (center S) := dist_pos.2 hy
  rw [antiFoot, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (div_nonneg hr (by norm_num)) hd.le), div_mul_cancel₀ _ hd.ne']

/-- A point of the radial segment from `y` to its anti-footprint is on the ray of `y`. -/
theorem chr_seg_antiFoot_ray {S : Finset P} {y z : P} (hr : 0 ≤ radius S)
    (hz : z ∈ segment ℝ y (antiFoot S y)) : SameRay ℝ (y - center S) (z - center S) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hk : 0 ≤ radius S / 3 / dist y (center S) :=
    div_nonneg (div_nonneg hr (by norm_num)) dist_nonneg
  have e : a • y + b • antiFoot S y - center S =
      (a + b * (radius S / 3 / dist y (center S))) • (y - center S) := by
    rw [antiFoot]
    linear_combination (norm := module) hab • center S
  rw [e]
  exact SameRay.sameRay_nonneg_smul_right _ (add_nonneg ha (mul_nonneg hb hk))

/-- The path of a robot is a segment from its position. -/
theorem chr_path_seg {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) (u : ℕ) (i : Fin n) :
    ∃ d, path u i = segment ℝ (r.posAt u i) d := by
  cases h : (r.state u).phase i with
  | idle => exact ⟨r.posAt u i, by rw [laws.idle u i h, segment_same]⟩
  | looked a cf => exact ⟨_, laws.looked u i a cf h⟩
  | moving d => exact ⟨d, laws.moving u i d h⟩

/-- Disjoint paths make the positions distinct. -/
theorem chr_inj {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) {u : ℕ}
    (hD : ∀ i j, i ≠ j → Disjoint (path u i) (path u j)) : Function.Injective (r.posAt u) := by
  intro i j h
  by_contra hij
  exact Set.disjoint_left.1 (hD i j hij) (laws.pos_mem u i) (by rw [h]; exact laws.pos_mem u j)

/-- A private robot strictly inside `SED/3` has no path point on the anchor line. -/
theorem chr_line_hit {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P}
    (hxS : ∀ j, x j ∈ S) (hmem : ∀ j, x j ∈ p j)
    (hov : ∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j,
      SameRay ℝ (q - center S) (q' - center S) →
        SameRay ℝ (x i - center S) (q - center S) ∧ SameRay ℝ (x j - center S) (q' - center S))
    (hcen : ∀ i q, q ∈ p i → q ≠ center S) (hr : 0 < radius S) {a b : Fin n}
    (hA : Antipodal S (x a) (x b)) {i : Fin n} (hpriv : ¬ IsCoRadialPt S (x i))
    (hi3 : InInt3 S (x i)) {z : P} (hz : z ∈ p i)
    (hzc : cross (x a - center S) (z - center S) = 0) : False := by
  obtain ⟨hoa, hob, hab⟩ := hA
  have hv : x a - center S ≠ 0 := by
    intro h
    rw [OnSEC, dist_eq_norm, h, norm_zero] at hoa
    linarith
  have hzc0 : z - center S ≠ 0 := sub_ne_zero.2 (hcen i z hz)
  have key : ∀ j, OnSEC S (x j) → SameRay ℝ (z - center S) (x j - center S) → False := by
    intro j hoj hsr
    have hne : x i ≠ x j := by
      intro h
      unfold InInt3 at hi3
      unfold OnSEC at hoj
      rw [h, hoj] at hi3
      linarith
    have hij : i ≠ j := fun h => hne (by rw [h])
    have h1 := (hov i j hij z hz (x j) (hmem j) hsr).1
    exact hpriv ⟨x j, hxS j, hne, h1.trans hsr (fun h => absurd h hzc0)⟩
  rcases chr_ray_of_cross_zero hv hzc hzc0 with h | h
  · exact key a hoa h
  · have e : -(x a - center S) = x b - center S := by rw [hab, neg_neg]
    rw [e] at h
    exact key b hob h

/-- A radial path of `i` meeting the path of `j` makes `i`, `j` co-radial. -/
theorem chr_meet {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P}
    (hmem : ∀ j, x j ∈ p j) (hinj : Function.Injective x)
    (hov : ∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j,
      SameRay ℝ (q - center S) (q' - center S) →
        SameRay ℝ (x i - center S) (q - center S) ∧ SameRay ℝ (x j - center S) (q' - center S))
    (hcen : ∀ i q, q ∈ p i → q ≠ center S) (hr : 0 ≤ radius S) {i j : Fin n} (hij : i ≠ j)
    {z : P} (hz : z ∈ segment ℝ (x i) (antiFoot S (x i))) (hzj : z ∈ p j) :
    CoRadialWith S (x i) (x j) ∧ CoRadialWith S (x j) (x i) := by
  have h1 := chr_seg_antiFoot_ray hr hz
  have h2 := (hov i j hij (x i) (hmem i) z hzj h1).2
  have h3 : SameRay ℝ (x i - center S) (x j - center S) :=
    h1.trans h2.symm (fun h => absurd h (sub_ne_zero.2 (hcen j z hzj)))
  have hne : x i ≠ x j := fun h => hij (hinj h)
  exact ⟨⟨hne, h3⟩, ⟨hne.symm, h3.symm⟩⟩

/-- Second gate: the radial path of the closest robot outside `SED/3` meets no other path. -/
theorem chr_gate2 {n : ℕ} {S : Finset P} {x : Fin n → P} {p : Fin n → Set P}
    (hxS : ∀ j, x j ∈ S) (hmem : ∀ j, x j ∈ p j) (hinj : Function.Injective x)
    (hov : ∀ i j, i ≠ j → ∀ q ∈ p i, ∀ q' ∈ p j,
      SameRay ℝ (q - center S) (q' - center S) →
        SameRay ℝ (x i - center S) (q - center S) ∧ SameRay ℝ (x j - center S) (q' - center S))
    (hcen : ∀ i q, q ∈ p i → q ≠ center S) (hr : 0 ≤ radius S) {v : P} {s : Fin n}
    (hkind : ∀ j, CHRKind S x p v s j) {i j : Fin n} (hij : i ≠ j)
    (hcl : ClosestCoRadial S (x i)) (hout : ¬ InSED3 S (x i)) {z : P}
    (hz : z ∈ segment ℝ (x i) (antiFoot S (x i))) (hzj : z ∈ p j) : False := by
  obtain ⟨hc1, hc2⟩ := chr_meet hmem hinj hov hcen hr hij hz hzj
  have hlt := hcl.2 (x j) (hxS j) hc1
  rcases hkind j with h | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨rfl, -, h1, -⟩
  · rw [h, Set.mem_singleton_iff] at hzj
    subst hzj
    have hxi : x i ≠ center S := hcen i (x i) (hmem i)
    have hfoot : dist (antiFoot S (x i)) (center S) ≤ dist (x i) (center S) := by
      rw [chr_dist_antiFoot hxi hr]
      unfold InSED3 at hout
      push Not at hout
      exact hout.le
    have := (convex_closedBall (center S) (dist (x i) (center S))).segment_subset
      (Metric.mem_closedBall.2 le_rfl) (Metric.mem_closedBall.2 hfoot) hz
    rw [Metric.mem_closedBall] at this
    linarith
  · exact h1 ⟨x i, hxS i, hc2⟩
  · linarith [h1.2 (x i) (hxS i) hc2]
  · linarith [h1.2 (x i) (hxS i) hc2]

/-- The first Co-radial exit configuration satisfies the invariant. Use the exit's four classes
(class 2 is the first-gate kind, class 3 the pending turn with the sixty-degree bound on `k`
dropped, class 4 the second-gate kind); robots on both sides from `¬ IsHalfDisk` with `±v`; the
side field from the overlap field: a path is a segment from its robot (`laws.moving`,
`laws.looked`), and a private path that reached the old line would meet an anchor ray. -/
theorem chr_inv_start {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) {start : ℕ}
    (hD : ∀ i j, i ≠ j → Disjoint (path start i) (path start j))
    (hstart : CentralHalfExit r path start) (hco : IsCoRadial (cfgAt r start)) :
    CHRInv r path start := by
  clear hD
  obtain ⟨hHD, hCen, hr, hk, hov, hcen, a, b, s, hA, hcl⟩ := hstart
  have hxS : ∀ j, r.posAt start j ∈ cfgAt r start :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hv0 : r.posAt start a - center (cfgAt r start) ≠ 0 := by
    intro h
    have hoa := hA.1
    rw [OnSEC, dist_eq_norm, h, norm_zero] at hoa
    linarith
  refine ⟨hco, hHD, hCen, hr, hk, hov, hcen, a, b, s, hA, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    refine hHD ⟨_, hv0, fun z hz => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact h i
  · by_contra h
    push Not at h
    refine hHD ⟨_, neg_ne_zero.2 hv0, fun z hz => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    rw [chr_cross_neg_left]
    linarith [h i]
  · intro i q hq
    rcases hcl i with h1 | ⟨hpriv, hi3, -⟩ | ⟨rfl, hw⟩ | ⟨-, hcr, -, -⟩
    · rw [h1, Set.mem_singleton_iff] at hq
      rw [hq]
      exact ⟨id, id⟩
    · obtain ⟨d, hd⟩ := chr_path_seg laws start i
      have hseg : segment ℝ (r.posAt start i) q ⊆ path start i := by
        rw [hd] at hq ⊢
        exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hq
      have hit := fun {z : P} (hz : z ∈ path start i) =>
        chr_line_hit hxS (laws.pos_mem start) hov hcen hr hA hpriv hi3 (z := z) hz
      constructor
      · intro hpos
        by_contra hneg
        push Not at hneg
        obtain ⟨z, hz, hz0⟩ := chr_exists_cross_zero hpos hneg
        exact hit (hseg hz) hz0
      · intro hneg
        by_contra hpos
        push Not at hpos
        obtain ⟨z, hz, hz0⟩ := chr_exists_cross_zero
          (v := -(r.posAt start a - center (cfgAt r start))) (x := r.posAt start i) (q := q)
          (c := center (cfgAt r start))
          (by rw [chr_cross_neg_left]; linarith) (by rw [chr_cross_neg_left]; linarith)
        rw [chr_cross_neg_left, neg_eq_zero] at hz0
        exact hit (hseg hz) hz0
    · have := hw.1
      constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  · intro i
    rcases hcl i with h | h | ⟨hi, hw⟩ | ⟨h1, -, h3, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨e1, e2, e3, w, e4, e5, k, e6, e7, -⟩ := hw
      exact Or.inr (Or.inr (Or.inr ⟨hi, e1, e2, e3, w, e4, e5, k, e6, e7⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h3, h4⟩))

/-- Under the invariant the algorithm runs procedure Co-radial: no Regular set (an `SED/3`
robot is not on `SEC`, `regular_onSEC` with the anchors), no Pre-regular set
(`preRegular_not_inSED3`, `n` distinct positions by `hD`), not Central, not Half-disk. -/
theorem chr_genDest {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) {u : ℕ}
    (hD : ∀ i j, i ≠ j → Disjoint (path u i) (path u j)) (hI : CHRInv r path u)
    (regular_onSEC : ∀ {S : Finset P} {a b : P},
      a ∈ S → b ∈ S → Antipodal S a b → ¬ IsHalfDisk S → IsRegular S →
        ∀ q ∈ S, OnSEC S q) (y : P) :
    genDest W Fs Cr (cfgAt r u) y = orStay (coRadialDest (cfgAt r u) y) y := by
  obtain ⟨hco, hHD, hCen, hr, ⟨k, hk⟩, -, -, a, b, -, hA, -⟩ := hI
  have hinj := chr_inj laws hD
  have hxS : ∀ j, r.posAt u j ∈ cfgAt r u := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hreg : ¬ IsRegular (cfgAt r u) := by
    intro hR
    have := regular_onSEC (hxS a) (hxS b) hA hHD hR _ (hxS k)
    unfold OnSEC at this
    unfold InSED3 at hk
    linarith
  have hpre : ¬ IsPreRegular (cfgAt r u) := by
    intro hP
    have hcard : (cfgAt r u).card = n := by
      unfold cfgAt
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact preRegular_not_inSED3 (by rw [hcard]; exact hn) hP _ (hxS k) hk
  unfold genDest genStep
  rw [ite_eq_right hreg, ite_eq_right hpre, ite_eq_right hCen, ite_eq_right hHD, ite_eq_left hco]

/-- Under the invariant the next Look is safe, unless neither gate of procedure Co-radial is
open, and then the turn is ready. First gate: a private robot looks and moves radially to its
`antiFoot`; the overlap field puts any meeting path's robot on its ray, contradicting privacy.
Second gate: the closest robot of a ray outside `SED/3` moves radially inwards; a meeting path's
robot is on the same ray, hence farther and at rest. Other Looks stay put (`hD`). With neither
gate, the kinds left are rest and the pending turn: `CHRReady` (with `w`, the anchors, `k`). -/
theorem chr_inv_safe {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {path : ℕ → Fin n → Set P} (laws : CentralHalfPathLaws r W Fs Cr path) {u : ℕ}
    (hD : ∀ i j, i ≠ j → Disjoint (path u i) (path u j)) (hI : CHRInv r path u)
    (regular_onSEC : ∀ {S : Finset P} {a b : P},
      a ∈ S → b ∈ S → Antipodal S a b → ¬ IsHalfDisk S → IsRegular S →
        ∀ q ∈ S, OnSEC S q) :
    centralHalfSafe r path u ∨ CHRReady r path u := by
  have hgen := chr_genDest hn laws hD hI regular_onSEC
  obtain ⟨hco, hHD, hCen, hr, hk, hov, hcen, a, b, s, hA, -, -, -, hkind⟩ := hI
  have hinj := chr_inj laws hD
  have hxS : ∀ j, r.posAt u j ∈ cfgAt r u := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hmem := laws.pos_mem u
  have hv0 : r.posAt u a - center (cfgAt r u) ≠ 0 := by
    intro h
    have hoa := hA.1
    rw [OnSEC, dist_eq_norm, h, norm_zero] at hoa
    linarith
  have hstay : ∀ i j, j ≠ i →
      path (u + 1) i ⊆ segment ℝ (r.posAt u i) (r.posAt u i) →
        Disjoint (path (u + 1) i) (path u j) := by
    intro i j hji hsub
    rw [segment_same] at hsub
    refine Set.disjoint_left.2 fun z hz hzj => ?_
    rw [Set.mem_singleton_iff.1 (hsub hz)] at hzj
    exact Set.disjoint_left.1 (hD i j hji.symm) (hmem i) hzj
  by_cases hg1 : ∃ y ∈ cfgAt r u, ¬ IsCoRadialPt (cfgAt r u) y ∧ InInt3 (cfgAt r u) y
  · left
    intro i hidle hev j hji
    obtain ⟨-, d, hd, hsub⟩ := laws.fresh u i hidle hev
    rw [hgen, coRadialDest, ite_eq_left hg1] at hd
    by_cases hpi : ¬ IsCoRadialPt (cfgAt r u) (r.posAt u i) ∧ InInt3 (cfgAt r u) (r.posAt u i)
    · rw [ite_eq_left hpi, orStay, ite_eq_left (Set.singleton_nonempty _), Set.mem_singleton_iff] at hd
      subst hd
      exact Set.disjoint_left.2 fun z hz hzj =>
        hpi.1 ⟨_, hxS j, (chr_meet hmem hinj hov hcen hr.le hji.symm (hsub hz) hzj).1⟩
    · rw [ite_eq_right hpi, orStay, ite_eq_left (Set.singleton_nonempty _), Set.mem_singleton_iff] at hd
      subst hd
      exact hstay i j hji hsub
  by_cases hg2 : ∃ y ∈ cfgAt r u, ClosestCoRadial (cfgAt r u) y ∧ ¬ InSED3 (cfgAt r u) y
  · left
    intro i hidle hev j hji
    obtain ⟨-, d, hd, hsub⟩ := laws.fresh u i hidle hev
    rw [hgen, coRadialDest, ite_eq_right hg1, ite_eq_left hg2] at hd
    by_cases hpi : ClosestCoRadial (cfgAt r u) (r.posAt u i) ∧ ¬ InSED3 (cfgAt r u) (r.posAt u i)
    · rw [ite_eq_left hpi, orStay, ite_eq_left (Set.singleton_nonempty _), Set.mem_singleton_iff] at hd
      subst hd
      exact Set.disjoint_left.2 fun z hz hzj =>
        chr_gate2 hxS hmem hinj hov hcen hr.le hkind hji.symm hpi.1 hpi.2 (hsub hz) hzj
    · rw [ite_eq_right hpi, orStay, ite_eq_left (Set.singleton_nonempty _), Set.mem_singleton_iff] at hd
      subst hd
      exact hstay i j hji hsub
  right
  have hrest : ∀ i, i ≠ s → path u i = {r.posAt u i} := by
    intro i his
    rcases hkind i with h | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩
    · exact h
    · exact absurd ⟨_, hxS i, h1, h2⟩ hg1
    · exact absurd ⟨_, hxS i, h1, h2⟩ hg2
    · exact absurd h1 his
  refine ⟨hco, hHD, hr, hk, ⟨a, b, hA⟩, hcen, hov, ?_⟩
  by_cases hps : CHRPending (cfgAt r u) (r.posAt u) (path u) (r.posAt u a - center (cfgAt r u)) s
  · right
    obtain ⟨e1, e2, e3, w, hw, e5, k, e6, e7⟩ := hps
    have hws : cross w (r.posAt u s - center (cfgAt r u)) = 0 := by
      rcases hw with rfl | rfl
      · exact e1
      · rw [chr_cross_neg_left, e1, neg_zero]
    refine ⟨s, hrest, e2, e3, ⟨w, ?_, hws, ⟨a, b, hA, ?_⟩, ⟨k, e6, e7⟩, ?_⟩, ?_⟩
    · rcases hw with rfl | rfl
      · exact hv0
      · exact neg_ne_zero.2 hv0
    · rcases hw with rfl | rfl
      · exact chr_cross_self _
      · rw [chr_cross_neg_left, chr_cross_self, neg_zero]
    · intro q hq
      by_cases hqs : q = r.posAt u s
      · left; rw [hqs]
      · exact Or.inr (e5 q hq hqs)
    · intro q hq hsr
      by_contra hqs
      have h1 := (e5 q hq hqs).1
      have h2 := chr_cross_sameRay hsr (sub_ne_zero.2 (hcen s _ (hmem s)))
        (sub_ne_zero.2 (hcen s q hq)) hws
      linarith
  · left
    intro i
    rcases hkind i with h | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd ⟨_, hxS i, h1, h2⟩ hg1
    · exact absurd ⟨_, hxS i, h1, h2⟩ hg2
    · exact absurd h hps

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

