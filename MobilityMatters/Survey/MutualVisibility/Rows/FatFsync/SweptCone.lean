module

public import MobilityMatters.Assemble.Plane.Fat
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

/-!
# Fat robots: a hidden robot lies in the cone of the seen ones (V-cone)

Stub of hub task #925 (split, Contract A approved 21 Dec 2026, shared fact S0d).  Status:
PROVED (hub task #5723).  Boundary sight `SeesFatBoundary` ([Alsaedi2022Fat] §2 p. 4),
radius-1 discs with centres at least 2 apart.

Proof (hub task #5723).  Put `i`'s centre at the origin and `j`'s centre at `(D, 0)` (`D ≥ 2`),
in the orthonormal coordinates `vcX`, `vcY`.  For a height `h` with `|h| < 1` the chord
`vcG τ h`, `τ ∈ [w, D - w]`, `w = √(1 - h²)`, runs from `i`'s circle to `j`'s circle, so some
third disc meets it.  The robot `m` whose disc is met first (`vc_first`) is seen by `i`:
the chord up to the first contact point misses every other disc, because a second disc through
the contact point would touch `m`'s disc there, which forces `m` to lie exactly `1` above or below
the chord (`vc_tie`), or both centres to be the same point at the start (`vc_start`); the height
`h` is chosen off these finitely many values (`vc_generic`).  The first-hit robot lies strictly in
front of `i` (`vc_pos`) and within height `1` of the chord.  Taking `h` just below `1` and just
above `-1` (closer than every nonzero robot height, `vc_gap`) gives a seen robot with
nonnegative height and one with nonpositive height, both in front, and `j`'s centre is in their
cone (`vc_cone`).

Numeric support (not a proof; the coordinator's amendment (b) of 21 Dec 2026): 1,260 random
fat configurations of 4-9 robots (square and flattened boxes, seeds 3-5,
`ownscratch/lane1/925/vcone.py`, boundary sight sampled with 72 points per circle) gave 2,990
hidden ordered pairs and none outside the cone of the seen centres.  Under centre sight the
statement is false (#925 contract part 1: `i = (0,0)`, `l = (3,0)`, `k = (5.67,1.95)`).

| source | Lean name | status |
|---|---|---|
| #925 contract part 4 (S0d, V-cone) | `hidden_in_visible_cone` | PROVED |
| (helper) first robot met by a chord of the tube is seen | `vc_hit` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.FatFsync.Swept

open MobilityMatters.Plane MobilityMatters.Assemble.Plane

/-- Squared distance in coordinates. -/
theorem vc_dist_sq (z w : P) :
    dist z w ^ 2 = (z.ofLp 0 - w.ofLp 0) ^ 2 + (z.ofLp 1 - w.ofLp 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Coordinate along the unit direction `(e0, e1)`, with origin `o`. -/
def vcX (o : P) (e0 e1 : ℝ) (z : P) : ℝ :=
  (z.ofLp 0 - o.ofLp 0) * e0 + (z.ofLp 1 - o.ofLp 1) * e1

/-- Coordinate across the unit direction `(e0, e1)` (to its left), with origin `o`. -/
def vcY (o : P) (e0 e1 : ℝ) (z : P) : ℝ :=
  (z.ofLp 1 - o.ofLp 1) * e0 - (z.ofLp 0 - o.ofLp 0) * e1

/-- The point with coordinates `(τ, h)`. -/
def vcG (o : P) (e0 e1 τ h : ℝ) : P :=
  !₂[o.ofLp 0 + τ * e0 - h * e1, o.ofLp 1 + τ * e1 + h * e0]

/-- Squared distance expressed in the `vcX` and `vcY` coordinates relative to `o` along the unit direction `(e0, e1)` (`he`). For arbitrary points `z w`, the squared distance is the sum of the squared differences of their `vcX` coordinates and of their `vcY` coordinates. -/
theorem vc_dist_XY {o : P} {e0 e1 : ℝ} (he : e0 ^ 2 + e1 ^ 2 = 1) (z w : P) :
    dist z w ^ 2 = (vcX o e0 e1 z - vcX o e0 e1 w) ^ 2 + (vcY o e0 e1 z - vcY o e0 e1 w) ^ 2 := by
  rw [vc_dist_sq]
  unfold vcX vcY
  linear_combination (-((z.ofLp 0 - w.ofLp 0) ^ 2 + (z.ofLp 1 - w.ofLp 1) ^ 2)) * he

/-- The `vcX` coordinate of the point `vcG o e0 e1 τ h`, taken relative to `o` along the unit direction `(e0, e1)` (`he`), recovers the parameter `τ`; the height `h` does not affect the `vcX` coordinate. -/
theorem vc_X_G {o : P} {e0 e1 : ℝ} (he : e0 ^ 2 + e1 ^ 2 = 1) (τ h : ℝ) :
    vcX o e0 e1 (vcG o e0 e1 τ h) = τ := by
  unfold vcX vcG
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination τ * he

/-- The `vcY` coordinate of the point `vcG o e0 e1 τ h`, taken relative to `o` along the unit direction `(e0, e1)` (`he`), recovers the height `h`; the parameter `τ` does not affect the `vcY` coordinate. -/
theorem vc_Y_G {o : P} {e0 e1 : ℝ} (he : e0 ^ 2 + e1 ^ 2 = 1) (τ h : ℝ) :
    vcY o e0 e1 (vcG o e0 e1 τ h) = h := by
  unfold vcY vcG
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination h * he

/-- The `k`-th coordinate of `AffineMap.lineMap p q s` is the affine interpolation `p.ofLp k + s * (q.ofLp k - p.ofLp k)`, so `s = 0` gives `p` and `s = 1` gives `q` in each coordinate. -/
theorem vc_lineMap_coord (p q : P) (s : ℝ) (k : Fin 2) :
    (AffineMap.lineMap p q s : P).ofLp k = p.ofLp k + s * (q.ofLp k - p.ofLp k) := by
  simp [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  ring

/-- A point `z` on the segment from `vcG o e0 e1 a h` to `vcG o e0 e1 b h` (`a ≤ b`, unit direction `(e0, e1)` by `he`) has `vcY` coordinate `h` and `vcX` coordinate `τ` for some `τ` with `a ≤ τ ≤ b`. -/
theorem vc_seg {o : P} {e0 e1 : ℝ} (he : e0 ^ 2 + e1 ^ 2 = 1) (a b h : ℝ) (hab : a ≤ b)
    (z : P) (hz : z ∈ segment ℝ (vcG o e0 e1 a h) (vcG o e0 e1 b h)) :
    ∃ τ, a ≤ τ ∧ τ ≤ b ∧ vcX o e0 e1 z = τ ∧ vcY o e0 e1 z = h := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
  refine ⟨a + s * (b - a), by nlinarith, by nlinarith, ?_, ?_⟩
  · unfold vcX
    rw [vc_lineMap_coord, vc_lineMap_coord]
    unfold vcG
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (a + s * (b - a)) * he
  · unfold vcY
    rw [vc_lineMap_coord, vc_lineMap_coord]
    unfold vcG
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination h * he

/-- A nonnegative real `d` with `d ^ 2 = 1` equals `1`; nonnegativity `h0` excludes the other square root `-1`. -/
theorem vc_eq_one {d : ℝ} (h0 : 0 ≤ d) (h : d ^ 2 = 1) : d = 1 := by
  nlinarith

/-- The first parameter of a chord inside one disc. -/
theorem vc_first (w h D X Y τ : ℝ) (h1 : w ≤ τ) (_h2 : τ ≤ D - w)
    (hle : (τ - X) ^ 2 + (h - Y) ^ 2 ≤ 1) :
    w ≤ max w (X - Real.sqrt (1 - (h - Y) ^ 2)) ∧
      max w (X - Real.sqrt (1 - (h - Y) ^ 2)) ≤ τ ∧
      (max w (X - Real.sqrt (1 - (h - Y) ^ 2)) - X) ^ 2 + (h - Y) ^ 2 ≤ 1 ∧
      (w < max w (X - Real.sqrt (1 - (h - Y) ^ 2)) →
        max w (X - Real.sqrt (1 - (h - Y) ^ 2)) ≤ X ∧
        (max w (X - Real.sqrt (1 - (h - Y) ^ 2)) - X) ^ 2 + (h - Y) ^ 2 = 1) := by
  have hq : (h - Y) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (τ - X)]
  set r := Real.sqrt (1 - (h - Y) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - (h - Y) ^ 2 := Real.sq_sqrt (by linarith)
  have hlo : X - r ≤ τ := by nlinarith
  have hhi : τ ≤ X + r := by nlinarith
  refine ⟨le_max_left _ _, max_le h1 hlo, ?_, ?_⟩
  · have a1 : X - r ≤ max w (X - r) := le_max_right _ _
    have a2 : max w (X - r) ≤ X + r := max_le (by linarith) (by linarith)
    nlinarith
  · intro hlt
    have hf : max w (X - r) = X - r := by
      rcases le_total w (X - r) with h' | h'
      · exact max_eq_right h'
      · rw [max_eq_left h'] at hlt
        exact absurd hlt (lt_irrefl _)
    rw [hf]
    constructor
    · linarith
    · nlinarith

/-- A chord point at a parameter at least `w ≥ 0` lies in a disc of a robot at least `2` from
the origin only if that robot is strictly in front. -/
theorem vc_pos (X Y h τ w : ℝ) (hw2 : w ^ 2 = 1 - h ^ 2) (hw0 : 0 ≤ w) (hτ : w ≤ τ)
    (hle : (τ - X) ^ 2 + (h - Y) ^ 2 ≤ 1) (hfar : 4 ≤ X ^ 2 + Y ^ 2) (hh : h ^ 2 < 1) :
    0 < X := by
  by_contra hX
  replace hX : X ≤ 0 := not_lt.mp hX
  have hτ0 : 0 ≤ τ := le_trans hw0 hτ
  have h1 : w ^ 2 + X ^ 2 ≤ (τ - X) ^ 2 := by nlinarith [mul_nonneg hτ0 (neg_nonneg.mpr hX)]
  have hY2 : X ^ 2 + Y ^ 2 ≤ 2 * h * Y := by nlinarith
  have hhY : 2 ≤ h * Y := by nlinarith
  have hYp : 0 < Y ^ 2 := by nlinarith [sq_nonneg X]
  have h3 : h ^ 2 * Y ^ 2 < Y ^ 2 := by nlinarith
  nlinarith [sq_nonneg X]

/-- At the start of the chord: a disc through the start point of a robot at least `2` away. -/
theorem vc_start (X Y w h : ℝ) (hw : w ^ 2 + h ^ 2 = 1) (hb : (w - X) ^ 2 + (h - Y) ^ 2 ≤ 1)
    (hf : 4 ≤ X ^ 2 + Y ^ 2) : X = 2 * w ∧ Y = 2 * h := by
  have : (X - 2 * w) ^ 2 + (Y - 2 * h) ^ 2 ≤ 0 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (X - 2 * w), sq_nonneg (Y - 2 * h)]

/-- Two discs through one point, both centres not behind it along the chord. -/
theorem vc_tie (a b a' b' : ℝ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (h1 : a ^ 2 + b ^ 2 ≤ 1)
    (h2 : a' ^ 2 + b' ^ 2 ≤ 1) (h3 : 4 ≤ (a - a') ^ 2 + (b - b') ^ 2) : b = 1 ∨ b = -1 := by
  have h4 : (a + a') ^ 2 + (b + b') ^ 2 ≤ 0 := by nlinarith
  have h5 : a + a' = 0 := by nlinarith [sq_nonneg (a + a'), sq_nonneg (b + b')]
  have h6 : b + b' = 0 := by nlinarith [sq_nonneg (a + a'), sq_nonneg (b + b')]
  have ha0 : a = 0 := by linarith
  have ha0' : a' = 0 := by linarith
  have hb' : b' = -b := by linarith
  subst ha0 ha0' hb'
  have : (b - 1) * (b + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

/-- For a finite family `f` of reals there is a `δ` with `0 < δ < 1` that is strictly smaller in absolute value than every nonzero value `f l`: whenever `f l ≠ 0`, `δ < |f l|`. -/
theorem vc_gap {k : ℕ} (f : Fin k → ℝ) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ l, f l ≠ 0 → δ < |f l| := by
  classical
  by_cases hS : (Finset.univ.filter (fun l => f l ≠ 0)).Nonempty
  · obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image _ (fun l => |f l|) hS
    have h0 : 0 < |f l0| := abs_pos.mpr (Finset.mem_filter.mp hl0).2
    refine ⟨min (1 / 2) (|f l0| / 2), lt_min (by norm_num) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun l hl => ?_⟩
    have := hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · refine ⟨1 / 2, by norm_num, by norm_num, fun l hl => ?_⟩
    exact absurd ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩ hS

/-- Between any `a < b` there is a height `h` avoiding the finitely many forbidden values determined by `f`: for every `l`, `f l ≠ h + 1` and `f l ≠ h - 1`, i.e. `h` differs from both `f l - 1` and `f l + 1`. -/
theorem vc_generic {k : ℕ} (f : Fin k → ℝ) (a b : ℝ) (hab : a < b) :
    ∃ h, a < h ∧ h < b ∧ ∀ l, f l ≠ h + 1 ∧ f l ≠ h - 1 := by
  classical
  obtain ⟨h, hh, hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finset
    ((Finset.univ.image fun l => f l - 1) ∪ (Finset.univ.image fun l => f l + 1))
  refine ⟨h, hh.1, hh.2, fun l => ⟨fun he => hnot ?_, fun he => hnot ?_⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by linarith⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by linarith⟩)

/-- The point `(D, 0)` with `D > 0` is a nonnegative combination of `(Xa, Ya)` and `(Xb, Yb)` when both first coordinates are positive (`hXa`, `hXb`), `Ya ≥ 0` (`hYa`) and `Yb ≤ 0` (`hYb`): there exist `s t ≥ 0` with `s * Xa + t * Xb = D` and `s * Ya + t * Yb = 0`. -/
theorem vc_cone (Xa Ya Xb Yb D : ℝ) (hXa : 0 < Xa) (hYa : 0 ≤ Ya) (hXb : 0 < Xb) (hYb : Yb ≤ 0)
    (hD : 0 < D) : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s * Xa + t * Xb = D ∧ s * Ya + t * Yb = 0 := by
  rcases eq_or_lt_of_le hYa with h | h
  · refine ⟨D / Xa, 0, by positivity, le_refl _, by rw [zero_mul, add_zero]; field_simp, by rw [← h]; ring⟩
  · rcases eq_or_lt_of_le hYb with h' | h'
    · refine ⟨0, D / Xb, le_refl _, by positivity, by field_simp; ring, by rw [h']; ring⟩
    · have hK : 0 < Xa * (-Yb) + Xb * Ya := by nlinarith
      refine ⟨-Yb * D / (Xa * (-Yb) + Xb * Ya), Ya * D / (Xa * (-Yb) + Xb * Ya),
        div_nonneg (mul_nonneg (by linarith) hD.le) hK.le,
        div_nonneg (mul_nonneg hYa hD.le) hK.le, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hK.ne']
        ring
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
        left
        ring

/-- **First hit.** A hidden robot `j`: the chord at height `h` (`|h| < 1`, generic) of the tube
from `i` to `j` meets a third disc; the first robot met is seen by `i`, lies strictly in front of
`i`, and its centre is within height `1` of the chord. -/
theorem vc_hit {k : ℕ} (c : Config k) (hc : FatConfig c) (i j : Fin k)
    (hnot : ¬ SeesFatBoundary c i j) (XX YY : P → ℝ) (G : ℝ → ℝ → P) (D h : ℝ)
    (hdist : ∀ z w : P, dist z w ^ 2 = (XX z - XX w) ^ 2 + (YY z - YY w) ^ 2)
    (hXG : ∀ τ η, XX (G τ η) = τ) (hYG : ∀ τ η, YY (G τ η) = η)
    (hseg : ∀ a b η, a ≤ b → ∀ z ∈ segment ℝ (G a η) (G b η),
      ∃ τ, a ≤ τ ∧ τ ≤ b ∧ XX z = τ ∧ YY z = η)
    (hXi : XX (c i) = 0) (hYi : YY (c i) = 0) (hXj : XX (c j) = D) (hYj : YY (c j) = 0)
    (hD : 2 ≤ D) (hh : h ^ 2 < 1)
    (hgen : ∀ l, YY (c l) ≠ h + 1 ∧ YY (c l) ≠ h - 1) :
    ∃ m, m ≠ i ∧ SeesFatBoundary c i m ∧ 0 < XX (c m) ∧ (h - YY (c m)) ^ 2 ≤ 1 := by
  classical
  have hfar : ∀ l, l ≠ i → 4 ≤ XX (c l) ^ 2 + YY (c l) ^ 2 := by
    intro l hl
    have h2 := hc l i hl
    have h3 := hdist (c l) (c i)
    rw [hXi, hYi] at h3
    nlinarith [dist_nonneg (x := c l) (y := c i)]
  have hpair : ∀ l m, l ≠ m → 4 ≤ (XX (c l) - XX (c m)) ^ 2 + (YY (c l) - YY (c m)) ^ 2 := by
    intro l m hlm
    have h2 := hc l m hlm
    rw [← hdist]
    nlinarith [dist_nonneg (x := c l) (y := c m)]
  set w := Real.sqrt (1 - h ^ 2) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by linarith)
  have hw1 : w ≤ 1 := by nlinarith
  have hwD : w ≤ D - w := by linarith
  have hPs : G w h ∈ Metric.sphere (c i) 1 := by
    rw [Metric.mem_sphere]
    have h3 := hdist (G w h) (c i)
    rw [hXG, hYG, hXi, hYi] at h3
    exact vc_eq_one dist_nonneg (by rw [h3]; linarith)
  have hQs : G (D - w) h ∈ Metric.sphere (c j) 1 := by
    rw [Metric.mem_sphere]
    have h3 := hdist (G (D - w) h) (c j)
    rw [hXG, hYG, hXj, hYj] at h3
    exact vc_eq_one dist_nonneg (by rw [h3]; linarith)
  have hblk : ∃ l, l ≠ i ∧ l ≠ j ∧
      ∃ τ, w ≤ τ ∧ τ ≤ D - w ∧ (τ - XX (c l)) ^ 2 + (h - YY (c l)) ^ 2 ≤ 1 := by
    by_contra hcon
    apply hnot
    refine ⟨G w h, hPs, G (D - w) h, hQs, fun l hli hlj => ?_⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz, hzb⟩
    obtain ⟨τ, h1, h2, hXz, hYz⟩ := hseg w (D - w) h hwD z hz
    apply hcon
    refine ⟨l, hli, hlj, τ, h1, h2, ?_⟩
    have h3 := hdist z (c l)
    rw [hXz, hYz] at h3
    have hd := Metric.mem_closedBall.mp hzb
    nlinarith [dist_nonneg (x := z) (y := c l)]
  let fst : Fin k → ℝ := fun l => max w (XX (c l) - Real.sqrt (1 - (h - YY (c l)) ^ 2))
  let Bl : Finset (Fin k) := Finset.univ.filter (fun l => l ≠ i ∧ l ≠ j ∧
      ∃ τ, w ≤ τ ∧ τ ≤ D - w ∧ (τ - XX (c l)) ^ 2 + (h - YY (c l)) ^ 2 ≤ 1)
  have hne : Bl.Nonempty := by
    obtain ⟨l, hl⟩ := hblk
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  obtain ⟨m, hmB, hmin⟩ := Finset.exists_min_image Bl fst hne
  obtain ⟨-, hmi, hmj, τm, hτm1, hτm2, hτm⟩ := Finset.mem_filter.mp hmB
  obtain ⟨hwF, hFτ, hFin, happ⟩ := vc_first w h D (XX (c m)) (YY (c m)) τm hτm1 hτm2 hτm
  change w ≤ fst m at hwF
  change fst m ≤ τm at hFτ
  change (fst m - XX (c m)) ^ 2 + (h - YY (c m)) ^ 2 ≤ 1 at hFin
  change w < fst m → fst m ≤ XX (c m) ∧ (fst m - XX (c m)) ^ 2 + (h - YY (c m)) ^ 2 = 1 at happ
  set F := fst m with hFdef
  have hFD : F ≤ D - w := le_trans hFτ hτm2
  have hHs : G F h ∈ Metric.sphere (c m) 1 := by
    rw [Metric.mem_sphere]
    have h3 := hdist (G F h) (c m)
    rw [hXG, hYG] at h3
    apply vc_eq_one dist_nonneg
    rcases eq_or_lt_of_le hwF with hwe | hlt
    · have htri := dist_triangle (c i) (G F h) (c m)
      have hci : dist (c i) (G F h) = 1 := by
        rw [dist_comm, ← hwe]; exact Metric.mem_sphere.mp hPs
      have h2 := hc m i hmi
      rw [dist_comm (c m) (c i)] at h2
      have h4 : 1 ≤ dist (G F h) (c m) := by linarith
      nlinarith
    · rw [h3]; exact (happ hlt).2
  refine ⟨m, hmi, ⟨G w h, hPs, G F h, hHs, fun l hli hlm => ?_⟩,
    vc_pos (XX (c m)) (YY (c m)) h τm w hw2 hw0 hτm1 hτm (hfar m hmi) hh,
    by nlinarith [sq_nonneg (τm - XX (c m))]⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hzb⟩
  obtain ⟨τ, h1, h2, hXz, hYz⟩ := hseg w F h hwF z hz
  have hlz : (τ - XX (c l)) ^ 2 + (h - YY (c l)) ^ 2 ≤ 1 := by
    have h3 := hdist z (c l)
    rw [hXz, hYz] at h3
    have hd := Metric.mem_closedBall.mp hzb
    nlinarith [dist_nonneg (x := z) (y := c l)]
  -- step 1: the contact is at the first-hit parameter, and `l` is not behind it
  have hstep : τ = F ∧ (w < F → F ≤ XX (c l)) := by
    by_cases hlj : l = j
    · rw [hlj, hXj, hYj] at hlz
      have h5 : D - τ ≤ w := by nlinarith
      refine ⟨by linarith, fun _ => ?_⟩
      rw [hlj, hXj]; linarith
    · have hlB : l ∈ Bl := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hli, hlj, τ, h1, le_trans h2 hFD, hlz⟩
      have hFl := hmin l hlB
      obtain ⟨hwl, hlτ, -, happl⟩ :=
        vc_first w h D (XX (c l)) (YY (c l)) τ h1 (le_trans h2 hFD) hlz
      change w ≤ fst l at hwl
      change fst l ≤ τ at hlτ
      change w < fst l → fst l ≤ XX (c l) ∧ _ at happl
      refine ⟨by linarith, fun hlt => ?_⟩
      have := (happl (by linarith)).1
      linarith
  obtain ⟨hτF, hbeh⟩ := hstep
  rw [hτF] at hlz
  rcases eq_or_lt_of_le hwF with hwe | hlt
  · rw [← hwe] at hlz hFin
    have hwh : w ^ 2 + h ^ 2 = 1 := by linarith
    obtain ⟨hx1, hy1⟩ := vc_start _ _ w h hwh hFin (hfar m hmi)
    obtain ⟨hx2, hy2⟩ := vc_start _ _ w h hwh hlz (hfar l hli)
    have := hpair l m hlm
    rw [hx1, hx2, hy1, hy2] at this
    norm_num at this
  · have hXm := (happ hlt).1
    have hXl := hbeh hlt
    have ht := vc_tie (XX (c m) - F) (YY (c m) - h) (XX (c l) - F) (YY (c l) - h)
      (by linarith) (by linarith) (by nlinarith) (by nlinarith)
      (by have := hpair m l (Ne.symm hlm); nlinarith)
    rcases ht with ht | ht
    · exact (hgen m).1 (by linarith)
    · exact (hgen m).2 (by linarith)

/-- **(S0d, V-cone)** Under boundary sight, the centre of a robot `j` that `i` does not see lies
in the convex cone at `i`'s centre spanned by two robots that `i` sees. -/
theorem hidden_in_visible_cone {k : ℕ} (c : Config k) (hc : FatConfig c) (i j : Fin k)
    (hij : i ≠ j) (hnot : ¬ SeesFatBoundary c i j) :
    ∃ a b, a ≠ i ∧ b ≠ i ∧ SeesFatBoundary c i a ∧ SeesFatBoundary c i b ∧
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ c j - c i = s • (c a - c i) + t • (c b - c i) := by
  set D := dist (c i) (c j) with hDdef
  have hD : 2 ≤ D := hc i j hij
  have hDpos : 0 < D := by linarith
  have hDne : D ≠ 0 := hDpos.ne'
  set Δ0 := (c j).ofLp 0 - (c i).ofLp 0 with hΔ0
  set Δ1 := (c j).ofLp 1 - (c i).ofLp 1 with hΔ1
  have hDsq : D ^ 2 = Δ0 ^ 2 + Δ1 ^ 2 := by
    rw [hDdef, dist_comm, vc_dist_sq]
  set e0 := Δ0 / D with he0
  set e1 := Δ1 / D with he1
  have h0 : e0 * D = Δ0 := div_mul_cancel₀ _ hDne
  have h1 : e1 * D = Δ1 := div_mul_cancel₀ _ hDne
  have he : e0 ^ 2 + e1 ^ 2 = 1 := by
    have h2 : (e0 ^ 2 + e1 ^ 2) * D ^ 2 = 1 * D ^ 2 := by
      linear_combination (e0 * D + Δ0) * h0 + (e1 * D + Δ1) * h1 - hDsq
    exact mul_right_cancel₀ (pow_ne_zero 2 hDne) h2
  have hXj : vcX (c i) e0 e1 (c j) = D := by
    have h2 : vcX (c i) e0 e1 (c j) * D = D * D := by
      unfold vcX
      linear_combination Δ0 * h0 + Δ1 * h1 - hDsq
    exact mul_right_cancel₀ hDne h2
  have hYj : vcY (c i) e0 e1 (c j) = 0 := by
    have h2 : vcY (c i) e0 e1 (c j) * D = 0 * D := by
      unfold vcY
      linear_combination Δ1 * h0 - Δ0 * h1
    exact mul_right_cancel₀ hDne h2
  have hXi : vcX (c i) e0 e1 (c i) = 0 := by unfold vcX; ring
  have hYi : vcY (c i) e0 e1 (c i) = 0 := by unfold vcY; ring
  have hit := vc_hit c hc i j hnot (vcX (c i) e0 e1) (vcY (c i) e0 e1) (vcG (c i) e0 e1) D
    (hdist := vc_dist_XY he) (hXG := fun τ η => vc_X_G he τ η) (hYG := fun τ η => vc_Y_G he τ η)
    (hseg := fun a b η hab z hz => vc_seg he a b η hab z hz) (hXi := hXi) (hYi := hYi)
    (hXj := hXj) (hYj := hYj) (hD := hD)
  obtain ⟨δ, hδ0, hδ1, hgap⟩ := vc_gap (fun l => vcY (c i) e0 e1 (c l))
  obtain ⟨hp, hp1, hp2, hpgen⟩ := vc_generic (fun l => vcY (c i) e0 e1 (c l)) (1 - δ) 1
    (by linarith)
  obtain ⟨hm, hm1, hm2, hmgen⟩ := vc_generic (fun l => vcY (c i) e0 e1 (c l)) (-1) (-1 + δ)
    (by linarith)
  obtain ⟨a, hai, hsa, hXa, hYa⟩ := hit hp (by nlinarith) hpgen
  obtain ⟨b, hbi, hsb, hXb, hYb⟩ := hit hm (by nlinarith) hmgen
  have hYa0 : 0 ≤ vcY (c i) e0 e1 (c a) := by
    by_contra hneg
    replace hneg : vcY (c i) e0 e1 (c a) < 0 := not_le.mp hneg
    have := hgap a hneg.ne
    rw [abs_of_neg hneg] at this
    nlinarith
  have hYb0 : vcY (c i) e0 e1 (c b) ≤ 0 := by
    by_contra hpos
    replace hpos : 0 < vcY (c i) e0 e1 (c b) := not_le.mp hpos
    have := hgap b hpos.ne'
    rw [abs_of_pos hpos] at this
    nlinarith
  obtain ⟨s, t, hs, ht, hs1, hs2⟩ := vc_cone _ _ _ _ D hXa hYa0 hXb hYb0 hDpos
  refine ⟨a, b, hai, hbi, hsa, hsb, s, t, hs, ht, ?_⟩
  unfold vcX at hs1
  unfold vcY at hs2
  ext q
  fin_cases q
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    linear_combination (-e0) * hs1 + e1 * hs2 - h0 +
      (s * ((c a).ofLp 0 - (c i).ofLp 0) + t * ((c b).ofLp 0 - (c i).ofLp 0)) * he
  · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    linear_combination (-e1) * hs1 - e0 * hs2 - h1 +
      (s * ((c a).ofLp 1 - (c i).ofLp 1) + t * ((c b).ofLp 1 - (c i).ofLp 1)) * he

end MobilityMatters.Survey.MutualVisibility.FatFsync.Swept
