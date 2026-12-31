module

public import MobilityMatters.Survey.Gathering.FcomSsyncTeraiAlg2

@[expose] public section

/-!
# gathering/fcom_ssync: a frame-invariant lightless rule with a potential (subtask of hub task 712)

The rule of the lightless phase before [Terai2023Gathering] Algorithm 2 (§4 p.13-14, Lemma 8:
chirality makes the election possible in SSYNC; any correct lightless rule is acceptable).
The parent task (712) proves from this file that every fair SSYNC run with rigid moves and
chirality frames reaches a form of Algorithm 2.

* `e` is the rule on local data (own local position, set of local positions);
* `D S x` is its global destination for a robot at `x ∈ S`, the same for every chirality frame
  (frame-invariance: `e` is equivariant under orientation-preserving similarities);
* progress: on a non-form `S`, some location `x` is left by every robot there and entered by none;
* potential: one SSYNC round (robots at the locations `B` move, those at `A` stay) that changes
  the set of locations strictly decreases the natural number `Φ`.

## The rule used here (not ElectOneLDS; the brief allows any correct lightless rule)

Let `c` be the centroid of the *set* of locations `S` (`cen`).
* If every location other than `c` is at the same distance from `c` (`IsCF`): every robot
  moves to `c` (this covers regular polygons, where a new point is unavoidable).
* Otherwise the robots at the locations nearest to `c` (other than `c`, `IsInner`) move to a
  location farthest from `c` (`outer`), chosen in the robot's canonical frame (origin `c`,
  unit point its own location; `nu`/`mu`), which makes the choice equivariant under
  orientation-preserving similarities without any group-orbit machinery; others stay.
* Potential (`pot`): `0` on forms, else `3|S| + 0` (IsCF, `c ∈ S`), `+ 4` (IsCF, `c ∉ S`),
  `+ 2` (otherwise). The two critical transitions (removing one location from an IsCF set
  with `c ∈ S`, or replacing one location of an IsCF set with `c ∉ S` by `c`) cannot produce
  an IsCF set without its centroid: lemma `key` (Cauchy-Schwarz, needs `|S| ≥ 3` resp. `4`).

| source | Lean | status |
|---|---|---|
| [Terai2023Gathering] §4 p.13-14 (lightless election phase, any correct rule) | `exists_rule_potential` | PROVED |
| frame invariance under chirality frames | `D_loc` | PROVED |
| progress location | `progress` | PROVED |
| strictly decreasing potential | `pot_dec` | PROVED |
-/

namespace MobilityMatters.Survey.Gathering.FcomSsyncTeraiElectRule

open MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.FcomSsyncTeraiAlg2

/-- Squared distance. -/
def sqd (y z : P) : ℝ := (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2

/-- Scalar product of `x - c` and `y - c`. -/
def dotp (c x y : P) : ℝ := (x 0 - c 0) * (y 0 - c 0) + (x 1 - c 1) * (y 1 - c 1)

/-- Cross product of `x - c` and `y - c`. -/
def crp (c x y : P) : ℝ := (x 0 - c 0) * (y 1 - c 1) - (x 1 - c 1) * (y 0 - c 0)

/-- The centroid of the set of locations. -/
noncomputable def cen (S : Finset P) : P :=
  WithLp.toLp 2 ![(∑ y ∈ S, y 0) / S.card, (∑ y ∈ S, y 1) / S.card]

/-- All locations other than the centroid are equidistant from it. -/
def IsCF (S : Finset P) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, y ≠ cen S → z ≠ cen S → sqd y (cen S) = sqd z (cen S)

/-- `x` is a location closest to the centroid among those different from it. -/
def IsInner (S : Finset P) (x : P) : Prop :=
  x ≠ cen S ∧ ∀ y ∈ S, y ≠ cen S → sqd x (cen S) ≤ sqd y (cen S)

open Classical in
/-- The locations farthest from the centroid. -/
noncomputable def outer (S : Finset P) : Finset P :=
  S.filter (fun y => ∀ z ∈ S, sqd z (cen S) ≤ sqd y (cen S))

/-- Coordinates of `y` in the canonical frame with origin `c` and unit point `x`. -/
noncomputable def nu (c x y : P) : P :=
  WithLp.toLp 2 ![dotp c x y / sqd x c, crp c x y / sqd x c]

/-- The point with coordinates `v` in the canonical frame with origin `c`, unit point `x`. -/
def mu (c x v : P) : P :=
  WithLp.toLp 2 ![c 0 + v 0 * (x 0 - c 0) - v 1 * (x 1 - c 1),
    c 1 + v 0 * (x 1 - c 1) + v 1 * (x 0 - c 0)]

open Classical in
/-- The chosen farthest location for the inner location `x` (chosen in `x`'s canonical frame). -/
noncomputable def target (S : Finset P) (x : P) : P :=
  mu (cen S) x (Classical.epsilon (fun v => v ∈ (outer S).image (nu (cen S) x)))

open Classical in
/-- **The rule** (global form). -/
noncomputable def rule (S : Finset P) (x : P) : P :=
  if IsCF S then cen S else if IsInner S x then target S x else x

open Classical in
/-- **The potential.** -/
noncomputable def pot (S : Finset P) : ℕ :=
  if Form S then 0 else 3 * S.card + (if IsCF S then (if cen S ∈ S then 0 else 4) else 2)

/-! ### Coordinates -/

lemma ext2 {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> simpa

lemma cen_apply (S : Finset P) (i : Fin 2) : (cen S) i = (∑ y ∈ S, y i) / S.card := by
  fin_cases i <;> simp [cen]

lemma nu0 (c x y : P) : (nu c x y) 0 = dotp c x y / sqd x c := by simp [nu]
lemma nu1 (c x y : P) : (nu c x y) 1 = crp c x y / sqd x c := by simp [nu]
lemma mu0 (c x v : P) : (mu c x v) 0 = c 0 + v 0 * (x 0 - c 0) - v 1 * (x 1 - c 1) := by
  simp [mu]
lemma mu1 (c x v : P) : (mu c x v) 1 = c 1 + v 0 * (x 1 - c 1) + v 1 * (x 0 - c 0) := by
  simp [mu]

lemma sqd_eq_zero {x c : P} (h : sqd x c = 0) : x = c := by
  unfold sqd at h
  have a : (x 0 - c 0) ^ 2 = 0 := by linarith [sq_nonneg (x 0 - c 0), sq_nonneg (x 1 - c 1)]
  have b : (x 1 - c 1) ^ 2 = 0 := by linarith [sq_nonneg (x 0 - c 0), sq_nonneg (x 1 - c 1)]
  exact ext2 (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 a))
    (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 b))

lemma sqd_pos {x c : P} (h : x ≠ c) : 0 < sqd x c :=
  lt_of_le_of_ne (by unfold sqd; positivity) (fun e => h (sqd_eq_zero e.symm))

lemma mu_nu (c x y : P) (h : x ≠ c) : mu c x (nu c x y) = y := by
  have hN : sqd x c ≠ 0 := (sqd_pos h).ne'
  apply ext2
  · rw [mu0, nu0, nu1]; field_simp; unfold dotp crp sqd; ring
  · rw [mu1, nu0, nu1]; field_simp; unfold dotp crp sqd; ring

/-! ### Frames with chirality -/

lemma rot (F : Frame) (h : F.R.det = 1) :
    F.R 0 1 = - F.R 1 0 ∧ F.R 1 1 = F.R 0 0 ∧ F.R 0 0 ^ 2 + F.R 1 0 ^ 2 = 1 := by
  have o := F.orthogonal
  have e00 := congrArg (· 0 0) o; have e01 := congrArg (· 0 1) o; have e11 := congrArg (· 1 1) o
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  rw [Matrix.det_fin_two] at h
  have k1 : F.R 1 1 - F.R 0 0 = 0 := by
    nlinarith [sq_nonneg (F.R 1 1 - F.R 0 0), sq_nonneg (F.R 0 1 + F.R 1 0)]
  have k2 : F.R 0 1 + F.R 1 0 = 0 := by
    nlinarith [sq_nonneg (F.R 1 1 - F.R 0 0), sq_nonneg (F.R 0 1 + F.R 1 0)]
  refine ⟨by linarith, by linarith, by nlinarith⟩

lemma locI (F : Frame) (y : P) (i : Fin 2) : (F.toLocal y) i =
    F.scale * (F.R i 0 * (y 0 - F.origin 0) + F.R i 1 * (y 1 - F.origin 1)) := by
  fin_cases i <;> simp [Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma loc_inj (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

lemma sqd_loc (F : Frame) (hd : F.R.det = 1) (y z : P) :
    sqd (F.toLocal y) (F.toLocal z) = F.scale ^ 2 * sqd y z := by
  obtain ⟨h1, h2, h3⟩ := rot F hd
  simp only [sqd, locI, h1, h2]
  linear_combination (F.scale ^ 2 * ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2)) * h3

lemma dotp_loc (F : Frame) (hd : F.R.det = 1) (c x y : P) :
    dotp (F.toLocal c) (F.toLocal x) (F.toLocal y) = F.scale ^ 2 * dotp c x y := by
  obtain ⟨h1, h2, h3⟩ := rot F hd
  simp only [dotp, locI, h1, h2]
  linear_combination (F.scale ^ 2 * ((x 0 - c 0) * (y 0 - c 0) + (x 1 - c 1) * (y 1 - c 1))) * h3

lemma crp_loc (F : Frame) (hd : F.R.det = 1) (c x y : P) :
    crp (F.toLocal c) (F.toLocal x) (F.toLocal y) = F.scale ^ 2 * crp c x y := by
  obtain ⟨h1, h2, h3⟩ := rot F hd
  simp only [crp, locI, h1, h2]
  linear_combination (F.scale ^ 2 * ((x 0 - c 0) * (y 1 - c 1) - (x 1 - c 1) * (y 0 - c 0))) * h3

lemma nu_loc (F : Frame) (hd : F.R.det = 1) (c x y : P) :
    nu (F.toLocal c) (F.toLocal x) (F.toLocal y) = nu c x y := by
  have hs : F.scale ^ 2 ≠ 0 := pow_ne_zero 2 F.scale_pos.ne'
  apply ext2
  · rw [nu0, nu0, dotp_loc F hd, sqd_loc F hd]; exact mul_div_mul_left _ _ hs
  · rw [nu1, nu1, crp_loc F hd, sqd_loc F hd]; exact mul_div_mul_left _ _ hs

lemma mu_loc (F : Frame) (hd : F.R.det = 1) (c x v : P) :
    mu (F.toLocal c) (F.toLocal x) v = F.toLocal (mu c x v) := by
  obtain ⟨h1, h2, _⟩ := rot F hd
  apply ext2
  · simp only [mu0, mu1, locI, h1, h2]; ring
  · simp only [mu0, mu1, locI, h1, h2]; ring

lemma lin_sum (S : Finset P) (a b k : ℝ) :
    ∑ y ∈ S, (a * y 0 + b * y 1 + k) = a * ∑ y ∈ S, y 0 + b * ∑ y ∈ S, y 1 + S.card * k := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]

lemma cen_loc (F : Frame) (S : Finset P) (hS : S.Nonempty) :
    cen (S.image F.toLocal) = F.toLocal (cen S) := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  ext i
  have e : ∑ y ∈ S, (F.toLocal y) i = ∑ y ∈ S, (F.scale * F.R i 0 * y 0 + F.scale * F.R i 1 * y 1
      + (-(F.scale * (F.R i 0 * F.origin 0 + F.R i 1 * F.origin 1)))) :=
    Finset.sum_congr rfl (fun y _ => by rw [locI]; ring)
  rw [cen_apply, Finset.sum_image (by intro a _ b _ h; exact loc_inj F h),
    Finset.card_image_of_injective _ (loc_inj F), e, lin_sum, locI, cen_apply, cen_apply]
  field_simp
  ring

/-! ### Invariance of the rule -/

lemma isCF_loc (F : Frame) (hd : F.R.det = 1) (S : Finset P) (hS : S.Nonempty) : IsCF (S.image F.toLocal) ↔ IsCF S := by
  have hs : F.scale ^ 2 ≠ 0 := pow_ne_zero 2 F.scale_pos.ne'
  unfold IsCF; rw [cen_loc F S hS]
  constructor
  · intro h y hy z hz hyc hzc
    have := h _ (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hz)
      ((loc_inj F).ne hyc) ((loc_inj F).ne hzc)
    rw [sqd_loc F hd, sqd_loc F hd] at this
    exact mul_left_cancel₀ hs this
  · intro h y' hy' z' hz' hyc hzc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    rw [sqd_loc F hd, sqd_loc F hd,
      h y hy z hz (fun e => hyc (by rw [e])) (fun e => hzc (by rw [e]))]

lemma inner_loc (F : Frame) (hd : F.R.det = 1) (S : Finset P) (hS : S.Nonempty) (x : P) : IsInner (S.image F.toLocal) (F.toLocal x) ↔ IsInner S x := by
  unfold IsInner; rw [cen_loc F S hS]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => h1 (by rw [e]), fun y hy hyc => ?_⟩
    have := h2 _ (Finset.mem_image_of_mem _ hy) ((loc_inj F).ne hyc)
    rw [sqd_loc F hd, sqd_loc F hd] at this
    exact le_of_mul_le_mul_left this (pow_pos F.scale_pos 2)
  · rintro ⟨h1, h2⟩
    refine ⟨(loc_inj F).ne h1, fun y' hy' hyc => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    rw [sqd_loc F hd, sqd_loc F hd]
    exact mul_le_mul_of_nonneg_left (h2 y hy (fun e => hyc (by rw [e]))) (sq_nonneg _)

lemma outer_loc (F : Frame) (hd : F.R.det = 1) (S : Finset P) (hS : S.Nonempty) : outer (S.image F.toLocal) = (outer S).image F.toLocal := by
  ext z
  constructor
  · intro hz
    rw [outer, Finset.mem_filter] at hz
    obtain ⟨⟨y, hy, rfl⟩, h⟩ := And.intro (Finset.mem_image.1 hz.1) hz.2
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hy, fun w hw => ?_⟩)
    have := h _ (Finset.mem_image_of_mem _ hw)
    rw [cen_loc F S hS, sqd_loc F hd, sqd_loc F hd] at this
    exact le_of_mul_le_mul_left this (pow_pos F.scale_pos 2)
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rw [outer, Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_image_of_mem _ hy.1, fun w' hw' => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    rw [cen_loc F S hS, sqd_loc F hd, sqd_loc F hd]
    exact mul_le_mul_of_nonneg_left (hy.2 w hw) (sq_nonneg _)

lemma target_loc (F : Frame) (hd : F.R.det = 1) (S : Finset P) (hS : S.Nonempty) (x : P) : target (S.image F.toLocal) (F.toLocal x) = F.toLocal (target S x) := by
  unfold target
  rw [cen_loc F S hS, outer_loc F hd S hS, Finset.image_image]
  have hfun : nu (F.toLocal (cen S)) (F.toLocal x) ∘ F.toLocal = nu (cen S) x :=
    funext fun y => nu_loc F hd _ _ _
  rw [hfun, mu_loc F hd]


lemma D_loc (F : Frame) (hd : F.R.det = 1) (S : Finset P) (x : P) (hx : x ∈ S) :
    rule (S.image F.toLocal) (F.toLocal x) = F.toLocal (rule S x) := by
  have hS : S.Nonempty := ⟨x, hx⟩
  by_cases h1 : IsCF S
  · unfold rule
    rw [if_pos h1, if_pos ((isCF_loc F hd S hS).2 h1), cen_loc F S hS]
  · by_cases h2 : IsInner S x
    · unfold rule
      rw [if_neg h1, if_neg (mt (isCF_loc F hd S hS).1 h1), if_pos h2,
        if_pos ((inner_loc F hd S hS x).2 h2), target_loc F hd S hS]
    · unfold rule
      rw [if_neg h1, if_neg (mt (isCF_loc F hd S hS).1 h1), if_neg h2,
        if_neg (mt (inner_loc F hd S hS x).1 h2)]

/-! ### Progress -/

lemma outer_nonempty {S : Finset P} (hS : S.Nonempty) : (outer S).Nonempty := by
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image (fun y => sqd y (cen S)) hS
  exact ⟨y, Finset.mem_filter.2 ⟨hy, hmax⟩⟩

lemma target_mem {S : Finset P} {x : P} (hx : IsInner S x) (hS : S.Nonempty) :
    target S x ∈ outer S := by
  classical
  unfold target
  have hne : ∃ v, v ∈ (outer S).image (nu (cen S) x) := (outer_nonempty hS).image _
  have := Classical.epsilon_spec hne
  obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1 this
  rw [← hyv, mu_nu _ _ _ hx.1]
  exact hy

lemma card3 {S : Finset P} (hS : ¬ Form S) : 3 ≤ S.card := by
  unfold Form at hS; push_neg at hS; omega

theorem progress (S : Finset P) (hS : ¬ Form S) :
    ∃ x ∈ S, rule S x ≠ x ∧ ∀ y ∈ S, rule S y = x → y = x := by
  have hn := card3 hS
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  by_cases hcf : IsCF S
  · have hD : ∀ y, rule S y = cen S := fun y => by unfold rule; rw [if_pos hcf]
    have : 0 < (S.erase (cen S)).card := by
      have := Finset.pred_card_le_card_erase (s := S) (a := cen S); omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 this
    rw [Finset.mem_erase] at hx
    refine ⟨x, hx.2, by rw [hD]; exact Ne.symm hx.1, fun y _ h => ?_⟩
    rw [hD] at h; exact (hx.1 h.symm).elim
  · have hcf' := hcf
    unfold IsCF at hcf'; push_neg at hcf'
    obtain ⟨y0, hy0, z0, hz0, hy0c, hz0c, hne⟩ := hcf'
    obtain ⟨x, hxT, hmin⟩ := (S.filter (· ≠ cen S)).exists_min_image (fun y => sqd y (cen S))
      ⟨y0, Finset.mem_filter.2 ⟨hy0, hy0c⟩⟩
    rw [Finset.mem_filter] at hxT
    have hin : IsInner S x := ⟨hxT.2, fun y hy hyc => hmin y (Finset.mem_filter.2 ⟨hy, hyc⟩)⟩
    have hnot : x ∉ outer S := by
      intro ho
      have hmax := (Finset.mem_filter.1 ho).2
      apply hne
      have a := hmax y0 hy0
      have b := hmin y0 (Finset.mem_filter.2 ⟨hy0, hy0c⟩)
      have a' := hmax z0 hz0
      have b' := hmin z0 (Finset.mem_filter.2 ⟨hz0, hz0c⟩)
      linarith
    have hDin : ∀ y, IsInner S y → rule S y = target S y := fun y h => by
      unfold rule; rw [if_neg hcf, if_pos h]
    refine ⟨x, hxT.1, ?_, ?_⟩
    · rw [hDin x hin]; intro h; exact hnot (h ▸ target_mem hin hSne)
    · intro y _ h
      by_cases hiy : IsInner S y
      · rw [hDin y hiy] at h; exact absurd (h ▸ target_mem hiy hSne) hnot
      · unfold rule at h; rw [if_neg hcf, if_neg hiy] at h; exact h

/-! ### Potential -/

lemma key (c g y v : P) (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 3)
    (hg : ∀ i, g i = c i - t * (v i - c i)) (hy : sqd y c = sqd v c) (hv : 0 < sqd v c)
    (h : sqd c g = sqd y g) : False := by
  unfold sqd at hy hv h
  rw [hg 0, hg 1] at h
  set V0 := v 0 - c 0
  set V1 := v 1 - c 1
  have hY0 : y 0 - (c 0 - t * V0) = (y 0 - c 0) + t * V0 := by ring
  have hY1 : y 1 - (c 1 - t * V1) = (y 1 - c 1) + t * V1 := by ring
  rw [hY0, hY1] at h
  set Y0 := y 0 - c 0
  set Y1 := y 1 - c 1
  set q := V0 ^ 2 + V1 ^ 2
  have hq : q + 2 * t * (Y0 * V0 + Y1 * V1) = 0 := by
    have : (c 0 - (c 0 - t * V0)) = t * V0 := by ring
    have h' : (c 1 - (c 1 - t * V1)) = t * V1 := by ring
    rw [this, h'] at h
    nlinarith
  have hL : (Y0 * V0 + Y1 * V1) ^ 2 ≤ q * q := by
    nlinarith [sq_nonneg (Y0 * V1 - Y1 * V0)]
  have h4 : q * q ≤ 4 * t ^ 2 * (q * q) := by
    have : q = -(2 * t * (Y0 * V0 + Y1 * V1)) := by linarith
    nlinarith
  have hqq : 0 < q * q := by positivity
  have ht2 : 4 * t ^ 2 ≤ 4 / 9 := by nlinarith
  have := mul_le_mul_of_nonneg_right ht2 hqq.le
  linarith

lemma cen_insert (S : Finset P) (hc : cen S ∉ S) (hS : S.Nonempty) :
    cen (insert (cen S) S) = cen S := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  ext i
  rw [cen_apply, Finset.sum_insert hc, Finset.card_insert_of_notMem hc, cen_apply]
  push_cast
  field_simp
  ring

lemma cen_erase (S : Finset P) (v : P) (hv : v ∈ S) (hn : 2 ≤ S.card) (i : Fin 2) :
    (cen (S.erase v)) i = (cen S) i - 1 / ((S.card : ℝ) - 1) * (v i - (cen S) i) := by
  have hn0 : (S.card : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ S.card := by exact_mod_cast hn
                                    linarith
  have hn1 : (S.card : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ S.card := by exact_mod_cast hn
                                        linarith
  have hs := Finset.add_sum_erase S (fun y => y i) hv
  rw [cen_apply, cen_apply, Finset.card_erase_of_mem hv, Nat.cast_sub (by omega)]
  push_cast
  rw [show ∑ y ∈ S.erase v, y i = ∑ y ∈ S, y i - v i by simp only at hs; linarith]
  field_simp
  ring

lemma cen_insert_erase (S : Finset P) (v : P) (hv : v ∈ S) (hc : cen S ∉ S) (i : Fin 2) :
    (cen (insert (cen S) (S.erase v))) i = (cen S) i - 1 / (S.card : ℝ) * (v i - (cen S) i) := by
  have hn : 1 ≤ S.card := Finset.card_pos.2 ⟨v, hv⟩
  have hn0 : (S.card : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ S.card := by exact_mod_cast hn
                                    linarith
  have hc' : cen S ∉ S.erase v := fun h => hc (Finset.mem_of_mem_erase h)
  have hs := Finset.add_sum_erase S (fun y => y i) hv
  rw [cen_apply, Finset.sum_insert hc', Finset.card_insert_of_notMem hc',
    Finset.card_erase_of_mem hv, Nat.sub_add_cancel hn,
    show ∑ y ∈ S.erase v, y i = ∑ y ∈ S, y i - v i by simp only at hs; linarith, cen_apply]
  field_simp
  ring

open Classical in
lemma pot_of {T : Finset P} (h : ¬ Form T) :
    pot T = 3 * T.card + (if IsCF T then (if cen T ∈ T then 0 else 4) else 2) := by
  unfold pot; rw [if_neg h]

lemma pot_le (T : Finset P) : pot T ≤ 3 * T.card + 4 := by
  unfold pot; split_ifs <;> omega

lemma pot_le2 (T : Finset P) (h : ¬ (IsCF T ∧ cen T ∉ T)) : pot T ≤ 3 * T.card + 2 := by
  unfold pot; split_ifs <;> first | omega | (exfalso; tauto)

lemma pot_le0 (T : Finset P) (h1 : IsCF T) (h2 : cen T ∈ T) : pot T ≤ 3 * T.card := by
  unfold pot; split_ifs <;> first | omega | (exfalso; tauto)

theorem pot_dec (S A B : Finset P) (hS : ¬ Form S) (hAB : A ∪ B = S)
    (hne : A ∪ B.image (rule S) ≠ S) : pot (A ∪ B.image (rule S)) < pot S := by
  set S' := A ∪ B.image (rule S) with hS'
  have hn := card3 hS
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hA : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hB : B ⊆ S := hAB ▸ Finset.subset_union_right
  have hpS := pot_of hS
  by_cases hF' : Form S'
  · have : pot S' = 0 := by unfold pot; rw [if_pos hF']
    rw [this, hpS]; omega
  have hn' := card3 hF'
  by_cases hcf : IsCF S
  · have hDc : ∀ y ∈ S, rule S y = cen S := fun y _ => by unfold rule; rw [if_pos hcf]
    have hBne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl
      apply hne; rw [hS', Finset.image_empty, Finset.union_empty]; simpa using hAB
    have hmem : ∀ z, z ∈ S' ↔ z ∈ A ∨ z = cen S := by
      intro z; rw [hS', Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (h | ⟨y, hy, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (hDc y (hB hy))
      · rintro (h | rfl)
        · exact Or.inl h
        · obtain ⟨y, hy⟩ := hBne; exact Or.inr ⟨y, hy, hDc y (hB hy)⟩
    have hcS' : cen S ∈ S' := (hmem _).2 (Or.inr rfl)
    by_cases hc : cen S ∈ S
    · rw [hpS, if_pos hcf, if_pos hc]
      have hsub : S' ⊆ S := fun z hz => by
        rcases (hmem z).1 hz with h | rfl
        · exact hA h
        · exact hc
      have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
      have hlt := Finset.card_lt_card hss
      by_cases hc2 : S'.card + 2 ≤ S.card
      · have := pot_le S'; omega
      have hbad : ¬ (IsCF S' ∧ cen S' ∉ S') := by
        rintro ⟨h1, h2⟩
        obtain ⟨v, hv, hv'⟩ := Finset.exists_of_ssubset hss
        have hSe : S' = S.erase v := Finset.eq_of_subset_of_card_le
          (fun z hz => Finset.mem_erase.2 ⟨fun e => hv' (e ▸ hz), hsub hz⟩)
          (by rw [Finset.card_erase_of_mem hv]; omega)
        have hvc : v ≠ cen S := fun e => hv' (e ▸ hcS')
        have : 0 < (S'.erase (cen S)).card := by
          rw [Finset.card_erase_of_mem hcS']; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.1 this
        rw [Finset.mem_erase] at hy
        have e1 : sqd y (cen S) = sqd v (cen S) := hcf y (hsub hy.2) v hv hy.1 hvc
        have e2 : sqd (cen S) (cen S') = sqd y (cen S') :=
          h1 _ hcS' _ hy.2 (fun e => h2 (e ▸ hcS')) (fun e => h2 (e ▸ hy.2))
        have h4 : (4 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 4 ≤ S.card)
        have hg : ∀ i, (cen S') i = (cen S) i - 1 / ((S.card : ℝ) - 1) * (v i - (cen S) i) := by
          intro i; rw [hSe]; exact cen_erase S v hv (by omega) i
        refine key (cen S) (cen S') y v _ ?_ ?_ hg e1 (sqd_pos hvc) e2
        · apply div_pos one_pos; linarith
        · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have := pot_le2 S' hbad; omega
    · rw [hpS, if_pos hcf, if_neg hc]
      by_cases hall : S ⊆ S'
      · have hSeq : S' = insert (cen S) S := by
          apply Finset.Subset.antisymm
          · intro z hz
            rcases (hmem z).1 hz with h | rfl
            · exact Finset.mem_insert_of_mem (hA h)
            · exact Finset.mem_insert_self _ _
          · exact Finset.insert_subset hcS' hall
        have hcen : cen S' = cen S := by rw [hSeq]; exact cen_insert S hc hSne
        have h1 : IsCF S' := by
          intro y hy z hz hyc hzc
          rw [hcen] at hyc hzc ⊢
          rw [hSeq, Finset.mem_insert] at hy hz
          rcases hy with hy | hy
          · exact (hyc hy).elim
          rcases hz with hz | hz
          · exact (hzc hz).elim
          exact hcf y hy z hz hyc hzc
        have := pot_le0 S' h1 (by rw [hcen]; exact hcS')
        have hcard : S'.card = S.card + 1 := by rw [hSeq, Finset.card_insert_of_notMem hc]
        omega
      · obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 hall
        have hc' : cen S ∉ S.erase v := fun h => hc (Finset.mem_of_mem_erase h)
        have hsub : S' ⊆ insert (cen S) (S.erase v) := fun z hz => by
          rcases (hmem z).1 hz with h | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨fun e => hv' (e ▸ hz), hA h⟩)
          · exact Finset.mem_insert_self _ _
        have hcI : (insert (cen S) (S.erase v)).card = S.card := by
          rw [Finset.card_insert_of_notMem hc', Finset.card_erase_of_mem hv]; omega
        have hle := Finset.card_le_card hsub
        by_cases hlt : S'.card < S.card
        · have := pot_le S'; omega
        have hbad : ¬ (IsCF S' ∧ cen S' ∉ S') := by
          rintro ⟨h1, h2⟩
          have hSe : S' = insert (cen S) (S.erase v) :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          have : 0 < (S.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
          obtain ⟨y, hy⟩ := Finset.card_pos.1 this
          have hyS' : y ∈ S' := by rw [hSe]; exact Finset.mem_insert_of_mem hy
          have hyS := Finset.mem_of_mem_erase hy
          have hyc : y ≠ cen S := fun e => hc (e ▸ hyS)
          have hvc : v ≠ cen S := fun e => hc (e ▸ hv)
          have e1 : sqd y (cen S) = sqd v (cen S) := hcf y hyS v hv hyc hvc
          have e2 : sqd (cen S) (cen S') = sqd y (cen S') :=
            h1 _ hcS' _ hyS' (fun e => h2 (e ▸ hcS')) (fun e => h2 (e ▸ hyS'))
          have h3 : (3 : ℝ) ≤ S.card := by exact_mod_cast hn
          have hg : ∀ i, (cen S') i = (cen S) i - 1 / (S.card : ℝ) * (v i - (cen S) i) := by
            intro i; rw [hSe]; exact cen_insert_erase S v hv hc i
          refine key (cen S) (cen S') y v _ ?_ ?_ hg e1 (sqd_pos hvc) e2
          · apply div_pos one_pos; linarith
          · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have := pot_le2 S' hbad; omega
  · rw [hpS, if_neg hcf]
    have hDS : ∀ y ∈ S, rule S y ∈ S := fun y hy => by
      unfold rule; rw [if_neg hcf]
      split_ifs with hin
      · exact Finset.mem_of_mem_filter _ (target_mem hin hSne)
      · exact hy
    have hsub : S' ⊆ S := fun z hz => by
      rw [hS', Finset.mem_union, Finset.mem_image] at hz
      rcases hz with h | ⟨y, hy, rfl⟩
      · exact hA h
      · exact hDS y (hB hy)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
    have := pot_le S'; omega

/-- **A frame-invariant lightless rule with a strictly decreasing potential.** -/
theorem exists_rule_potential : ∃ (e : P → Finset P → P) (D : Finset P → P → P)
    (Φ : Finset P → ℕ),
    (∀ F : Frame, F.R.det = 1 → ∀ (S : Finset P) (x : P), x ∈ S →
      F.toGlobal (e (F.toLocal x) (S.image F.toLocal)) = D S x) ∧
    (∀ S : Finset P, ¬ Form S → ∃ x ∈ S, D S x ≠ x ∧ ∀ y ∈ S, D S y = x → y = x) ∧
    (∀ S A B : Finset P, ¬ Form S → A ∪ B = S → A ∪ B.image (D S) ≠ S →
      Φ (A ∪ B.image (D S)) < Φ S) := by
  refine ⟨fun o T => rule T o, rule, pot, ?_, progress, pot_dec⟩
  intro F hF S x hx
  show F.toGlobal (rule (S.image F.toLocal) (F.toLocal x)) = rule S x
  rw [D_loc F hF S x hx, F.toGlobal_toLocal]

end MobilityMatters.Survey.Gathering.FcomSsyncTeraiElectRule
