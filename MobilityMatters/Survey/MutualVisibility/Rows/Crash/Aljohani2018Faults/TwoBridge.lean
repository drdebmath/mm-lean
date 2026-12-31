module

public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.ProgramTwo

@[expose] public section

/-!
# Mutual visibility, variant `crash`: an engine run of the repaired program is a run of its rule

Hub task #6938, obligation O1 of the design #6921 (`ProgramTwo.BridgeStmt`).  The program is
`alProgramTwo`, **our own repair** of [Aljohani2018Faults] (Algorithms 1 to 3, pp. 37, 40, 43), not
the printed algorithm, and no survey row is booked here.

In the model the robots have a common compass: a frame moves the origin and changes the unit, so a
local point `x` is the global point `s x + o` with `s > 0` (`brT s o`).  The rule `ruleTwo` commutes
with these maps (`br_rule`).  The one difficulty is that `argminOn` picks *some* minimiser, and a pick
among several could depend on the frame.  At a strict corner every minimiser that the rule uses is
unique:

* the hull neighbours `ccwNb`, `cwNb`: two candidates lie on one ray from the corner (`br_ray`);
* the aim `turnAim`: all candidates lie on one ray from the corner;
* the `Off` robot of `clsDest`: two robots of the corner line segment at the same distance from its end
  `z` would lie on both sides of the hull edge through `z` (`br_cls_unique`);
* the least height `offHt` is a value, so the pick does not matter (`br_offHt`).

| source | Lean name | status |
|---|---|---|
| compass frames: common axes, own origin and unit (model `crash`; [Aljohani2018Faults], Alg. 1 to 3 use a common orientation) | `br_toGlobal` | PROVED |
| own rule (repair of Alg. 1 to 3, pp. 37, 40, 43): it commutes with the frames | `br_rule` | PROVED, no hypothesis on the view |
| one active robot of the engine follows `act` | `br_engine` | PROVED, for a frame with rotation part `1` |
| #6921, O1 `BridgeStmt` | `bridge_stmt` | PROVED, no added hypothesis |
| [Aljohani2018Faults], Theorem 1.1 | none | NOT STATED here (rests on O2 to O7 of #6921) |

The hypotheses inside `BridgeStmt`: distinct start points, an admitted run (SSYNC, compass frames,
crash faults), and a crash witness with at most one crashed robot.
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Schedule
  MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Program

/-! ## The change of frame -/

/-- The map `x ↦ s x + o` from the local points of a compass frame to the global ones. -/
noncomputable def brT (s : ℝ) (o : P) : P →ᵃ[ℝ] P where
  toFun x := s • x + o
  linear := s • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_add]
    abel

theorem brT_apply (s : ℝ) (o x : P) : brT s o x = s • x + o := rfl

theorem brT_sub (s : ℝ) (o x y : P) : brT s o x - brT s o y = s • (x - y) := by
  simp only [brT_apply]; module

theorem brT_lerp (s : ℝ) (o p q : P) (t : ℝ) :
    brT s o (p + t • (q - p)) = brT s o p + t • (brT s o q - brT s o p) := by
  simp only [brT_apply]; module

theorem brT_injective {s : ℝ} (hs : 0 < s) (o : P) : Function.Injective (brT s o) := by
  intro x y h
  have h1 := brT_sub s o x y
  rw [h, sub_self] at h1
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1.symm).resolve_left hs.ne')

theorem brT_dist {s : ℝ} (hs : 0 < s) (o x y : P) :
    dist (brT s o x) (brT s o y) = s * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, brT_sub, norm_smul, Real.norm_of_nonneg hs.le]

theorem br_crs_smul (s : ℝ) (u v : P) : crs (s • u) (s • v) = s ^ 2 * crs u v := by
  simp only [crs, PiLp.smul_apply, smul_eq_mul]; ring

theorem brT_crs (s : ℝ) (o x y z w : P) :
    crs (brT s o x - brT s o y) (brT s o z - brT s o w) = s ^ 2 * crs (x - y) (z - w) := by
  rw [brT_sub, brT_sub, br_crs_smul]

theorem brT_openSegment {s : ℝ} (hs : 0 < s) (o x p q : P) :
    brT s o x ∈ openSegment ℝ (brT s o p) (brT s o q) ↔ x ∈ openSegment ℝ p q := by
  rw [← image_openSegment ℝ (brT s o) p q, (brT_injective hs o).mem_set_image]

theorem brT_lexLt {s : ℝ} (hs : 0 < s) (o p q : P) :
    LexLt (brT s o p) (brT s o q) ↔ LexLt p q := by
  simp only [LexLt, brT_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    add_lt_add_iff_right, add_left_inj, mul_lt_mul_iff_right₀ hs, mul_right_inj' hs.ne']

/-! ## Sets of points and minimisers under a change of frame -/

/-- `t` is the image of `u` under `brT s o` (stated by membership, free of decidability). -/
def BrIm (s : ℝ) (o : P) (u t : Finset P) : Prop := ∀ y, y ∈ t ↔ ∃ x ∈ u, brT s o x = y

section Sets

variable {s : ℝ} {o : P} {u t : Finset P}

theorem BrIm.mem (h : BrIm s o u t) {x : P} (hx : x ∈ u) : brT s o x ∈ t := (h _).2 ⟨x, hx, rfl⟩

theorem BrIm.forall_iff (h : BrIm s o u t) {Q : P → Prop} :
    (∀ y ∈ t, Q y) ↔ ∀ x ∈ u, Q (brT s o x) := by
  constructor
  · exact fun hQ x hx => hQ _ (h.mem hx)
  · rintro hQ y hy
    obtain ⟨x, hx, rfl⟩ := (h y).1 hy
    exact hQ x hx

theorem BrIm.filter (h : BrIm s o u t) {A B : P → Prop} [DecidablePred A] [DecidablePred B]
    (hAB : ∀ x ∈ u, B (brT s o x) ↔ A x) : BrIm s o (u.filter A) (t.filter B) := by
  intro y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, hB⟩
    obtain ⟨x, hx, rfl⟩ := (h y).1 hy
    exact ⟨x, ⟨hx, (hAB x hx).1 hB⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hA⟩, rfl⟩
    exact ⟨h.mem hx, (hAB x hx).2 hA⟩

theorem BrIm.image (h : BrIm s o u t) {f g : P → P} [DecidableEq P]
    (hfg : ∀ x ∈ u, g (brT s o x) = brT s o (f x)) : BrIm s o (u.image f) (t.image g) := by
  intro y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (h z).1 hz
    exact ⟨f x, ⟨x, hx, rfl⟩, (hfg x hx).symm⟩
  · rintro ⟨-, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨brT s o x, h.mem hx, hfg x hx⟩

theorem BrIm.insert (h : BrIm s o u t) (c : P) [DecidableEq P] :
    BrIm s o (insert c u) (insert (brT s o c) t) := by
  intro y
  simp only [Finset.mem_insert]
  constructor
  · rintro (rfl | hy)
    · exact ⟨c, Or.inl rfl, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := (h y).1 hy
      exact ⟨x, Or.inr hx, rfl⟩
  · rintro ⟨x, rfl | hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (h.mem hx)

theorem BrIm.card (hs : 0 < s) (h : BrIm s o u t) : t.card = u.card := by
  classical
  have : t = u.image (brT s o) := by
    ext y
    rw [h y, Finset.mem_image]
  rw [this, Finset.card_image_of_injective _ (brT_injective hs o)]

theorem BrIm.hull (hs : 0 < s) (h : BrIm s o u t) (p : P) :
    brT s o p ∈ convexHull ℝ (t : Set P) ↔ p ∈ convexHull ℝ (u : Set P) := by
  have : (t : Set P) = brT s o '' (u : Set P) := by
    ext y
    simp only [Finset.mem_coe, Set.mem_image]
    exact h y
  rw [this, ← AffineMap.image_convexHull, (brT_injective hs o).mem_set_image]

end Sets

/-- What `argminOn` picks from a nonempty set. -/
theorem br_argmin_spec {α : Type} {u : Finset α} (hu : u.Nonempty) (f : α → ℝ) (d : α) :
    argminOn u f d ∈ u ∧ ∀ z ∈ u, f (argminOn u f d) ≤ f z := by
  unfold argminOn
  rw [dite_eq_left hu]
  exact Classical.choose_spec (Finset.exists_min_image u f hu)

/-- `argminOn` commutes with a change of frame when the minimiser is unique. -/
theorem br_argmin {s : ℝ} {o : P} {u t : Finset P} (h : BrIm s o u t) {f g : P → ℝ} {m : ℝ}
    (hm : 0 < m) (hg : ∀ x ∈ u, g (brT s o x) = m * f x)
    (hun : ∀ x ∈ u, ∀ y ∈ u, (∀ z ∈ u, f x ≤ f z) → (∀ z ∈ u, f y ≤ f z) → x = y) (d : P) :
    argminOn t g (brT s o d) = brT s o (argminOn u f d) := by
  by_cases hu : u.Nonempty
  · obtain ⟨hx, hmin⟩ := br_argmin_spec hu f d
    refine argminOn_eq (h.mem hx) ?_
    intro z' hz' hne
    obtain ⟨z, hz, rfl⟩ := (h z').1 hz'
    rw [hg _ hx, hg _ hz]
    refine mul_lt_mul_of_pos_left (lt_of_not_ge fun hle => hne ?_) hm
    rw [hun z hz _ hx (fun w hw => hle.trans (hmin w hw)) hmin]
  · have ht : ¬ t.Nonempty := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, -⟩ := (h y).1 hy
      exact hu ⟨x, hx⟩
    unfold argminOn
    rw [dite_eq_right hu, dite_eq_right ht]

/-! ## The geometry of a strict corner -/

theorem br_dist_sq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- A strict corner has a linear function that is positive towards all other points. -/
theorem br_sep {p : P} {pts : Finset P} (hp : p ∉ convexHull ℝ (pts : Set P)) :
    ∃ α β : ℝ, ∀ q ∈ pts, 0 < α * (q - p) 0 + β * (q - p) 1 := by
  obtain ⟨f, r, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (pts : Set P))
    (pts.finite_toSet.isClosed_convexHull ℝ) hp
  refine ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1), fun q hq => ?_⟩
  have hv : q - p = (q - p) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (q - p) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have hf : f (q - p) = f (EuclideanSpace.single 0 1) * (q - p) 0 +
      f (EuclideanSpace.single 1 1) * (q - p) 1 := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [← hf, map_sub]
  linarith [h2 q (subset_convexHull ℝ _ hq)]

/-- Two parallel vectors of the same length are equal or opposite. -/
theorem br_pm {u v : P} (h : crs u v = 0) (hn : u 0 ^ 2 + u 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2) :
    u = v ∨ u = -v := by
  unfold crs at h
  have h2 : (u 0 * v 0 + u 1 * v 1 - (u 0 ^ 2 + u 1 ^ 2)) *
      (u 0 * v 0 + u 1 * v 1 + (u 0 ^ 2 + u 1 ^ 2)) = 0 := by
    linear_combination (-(u 0 * v 1 - u 1 * v 0)) * h - (u 0 ^ 2 + u 1 ^ 2) * hn
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left
    have h4 : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 0 := by linear_combination -2 * h3 - hn
    have a0 : u 0 - v 0 = 0 := by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
    have a1 : u 1 - v 1 = 0 := by nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
    exact pt_ext (sub_eq_zero.1 a0) (sub_eq_zero.1 a1)
  · right
    have h4 : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 = 0 := by linear_combination 2 * h3 - hn
    have a0 : u 0 + v 0 = 0 := by nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]
    have a1 : u 1 + v 1 = 0 := by nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]
    refine pt_ext ?_ ?_
    · show u 0 = -(v 0); linarith
    · show u 1 = -(v 1); linarith

/-- Two points on one line through a strict corner, at the same distance from it, are equal. -/
theorem br_ray {p : P} {pts : Finset P} (hp : p ∉ convexHull ℝ (pts : Set P)) {x y : P}
    (hx : x ∈ pts) (hy : y ∈ pts) (hc : crs (x - p) (y - p) = 0) (hd : dist x p = dist y p) :
    x = y := by
  obtain ⟨α, β, hf⟩ := br_sep hp
  have hn : (x - p) 0 ^ 2 + (x - p) 1 ^ 2 = (y - p) 0 ^ 2 + (y - p) 1 ^ 2 := by
    have := congrArg (· ^ 2) hd
    simp only [br_dist_sq] at this
    exact this
  rcases br_pm hc hn with h | h
  · exact sub_left_injective h
  · have h1 := hf x hx
    have h2 := hf y hy
    rw [h] at h1
    have e0 : (-(y - p)) 0 = -((y - p) 0) := rfl
    have e1 : (-(y - p)) 1 = -((y - p) 1) := rfl
    rw [e0, e1] at h1
    linarith

/-- A strict corner has an extreme point on each side (`τ = 1`: counterclockwise, `τ = -1`:
clockwise). -/
theorem br_nb_exists {p : P} {pts : Finset P} (hp : p ∉ convexHull ℝ (pts : Set P))
    (hne : pts.Nonempty) (τ : ℝ) : ∃ q ∈ pts, ∀ z ∈ pts, 0 ≤ τ * crs (q - p) (z - p) := by
  obtain ⟨α, β, hf⟩ := br_sep hp
  obtain ⟨q, hq, hmin⟩ := pts.exists_min_image (fun z => τ * (α * (z - p) 1 - β * (z - p) 0) /
    (α * (z - p) 0 + β * (z - p) 1)) hne
  refine ⟨q, hq, fun z hz => ?_⟩
  have h1 := hmin z hz
  have fq := hf q hq
  have fz := hf z hz
  rw [div_le_div_iff₀ fq fz] at h1
  have hN : 0 < α ^ 2 + β ^ 2 := by
    rcases eq_or_ne α 0 with ha | ha
    · rcases eq_or_ne β 0 with hb | hb
      · rw [ha, hb] at fq
        simp at fq
      · positivity
    · positivity
  refine nonneg_of_mul_nonneg_left (b := α ^ 2 + β ^ 2) ?_ hN
  unfold crs
  nlinarith [h1]

theorem br_ccw_spec {p : P} {pts : Finset P} (hp : p ∉ convexHull ℝ (pts : Set P))
    (hne : pts.Nonempty) :
    ccwNb p pts ∈ pts ∧ ∀ z ∈ pts, 0 ≤ crs (ccwNb p pts - p) (z - p) := by
  classical
  obtain ⟨q, hq, h⟩ := br_nb_exists hp hne 1
  have h1 : (pts.filter fun q => ∀ z ∈ pts, 0 ≤ crs (q - p) (z - p)).Nonempty :=
    ⟨q, Finset.mem_filter.2 ⟨hq, fun z hz => by simpa using h z hz⟩⟩
  have h2 := (br_argmin_spec h1 (fun q => dist p q) p).1
  have h3 := Finset.mem_filter.1 h2
  unfold ccwNb
  convert h3

theorem br_cw_spec {p : P} {pts : Finset P} (hp : p ∉ convexHull ℝ (pts : Set P))
    (hne : pts.Nonempty) :
    cwNb p pts ∈ pts ∧ ∀ z ∈ pts, crs (cwNb p pts - p) (z - p) ≤ 0 := by
  classical
  obtain ⟨q, hq, h⟩ := br_nb_exists hp hne (-1)
  have h1 : (pts.filter fun q => ∀ z ∈ pts, crs (q - p) (z - p) ≤ 0).Nonempty :=
    ⟨q, Finset.mem_filter.2 ⟨hq, fun z hz => by linarith [h z hz]⟩⟩
  have h2 := (br_argmin_spec h1 (fun q => dist p q) p).1
  have h3 := Finset.mem_filter.1 h2
  unfold cwNb
  convert h3

theorem br_crs_swap (u v : P) : crs v u = -crs u v := by unfold crs; ring

section Rule

variable {s : ℝ} {o p : P} {pts pts' offs offs' : Finset P}

theorem br_ccwNb (hs : 0 < s) (h : BrIm s o pts pts') (hp : p ∉ convexHull ℝ (pts : Set P)) :
    ccwNb (brT s o p) pts' = brT s o (ccwNb p pts) := by
  unfold ccwNb
  refine br_argmin (h.filter fun x _ => ?_) hs (fun x _ => brT_dist hs o p x) ?_ p
  · rw [h.forall_iff]
    simp only [brT_crs, mul_nonneg_iff_of_pos_left (pow_pos hs 2)]
  · intro x hx y hy hx' hy'
    have h1 := Finset.mem_filter.1 hx
    have h2 := Finset.mem_filter.1 hy
    refine br_ray hp h1.1 h2.1 (le_antisymm ?_ (h1.2 y h2.1)) ?_
    · have := h2.2 x h1.1
      rw [br_crs_swap] at this
      linarith
    · rw [dist_comm x, dist_comm y]
      exact le_antisymm (hx' y hy) (hy' x hx)

theorem br_cwNb (hs : 0 < s) (h : BrIm s o pts pts') (hp : p ∉ convexHull ℝ (pts : Set P)) :
    cwNb (brT s o p) pts' = brT s o (cwNb p pts) := by
  unfold cwNb
  refine br_argmin (h.filter fun x _ => ?_) hs (fun x _ => brT_dist hs o p x) ?_ p
  · rw [h.forall_iff]
    have e : ∀ a : ℝ, s ^ 2 * a ≤ 0 ↔ a ≤ 0 := fun a =>
      ⟨fun h => nonpos_of_mul_nonpos_right h (pow_pos hs 2),
        fun h => mul_nonpos_of_nonneg_of_nonpos (pow_pos hs 2).le h⟩
    simp only [brT_crs, e]
  · intro x hx y hy hx' hy'
    have h1 := Finset.mem_filter.1 hx
    have h2 := Finset.mem_filter.1 hy
    refine br_ray hp h1.1 h2.1 (le_antisymm (h1.2 y h2.1) ?_) ?_
    · have := h2.2 x h1.1
      rw [br_crs_swap] at this
      linarith
    · rw [dist_comm x, dist_comm y]
      exact le_antisymm (hx' y hy) (hy' x hx)

/-! ## The moves of the rule under a change of frame -/

theorem br_lineDest (hs : 0 < s) (p q : P) :
    lineDest (brT s o p) (brT s o q) = brT s o (lineDest p q) := by
  have e1 : ∀ v : P, perpCW ((1 / 4 : ℝ) • s • v) = s • perpCW ((1 / 4 : ℝ) • v) := by
    intro v
    refine pt_ext ?_ ?_ <;> simp [perpCW] <;> ring
  have e2 : ∀ v : P, perpCCW ((1 / 4 : ℝ) • s • v) = s • perpCCW ((1 / 4 : ℝ) • v) := by
    intro v
    refine pt_ext ?_ ?_ <;> simp [perpCCW] <;> ring
  unfold lineDest
  rw [brT_sub, e1, e2]
  by_cases hl : LexLt p q
  · rw [ite_eq_left hl, ite_eq_left ((brT_lexLt hs o p q).2 hl)]
    simp only [brT_apply]; module
  · rw [ite_eq_right hl, ite_eq_right (fun h => hl ((brT_lexLt hs o p q).1 h))]
    simp only [brT_apply]; module

theorem br_cutPt (hs : 0 < s) (p c r q : P) :
    cutPt (brT s o p) (brT s o c) (brT s o r) (brT s o q) = brT s o (cutPt p c r q) := by
  unfold cutPt
  rw [brT_lerp, brT_crs, brT_crs, mul_div_mul_left _ _ (pow_pos hs 2).ne']

theorem br_turnAim (hs : 0 < s) (h : BrIm s o pts pts') (p c r : P) :
    turnAim (brT s o p) (brT s o c) (brT s o r) pts' = brT s o (turnAim p c r pts) := by
  classical
  unfold turnAim
  refine br_argmin (BrIm.insert (BrIm.image (h.filter fun x _ => ?_)
    fun x _ => br_cutPt hs p c r x) c) hs (fun x _ => brT_dist hs o p x) ?_ c
  · rw [br_cutPt hs, brT_openSegment hs, brT_openSegment hs, (brT_injective hs o).ne_iff]
  · have hon : ∀ w ∈ insert c ((pts.filter fun q => q ≠ r ∧ cutPt p c r q ∈ openSegment ℝ p c ∧
        r ∈ openSegment ℝ q (cutPt p c r q)).image (cutPt p c r)),
        ∃ a : ℝ, 0 ≤ a ∧ w = p + a • (c - p) := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨1, zero_le_one, by module⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨a, b, ha, hb, hab, he⟩ := (Finset.mem_filter.1 hq).2.2.1
        refine ⟨b, hb.le, ?_⟩
        rw [← he, show a = 1 - b by linarith]
        module
    intro x hx y hy hx' hy'
    have hd : dist p x = dist p y := le_antisymm (hx' y (by convert hy)) (hy' x (by convert hx))
    obtain ⟨a, ha, rfl⟩ := hon x (by convert hx)
    obtain ⟨b, hb, rfl⟩ := hon y (by convert hy)
    rw [dist_self_add_right, dist_self_add_right, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb] at hd
    rcases mul_eq_mul_right_iff.1 hd with h1 | h1
    · rw [h1]
    · rw [norm_eq_zero.1 h1, smul_zero, smul_zero]

theorem br_l1 (hs : 0 < s) (x y : P) : l1 (brT s o x - brT s o y) = s * l1 (x - y) := by
  rw [brT_sub]
  simp only [l1, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
  ring

theorem br_turnDest (hs : 0 < s) (h : BrIm s o pts pts') (p c r : P) :
    turnDest (brT s o p) (brT s o c) (brT s o r) pts' = brT s o (turnDest p c r pts) := by
  unfold turnDest
  rw [br_turnAim hs h, brT_lerp, br_l1 hs, br_l1 hs]
  congr 2
  rw [show 4 * (s * l1 (p - r) + s * l1 (turnAim p c r pts - r)) =
    s * (4 * (l1 (p - r) + l1 (turnAim p c r pts - r))) by ring, mul_div_mul_left _ _ hs.ne']

theorem br_midpoint (x y : P) :
    _root_.midpoint ℝ (brT s o x) (brT s o y) = brT s o (_root_.midpoint ℝ x y) :=
  ((brT s o).map_midpoint x y).symm

theorem br_oneOffDest (hs : 0 < s) (h : BrIm s o pts pts') (p a b r : P) :
    oneOffDest (brT s o p) (brT s o a) (brT s o b) (brT s o r) pts' =
      brT s o (oneOffDest p a b r pts) := by
  unfold oneOffDest
  simp only [(brT_injective hs o).eq_iff, br_midpoint, br_turnDest hs h]
  have e := brT_lexLt hs o r p
  split_ifs with h1 h2 h3 h3
  · rfl
  · rfl
  · exact absurd (e.1 h2) h3
  · exact absurd (e.2 h3) h2
  · rfl

theorem br_ht (hs : 0 < s) (p a b q : P) :
    ht (brT s o p) (brT s o a) (brT s o b) (brT s o q) = s ^ 2 * ht p a b q := by
  unfold ht
  rw [brT_crs, abs_mul, abs_of_pos (pow_pos hs 2)]

theorem br_offHt (hs : 0 < s) (h : BrIm s o offs offs') (hne : offs.Nonempty) (p a b : P) :
    offHt (brT s o p) (brT s o a) (brT s o b) offs' = s ^ 2 * offHt p a b offs := by
  unfold offHt
  obtain ⟨x, hx⟩ := hne
  obtain ⟨h1, h2⟩ := br_argmin_spec ⟨x, hx⟩ (ht p a b) p
  obtain ⟨h3, h4⟩ := br_argmin_spec ⟨_, h.mem hx⟩ (ht (brT s o p) (brT s o a) (brT s o b))
    (brT s o p)
  refine le_antisymm ?_ ?_
  · rw [← br_ht hs]
    exact h4 _ (h.mem h1)
  · obtain ⟨y, hy, he⟩ := (h _).1 h3
    rw [← he, br_ht hs]
    exact mul_le_mul_of_nonneg_left (h2 y hy) (pow_pos hs 2).le

theorem br_clsCase (hs : 0 < s) (h : BrIm s o offs offs') (hne : offs.Nonempty) (p a b : P) :
    ClsCase (brT s o p) (brT s o a) (brT s o b) offs' ↔ ClsCase p a b offs := by
  unfold ClsCase
  rw [br_offHt hs h hne, br_ht hs, mul_left_comm, mul_le_mul_iff_right₀ (pow_pos hs 2)]

theorem br_clsEnd (hs : 0 < s) (h : BrIm s o offs offs') (hne : offs.Nonempty) (p a b : P) :
    clsEnd (brT s o p) (brT s o a) (brT s o b) offs' = brT s o (clsEnd p a b offs) := by
  unfold clsEnd
  rw [br_offHt hs h hne, br_ht hs, mul_div_mul_left _ _ (pow_pos hs 2).ne', brT_lerp]

/-- Two robots of the corner line segment at the same distance from its end on `p b` are equal. -/
theorem br_cls_unique (hp : p ∉ convexHull ℝ (pts : Set P)) {a b x y : P} {H : ℝ}
    (ha : a ∈ pts) (hb : b ∈ pts) (ha' : ∀ z ∈ pts, 0 ≤ crs (a - p) (z - p))
    (hb' : ∀ z ∈ pts, crs (b - p) (z - p) ≤ 0) (hx : x ∈ pts) (hy : y ∈ pts)
    (hxH : ht p a b x = H) (hyH : ht p a b y = H)
    (hd : dist x (p + (H / ht p a b b) • (b - p)) = dist y (p + (H / ht p a b b) • (b - p))) :
    x = y := by
  have hht : ∀ q ∈ pts, ht p a b q = crs (a - p) (q - p) - crs (b - p) (q - p) := by
    intro q hq
    have e : crs (b - a) (q - p) = crs (b - p) (q - p) - crs (a - p) (q - p) := by
      simp only [crs, PiLp.sub_apply]; ring
    unfold ht
    rw [e, abs_of_nonpos (by linarith [ha' q hq, hb' q hq])]
    ring
  have hbb : ht p a b b = crs (a - p) (b - p) := by
    rw [hht b hb]
    unfold crs; ring
  have xa := ha' x hx
  have xb := hb' x hx
  have ya := ha' y hy
  have yb := hb' y hy
  have hD := ha' b hb
  rw [hht x hx] at hxH
  rw [hht y hy] at hyH
  rw [hbb] at hd
  rcases hD.eq_or_lt with h0 | hpos
  · obtain ⟨α, β, hf⟩ := br_sep hp
    rw [← h0, div_zero, zero_smul, add_zero] at hd
    refine br_ray hp hx hy ?_ hd
    have fa := hf a ha
    have fb := hf b hb
    have zero : ∀ q ∈ pts, crs (a - p) (q - p) = 0 := by
      intro q hq
      refine le_antisymm ?_ (ha' q hq)
      have h1 : crs (a - p) (q - p) * (α * (b - p) 0 + β * (b - p) 1) =
          crs (b - p) (q - p) * (α * (a - p) 0 + β * (a - p) 1) +
            crs (a - p) (b - p) * (α * (q - p) 0 + β * (q - p) 1) := by
        unfold crs; ring
      rw [← h0, zero_mul, add_zero] at h1
      have h2 := mul_nonpos_of_nonpos_of_nonneg (hb' q hq) fa.le
      rw [← h1] at h2
      exact nonpos_of_mul_nonpos_left h2 fb
    have h3 : crs (x - p) (y - p) * (α * (a - p) 0 + β * (a - p) 1) =
        crs (a - p) (y - p) * (α * (x - p) 0 + β * (x - p) 1) -
          crs (a - p) (x - p) * (α * (y - p) 0 + β * (y - p) 1) := by
      unfold crs; ring
    rw [zero x hx, zero y hy, zero_mul, zero_mul, sub_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_right fa.ne'
  · obtain ⟨h, hh⟩ : ∃ h, h = H / crs (a - p) (b - p) := ⟨_, rfl⟩
    rw [← hh] at hd
    have hH : h * crs (a - p) (b - p) = H := by rw [hh, div_mul_cancel₀ _ hpos.ne']
    have hn := congrArg (· ^ 2) hd
    simp only [br_dist_sq] at hn
    obtain ⟨z, hz⟩ : ∃ z, z = p + h • (b - p) := ⟨_, rfl⟩
    rw [← hz] at hn
    have z0 : z 0 = p 0 + h * (b 0 - p 0) := by rw [hz]; rfl
    have z1 : z 1 = p 1 + h * (b 1 - p 1) := by rw [hz]; rfl
    have cb : ∀ q : P, crs (b - p) (q - z) = crs (b - p) (q - p) := by
      intro q
      simp only [crs, PiLp.sub_apply, z0, z1]; ring
    have ca : ∀ q : P, crs (a - p) (q - z) =
        crs (a - p) (q - p) - h * crs (a - p) (b - p) := by
      intro q
      simp only [crs, PiLp.sub_apply, z0, z1]; ring
    have w1 : crs (a - p) (x - z) = crs (b - p) (x - z) := by rw [ca, cb]; linarith
    have w2 : crs (a - p) (y - z) = crs (b - p) (y - z) := by rw [ca, cb]; linarith
    have hpar : crs (x - z) (y - z) = 0 := by
      have h1 : crs (a - p) (b - p) * crs (x - z) (y - z) =
          crs (a - p) (x - z) * crs (b - p) (y - z) -
            crs (a - p) (y - z) * crs (b - p) (x - z) := by
        unfold crs; ring
      rw [w1, w2, mul_comm (crs (b - p) (y - z)), sub_self] at h1
      exact (mul_eq_zero.1 h1).resolve_left hpos.ne'
    rcases br_pm hpar hn with h1 | h1
    · exact sub_left_injective h1
    · have h2 : crs (b - p) (x - z) = -crs (b - p) (y - z) := by
        rw [h1]
        unfold crs
        show (b - p) 0 * -((y - z) 1) - (b - p) 1 * -((y - z) 0) = _
        ring
      have b1 : crs (b - p) (x - z) = 0 := by
        have := cb x
        have := cb y
        linarith
      have b2 : crs (b - p) (y - z) = 0 := by linarith
      have van : ∀ q : P, crs (a - p) (q - z) = 0 → crs (b - p) (q - z) = 0 → q = z := by
        intro q g1 g2
        have k0 : (q - z) 0 * crs (a - p) (b - p) = 0 := by
          have : (q - z) 0 * crs (a - p) (b - p) =
              (b - p) 0 * crs (a - p) (q - z) - (a - p) 0 * crs (b - p) (q - z) := by
            unfold crs; ring
          rw [this, g1, g2]; ring
        have k1 : (q - z) 1 * crs (a - p) (b - p) = 0 := by
          have : (q - z) 1 * crs (a - p) (b - p) =
              (b - p) 1 * crs (a - p) (q - z) - (a - p) 1 * crs (b - p) (q - z) := by
            unfold crs; ring
          rw [this, g1, g2]; ring
        exact pt_ext (sub_eq_zero.1 ((mul_eq_zero.1 k0).resolve_right hpos.ne'))
          (sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_right hpos.ne'))
      rw [van x (w1.trans b1) b1, van y (w2.trans b2) b2]

theorem br_clsDest (hs : 0 < s) (h : BrIm s o offs offs') (hne : offs.Nonempty)
    (hsub : offs ⊆ pts) (hp : p ∉ convexHull ℝ (pts : Set P)) {a b : P}
    (ha : a ∈ pts) (hb : b ∈ pts) (ha' : ∀ z ∈ pts, 0 ≤ crs (a - p) (z - p))
    (hb' : ∀ z ∈ pts, crs (b - p) (z - p) ≤ 0) :
    clsDest (brT s o p) (brT s o a) (brT s o b) offs' = brT s o (clsDest p a b offs) := by
  unfold clsDest
  rw [← br_midpoint, br_clsEnd hs h hne]
  congr 1
  refine br_argmin (h.filter fun x _ => ?_) hs (fun x _ => brT_dist hs o x _) ?_ p
  · rw [br_offHt hs h hne, br_ht hs, mul_right_inj' (pow_pos hs 2).ne']
  · intro x hx y hy hx' hy'
    have h1 := Finset.mem_filter.1 hx
    have h2 := Finset.mem_filter.1 hy
    exact br_cls_unique hp ha hb ha' hb' (hsub h1.1) (hsub h2.1) h1.2 h2.2
      (le_antisymm (hx' y hy) (hy' x hx))

theorem br_shrinkPt (p a b : P) (r : ℝ) :
    shrinkPt (brT s o p) (brT s o a) (brT s o b) r = brT s o (shrinkPt p a b r) := by
  unfold shrinkPt
  rw [brT_lerp, br_midpoint]

theorem br_shrinkDest₂ (hs : 0 < s) (h : BrIm s o offs offs') (p a b : P) :
    shrinkDest₂ (brT s o p) (brT s o a) (brT s o b) offs' = brT s o (shrinkDest₂ p a b offs) := by
  unfold shrinkDest₂
  rw [br_shrinkPt]
  simp only [h.forall_iff, br_shrinkPt, brT_crs, (brT_injective hs o).ne_iff, ne_eq,
    mul_eq_zero, (pow_pos hs 2).ne', false_or]

/-! ## The rule under a change of frame -/

/-- The view `M` is the view `L` with its points moved by `brT s o`. -/
def BrView (s : ℝ) (o : P) (L M : Finset (P × Fin 3)) : Prop :=
  ∀ q, q ∈ M ↔ ∃ r ∈ L, (brT s o r.1, r.2) = q

variable {L M : Finset (P × Fin 3)}

theorem BrView.ptsIm (h : BrView s o L M) : BrIm s o (ptsOf L) (ptsOf M) := by
  intro y
  simp only [ptsOf, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (h q).1 hq
    exact ⟨r.1, ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨-, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨(brT s o r.1, r.2), (h _).2 ⟨r, hr, rfl⟩, rfl⟩

theorem BrView.offsIm (h : BrView s o L M) : BrIm s o (offsOf L) (offsOf M) := by
  intro y
  simp only [offsOf, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hq, hc⟩, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (h q).1 hq
    exact ⟨r.1, ⟨r, ⟨hr, hc⟩, rfl⟩, rfl⟩
  · rintro ⟨-, ⟨r, ⟨hr, hc⟩, rfl⟩, rfl⟩
    exact ⟨(brT s o r.1, r.2), ⟨(h _).2 ⟨r, hr, rfl⟩, hc⟩, rfl⟩

theorem br_offs_subset (L : Finset (P × Fin 3)) : offsOf L ⊆ ptsOf L := by
  intro x hx
  simp only [offsOf, ptsOf, Finset.mem_image, Finset.mem_filter] at hx ⊢
  obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hx
  exact ⟨q, hq, rfl⟩

/-- The pick from a set with one point commutes with a change of frame. -/
theorem br_single (h : BrIm s o pts pts') (h1 : pts.card = 1) (d : P) :
    argminOn pts' (fun _ => 0) (brT s o d) = brT s o (argminOn pts (fun _ => 0) d) := by
  refine br_argmin h one_pos (fun _ _ => by simp) (fun x hx y hy _ _ => ?_) d
  exact Finset.card_le_one.1 h1.le x hx y hy

theorem br_corner (hs : 0 < s) (h : BrView s o L M) (hp : p ∉ convexHull ℝ (ptsOf L : Set P))
    (l : Fin 3) :
    cornerTwo (brT s o p) l M = ((cornerTwo p l L).1, brT s o (cornerTwo p l L).2) := by
  unfold cornerTwo
  rw [h.offsIm.card hs]
  by_cases h0 : l = cOff
  · simp only [h0, ite_true]
  simp only [h0, ite_false]
  by_cases h1 : (offsOf L).card = 0
  · simp only [h1, ite_true]
  have hne : (offsOf L).Nonempty := Finset.card_ne_zero.1 h1
  have hne' : (ptsOf L).Nonempty := hne.mono (br_offs_subset L)
  obtain ⟨ha, ha'⟩ := br_ccw_spec hp hne'
  obtain ⟨hb, hb'⟩ := br_cw_spec hp hne'
  simp only [h1, ite_false]
  rw [br_ccwNb hs h.ptsIm hp, br_cwNb hs h.ptsIm hp]
  by_cases h2 : (offsOf L).card = 1
  · simp only [h2, ite_true]
    by_cases h3 : l = cGreen
    · simp only [h3, ite_true]
    · simp only [h3, ite_false]
      rw [br_single h.offsIm h2, br_oneOffDest hs h.ptsIm]
  · simp only [h2, ite_false]
    have e := br_clsCase hs h.offsIm hne p (ccwNb p (ptsOf L)) (cwNb p (ptsOf L))
    by_cases h3 : ClsCase p (ccwNb p (ptsOf L)) (cwNb p (ptsOf L)) (offsOf L)
    · rw [ite_eq_left (e.2 h3), ite_eq_left h3,
        br_clsDest hs h.offsIm hne (br_offs_subset L) hp ha hb ha' hb']
    · rw [ite_eq_right (fun h' => h3 (e.1 h')), ite_eq_right h3, br_shrinkDest₂ hs h.offsIm]

/-- **The repaired rule commutes with translations and changes of unit**, for every view. -/
theorem br_rule (hs : 0 < s) (h : BrView s o L M) (p : P) (l : Fin 3) :
    ruleTwo (brT s o p) l M = ((ruleTwo p l L).1, brT s o (ruleTwo p l L).2) := by
  unfold ruleTwo
  rw [h.ptsIm.card hs, h.ptsIm.hull hs]
  by_cases h1 : (ptsOf L).card = 1
  · simp only [h1, ite_true]
    rw [br_single h.ptsIm h1, br_lineDest hs]
  · simp only [h1, ite_false]
    by_cases h2 : p ∈ convexHull ℝ (ptsOf L : Set P)
    · simp only [h2, not_true_eq_false, ite_false]
    · simp only [h2, not_false_eq_true, ite_true]
      exact br_corner hs h h2 l

end Rule

/-! ## The engine -/

/-- A frame with rotation part `1` moves the origin and changes the unit. -/
theorem br_toGlobal {F : Frame} (hR : F.R = 1) (x : P) :
    F.toGlobal x = brT F.scale⁻¹ F.origin x := by
  rw [brT_apply]
  apply WithLp.ofLp_injective
  simp [Frame.toGlobal, hR, add_comm]

/-- The points and colours of an engine configuration of `alProgramTwo`. -/
def brCfg {k : ℕ} {pat : _}
    (c : Configuration (PlaneAlgo.system axes_crash ((alProgramTwo.run k).at pat))
      (planeState axes_crash.memory)) : Cfg k := fun i => (c i).1

/-- One active robot of the engine: the rule on its local view, moved to global coordinates. -/
theorem br_engine_raw {k : ℕ} {pat : _}
    (c : Configuration (PlaneAlgo.system axes_crash ((alProgramTwo.run k).at pat))
      (planeState axes_crash.memory)) (A : Set (Fin k)) (adv : PlaneAdv k) (i : Fin k)
    (hi : i ∈ A) :
    ((step (PlaneAlgo.system axes_crash ((alProgramTwo.run k).at pat))
      (PlaneAlgo.algorithm axes_crash ((alProgramTwo.run k).at pat)) A adv c) i).1 =
      (open Classical in
      let F := adv.frames i
      let out := (alStepTwo ⟨F.toLocal (pos (brCfg c) i),
        (sightPositions Visibility.unlimited (fun c i j => SeesOpaque c i j) F
          (pos (brCfg c)) i).toFinset, some (brCfg c i).2,
        ((F.toLocal (pos (brCfg c) i), (brCfg c i).2) ::ₘ
          (sightRobots Visibility.unlimited (fun c i j => SeesOpaque c i j) (pos (brCfg c)) i).val.map
          (fun j => (F.toLocal (pos (brCfg c) j), (brCfg c j).2))).toFinset⟩).2
      (F.toGlobal out.2, out.1)) := by
  simp only [step, hi, ↓reduceIte]
  rfl

/-- **One active robot of the engine follows `act`**, in every compass frame. -/
theorem br_engine {k : ℕ} {pat : _}
    (c : Configuration (PlaneAlgo.system axes_crash ((alProgramTwo.run k).at pat))
      (planeState axes_crash.memory)) (A : Set (Fin k)) (adv : PlaneAdv k) (i : Fin k)
    (hi : i ∈ A) (hR : (adv.frames i).R = 1) :
    ((step (PlaneAlgo.system axes_crash ((alProgramTwo.run k).at pat))
      (PlaneAlgo.algorithm axes_crash ((alProgramTwo.run k).at pat)) A adv c) i).1 =
      act (brCfg c) i := by
  classical
  rw [br_engine_raw c A adv i hi]
  obtain ⟨F, hF⟩ : ∃ F, F = adv.frames i := ⟨_, rfl⟩
  rw [← hF] at hR ⊢
  have hs : 0 < F.scale⁻¹ := inv_pos.2 F.scale_pos
  have hT : ∀ x, brT F.scale⁻¹ F.origin (F.toLocal x) = x := fun x => by
    rw [← br_toGlobal hR, Frame.toGlobal_toLocal]
  have hinj : ∀ x y, F.toLocal x = F.toLocal y → x = y := fun x y h => by
    rw [← hT x, h, hT]
  have hL : BrView F.scale⁻¹ F.origin
      ((((F.toLocal (pos (brCfg c) i), (brCfg c i).2) ::ₘ
        (sightRobots Visibility.unlimited (fun c i j => SeesOpaque c i j) (pos (brCfg c)) i).val.map
          (fun j => (F.toLocal (pos (brCfg c) j), (brCfg c j).2))).toFinset).filter
        (fun q => q.1 ≠ F.toLocal (pos (brCfg c) i))) (seen (brCfg c) i) := by
    intro q
    simp only [seen, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_map,
      Finset.mem_val, sightRobots, visibleRobots, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hne⟩
      refine ⟨(F.toLocal (pos (brCfg c) j), (brCfg c j).2),
        ⟨Or.inr ⟨j, ⟨⟨fun h => hne (by rw [h]; rfl), trivial⟩, hj⟩, rfl⟩,
          fun h => hne (hinj _ _ h)⟩, ?_⟩
      exact Prod.ext (hT _) rfl
    · rintro ⟨r, ⟨rfl | ⟨j, ⟨-, hj⟩, rfl⟩, hne⟩, rfl⟩
      · exact absurd rfl hne
      · refine ⟨⟨j, hj, Prod.ext (hT _).symm rfl⟩, fun h => hne ?_⟩
        have h' : pos (brCfg c) j = pos (brCfg c) i := (hT _).symm.trans h
        show F.toLocal _ = _
        rw [h']
  have key := br_rule hs hL (F.toLocal (pos (brCfg c) i)) (brCfg c i).2
  rw [hT] at key
  unfold act
  rw [key]
  simp only [alStepTwo, Option.getD_some, br_toGlobal hR]
  congr!

/-- **O1, engine bridge** (#6921): every admitted run of `alProgramTwo` with a crash witness is, in
global coordinates, a run of the abstract rule with the same crashed robots. -/
theorem bridge_stmt : BridgeStmt := by
  intro k inst hinj e he d hd
  obtain ⟨h0, hsch, hfr, -⟩ := he
  have hR : ∀ t i, ((show PlaneAdv k from e.adv t).frames i).R = 1 := fun t i =>
    mem_compassFrames_similarity.1 (hfr t i)
  have hfair : ∀ i t, ∃ t' ≥ t, i ∈ e.sched t' := hsch.2
  have hact : ∀ t i, i ∈ e.sched t → e.FollowsStep t i →
      brCfg (e.conf (t + 1)) i = act (brCfg (e.conf t)) i := by
    intro t i hi hf
    have h1 : brCfg (e.conf (t + 1)) i = _ := congrArg Prod.fst hf
    rw [h1]
    exact br_engine (e.conf t) (e.sched t) (e.adv t) i hi (hR t i)
  have hstart : brCfg (e.conf 0) = fun i => (inst.start i, cOff) := by
    rw [h0]; rfl
  refine ⟨{ conf := fun t => brCfg (e.conf t)
            crashed := d.crashed
            live := fun t => {i | i ∈ e.sched t ∧ (i ∈ d.crashed → t < d.crashAt i)}
            one := fun a ha b hb => (Set.ncard_le_one hd.1).1 hd.2 a ha b hb
            fair := ?_
            acts := ?_
            rests := ?_
            start_off := ?_
            start_inj := ?_ }, rfl, fun t i => rfl⟩
  · intro i hi t
    obtain ⟨t', ht, h⟩ := hfair i t
    exact ⟨t', ht, h, fun h' => absurd h' hi⟩
  · rintro t i ⟨hi, hc⟩
    refine hact t i hi ?_
    by_cases hd' : i ∈ d.crashed
    · exact (d.crashes i hd').1 t (hc hd')
    · exact d.correct t i hd'
  · intro t i hi
    have hidle : i ∉ e.sched t → e.FollowsStep t i → brCfg (e.conf (t + 1)) i = brCfg (e.conf t) i :=
      fun h hf => congrArg Prod.fst (RelaxedExecution.inactive_unchanged hf h)
    by_cases hd' : i ∈ d.crashed
    · by_cases ht : t < d.crashAt i
      · exact hidle (fun h => hi ⟨h, fun _ => ht⟩) ((d.crashes i hd').1 t ht)
      · exact congrArg Prod.fst ((d.crashes i hd').2 t (not_lt.1 ht))
    · exact hidle (fun h => hi ⟨h, fun h' => absurd h' hd'⟩) (d.correct t i hd')
  · intro i
    rw [hstart]
  · rw [hstart]
    exact hinj

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo
