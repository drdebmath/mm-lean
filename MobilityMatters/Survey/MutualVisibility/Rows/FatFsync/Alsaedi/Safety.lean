module

public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.Alsaedi.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.Swept
public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.SweptCone

@[expose] public section

/-!
# Fat robots, FSYNC (Alsaedi route): no collision in a global run of `alProg`

Piece of hub task #925 (Contract A approved 21 Dec 2026).  Status: PROVED (all statements).
Redone 22 Dec 2026 over the program `h2` (coordinator's ruling of 22 Dec 06:1x; rules R1, R0, B, X in
`Alsaedi/Program.lean`).

Proof.  Two invariants hold in every round: `RedSep` (every Red robot is separated by 2 from all Off
robots in some direction) and `RedHull` (every Red robot is on the hull boundary).
* A robot that does not exit moves away from every robot (`away_of_not_exit`; rule B reads the true
  hull by the V-cone, `out_all`), so such pairs keep their distance (`pair_away`).
* The path of an exit points away from every Off robot, seen or hidden (`off_away`): this covers two
  exits in one round.
* Exit against a Red robot (`exit_vs_red`): no robot is beyond the edge line (`low_all`), Red robots
  in front are at least `√5` from the path (`red_far`), and a Red robot whose outward move goes
  towards the path is laterally at least 2 from the part of the path outside the hull (`rk_red`).
* The invariants are kept: in a direction in which another robot is not lower, a move of rule B gains
  at most `max (2 cos (θ/2)) 1 ≤ 2` (`gain_le`), a landing at most 2, while the robot under test
  gains at least 2 in its own outward direction (`redHull_step`, `redSep_step`).

| source | Lean name | status |
|---|---|---|
| #925 contract part 3 (R-exitcorner): an exit move and a hull move (rule B) keep distance 2 | `exit_corner_clear` | PROVED |
| #925 ruling 22 Dec 06:1x: fat configuration, `RedSep` and `RedHull` in every round | `run_inv` | PROVED |
| [Alsaedi2022Fat] p. 5 (distance ≥ 1 diameter at all times), for `alProg`, every pair of independently chosen swept points (`SweptFree .touchAllowed`) | `swept_run` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi

open MobilityMatters.Plane MobilityMatters.Assemble.Plane

/-! ## Helpers (hub task #5725, proved): away moves, lateral separation -/

/-- Two unit vectors on the positive side of `w` with zero cross product are equal (coordinates). -/
theorem sf_par (a0 a1 e0 e1 w0 w1 : ℝ) (ha : a0 ^ 2 + a1 ^ 2 = 1) (he : e0 ^ 2 + e1 ^ 2 = 1)
    (hc : a0 * e1 - a1 * e0 = 0) (haw : 0 < a0 * w0 + a1 * w1) (hew : 0 < e0 * w0 + e1 * w1) :
    a0 = e0 ∧ a1 = e1 := by
  have hid : (a0 * e0 + a1 * e1) ^ 2 + (a0 * e1 - a1 * e0) ^ 2 =
      (a0 ^ 2 + a1 ^ 2) * (e0 ^ 2 + e1 ^ 2) := by ring
  rw [ha, he, hc] at hid
  have hpos : 0 < (a0 + e0) ^ 2 + (a1 + e1) ^ 2 := by
    by_contra h
    push Not at h
    have h0 : a0 + e0 = 0 := by nlinarith [sq_nonneg (a0 + e0), sq_nonneg (a1 + e1)]
    have h1 : a1 + e1 = 0 := by nlinarith [sq_nonneg (a0 + e0), sq_nonneg (a1 + e1)]
    have : (a0 + e0) * w0 + (a1 + e1) * w1 = 0 := by rw [h0, h1]; ring
    nlinarith
  have hgt : -1 < a0 * e0 + a1 * e1 := by nlinarith
  have hone : a0 * e0 + a1 * e1 = 1 := by
    have : (a0 * e0 + a1 * e1 - 1) * (a0 * e0 + a1 * e1 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hz : (a0 - e0) ^ 2 + (a1 - e1) ^ 2 = 0 := by nlinarith
  constructor
  · nlinarith [sq_nonneg (a0 - e0), sq_nonneg (a1 - e1)]
  · nlinarith [sq_nonneg (a0 - e0), sq_nonneg (a1 - e1)]

/-- The sum of the two extreme unit directions has positive inner product with every direction
between them (coordinates). -/
theorem sf_key (a0 a1 b0 b1 d0 d1 w0 w1 : ℝ) (ha : a0 ^ 2 + a1 ^ 2 = 1)
    (hb : b0 ^ 2 + b1 ^ 2 = 1) (hd : d0 ^ 2 + d1 ^ 2 = 1) (haw : 0 < a0 * w0 + a1 * w1)
    (hbw : 0 < b0 * w0 + b1 * w1) (hdw : 0 < d0 * w0 + d1 * w1)
    (hab : 0 ≤ a0 * b1 - a1 * b0) (had : 0 ≤ a0 * d1 - a1 * d0) (hdb : 0 ≤ d0 * b1 - d1 * b0) :
    0 < (a0 * d0 + a1 * d1) + (b0 * d0 + b1 * d1) := by
  have id0 : (a0 * b1 - a1 * b0) * d0 = (d0 * b1 - d1 * b0) * a0 + (a0 * d1 - a1 * d0) * b0 := by
    ring
  have id1 : (a0 * b1 - a1 * b0) * d1 = (d0 * b1 - d1 * b0) * a1 + (a0 * d1 - a1 * d0) * b1 := by
    ring
  have hS : (a0 * b1 - a1 * b0) * ((a0 * d0 + a1 * d1) + (b0 * d0 + b1 * d1)) =
      ((d0 * b1 - d1 * b0) + (a0 * d1 - a1 * d0)) * (1 + (a0 * b0 + a1 * b1)) := by
    linear_combination (d0 * b1 - d1 * b0) * ha + (a0 * d1 - a1 * d0) * hb
  have hsum : 0 < (a0 + b0) ^ 2 + (a1 + b1) ^ 2 := by
    by_contra h
    push Not at h
    have h0 : a0 + b0 = 0 := by nlinarith [sq_nonneg (a0 + b0), sq_nonneg (a1 + b1)]
    have h1 : a1 + b1 = 0 := by nlinarith [sq_nonneg (a0 + b0), sq_nonneg (a1 + b1)]
    have : (a0 + b0) * w0 + (a1 + b1) * w1 = 0 := by rw [h0, h1]; ring
    nlinarith
  have h1ab : 0 < 1 + (a0 * b0 + a1 * b1) := by nlinarith
  rcases hab.lt_or_eq with hX | hX
  · have hlm : 0 < (d0 * b1 - d1 * b0) + (a0 * d1 - a1 * d0) := by
      by_contra h
      push Not at h
      have hl : d0 * b1 - d1 * b0 = 0 := by linarith
      have hm : a0 * d1 - a1 * d0 = 0 := by linarith
      rw [hl, hm] at id0 id1
      have e0 : d0 = 0 := by
        have : (a0 * b1 - a1 * b0) * d0 = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · exact h'
      have e1 : d1 = 0 := by
        have : (a0 * b1 - a1 * b0) * d1 = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · exact h'
      rw [e0, e1] at hd
      norm_num at hd
    have hprod : 0 < (a0 * b1 - a1 * b0) * ((a0 * d0 + a1 * d1) + (b0 * d0 + b1 * d1)) := by
      rw [hS]; exact mul_pos hlm h1ab
    by_contra h
    push Not at h
    nlinarith
  · obtain ⟨e0, e1⟩ := sf_par a0 a1 b0 b1 w0 w1 ha hb hX.symm haw hbw
    subst e0 e1
    have hm0 : a0 * d1 - a1 * d0 = 0 := by nlinarith
    obtain ⟨f0, f1⟩ := sf_par a0 a1 d0 d1 w0 w1 ha hd hm0 haw hdw
    subst f0 f1
    nlinarith

/-- Coordinates of a unit vector. -/
theorem sf_unit (d : P) (h : ‖d‖ = 1) : d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 = 1 := by
  have := real_inner_self_eq_norm_sq d
  rw [inner_coord, h] at this
  nlinarith [this]

/-- The cross product against a reference vector `w`. -/
theorem sf_cross_frame (e d w : P) :
    cross e d * inner ℝ w w = inner ℝ e w * cross w d - inner ℝ d w * cross w e := by
  rw [inner_coord, inner_coord, inner_coord]
  simp only [cross]
  ring

/-- The unit vector of a nonzero vector has norm one. -/
theorem sf_unitV_norm {y : P} (hy : y ≠ 0) : ‖unitV y‖ = 1 := by
  rw [unitV, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- Two unit vectors on the positive side of `w` with zero cross product are equal. -/
theorem sf_eq_of_par {a e w : P} (ha : ‖a‖ = 1) (he : ‖e‖ = 1) (hc : cross a e = 0)
    (haw : 0 < inner ℝ a w) (hew : 0 < inner ℝ e w) : a = e := by
  rw [inner_coord] at haw hew
  obtain ⟨h0, h1⟩ := sf_par _ _ _ _ _ _ (sf_unit a ha) (sf_unit e he) hc haw hew
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- A seen robot's centre is a seen centre. -/
theorem mem_pts_of_sees {k : ℕ} (x : LConf k) (i j : Fin k) (hji : j ≠ i)
    (hne : (x j).1 ≠ (x i).1) (hs : SeesFatBoundary (pos x) i j) :
    (x j).1 ∈ (gview x i).pts := by
  classical
  exact Finset.mem_image_of_mem Prod.fst
    (Finset.mem_image_of_mem x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, hne, hs⟩))

/-- Seen centres differ from the robot's own centre. -/
theorem pts_ne_own {k : ℕ} (x : LConf k) (i : Fin k) :
    ∀ y ∈ (gview x i).pts, y ≠ (gview x i).own := by
  classical
  intro y hy
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
  exact (Finset.mem_filter.1 hj).2.2.1

/-- A displacement on the non-acute side of every seen centre is on the non-acute side of every
robot, in a fat configuration (V-cone for the hidden ones). -/
theorem away_of_seen {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (i : Fin k) (δ : P)
    (hseen : ∀ y ∈ (gview x i).pts, inner ℝ δ (y - (x i).1) ≤ 0) :
    ∀ j, j ≠ i → inner ℝ δ ((x j).1 - (x i).1) ≤ 0 := by
  have hne : ∀ j, j ≠ i → (x j).1 ≠ (x i).1 := by
    intro j hj h
    have := hc i j (Ne.symm hj)
    simp only [pos, h, dist_self] at this
    norm_num at this
  have hsee : ∀ j, j ≠ i → SeesFatBoundary (pos x) i j → inner ℝ δ ((x j).1 - (x i).1) ≤ 0 :=
    fun j hj hs => hseen _ (mem_pts_of_sees x i j hj (hne j hj) hs)
  intro j hj
  by_cases hs : SeesFatBoundary (pos x) i j
  · exact hsee j hj hs
  · obtain ⟨a, b, hai, hbi, hsa, hsb, s, t, hs0, ht0, heq⟩ :=
      Swept.hidden_in_visible_cone (pos x) hc i j (Ne.symm hj) hs
    have e : (x j).1 - (x i).1 = s • ((x a).1 - (x i).1) + t • ((x b).1 - (x i).1) := heq
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := hsee a hai hsa
    have h2 := hsee b hbi hsb
    nlinarith [mul_nonneg hs0 (neg_nonneg.mpr h1), mul_nonneg ht0 (neg_nonneg.mpr h2)]

/-! ## Helpers: coordinates along and across a unit direction -/

/-- The inner product in the frame `n`, `n⊥`. -/
theorem fr_inner {n : P} (hn : ‖n‖ = 1) (u v : P) :
    inner ℝ u v = inner ℝ u n * inner ℝ v n + cross n u * cross n v := by
  have h := sf_unit n hn
  simp only [inner_coord, cross]
  linear_combination (-(u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1)) * h

/-- The cross product in the frame `n`, `n⊥`. -/
theorem fr_cross {n : P} (hn : ‖n‖ = 1) (u v : P) :
    cross u v = inner ℝ u n * cross n v - cross n u * inner ℝ v n := by
  have h := sf_unit n hn
  simp only [inner_coord, cross]
  linear_combination (-(u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0)) * h

/-- The squared norm in the frame `n`, `n⊥`. -/
theorem fr_norm {n : P} (hn : ‖n‖ = 1) (u : P) :
    ‖u‖ ^ 2 = inner ℝ u n ^ 2 + cross n u ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fr_inner hn]; ring

theorem cross_add_r (n u v : P) : cross n (u + v) = cross n u + cross n v := by
  simp only [cross, PiLp.add_apply]; ring

theorem cross_sub_r (n u v : P) : cross n (u - v) = cross n u - cross n v := by
  simp only [cross, PiLp.sub_apply]; ring

/-! ## Helpers: the blocker of a hidden robot, on either side and not beyond it -/

/-- A disc met by a chord of the tube from `i` to `j` has its centre not beyond `j`. -/
theorem sf_not_beyond {w h D X Y τ : ℝ} (hw0 : 0 ≤ w) (hw2 : w ^ 2 = 1 - h ^ 2) (hh : h ^ 2 < 1)
    (hτ : τ ≤ D - w) (hle : (τ - X) ^ 2 + (h - Y) ^ 2 ≤ 1)
    (hfar : 4 ≤ (X - D) ^ 2 + Y ^ 2) : X ≤ D := by
  by_contra hc
  push Not at hc
  have hh1 := abs_lt.mp ((sq_lt_one_iff_abs_lt_one h).mp hh)
  have hY1 : (h - Y) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (τ - X)]
  have hY := abs_le.mp ((sq_le_one_iff_abs_le_one (h - Y)).mp hY1)
  have h1 : (X - D + w) ^ 2 ≤ (τ - X) ^ 2 := by nlinarith
  have h2 : 0 ≤ (X - D) * w := mul_nonneg (by linarith) hw0
  have h3 : 0 < (2 - Y) * (1 + h) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < (2 + Y) * (1 - h) := mul_pos (by linarith) (by linarith)
  nlinarith

open Swept in
/-- **First hit, with the blocker not beyond `j`** (`Swept.vc_hit` with the extra bound
`XX (c m) ≤ D`, same argument).  A hidden robot `j`: the chord at height `h` (`|h| < 1`, generic) of the tube
from `i` to `j` meets a third disc; the first robot met is seen by `i`, lies strictly in front of
`i`, and its centre is within height `1` of the chord. -/
theorem sf_hit {k : ℕ} (c : Config k) (hc : FatConfig c) (i j : Fin k)
    (hnot : ¬ SeesFatBoundary c i j) (XX YY : P → ℝ) (G : ℝ → ℝ → P) (D h : ℝ)
    (hdist : ∀ z w : P, dist z w ^ 2 = (XX z - XX w) ^ 2 + (YY z - YY w) ^ 2)
    (hXG : ∀ τ η, XX (G τ η) = τ) (hYG : ∀ τ η, YY (G τ η) = η)
    (hseg : ∀ a b η, a ≤ b → ∀ z ∈ segment ℝ (G a η) (G b η),
      ∃ τ, a ≤ τ ∧ τ ≤ b ∧ XX z = τ ∧ YY z = η)
    (hXi : XX (c i) = 0) (hYi : YY (c i) = 0) (hXj : XX (c j) = D) (hYj : YY (c j) = 0)
    (hD : 2 ≤ D) (hh : h ^ 2 < 1)
    (hgen : ∀ l, YY (c l) ≠ h + 1 ∧ YY (c l) ≠ h - 1) :
    ∃ m, m ≠ i ∧ SeesFatBoundary c i m ∧ 0 < XX (c m) ∧ XX (c m) ≤ D ∧
      (h - YY (c m)) ^ 2 ≤ 1 := by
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
    sf_not_beyond hw0 hw2 hh hτm2 hτm (by have := hpair m j hmj; rwa [hXj, hYj, sub_zero] at this),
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


open Swept in
/-- **Blocker on a chosen side.** If `i` does not see `j`, then on each side `σ = ±1` of the line
from `i` to `j` some robot seen by `i` has its centre between the two robots along the line, and
less than `2` from the line on that side (or on it). -/
theorem hidden_side {k : ℕ} (c : Config k) (hc : FatConfig c) (i j : Fin k) (hij : i ≠ j)
    (hnot : ¬ SeesFatBoundary c i j) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ m, m ≠ i ∧ SeesFatBoundary c i m ∧ 0 < inner ℝ (c m - c i) (c j - c i) ∧
      inner ℝ (c m - c i) (c j - c i) ≤ ‖c j - c i‖ ^ 2 ∧
      0 ≤ σ * cross (c j - c i) (c m - c i) ∧
      σ * cross (c j - c i) (c m - c i) < 2 * ‖c j - c i‖ := by
  have hDd : ‖c j - c i‖ = dist (c i) (c j) := by rw [dist_comm, dist_eq_norm]
  rw [hDd]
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
  have hit := sf_hit c hc i j hnot (vcX (c i) e0 e1) (vcY (c i) e0 e1) (vcG (c i) e0 e1) D
    (hdist := vc_dist_XY he) (hXG := fun τ η => vc_X_G he τ η) (hYG := fun τ η => vc_Y_G he τ η)
    (hseg := fun a b η hab z hz => vc_seg he a b η hab z hz) (hXi := hXi) (hYi := hYi)
    (hXj := hXj) (hYj := hYj) (hD := hD)
  have hX : ∀ m, inner ℝ (c m - c i) (c j - c i) = vcX (c i) e0 e1 (c m) * D := by
    intro m
    rw [inner_coord]
    simp only [PiLp.sub_apply]
    unfold vcX
    linear_combination (-((c m).ofLp 0 - (c i).ofLp 0)) * h0 -
      ((c m).ofLp 1 - (c i).ofLp 1) * h1
  have hY : ∀ m, cross (c j - c i) (c m - c i) = vcY (c i) e0 e1 (c m) * D := by
    intro m
    simp only [cross, PiLp.sub_apply]
    unfold vcY
    linear_combination (-((c m).ofLp 1 - (c i).ofLp 1)) * h0 +
      ((c m).ofLp 0 - (c i).ofLp 0) * h1
  obtain ⟨δ, hδ0, hδ1, hgap⟩ := vc_gap (fun l => vcY (c i) e0 e1 (c l))
  rcases hσ with rfl | rfl
  · obtain ⟨h, hh1, hh2, hgen⟩ := vc_generic (fun l => vcY (c i) e0 e1 (c l)) (1 - δ) 1
      (by linarith)
    obtain ⟨m, hmi, hsm, hXm, hXm', hYm⟩ := hit h (by nlinarith) hgen
    have hb := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hYm)
    have hYm0 : 0 ≤ vcY (c i) e0 e1 (c m) := by
      by_contra hneg
      replace hneg : vcY (c i) e0 e1 (c m) < 0 := not_le.mp hneg
      have := hgap m hneg.ne
      rw [abs_of_neg hneg] at this
      linarith [hb.2]
    refine ⟨m, hmi, hsm, ?_, ?_, ?_, ?_⟩
    · rw [hX]; exact mul_pos hXm hDpos
    · rw [hX]; nlinarith
    · rw [hY, one_mul]; exact mul_nonneg hYm0 hDpos.le
    · rw [hY, one_mul]; exact mul_lt_mul_of_pos_right (by linarith [hb.1]) hDpos
  · obtain ⟨h, hh1, hh2, hgen⟩ := vc_generic (fun l => vcY (c i) e0 e1 (c l)) (-1) (-1 + δ)
      (by linarith)
    obtain ⟨m, hmi, hsm, hXm, hXm', hYm⟩ := hit h (by nlinarith) hgen
    have hb := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hYm)
    have hYm0 : vcY (c i) e0 e1 (c m) ≤ 0 := by
      by_contra hpos
      replace hpos : 0 < vcY (c i) e0 e1 (c m) := not_le.mp hpos
      have := hgap m hpos.ne'
      rw [abs_of_pos hpos] at this
      linarith [hb.1]
    refine ⟨m, hmi, hsm, ?_, ?_, ?_, ?_⟩
    · rw [hX]; exact mul_pos hXm hDpos
    · rw [hX]; nlinarith
    · rw [hY]; nlinarith
    · rw [hY]
      have : -vcY (c i) e0 e1 (c m) * D < 2 * D :=
        mul_lt_mul_of_pos_right (by linarith [hb.2]) hDpos
      linarith

/-- A seen centre belongs to a seen robot. -/
theorem sees_of_mem_seen {k : ℕ} (x : LConf k) (i : Fin k) {m : P × Fin 2}
    (hm : m ∈ (gview x i).seen) : ∃ j, j ≠ i ∧ SeesFatBoundary (pos x) i j ∧ x j = m := by
  classical
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
  have := (Finset.mem_filter.1 hj).2
  exact ⟨j, this.1, this.2.2, rfl⟩

/-- A seen robot is an entry of the view. -/
theorem mem_seen_of_sees {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (i j : Fin k)
    (hji : j ≠ i) (hs : SeesFatBoundary (pos x) i j) : x j ∈ (gview x i).seen := by
  classical
  have hne : (x j).1 ≠ (x i).1 := by
    intro h
    have := hc i j (Ne.symm hji)
    simp only [pos, h, dist_self] at this
    norm_num at this
  exact Finset.mem_image_of_mem x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, hne, hs⟩)

/-! ## Helpers: an orthonormal frame -/

/-- The inner and cross products in an orthonormal frame `t`, `n`. -/
theorem bas {t n : P} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) :
    (∀ v w : P, inner ℝ v w = inner ℝ v t * inner ℝ w t + inner ℝ v n * inner ℝ w n) ∧
      ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
        ∀ v w : P, cross v w = q * (inner ℝ v t * inner ℝ w n - inner ℝ v n * inner ℝ w t) := by
  have hq : cross n t ^ 2 = 1 := by
    have h := fr_norm hn t
    rw [ht, htn] at h; linarith
  have key : ∀ w : P, inner ℝ w t = cross n w * cross n t := by
    intro w
    rw [fr_inner hn w t, htn]; ring
  constructor
  · intro v w
    rw [key v, key w, fr_inner hn v w]
    linear_combination (-(cross n v * cross n w)) * hq
  · refine ⟨-cross n t, ?_, fun v w => ?_⟩
    · have : (cross n t - 1) * (cross n t + 1) = 0 := by linear_combination hq
      rcases mul_eq_zero.mp this with h | h
      · right; linarith
      · left; linarith
    · rw [key v, key w, fr_cross hn v w]
      linear_combination (-(inner ℝ v n * cross n w - cross n v * inner ℝ w n)) * hq

/-- The squared norm in an orthonormal frame. -/
theorem bas_norm {t n : P} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (v : P) :
    ‖v‖ ^ 2 = inner ℝ v t ^ 2 + inner ℝ v n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, (bas ht hn htn).1 v v]; ring

/-! ## Helpers: rule B (hull boundary of the view) -/

/-- The seen directions have norm one. -/
theorem dirs_unit {k : ℕ} (x : LConf k) (i : Fin k) : ∀ d ∈ (gview x i).dirs, ‖d‖ = 1 := by
  classical
  intro d hd
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
  exact sf_unitV_norm (sub_ne_zero.mpr (pts_ne_own x i y hy))

/-- A nonzero vector is its norm times its direction. -/
theorem norm_smul_unitV {y : P} (hy : y ≠ 0) : y = ‖y‖ • unitV y := by
  rw [unitV, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]

/-- What `IsOut` says in numbers: with `s = sin (θ/2)` every seen direction is at least `s` on the
inner side; for `c = 1` the robot is strictly between two seen directions. -/
theorem isOut_facts {v : GView} (hD : ∀ d ∈ v.dirs, ‖d‖ = 1) {u : P} {c : ℝ} (h : v.IsOut u c) :
    0 ≤ c ∧ c ≤ 1 ∧ (∃ s, 0 ≤ s ∧ s ^ 2 + c ^ 2 = 1 ∧ ∀ d ∈ v.dirs, inner ℝ d u ≤ -s) ∧
      (c = 1 → ∃ e ∈ v.dirs, -e ∈ v.dirs ∧ inner ℝ e u = 0) := by
  obtain ⟨hu, -, e, he, f, hf, hef, hmax, hle, hc, hone⟩ := h
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hmain : (∃ s, 0 ≤ s ∧ s ^ 2 + c ^ 2 = 1 ∧ ∀ d ∈ v.dirs, inner ℝ d u ≤ -s) ∧
      (c = 1 → ∃ e ∈ v.dirs, -e ∈ v.dirs ∧ inner ℝ e u = 0) := by
    by_cases h : e = f
    · obtain ⟨h1, h2⟩ := hone h
      have hc' : c = 0 := by rw [hc, h, sub_self, norm_zero, zero_div]
      refine ⟨⟨1, zero_le_one, by rw [hc']; norm_num, fun d hd => ?_⟩,
        fun h3 => by rw [hc'] at h3; norm_num at h3⟩
      rw [h1, Finset.mem_singleton] at hd
      rw [hd, h2, inner_neg_right, real_inner_self_eq_norm_sq, hD e he]; norm_num
    · have h1 := fr_norm hu e
      have h2 := fr_norm hu f
      have h3 := fr_norm hu (e - f)
      have h4 := fr_norm hu (e + f)
      rw [hD e he] at h1
      rw [hD f hf, ← hef] at h2
      rw [inner_sub_left, hef, sub_self, cross_sub_r] at h3
      rw [inner_add_left, cross_add_r, ← hef] at h4
      have hne : cross u e - cross u f ≠ 0 := by
        intro h0
        rw [h0] at h3
        have : ‖e - f‖ = 0 := by nlinarith [norm_nonneg (e - f)]
        exact h (sub_eq_zero.mp (norm_eq_zero.mp this))
      have hopp : cross u e + cross u f = 0 := by
        have : (cross u e - cross u f) * (cross u e + cross u f) = 0 := by
          linear_combination h2 - h1
        exact (mul_eq_zero.mp this).resolve_left hne
      have hcf : cross u f = -cross u e := by linarith
      have hc2 : c ^ 2 = cross u e ^ 2 := by
        rw [hc, div_pow, h3, hcf]; ring
      refine ⟨⟨-inner ℝ e u, by linarith, by rw [hc2]; linarith,
        fun d hd => by rw [neg_neg]; exact hmax d hd⟩, fun hc1 => ?_⟩
      have h0 : inner ℝ e u = 0 := by
        rw [hc1] at hc2
        have : inner ℝ e u ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      refine ⟨e, he, ?_, h0⟩
      rw [h0, hopp] at h4
      have h5 : ‖e + f‖ = 0 := by nlinarith [norm_nonneg (e + f)]
      have h6 : f = -e := (neg_eq_of_add_eq_zero_right (norm_eq_zero.mp h5)).symm
      rw [← h6]; exact hf
  obtain ⟨⟨s, hs0, hs, hs'⟩, h2⟩ := hmain
  exact ⟨hc0, by nlinarith [sq_nonneg s], ⟨s, hs0, hs, hs'⟩, h2⟩

/-- The two extreme unit directions are the ones nearest to the outward bisector (coordinates). -/
theorem out_key {ca cb A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : A ^ 2 = 1 - ca ^ 2)
    (h2 : B ^ 2 = 1 - cb ^ 2) (hpos : 0 < ca + cb) : 1 + (ca * cb - A * B) ≤ ca + cb := by
  have ha : ca ≤ 1 := by nlinarith [sq_nonneg A]
  have hb : cb ≤ 1 := by nlinarith [sq_nonneg B]
  have hp : 0 ≤ (1 - ca) * (1 - cb) := mul_nonneg (by linarith) (by linarith)
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hsq : ((1 - ca) * (1 - cb)) ^ 2 ≤ (A * B) ^ 2 := by
    have e : (A * B) ^ 2 = ((1 - ca) * (1 - cb)) * ((1 + ca) * (1 + cb)) := by
      rw [mul_pow, h1, h2]; ring
    rw [e, sq]
    apply mul_le_mul_of_nonneg_left _ hp
    nlinarith
  have := le_of_abs_le (abs_le_of_sq_le_sq hsq hAB)
  linarith

/-- If all seen directions lie in an open half-plane, rule B applies. -/
theorem bd_of_open (v : GView) (hD1 : ∀ d ∈ v.dirs, ‖d‖ = 1) (hne : v.dirs.Nonempty) (w : P)
    (hw : ∀ d ∈ v.dirs, 0 < inner ℝ d w) : v.Bd := by
  classical
  obtain ⟨d₀, hd₀⟩ := hne
  have hww : 0 < inner ℝ w w := by
    rw [real_inner_self_eq_norm_sq]
    have hw0 : w ≠ 0 := by
      intro h
      have := hw d₀ hd₀
      rw [h, inner_zero_right] at this
      exact lt_irrefl _ this
    have := norm_pos_iff.mpr hw0
    positivity
  set g : P → ℝ := fun d => cross w d / inner ℝ d w with hg
  have hrel : ∀ e ∈ v.dirs, ∀ d ∈ v.dirs,
      cross e d * inner ℝ w w = inner ℝ e w * inner ℝ d w * (g d - g e) := by
    intro e he d hd
    rw [sf_cross_frame]
    have h1 := hw e he
    have h2 := hw d hd
    simp only [hg]
    field_simp
  have hge : ∀ e ∈ v.dirs, ∀ d ∈ v.dirs, g e ≤ g d → 0 ≤ cross e d := by
    intro e he d hd hle
    have h := hrel e he d hd
    have : 0 ≤ cross e d * inner ℝ w w := by
      rw [h]; exact mul_nonneg (mul_pos (hw e he) (hw d hd)).le (sub_nonneg.mpr hle)
    exact nonneg_of_mul_nonneg_left this hww
  obtain ⟨a, haD, hamin⟩ := v.dirs.exists_min_image g ⟨d₀, hd₀⟩
  obtain ⟨b, hbD, hbmax⟩ := v.dirs.exists_max_image g ⟨d₀, hd₀⟩
  have ha1 := hD1 a haD
  have hb1 := hD1 b hbD
  have hs0 : a + b ≠ 0 := by
    intro h
    have h1 := hw a haD
    have h2 := hw b hbD
    have : inner ℝ (a + b) w = 0 := by rw [h, inner_zero_left]
    rw [inner_add_left] at this; linarith
  have hN : 0 < ‖a + b‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hs0)
  have haa : inner ℝ a (a + b) = 1 + inner ℝ a b := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, ha1]; norm_num
  have hbb : inner ℝ b (a + b) = 1 + inner ℝ a b := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hb1, real_inner_comm]; norm_num [add_comm]
  have hapos : 0 < 1 + inner ℝ a b := by
    have h : inner ℝ (a + b) (a + b) = 2 * (1 + inner ℝ a b) := by
      rw [inner_add_left, haa, hbb]; ring
    rw [real_inner_self_eq_norm_sq] at h
    have := norm_pos_iff.mpr hs0
    nlinarith [sq_pos_of_pos this]
  have hu : ∀ d : P, inner ℝ d (-unitV (a + b)) = -(‖a + b‖⁻¹ * inner ℝ d (a + b)) := by
    intro d; rw [inner_neg_right, unitV, real_inner_smul_right]
  have hkey : ∀ d ∈ v.dirs, 1 + inner ℝ a b ≤ inner ℝ d (a + b) := by
    intro d hd
    have hd1 := hD1 d hd
    have hA := hge a haD d hd (hamin d hd)
    have hB := hge d hd b hbD (hbmax d hd)
    have hk := sf_key (a.ofLp 0) (a.ofLp 1) (b.ofLp 0) (b.ofLp 1) (d.ofLp 0) (d.ofLp 1)
      (w.ofLp 0) (w.ofLp 1) (sf_unit a ha1) (sf_unit b hb1) (sf_unit d hd1)
      (by rw [← inner_coord]; exact hw a haD) (by rw [← inner_coord]; exact hw b hbD)
      (by rw [← inner_coord]; exact hw d hd) (hge a haD b hbD (hamin b hbD)) hA hB
    rw [← inner_coord, ← inner_coord] at hk
    have hanti : cross d a = -cross a d := by simp only [cross]; ring
    have h1 := fr_norm hd1 a
    have h2 := fr_norm hd1 b
    rw [ha1, hanti] at h1
    rw [hb1] at h2
    have h3 := fr_inner hd1 a b
    rw [hanti] at h3
    have h4 := out_key hA hB (by linarith : cross a d ^ 2 = 1 - inner ℝ a d ^ 2)
      (by linarith : cross d b ^ 2 = 1 - inner ℝ b d ^ 2) hk
    rw [h3, inner_add_right, real_inner_comm a d, real_inner_comm b d]
    linarith
  refine ⟨-unitV (a + b), ‖a - b‖ / 2, ?_, ⟨a, haD, ?_⟩, a, haD, b, hbD, ?_, ?_, ?_, rfl, ?_⟩
  · rw [norm_neg]; exact sf_unitV_norm hs0
  · rw [hu, haa]; have := mul_pos hN hapos; linarith
  · rw [hu, hu, haa, hbb]
  · intro d hd
    rw [hu, hu, haa]
    have := mul_le_mul_of_nonneg_left (hkey d hd) hN.le
    linarith
  · rw [hu, haa]; have := mul_pos hN hapos; linarith
  · intro hab
    subst hab
    constructor
    · ext d
      rw [Finset.mem_singleton]
      refine ⟨fun hd => ?_, fun h => h ▸ haD⟩
      have h1 := hge a haD d hd (hamin d hd)
      have h2 := hge d hd a hbD (hbmax d hd)
      have hanti : cross d a = -cross a d := by simp only [cross]; ring
      exact (sf_eq_of_par ha1 (hD1 d hd) (by linarith) (hw a haD) (hw d hd)).symm
    · have e : a + a = (2 : ℝ) • a := (two_smul ℝ a).symm
      rw [e, unitV, norm_smul, ha1, smul_smul]; norm_num

/-- If all seen directions lie in a closed half-plane, and not all on its border, rule B applies. -/
theorem bd_of_half (v : GView) (hD1 : ∀ d ∈ v.dirs, ‖d‖ = 1) (u : P)
    (hu : ∀ d ∈ v.dirs, inner ℝ d u ≤ 0) (hneg : ∃ d ∈ v.dirs, inner ℝ d u < 0) : v.Bd := by
  classical
  obtain ⟨d₀, hd₀, hd₀'⟩ := hneg
  have hu0 : u ≠ 0 := by
    intro h; rw [h, inner_zero_right] at hd₀'; exact lt_irrefl _ hd₀'
  have hN : 0 < ‖u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hu0)
  by_cases hA : ∃ e ∈ v.dirs, inner ℝ e u = 0 ∧ -e ∈ v.dirs
  · obtain ⟨e, he, heu, hne⟩ := hA
    have hz : inner ℝ e (unitV u) = 0 := by rw [unitV, real_inner_smul_right, heu, mul_zero]
    refine ⟨unitV u, ‖e - -e‖ / 2, sf_unitV_norm hu0, ⟨d₀, hd₀, ?_⟩, e, he, -e, hne, ?_, ?_, hz.le,
      rfl, ?_⟩
    · rw [unitV, real_inner_smul_right]; nlinarith
    · rw [inner_neg_left, hz, neg_zero]
    · intro d hd
      rw [hz, unitV, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hN.le (hu d hd)
    · intro h
      exfalso
      have h1 := congrArg (fun z => inner ℝ e z) h
      simp only [inner_neg_right, real_inner_self_eq_norm_sq, hD1 e he] at h1
      norm_num at h1
  · push Not at hA
    by_cases hB : ∃ e ∈ v.dirs, inner ℝ e u = 0
    · obtain ⟨e, he, heu⟩ := hB
      have he1 := hD1 e he
      obtain ⟨m, hm, hmin⟩ := (v.dirs.filter (fun d => inner ℝ d u < 0)).exists_min_image
        (fun d => -inner ℝ d u) ⟨d₀, Finset.mem_filter.mpr ⟨hd₀, hd₀'⟩⟩
      have hm' := (Finset.mem_filter.mp hm).2
      refine bd_of_open v hD1 ⟨d₀, hd₀⟩ (-u + (-inner ℝ m u / 2) • e) fun d hd => ?_
      rw [inner_add_right, inner_neg_right, real_inner_smul_right]
      have hd1 := hD1 d hd
      have hcs := abs_le.mp (abs_real_inner_le_norm d e)
      rw [hd1, he1] at hcs
      rcases (hu d hd).lt_or_eq with h | h
      · have := hmin d (Finset.mem_filter.mpr ⟨hd, h⟩)
        nlinarith [hcs.1]
      · -- `d` is perpendicular to `u`, hence `d = e`
        have hde : d = e := by
          by_contra hne
          have hu1 := sf_unitV_norm hu0
          have z1 : inner ℝ d (unitV u) = 0 := by rw [unitV, real_inner_smul_right, h, mul_zero]
          have z2 : inner ℝ e (unitV u) = 0 := by rw [unitV, real_inner_smul_right, heu, mul_zero]
          have n1 := fr_norm hu1 d
          have n2 := fr_norm hu1 e
          rw [hd1, z1] at n1
          rw [he1, z2] at n2
          have h3 : (cross (unitV u) d - cross (unitV u) e) *
              (cross (unitV u) d + cross (unitV u) e) = 0 := by linear_combination n2 - n1
          rcases mul_eq_zero.mp h3 with h4 | h4
          · have n3 := fr_norm hu1 (d - e)
            rw [inner_sub_left, z1, z2, cross_sub_r, h4] at n3
            have : ‖d - e‖ = 0 := by nlinarith [norm_nonneg (d - e)]
            exact hne (sub_eq_zero.mp (norm_eq_zero.mp this))
          · have n3 := fr_norm hu1 (e + d)
            rw [inner_add_left, z1, z2, cross_add_r, add_comm (cross _ e), h4] at n3
            have : ‖e + d‖ = 0 := by nlinarith [norm_nonneg (e + d)]
            have h6 : d = -e := (neg_eq_of_add_eq_zero_right (norm_eq_zero.mp this)).symm
            exact hA e he heu (h6 ▸ hd)
        rw [h, hde, real_inner_self_eq_norm_sq, he1]
        nlinarith
    · push Not at hB
      refine bd_of_open v hD1 ⟨d₀, hd₀⟩ (-u) fun d hd => ?_
      rw [inner_neg_right]
      have := lt_of_le_of_ne (hu d hd) (hB d hd)
      linarith

/-- Two robots of a fat configuration have different centres. -/
theorem fat_ne {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) {i j : Fin k} (h : j ≠ i) :
    (x j).1 - (x i).1 ≠ 0 := by
  intro h0
  have := hc j i h
  simp only [pos, dist_eq_norm, h0, norm_zero] at this
  norm_num at this

/-- The direction of a seen robot is a seen direction. -/
theorem dir_mem {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) {i j : Fin k} (h : j ≠ i)
    (hs : SeesFatBoundary (pos x) i j) : unitV ((x j).1 - (x i).1) ∈ (gview x i).dirs := by
  classical
  exact Finset.mem_image_of_mem (fun y => unitV (y - (gview x i).own))
    (mem_pts_of_sees x i j h (sub_ne_zero.mp (fat_ne x hc h)) hs)

/-- A seen direction is the direction of a seen robot. -/
theorem sees_of_dir {k : ℕ} (x : LConf k) (i : Fin k) {d : P} (hd : d ∈ (gview x i).dirs) :
    ∃ j, j ≠ i ∧ SeesFatBoundary (pos x) i j ∧ d = unitV ((x j).1 - (x i).1) := by
  classical
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j, hji, hs, rfl⟩ := sees_of_mem_seen x i hm
  exact ⟨j, hji, hs, rfl⟩

/-- **Rule B reads the true hull**: the bounds of `isOut_facts` hold for every robot, seen or
hidden (V-cone). -/
theorem out_all {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (i : Fin k) {u : P} {c : ℝ}
    (h : (gview x i).IsOut u c) : ∃ s, 0 ≤ s ∧ s ^ 2 + c ^ 2 = 1 ∧
      ∀ j, j ≠ i → inner ℝ ((x j).1 - (x i).1) u ≤ -s * ‖(x j).1 - (x i).1‖ := by
  obtain ⟨-, -, ⟨s, hs0, hs, hdir⟩, -⟩ := isOut_facts (dirs_unit x i) h
  refine ⟨s, hs0, hs, ?_⟩
  have hsee : ∀ j, j ≠ i → SeesFatBoundary (pos x) i j →
      inner ℝ ((x j).1 - (x i).1) u ≤ -s * ‖(x j).1 - (x i).1‖ := by
    intro j hj hv
    have h1 := hdir _ (dir_mem x hc hj hv)
    have hne := fat_ne x hc hj
    have hN := norm_pos_iff.mpr hne
    calc inner ℝ ((x j).1 - (x i).1) u
        = ‖(x j).1 - (x i).1‖ * inner ℝ (unitV ((x j).1 - (x i).1)) u := by
          conv_lhs => rw [norm_smul_unitV hne]
          rw [real_inner_smul_left]
      _ ≤ -s * ‖(x j).1 - (x i).1‖ := by nlinarith
  intro j hj
  by_cases hv : SeesFatBoundary (pos x) i j
  · exact hsee j hj hv
  · obtain ⟨a, b, hai, hbi, hsa, hsb, p, q, hp, hq, heq⟩ :=
      Swept.hidden_in_visible_cone (pos x) hc i j (Ne.symm hj) hv
    have e : (x j).1 - (x i).1 = p • ((x a).1 - (x i).1) + q • ((x b).1 - (x i).1) := heq
    have h1 := mul_le_mul_of_nonneg_left (hsee a hai hsa) hp
    have h2 := mul_le_mul_of_nonneg_left (hsee b hbi hsb) hq
    have h3 : ‖(x j).1 - (x i).1‖ ≤ p * ‖(x a).1 - (x i).1‖ + q * ‖(x b).1 - (x i).1‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
    have h4 := mul_le_mul_of_nonneg_left h3 hs0
    have h5 : inner ℝ ((x j).1 - (x i).1) u =
        p * inner ℝ ((x a).1 - (x i).1) u + q * inner ℝ ((x b).1 - (x i).1) u := by
      conv_lhs => rw [e]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [h5]; linarith

/-- The move of rule B is at least 2 long. -/
theorem disp_ge (c : ℝ) : 2 ≤ disp c := le_max_left _ _

/-- The exit case of rule X. -/
def ExitCase (v : GView) : Prop :=
  ¬ (v.LineCase ∨ v.MidCase) ∧ ¬ v.Bd ∧ v.light = 0 ∧ ∃ a b n p, v.ExitVia a b n p

/-- The four cases of an allowed move. -/
theorem moves_cases {k : ℕ} (x : LConf k) (i : Fin k) {m : P × Fin 2}
    (hm : m ∈ (gview x i).Moves) :
    (((gview x i).LineCase ∨ (gview x i).MidCase) ∧ ¬ ExitCase (gview x i) ∧ ∃ s : P, ‖s‖ = 1 ∧
      (∀ y ∈ (gview x i).pts, inner ℝ (y - (x i).1) s = 0) ∧ m = ((x i).1 + (2 : ℝ) • s, 1)) ∨
    (¬ ExitCase (gview x i) ∧ ∃ u c, (gview x i).IsOut u c ∧ m = ((x i).1 + disp c • u, 1)) ∨
    (ExitCase (gview x i) ∧ ∃ a b n p, (gview x i).ExitVia a b n p ∧ m = (p + (2 : ℝ) • n, 1)) ∨
    (¬ ExitCase (gview x i) ∧ ¬ (gview x i).Bd ∧ m = x i) := by
  unfold GView.Moves at hm
  split_ifs at hm with h1 h2 h3
  · exact Or.inl ⟨h1, fun h => h.1 h1, hm⟩
  · exact Or.inr (Or.inl ⟨fun h => h.2.1 h2, hm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨h1, h2, h3⟩, hm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨fun h => h3 h.2.2, h2, hm⟩))

/-- **Non-exit moves are away from every robot** (R1 and R0 perpendicular, B outward, stay), in a
fat configuration. -/
theorem away_of_not_exit {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (i : Fin k)
    (m : P × Fin 2) (hm : m ∈ (gview x i).Moves) (hex : ¬ ExitCase (gview x i)) :
    ∀ j, j ≠ i → inner ℝ (m.1 - (x i).1) ((x j).1 - (x i).1) ≤ 0 := by
  rcases moves_cases x i hm with ⟨-, -, s, -, hs, rfl⟩ | ⟨-, u, c, h, rfl⟩ | ⟨h, -⟩ | ⟨-, -, rfl⟩
  · apply away_of_seen x hc i
    intro y hy
    show inner ℝ ((x i).1 + (2 : ℝ) • s - (x i).1) (y - (x i).1) ≤ 0
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm, hs y hy, mul_zero]
  · obtain ⟨s, hs0, -, hall⟩ := out_all x hc i h
    intro j hj
    show inner ℝ ((x i).1 + disp c • u - (x i).1) ((x j).1 - (x i).1) ≤ 0
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm]
    have h1 := hall j hj
    have h2 := disp_ge c
    have h3 : 0 ≤ s * ‖(x j).1 - (x i).1‖ := mul_nonneg hs0 (norm_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · exact absurd h hex
  · intro j _
    rw [sub_self, inner_zero_left]

/-- **(L-away, one pair)** Two moves each on the non-acute side of the other robot's start keep
every pair of independently chosen swept points at least as far apart as the starts. -/
theorem pair_away {ci di cj dj : P} {r : ℝ} (hs : r ≤ dist ci cj)
    (h1 : inner ℝ (di - ci) (cj - ci) ≤ 0) (h2 : inner ℝ (dj - cj) (ci - cj) ≤ 0) :
    ∀ p ∈ segment ℝ ci di, ∀ q ∈ segment ℝ cj dj, r ≤ dist p q := by
  intro p hp q hq
  rcases le_or_gt r 0 with hr | hr
  · exact hr.trans dist_nonneg
  obtain ⟨a, ⟨ha0, -⟩, rfl⟩ := Swept.seg_param.1 hp
  obtain ⟨b, ⟨hb0, -⟩, rfl⟩ := Swept.seg_param.1 hq
  set u := di - ci
  set w := dj - cj
  set e := cj - ci
  have he : ci - cj = -e := by simp [e]
  rw [he, inner_neg_right] at h2
  have hkey : ‖e‖ ^ 2 ≤ ‖a • u - b • w - e‖ ^ 2 := by
    rw [norm_sub_sq_real (a • u - b • w) e, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left]
    nlinarith [mul_nonneg ha0 (neg_nonneg.2 h1), mul_nonneg hb0 (neg_nonneg.2 h2),
      sq_nonneg ‖a • u - b • w‖]
  have hd : dist (ci + a • u) (cj + b • w) = ‖a • u - b • w - e‖ := by
    rw [dist_eq_norm]
    congr 1
    simp only [e]
    abel
  have hd0 : dist ci cj = ‖e‖ := by rw [dist_comm, dist_eq_norm]
  rw [hd]
  rw [hd0] at hs
  nlinarith [norm_nonneg (a • u - b • w - e), norm_nonneg e]

/-- **Non-exit pairs**: two robots neither of which takes an exit keep distance 2 along all
independently chosen swept points. -/
theorem swept_pair_nonexit {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (y : LConf k)
    (hy : ∀ i, y i ∈ (gview x i).Moves) (i j : Fin k) (hij : i ≠ j)
    (hi : ¬ ExitCase (gview x i)) (hj : ¬ ExitCase (gview x j)) :
    ∀ p ∈ segment ℝ (pos x i) (pos y i), ∀ q ∈ segment ℝ (pos x j) (pos y j), 2 ≤ dist p q :=
  pair_away (hc i j hij) (away_of_not_exit x hc i (y i) (hy i) hi j (Ne.symm hij))
    (away_of_not_exit x hc j (y j) (hy j) hj i hij)

/-! ## Helpers: the invariant of a run -/

/-- **Invariant**: every Red robot is separated from all Off robots by a strip of width `2`: in
some unit direction `w`, every Off centre is at least `2` behind the Red centre. -/
def RedSep {k : ℕ} (x : LConf k) : Prop :=
  ∀ m, (x m).2 = 1 → ∃ w : P, ‖w‖ = 1 ∧ ∀ l, (x l).2 = 0 → inner ℝ ((x l).1 - (x m).1) w ≤ -2

/-- A centre `p` at distance less than `2` from the line through `0` and `d`, projecting into the
segment, is not separated by `2` from both ends. -/
theorem no_sep {p d w : P} (hw : ‖w‖ = 1) (h1 : 0 < inner ℝ p d) (h2 : inner ℝ p d ≤ ‖d‖ ^ 2)
    (h3 : cross d p ^ 2 < 4 * ‖d‖ ^ 2) (ha : 2 ≤ inner ℝ p w)
    (hb : 2 ≤ inner ℝ p w - inner ℝ d w) : False := by
  have e1 : inner ℝ p w * ‖d‖ ^ 2 = inner ℝ p d * inner ℝ d w + cross d p * cross d w := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_coord, cross]
    ring
  have e2 : inner ℝ d w ^ 2 + cross d w ^ 2 = ‖d‖ ^ 2 := by
    have h := sf_unit w hw
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_coord, cross]
    linear_combination (d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2) * h
  set L := ‖d‖ ^ 2
  have hL : 0 < L := by linarith
  have h4 : 2 * L ≤ cross d p * cross d w := by
    nlinarith [mul_nonneg h1.le (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ha)]
  have h5 : cross d w ^ 2 ≤ L := by nlinarith [sq_nonneg (inner ℝ d w)]
  have h6 : (cross d p * cross d w) ^ 2 < 4 * L * L := by
    rw [mul_pow]
    have : cross d p ^ 2 * cross d w ^ 2 ≤ cross d p ^ 2 * L :=
      mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
    nlinarith
  nlinarith

/-! ## Helpers: exit geometry in coordinates

Origin: the exiting robot; `(A, H)`, `(B, H)` the ends of its edge, `(D, H + 2)` the destination,
`τ (D, H + 2)`, `0 ≤ τ ≤ 1`, the path. -/

/-- An affine function without a zero on `[0, 1]` has the same sign at both ends. -/
theorem rk_ivt {a b : ℝ} (h : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → 0 < (a + l * (b - a)) ^ 2) : 0 < a * b := by
  by_contra hab
  push Not at hab
  have h0 := h 0 le_rfl zero_le_one
  have ha : 0 < a ^ 2 := by simpa using h0
  have hd : 0 < a ^ 2 - a * b := by linarith
  have h1 := h (a ^ 2 / (a ^ 2 - a * b)) (by positivity) (by rw [div_le_one hd]; linarith)
  have e : a + a ^ 2 / (a ^ 2 - a * b) * (b - a) = 0 := by
    rw [div_mul_eq_mul_div, add_div' _ _ _ hd.ne', div_eq_zero_iff]; left; ring
  rw [e] at h1; norm_num at h1

/-- On the part of the path beyond the edge, the lateral distance to a point at the height of the
edge that is more than 3 from the path is more than `√5`. -/
theorem rk_lat {A D H τ : ℝ} (h9 : 9 < (A - τ * D) ^ 2 + (H - τ * (H + 2)) ^ 2) (hH : 0 < H)
    (h1 : H ≤ τ * (H + 2)) (h2 : τ ≤ 1) : 5 < (A - τ * D) ^ 2 := by
  have h3 : τ * (H + 2) ≤ H + 2 := by nlinarith
  nlinarith

/-- The part of the path beyond the edge stays on the inner side of an end of the edge. -/
theorem rk_band {A D H : ℝ} (hH : 0 < H) (hAD : A ≤ D)
    (hcl : ∀ τ, 0 ≤ τ → τ ≤ 1 → 9 < (A - τ * D) ^ 2 + (H - τ * (H + 2)) ^ 2) {τ : ℝ}
    (h1 : H ≤ τ * (H + 2)) (h2 : τ ≤ 1) : A < τ * D := by
  have h0 : 0 ≤ τ := by
    by_contra h; push Not at h; nlinarith
  have key := rk_ivt (a := A - τ * D) (b := A - D) (fun l hl0 hl1 => by
    have e : A - τ * D + l * (A - D - (A - τ * D)) = A - (τ + l * (1 - τ)) * D := by ring
    rw [e]
    have g1 : 0 ≤ l * (1 - τ) := mul_nonneg hl0 (by linarith)
    have g2 : τ + l * (1 - τ) ≤ 1 := by nlinarith
    have := rk_lat (hcl _ (by linarith) g2) hH (by nlinarith) g2
    linarith)
  by_contra h
  push Not at h
  nlinarith

/-- **Wedge**: the blocker of a hidden robot `J` not below the edge, on the side of the path, is in
the cone between the path and `J`, off the path. -/
theorem rk_wedge {Jt Jn Mt Mn D H q : ℝ} (hq : q = 1 ∨ q = -1) (hH : 0 < H) (hJn : H ≤ Jn)
    (hδ : 0 < Jt * D + Jn * (H + 2)) (hside : 0 ≤ q * (Jt * (H + 2) - Jn * D))
    (h1 : 0 < Mt * Jt + Mn * Jn)
    (h3 : 0 ≤ q * (Jt * Mn - Jn * Mt)) (h4 : (Jt * Mn - Jn * Mt) ^ 2 < 4 * (Jt ^ 2 + Jn ^ 2))
    (hlow : Mn ≤ H)
    (hcl : ∀ τ, 0 ≤ τ → τ ≤ 1 → 9 < (Mt - τ * D) ^ 2 + (Mn - τ * (H + 2)) ^ 2) :
    ∃ α ν, 0 ≤ α ∧ 0 < ν ∧ Mt = α * D + ν * Jt ∧ Mn = α * (H + 2) + ν * Jn := by
  have hq2 : q ^ 2 = 1 := by rcases hq with rfl | rfl <;> norm_num
  set R := Jt ^ 2 + Jn ^ 2 with hR
  have hRp : 0 < R := by have : 0 < Jn := by linarith
                         positivity
  set dX := Jt * D + Jn * (H + 2) with hdX
  set mX := Mt * Jt + Mn * Jn with hmX
  set dY := q * (Jt * (H + 2) - Jn * D) with hdY
  set mY := q * (Jt * Mn - Jn * Mt) with hmY
  have hmY2 : mY ^ 2 < 4 * R := by rw [hmY, mul_pow, hq2, one_mul]; exact h4
  -- norm identity in the frame of `J`
  have hnorm : ∀ τ, ((Mt - τ * D) ^ 2 + (Mn - τ * (H + 2)) ^ 2) * R =
      (mX - τ * dX) ^ 2 + (mY - τ * dY) ^ 2 := by
    intro τ
    have e : (mY - τ * dY) ^ 2 =
        q ^ 2 * (Jt * Mn - Jn * Mt - τ * (Jt * (H + 2) - Jn * D)) ^ 2 := by
      rw [hmY, hdY]; ring
    rw [e, hq2, hR, hmX, hdX]; ring
  rcases lt_or_ge 0 (dX * mY - dY * mX) with hbey | hin
  · exfalso
    have hmY0 : 0 < mY := by
      by_contra h; push Not at h
      have : mY = 0 := le_antisymm h h3
      rw [this] at hbey
      nlinarith [mul_nonneg hside h1.le]
    rcases le_or_gt mX dX with hle | hgt
    · have hτ0 : 0 ≤ mX / dX := by positivity
      have hτ1 : mX / dX ≤ 1 := by rw [div_le_one hδ]; exact hle
      have h9 := mul_lt_mul_of_pos_right (hcl _ hτ0 hτ1) hRp
      rw [hnorm] at h9
      have e1 : mX - mX / dX * dX = 0 := by field_simp; ring
      have e2 : 0 ≤ mY - mX / dX * dY := by
        have : mY - mX / dX * dY = (dX * mY - dY * mX) / dX := by field_simp
        rw [this]; positivity
      have e3 : 0 ≤ mX / dX * dY := mul_nonneg hτ0 hside
      rw [e1] at h9
      have e4 := pow_le_pow_left₀ e2 (by linarith : mY - mX / dX * dY ≤ mY) 2
      linarith
    · have hZ : 0 < mY - dY := by
        have : dX * dY ≤ mX * dY := mul_le_mul_of_nonneg_right hgt.le hside
        have h5 : 0 < dX * (mY - dY) := by nlinarith
        exact pos_of_mul_pos_right h5 hδ.le
      have hZ2 : (mY - dY) ^ 2 < 4 * R :=
        lt_of_le_of_lt (pow_le_pow_left₀ hZ.le (by linarith : mY - dY ≤ mY) 2) hmY2
      have e : (Mn - (H + 2)) * R = (mX - dX) * Jn + (mY - dY) * (q * Jt) := by
        have : (mY - dY) * (q * Jt) =
            q ^ 2 * ((Jt * Mn - Jn * Mt - (Jt * (H + 2) - Jn * D)) * Jt) := by
          rw [hmY, hdY]; ring
        rw [this, hq2, hR, hmX, hdX]; ring
      have h5 : (Mn - (H + 2)) * R ≤ -2 * R := mul_le_mul_of_nonneg_right (by linarith) hRp.le
      have h6 : 0 ≤ (mX - dX) * Jn := mul_nonneg (by linarith) (by linarith)
      have h7 : 2 * R ≤ -((mY - dY) * (q * Jt)) := by linarith
      have h8 : (2 * R) ^ 2 ≤ ((mY - dY) * (q * Jt)) ^ 2 := by
        rw [← neg_sq ((mY - dY) * (q * Jt))]
        exact pow_le_pow_left₀ (by positivity) h7 2
      have h10 : ((mY - dY) * (q * Jt)) ^ 2 = (mY - dY) ^ 2 * Jt ^ 2 := by
        rw [mul_pow, mul_pow, hq2, one_mul]
      have h11 : (mY - dY) ^ 2 * Jt ^ 2 ≤ (mY - dY) ^ 2 * R :=
        mul_le_mul_of_nonneg_left (by rw [hR]; nlinarith [sq_nonneg Jn]) (sq_nonneg _)
      have h12 : (mY - dY) ^ 2 * R < 4 * R * R := mul_lt_mul_of_pos_right hZ2 hRp
      have h13 : (2 * R) ^ 2 = 4 * R * R := by ring
      linarith
  · rcases eq_or_lt_of_le hside with h0 | hpos
    · -- the path runs along `J`
      have h0' : dY = 0 := h0.symm
      have hm0 : mY = 0 := by
        rw [h0', zero_mul, sub_zero] at hin
        by_contra h
        have : 0 < mY := lt_of_le_of_ne h3 (Ne.symm h)
        nlinarith [mul_pos hδ this]
      have hc : Jt * Mn - Jn * Mt = 0 := by
        rcases hq with h | h <;> rw [hmY, h] at hm0 <;> linarith
      refine ⟨0, mX / R, le_rfl, by positivity, ?_, ?_⟩
      · rw [zero_mul, zero_add, eq_comm, div_mul_eq_mul_div, div_eq_iff hRp.ne', hmX, hR]
        linear_combination Jn * hc
      · rw [zero_mul, zero_add, eq_comm, div_mul_eq_mul_div, div_eq_iff hRp.ne', hmX, hR]
        linear_combination (-Jt) * hc
    · have hs : dY ≠ 0 := hpos.ne'
      set ν := q * ((H + 2) * Mt - D * Mn) / dY with hν
      have hdet : (dX * mY - dY * mX) = R * (q * (D * Mn - (H + 2) * Mt)) := by
        rw [hdX, hmY, hdY, hmX, hR]; ring
      have hν0 : 0 ≤ ν := by
        rw [hdet] at hin
        have : q * (D * Mn - (H + 2) * Mt) ≤ 0 := by
          by_contra h; push Not at h
          have := mul_pos hRp h; linarith
        exact div_nonneg (by linarith) hpos.le
      have ha0 : 0 ≤ mY / dY := div_nonneg h3 hpos.le
      have et : Mt = mY / dY * D + ν * Jt := by
        rw [hν, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hs, hmY, hdY]; ring
      have en : Mn = mY / dY * (H + 2) + ν * Jn := by
        rw [hν, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hs, hmY, hdY]; ring
      refine ⟨mY / dY, ν, ha0, lt_of_le_of_ne hν0 (fun h => ?_), et, en⟩
      rw [← h, zero_mul, add_zero] at et en
      have h1' : mY / dY ≤ 1 := by
        by_contra h; push Not at h; nlinarith
      have := hcl _ ha0 h1'
      rw [et, en] at this
      norm_num at this

/-- **Hidden Red robots are far from the path**: if a Red blocker of `J` on the side of the path is
more than 3 from the path, then `J` is at least `√5` from it. -/
theorem rk_far {Jt Jn Mt Mn D E q τ : ℝ} (hq : q = 1 ∨ q = -1) (hR0 : 0 < Jt ^ 2 + Jn ^ 2)
    (hside : 0 ≤ q * (Jt * E - Jn * D))
    (h1 : 0 < Mt * Jt + Mn * Jn) (h2 : Mt * Jt + Mn * Jn ≤ Jt ^ 2 + Jn ^ 2)
    (h3 : 0 ≤ q * (Jt * Mn - Jn * Mt)) (h4 : (Jt * Mn - Jn * Mt) ^ 2 < 4 * (Jt ^ 2 + Jn ^ 2))
    (hcl : ∀ τ, 0 ≤ τ → τ ≤ 1 → 9 < (Mt - τ * D) ^ 2 + (Mn - τ * E) ^ 2)
    (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1) : 5 ≤ (Jt - τ * D) ^ 2 + (Jn - τ * E) ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hq2 : q ^ 2 = 1 := by rcases hq with rfl | rfl <;> norm_num
  set R := Jt ^ 2 + Jn ^ 2 with hR
  set dX := Jt * D + Jn * E with hdX
  set mX := Mt * Jt + Mn * Jn with hmX
  set dY := q * (Jt * E - Jn * D) with hdY
  set mY := q * (Jt * Mn - Jn * Mt) with hmY
  have hmY2 : mY ^ 2 < 4 * R := by rw [hmY, mul_pow, hq2, one_mul]; exact h4
  have hnorm : ∀ τ, ((Mt - τ * D) ^ 2 + (Mn - τ * E) ^ 2) * R =
      (mX - τ * dX) ^ 2 + (mY - τ * dY) ^ 2 := by
    intro τ
    have e : (mY - τ * dY) ^ 2 =
        q ^ 2 * (Jt * Mn - Jn * Mt - τ * (Jt * E - Jn * D)) ^ 2 := by
      rw [hmY, hdY]; ring
    rw [e, hq2, hR, hmX, hdX]; ring
  have hJ : (R - τ * dX) ^ 2 + (τ * dY) ^ 2 < 5 * R := by
    have e : ((Jt - τ * D) ^ 2 + (Jn - τ * E) ^ 2) * R = (R - τ * dX) ^ 2 + (τ * dY) ^ 2 := by
      have : (τ * dY) ^ 2 = q ^ 2 * (τ * (Jt * E - Jn * D)) ^ 2 := by rw [hdY]; ring
      rw [this, hq2, hR, hdX]; ring
    rw [← e]; exact mul_lt_mul_of_pos_right hlt hR0
  have hyY : 0 ≤ τ * dY := mul_nonneg ht0 hside
  rcases le_or_gt mX (τ * dX) with hle | hgt
  · have hyX : 0 < τ * dX := lt_of_lt_of_le h1 hle
    set l := mX / (τ * dX) with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by rw [hl, div_le_one hyX]; exact hle
    have h9 := mul_lt_mul_of_pos_right (hcl (l * τ) (mul_nonneg hl0 ht0)
      ((mul_le_of_le_one_left ht0 hl1).trans ht1)) hR0
    rw [hnorm] at h9
    have e1 : mX - l * τ * dX = 0 := by
      rw [mul_assoc, hl, div_mul_cancel₀ _ hyX.ne', sub_self]
    have e2 : l * τ * dY ≤ τ * dY := by
      rw [mul_assoc]; exact mul_le_of_le_one_left hyY hl1
    have e3 : 0 ≤ l * τ * dY := by rw [mul_assoc]; exact mul_nonneg hl0 hyY
    rw [e1] at h9
    rcases le_total mY (l * τ * dY) with h | h
    · nlinarith [sq_nonneg (R - τ * dX)]
    · nlinarith
  · have h9 := mul_lt_mul_of_pos_right (hcl τ ht0 ht1) hR0
    rw [hnorm] at h9
    have e1 : (mX - τ * dX) ^ 2 ≤ (R - τ * dX) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rcases le_total mY (τ * dY) with h | h
    · nlinarith
    · nlinarith [mul_nonneg hyY (sub_nonneg.2 h)]

/-- A Red robot moving along the edge line, hidden behind a Red robot of that line that is more
than 3 from the path, stays laterally at least 2 from the path beyond the edge. -/
theorem rk_line {Jt Mt D H μ ν τ : ℝ} (hH : 0 < H) (hμ : 0 ≤ μ) (hν : 0 < ν) (hs : μ + ν = 1)
    (hM : Mt = μ * (H / (H + 2) * D) + ν * Jt) (h1 : H ≤ τ * (H + 2)) (h2 : τ ≤ 1)
    (hcl : ∀ τ, 0 ≤ τ → τ ≤ 1 → 9 < (Mt - τ * D) ^ 2 + (H - τ * (H + 2)) ^ 2) :
    4 ≤ (Jt - τ * D) ^ 2 := by
  set κ := H / (H + 2) with hκ
  have hκE : κ * (H + 2) = H := by rw [hκ]; field_simp
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκτ : κ ≤ τ := by
    by_contra h; push Not at h; nlinarith
  have h5 : ∀ s, κ ≤ s → s ≤ 1 → 5 < (Mt - s * D) ^ 2 := fun s hs1 hs2 =>
    rk_lat (hcl s (by linarith) hs2) hH (by nlinarith) hs2
  have hsgn := rk_ivt (a := Mt - κ * D) (b := Mt - τ * D) (fun l hl0 hl1 => by
    have e : Mt - κ * D + l * (Mt - τ * D - (Mt - κ * D)) = Mt - (κ + l * (τ - κ)) * D := by ring
    rw [e]
    have g1 : 0 ≤ l * (τ - κ) := mul_nonneg hl0 (by linarith)
    have g2 : l * (τ - κ) ≤ τ - κ := mul_le_of_le_one_left (by linarith) hl1
    have := h5 (κ + l * (τ - κ)) (by linarith) (by linarith)
    linarith)
  have hτ5 := h5 τ hκτ h2
  have e1 : Mt - κ * D = ν * (Jt - κ * D) := by rw [hM]; linear_combination (κ * D) * hs
  have e2 : Jt - Mt = μ * (Jt - κ * D) := by rw [hM]; linear_combination (-Jt) * hs
  have h6 : 0 < (Jt - κ * D) * (Mt - τ * D) := by
    rw [e1, mul_assoc] at hsgn; exact pos_of_mul_pos_right hsgn hν.le
  have h7 : 0 ≤ (Jt - Mt) * (Mt - τ * D) := by rw [e2, mul_assoc]; exact mul_nonneg hμ h6.le
  nlinarith [sq_nonneg (Jt - Mt)]

/-- **Exit against a Red robot** (coordinates): `(Jt, Jn)` the Red robot, `(ut, un)` its outward
direction, `s` the length moved so far, `τ` the parameter on the path. -/
theorem rk_red {A B D H Jt Jn ut un s τ : ℝ} (hu : ut ^ 2 + un ^ 2 = 1) (hH : 0 < H) (hs : 0 ≤ s)
    (hAB : A < B) (ht0 : 0 ≤ τ) (hA : (A - Jt) * ut + (H - Jn) * un ≤ 0)
    (hB : (B - Jt) * ut + (H - Jn) * un ≤ 0) (ho : -(Jt * ut) - Jn * un ≤ 0) (hlow : Jn ≤ H)
    (hκA : A < H / (H + 2) * D) (hκB : H / (H + 2) * D < B)
    (hfar : 5 ≤ (Jt - τ * D) ^ 2 + (Jn - τ * (H + 2)) ^ 2)
    (hbA : H ≤ τ * (H + 2) → A < τ * D ∧ 5 < (A - τ * D) ^ 2)
    (hbB : H ≤ τ * (H + 2) → τ * D < B ∧ 5 < (B - τ * D) ^ 2)
    (hline : Jn = H → A < Jt → Jt < B → H ≤ τ * (H + 2) → 4 ≤ (Jt - τ * D) ^ 2) :
    4 ≤ (τ * D - Jt - s * ut) ^ 2 + (τ * (H + 2) - Jn - s * un) ^ 2 := by
  have hval : ∀ X, A ≤ X → X ≤ B → (X - Jt) * ut + (H - Jn) * un ≤ 0 := by
    intro X h1 h2
    have e : (B - A) * ((X - Jt) * ut + (H - Jn) * un) =
        (B - X) * ((A - Jt) * ut + (H - Jn) * un) + (X - A) * ((B - Jt) * ut + (H - Jn) * un) := by
      ring
    have h3 := mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 hA)
    have h4 := mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hB)
    by_contra h
    push Not at h
    have := mul_pos (sub_pos.2 hAB) h
    linarith
  rcases le_or_gt ((τ * D - Jt) * ut + (τ * (H + 2) - Jn) * un) 0 with hin | hout
  · have e : (τ * D - Jt - s * ut) ^ 2 + (τ * (H + 2) - Jn - s * un) ^ 2 =
        (Jt - τ * D) ^ 2 + (Jn - τ * (H + 2)) ^ 2 + s ^ 2 * (ut ^ 2 + un ^ 2) -
          2 * (s * ((τ * D - Jt) * ut + (τ * (H + 2) - Jn) * un)) := by ring
    rw [e, hu]
    have := mul_nonneg hs (neg_nonneg.2 hin)
    nlinarith [sq_nonneg s]
  · have hE : 0 < H + 2 := by linarith
    have hbey : H < τ * (H + 2) := by
      by_contra h
      push Not at h
      have h1 := hval _ hκA.le hκB.le
      set l := τ * (H + 2) / H with hl
      have hl0 : 0 ≤ l := by positivity
      have hl1 : l ≤ 1 := by rw [hl, div_le_one hH]; exact h
      have e1 : l * (H / (H + 2) * D) = τ * D := by rw [hl]; field_simp
      have e2 : l * H = τ * (H + 2) := by rw [hl]; field_simp
      have e : (τ * D - Jt) * ut + (τ * (H + 2) - Jn) * un =
          l * ((H / (H + 2) * D - Jt) * ut + (H - Jn) * un) +
            (1 - l) * (-(Jt * ut) - Jn * un) := by
        rw [← e1, ← e2]; ring
      have h2 := mul_nonneg hl0 (neg_nonneg.2 h1)
      have h3 := mul_nonneg (sub_nonneg.2 hl1) (neg_nonneg.2 ho)
      linarith
    obtain ⟨a1, a2⟩ := hbA hbey.le
    obtain ⟨b1, b2⟩ := hbB hbey.le
    have hun : 0 < un := by
      have h1 := hval _ a1.le b1.le
      have : 0 < (τ * (H + 2) - H) * un := by linarith
      exact pos_of_mul_pos_right this (by linarith)
    have hg : 0 ≤ (H - Jn) * un := mul_nonneg (by linarith) hun.le
    rcases le_or_gt Jt A with hJA | hJA
    · have hut : ut ≤ 0 := by
        by_contra h
        push Not at h
        have := mul_pos (by linarith : 0 < B - Jt) h
        linarith
      have h1 : 0 ≤ s * -ut := mul_nonneg hs (by linarith)
      have h2 : (τ * D - A) ^ 2 ≤ (τ * D - Jt - s * ut) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg (τ * (H + 2) - Jn - s * un)]
    rcases le_or_gt B Jt with hJB | hJB
    · have hut : 0 ≤ ut := by
        by_contra h
        push Not at h
        have := mul_pos_of_neg_of_neg (by linarith : A - Jt < 0) h
        linarith
      have h1 : 0 ≤ s * ut := mul_nonneg hs hut
      have h2 : (B - τ * D) ^ 2 ≤ (-(τ * D - Jt - s * ut)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      rw [neg_sq] at h2
      nlinarith [sq_nonneg (τ * (H + 2) - Jn - s * un)]
    · have hut1 : 0 ≤ ut := by
        by_contra h
        push Not at h
        have := mul_pos_of_neg_of_neg (by linarith : A - Jt < 0) h
        linarith
      have hut2 : ut ≤ 0 := by
        by_contra h
        push Not at h
        have := mul_pos (by linarith : 0 < B - Jt) h
        linarith
      have hut : ut = 0 := le_antisymm hut2 hut1
      have hJn : Jn = H := by
        rw [hut] at hA
        by_contra h
        have h1 : 0 < H - Jn := by
          rcases hlow.lt_or_eq with h2 | h2
          · linarith
          · exact absurd h2 h
        have := mul_pos h1 hun
        linarith
      have h4 := hline hJn hJA hJB hbey.le
      rw [hut]
      nlinarith [sq_nonneg (τ * (H + 2) - Jn - s * un)]

/-! ## Helpers: what an exiting robot knows about all robots -/

/-- The position of robot `j` relative to robot `i`. -/
abbrev rl {k : ℕ} (x : LConf k) (i j : Fin k) : P := (x j).1 - (x i).1

/-- An exit of robot `i` to `d`, in the frame `t` (along the edge), `n` (outward normal) with
origin at the robot: `(A, H)`, `(B, H)` are the ends of the edge and `(D, H + 2)` is `d`. -/
structure ExitFr {k : ℕ} (x : LConf k) (i : Fin k) (d t n : P) (H A B D : ℝ) : Prop where
  ht : ‖t‖ = 1
  hn : ‖n‖ = 1
  htn : inner ℝ t n = 0
  Hpos : 0 < H
  ea : ∃ j, SeesFatBoundary (pos x) i j ∧ j ≠ i ∧ (x j).2 = 1 ∧ inner ℝ (rl x i j) t = A ∧
    inner ℝ (rl x i j) n = H
  eb : ∃ j, SeesFatBoundary (pos x) i j ∧ j ≠ i ∧ (x j).2 = 1 ∧ inner ℝ (rl x i j) t = B ∧
    inner ℝ (rl x i j) n = H
  AB : A < B
  dt : inner ℝ (d - (x i).1) t = D
  dn : inner ℝ (d - (x i).1) n = H + 2
  AD : A ≤ D
  DB : D ≤ B
  low : ∀ j, j ≠ i → SeesFatBoundary (pos x) i j → inner ℝ (rl x i j) n ≤ H
  away : ∀ j, j ≠ i → SeesFatBoundary (pos x) i j → (x j).2 = 0 →
    inner ℝ (rl x i j) t * D + inner ℝ (rl x i j) n * (H + 2) ≤ 0
  clear : ∀ j, j ≠ i → SeesFatBoundary (pos x) i j → (x j).2 = 1 → ∀ τ, 0 ≤ τ → τ ≤ 1 →
    9 < (inner ℝ (rl x i j) t - τ * D) ^ 2 + (inner ℝ (rl x i j) n - τ * (H + 2)) ^ 2
  ca : ∀ τ, 0 ≤ τ → τ ≤ 1 → 9 < (A - τ * D) ^ 2 + (H - τ * (H + 2)) ^ 2
  cb : ∀ τ, 0 ≤ τ → τ ≤ 1 → 9 < (B - τ * D) ^ 2 + (H - τ * (H + 2)) ^ 2
  fa : 0 < A * D + H * (H + 2)
  fb : 0 < B * D + H * (H + 2)

/-- The ends of the edge of an exit are different. -/
theorem exit_ne {v : GView} {a b n p : P} (hx : v.ExitVia a b n p) : a ≠ b := by
  rintro rfl
  have hp : p = a := by simpa using hx.mem
  have h := hx.clear _ hx.ha rfl
  have h1 : Metric.infDist a (segment ℝ v.own (p + (2 : ℝ) • n)) ≤ dist a (p + (2 : ℝ) • n) :=
    Metric.infDist_le_dist_of_mem (right_mem_segment ℝ _ _)
  rw [hp, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hx.unit_n] at h1
  rw [hp] at h
  norm_num at h1
  linarith

/-- Every exit has such a frame. -/
theorem exit_frame {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (i : Fin k) {a b n p : P}
    (hx : (gview x i).ExitVia a b n p) :
    ∃ t H A B D, ExitFr x i (p + (2 : ℝ) • n) t n H A B D := by
  obtain ⟨ja, hja, hsa, ea⟩ := sees_of_mem_seen x i hx.ha
  obtain ⟨jb, hjb, hsb, eb⟩ := sees_of_mem_seen x i hx.hb
  have ea1 : (x ja).1 = a := by rw [ea]
  have eb1 : (x jb).1 = b := by rw [eb]
  have ea2 : (x ja).2 = 1 := by rw [ea]
  have eb2 : (x jb).2 = 1 := by rw [eb]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (exit_ne hx).symm
  set t := unitV (b - a) with ht
  set o := (x i).1 with ho
  have hown : (gview x i).own = o := rfl
  have ht1 : ‖t‖ = 1 := sf_unitV_norm hba
  have htn : inner ℝ t n = 0 := by rw [ht, unitV, real_inner_smul_left, hx.perp, mul_zero]
  have hbat : 0 < inner ℝ (b - a) t := by
    have h := norm_pos_iff.mpr hba
    rw [ht, unitV, real_inner_smul_right, real_inner_self_eq_norm_sq]; positivity
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hp⟩ := Swept.seg_param.1 hx.mem
  set H := inner ℝ (a - o) n with hH
  have hin : inner ℝ (o - a) n < 0 := hx.inside
  have hHpos : 0 < H := by rw [hH, ← neg_sub o a, inner_neg_left]; linarith
  have hbn : inner ℝ (b - o) n = H := by
    have e : b - o = (b - a) + (a - o) := by abel
    rw [e, inner_add_left, hx.perp, zero_add]
  have hbt : inner ℝ (b - o) t = inner ℝ (a - o) t + inner ℝ (b - a) t := by
    have e : b - o = (a - o) + (b - a) := by abel
    rw [e, inner_add_left]
  have hd : p + (2 : ℝ) • n - o = (a - o) + θ • (b - a) + (2 : ℝ) • n := by rw [← hp]; abel
  have hdt : inner ℝ (p + (2 : ℝ) • n - o) t = inner ℝ (a - o) t + θ * inner ℝ (b - a) t := by
    rw [hd, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm t n, htn, mul_zero, add_zero]
  have hdn : inner ℝ (p + (2 : ℝ) • n - o) n = H + 2 := by
    rw [hd, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx.perp,
      real_inner_self_eq_norm_sq, hx.unit_n, ← hH]; norm_num
  obtain ⟨hB, -⟩ := bas ht1 hx.unit_n htn
  have hclear : ∀ j, j ≠ i → SeesFatBoundary (pos x) i j → (x j).2 = 1 → ∀ τ, 0 ≤ τ → τ ≤ 1 →
      9 < (inner ℝ ((x j).1 - o) t - τ * inner ℝ (p + (2 : ℝ) • n - o) t) ^ 2 +
        (inner ℝ ((x j).1 - o) n - τ * (H + 2)) ^ 2 := by
    intro j hj hs hr τ h0 h1
    have h := hx.clear _ (mem_seen_of_sees x hc i j hj hs) hr
    have hy : o + τ • (p + (2 : ℝ) • n - o) ∈ segment ℝ o (p + (2 : ℝ) • n) :=
      Swept.seg_param.2 ⟨τ, ⟨h0, h1⟩, rfl⟩
    have h2 := lt_of_lt_of_le h (Metric.infDist_le_dist_of_mem hy)
    have e : (x j).1 - (o + τ • (p + (2 : ℝ) • n - o)) =
        ((x j).1 - o) - τ • (p + (2 : ℝ) • n - o) := by abel
    rw [dist_eq_norm, e] at h2
    have h3 := bas_norm ht1 hx.unit_n htn (((x j).1 - o) - τ • (p + (2 : ℝ) • n - o))
    rw [inner_sub_left ((x j).1 - o), inner_sub_left ((x j).1 - o), real_inner_smul_left,
      real_inner_smul_left, hdn] at h3
    rw [← h3]
    nlinarith
  refine ⟨t, H, inner ℝ (a - o) t, inner ℝ (b - o) t, inner ℝ (p + (2 : ℝ) • n - o) t, ?_⟩
  exact
    { ht := ht1
      hn := hx.unit_n
      htn := htn
      Hpos := hHpos
      ea := ⟨ja, hsa, hja, ea2, by rw [rl, ea1], by rw [rl, ea1]⟩
      eb := ⟨jb, hsb, hjb, eb2, by rw [rl, eb1], by rw [rl, eb1]; exact hbn⟩
      AB := by rw [hbt]; linarith
      dt := rfl
      dn := hdn
      AD := by rw [hdt]; nlinarith
      DB := by rw [hdt, hbt]; nlinarith
      low := fun j hj hs => by
        have h := hx.support _ (mem_pts_of_sees x i j hj (sub_ne_zero.mp (fat_ne x hc hj)) hs)
        have e : rl x i j = ((x j).1 - a) + (a - o) := by rw [rl]; abel
        rw [e, inner_add_left]; linarith
      away := fun j hj hs h0 => by
        have h : inner ℝ (p + (2 : ℝ) • n - o) (rl x i j) ≤ 0 :=
          hx.away _ (mem_seen_of_sees x hc i j hj hs) h0
        rw [hB, hdn] at h; linarith
      clear := hclear
      ca := fun τ h0 h1 => by
        have h := hclear ja hja hsa ea2 τ h0 h1
        rw [ea1] at h; exact h
      cb := fun τ h0 h1 => by
        have h := hclear jb hjb hsb eb2 τ h0 h1
        rw [eb1, hbn] at h; exact h
      fa := by
        have h : 0 < inner ℝ (p + (2 : ℝ) • n - o) (a - o) := hx.front_a
        rw [hB, hdn] at h; linarith
      fb := by
        have h : 0 < inner ℝ (p + (2 : ℝ) • n - o) (b - o) := hx.front_b
        rw [hB, hdn, hbn] at h; linarith }

/-- The path point `τ` beyond the edge line stays between the ends, laterally `√5` from them. -/
theorem ExitFr.band {k : ℕ} {x : LConf k} {i : Fin k} {d t n : P} {H A B D : ℝ}
    (F : ExitFr x i d t n H A B D) {τ : ℝ} (h1 : H ≤ τ * (H + 2)) (h2 : τ ≤ 1) :
    (A < τ * D ∧ 5 < (A - τ * D) ^ 2) ∧ τ * D < B ∧ 5 < (B - τ * D) ^ 2 := by
  have hH := F.Hpos
  have h0 : 0 ≤ τ := by
    by_contra h; push Not at h; nlinarith
  refine ⟨⟨rk_band hH F.AD F.ca h1 h2, rk_lat (F.ca τ h0 h2) hH h1 h2⟩, ?_,
    rk_lat (F.cb τ h0 h2) hH h1 h2⟩
  have h := rk_band (A := -B) (D := -D) hH (by linarith [F.DB]) (fun s hs0 hs1 => by
    have := F.cb s hs0 hs1
    have e : (-B - s * -D) ^ 2 = (B - s * D) ^ 2 := by ring
    rw [e]; exact this) h1 h2
  linarith

/-- The path crosses the edge line strictly between the ends of the edge. -/
theorem ExitFr.kappa {k : ℕ} {x : LConf k} {i : Fin k} {d t n : P} {H A B D : ℝ}
    (F : ExitFr x i d t n H A B D) : A < H / (H + 2) * D ∧ H / (H + 2) * D < B := by
  have hH := F.Hpos
  have e : H / (H + 2) * (H + 2) = H := by field_simp
  have h := F.band (τ := H / (H + 2)) e.ge (by rw [div_le_one (by linarith)]; linarith)
  exact ⟨h.1.1, h.2.1⟩

/-- An exiting robot is strictly inside the hull: no direction has all robots on one side. -/
theorem not_half {k : ℕ} (x : LConf k) (i : Fin k) (hnb : ¬ (gview x i).Bd) {d t n : P}
    {H A B D : ℝ} (F : ExitFr x i d t n H A B D) (u : P) (hu : ‖u‖ = 1)
    (h : ∀ l, inner ℝ (rl x i l) u ≤ 0) : False := by
  have hdir : ∀ e ∈ (gview x i).dirs, inner ℝ e u ≤ 0 := by
    intro e he
    obtain ⟨j, -, -, rfl⟩ := sees_of_dir x i he
    rw [unitV, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (h j)
  have hz : ∀ j, j ≠ i → SeesFatBoundary (pos x) i j → inner ℝ (rl x i j) u = 0 := by
    intro j hj hs
    by_contra hne
    have hlt := lt_of_le_of_ne (h j) hne
    have hr0 : rl x i j ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hlt; exact lt_irrefl _ hlt
    apply hnb
    refine bd_of_half _ (dirs_unit x i) u hdir ⟨unitV (rl x i j), ?_, ?_⟩
    · classical
      exact Finset.mem_image_of_mem (fun y => unitV (y - (gview x i).own))
        (mem_pts_of_sees x i j hj (sub_ne_zero.mp hr0) hs)
    · rw [unitV, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hr0)) hlt
  obtain ⟨hB, -⟩ := bas F.ht F.hn F.htn
  obtain ⟨ja, hsa, hja, -, a1, a2⟩ := F.ea
  obtain ⟨jb, hsb, hjb, -, b1, b2⟩ := F.eb
  have h1 := hz ja hja hsa
  have h2 := hz jb hjb hsb
  rw [hB, a1, a2] at h1
  rw [hB, b1, b2] at h2
  have h3 : (B - A) * inner ℝ u t = 0 := by linear_combination h2 - h1
  have h4 : inner ℝ u t = 0 :=
    (mul_eq_zero.mp h3).resolve_left (by have := F.AB; intro h; linarith)
  rw [h4, mul_zero, zero_add] at h1
  have h5 : inner ℝ u n = 0 := (mul_eq_zero.mp h1).resolve_left F.Hpos.ne'
  have h6 := bas_norm F.ht F.hn F.htn u
  rw [hu, h4, h5] at h6
  norm_num at h6

/-- **No Red robot in front of a hull point**: a Red robot (all robots on one side of a line
through it) is not a convex combination of robots with a positive weight on an exiting robot. -/
theorem red_int {k : ℕ} (x : LConf k) (i : Fin k) (hnb : ¬ (gview x i).Bd) {d t n : P}
    {H A B D : ℝ} (F : ExitFr x i d t n H A B D) (m : Fin k) {u : P} (hu : ‖u‖ = 1)
    (hm : ∀ l, inner ℝ (rl x m l) u ≤ 0) (j1 j2 j3 : Fin k) {w0 w1 w2 w3 : ℝ} (h0 : 0 < w0)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (et : w1 * inner ℝ (rl x i j1) t + w2 * inner ℝ (rl x i j2) t + w3 * inner ℝ (rl x i j3) t =
      (w0 + w1 + w2 + w3) * inner ℝ (rl x i m) t)
    (en : w1 * inner ℝ (rl x i j1) n + w2 * inner ℝ (rl x i j2) n + w3 * inner ℝ (rl x i j3) n =
      (w0 + w1 + w2 + w3) * inner ℝ (rl x i m) n) : False := by
  obtain ⟨hB, -⟩ := bas F.ht F.hn F.htn
  have hle : ∀ l, inner ℝ (rl x i l) u ≤ inner ℝ (rl x i m) u := by
    intro l
    have h := hm l
    have e : rl x m l = rl x i l - rl x i m := by simp only [rl]; abel
    rw [e, inner_sub_left] at h; linarith
  have hsum : w1 * inner ℝ (rl x i j1) u + w2 * inner ℝ (rl x i j2) u +
      w3 * inner ℝ (rl x i j3) u = (w0 + w1 + w2 + w3) * inner ℝ (rl x i m) u := by
    rw [hB (rl x i j1), hB (rl x i j2), hB (rl x i j3), hB (rl x i m)]
    linear_combination inner ℝ u t * et + inner ℝ u n * en
  have hm0 : inner ℝ (rl x i m) u ≤ 0 := by
    have g1 := mul_le_mul_of_nonneg_left (hle j1) h1
    have g2 := mul_le_mul_of_nonneg_left (hle j2) h2
    have g3 := mul_le_mul_of_nonneg_left (hle j3) h3
    by_contra h
    push Not at h
    have := mul_pos h0 h
    nlinarith
  exact not_half x i hnb F u hu fun l => (hle l).trans hm0

/-- **Blocker on the side of the path** of a hidden robot `j` in front of the exit direction: a
seen Red robot. -/
theorem exit_blocker {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (i : Fin k) {d t n : P}
    {H A B D : ℝ} (F : ExitFr x i d t n H A B D) (j : Fin k) (hji : j ≠ i)
    (hs : ¬ SeesFatBoundary (pos x) i j)
    (hδ : 0 < inner ℝ (rl x i j) t * D + inner ℝ (rl x i j) n * (H + 2)) :
    ∃ m, m ≠ i ∧ SeesFatBoundary (pos x) i m ∧ (x m).2 = 1 ∧
      (0 < inner ℝ (rl x i m) (rl x i j) ∧ inner ℝ (rl x i m) (rl x i j) ≤ ‖rl x i j‖ ^ 2 ∧
        cross (rl x i j) (rl x i m) ^ 2 < 4 * ‖rl x i j‖ ^ 2) ∧
      ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
        0 ≤ q * (inner ℝ (rl x i j) t * (H + 2) - inner ℝ (rl x i j) n * D) ∧
        0 < inner ℝ (rl x i m) t * inner ℝ (rl x i j) t +
          inner ℝ (rl x i m) n * inner ℝ (rl x i j) n ∧
        inner ℝ (rl x i m) t * inner ℝ (rl x i j) t +
          inner ℝ (rl x i m) n * inner ℝ (rl x i j) n ≤
            inner ℝ (rl x i j) t ^ 2 + inner ℝ (rl x i j) n ^ 2 ∧
        0 ≤ q * (inner ℝ (rl x i j) t * inner ℝ (rl x i m) n -
          inner ℝ (rl x i j) n * inner ℝ (rl x i m) t) ∧
        (inner ℝ (rl x i j) t * inner ℝ (rl x i m) n -
          inner ℝ (rl x i j) n * inner ℝ (rl x i m) t) ^ 2 <
            4 * (inner ℝ (rl x i j) t ^ 2 + inner ℝ (rl x i j) n ^ 2) := by
  obtain ⟨hB, q1, hq1, hC⟩ := bas F.ht F.hn F.htn
  have hN := bas_norm F.ht F.hn F.htn (rl x i j)
  obtain ⟨q, hq, hside⟩ : ∃ q : ℝ, (q = 1 ∨ q = -1) ∧
      0 ≤ q * (inner ℝ (rl x i j) t * (H + 2) - inner ℝ (rl x i j) n * D) := by
    rcases le_total 0 (inner ℝ (rl x i j) t * (H + 2) - inner ℝ (rl x i j) n * D) with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hq2 : q ^ 2 = 1 := by rcases hq with rfl | rfl <;> norm_num
  have hq12 : q1 * q1 = 1 := by rcases hq1 with rfl | rfl <;> norm_num
  obtain ⟨m, hmi, hsm, h1, h2, h3, h4⟩ := hidden_side (pos x) hc i j (Ne.symm hji) hs (q * q1)
    (by rcases hq with rfl | rfl <;> rcases hq1 with rfl | rfl <;> norm_num)
  change 0 < inner ℝ (rl x i m) (rl x i j) at h1
  change inner ℝ (rl x i m) (rl x i j) ≤ ‖rl x i j‖ ^ 2 at h2
  change 0 ≤ q * q1 * cross (rl x i j) (rl x i m) at h3
  change q * q1 * cross (rl x i j) (rl x i m) < 2 * ‖rl x i j‖ at h4
  have hsq : cross (rl x i j) (rl x i m) ^ 2 < 4 * ‖rl x i j‖ ^ 2 := by
    have e : cross (rl x i j) (rl x i m) ^ 2 = (q * q1 * cross (rl x i j) (rl x i m)) ^ 2 := by
      rw [mul_pow, mul_pow, hq2, sq q1, hq12]; ring
    rw [e]
    have := pow_lt_pow_left₀ h4 h3 two_ne_zero
    rw [mul_pow] at this; linarith
  have h1' := h1
  have h2' := h2
  have h3' := h3
  have h4' := hsq
  rw [hB] at h1' h2'
  rw [hN] at h2' h4'
  rw [hC] at h3' h4'
  have h5 : 0 ≤ q * (inner ℝ (rl x i j) t * inner ℝ (rl x i m) n -
      inner ℝ (rl x i j) n * inner ℝ (rl x i m) t) := by
    have e : q * q1 * (q1 * (inner ℝ (rl x i j) t * inner ℝ (rl x i m) n -
        inner ℝ (rl x i j) n * inner ℝ (rl x i m) t)) = (q1 * q1) *
        (q * (inner ℝ (rl x i j) t * inner ℝ (rl x i m) n -
          inner ℝ (rl x i j) n * inner ℝ (rl x i m) t)) := by ring
    rw [e, hq12, one_mul] at h3'; exact h3'
  refine ⟨m, hmi, hsm, ?_, ⟨h1, h2, hsq⟩, q, hq, hside, h1', h2', h5, ?_⟩
  · have hne : (x m).2 ≠ 0 := by
      intro h0
      have ha := F.away m hmi hsm h0
      set Jt := inner ℝ (rl x i j) t
      set Jn := inner ℝ (rl x i j) n
      set Mt := inner ℝ (rl x i m) t
      set Mn := inner ℝ (rl x i m) n
      have e : (Mt * D + Mn * (H + 2)) * (Jt ^ 2 + Jn ^ 2) =
          (Jt * D + Jn * (H + 2)) * (Mt * Jt + Mn * Jn) +
            q ^ 2 * ((Jt * (H + 2) - Jn * D) * (Jt * Mn - Jn * Mt)) := by rw [hq2]; ring
      have g1 := mul_pos hδ h1'
      have g2 := mul_nonneg hside h5
      have g3 : (Mt * D + Mn * (H + 2)) * (Jt ^ 2 + Jn ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ha (by positivity)
      nlinarith
    omega
  · rw [mul_pow, sq q1, hq12, one_mul] at h4'; exact h4'

/-- **(S1) The path points away from every Off robot**, seen or hidden (under `RedSep`): the
blocker of a hidden one would be a Red robot within `2` of the segment between two Off robots. -/
theorem off_away {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hinv : RedSep x) (i j : Fin k)
    (hji : j ≠ i) (hi : (x i).2 = 0) (hj : (x j).2 = 0) {d t n : P} {H A B D : ℝ}
    (F : ExitFr x i d t n H A B D) :
    inner ℝ (d - (x i).1) ((x j).1 - (x i).1) ≤ 0 := by
  have key : inner ℝ (rl x i j) t * D + inner ℝ (rl x i j) n * (H + 2) ≤ 0 := by
    by_cases hs : SeesFatBoundary (pos x) i j
    · exact F.away j hji hs hj
    by_contra hh
    push Not at hh
    obtain ⟨m, -, -, hred, ⟨h1, h2, h3⟩, -⟩ := exit_blocker x hc i F j hji hs hh
    obtain ⟨w, hw, hsep⟩ := hinv m hred
    have s1 := hsep i hi
    have s2 := hsep j hj
    have e1 : (x i).1 - (x m).1 = -(rl x i m) := by simp only [rl]; abel
    have e2 : (x j).1 - (x m).1 = rl x i j - rl x i m := by simp only [rl]; abel
    rw [e1, inner_neg_left] at s1
    rw [e2, inner_sub_left] at s2
    exact no_sep hw h1 h2 h3 (by linarith) (by linarith)
  rw [(bas F.ht F.hn F.htn).1, F.dt, F.dn]
  change D * inner ℝ (rl x i j) t + (H + 2) * inner ℝ (rl x i j) n ≤ 0
  linarith

/-- **Invariant (I2)**: every Red robot is on the hull boundary, and not in the middle of a
collinear configuration: some unit direction has every centre on its inner side and some centre
strictly inside. -/
def RedHull {k : ℕ} (x : LConf k) : Prop :=
  ∀ m, (x m).2 = 1 → ∃ u : P, ‖u‖ = 1 ∧ (∀ l, inner ℝ ((x l).1 - (x m).1) u ≤ 0) ∧
    ∃ l, inner ℝ ((x l).1 - (x m).1) u < 0

/-- A Red robot in the cone between the path and `j`, before the edge line, is impossible. -/
theorem wedge_false {k : ℕ} (x : LConf k) (hbd : RedHull x) (i : Fin k)
    (hnb : ¬ (gview x i).Bd) {d t n : P} {H A B D : ℝ} (F : ExitFr x i d t n H A B D)
    (m j : Fin k) (hm : (x m).2 = 1) {α ν : ℝ} (hα : 0 ≤ α) (hν : 0 ≤ ν)
    (et : inner ℝ (rl x i m) t = α * D + ν * inner ℝ (rl x i j) t)
    (en : inner ℝ (rl x i m) n = α * (H + 2) + ν * inner ℝ (rl x i j) n)
    (hlt : α * (H + 2) + ν * H < H) : False := by
  obtain ⟨u, hu, hmu, -⟩ := hbd m hm
  obtain ⟨ja, -, -, -, a1, a2⟩ := F.ea
  obtain ⟨jb, -, -, -, b1, b2⟩ := F.eb
  obtain ⟨k1, k2⟩ := F.kappa
  have hH := F.Hpos
  have hAB := F.AB
  have hBA : 0 < B - A := by linarith
  set κ := H / (H + 2) with hκ
  set μ := α * (H + 2) / H with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμH : μ * H = α * (H + 2) := by rw [hμ]; field_simp
  have hμκ : μ * κ = α := by rw [hμ, hκ]; field_simp
  have hw0 : 0 < 1 - μ - ν := by
    by_contra h; push Not at h
    nlinarith
  refine red_int x i hnb F m hu hmu ja jb j (w0 := (B - A) * (1 - μ - ν)) (w1 := μ * (B - κ * D))
    (w2 := μ * (κ * D - A)) (w3 := (B - A) * ν) (mul_pos hBA hw0) (mul_nonneg hμ0 (by linarith))
    (mul_nonneg hμ0 (by linarith)) (mul_nonneg hBA.le hν) ?_ ?_
  · rw [a1, b1, et]; linear_combination ((B - A) * D) * hμκ
  · rw [a2, b2, en]; linear_combination (B - A) * hμH

/-- **(S2) No robot, seen or hidden, is beyond the edge line of an exit.** -/
theorem low_all {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hbd : RedHull x)
    (i : Fin k) (hnb : ¬ (gview x i).Bd) {d t n : P} {H A B D : ℝ} (F : ExitFr x i d t n H A B D)
    (j : Fin k) : inner ℝ (rl x i j) n ≤ H := by
  have hH := F.Hpos
  by_cases hji : j = i
  · rw [hji, rl, sub_self, inner_zero_left]; exact hH.le
  by_cases hs : SeesFatBoundary (pos x) i j
  · exact F.low j hji hs
  by_contra hh
  push Not at hh
  have hAB := F.AB
  obtain ⟨ja, -, -, ra, a1, a2⟩ := F.ea
  obtain ⟨jb, -, -, rb, b1, b2⟩ := F.eb
  have hJn : 0 < inner ℝ (rl x i j) n := by linarith
  have hw0 : 0 < (B - A) * (inner ℝ (rl x i j) n - H) := mul_pos (by linarith) (by linarith)
  have hw3 : 0 ≤ (B - A) * H := mul_nonneg (by linarith) hH.le
  have hhi : inner ℝ (rl x i j) t * H ≤ B * inner ℝ (rl x i j) n := by
    by_contra h
    push Not at h
    obtain ⟨u, hu, hmu, -⟩ := hbd jb rb
    refine red_int x i hnb F jb hu hmu ja ja j hw0
      (w1 := inner ℝ (rl x i j) t * H - B * inner ℝ (rl x i j) n) (w2 := 0) (w3 := (B - A) * H)
      (by linarith) le_rfl hw3 ?_ ?_
    · rw [a1, b1]; ring
    · rw [a2, b2]; ring
  have hlo : A * inner ℝ (rl x i j) n ≤ inner ℝ (rl x i j) t * H := by
    by_contra h
    push Not at h
    obtain ⟨u, hu, hmu, -⟩ := hbd ja ra
    refine red_int x i hnb F ja hu hmu jb jb j hw0
      (w1 := A * inner ℝ (rl x i j) n - inner ℝ (rl x i j) t * H) (w2 := 0) (w3 := (B - A) * H)
      (by linarith) le_rfl hw3 ?_ ?_
    · rw [a1, b1]; ring
    · rw [a2, b2]; ring
  have hδ : 0 < inner ℝ (rl x i j) t * D + inner ℝ (rl x i j) n * (H + 2) := by
    have g1 := mul_pos hJn F.fa
    have g2 := mul_pos hJn F.fb
    have g3 : 0 < H * (inner ℝ (rl x i j) t * D + inner ℝ (rl x i j) n * (H + 2)) := by
      rcases le_total 0 D with hD | hD
      · nlinarith [mul_le_mul_of_nonneg_right hlo hD]
      · nlinarith [mul_le_mul_of_nonpos_right hhi hD]
    exact pos_of_mul_pos_right g3 hH.le
  obtain ⟨m, hmi, hsm, hred, -, q, hq, h1, h2, -, h4, h5⟩ := exit_blocker x hc i F j hji hs hδ
  have hlow := F.low m hmi hsm
  obtain ⟨α, ν, hα, hν, et, en⟩ := rk_wedge hq hH hh.le hδ h1 h2 h4 h5 hlow (F.clear m hmi hsm hred)
  refine wedge_false x hbd i hnb F m j hred hα hν.le et en ?_
  nlinarith [mul_lt_mul_of_pos_left hh hν]

/-- **(S3) Robots in front of an exit are at least `√5` from its path**, if Red. -/
theorem red_far {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (i : Fin k) {d t n : P}
    {H A B D : ℝ} (F : ExitFr x i d t n H A B D) (j : Fin k) (hji : j ≠ i) (hj : (x j).2 = 1)
    (hδ : 0 < inner ℝ (rl x i j) t * D + inner ℝ (rl x i j) n * (H + 2)) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) :
    5 ≤ (inner ℝ (rl x i j) t - τ * D) ^ 2 + (inner ℝ (rl x i j) n - τ * (H + 2)) ^ 2 := by
  by_cases hs : SeesFatBoundary (pos x) i j
  · have := F.clear j hji hs hj τ h0 h1
    linarith
  obtain ⟨m, hmi, hsm, hred, -, q, hq, g1, g2, g3, g4, g5⟩ := exit_blocker x hc i F j hji hs hδ
  have hR : 0 < inner ℝ (rl x i j) t ^ 2 + inner ℝ (rl x i j) n ^ 2 := by
    rw [← bas_norm F.ht F.hn F.htn]
    have := norm_pos_iff.mpr (fat_ne x hc hji)
    positivity
  exact rk_far hq hR g1 g2 g3 g4 g5 (F.clear m hmi hsm hred) h0 h1

/-- **(S4) Exit against a Red robot**: the exit path keeps distance `2` from every point that a Red
robot reaches by moving in a direction with all robots on its inner side. -/
theorem exit_vs_red {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hbd : RedHull x)
    (i : Fin k) (hnb : ¬ (gview x i).Bd) {d t n : P} {H A B D : ℝ} (F : ExitFr x i d t n H A B D)
    (j : Fin k) (hji : j ≠ i) (hj : (x j).2 = 1) {u : P} (hu : ‖u‖ = 1)
    (hju : ∀ l, inner ℝ (rl x j l) u ≤ 0) {s τ : ℝ} (hs0 : 0 ≤ s) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hδ : 0 < inner ℝ (rl x i j) t * D + inner ℝ (rl x i j) n * (H + 2)) :
    2 ≤ dist ((x i).1 + τ • (d - (x i).1)) ((x j).1 + s • u) := by
  obtain ⟨hB, -⟩ := bas F.ht F.hn F.htn
  have hH := F.Hpos
  have hlow := low_all x hc hbd i hnb F j
  have hrel : ∀ l, inner ℝ (rl x i l) u ≤ inner ℝ (rl x i j) u := by
    intro l
    have h := hju l
    have e : rl x j l = rl x i l - rl x i j := by simp only [rl]; abel
    rw [e, inner_sub_left] at h; linarith
  obtain ⟨ja, -, -, -, a1, a2⟩ := F.ea
  obtain ⟨jb, -, -, -, b1, b2⟩ := F.eb
  have ha := hrel ja
  have hb := hrel jb
  have ho := hrel i
  rw [hB, hB (rl x i j), a1, a2] at ha
  rw [hB, hB (rl x i j), b1, b2] at hb
  rw [hB (rl x i j), show rl x i i = 0 from sub_self _, inner_zero_left] at ho
  have hun := bas_norm F.ht F.hn F.htn u
  rw [hu] at hun
  obtain ⟨k1, k2⟩ := F.kappa
  have hfar := red_far x hc i F j hji hj hδ h0 h1
  have hline : inner ℝ (rl x i j) n = H → A < inner ℝ (rl x i j) t → inner ℝ (rl x i j) t < B →
      H ≤ τ * (H + 2) → 4 ≤ (inner ℝ (rl x i j) t - τ * D) ^ 2 := by
    intro hJn _ _ hbey
    by_cases hs : SeesFatBoundary (pos x) i j
    · have h9 := F.clear j hji hs hj τ h0 h1
      rw [hJn] at h9
      have := rk_lat h9 hH hbey h1
      linarith
    obtain ⟨m, hmi, hsm, hred, -, q, hq, g1, g2, -, g4, g5⟩ := exit_blocker x hc i F j hji hs hδ
    have hlm := F.low m hmi hsm
    obtain ⟨α, ν, hα, hν, et, en⟩ := rk_wedge hq hH hJn.ge hδ g1 g2 g4 g5 hlm
      (F.clear m hmi hsm hred)
    rcases hlm.lt_or_eq with hlt | heq
    · exact (wedge_false x hbd i hnb F m j hred hα hν.le et en (by
        rw [hJn] at en; linarith)).elim
    · have hcl := F.clear m hmi hsm hred
      rw [heq] at hcl
      rw [heq, hJn] at en
      refine rk_line (μ := α * (H + 2) / H) hH (by positivity) hν ?_ ?_ hbey h1 hcl
      · field_simp; linarith
      · rw [et]; field_simp
  have key := rk_red (s := s) (ut := inner ℝ u t) (un := inner ℝ u n) (by linarith) hH
    hs0 F.AB h0 (by linarith)
    (by linarith) (by linarith) hlow k1 k2 hfar (fun h => (F.band h h1).1) (fun h => (F.band h h1).2) hline
  have hN := bas_norm F.ht F.hn F.htn (τ • (d - (x i).1) - rl x i j - s • u)
  have hsplit : ∀ v : P, inner ℝ (τ • (d - (x i).1) - rl x i j - s • u) v =
      τ * inner ℝ (d - (x i).1) v - inner ℝ (rl x i j) v - s * inner ℝ u v := by
    intro v
    rw [inner_sub_left _ (s • u), inner_sub_left _ (rl x i j), real_inner_smul_left,
      real_inner_smul_left]
  rw [hsplit, hsplit, F.dt, F.dn] at hN
  have e : (x i).1 + τ • (d - (x i).1) - ((x j).1 + s • u) =
      τ • (d - (x i).1) - rl x i j - s • u := by simp only [rl]; abel
  rw [dist_eq_norm, e]
  rw [← hN] at key
  nlinarith [norm_nonneg (τ • (d - (x i).1) - rl x i j - s • u)]

/-- An exit move, with its frame. -/
theorem exit_move {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (i : Fin k)
    (hex : ExitCase (gview x i)) {m : P × Fin 2} (hm : m ∈ (gview x i).Moves) :
    m.2 = 1 ∧ ∃ t n H A B D, ExitFr x i m.1 t n H A B D := by
  rcases moves_cases x i hm with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, a, b, n, p, hx, rfl⟩ | ⟨h, -⟩
  · exact absurd hex h
  · exact absurd hex h
  · obtain ⟨t, H, A, B, D, F⟩ := exit_frame x hc i hx
    exact ⟨rfl, t, n, H, A, B, D, F⟩
  · exact absurd hex h

/-- A Red robot moves straight along a direction with every robot on its inner side. -/
theorem red_move {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hbd : RedHull x) (j : Fin k)
    (hj : (x j).2 = 1) {m : P × Fin 2} (hm : m ∈ (gview x j).Moves) :
    ∃ (u : P) (s : ℝ), ‖u‖ = 1 ∧ 0 ≤ s ∧ (∀ l, inner ℝ (rl x j l) u ≤ 0) ∧
      m.1 = (x j).1 + s • u := by
  have hl : ¬ (gview x j).light = 0 := by
    intro h
    have h' : (x j).2 = 0 := h
    rw [hj] at h'; exact absurd h' (by decide)
  rcases moves_cases x j hm with ⟨h, -⟩ | ⟨-, u, c, h, rfl⟩ | ⟨h, -⟩ | ⟨-, -, rfl⟩
  · rcases h with h | h
    · exact absurd h.1 hl
    · exact absurd h.1 hl
  · obtain ⟨s, hs0, -, hall⟩ := out_all x hc j h
    refine ⟨u, disp c, h.unit_u, by linarith [disp_ge c], fun l => ?_, rfl⟩
    by_cases hlj : l = j
    · rw [hlj, rl, sub_self, inner_zero_left]
    · have h1 := hall l hlj
      have h2 : 0 ≤ s * ‖(x l).1 - (x j).1‖ := mul_nonneg hs0 (norm_nonneg _)
      rw [rl]; linarith
  · exact absurd h.2.2.1 hl
  · obtain ⟨u, hu, hle, -⟩ := hbd j hj
    exact ⟨u, 0, hu, le_rfl, hle, by rw [zero_smul, add_zero]⟩

/-- **One exit against any robot** keeps distance `2`. -/
theorem exit_vs_any {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hinv : RedSep x)
    (hbd : RedHull x) (y : LConf k) (hy : ∀ i, y i ∈ (gview x i).Moves) (i j : Fin k)
    (hij : i ≠ j) (hi : ExitCase (gview x i)) :
    ∀ p ∈ segment ℝ (x i).1 (y i).1, ∀ q ∈ segment ℝ (x j).1 (y j).1, 2 ≤ dist p q := by
  obtain ⟨-, t, n, H, A, B, D, F⟩ := exit_move x hc i hi (hy i)
  have hsep : 2 ≤ dist (x i).1 (x j).1 := hc i j hij
  have hi0 : (x i).2 = 0 := hi.2.2.1
  by_cases hj : ExitCase (gview x j)
  · obtain ⟨-, t', n', H', A', B', D', F'⟩ := exit_move x hc j hj (hy j)
    have hj0 : (x j).2 = 0 := hj.2.2.1
    exact pair_away hsep (off_away x hc hinv i j (Ne.symm hij) hi0 hj0 F)
      (off_away x hc hinv j i hij hj0 hi0 F')
  have hjaw := away_of_not_exit x hc j (y j) (hy j) hj i hij
  by_cases hj0 : (x j).2 = 0
  · exact pair_away hsep (off_away x hc hinv i j (Ne.symm hij) hi0 hj0 F) hjaw
  have hj1 : (x j).2 = 1 := by omega
  rcases le_or_gt (inner ℝ (rl x i j) t * D + inner ℝ (rl x i j) n * (H + 2)) 0 with hδ | hδ
  · refine pair_away hsep ?_ hjaw
    rw [(bas F.ht F.hn F.htn).1, F.dt, F.dn]
    change D * inner ℝ (rl x i j) t + (H + 2) * inner ℝ (rl x i j) n ≤ 0
    linarith
  · obtain ⟨u, s, hu, hs0, hle, he⟩ := red_move x hc hbd j hj1 (hy j)
    intro p hp q hq
    obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := Swept.seg_param.1 hp
    obtain ⟨σ, ⟨g0, g1⟩, rfl⟩ := Swept.seg_param.1 hq
    rw [he, add_sub_cancel_left, smul_smul]
    exact exit_vs_red x hc hbd i hi.2.1 F j (Ne.symm hij) hj1 hu hle (mul_nonneg g0 hs0) h0 h1 hδ

/-- **One round**: from a fat configuration with the invariants, every round is swept-free. -/
theorem swept_step {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hinv : RedSep x)
    (hbd : RedHull x) (y : LConf k) (hy : ∀ i, y i ∈ (gview x i).Moves) :
    SweptFree .touchAllowed (pos x) (pos y) := by
  intro i j hij p hp q hq
  show 2 ≤ dist p q
  by_cases hi : ExitCase (gview x i)
  · exact exit_vs_any x hc hinv hbd y hy i j hij hi p hp q hq
  · by_cases hj : ExitCase (gview x j)
    · rw [dist_comm]
      exact exit_vs_any x hc hinv hbd y hy j i (Ne.symm hij) hj q hq p hp
    · exact swept_pair_nonexit x hc y hy i j hij hi hj p hp q hq

/-! ## Helpers: the hull step (the invariants are kept) -/

/-- The gain of rule B in a direction in which another robot is not lower. -/
theorem gain_le {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (i : Fin k) {u : P} {c : ℝ}
    (h : (gview x i).IsOut u c) {φ : P} (hφ : ‖φ‖ = 1) {w : Fin k} (hwi : w ≠ i)
    (hw : 0 ≤ inner ℝ (rl x i w) φ) : disp c * inner ℝ u φ ≤ max (2 * c) 1 := by
  obtain ⟨hc0, -, -, -⟩ := isOut_facts (dirs_unit x i) h
  obtain ⟨s, hs0, hs, hall⟩ := out_all x hc i h
  have hW := hall w hwi
  change inner ℝ (rl x i w) u ≤ -s * ‖rl x i w‖ at hW
  have hN : 0 < ‖rl x i w‖ := norm_pos_iff.mpr (fat_ne x hc hwi)
  set W := rl x i w
  have hu := h.unit_u
  have e : inner ℝ u φ * ‖W‖ ^ 2 = inner ℝ W φ * inner ℝ W u + cross φ W * cross u W := by
    rw [← real_inner_self_eq_norm_sq]; simp only [inner_coord, cross]; ring
  have n1 := fr_norm hφ W
  have n2 := fr_norm hu W
  have g1 : cross φ W ^ 2 ≤ ‖W‖ ^ 2 := by nlinarith [sq_nonneg (inner ℝ W φ)]
  have g2 : cross u W ^ 2 ≤ (c * ‖W‖) ^ 2 := by
    have : (s * ‖W‖) ^ 2 ≤ (-inner ℝ W u) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs0 hN.le) (by linarith) 2
    rw [neg_sq] at this
    have e2 : (s * ‖W‖) ^ 2 + (c * ‖W‖) ^ 2 = ‖W‖ ^ 2 := by
      rw [mul_pow, mul_pow, ← add_mul, hs, one_mul]
    linarith
  have g3 := abs_le_of_sq_le_sq g1 hN.le
  have g4 := abs_le_of_sq_le_sq g2 (mul_nonneg hc0 hN.le)
  have g5 : cross φ W * cross u W ≤ ‖W‖ * (c * ‖W‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul g3 g4 (abs_nonneg _) hN.le
  have g6 : inner ℝ W φ * inner ℝ W u ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw (by nlinarith [mul_nonneg hs0 hN.le])
  have g7 : inner ℝ u φ ≤ c := by
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_right hlt (pow_pos hN 2)
    nlinarith
  rcases le_or_gt (inner ℝ u φ) 0 with h0 | h0
  · have := mul_nonpos_of_nonneg_of_nonpos (by linarith [disp_ge c] : 0 ≤ disp c) h0
    exact this.trans (zero_le_one.trans (le_max_right _ _))
  · have hcp : 0 < c := lt_of_lt_of_le h0 g7
    have hd0 : 0 ≤ disp c := by linarith [disp_ge c]
    refine (mul_le_mul_of_nonneg_left g7 hd0).trans (le_of_eq ?_)
    rw [disp, max_mul_of_nonneg _ _ hc0, inv_mul_cancel₀ hcp.ne']

/-- A unit vector has inner product at most one with a unit vector. -/
theorem inner_le_one {a b : P} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : inner ℝ a b ≤ 1 := by
  have := real_inner_le_norm a b
  rwa [ha, hb, one_mul] at this

/-- **Hull step, one robot**: a robot that does not exit gains at most 2 in a direction in which
another robot is not lower. -/
theorem step_gain {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (y : LConf k)
    (hy : ∀ i, y i ∈ (gview x i).Moves) (l : Fin k) (hl : ¬ ExitCase (gview x l)) {φ : P}
    (hφ : ‖φ‖ = 1) {w : Fin k} (hwl : w ≠ l) (hw : 0 ≤ inner ℝ (rl x l w) φ) :
    inner ℝ (y l).1 φ ≤ inner ℝ (x l).1 φ + 2 := by
  rcases moves_cases x l (hy l) with ⟨-, -, s, hs, -, e⟩ | ⟨-, u, c, h, e⟩ | ⟨h, -⟩ | ⟨-, -, e⟩
  · rw [e]
    show inner ℝ ((x l).1 + (2 : ℝ) • s) φ ≤ _
    rw [inner_add_left, real_inner_smul_left]
    linarith [inner_le_one hs hφ]
  · rw [e]
    show inner ℝ ((x l).1 + disp c • u) φ ≤ _
    rw [inner_add_left, real_inner_smul_left]
    have h1 := gain_le x hc l h hφ hwl hw
    have h2 := (isOut_facts (dirs_unit x l) h).2.1
    have h3 : max (2 * c) 1 ≤ 2 := max_le (by linarith) (by norm_num)
    linarith
  · exact absurd h hl
  · rw [e]; linarith

/-- The destination of an exit, seen from a supporting line: at most 2 above it, and exactly 2 only
over an edge on the line. -/
theorem exit_height {k : ℕ} (x : LConf k) (y : LConf k)
    (hy : ∀ i, y i ∈ (gview x i).Moves) (l : Fin k) (hl : ExitCase (gview x l)) {φ : P}
    (hφ : ‖φ‖ = 1) {h0 : ℝ} (hle : ∀ l, inner ℝ (x l).1 φ ≤ h0) :
    inner ℝ (y l).1 φ ≤ h0 + 2 ∧ (inner ℝ (y l).1 φ < h0 + 2 ∨
      ∃ m1 m2, m1 ≠ m2 ∧ inner ℝ (x m1).1 φ = h0 ∧ inner ℝ (x m2).1 φ = h0) := by
  rcases moves_cases x l (hy l) with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, a, b, n, p, hx, e⟩ | ⟨h, -⟩
  · exact absurd hl h
  · exact absurd hl h
  · obtain ⟨ja, -, -, ea⟩ := sees_of_mem_seen x l hx.ha
    obtain ⟨jb, -, -, eb⟩ := sees_of_mem_seen x l hx.hb
    have ha := hle ja
    have hb := hle jb
    rw [ea] at ha
    rw [eb] at hb
    change inner ℝ a φ ≤ h0 at ha
    change inner ℝ b φ ≤ h0 at hb
    obtain ⟨θ, ⟨t0, t1⟩, hp⟩ := Swept.seg_param.1 hx.mem
    have hpφ : inner ℝ p φ = inner ℝ a φ + θ * (inner ℝ b φ - inner ℝ a φ) := by
      rw [← hp, inner_add_left, real_inner_smul_left, inner_sub_left]
    have hp0 : inner ℝ p φ ≤ h0 := by rw [hpφ]; nlinarith
    have hn := inner_le_one hx.unit_n hφ
    have hv : inner ℝ (y l).1 φ = inner ℝ p φ + 2 * inner ℝ n φ := by
      rw [e]
      show inner ℝ (p + (2 : ℝ) • n) φ = _
      rw [inner_add_left, real_inner_smul_left]
    refine ⟨by rw [hv]; linarith, ?_⟩
    rcases hn.lt_or_eq with h1 | h1
    · left; rw [hv]; linarith
    rcases hp0.lt_or_eq with h2 | h2
    · left; rw [hv]; linarith
    right
    have hnφ : n = φ := (inner_eq_one_iff_of_norm_eq_one hx.unit_n hφ).mp h1
    have hperp := hx.perp
    rw [hnφ, inner_sub_left] at hperp
    refine ⟨ja, jb, ?_, ?_, ?_⟩
    · intro h
      apply exit_ne hx
      have := congrArg (fun j => (x j).1) h
      simp only [ea, eb] at this; exact this
    · rw [ea]; show inner ℝ a φ = h0
      rw [← h2, hpφ, hperp]; ring
    · rw [eb]; show inner ℝ b φ = h0
      rw [← h2, hpφ, hperp]; linarith
  · exact absurd hl h

/-- **Hull step, upper bound**: no robot rises more than 2 above a supporting line that contains
another robot. -/
theorem step_le {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (y : LConf k)
    (hy : ∀ i, y i ∈ (gview x i).Moves) {φ : P} (hφ : ‖φ‖ = 1) {h0 : ℝ}
    (hle : ∀ l, inner ℝ (x l).1 φ ≤ h0) {l w : Fin k} (hwl : w ≠ l)
    (hw : inner ℝ (x w).1 φ = h0) : inner ℝ (y l).1 φ ≤ h0 + 2 := by
  by_cases hl : ExitCase (gview x l)
  · exact (exit_height x y hy l hl hφ hle).1
  · have := step_gain x hc y hy l hl hφ hwl (by
      rw [rl, inner_sub_left, hw]; linarith [hle l])
    linarith [hle l]

/-- **Hull step, strict corners stay behind**: if a supporting line contains two robots, and some
robot is strictly inside, then after the round some robot is strictly less than 2 above it. -/
theorem step_lt {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (y : LConf k)
    (hy : ∀ i, y i ∈ (gview x i).Moves) {φ : P} (hφ : ‖φ‖ = 1) {h0 : ℝ}
    (hle : ∀ l, inner ℝ (x l).1 φ ≤ h0) {m1 m2 l0 : Fin k} (h12 : m1 ≠ m2)
    (h1 : inner ℝ (x m1).1 φ = h0) (h2 : inner ℝ (x m2).1 φ = h0)
    (hl0 : inner ℝ (x l0).1 φ < h0) : ∃ l, inner ℝ (y l).1 φ < h0 + 2 := by
  classical
  obtain ⟨t', ht', hφt⟩ := perp_unit φ
  obtain ⟨z, hz, hmax⟩ := (Finset.univ.filter (fun l => inner ℝ (x l).1 φ = h0)).exists_max_image
    (fun l => inner ℝ (x l).1 t') ⟨m1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
  have hz0 := (Finset.mem_filter.mp hz).2
  have hrz : ∀ l, inner ℝ (rl x z l) φ ≤ 0 := by
    intro l; rw [rl, inner_sub_left, hz0]; linarith [hle l]
  refine ⟨z, ?_⟩
  rcases moves_cases x z (hy z) with
    ⟨-, -, s, hs, hperp, e⟩ | ⟨-, u, c, h, e⟩ | ⟨hex, -⟩ | ⟨-, -, e⟩
  · rw [e]
    show inner ℝ ((x z).1 + (2 : ℝ) • s) φ < _
    rw [inner_add_left, real_inner_smul_left, hz0]
    rcases (inner_le_one hs hφ).lt_or_eq with h3 | h3
    · linarith
    exfalso
    have hsφ : s = φ := (inner_eq_one_iff_of_norm_eq_one hs hφ).mp h3
    have hl0z : l0 ≠ z := by rintro rfl; linarith
    have h4 := away_of_seen x hc z (-s) (fun q hq => by
      rw [inner_neg_left, real_inner_comm, hperp q hq, neg_zero]) l0 hl0z
    rw [hsφ, inner_neg_left, real_inner_comm, inner_sub_left, hz0] at h4
    linarith
  · obtain ⟨w, hwz, hw0⟩ : ∃ w, w ≠ z ∧ inner ℝ (x w).1 φ = h0 := by
      by_cases h3 : m1 = z
      · exact ⟨m2, fun h4 => h12 (h3.trans h4.symm), h2⟩
      · exact ⟨m1, h3, h1⟩
    rw [e]
    show inner ℝ ((x z).1 + disp c • u) φ < _
    rw [inner_add_left, real_inner_smul_left, hz0]
    have h3 := gain_le x hc z h hφ hwz (by rw [rl, inner_sub_left, hw0, hz0, sub_self])
    obtain ⟨-, hc1, -, hone⟩ := isOut_facts (dirs_unit x z) h
    rcases hc1.lt_or_eq with h4 | h4
    · have : max (2 * c) 1 < 2 := max_lt (by linarith) (by norm_num)
      linarith
    exfalso
    obtain ⟨d, hd, hd', -⟩ := hone h4
    have hside : ∀ g ∈ (gview x z).dirs, inner ℝ g φ ≤ 0 ∧
        (inner ℝ g φ = 0 → inner ℝ g t' ≤ 0) := by
      intro g hg
      obtain ⟨j, hj, -, rfl⟩ := sees_of_dir x z hg
      have hN := inv_pos.mpr (norm_pos_iff.mpr (fat_ne x hc hj))
      rw [unitV, real_inner_smul_left, real_inner_smul_left]
      refine ⟨mul_nonpos_of_nonneg_of_nonpos hN.le (hrz j), fun h5 => ?_⟩
      have h6 := (mul_eq_zero.mp h5).resolve_left hN.ne'
      rw [inner_sub_left, hz0] at h6
      have h7 := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
      refine mul_nonpos_of_nonneg_of_nonpos hN.le ?_
      rw [inner_sub_left]; linarith
    obtain ⟨p1, p2⟩ := hside d hd
    obtain ⟨p3, p4⟩ := hside (-d) hd'
    rw [inner_neg_left] at p3 p4
    rw [inner_neg_left] at p4
    have p5 : inner ℝ d φ = 0 := by linarith
    have p6 := p2 p5
    have p7 := p4 (by linarith)
    have p8 := bas_norm ht' hφ (by rw [real_inner_comm]; exact hφt) d
    rw [dirs_unit x z d hd, p5, show inner ℝ d t' = 0 by linarith] at p8
    norm_num at p8
  · obtain ⟨-, t, n, H, A, B, D, F⟩ := exit_move x hc z hex (hy z)
    exact (not_half x z hex.2.1 F φ hφ hrz).elim
  · rw [e, hz0]; linarith

/-- A robot that is Off after a round was Off and did not move. -/
theorem off_stay {k : ℕ} (x : LConf k) (i : Fin k) (m : P × Fin 2)
    (hm : m ∈ (gview x i).Moves) (h0 : m.2 = 0) : m = x i := by
  rcases moves_cases x i hm with ⟨-, -, s, -, -, rfl⟩ | ⟨-, u, c, -, rfl⟩ |
    ⟨-, a, b, n, p, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd (show (1 : Fin 2) = 0 from h0) (by decide)
  · exact absurd (show (1 : Fin 2) = 0 from h0) (by decide)
  · exact absurd (show (1 : Fin 2) = 0 from h0) (by decide)
  · rfl

/-- The direction `s` of R1/R0 is perpendicular to the differences with all robots. -/
theorem perp_all {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (m : Fin k) {s : P}
    (hs : ∀ y ∈ (gview x m).pts, inner ℝ (y - (x m).1) s = 0) (l : Fin k) :
    inner ℝ (rl x m l) s = 0 := by
  by_cases hl : l = m
  · rw [hl, rl, sub_self, inner_zero_left]
  have h1 := away_of_seen x hc m s (fun q hq => by rw [real_inner_comm, hs q hq]) l hl
  have h2 := away_of_seen x hc m (-s) (fun q hq => by
    rw [inner_neg_left, real_inner_comm, hs q hq, neg_zero]) l hl
  rw [inner_neg_left] at h2
  rw [real_inner_comm]
  exact le_antisymm h1 (by linarith)

/-- In a round with an R1 or R0 move nobody exits (all centres are on one line). -/
theorem no_exit_of_perp {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (y : LConf k)
    (hy : ∀ i, y i ∈ (gview x i).Moves) (m : Fin k) {s : P} (hs1 : ‖s‖ = 1)
    (hs : ∀ l, inner ℝ (rl x m l) s = 0) (l : Fin k) : ¬ ExitCase (gview x l) := by
  intro hex
  obtain ⟨-, t, n, H, A, B, D, F⟩ := exit_move x hc l hex (hy l)
  refine not_half x l hex.2.1 F s hs1 fun j => ?_
  have e : rl x l j = rl x m j - rl x m l := by simp only [rl]; abel
  rw [e, inner_sub_left, hs, hs, sub_zero]

/-- **`RedSep` is kept by every round.** -/
theorem redSep_step {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hinv : RedSep x)
    (hbd : RedHull x) (y : LConf k) (hy : ∀ i, y i ∈ (gview x i).Moves) : RedSep y := by
  intro m hm
  have hoff : ∀ l, (y l).2 = 0 → l ≠ m ∧ y l = x l := by
    intro l hl
    refine ⟨?_, off_stay x l (y l) (hy l) hl⟩
    rintro rfl
    rw [hm] at hl; exact absurd hl (by decide)
  rcases moves_cases x m (hy m) with
    ⟨-, -, s, hs1, hs, e⟩ | ⟨-, u, c, h, e⟩ | ⟨hex, -⟩ | ⟨-, -, e⟩
  · refine ⟨s, hs1, fun l hl => ?_⟩
    rw [(hoff l hl).2, e]
    show inner ℝ ((x l).1 - ((x m).1 + (2 : ℝ) • s)) s ≤ -2
    have h1 := perp_all x hc m hs l
    rw [← sub_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hs1]
    change inner ℝ (rl x m l) s - _ ≤ _
    rw [h1]; norm_num
  · refine ⟨u, h.unit_u, fun l hl => ?_⟩
    obtain ⟨hlm, hlx⟩ := hoff l hl
    rw [hlx, e]
    show inner ℝ ((x l).1 - ((x m).1 + disp c • u)) u ≤ -2
    obtain ⟨s, hs0, -, hall⟩ := out_all x hc m h
    have h1 := hall l hlm
    have h2 : 0 ≤ s * ‖(x l).1 - (x m).1‖ := mul_nonneg hs0 (norm_nonneg _)
    rw [← sub_sub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.unit_u]
    linarith [disp_ge c]
  · obtain ⟨-, t, n, H, A, B, D, F⟩ := exit_move x hc m hex (hy m)
    refine ⟨n, F.hn, fun l hl => ?_⟩
    rw [(hoff l hl).2]
    have h1 := low_all x hc hbd m hex.2.1 F l
    have e : (x l).1 - (y m).1 = rl x m l - ((y m).1 - (x m).1) := by simp only [rl]; abel
    rw [e, inner_sub_left, F.dn]; linarith
  · obtain ⟨w, hw, hsep⟩ := hinv m (by rw [← e]; exact hm)
    refine ⟨w, hw, fun l hl => ?_⟩
    obtain ⟨-, hlx⟩ := hoff l hl
    rw [hlx, e]
    exact hsep l (by rw [← hlx]; exact hl)

/-- **`RedHull` is kept by every round** (the hull step: every new Red robot is on the new hull
boundary). -/
theorem redHull_step {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hbd : RedHull x)
    (y : LConf k) (hy : ∀ i, y i ∈ (gview x i).Moves) : RedHull y := by
  intro m hm
  -- it is enough to bound the new heights in a direction `φ`
  have fin : ∀ (φ : P) (T : ℝ), ‖φ‖ = 1 → T ≤ inner ℝ (y m).1 φ →
      (∀ l, l ≠ m → inner ℝ (y l).1 φ ≤ T) → (∃ l, inner ℝ (y l).1 φ < T) →
      ∃ u : P, ‖u‖ = 1 ∧ (∀ l, inner ℝ ((y l).1 - (y m).1) u ≤ 0) ∧
        ∃ l, inner ℝ ((y l).1 - (y m).1) u < 0 := by
    intro φ T hφ hT hle hlt
    refine ⟨φ, hφ, fun l => ?_, ?_⟩
    · by_cases hl : l = m
      · rw [hl, sub_self, inner_zero_left]
      · rw [inner_sub_left]; linarith [hle l hl]
    · obtain ⟨l, hl⟩ := hlt
      exact ⟨l, by rw [inner_sub_left]; linarith⟩
  rcases moves_cases x m (hy m) with
    ⟨hLM, -, s, hs1, hs, e⟩ | ⟨-, u, c, h, e⟩ | ⟨hex, -⟩ | ⟨-, hnb, e⟩
  · have hperp := perp_all x hc m hs
    have hnex := no_exit_of_perp x hc y hy m hs1 hperp
    rcases hLM with hL | hM
    · -- R1: every robot is on one side along the line
      obtain ⟨q0, hq0⟩ := Finset.card_eq_one.mp hL.2
      have hq0m : q0 ∈ (gview x m).pts := by rw [hq0]; exact Finset.mem_singleton_self _
      have hw0 : q0 - (x m).1 ≠ 0 := sub_ne_zero.mpr (pts_ne_own x m q0 hq0m)
      set w := q0 - (x m).1 with hw
      have hN := norm_pos_iff.mpr hw0
      have hse : ∀ j, j ≠ m → SeesFatBoundary (pos x) m j → rl x m j = w := by
        intro j hj hsj
        have h1 := mem_pts_of_sees x m j hj (sub_ne_zero.mp (fat_ne x hc hj)) hsj
        rw [hq0, Finset.mem_singleton] at h1
        rw [rl, h1]
      have hall : ∀ l, l ≠ m → ∃ r : ℝ, 0 < r ∧ rl x m l = r • w := by
        intro l hl
        by_cases hsl : SeesFatBoundary (pos x) m l
        · exact ⟨1, one_pos, by rw [one_smul]; exact hse l hl hsl⟩
        obtain ⟨a, b, ha, hb, hsa, hsb, p, q, hp, hq, heq⟩ :=
          Swept.hidden_in_visible_cone (pos x) hc m l (Ne.symm hl) hsl
        have h1 : rl x m l = p • rl x m a + q • rl x m b := heq
        rw [hse a ha hsa, hse b hb hsb, ← add_smul] at h1
        refine ⟨p + q, lt_of_le_of_ne (add_nonneg hp hq) (fun h2 => ?_), h1⟩
        rw [← h2, zero_smul] at h1
        exact fat_ne x hc hl h1
      have hws : inner ℝ w s = 0 := hs q0 hq0m
      have hφw : ∀ v : P, inner ℝ v (-unitV w) = -(‖w‖⁻¹ * inner ℝ v w) := by
        intro v; rw [inner_neg_right, unitV, real_inner_smul_right]
      have hNi := inv_pos.mpr hN
      have hlt : ∀ l, l ≠ m → inner ℝ (y l).1 (-unitV w) < inner ℝ (y m).1 (-unitV w) := by
        intro l hl
        obtain ⟨r, hr, hrl⟩ := hall l hl
        have h1 := away_of_not_exit x hc l (y l) (hy l) (hnex l) m (Ne.symm hl)
        have h2 : (x m).1 - (x l).1 = -(r • w) := by rw [← hrl, rl]; abel
        rw [h2, inner_neg_right, real_inner_smul_right] at h1
        have h3 : 0 ≤ inner ℝ ((y l).1 - (x l).1) w := by
          by_contra h4; push Not at h4
          have := mul_neg_of_pos_of_neg hr h4; linarith
        have h5 : (y l).1 - (y m).1 = ((y l).1 - (x l).1) + rl x m l - (2 : ℝ) • s := by
          rw [e, rl]
          show (y l).1 - ((x m).1 + (2 : ℝ) • s) = _
          abel
        have h6 : 0 < inner ℝ ((y l).1 - (y m).1) w := by
          rw [h5, inner_sub_left, inner_add_left, hrl, real_inner_smul_left, real_inner_smul_left,
            real_inner_comm w s, hws, real_inner_self_eq_norm_sq]
          have := mul_pos hr (pow_pos hN 2)
          linarith
        have h7 : inner ℝ ((y l).1 - (y m).1) (-unitV w) < 0 := by
          rw [hφw]; have := mul_pos hNi h6; linarith
        rw [inner_sub_left] at h7; linarith
      obtain ⟨j, hj, hsj, -⟩ : ∃ j, j ≠ m ∧ SeesFatBoundary (pos x) m j ∧ True := by
        classical
        obtain ⟨g, hg, -⟩ := Finset.mem_image.mp hq0m
        obtain ⟨j, hj, hsj, -⟩ := sees_of_mem_seen x m hg
        exact ⟨j, hj, hsj, trivial⟩
      exact fin (-unitV w) _ (by rw [norm_neg]; exact sf_unitV_norm hw0) le_rfl
        (fun l hl => (hlt l hl).le) ⟨j, hlt j hj⟩
    · -- R0: the robot leaves the line, its Red neighbour does not
      have hh : ∀ l, inner ℝ (x l).1 s = inner ℝ (x m).1 s := by
        intro l; have := hperp l; rw [rl, inner_sub_left] at this; linarith
      obtain ⟨-, hcol, a, b, -, hpts, -⟩ := hM
      have ha : a ∈ (gview x m).pts := by rw [hpts]; simp
      obtain ⟨j, hjm, -, hjr⟩ : ∃ j, j ≠ m ∧ SeesFatBoundary (pos x) m j ∧ (x j).2 = 1 := by
        classical
        obtain ⟨g, hg, -⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, hsj, ej⟩ := sees_of_mem_seen x m hg
        exact ⟨j, hj, hsj, by rw [ej]; exact hcol g hg⟩
      refine fin s (inner ℝ (x m).1 s + 2) hs1 ?_ (fun l hl =>
        step_le x hc y hy hs1 (fun l => (hh l).le) (Ne.symm hl) rfl) ⟨j, ?_⟩
      · rw [e]
        show _ ≤ inner ℝ ((x m).1 + (2 : ℝ) • s) s
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hs1]; norm_num
      · have hl : ¬ (gview x j).light = 0 := by
          intro h
          have h' : (x j).2 = 0 := h
          rw [hjr] at h'; exact absurd h' (by decide)
        rcases moves_cases x j (hy j) with ⟨h, -⟩ | ⟨-, u, c, h, e'⟩ | ⟨h, -⟩ | ⟨-, -, e'⟩
        · rcases h with h | h
          · exact absurd h.1 hl
          · exact absurd h.1 hl
        · have hperpj : ∀ g ∈ (gview x j).dirs, inner ℝ g s = 0 := by
            intro g hg
            obtain ⟨i, -, -, rfl⟩ := sees_of_dir x j hg
            rw [unitV, real_inner_smul_left, inner_sub_left, hh i, hh j, sub_self, mul_zero]
          obtain ⟨-, hc1, -, hone⟩ := isOut_facts (dirs_unit x j) h
          have hc2 : c < 1 := by
            refine lt_of_le_of_ne hc1 (fun hc3 => ?_)
            obtain ⟨g, hg, -, hgu⟩ := hone hc3
            obtain ⟨d, hd, hdu⟩ := h.neg
            rw [fr_inner hs1 g u, hperpj g hg, zero_mul, zero_add] at hgu
            have h1 := fr_norm hs1 g
            rw [dirs_unit x j g hg, hperpj g hg] at h1
            have h2 : cross s g ≠ 0 := by intro h3; rw [h3] at h1; norm_num at h1
            rw [fr_inner hs1 d u, hperpj d hd, (mul_eq_zero.mp hgu).resolve_left h2] at hdu
            norm_num at hdu
          have h1 := gain_le x hc j h hs1 (Ne.symm hjm)
            (by rw [rl, inner_sub_left, hh j, sub_self])
          have h2 : max (2 * c) 1 < 2 := max_lt (by linarith) (by norm_num)
          rw [e']
          show inner ℝ ((x j).1 + disp c • u) s < _
          rw [inner_add_left, real_inner_smul_left, hh j]; linarith
        · exact absurd h.2.2.1 hl
        · rw [e', hh j]; linarith
  · -- B: test direction `u`
    have hu := h.unit_u
    obtain ⟨r, hr0, -, hall⟩ := out_all x hc m h
    have hle : ∀ l, inner ℝ (x l).1 u ≤ inner ℝ (x m).1 u := by
      intro l
      by_cases hl : l = m
      · rw [hl]
      have h1 := hall l hl
      have h2 : 0 ≤ r * ‖(x l).1 - (x m).1‖ := mul_nonneg hr0 (norm_nonneg _)
      rw [inner_sub_left] at h1; linarith
    refine fin u (inner ℝ (x m).1 u + 2) hu ?_
      (fun l hl => step_le x hc y hy hu hle (Ne.symm hl) rfl) ?_
    · rw [e]
      show _ ≤ inner ℝ ((x m).1 + disp c • u) u
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      linarith [disp_ge c]
    · obtain ⟨d, hd, hdu⟩ := h.neg
      obtain ⟨j, hj, -, rfl⟩ := sees_of_dir x m hd
      have hjlt : inner ℝ (x j).1 u < inner ℝ (x m).1 u := by
        rw [unitV, real_inner_smul_left, inner_sub_left] at hdu
        by_contra h1; push Not at h1
        have := mul_nonneg (inv_nonneg.mpr (norm_nonneg ((x j).1 - (x m).1))) (sub_nonneg.2 h1)
        linarith
      by_cases hex : ExitCase (gview x j)
      · rcases (exit_height x y hy j hex hu hle).2 with h1 | ⟨m1, m2, h12, h1, h2⟩
        · exact ⟨j, h1⟩
        · exact step_lt x hc y hy hu hle h12 h1 h2 hjlt
      · refine ⟨j, ?_⟩
        have := step_gain x hc y hy j hex hu (Ne.symm hj)
          (by rw [rl, inner_sub_left]; linarith)
        linarith
  · -- X: test direction the normal of the edge
    obtain ⟨-, t, n, H, A, B, D, F⟩ := exit_move x hc m hex (hy m)
    obtain ⟨ja, -, -, -, a1, a2⟩ := F.ea
    obtain ⟨jb, -, -, -, b1, b2⟩ := F.eb
    have hab : ja ≠ jb := by
      intro h1
      rw [h1, b1] at a1
      have := F.AB; linarith
    have hle : ∀ l, inner ℝ (x l).1 n ≤ inner ℝ (x m).1 n + H := by
      intro l
      have := low_all x hc hbd m hex.2.1 F l
      rw [rl, inner_sub_left] at this; linarith
    rw [rl, inner_sub_left] at a2 b2
    have ha : inner ℝ (x ja).1 n = inner ℝ (x m).1 n + H := by linarith
    have hb : inner ℝ (x jb).1 n = inner ℝ (x m).1 n + H := by linarith
    have hd := F.dn
    rw [inner_sub_left] at hd
    refine fin n (inner ℝ (x m).1 n + H + 2) F.hn (by linarith) (fun l _ => ?_)
      (step_lt x hc y hy F.hn hle hab ha hb (l0 := m) (by linarith [F.Hpos]))
    by_cases hl : ja = l
    · exact step_le x hc y hy F.hn hle (fun h1 => hab (hl.trans h1.symm)) hb
    · exact step_le x hc y hy F.hn hle hl ha
  · -- a Red robot never stays
    exfalso
    obtain ⟨u, -, hle, l, hl⟩ := hbd m (by rw [← e]; exact hm)
    have hlm : l ≠ m := by
      rintro rfl; rw [sub_self, inner_zero_left] at hl; exact lt_irrefl _ hl
    apply hnb
    refine bd_of_half _ (dirs_unit x m) u (fun d hd => ?_) ?_
    · obtain ⟨j, -, -, rfl⟩ := sees_of_dir x m hd
      rw [unitV, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hle j)
    · by_contra hno
      push Not at hno
      have h1 := away_of_seen x hc m (-u) (fun q hq => by
        have h2 := hno (unitV (q - (x m).1)) (by
          classical
          exact Finset.mem_image_of_mem (fun y => unitV (y - (gview x m).own)) hq)
        have hq0 : q - (x m).1 ≠ 0 := sub_ne_zero.mpr (pts_ne_own x m q hq)
        rw [unitV, real_inner_smul_left] at h2
        have h3 : 0 ≤ inner ℝ (q - (x m).1) u := by
          by_contra h4; push Not at h4
          have := mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hq0)) h4
          linarith
        rw [inner_neg_left, real_inner_comm]; linarith) l hlm
      rw [inner_neg_left, real_inner_comm] at h1
      linarith

/-! ## The run -/

/-- Along a global run from a fat start every configuration is fat and satisfies both invariants:
Red robots are 2 away from all Off robots in some direction, and they are on the hull boundary. -/
theorem run_inv {k : ℕ} {c : Config k} (hc : FatConfig c) {xs : ℕ → LConf k}
    (hr : IsRun c xs) (t : ℕ) : FatConfig (pos (xs t)) ∧ RedSep (xs t) ∧ RedHull (xs t) := by
  induction t with
  | zero =>
    rw [hr.init]
    exact ⟨hc, fun m hm => absurd hm (by simp [startConf]),
      fun m hm => absurd hm (by simp [startConf])⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    exact ⟨(swept_step _ h1 h2 h3 _ (hr.mem_moves t)).fatConfig_endpoints.2,
      redSep_step _ h1 h2 h3 _ (hr.mem_moves t), redHull_step _ h1 h3 _ (hr.mem_moves t)⟩

/-- **(R-exitcorner)** In a round of a global run from a fat start, an exit move (rule X) and a move
of rule B of another robot keep every pair of independently chosen swept points at distance at
least 2. -/
theorem exit_corner_clear {k : ℕ} {c : Config k} (hc : FatConfig c) {xs : ℕ → LConf k}
    (hr : IsRun c xs) (t : ℕ) (i j : Fin k) (hij : i ≠ j) (hi : ExitCase (gview (xs t) i))
    (_hj : (gview (xs t) j).Bd) :
    ∀ p ∈ segment ℝ (pos (xs t) i) (pos (xs (t + 1)) i),
      ∀ q ∈ segment ℝ (pos (xs t) j) (pos (xs (t + 1)) j), 2 ≤ dist p q := by
  obtain ⟨h1, h2, h3⟩ := run_inv hc hr t
  exact exit_vs_any _ h1 h2 h3 _ (hr.mem_moves t) i j hij hi

/-- **No collision**: every round of a global run from a fat start is swept-free under the contact
rule of [Alsaedi2022Fat] p. 5 (`.touchAllowed`: distance at least 2 at all times). -/
theorem swept_run {k : ℕ} {c : Config k} (hc : FatConfig c) {xs : ℕ → LConf k}
    (hr : IsRun c xs) (t : ℕ) :
    SweptFree .touchAllowed (pos (xs t)) (pos (xs (t + 1))) := by
  obtain ⟨h1, h2, h3⟩ := run_inv hc hr t
  exact swept_step _ h1 h2 h3 _ (hr.mem_moves t)

end MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi
