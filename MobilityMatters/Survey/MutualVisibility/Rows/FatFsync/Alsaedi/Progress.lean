module

public import MobilityMatters.Survey.MutualVisibility.Rows.FatFsync.Alsaedi.Safety
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-!
# Fat robots, FSYNC (Alsaedi route): every robot of `alProg` turns Red within O(k) rounds

Hub task #5726, piece of #925 (Contract A approved 21 Dec 2026), over the program `h2` (coordinator's
ruling of 22 Dec 06:1x; rules R1, R0, B, X in `Alsaedi/Program.lean`).  Status: PROVED (all
statements).  `all_red` was false for two earlier programs (Lean `ownscratch/lane1/Cex5726.lean`,
`ownscratch/lane3/Cex5726.lean`).

Proof (after Lean `ownscratch/lane6/t925/PROOF.md` section 4, with a discrete form of its Lemma 2).
* `hull_gap`: Off robots do not move, and in a round that does not start on one line a highest robot
  in direction `φ` rises by at least 1 (`hull_up`).  Two rounds from a collinear start either leave
  the line or make all robots Red (`col_two`), so `C₁ = 2`.
* `exit_edge` (`C₀ = 500`): a clear point is a point of a hull edge at least 5 from both ends whose
  nearest Off point is a robot (`Clear`).  Of `k + 1` directions close to a given one two would end
  within 5 of the same robot if none ended in a clear point (`window`).  Take the clear point with
  the shortest path (`clear_min`): a path turned towards the edge normal is shorter (`closer`), so it
  leans by at most `1/10` from the normal, and both ends of the edge are in front (`min_front`).
* `exit_of_edge` (`C₂ = 4`): every Red robot is on the hull boundary, so it is more than 3 from the
  path (`ep_clear`); a blocker of an end is in front of the path if Off, and on the edge or within 2
  of the path if Red (`edge_sees`).
* `all_red`: from round `500 k + 2` on some Off robot exits in every round.

| source | Lean name | status |
|---|---|---|
| PROOF.md Lemma 1(a) and "Gap" (perimeter growth, cf. [Alsaedi2022Fat] Lemma 5) | `hull_gap` | PROVED |
| PROOF.md Lemma 2, geometric part, over the hull edges: an edge between consecutive Red robots with an almost perpendicular path that points away from all Off robots | `exit_edge` | PROVED |
| PROOF.md Lemma 2, second part: that path is an allowed exit of the view (sight, corridor) | `exit_of_edge` | PROVED |
| PROOF.md Lemma 2 | `exit_exists` | PROVED |
| [Alsaedi2022Fat] Lemmas 12-13 p. 15 with Lemma 5 (perimeter growth, one exit per round), for `alProg` | `all_red` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi

open MobilityMatters.Plane MobilityMatters.Assemble.Plane

/-- Every Off robot is at least `ρ` inside the hull: in every direction some robot is at least `ρ`
further than it. -/
def OffDeep {k : ℕ} (x : LConf k) (ρ : ℝ) : Prop :=
  ∀ i, (x i).2 = 0 → ∀ u : P, ‖u‖ = 1 → ∃ l, ρ ≤ inner ℝ ((x l).1 - (x i).1) u

/-- An almost perpendicular exit path over a hull edge, in terms of all robots: `ja`, `jb` are
consecutive Red robots on a supporting line with outward unit normal `n`, the point `p` of their
segment is at least 4 from both, the Off robot `i` is strictly inside, and the path from `i` to
`p + 2 n` points away from every Off robot, leans at most `1/10` from `n` and has `ja`, `jb` in
front. -/
structure EdgePath {k : ℕ} (x : LConf k) (i ja jb : Fin k) (n p : P) : Prop where
  off : (x i).2 = 0
  red_a : (x ja).2 = 1
  red_b : (x jb).2 = 1
  mem : p ∈ segment ℝ (x ja).1 (x jb).1
  far_a : 4 ≤ dist p (x ja).1
  far_b : 4 ≤ dist p (x jb).1
  unit_n : ‖n‖ = 1
  perp : inner ℝ ((x jb).1 - (x ja).1) n = 0
  support : ∀ l, inner ℝ ((x l).1 - (x ja).1) n ≤ 0
  consecutive : ∀ l, (x l).1 ∉ openSegment ℝ (x ja).1 (x jb).1
  inside : inner ℝ ((x i).1 - (x ja).1) n < 0
  away : ∀ l, (x l).2 = 0 → inner ℝ (p + (2 : ℝ) • n - (x i).1) ((x l).1 - (x i).1) ≤ 0
  lean : |inner ℝ (p + (2 : ℝ) • n - (x i).1) ((x jb).1 - (x ja).1)| ≤
    1 / 10 * (‖p + (2 : ℝ) • n - (x i).1‖ * ‖(x jb).1 - (x ja).1‖)
  /-- Both ends of the edge are in front of the robot (not a consequence of `lean`: on a long edge an
  end can be far behind; PROOF.md, (x5), gets it from the choice of the path). -/
  front_a : 0 < inner ℝ (p + (2 : ℝ) • n - (x i).1) ((x ja).1 - (x i).1)
  front_b : 0 < inner ℝ (p + (2 : ℝ) • n - (x i).1) ((x jb).1 - (x i).1)

/-! ## Helpers: views and lines -/

/-- A vector perpendicular to `s` is a multiple of the unit vector `w` perpendicular to `s`. -/
theorem line_rep {w s v : P} (hw : ‖w‖ = 1) (hs : ‖s‖ = 1) (hws : inner ℝ w s = 0)
    (hv : inner ℝ v s = 0) : v = inner ℝ v w • w := by
  have h := bas_norm hw hs hws (v - inner ℝ v w • w)
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv, hws,
    real_inner_self_eq_norm_sq, hw] at h
  have h1 : ‖v - inner ℝ v w • w‖ = 0 := by
    have : ‖v - inner ℝ v w • w‖ ^ 2 = 0 := by rw [h]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp h1)

/-- A seen centre is the centre of a seen robot. -/
theorem sees_of_pts {k : ℕ} (x : LConf k) (m : Fin k) {q : P} (hq : q ∈ (gview x m).pts) :
    ∃ j, j ≠ m ∧ SeesFatBoundary (pos x) m j ∧ (x j).1 = q := by
  classical
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨j, hj, hs, e⟩ := sees_of_mem_seen x m hg
  exact ⟨j, hj, hs, by rw [e]⟩

/-! ## Helpers: the hull step (`hull_gap`) -/

/-- A third robot whose centre lies on the centre segment of `i` and `j` blocks their sight. -/
theorem blocked_of_mem_segment {k : ℕ} (c : Config k) {i j l : Fin k} (hli : l ≠ i) (hlj : l ≠ j)
    (hl : c l ∈ segment ℝ (c i) (c j)) : ¬ SeesFatBoundary c i j := by
  rintro ⟨p, hp, q, hq, h⟩
  obtain ⟨a, b, ha, hb, hab, hcl⟩ := hl
  have hm : a • p + b • q ∈ segment ℝ p q ∩ Metric.closedBall (c l) 1 := by
    refine ⟨⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, ← hcl, dist_eq_norm]
    have : a • p + b • q - (a • c i + b • c j) = a • (p - c i) + b • (q - c j) := by
      simp only [smul_sub]; abel
    rw [this]
    calc ‖a • (p - c i) + b • (q - c j)‖ ≤ ‖a • (p - c i)‖ + ‖b • (q - c j)‖ := norm_add_le _ _
      _ = a * ‖p - c i‖ + b * ‖q - c j‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = 1 := by
          rw [← dist_eq_norm, ← dist_eq_norm, Metric.mem_sphere.mp hp, Metric.mem_sphere.mp hq]
          linarith
  rw [h l hli hlj] at hm
  exact hm

/-- All centres are on one line (with unit normal `s`). -/
def Col {k : ℕ} (x : LConf k) : Prop := ∃ s : P, ‖s‖ = 1 ∧ ∀ i j, inner ℝ (rl x i j) s = 0

/-- It is enough to look from one robot. -/
theorem col_of_one {k : ℕ} (x : LConf k) (m : Fin k) {s : P} (hs1 : ‖s‖ = 1)
    (hs : ∀ l, inner ℝ (rl x m l) s = 0) : Col x :=
  ⟨s, hs1, fun i j => by
    have e : rl x i j = rl x m j - rl x m i := by simp only [rl]; abel
    rw [e, inner_sub_left, hs, hs, sub_zero]⟩

/-- The seen directions are on the lower side when all robots are. -/
theorem dirs_low {k : ℕ} (x : LConf k) (m : Fin k) {φ : P}
    (h : ∀ l, inner ℝ (rl x m l) φ ≤ 0) : ∀ e ∈ (gview x m).dirs, inner ℝ e φ ≤ 0 := by
  intro e he
  obtain ⟨j, -, -, rfl⟩ := sees_of_dir x m he
  rw [unitV, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (h j)

/-- A highest robot of a configuration that is not collinear is on the hull boundary of its view. -/
theorem bd_of_low {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hcol : ¬ Col x) (m : Fin k)
    {φ : P} (hφ : ‖φ‖ = 1) (h : ∀ l, inner ℝ (rl x m l) φ ≤ 0) : (gview x m).Bd := by
  by_contra hnb
  refine hcol (col_of_one x m hφ (perp_all x hc m fun q hq => ?_))
  obtain ⟨j, hj, hs, rfl⟩ := sees_of_pts x m hq
  by_contra hne
  have hlt : inner ℝ (rl x m j) φ < 0 := lt_of_le_of_ne (h j) hne
  refine hnb (bd_of_half _ (dirs_unit x m) φ (dirs_low x m h)
    ⟨unitV (rl x m j), dir_mem x hc hj hs, ?_⟩)
  rw [unitV, real_inner_smul_left]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (fat_ne x hc hj))) hlt

/-- **Lemma 1(a)**: rule B gains at least 1 in every direction of the normal cone. -/
theorem gain_ge {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hcol : ¬ Col x) (m : Fin k)
    {u : P} {c : ℝ} (h : (gview x m).IsOut u c) {φ : P} (hφ : ‖φ‖ = 1)
    (hle : ∀ l, inner ℝ (rl x m l) φ ≤ 0) : 1 ≤ disp c * inner ℝ u φ := by
  classical
  have hD := dirs_unit x m
  have hdir := dirs_low x m hle
  obtain ⟨e, he, f, hf, hef, -, he0, hcd, hdeg⟩ := h.ext
  obtain ⟨d, hd, hdn⟩ := h.neg
  have hu := h.unit_u
  have hne : e ≠ f := by
    intro hEq
    obtain ⟨hS, -⟩ := hdeg hEq
    obtain ⟨s, hs1, hs⟩ := perp_unit e
    refine hcol (col_of_one x m hs1 (perp_all x hc m fun q hq => ?_))
    have h1 : unitV (q - (x m).1) ∈ (gview x m).dirs :=
      Finset.mem_image_of_mem (fun y => unitV (y - (gview x m).own)) hq
    rw [hS, Finset.mem_singleton] at h1
    have h2 := norm_smul_unitV (sub_ne_zero.mpr (pts_ne_own x m q hq))
    change q - (x m).1 = ‖q - (x m).1‖ • unitV (q - (x m).1) at h2
    rw [h2, h1, real_inner_smul_left, hs, mul_zero]
  have e1 := fr_norm hu e
  have f1 := fr_norm hu f
  have p1 := fr_norm hu φ
  have ef := fr_norm hu (e - f)
  have ie := hdir e he
  have if' := hdir f hf
  have id' := hdir d hd
  rw [fr_inner hu] at ie if' id'
  rw [hD e he] at e1
  rw [hD f hf, ← hef] at f1
  rw [hφ] at p1
  rw [inner_sub_left, hef, sub_self, cross_sub_r] at ef
  have hnef : 0 < ‖e - f‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [← hef] at if'
  rw [real_inner_comm φ u]
  set α := inner ℝ φ u
  set β := cross u φ
  set A := cross u e
  set B := cross u f
  set S := inner ℝ e u
  have hAB : A ≠ B := by
    intro h; rw [h] at ef
    have := pow_pos hnef 2
    rw [ef] at this; norm_num at this
  have hB : B = -A := by
    have h2 : (A - B) * (A + B) = 0 := by linear_combination f1 - e1
    have h3 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hAB)
    linarith
  rw [hB] at if' ef
  have hA0 : A ≠ 0 := by rintro h; apply hAB; rw [hB, h, neg_zero]
  have hcp : 0 < c := by rw [hcd]; linarith
  have hcA : c ^ 2 = A ^ 2 := by rw [hcd, div_pow, ef]; ring
  have hα : 0 < α := by
    by_contra hα
    push Not at hα
    have h1 : 0 ≤ S * α := mul_nonneg_of_nonpos_of_nonpos he0 hα
    have h2 : A * β = 0 := by linarith
    have h3 : β = 0 := (mul_eq_zero.mp h2).resolve_left hA0
    rw [h3] at p1 id'
    have h4 : α = -1 := by
      have : (α - 1) * (α + 1) = 0 := by linear_combination -p1
      rcases mul_eq_zero.mp this with h | h <;> linarith
    rw [h4] at id'; linarith
  have h5 : (A * β) ^ 2 ≤ (-(S * α)) ^ 2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  rw [neg_sq] at h5
  have hcα : c ≤ α := by
    apply le_of_sq_le_sq _ hα.le
    rw [hcA]
    have e2 : A ^ 2 * (α ^ 2 + β ^ 2) = A ^ 2 := by rw [← p1]; ring
    have e3 : α ^ 2 * (S ^ 2 + A ^ 2) = α ^ 2 := by rw [← e1]; ring
    nlinarith
  calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hcp.ne').symm
    _ ≤ disp c * α := mul_le_mul (le_max_right _ _) hcα hcp.le (by linarith [disp_ge c])

/-- **Hull step**: a robot that is highest in direction `φ` rises by at least 1. -/
theorem hull_up {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hcol : ¬ Col x) (y : LConf k)
    (hy : ∀ i, y i ∈ (gview x i).Moves) (m : Fin k) {φ : P} (hφ : ‖φ‖ = 1)
    (h : ∀ l, inner ℝ (rl x m l) φ ≤ 0) : 1 ≤ inner ℝ ((y m).1 - (x m).1) φ := by
  have hb := bd_of_low x hc hcol m hφ h
  rcases moves_cases x m (hy m) with ⟨-, -, s, hs1, hs, -⟩ | ⟨-, u, c, hu, e⟩ | ⟨hex, -⟩ | ⟨-, hnb, -⟩
  · exact absurd (col_of_one x m hs1 (perp_all x hc m hs)) hcol
  · rw [e]
    show 1 ≤ inner ℝ ((x m).1 + disp c • u - (x m).1) φ
    rw [add_sub_cancel_left, real_inner_smul_left]
    exact gain_ge x hc hcol m hu hφ h
  · exact absurd hb hex.2.1
  · exact absurd hb hnb

/-- One round makes all Off robots deeper by 1. -/
theorem deep_step {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hcol : ¬ Col x) (y : LConf k)
    (hy : ∀ i, y i ∈ (gview x i).Moves) {ρ : ℝ} (hd : OffDeep x ρ) : OffDeep y (ρ + 1) := by
  intro i hi u hu
  have hix := off_stay x i (y i) (hy i) hi
  rw [hix] at hi ⊢
  obtain ⟨l, hl⟩ := hd i hi u hu
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => inner ℝ (x j).1 u)
    ⟨i, Finset.mem_univ _⟩
  have hm' : ∀ j, inner ℝ (rl x m j) u ≤ 0 := fun j => by
    rw [rl, inner_sub_left]; linarith [hm j (Finset.mem_univ _)]
  have h1 := hull_up x hc hcol y hy m hu hm'
  have h2 := hm l (Finset.mem_univ _)
  refine ⟨m, ?_⟩
  rw [inner_sub_left] at hl h1 ⊢
  linarith

/-- A configuration with an Off robot at positive depth is not collinear. -/
theorem not_col_of_deep {k : ℕ} (x : LConf k) {ρ : ℝ} (hρ : 0 < ρ) (hd : OffDeep x ρ) {i : Fin k}
    (hi : (x i).2 = 0) : ¬ Col x := by
  rintro ⟨s, hs, h⟩
  obtain ⟨l, hl⟩ := hd i hi s hs
  have := h i l
  rw [rl] at this
  linarith

/-- A robot of a view that is not on the hull boundary has a robot strictly above it in every
direction, or all robots at its height. -/
theorem above_of_not_bd {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (m : Fin k)
    (hnb : ¬ (gview x m).Bd) (u : P) : (∃ j, 0 < inner ℝ (rl x m j) u) ∨
      ∀ j, inner ℝ (rl x m j) u = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, j0, hj0⟩ := hcon
  apply hj0
  refine perp_all x hc m (fun q hq => ?_) j0
  obtain ⟨j, hj, hs, rfl⟩ := sees_of_pts x m hq
  by_contra hne
  have hlt : inner ℝ (rl x m j) u < 0 := lt_of_le_of_ne (h1 j) hne
  refine hnb (bd_of_half _ (dirs_unit x m) u (dirs_low x m h1)
    ⟨unitV (rl x m j), dir_mem x hc hj hs, ?_⟩)
  rw [unitV, real_inner_smul_left]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (fat_ne x hc hj))) hlt

/-- **An end robot of a line sees one robot** and leaves the line by 2 (rule R1). -/
theorem end_moves {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (h0 : ∀ i, (x i).2 = 0) {w : P}
    (hw : ‖w‖ = 1) (hl : ∀ i j, rl x i j = inner ℝ (rl x i j) w • w) (m : Fin k)
    (hend : ∀ j, inner ℝ (rl x m j) w ≤ 0) {j0 : Fin k} (hj0 : j0 ≠ m) {y : P × Fin 2}
    (hy : y ∈ (gview x m).Moves) :
    ∃ s : P, ‖s‖ = 1 ∧ inner ℝ w s = 0 ∧ y = ((x m).1 + (2 : ℝ) • s, 1) := by
  classical
  have hneg : ∀ j, j ≠ m → inner ℝ (rl x m j) w < 0 := fun j hj => by
    refine lt_of_le_of_ne (hend j) fun h => fat_ne x hc hj ?_
    have := hl m j
    rw [h, zero_smul] at this; exact this
  -- of two robots on one side the nearer one blocks
  have key : ∀ j j', j ≠ m → j' ≠ m → SeesFatBoundary (pos x) m j' →
      inner ℝ (rl x m j') w ≤ inner ℝ (rl x m j) w → j = j' := by
    intro j j' hj hj' hs hle
    by_contra hne
    refine blocked_of_mem_segment (pos x) hj hne ?_ hs
    have h1 := hneg j hj
    have h2 := hneg j' hj'
    refine Swept.seg_param.2 ⟨inner ℝ (rl x m j) w / inner ℝ (rl x m j') w,
      ⟨div_nonneg_of_nonpos h1.le h2.le, (div_le_one_of_neg h2).mpr hle⟩, ?_⟩
    have e : pos x j' - pos x m = rl x m j' := rfl
    rw [e, hl m j', smul_smul]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hw]
    rw [one_pow, mul_one, div_mul_cancel₀ _ h2.ne, ← hl m j]
    show (x m).1 + ((x j).1 - (x m).1) = (x j).1
    abel
  obtain ⟨l, hlm, hls, -⟩ := Swept.firstHit_seen (pos x) hc m j0 hj0.symm
  have hpl := mem_pts_of_sees x m l hlm (sub_ne_zero.mp (fat_ne x hc hlm)) hls
  have hL : (gview x m).LineCase := by
    refine ⟨h0 m, Finset.card_eq_one.mpr ⟨(x l).1, ?_⟩⟩
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      obtain ⟨j, hj, hs, rfl⟩ := sees_of_pts x m hq
      rcases le_total (inner ℝ (rl x m j) w) (inner ℝ (rl x m l) w) with h | h
      · rw [key l j hlm hj hs h]
      · rw [key j l hj hlm hls h]
    · rintro rfl; exact hpl
  rw [GView.Moves, ite_eq_left (Or.inl hL)] at hy
  obtain ⟨s, hs, hp, e⟩ := hy
  refine ⟨s, hs, ?_, e⟩
  have h1 : inner ℝ (rl x m l) s = 0 := hp _ hpl
  rw [hl m l, real_inner_smul_left] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hneg l hlm).ne

/-- **An inner robot of a line of Off robots stays.** -/
theorem inner_stays {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (h0 : ∀ i, (x i).2 = 0) {w : P}
    (hl : ∀ i j, rl x i j = inner ℝ (rl x i j) w • w) (m : Fin k) {a b : Fin k}
    (ha : 0 < inner ℝ (rl x m a) w) (hb : inner ℝ (rl x m b) w < 0) {y : P × Fin 2}
    (hy : y ∈ (gview x m).Moves) : y = x m := by
  classical
  have hseen : ∀ g ∈ (gview x m).seen, g.2 = 0 := fun g hg => by
    obtain ⟨j, -, -, rfl⟩ := sees_of_mem_seen x m hg
    exact h0 j
  -- no direction `v` with all robots weakly below, unless `v` is perpendicular to the line
  have two : ∀ v : P, (∀ j, j ≠ m → inner ℝ v (rl x m j) ≤ 0) → inner ℝ v w = 0 := by
    intro v hv
    have h1 := hv a (by rintro rfl; rw [rl, sub_self, inner_zero_left] at ha; exact lt_irrefl _ ha)
    have h2 := hv b (by rintro rfl; rw [rl, sub_self, inner_zero_left] at hb; exact lt_irrefl _ hb)
    rw [hl m a, real_inner_smul_right] at h1
    rw [hl m b, real_inner_smul_right] at h2
    apply le_antisymm
    · by_contra h; push Not at h; have := mul_pos ha h; linarith
    · by_contra h; push Not at h; have := mul_pos_of_neg_of_neg hb h; linarith
  rcases moves_cases x m hy with ⟨hLM, -⟩ | ⟨-, u, c, hu, -⟩ | ⟨hex, -⟩ | ⟨-, -, e⟩
  · exfalso
    rcases hLM with hL | hM
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hL.2
      have hqm : q ∈ (gview x m).pts := by rw [hq]; exact Finset.mem_singleton_self _
      obtain ⟨j, hj, -, hjq⟩ := sees_of_pts x m hqm
      have h1 := two (-(rl x m j)) (fun l hl' => away_of_seen x hc m _ (fun q' hq' => by
        rw [hq, Finset.mem_singleton] at hq'
        rw [hq', ← hjq, inner_neg_left]
        exact neg_nonpos.mpr real_inner_self_nonneg) l hl')
      rw [inner_neg_left, neg_eq_zero] at h1
      have h2 := hl m j
      rw [h1, zero_smul] at h2
      exact fat_ne x hc hj h2
    · obtain ⟨-, hr, p, q, -, hpq, -⟩ := hM
      have hp : p ∈ (gview x m).pts := by rw [hpq]; exact Finset.mem_insert_self _ _
      obtain ⟨g, hg, -⟩ := Finset.mem_image.mp hp
      have h1 := hr g hg
      rw [hseen g hg] at h1; exact absurd h1 (by decide)
  · exfalso
    obtain ⟨s, hs0, -, hall⟩ := out_all x hc m hu
    have h1 := two u (fun j hj => by
      rw [real_inner_comm]
      have h2 := hall j hj
      have h3 := mul_nonneg hs0 (norm_nonneg ((x j).1 - (x m).1))
      rw [rl]; linarith)
    obtain ⟨d, hd, hdn⟩ := hu.neg
    obtain ⟨j, -, -, rfl⟩ := sees_of_dir x m hd
    change inner ℝ (unitV (rl x m j)) u < 0 at hdn
    have h1' : inner ℝ w u = 0 := by rw [real_inner_comm]; exact h1
    rw [unitV, real_inner_smul_left, hl m j, real_inner_smul_left, h1', mul_zero, mul_zero] at hdn
    exact lt_irrefl _ hdn
  · exfalso
    obtain ⟨-, -, -, a', b', n, p, hx⟩ := hex
    exact absurd (hseen _ hx.ha) (by simp)
  · exact e

/-- The middle robot of three robots on one line sees the others. -/
theorem mid_sees {k : ℕ} (y : LConf k) (hy : FatConfig (pos y)) {m i j : Fin k} {w' : P}
    (hw' : ‖w'‖ = 1) {p q : ℝ} (hi : rl y m i = p • w') (hj : rl y m j = q • w') (hpq : p * q < 0)
    (hq : 2 ≤ |q|) (him : i ≠ m) (hall : ∀ l, l = m ∨ l = i ∨ l = j) :
    SeesFatBoundary (pos y) m i := by
  obtain ⟨l, hlm, hls, v, hv, hvb⟩ := Swept.firstHit_seen (pos y) hy m i him.symm
  rcases hall l with h | h | h
  · exact absurd h hlm
  · rw [← h]; exact hls
  · exfalso
    rw [h] at hvb
    obtain ⟨τ, ⟨h1, -⟩, rfl⟩ := Swept.seg_param.1 hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hvb
    have e : pos y m + τ • (pos y i - pos y m) - pos y j = (τ * p - q) • w' := by
      have e1 : pos y m + τ • (pos y i - pos y m) - pos y j = τ • rl y m i - rl y m j := by
        simp only [rl, pos]; abel
      rw [e1, hi, hj, smul_smul, ← sub_smul]
    rw [e, norm_smul, hw', mul_one, Real.norm_eq_abs, abs_le] at hvb
    rcases le_abs.mp hq with h | h
    · have hp : p ≤ 0 := by
        by_contra h'; push Not at h'
        have := mul_pos h' (show 0 < q by linarith); linarith
      have := mul_nonpos_of_nonneg_of_nonpos h1 hp
      linarith
    · have hp : 0 ≤ p := by
        by_contra h'; push Not at h'
        have := mul_pos_of_neg_of_neg h' (show q < 0 by linarith); linarith
      have := mul_nonneg h1 hp
      linarith

/-- A point between two points of a line. -/
theorem mid_open {o a b w' : P} {p q : ℝ} (ha : a - o = p • w') (hb : b - o = q • w')
    (hpq : p * q < 0) : o ∈ openSegment ℝ a b := by
  have hne : q - p ≠ 0 := by
    intro h
    have : q = p := by linarith
    rw [this] at hpq
    linarith [mul_self_nonneg p]
  rw [openSegment_eq_image']
  refine ⟨-p / (q - p), ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · have hp : 0 < p := by
        by_contra h'; push Not at h'
        have := mul_nonneg_of_nonpos_of_nonpos h' (show q ≤ 0 by linarith); linarith
      have hq : q < 0 := by
        by_contra h'; push Not at h'
        have := mul_nonneg hp.le h'; linarith
      exact ⟨div_pos_of_neg_of_neg (by linarith) h, (div_lt_one_of_neg h).mpr (by linarith)⟩
    · have hp : p < 0 := by
        by_contra h'; push Not at h'
        have := mul_nonneg h' (show 0 ≤ q by linarith); linarith
      have hq : 0 < q := by
        by_contra h'; push Not at h'
        have := mul_nonneg_of_nonpos_of_nonpos hp.le h'; linarith
      exact ⟨div_pos (by linarith) h, (div_lt_one h).mpr (by linarith)⟩
  · have e1 : b - a = (q - p) • w' := by
      rw [sub_smul, ← ha, ← hb]; abel
    show a + (-p / (q - p)) • (b - a) = o
    rw [e1, smul_smul, div_mul_cancel₀ _ hne, neg_smul, ← ha]; abel

/-- **A collinear start**: if two rounds are played on one line each, all robots are Red. -/
theorem col_two {k : ℕ} (x y z : LConf k) (hk : 2 ≤ k) (hx : FatConfig (pos x))
    (hy : FatConfig (pos y)) (h0 : ∀ i, (x i).2 = 0) (hxy : ∀ i, y i ∈ (gview x i).Moves)
    (hyz : ∀ i, z i ∈ (gview y i).Moves) (cx : Col x) (cy : Col y) (m : Fin k) :
    (z m).2 ≠ 0 := by
  classical
  intro hm
  have ezy := off_stay y m _ (hyz m) hm
  have hmy : (y m).2 = 0 := by rw [← ezy]; exact hm
  have eyx := off_stay x m _ (hxy m) hmy
  obtain ⟨s, hs, hcx⟩ := cx
  obtain ⟨w, hw, hsw⟩ := perp_unit s
  have hws : inner ℝ w s = 0 := by rw [real_inner_comm]; exact hsw
  have hl : ∀ i j, rl x i j = inner ℝ (rl x i j) w • w := fun i j => line_rep hw hs hws (hcx i j)
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨o, ho⟩ := exists_ne m
  have hne : inner ℝ (rl x m o) w ≠ 0 := fun h => by
    have := hl m o; rw [h, zero_smul] at this; exact fat_ne x hx ho this
  -- `m` stays, so it is not on the hull boundary
  have hnb : ¬ (gview x m).Bd := by
    intro hb
    rcases moves_cases x m (hxy m) with ⟨-, -, s, -, -, e⟩ | ⟨-, u, c, -, e⟩ | ⟨-, a, b, n, p, -, e⟩ |
      ⟨-, h, -⟩
    · rw [e] at hmy; exact absurd hmy (by simp)
    · rw [e] at hmy; exact absurd hmy (by simp)
    · rw [e] at hmy; exact absurd hmy (by simp)
    · exact h hb
  obtain ⟨a0, ha0⟩ := (above_of_not_bd x hx m hnb w).resolve_right fun h => hne (h o)
  obtain ⟨b0, hb0⟩ := (above_of_not_bd x hx m hnb (-w)).resolve_right fun h => hne (by
    have := h o; rwa [inner_neg_right, neg_eq_zero] at this)
  rw [inner_neg_right] at hb0
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun j => inner ℝ (rl x m j) w)
    ⟨m, Finset.mem_univ _⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ (fun j => inner ℝ (rl x m j) w)
    ⟨m, Finset.mem_univ _⟩
  have ha1 : 0 < inner ℝ (rl x m a) w := lt_of_lt_of_le ha0 (ha a0 (Finset.mem_univ _))
  have hb1 : inner ℝ (rl x m b) w < 0 := lt_of_le_of_lt (hb b0 (Finset.mem_univ _)) (by linarith)
  have hmm : inner ℝ (rl x m m) w = 0 := by rw [rl, sub_self, inner_zero_left]
  have ham : a ≠ m := by rintro rfl; linarith
  have hbm : b ≠ m := by rintro rfl; linarith
  have hsub : ∀ i j, inner ℝ (rl x i j) w = inner ℝ (rl x m j) w - inner ℝ (rl x m i) w :=
    fun i j => by rw [← inner_sub_left]; congr 1; simp only [rl]; abel
  obtain ⟨sa, hsa, hwa, ea⟩ := end_moves x hx h0 hw hl a (fun j => by
    rw [hsub]; linarith [ha j (Finset.mem_univ _)]) ham.symm (hxy a)
  have hl' : ∀ i j, rl x i j = inner ℝ (rl x i j) (-w) • (-w) := fun i j => by
    rw [inner_neg_right, neg_smul_neg]; exact hl i j
  obtain ⟨sb, hsb, hwb, eb⟩ := end_moves x hx h0 (by rw [norm_neg]; exact hw) hl' b (fun j => by
    rw [inner_neg_right, hsub]; linarith [hb j (Finset.mem_univ _)]) hbm.symm (hxy b)
  rw [inner_neg_left, neg_eq_zero] at hwb
  obtain ⟨s', hs', hcy⟩ := cy
  have ya : rl y m a = inner ℝ (rl x m a) w • w + (2 : ℝ) • sa := by
    rw [← hl m a, rl, rl, ea, eyx]; show (x a).1 + (2 : ℝ) • sa - (x m).1 = _; abel
  have yb : rl y m b = inner ℝ (rl x m b) w • w + (2 : ℝ) • sb := by
    rw [← hl m b, rl, rl, eb, eyx]; show (x b).1 + (2 : ℝ) • sb - (x m).1 = _; abel
  -- there is no fourth robot
  have h3 : ∀ j, j = m ∨ j = a ∨ j = b := by
    intro j
    by_contra hj
    push Not at hj
    obtain ⟨hjm, hja, hjb⟩ := hj
    have dist0 : ∀ i j : Fin k, i ≠ j → inner ℝ (rl x m i) w ≠ inner ℝ (rl x m j) w := by
      intro i j hij h
      have h1 := hl i j
      rw [hsub, h, sub_self, zero_smul] at h1
      exact fat_ne x hx hij.symm h1
    have h1 := lt_of_le_of_ne (ha j (Finset.mem_univ _)) (dist0 j a hja)
    have h2 := lt_of_le_of_ne (hb j (Finset.mem_univ _)) (dist0 b j (Ne.symm hjb))
    have ej := inner_stays x hx h0 hl j (a := a) (b := b) (by rw [hsub]; linarith)
      (by rw [hsub]; linarith) (hxy j)
    have h4 := hcy m j
    have e4 : rl y m j = rl x m j := by rw [rl, rl, ej, eyx]
    rw [e4, hl m j, real_inner_smul_left] at h4
    have h5 : inner ℝ w s' = 0 := (mul_eq_zero.mp h4).resolve_left (by
      have := dist0 j m hjm; rwa [hmm] at this)
    have h6 := hcy m a
    rw [ya, inner_add_left, real_inner_smul_left, real_inner_smul_left, h5] at h6
    have h7 : inner ℝ sa s' = 0 := by linarith
    have h8 := bas_norm hw hsa hwa s'
    rw [real_inner_comm, h5, real_inner_comm, h7, hs'] at h8
    norm_num at h8
  -- `m` is between the two Red robots
  obtain ⟨w', hw', hsw'⟩ := perp_unit s'
  have hws' : inner ℝ w' s' = 0 := by rw [real_inner_comm]; exact hsw'
  have la := line_rep hw' hs' hws' (hcy m a)
  have lb := line_rep hw' hs' hws' (hcy m b)
  set pa := inner ℝ (rl y m a) w'
  set pb := inner ℝ (rl y m b) w'
  have ca : pa * inner ℝ w' w = inner ℝ (rl x m a) w := by
    rw [← real_inner_smul_left, ← la, ya, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hw, real_inner_comm w sa, hwa]; ring
  have cb : pb * inner ℝ w' w = inner ℝ (rl x m b) w := by
    rw [← real_inner_smul_left, ← lb, yb, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hw, real_inner_comm w sb, hwb]; ring
  have hpab : pa * pb < 0 := by
    have h1 : (pa * inner ℝ w' w) * (pb * inner ℝ w' w) < 0 := by
      rw [ca, cb]; exact mul_neg_of_pos_of_neg ha1 hb1
    have h2 : (pa * pb) * inner ℝ w' w ^ 2 < 0 := by linarith [h1, (by ring :
      (pa * inner ℝ w' w) * (pb * inner ℝ w' w) = (pa * pb) * inner ℝ w' w ^ 2)]
    by_contra h; push Not at h
    have := mul_nonneg h (sq_nonneg (inner ℝ w' w)); linarith
  have hda : 2 ≤ |pa| := by
    have h1 : 2 ≤ dist (pos y a) (pos y m) := hy a m ham
    rw [dist_eq_norm] at h1
    change 2 ≤ ‖rl y m a‖ at h1
    rwa [la, norm_smul, hw', mul_one, Real.norm_eq_abs] at h1
  have hdb : 2 ≤ |pb| := by
    have h1 : 2 ≤ dist (pos y b) (pos y m) := hy b m hbm
    rw [dist_eq_norm] at h1
    change 2 ≤ ‖rl y m b‖ at h1
    rwa [lb, norm_smul, hw', mul_one, Real.norm_eq_abs] at h1
  have hseea := mid_sees y hy hw' la lb hpab hdb ham h3
  have hseeb := mid_sees y hy hw' lb la (by linarith [mul_comm pa pb]) hda hbm
    (fun l => (h3 l).imp_right Or.symm)
  have hab : a ≠ b := by rintro rfl; linarith
  have hM : (gview y m).MidCase := by
    refine ⟨hmy, fun g hg => ?_, (y a).1, (y b).1, fun h => hab (hy.injective h), ?_, ?_⟩
    · obtain ⟨j, hj, -, rfl⟩ := sees_of_mem_seen y m hg
      rcases h3 j with rfl | rfl | rfl
      · exact absurd rfl hj
      · rw [ea]
      · rw [eb]
    · ext q
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hq
        obtain ⟨j, hj, -, rfl⟩ := sees_of_pts y m hq
        rcases h3 j with rfl | rfl | rfl
        · exact absurd rfl hj
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact mem_pts_of_sees y m a ham (sub_ne_zero.mp (fat_ne y hy ham)) hseea
        · exact mem_pts_of_sees y m b hbm (sub_ne_zero.mp (fat_ne y hy hbm)) hseeb
    · exact mid_open la lb hpab
  have h9 := hyz m
  rw [GView.Moves, ite_eq_left (Or.inr hM)] at h9
  obtain ⟨s'', -, -, e⟩ := h9
  rw [e] at hm; exact absurd hm (by simp)

/-- **The gap grows** (PROOF.md, Lemma 1(a) and "Gap"): after `t` rounds every Off robot is at least
`t - C₁` inside the hull. -/
theorem hull_gap : ∃ C₁ : ℕ, ∀ (k : ℕ) (c : Config k), 2 ≤ k → FatConfig c →
    ∀ xs : ℕ → LConf k, IsRun c xs → ∀ t : ℕ, OffDeep (xs t) ((t : ℝ) - C₁) := by
  refine ⟨2, fun k c hk hc xs hr t => ?_⟩
  have hf : ∀ t, FatConfig (pos (xs t)) := fun t => (run_inv hc hr t).1
  have hmv := hr.mem_moves
  have triv : ∀ (x : LConf k) (ρ : ℝ), ρ ≤ 0 → OffDeep x ρ := fun x ρ hρ i _ u _ =>
    ⟨i, by rw [sub_self, inner_zero_left]; exact hρ⟩
  have mono : ∀ (x : LConf k) (ρ ρ' : ℝ), ρ ≤ ρ' → OffDeep x ρ' → OffDeep x ρ :=
    fun x ρ ρ' h hd i hi u hu => by
      obtain ⟨l, hl⟩ := hd i hi u hu
      exact ⟨l, h.trans hl⟩
  -- from a configuration that is not collinear on, the gap grows by 1 per round
  have grow : ∀ T, ¬ Col (xs T) → ∀ s : ℕ, OffDeep (xs (T + s)) s := by
    intro T hT s
    induction s with
    | zero => exact triv _ _ (by simp)
    | succ s ih =>
      intro i hi u hu
      have hi' : (xs (T + s) i).2 = 0 := by
        rw [← off_stay _ i _ (hmv (T + s) i) hi]; exact hi
      have hn : ¬ Col (xs (T + s)) := by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · exact hT
        · exact not_col_of_deep _ (by exact_mod_cast hs) ih hi'
      have := deep_step _ (hf (T + s)) hn (xs (T + s + 1)) (hmv (T + s)) ih i hi u hu
      push_cast
      exact this
  rcases lt_or_ge t 2 with ht | ht
  · refine triv _ _ ?_
    have : (t : ℝ) < 2 := by exact_mod_cast ht
    push_cast; linarith
  by_cases h0 : Col (xs 0)
  · by_cases h1 : Col (xs 1)
    · -- all robots are Red after two rounds
      have hred : ∀ s, ∀ i, (xs (2 + s) i).2 ≠ 0 := by
        intro s
        induction s with
        | zero =>
          intro i
          exact col_two (xs 0) (xs 1) (xs 2) hk (hf 0) (hf 1) (fun i => by rw [hr.init]; rfl)
            (hmv 0) (hmv 1) h0 h1 i
        | succ s ih =>
          intro i hi
          apply ih i
          rw [← off_stay _ i _ (hmv (2 + s) i) hi]; exact hi
      intro i hi
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact absurd hi (hred s i)
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      exact mono _ _ _ (by push_cast; linarith) (grow 1 h1 s)
  · have := grow 0 h0 t
    rw [zero_add] at this
    exact mono _ _ _ (by push_cast; linarith) this

/-! ## Helpers: a hull edge for an exit (`exit_edge`) -/

/-- An edge of the hull between two consecutive Red robots, with outward unit normal `n`. -/
structure HullEdge {k : ℕ} (x : LConf k) (ja jb : Fin k) (n : P) : Prop where
  red_a : (x ja).2 = 1
  red_b : (x jb).2 = 1
  unit_n : ‖n‖ = 1
  perp : inner ℝ ((x jb).1 - (x ja).1) n = 0
  support : ∀ l, inner ℝ ((x l).1 - (x ja).1) n ≤ 0
  consecutive : ∀ l, (x l).1 ∉ openSegment ℝ (x ja).1 (x jb).1

/-- A supporting line at a point `p` of a convex compact set with a ball inside, when the ray from
the centre `o` of the ball leaves the set in `p`. -/
theorem ray_support {Q : Set P} (hQ : Convex ℝ Q) {o W : P} {r ρ : ℝ}
    (hρ : 0 < ρ) (hball : Metric.ball o ρ ⊆ Q) (hmax : ∀ r', o + r' • W ∈ Q → r' ≤ r) :
    ∃ n : P, ‖n‖ = 1 ∧ ∀ q ∈ Q, inner ℝ (q - (o + r • W)) n ≤ 0 := by
  have hp : o + r • W ∉ interior Q := by
    intro hin
    have hcont : Continuous fun r' : ℝ => o + r' • W := by fun_prop
    have h1 : (fun r' : ℝ => o + r' • W) ⁻¹' interior Q ∈ nhds r :=
      (isOpen_interior.preimage hcont).mem_nhds hin
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h1
    have h2 : r + ε / 2 ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
    have := hmax _ (interior_subset (hb h2))
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hQ.interior isOpen_interior hp
  have ho : o ∈ interior Q :=
    interior_mono hball (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hρ)
  have hle : ∀ q ∈ Q, f q ≤ f (o + r • W) := by
    intro q hq
    have h1 : closure (interior Q) ⊆ {a | f a ≤ f (o + r • W)} :=
      closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
    apply h1
    rw [hQ.closure_interior_eq_closure_of_nonempty_interior ⟨o, ho⟩]
    exact subset_closure hq
  set v := (InnerProductSpace.toDual ℝ P).symm f with hv
  have hfv : ∀ y, inner ℝ v y = f y := fun y => InnerProductSpace.toDual_symm_apply
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := hf o ho
    rw [← hfv, ← hfv, h, inner_zero_left, inner_zero_left] at h1
    exact lt_irrefl _ h1
  refine ⟨unitV v, sf_unitV_norm hv0, fun q hq => ?_⟩
  rw [unitV, real_inner_smul_right, real_inner_comm, inner_sub_right, hfv, hfv]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (by linarith [hle q hq])

/-- The hull of the centres. -/
def hullQ {k : ℕ} (x : LConf k) : Set P := convexHull ℝ (Set.range fun l => (x l).1)

/-- A deep robot has a ball inside the hull. -/
theorem ball_hull {k : ℕ} (x : LConf k) {ρ : ℝ} (hd : OffDeep x ρ) {i : Fin k}
    (hi : (x i).2 = 0) : Metric.ball (x i).1 ρ ⊆ hullQ x := by
  intro y hy
  by_contra hyQ
  have hcl : IsClosed (hullQ x) := ((Set.finite_range fun l => (x l).1).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcl hyQ
  have hin : ∀ l, (x l).1 ∈ hullQ x := fun l => subset_convexHull ℝ _ ⟨l, rfl⟩
  set v := (InnerProductSpace.toDual ℝ P).symm f with hv
  have hfv : ∀ y, inner ℝ v y = f y := fun y => InnerProductSpace.toDual_symm_apply
  have hv0 : v ≠ 0 := by
    intro h
    have h3 := (h1 _ (hin i)).trans h2
    rw [← hfv, ← hfv, h, inner_zero_left, inner_zero_left] at h3
    exact lt_irrefl _ h3
  obtain ⟨l, hl⟩ := hd i hi (unitV v) (sf_unitV_norm hv0)
  have hN := norm_pos_iff.mpr hv0
  rw [unitV, real_inner_smul_right, real_inner_comm, inner_sub_right, hfv, hfv,
    inv_mul_eq_div, le_div_iff₀ hN] at hl
  have h4 := (h1 _ (hin l)).trans h2
  have h5 := real_inner_le_norm v (y - (x i).1)
  rw [inner_sub_right, hfv, hfv] at h5
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h6 := mul_lt_mul_of_pos_left hy hN
  linarith

/-- A point of the hull on a supporting line has a robot of that line weakly on each side. -/
theorem face_side {k : ℕ} (x : LConf k) {p n : P} (hp : p ∈ hullQ x)
    (hs : ∀ l, inner ℝ ((x l).1 - p) n ≤ 0) (t : P) :
    ∃ l, inner ℝ ((x l).1 - p) n = 0 ∧ inner ℝ ((x l).1 - p) t ≤ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hp' : p ∈ convexHull ℝ ((Finset.univ.image fun l => (x l).1 : Finset P) : Set P) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hp
  obtain ⟨w, hw0, hw1, hwp⟩ := Finset.mem_convexHull'.mp hp'
  set S := Finset.univ.image fun l => (x l).1
  have hsum : ∀ v : P, ∑ y ∈ S, w y * inner ℝ (y - p) v = 0 := by
    intro v
    have h1 : ∑ y ∈ S, w y • (y - p) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [hwp, ← Finset.sum_smul, hw1, one_smul, sub_self]
    have h2 : inner ℝ (∑ y ∈ S, w y • (y - p)) v = 0 := by rw [h1, inner_zero_left]
    rw [sum_inner] at h2
    simpa only [real_inner_smul_left] using h2
  have hS : ∀ y ∈ S, ∃ l, (x l).1 = y := fun y hy => by
    obtain ⟨l, -, h⟩ := Finset.mem_image.mp hy; exact ⟨l, h⟩
  have hn : ∀ y ∈ S, w y * inner ℝ (y - p) n = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonpos fun y hy => ?_).mp (hsum n)
    obtain ⟨l, rfl⟩ := hS y hy
    exact mul_nonpos_of_nonneg_of_nonpos (hw0 _ hy) (hs l)
  have hpos : ∀ y ∈ S, w y ≠ 0 → 0 < inner ℝ (y - p) t := by
    intro y hy hwy
    have h1 := (mul_eq_zero.mp (hn y hy)).resolve_left hwy
    obtain ⟨l, rfl⟩ := hS y hy
    exact hcon l h1
  have ht : ∀ y ∈ S, w y * inner ℝ (y - p) t = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun y hy => ?_).mp (hsum t)
    by_cases hwy : w y = 0
    · rw [hwy, zero_mul]
    · exact mul_nonneg (hw0 _ hy) (hpos y hy hwy).le
  have hz : ∀ y ∈ S, w y = 0 := by
    intro y hy
    by_contra hwy
    have h1 := (mul_eq_zero.mp (ht y hy)).resolve_left hwy
    have h2 := hpos y hy hwy
    linarith
  rw [Finset.sum_eq_zero hz] at hw1
  exact zero_ne_one hw1

/-- **A ray from a deep Off robot leaves the hull at a robot or in a hull edge.** -/
theorem ray_hit {k : ℕ} (x : LConf k) {ρ : ℝ} (hρ : 0 < ρ) (hd : OffDeep x ρ) {i : Fin k}
    (hi : (x i).2 = 0) {W : P} (hW : W ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ρ ≤ r * ‖W‖ ∧ ((∃ l, (x l).1 = (x i).1 + r • W) ∨
      ∃ ja jb n, HullEdge x ja jb n ∧ (x i).1 + r • W ∈ segment ℝ (x ja).1 (x jb).1) := by
  classical
  have hcp : IsCompact (hullQ x) :=
    (Set.finite_range fun l => (x l).1).isCompact_convexHull (𝕜 := ℝ)
  have hin : ∀ l, (x l).1 ∈ hullQ x := fun l => subset_convexHull ℝ _ ⟨l, rfl⟩
  have hNW := norm_pos_iff.mpr hW
  have hcont : Continuous fun r : ℝ => (x i).1 + r • W := by fun_prop
  obtain ⟨M, hM⟩ := hcp.isBounded.subset_closedBall (x i).1
  have hbd : ∀ r, (x i).1 + r • W ∈ hullQ x → |r| ≤ M / ‖W‖ := by
    intro r hr
    have := hM hr
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
    rwa [le_div_iff₀ hNW]
  have hR : IsCompact ((fun r : ℝ => (x i).1 + r • W) ⁻¹' hullQ x) :=
    (isCompact_Icc (a := -(M / ‖W‖)) (b := M / ‖W‖)).of_isClosed_subset
      (hcp.isClosed.preimage hcont) (fun r hr => abs_le.mp (hbd r hr))
  obtain ⟨r, hrQ, hmax⟩ := hR.exists_isGreatest ⟨0, by
    show (x i).1 + (0 : ℝ) • W ∈ hullQ x
    rw [zero_smul, add_zero]; exact hin i⟩
  have hrQ' : (x i).1 + r • W ∈ hullQ x := hrQ
  obtain ⟨n, hn, hsup⟩ := ray_support (convex_convexHull ℝ _) hρ (ball_hull x hd hi)
    (r := r) (W := W) (fun r' h => hmax h)
  have hr0 : 0 ≤ r := hmax (show (x i).1 + (0 : ℝ) • W ∈ hullQ x by
    rw [zero_smul, add_zero]; exact hin i)
  set p := (x i).1 + r • W with hp
  have hsl : ∀ l, inner ℝ ((x l).1 - p) n ≤ 0 := fun l => hsup _ (hin l)
  have hrW : ρ ≤ r * ‖W‖ := by
    obtain ⟨l, hl⟩ := hd i hi n hn
    have h1 := hsl l
    have e : (x l).1 - (x i).1 = ((x l).1 - p) + r • W := by rw [hp]; abel
    rw [e, inner_add_left] at hl
    have h2 := real_inner_le_norm (r • W) n
    rw [hn, mul_one, norm_smul, Real.norm_of_nonneg hr0] at h2
    linarith
  have hrp : 0 < r := by
    rcases hr0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hrW; linarith
    · exact h
  refine ⟨r, hrp, hrW, ?_⟩
  obtain ⟨t, ht, hnt⟩ := perp_unit n
  have htn : inner ℝ t n = 0 := by rw [real_inner_comm]; exact hnt
  obtain ⟨a0, ha0, ha0'⟩ := face_side x hrQ' hsl t
  obtain ⟨b0, hb0, hb0'⟩ := face_side x hrQ' hsl (-t)
  rw [inner_neg_right] at hb0'
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun l => inner ℝ ((x l).1 - p) n = 0 ∧ inner ℝ ((x l).1 - p) t ≤ 0)
    (fun l => inner ℝ ((x l).1 - p) t) ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, ha0'⟩⟩
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun l => inner ℝ ((x l).1 - p) n = 0 ∧ 0 ≤ inner ℝ ((x l).1 - p) t)
    (fun l => inner ℝ ((x l).1 - p) t)
    ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0, by linarith⟩⟩
  obtain ⟨-, ha1, ha2⟩ := Finset.mem_filter.mp ha
  obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.mp hb
  have la := line_rep ht hn htn ha1
  have lb := line_rep ht hn htn hb1
  obtain ⟨α, hα⟩ : ∃ α, α = inner ℝ ((x a).1 - p) t := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = inner ℝ ((x b).1 - p) t := ⟨_, rfl⟩
  rw [← hα] at la ha2
  rw [← hβ] at lb hb2
  rcases (show α ≤ β by linarith).eq_or_lt with hαβ | hαβ
  · left
    refine ⟨a, ?_⟩
    have : α = 0 := by linarith
    rw [this, zero_smul] at la
    exact sub_eq_zero.mp la
  right
  have hba : (x b).1 - (x a).1 = (β - α) • t := by rw [sub_smul, ← la, ← lb]; abel
  have hh : ∀ l, inner ℝ ((x l).1 - (x a).1) n = inner ℝ ((x l).1 - p) n := fun l => by
    have e : (x l).1 - (x a).1 = ((x l).1 - p) - ((x a).1 - p) := by abel
    rw [e, inner_sub_left ((x l).1 - p), ha1, sub_zero]
  have red : ∀ j, inner ℝ ((x j).1 - p) n = 0 → (x j).2 = 1 := by
    intro j hj
    by_contra h
    obtain ⟨l, hl⟩ := hd j (by omega) n hn
    have h1 := hsl l
    have e : (x l).1 - (x j).1 = ((x l).1 - p) - ((x j).1 - p) := by abel
    rw [e, inner_sub_left ((x l).1 - p), hj] at hl
    linarith
  have hba0 : β - α ≠ 0 := by linarith
  refine ⟨a, b, n, ⟨red a ha1, red b hb1, hn, by rw [hh]; exact hb1,
    fun l => by rw [hh]; exact hsl l, fun l hl => ?_⟩, ?_⟩
  · rw [openSegment_eq_image'] at hl
    obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := hl
    change (x a).1 + θ • ((x b).1 - (x a).1) = (x l).1 at hθ
    have e : (x l).1 - p = (α + θ * (β - α)) • t := by
      rw [← hθ, hba, smul_smul, add_smul, ← la]; abel
    have e1 : inner ℝ ((x l).1 - p) n = 0 := by rw [e, real_inner_smul_left, htn, mul_zero]
    have e2 : inner ℝ ((x l).1 - p) t = α + θ * (β - α) := by
      rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq, ht]; ring
    have h2 := mul_pos h0 (sub_pos.mpr hαβ)
    have h3 := mul_lt_mul_of_pos_right h1 (sub_pos.mpr hαβ)
    rcases le_total (inner ℝ ((x l).1 - p) t) 0 with h | h
    · have := hamax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e1, h⟩)
      rw [← hα, e2] at this; linarith
    · have := hbmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e1, h⟩)
      rw [← hβ, e2] at this; linarith
  · refine Swept.seg_param.2 ⟨-α / (β - α), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · rw [hba, smul_smul, div_mul_cancel₀ _ hba0, neg_smul, ← la]
      show (x a).1 + -((x a).1 - p) = p
      abel

/-- A clear point: `p` is on the hull edge `ja jb`, at least 5 from both ends, and the Off robot `i`
is a nearest Off point to it (the path to `p` points away from every Off robot). -/
structure Clear {k : ℕ} (x : LConf k) (i ja jb : Fin k) (p : P) : Prop where
  off : (x i).2 = 0
  edge : ∃ n, HullEdge x ja jb n
  mem : p ∈ segment ℝ (x ja).1 (x jb).1
  far_a : 5 ≤ dist p (x ja).1
  far_b : 5 ≤ dist p (x jb).1
  away : ∀ l, (x l).2 = 0 → inner ℝ (p - (x i).1) ((x l).1 - (x i).1) ≤ 0

/-- **There is a clear point with the shortest path.** -/
theorem clear_min {k : ℕ} (x : LConf k) (h : ∃ i ja jb p, Clear x i ja jb p) :
    ∃ i ja jb p, Clear x i ja jb p ∧
      ∀ i' ja' jb' p', Clear x i' ja' jb' p' → ‖p - (x i).1‖ ≤ ‖p' - (x i').1‖ := by
  let G : Fin k × Fin k × Fin k → Set P := fun q => {p | Clear x q.1 q.2.1 q.2.2 p}
  have hG : ∀ q, IsCompact (G q) := by
    intro q
    have e : G q = segment ℝ (x q.2.1).1 (x q.2.2).1 ∩
        ({p | (x q.1).2 = 0 ∧ ∃ n, HullEdge x q.2.1 q.2.2 n} ∩
          ({p | 5 ≤ dist p (x q.2.1).1} ∩ ({p | 5 ≤ dist p (x q.2.2).1} ∩
            ⋂ l, {p | (x l).2 = 0 → inner ℝ (p - (x q.1).1) ((x l).1 - (x q.1).1) ≤ 0}))) := by
      ext p
      simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.mem, ⟨h.off, h.edge⟩, h.far_a, h.far_b, h.away⟩,
        fun ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ => ⟨h2, h3, h1, h4, h5, h6⟩⟩
    rw [e]
    refine (Swept.seg_compact _ _).inter_right (isClosed_const.inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_iInter fun l => ?_))))
    by_cases hl : (x l).2 = 0
    · simp only [hl, true_imp_iff]
      exact isClosed_le (by fun_prop) continuous_const
    · simp only [hl, false_imp_iff, Set.ofPred_true]
      exact isClosed_univ
  have hK : IsCompact (⋃ q, (fun p : P => ‖p - (x q.1).1‖) '' G q) :=
    isCompact_iUnion fun q => (hG q).image (by fun_prop)
  obtain ⟨i, ja, jb, p, hp⟩ := h
  obtain ⟨r, hr, hmin⟩ := hK.exists_isLeast
    ⟨_, Set.mem_iUnion.mpr ⟨(i, ja, jb), p, hp, rfl⟩⟩
  obtain ⟨⟨i1, a1, b1⟩, p1, hp1, rfl⟩ := Set.mem_iUnion.mp hr
  exact ⟨i1, a1, b1, p1, hp1, fun i' ja' jb' p' h' =>
    hmin (Set.mem_iUnion.mpr ⟨(i', ja', jb'), p', h', rfl⟩)⟩

/-- Every direction has an Off robot that is extreme in it. -/
theorem off_max {k : ℕ} (x : LConf k) (h : ∃ i, (x i).2 = 0) (W : P) :
    ∃ i, (x i).2 = 0 ∧ ∀ l, (x l).2 = 0 → inner ℝ W ((x l).1 - (x i).1) ≤ 0 := by
  classical
  obtain ⟨i0, h0⟩ := h
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun l => (x l).2 = 0)
    (fun l => inner ℝ W (x l).1) ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  refine ⟨i, (Finset.mem_filter.mp hi).2, fun l hl => ?_⟩
  have := hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
  rw [inner_sub_right]; linarith

/-- Two end points of extreme rays in directions `w + s T`, `w + s' T` are apart (coordinates:
`(zw, zT)` the difference of the starts, `(vw, vT)` of the end points). -/
theorem rays_apart {s s' r r' zw zT vw vT : ℝ} (hs : s' < s) (hs0 : 0 < s') (hs1 : s ≤ 1 / 10)
    (h1 : 0 ≤ zw + s * zT) (h2 : zw + s' * zT ≤ 0) (e1 : vw = zw + r - r')
    (e2 : vT = zT + r * s - r' * s') (hv : vw ^ 2 + vT ^ 2 ≤ 100) : r * (s - s') ≤ 11 := by
  have hz : 0 ≤ zT := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg (sub_pos.mpr hs) h
    linarith
  have h3 : r * (s - s') ≤ vT - s' * vw := by
    have h4 : 0 ≤ s' ^ 2 * zT := by positivity
    have h5 := mul_nonpos_of_nonneg_of_nonpos hs0.le h2
    rw [e1, e2]; linarith
  have h6 : (vT - s' * vw) ^ 2 ≤ 11 ^ 2 := by
    have id : (vT - s' * vw) ^ 2 + (vw + s' * vT) ^ 2 = (1 + s' ^ 2) * (vw ^ 2 + vT ^ 2) := by ring
    have h7 : s' ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hs0.le (by linarith) 2
    have h8 : (1 + s' ^ 2) * (vw ^ 2 + vT ^ 2) ≤ (1 + (1 / 10) ^ 2) * 100 :=
      mul_le_mul (by linarith) hv (by positivity) (by norm_num)
    linarith [sq_nonneg (vw + s' * vT)]
  exact h3.trans (abs_le.mp (abs_le_of_sq_le_sq h6 (by norm_num))).2

/-- **Window**: next to every direction `w`, on the side of `T`, there is a clear point: of `k + 1`
directions two would otherwise end near the same robot. -/
theorem window {k : ℕ} (x : LConf k) (hd : OffDeep x (500 * k)) (hoff : ∃ i, (x i).2 = 0) {w T : P}
    (hw : ‖w‖ = 1) (hT : ‖T‖ = 1) (hwT : inner ℝ w T = 0) :
    ∃ (s : ℝ) (i ja jb : Fin k) (r : ℝ), 0 < s ∧ s ≤ 1 / 10 ∧ 0 < r ∧
      Clear x i ja jb ((x i).1 + r • (w + s • T)) := by
  classical
  have hTw : inner ℝ T w = 0 := by rw [real_inner_comm]; exact hwT
  have hww : inner ℝ w w = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hTT : inner ℝ T T = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  have hk : (1 : ℝ) ≤ k := by
    obtain ⟨i, -⟩ := hoff
    exact_mod_cast i.pos
  have hρ : (0 : ℝ) < 500 * k := by linarith
  by_contra hcon
  let σ : Fin (k + 1) → ℝ := fun j => ((j : ℕ) + 1 : ℝ) / (10 * (k + 1))
  have hK : (0 : ℝ) < 10 * (k + 1) := by linarith
  have hσ0 : ∀ j, 0 < σ j := fun j => div_pos (by positivity) hK
  have hσ1 : ∀ j, σ j ≤ 1 / 10 := fun j => by
    have h1 : ((j : ℕ) + 1 : ℝ) ≤ k + 1 := by exact_mod_cast j.isLt
    show ((j : ℕ) + 1 : ℝ) / (10 * (k + 1)) ≤ 1 / 10
    rw [div_le_div_iff₀ hK (by norm_num)]; linarith
  have hin : ∀ (v : P) (s : ℝ), inner ℝ (w + s • T) v = inner ℝ v w + s * inner ℝ v T :=
    fun v s => by rw [inner_add_left, real_inner_smul_left, real_inner_comm, real_inner_comm T]
  have hWw : ∀ s : ℝ, inner ℝ (w + s • T) w = 1 := fun s => by
    rw [inner_add_left, real_inner_smul_left, hww, hTw]; ring
  have hWT : ∀ s : ℝ, inner ℝ (w + s • T) T = s := fun s => by
    rw [inner_add_left, real_inner_smul_left, hwT, hTT]; ring
  have hWn : ∀ s : ℝ, 0 < s → s ≤ 1 / 10 → ‖w + s • T‖ ≤ 2 := fun s h0 h1 => by
    have := norm_add_le w (s • T)
    rw [hw, norm_smul, hT, mul_one, Real.norm_of_nonneg h0.le] at this
    linarith
  -- each direction ends within 5 of a robot
  have bad : ∀ j, ∃ (i l : Fin k) (r : ℝ), 0 ≤ r ∧ 250 * (k : ℝ) ≤ r ∧
      (∀ l', (x l').2 = 0 → inner ℝ (w + σ j • T) ((x l').1 - (x i).1) ≤ 0) ∧ (x i).2 = 0 ∧
      dist ((x i).1 + r • (w + σ j • T)) (x l).1 ≤ 5 := by
    intro j
    obtain ⟨i, hi, hmax⟩ := off_max x hoff (w + σ j • T)
    have hW0 : w + σ j • T ≠ 0 := fun h => by
      have := hWw (σ j); rw [h, inner_zero_left] at this; norm_num at this
    obtain ⟨r, hr, hrW, hhit⟩ := ray_hit x hρ hd hi hW0
    have hr250 : 250 * (k : ℝ) ≤ r := by
      have := mul_le_mul_of_nonneg_left (hWn _ (hσ0 j) (hσ1 j)) hr.le
      linarith
    rcases hhit with ⟨l, hl⟩ | ⟨ja, jb, n, he, hm⟩
    · exact ⟨i, l, r, hr.le, hr250, hmax, hi, by rw [hl, dist_self]; norm_num⟩
    · by_cases ha : 5 ≤ dist ((x i).1 + r • (w + σ j • T)) (x ja).1
      · by_cases hb : 5 ≤ dist ((x i).1 + r • (w + σ j • T)) (x jb).1
        · exfalso
          refine hcon ⟨σ j, i, ja, jb, r, hσ0 j, hσ1 j, hr, hi, ⟨n, he⟩, hm, ha, hb, fun l hl => ?_⟩
          rw [add_sub_cancel_left, real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos hr.le (hmax l hl)
        · exact ⟨i, jb, r, hr.le, hr250, hmax, hi, (not_le.mp hb).le⟩
      · exact ⟨i, ja, r, hr.le, hr250, hmax, hi, (not_le.mp ha).le⟩
  choose I V R hR0 hR hmax hoffI hdist using bad
  obtain ⟨j1, j2, hne, hV⟩ := Fintype.exists_ne_map_eq_of_card_lt V (by simp)
  -- order the two directions
  have main : ∀ j j' : Fin (k + 1), (j' : ℕ) < j → V j = V j' → False := by
    intro j j' hjj hVV
    have hσd : 1 / (10 * ((k : ℝ) + 1)) ≤ σ j - σ j' := by
      have h1 : ((j' : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hjj
      show _ ≤ ((j : ℕ) + 1 : ℝ) / (10 * (k + 1)) - ((j' : ℕ) + 1 : ℝ) / (10 * (k + 1))
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hK.le
    have hpos : 0 < 1 / (10 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨v, hv⟩ : ∃ v, v = ((x (I j)).1 + R j • (w + σ j • T)) -
      ((x (I j')).1 + R j' • (w + σ j' • T)) := ⟨_, rfl⟩
    have hvn : ‖v‖ ≤ 10 := by
      rw [hv, ← dist_eq_norm]
      have h1 := dist_triangle_right ((x (I j)).1 + R j • (w + σ j • T))
        ((x (I j')).1 + R j' • (w + σ j' • T)) (x (V j)).1
      have h2 := hdist j
      have h3 := hdist j'
      rw [← hVV] at h3
      linarith
    have hv2 := bas_norm hw hT hwT v
    obtain ⟨z, hz⟩ : ∃ z, z = (x (I j)).1 - (x (I j')).1 := ⟨_, rfl⟩
    have ev : v = z + R j • (w + σ j • T) - R j' • (w + σ j' • T) := by rw [hv, hz]; abel
    have e1 : inner ℝ v w = inner ℝ z w + R j - R j' := by
      rw [ev, inner_sub_left, inner_add_left z, real_inner_smul_left, real_inner_smul_left, hWw, hWw]
      ring
    have e2 : inner ℝ v T = inner ℝ z T + R j * σ j - R j' * σ j' := by
      rw [ev, inner_sub_left, inner_add_left z, real_inner_smul_left, real_inner_smul_left, hWT, hWT]
    have g1 := hmax j (I j') (hoffI j')
    have g2 := hmax j' (I j) (hoffI j)
    rw [← hz, hin] at g2
    rw [← neg_sub, ← hz, inner_neg_right, hin] at g1
    have h5 := rays_apart (s := σ j) (s' := σ j') (r := R j) (r' := R j') (by linarith) (hσ0 j')
      (hσ1 j) (by linarith) g2 e1 e2 (by
        rw [← hv2]
        have := pow_le_pow_left₀ (norm_nonneg v) hvn 2
        linarith)
    have h6 : 250 * (k : ℝ) * (1 / (10 * (k + 1))) ≤ R j * (σ j - σ j') :=
      mul_le_mul (hR j) hσd hpos.le (hR0 j)
    have h7 := h6.trans h5
    rw [mul_one_div, div_le_iff₀ hK] at h7
    linarith
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (j1 : ℕ) ≠ j2) with h | h
  · exact main j2 j1 h hV.symm
  · exact main j1 j2 h hV

/-- Coordinates of a vector in an orthonormal frame determine it. -/
theorem zero_of_coords {w T v : P} (hw : ‖w‖ = 1) (hT : ‖T‖ = 1) (hwT : inner ℝ w T = 0)
    (h1 : inner ℝ v w = 0) (h2 : inner ℝ v T = 0) : v = 0 := by
  rw [← norm_eq_zero]
  refine pow_eq_zero_iff two_ne_zero |>.mp ?_
  rw [bas_norm hw hT hwT, h1, h2]; norm_num

/-- Turning the path towards the edge normal by a small slope `s` makes it shorter (coordinates). -/
theorem turn_num {c g s zw zT r0 r : ℝ} (hc : 0 < c) (hcg : c ^ 2 + g ^ 2 = 1) (hs : 0 < s)
    (hsg : s * c ≤ g) (h1 : zw ≤ 0) (h2 : 0 ≤ zw + s * zT) (hr : 0 < r)
    (h3 : zw * c + zT * g + r * (c + s * g) - r0 * c ≤ 0) : r ^ 2 * (1 + s ^ 2) < r0 ^ 2 := by
  have hzT : 0 ≤ zT := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg hs h; linarith
  have h4 : 0 ≤ zw * c + zT * g := by
    have a1 := mul_nonneg hc.le h2
    have a2 := mul_nonneg hzT (sub_nonneg.mpr hsg)
    linarith
  have hg : 0 < g := lt_of_lt_of_le (mul_pos hs hc) hsg
  have h5 : (r * (c + s * g)) ^ 2 ≤ (r0 * c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h6 : c ^ 2 * (1 + s ^ 2) + s ^ 2 ≤ (c + s * g) ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_left hsg (mul_pos hc hs).le
    have a2 : s ^ 2 * (c ^ 2 + g ^ 2) = s ^ 2 := by rw [hcg, mul_one]
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg r)
  have h8 : 0 < r ^ 2 * s ^ 2 := by positivity
  by_contra h; push Not at h
  have h9 := mul_le_mul_of_nonneg_left h (sq_nonneg c)
  linarith

/-- The height over the edge line of the end of a turned path. -/
theorem turn_height {o o' p p' a n w T : P} {r0 r s : ℝ} (hw : ‖w‖ = 1) (hT : ‖T‖ = 1)
    (hwT : inner ℝ w T = 0) (hp : p - o = r0 • w) (hp' : p' - o' = r • (w + s • T))
    (ha : inner ℝ (p - a) n = 0) :
    inner ℝ (p' - a) n = inner ℝ (o' - o) w * inner ℝ n w + inner ℝ (o' - o) T * inner ℝ n T +
      r * (inner ℝ n w + s * inner ℝ n T) - r0 * inner ℝ n w := by
  have e : p' - a = (o' - o) + r • (w + s • T) - r0 • w + (p - a) := by rw [← hp, ← hp']; abel
  rw [e, inner_add_left, inner_sub_left, inner_add_left, ha, real_inner_smul_left,
    real_inner_smul_left, inner_add_left, real_inner_smul_left, (bas hw hT hwT).1 (o' - o) n,
    real_inner_comm n w, real_inner_comm n T]
  ring

/-- **A turned path is shorter**, if its end is not beyond the edge line. -/
theorem closer {o o' p p' a n w T : P} {r0 r s : ℝ} (hw : ‖w‖ = 1) (hT : ‖T‖ = 1)
    (hwT : inner ℝ w T = 0) (hn : ‖n‖ = 1) (hp : p - o = r0 • w)
    (hp' : p' - o' = r • (w + s • T)) (hr : 0 < r) (hs : 0 < s) (ha : inner ℝ (p - a) n = 0)
    (ha' : inner ℝ (p' - a) n ≤ 0) (hc : 0 < inner ℝ n w) (hsg : s * inner ℝ n w ≤ inner ℝ n T)
    (h1 : inner ℝ (o' - o) w ≤ 0) (h2 : 0 ≤ inner ℝ (o' - o) w + s * inner ℝ (o' - o) T) :
    ‖p' - o'‖ < ‖p - o‖ := by
  rw [turn_height hw hT hwT hp hp' ha] at ha'
  have hN := bas_norm hw hT hwT n
  rw [hn, one_pow] at hN
  have h := turn_num hc hN.symm hs hsg h1 h2 hr ha'
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have e1 : ‖w + s • T‖ ^ 2 = 1 + s ^ 2 := by
    rw [bas_norm hw hT hwT, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hwT, real_inner_comm w T, hwT, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hw, hT]; ring
  rw [hp, hp', norm_smul, norm_smul, mul_pow, mul_pow, e1, hw, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, one_pow, mul_one]
  exact h

/-- The ends of a hull edge can be swapped. -/
theorem HullEdge.symm {k : ℕ} {x : LConf k} {ja jb : Fin k} {n : P} (E : HullEdge x ja jb n) :
    HullEdge x jb ja n where
  red_a := E.red_b
  red_b := E.red_a
  unit_n := E.unit_n
  perp := by rw [← neg_sub, inner_neg_left, E.perp, neg_zero]
  support := fun l => by
    have e : (x l).1 - (x jb).1 = ((x l).1 - (x ja).1) - ((x jb).1 - (x ja).1) := by abel
    rw [e, inner_sub_left ((x l).1 - (x ja).1), E.perp, sub_zero]; exact E.support l
  consecutive := fun l => by rw [openSegment_symm]; exact E.consecutive l

/-- The ends of the edge of a clear point can be swapped. -/
theorem Clear.symm {k : ℕ} {x : LConf k} {i ja jb : Fin k} {p : P} (C : Clear x i ja jb p) :
    Clear x i jb ja p where
  off := C.off
  edge := by obtain ⟨n, E⟩ := C.edge; exact ⟨n, E.symm⟩
  mem := by rw [segment_symm]; exact C.mem
  far_a := C.far_b
  far_b := C.far_a
  away := C.away

/-- **The end of the edge is in front of the shortest clear path** (PROOF.md, (x5)): otherwise a
path turned a little towards the edge normal ends on the same edge and is shorter. -/
theorem min_front {k : ℕ} (x : LConf k) (hd : OffDeep x 500) {i ja jb : Fin k} {p : P}
    (C : Clear x i ja jb p) (hmin : ∀ i' ja' jb' p', Clear x i' ja' jb' p' →
      ‖p - (x i).1‖ ≤ ‖p' - (x i').1‖) {n : P} (E : HullEdge x ja jb n) {w T : P} {r0 : ℝ}
    (hw : ‖w‖ = 1) (hT : ‖T‖ = 1) (hwT : inner ℝ w T = 0) (hr0 : 0 < r0)
    (hp : p - (x i).1 = r0 • w) (hc : 0 < inner ℝ n w) (hg : 0 ≤ inner ℝ n T) :
    0 < inner ℝ w ((x jb).1 - (x i).1) := by
  classical
  obtain ⟨hB, -⟩ := bas hw hT hwT
  have hww : inner ℝ w w = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hTT : inner ℝ T T = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  have hTw : inner ℝ T w = 0 := by rw [real_inner_comm]; exact hwT
  have hN := bas_norm hw hT hwT n
  rw [E.unit_n, one_pow] at hN
  obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := Swept.seg_param.1 C.mem
  obtain ⟨e, he⟩ : ∃ e, e = (x jb).1 - (x ja).1 := ⟨_, rfl⟩
  have hper := E.perp
  rw [← he] at hper hθ
  have hpa : inner ℝ (p - (x ja).1) n = 0 := by
    rw [← hθ, add_sub_cancel_left, real_inner_smul_left, hper, mul_zero]
  rw [hB] at hper
  have hL := bas_norm hw hT hwT e
  have eb : (x jb).1 - (x i).1 = r0 • w + (1 - θ) • e := by
    rw [← hp, ← hθ, sub_smul, one_smul, he]; abel
  have eb' : inner ℝ w ((x jb).1 - (x i).1) = r0 + (1 - θ) * inner ℝ e w := by
    rw [eb, inner_add_right, real_inner_smul_right, real_inner_smul_right, hww, mul_one,
      real_inner_comm w e]
  have fa : 5 ≤ θ * ‖e‖ := by
    have h := C.far_a
    rwa [dist_eq_norm, ← hθ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0] at h
  have hfb : ∀ μ : ℝ, (x ja).1 + μ • e - (x jb).1 = (-(1 - μ)) • e := fun μ => by
    rw [neg_smul, sub_smul, one_smul, he]; abel
  rw [eb']
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hcd⟩ : ∃ c, c = inner ℝ n w := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g, g = inner ℝ n T := ⟨_, rfl⟩
  obtain ⟨ew, hew⟩ : ∃ ew, ew = inner ℝ e w := ⟨_, rfl⟩
  obtain ⟨eT, heT⟩ : ∃ eT, eT = inner ℝ e T := ⟨_, rfl⟩
  rw [← hew] at hcon
  rw [← hew, ← heT, ← hcd, ← hgd] at hper
  rw [← hew, ← heT] at hL
  rw [← hcd, ← hgd] at hN
  rw [← hcd] at hc
  rw [← hgd] at hg
  have hew0 : ew < 0 := by
    by_contra h; push Not at h
    have := mul_nonneg (sub_nonneg.mpr h1) h; linarith
  have hg0 : 0 < g := by
    refine lt_of_le_of_ne hg fun h => ?_
    rw [← h, mul_zero, add_zero] at hper
    exact (mul_neg_of_neg_of_pos hew0 hc).ne hper
  have heT0 : 0 < eT := by
    by_contra h; push Not at h
    have a1 := mul_nonpos_of_nonpos_of_nonneg h hg
    have a2 := mul_neg_of_neg_of_pos hew0 hc
    linarith
  have hc1 : c ≤ 1 := by
    by_contra h; push Not at h
    have := one_lt_pow₀ h two_ne_zero
    linarith [sq_nonneg g]
  have hg1 : g ≤ 1 := by
    by_contra h; push Not at h
    have := one_lt_pow₀ h two_ne_zero
    linarith [sq_nonneg c]
  -- a small slope
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ l, |inner ℝ ((x l).1 - (x i).1) T| := ⟨_, rfl⟩
  have hMl : ∀ l, inner ℝ ((x l).1 - (x i).1) T ≤ M := fun l => by
    rw [hM]
    exact (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |inner ℝ ((x l).1 - (x i).1) T|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨s, hsd⟩ : ∃ s, s = min g (1 / (M + 1)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsd]; exact lt_min hg0 (by positivity)
  have hsg : s ≤ g := by rw [hsd]; exact min_le_left _ _
  have hsM : s * M ≤ 1 := by
    have h2 : s ≤ 1 / (M + 1) := by rw [hsd]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h2
    linarith
  have hsc : s * c ≤ g := (mul_le_of_le_one_right hs0.le hc1).trans hsg
  -- the extreme Off robot in the turned direction
  obtain ⟨i', hi', hmax⟩ := off_max x ⟨i, C.off⟩ (w + s • T)
  obtain ⟨zw, hzw⟩ : ∃ zw, zw = inner ℝ ((x i').1 - (x i).1) w := ⟨_, rfl⟩
  obtain ⟨zT, hzT⟩ : ∃ zT, zT = inner ℝ ((x i').1 - (x i).1) T := ⟨_, rfl⟩
  have z1 : zw ≤ 0 := by
    have h := C.away i' hi'
    rw [hp, real_inner_smul_left, real_inner_comm, ← hzw] at h
    by_contra h'; push Not at h'
    have := mul_pos hr0 h'; linarith
  have z2 : 0 ≤ zw + s * zT := by
    have h := hmax i C.off
    rw [← neg_sub, inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_comm, ← hzw,
      real_inner_comm, ← hzT] at h
    linarith
  have z3 : -1 ≤ zw := by
    have := mul_le_mul_of_nonneg_left (hMl i') hs0.le
    rw [← hzT] at this; linarith
  have zT0 : 0 ≤ zT := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg hs0 h; linarith
  -- its height below the edge
  have hK : 500 ≤ r0 * c - (zw * c + zT * g) := by
    obtain ⟨l, hl⟩ := hd i' hi' n E.unit_n
    have h2 := E.support l
    have e1 : (x l).1 - (x i').1 = ((x l).1 - (x ja).1) - (p - (x ja).1) + r0 • w -
        ((x i').1 - (x i).1) := by rw [← hp]; abel
    rw [e1, inner_sub_left, inner_add_left, inner_sub_left ((x l).1 - (x ja).1), hpa,
      real_inner_smul_left, hB ((x i').1 - (x i).1) n, ← hzw, ← hzT, ← hcd, ← hgd,
      real_inner_comm n w, ← hcd] at hl
    linarith
  have hcs : 0 < c + s * g := by positivity
  have hcs2 : c + s * g ≤ 2 := by
    have : s * g ≤ 1 * 1 := mul_le_mul (hsg.trans hg1) hg1 hg (by norm_num)
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = (r0 * c - (zw * c + zT * g)) / (c + s * g) := ⟨_, rfl⟩
  have hrK : r * (c + s * g) = r0 * c - (zw * c + zT * g) := by
    rw [hr]; exact div_mul_cancel₀ _ hcs.ne'
  have hrp : 0 < r := by rw [hr]; exact div_pos (by linarith) hcs
  have hr250 : 250 ≤ r := by
    have := mul_le_mul_of_nonneg_left hcs2 hrp.le
    linarith
  -- its end on the edge line
  obtain ⟨η, hη⟩ : ∃ η, η = (zT + r * s) / eT := ⟨_, rfl⟩
  have η1 : η * eT = zT + r * s := by rw [hη]; exact div_mul_cancel₀ _ heT0.ne'
  have η0 : 0 ≤ η := by rw [hη]; positivity
  have η2 : η * ew = zw + r - r0 := by
    apply mul_right_cancel₀ hc.ne'
    linear_combination η * hper - g * η1 - hrK
  have hp' : (x i').1 + r • (w + s • T) = (x ja).1 + (θ + η) • e := by
    have h2 : ((x i').1 - (x i).1) + r • (w + s • T) - r0 • w - η • e = 0 := by
      apply zero_of_coords hw hT hwT
      · rw [inner_sub_left, inner_sub_left, inner_add_left ((x i').1 - (x i).1),
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_add_left w,
          real_inner_smul_left, hww, hTw, ← hzw, ← hew, η2]; ring
      · rw [inner_sub_left, inner_sub_left, inner_add_left ((x i').1 - (x i).1),
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_add_left w,
          real_inner_smul_left, hwT, hTT, ← hzT, ← heT, η1]; ring
    have h3 : (x i').1 + r • (w + s • T) = ((x i').1 - (x i).1 + r • (w + s • T) - r0 • w - η • e) +
        ((x i).1 + r0 • w) + η • e := by abel
    rw [h3, h2, ← hp, add_smul, zero_add, ← add_assoc, hθ]; abel
  rcases le_or_gt 5 ((1 - (θ + η)) * ‖e‖) with hin | hout
  · -- the end is clear: a shorter path
    have hμ : θ + η ≤ 1 := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonpos_of_nonneg (show 1 - (θ + η) ≤ 0 by linarith) (norm_nonneg e)
      linarith
    have hC : Clear x i' ja jb ((x i').1 + r • (w + s • T)) := by
      refine ⟨hi', C.edge, ?_, ?_, ?_, fun l hl => ?_⟩
      · rw [hp', he]; exact Swept.seg_param.2 ⟨θ + η, ⟨by linarith, hμ⟩, rfl⟩
      · rw [hp', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
        have := mul_nonneg η0 (norm_nonneg e); linarith
      · rw [hp', dist_eq_norm, hfb, norm_smul, norm_neg, Real.norm_of_nonneg (by linarith)]
        exact hin
      · rw [add_sub_cancel_left, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos hrp.le (hmax l hl)
    have h2 := hmin _ _ _ _ hC
    have h3 := closer (o' := (x i').1) (p' := (x i').1 + r • (w + s • T)) hw hT hwT E.unit_n hp
      (add_sub_cancel_left _ _) hrp hs0 hpa (by
        rw [hp', add_sub_cancel_left, real_inner_smul_left, he, E.perp, mul_zero])
      (by rw [← hcd]; exact hc) (by rw [← hcd, ← hgd]; exact hsc) (by rw [← hzw]; exact z1)
      (by rw [← hzw, ← hzT]; exact z2)
    linarith
  · -- the end is beyond the clear part: the end of the edge is high
    have hewL : -‖e‖ ≤ ew :=
      (abs_le.mp (abs_le_of_sq_le_sq (by linarith [sq_nonneg eT]) (norm_nonneg e))).1
    have h2 : -5 ≤ (1 - (θ + η)) * ew := by
      rcases le_total 0 (1 - (θ + η)) with h | h
      · have := mul_le_mul_of_nonneg_left hewL h; linarith
      · have := mul_nonneg_of_nonpos_of_nonpos h hew0.le; linarith
    linarith

/-- **A hull edge for an exit** (PROOF.md, Lemma 2, discrete form over the hull edges). -/
theorem exit_edge : ∃ C₀ : ℕ, ∀ (k : ℕ) (x : LConf k), FatConfig (pos x) → RedHull x →
    (∃ i, (x i).2 = 0) → OffDeep x (C₀ * k) → ∃ i ja jb n p, EdgePath x i ja jb n p := by
  refine ⟨500, fun k x _ _ hoff hd => ?_⟩
  push_cast at hd
  have hk : (1 : ℝ) ≤ k := by
    obtain ⟨i, -⟩ := hoff
    exact_mod_cast i.pos
  have hd' : OffDeep x 500 := fun i hi u hu => by
    obtain ⟨l, hl⟩ := hd i hi u hu
    exact ⟨l, le_trans (by linarith) hl⟩
  -- a clear point with the shortest path
  obtain ⟨w1, hw1, -⟩ := perp_unit 0
  obtain ⟨T1, hT1, hwT1⟩ := perp_unit w1
  obtain ⟨s1, i1, a1, b1, r1, -, -, -, hC1⟩ := window x hd hoff hw1 hT1 hwT1
  obtain ⟨i, ja, jb, p, C, hmin⟩ := clear_min x ⟨i1, a1, b1, _, hC1⟩
  obtain ⟨n, E⟩ := C.edge
  obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := Swept.seg_param.1 C.mem
  have hpa : inner ℝ (p - (x ja).1) n = 0 := by
    rw [← hθ, add_sub_cancel_left, real_inner_smul_left, E.perp, mul_zero]
  have hH : 500 ≤ inner ℝ (p - (x i).1) n := by
    obtain ⟨l, hl⟩ := hd' i C.off n E.unit_n
    have h2 := E.support l
    have e : p - (x i).1 = (p - (x ja).1) - ((x l).1 - (x ja).1) + ((x l).1 - (x i).1) := by abel
    rw [e, inner_add_left, inner_sub_left (p - (x ja).1), hpa]; linarith
  have hp0 : p - (x i).1 ≠ 0 := by
    intro h; rw [h, inner_zero_left] at hH; norm_num at hH
  obtain ⟨r0, hr0d⟩ : ∃ r0, r0 = ‖p - (x i).1‖ := ⟨_, rfl⟩
  have hr0 : 0 < r0 := by rw [hr0d]; exact norm_pos_iff.mpr hp0
  obtain ⟨w, hwd⟩ : ∃ w, w = unitV (p - (x i).1) := ⟨_, rfl⟩
  have hw : ‖w‖ = 1 := by rw [hwd]; exact sf_unitV_norm hp0
  have hp : p - (x i).1 = r0 • w := by rw [hr0d, hwd]; exact norm_smul_unitV hp0
  have hc : 0 < inner ℝ n w := by
    rw [hp, real_inner_smul_left, real_inner_comm] at hH
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hr0.le h; linarith
  obtain ⟨T, hT, hwT, hg⟩ : ∃ T : P, ‖T‖ = 1 ∧ inner ℝ w T = 0 ∧ 0 ≤ inner ℝ n T := by
    obtain ⟨T, hT, hwT⟩ := perp_unit w
    rcases le_total 0 (inner ℝ n T) with h | h
    · exact ⟨T, hT, hwT, h⟩
    · exact ⟨-T, by rw [norm_neg]; exact hT, by rw [inner_neg_right, hwT, neg_zero],
        by rw [inner_neg_right]; linarith⟩
  -- the shortest path is almost perpendicular to the edge
  have hlean : 10 * inner ℝ n T ≤ inner ℝ n w := by
    by_contra h; push Not at h
    obtain ⟨s, i', ja', jb', r, hs0, hs1, hr, hC⟩ := window x hd hoff hw hT hwT
    have h2 := hmin _ _ _ _ hC
    obtain ⟨n', E'⟩ := hC.edge
    have h3 : inner ℝ ((x i').1 + r • (w + s • T) - (x ja).1) n ≤ 0 := by
      obtain ⟨μ, ⟨m0, m1⟩, hμ⟩ := Swept.seg_param.1 hC.mem
      have e : (x i').1 + r • (w + s • T) - (x ja).1 =
          (1 - μ) • ((x ja').1 - (x ja).1) + μ • ((x jb').1 - (x ja).1) := by
        rw [← hμ]; module
      rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have a1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr m1) (E.support ja')
      have a2 := mul_nonpos_of_nonneg_of_nonpos m0 (E.support jb')
      linarith
    have z1 : inner ℝ ((x i').1 - (x i).1) w ≤ 0 := by
      have h := C.away i' hC.off
      rw [hp, real_inner_smul_left, real_inner_comm] at h
      by_contra h'; push Not at h'
      have := mul_pos hr0 h'; linarith
    have z2 : 0 ≤ inner ℝ ((x i').1 - (x i).1) w + s * inner ℝ ((x i').1 - (x i).1) T := by
      have h := hC.away i C.off
      rw [add_sub_cancel_left, real_inner_smul_left, ← neg_sub (x i').1, inner_neg_right,
        inner_add_left, real_inner_smul_left, real_inner_comm _ w, real_inner_comm _ T] at h
      by_contra h'; push Not at h'
      have := mul_neg_of_pos_of_neg hr h'; linarith
    have h4 := closer (o' := (x i').1) (p' := (x i').1 + r • (w + s • T)) hw hT hwT E.unit_n hp
      (add_sub_cancel_left _ _) hr hs0 hpa h3 hc
      (by have := mul_le_mul_of_nonneg_right hs1 hc.le; linarith) z1 z2
    linarith
  have hfb := min_front x hd' C hmin E hw hT hwT hr0 hp hc hg
  have hfa := min_front x hd' C.symm hmin E.symm hw hT hwT hr0 hp hc hg
  -- lift the end of the path by 2
  have hN := bas_norm hw hT hwT n
  rw [E.unit_n, one_pow] at hN
  obtain ⟨hB, -⟩ := bas hw hT hwT
  have hper := E.perp
  rw [hB] at hper
  have hL := bas_norm hw hT hwT ((x jb).1 - (x ja).1)
  obtain ⟨e, he⟩ : ∃ e, e = (x jb).1 - (x ja).1 := ⟨_, rfl⟩
  have hpe := E.perp
  rw [← he] at hper hL hθ hpe
  obtain ⟨c, hcd⟩ : ∃ c, c = inner ℝ n w := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g, g = inner ℝ n T := ⟨_, rfl⟩
  rw [← hcd, ← hgd] at hN hper hlean
  rw [← hcd] at hc
  rw [← hgd] at hg
  have hgc : 100 * g ^ 2 ≤ c ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hlean 2
    linarith
  obtain ⟨v, hv⟩ : ∃ v, v = (2 / c) • w - (2 : ℝ) • n := ⟨_, rfl⟩
  have hvn : inner ℝ v n = 0 := by
    rw [hv, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, ← hcd,
      real_inner_self_eq_norm_sq, E.unit_n, div_mul_cancel₀ _ hc.ne']; norm_num
  have hv1 : ‖v‖ ≤ 1 := by
    have h2 : ‖v‖ ^ 2 = 4 / c ^ 2 - 4 := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 2 [hv]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hvn, hv, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, ← hcd, real_inner_self_eq_norm_sq, hw]
      field_simp; ring
    have h3 : 4 / c ^ 2 ≤ 5 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [h2]; linarith
  have he0 : e ≠ 0 := by
    intro h
    have h2 := C.far_a
    rw [← hθ, h, smul_zero, add_zero, dist_self] at h2; norm_num at h2
  have hLp := norm_pos_iff.mpr he0
  have hfar : ∀ y : P, 5 ≤ dist p y → 4 ≤ dist (p + v) y := by
    intro y hy
    have h2 := dist_triangle p (p + v) y
    have h3 : dist p (p + v) = ‖v‖ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    linarith
  have fa : 5 ≤ θ * ‖e‖ := by
    have h := C.far_a
    rwa [dist_eq_norm, ← hθ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0] at h
  have fb : 5 ≤ (1 - θ) * ‖e‖ := by
    have h := C.far_b
    have e1 : p - (x jb).1 = (-(1 - θ)) • e := by
      rw [← hθ, neg_smul, sub_smul, one_smul, he]; abel
    rwa [dist_eq_norm, e1, norm_smul, norm_neg, Real.norm_of_nonneg (by linarith)] at h
  have ht1 := sf_unitV_norm he0
  have htn : inner ℝ (unitV e) n = 0 := by rw [unitV, real_inner_smul_left, hpe, mul_zero]
  obtain ⟨η, hη⟩ : ∃ η, η = inner ℝ v (unitV e) * ‖e‖⁻¹ := ⟨_, rfl⟩
  have hve : v = η • e := by
    rw [hη, mul_smul]; exact line_rep ht1 E.unit_n htn hvn
  have hηL : |η| * ‖e‖ ≤ 1 := by rw [← Real.norm_eq_abs, ← norm_smul, ← hve]; exact hv1
  have hη1 : -1 ≤ η * ‖e‖ ∧ η * ‖e‖ ≤ 1 := by
    apply abs_le.mp; rwa [abs_mul, abs_norm]
  have hR : 0 < r0 + 2 / c := by positivity
  have path : p + v + (2 : ℝ) • n - (x i).1 = (r0 + 2 / c) • w := by
    rw [add_smul, ← hp, hv]; abel
  refine ⟨i, ja, jb, n, p + v,
    { off := C.off
      red_a := E.red_a
      red_b := E.red_b
      mem := ?_
      far_a := hfar _ C.far_a
      far_b := hfar _ C.far_b
      unit_n := E.unit_n
      perp := E.perp
      support := E.support
      consecutive := E.consecutive
      inside := ?_
      away := fun l hl => ?_
      lean := ?_
      front_a := ?_
      front_b := ?_ }⟩
  · refine Swept.seg_param.2 ⟨θ + η, ⟨?_, ?_⟩, ?_⟩
    · by_contra h; push Not at h
      have := mul_neg_of_neg_of_pos h hLp; linarith
    · by_contra h; push Not at h
      have := mul_neg_of_neg_of_pos (show 1 - (θ + η) < 0 by linarith) hLp; linarith
    · rw [← he, add_smul, ← add_assoc, hθ, ← hve]
  · have e1 : (x i).1 - (x ja).1 = (p - (x ja).1) - (p - (x i).1) := by abel
    rw [e1, inner_sub_left (p - (x ja).1), hpa]; linarith
  · have h2 := C.away l hl
    rw [hp, real_inner_smul_left] at h2
    rw [path, real_inner_smul_left]
    refine mul_nonpos_of_nonneg_of_nonpos hR.le ?_
    by_contra h; push Not at h
    have := mul_pos hr0 h; linarith
  · rw [path, ← he, real_inner_smul_left, abs_mul, abs_of_pos hR, norm_smul, hw, mul_one,
      Real.norm_of_nonneg hR.le, real_inner_comm]
    have h2 : |10 * inner ℝ e w| ≤ ‖e‖ := by
      refine abs_le_of_sq_le_sq ?_ hLp.le
      have h3 : inner ℝ e w * c = -(inner ℝ e T * g) := by linarith
      have h4 : (inner ℝ e w * c) ^ 2 = (inner ℝ e T * g) ^ 2 := by rw [h3, neg_sq]
      have h5 := mul_le_mul_of_nonneg_left hgc (sq_nonneg (inner ℝ e T))
      have h6 : 100 * inner ℝ e w ^ 2 ≤ inner ℝ e T ^ 2 := by
        by_contra h; push Not at h
        have := mul_lt_mul_of_pos_right h (pow_pos hc 2)
        linarith
      rw [hL]; linarith [sq_nonneg (inner ℝ e w)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h2
    have := mul_le_mul_of_nonneg_left h2 hR.le
    linarith
  · rw [path, real_inner_smul_left]; exact mul_pos hR hfa
  · rw [path, real_inner_smul_left]; exact mul_pos hR hfb

/-! ## Helpers: a path over a hull edge is an exit (`exit_of_edge`) -/

/-- A point of the edge line at lateral distance at least 4 is more than 3 from the path. -/
theorem ep_line {X D H δ τ : ℝ} (hH : 0 < H) (hD : D = δ * (H + 2)) (h1 : -(1 / 9) ≤ δ)
    (h2 : δ ≤ 1 / 9) (hX : X ≤ D - 4 ∨ D + 4 ≤ X) :
    9 < (X - τ * D) ^ 2 + (H - τ * (H + 2)) ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hE : 0 < H + 2 := by linarith
  -- the distance to the line of the path
  have hK : ((X - τ * D) - (H - τ * (H + 2)) * δ) ^ 2 ≤ 9 * (1 + δ ^ 2) := by
    nlinarith [sq_nonneg ((X - τ * D) * δ + (H - τ * (H + 2))), sq_nonneg δ]
  have e : (X - τ * D) - (H - τ * (H + 2)) * δ = X - D + 2 * δ := by rw [hD]; ring
  rw [e] at hK
  have h3 : δ ^ 2 ≤ 1 / 81 := by nlinarith
  rcases hX with h | h <;> nlinarith

/-- **A hull robot near the path is impossible** (`(p, q)` its outward normal, coordinates of the
frame of the edge, the exiting robot at the origin and at depth 4). -/
theorem ep_clear {A B D H X Y p q τ δ : ℝ} (hu : p ^ 2 + q ^ 2 = 1) (hH : 0 < H)
    (hD : D = δ * (H + 2)) (h1 : -(1 / 9) ≤ δ) (h2 : δ ≤ 1 / 9) (hAD : A ≤ D - 4) (hDB : D + 4 ≤ B)
    (hA : (A - X) * p + (H - Y) * q ≤ 0) (hB : (B - X) * p + (H - Y) * q ≤ 0) (hY : Y ≤ H)
    (hdeep : 4 ≤ X * p + Y * q) (hline : Y = H → X ≤ A ∨ B ≤ X) (h0 : 0 ≤ τ) :
    9 < (X - τ * D) ^ 2 + (Y - τ * (H + 2)) ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hE : 0 < H + 2 := by linarith
  set g := X - τ * D with hg
  set e := Y - τ * (H + 2) with he
  have hg3 : |g| ≤ 3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg e]) (by norm_num)
  have he3 : |e| ≤ 3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg g]) (by norm_num)
  obtain ⟨g1, g2⟩ := abs_le.mp hg3
  obtain ⟨e1, e2⟩ := abs_le.mp he3
  have hge : g * p + e * q ≤ 3 := by
    have id : (g * p + e * q) ^ 2 + (g * q - e * p) ^ 2 = (g ^ 2 + e ^ 2) * (p ^ 2 + q ^ 2) := by
      ring
    rw [hu, mul_one] at id
    have : (g * p + e * q) ^ 2 ≤ 3 ^ 2 := by linarith [sq_nonneg (g * q - e * p)]
    exact (abs_le.mp (abs_le_of_sq_le_sq this (by norm_num))).2
  have hM : 0 < q + δ * p := by
    have e3 : τ * ((H + 2) * (q + δ * p)) = X * p + Y * q - (g * p + e * q) := by
      rw [hg, he, hD]; ring
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos h0 (mul_nonpos_of_nonneg_of_nonpos hE.le h)
    linarith
  have hF : 0 ≤ (H - Y) * (q + δ * p) := mul_nonneg (by linarith) hM.le
  -- the main identity
  have key : (X - D) * p + (Y - H) * q = g * p - (2 + e) * δ * p - (H - Y) * (q + δ * p) := by
    rw [hg, he, hD]; ring
  have hp : p = 0 := by
    have b0 : |(2 + e) * δ| ≤ 5 * (1 / 9) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h1, h2⟩)
        (abs_nonneg _) (by norm_num)
    obtain ⟨b1, b2⟩ := abs_le.mp b0
    rcases le_total 0 p with hp | hp
    · have h3 : (D + 4 - X) * p ≤ (B - X) * p := mul_le_mul_of_nonneg_right (by linarith) hp
      have h4 : g * p ≤ 3 * p := mul_le_mul_of_nonneg_right g2 hp
      have h5 : -(5 * (1 / 9)) * p ≤ (2 + e) * δ * p := mul_le_mul_of_nonneg_right b1 hp
      refine le_antisymm ?_ hp
      have h6 : 4 * p ≤ (X - D) * p + (Y - H) * q := by linarith
      rw [key] at h6
      linarith
    · have h3 : (D - 4 - X) * p ≤ (A - X) * p := mul_le_mul_of_nonpos_right (by linarith) hp
      have h4 : g * p ≤ -3 * p := mul_le_mul_of_nonpos_right g1 hp
      have h5 : 5 * (1 / 9) * p ≤ (2 + e) * δ * p := mul_le_mul_of_nonpos_right b2 hp
      refine le_antisymm hp ?_
      have h6 : -4 * p ≤ (X - D) * p + (Y - H) * q := by linarith
      rw [key] at h6
      linarith
  rw [hp] at hM hu hA
  have hq : 0 < q := by linarith
  have hYH : Y = H := by
    refine le_antisymm hY ?_
    by_contra h; push Not at h
    have := mul_pos (sub_pos.mpr h) hq
    linarith
  have := ep_line (τ := τ) hH hD h1 h2 (X := X)
    ((hline hYH).imp (fun h => by linarith) (fun h => by linarith))
  rw [he, hYH] at hcon
  linarith

/-- An Off blocker between an end of the edge and the path would be in front of the path. -/
theorem ep_off {A D H X Y : ℝ} (hH : 0 < H) (h1 : 0 < A * X + H * Y) (h2 : 0 ≤ H * X - A * Y)
    (h3 : 0 < A * D + H * (H + 2)) (h4 : 0 < H * D - A * (H + 2)) : 0 < X * D + Y * (H + 2) := by
  have hN : 0 < A ^ 2 + H ^ 2 := by positivity
  have e : (A ^ 2 + H ^ 2) * (X * D + Y * (H + 2)) =
      (A * X + H * Y) * (A * D + H * (H + 2)) + (H * X - A * Y) * (H * D - A * (H + 2)) := by ring
  have h5 := mul_pos h1 h3
  have h6 := mul_nonneg h2 h4.le
  by_contra h
  push Not at h
  have := mul_nonpos_of_nonneg_of_nonpos hN.le h
  linarith

/-- A Red blocker of the end `(A, H)` of the edge is not beyond the path: the perpendicular from it
to the line of the end would cross the path within 2. -/
theorem ep_red_beyond {A D H X Y : ℝ} (hH : 0 < H)
    (h1 : 0 < A * X + H * Y) (h1' : A * X + H * Y ≤ A ^ 2 + H ^ 2)
    (h3 : 0 < A * D + H * (H + 2)) (h4 : 0 < H * D - A * (H + 2))
    (h5 : (H * X - A * Y) ^ 2 < 4 * (A ^ 2 + H ^ 2)) (hY : Y ≤ H)
    (hcl : ∀ τ, 0 ≤ τ → τ ≤ 1 → 9 < (X - τ * D) ^ 2 + (Y - τ * (H + 2)) ^ 2) :
    X * (H + 2) - Y * D ≤ 0 := by
  by_contra hW
  push Not at hW
  have hE : 0 < H + 2 := by linarith
  have hN : 0 < A ^ 2 + H ^ 2 := by positivity
  obtain ⟨V, hV⟩ : ∃ V, V = H * X - A * Y := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = H * D - A * (H + 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = A * X + H * Y := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = A * D + H * (H + 2) := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N, N = A ^ 2 + H ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = G / F := ⟨_, rfl⟩
  rw [← hG] at h1
  rw [← hG, ← hNd] at h1'
  rw [← hF] at h3
  rw [← hΔ] at h4
  rw [← hV, ← hNd] at h5
  rw [← hNd] at hN
  have hτ0 : 0 < τ := by rw [hτ]; exact div_pos h1 h3
  have hGF : τ * F = G := by rw [hτ]; exact div_mul_cancel₀ _ h3.ne'
  have hW' : N * (X * (H + 2) - Y * D) = V * F - G * Δ := by rw [hNd, hV, hΔ, hG, hF]; ring
  have hWp := mul_pos hN hW
  have hs0 : 0 ≤ τ * Δ := mul_nonneg hτ0.le h4.le
  have hs1 : τ * Δ < V := by
    rw [hτ, div_mul_eq_mul_div, div_lt_iff₀ h3]; linarith
  have hτ1 : τ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have a2 : N * (τ * (H + 2)) = G * H - A * (τ * Δ) := by rw [← hGF, hNd, hF, hΔ]; ring
    have a3 : N * Y = G * H - A * V := by rw [hNd, hG, hV]; ring
    have a5 : N * Y ≤ N * H := mul_le_mul_of_nonneg_left hY hN.le
    have a7 : H + 2 < τ * (H + 2) := by
      have := mul_lt_mul_of_pos_right hgt hE; linarith
    have a6 : N * H < N * (τ * (H + 2)) := mul_lt_mul_of_pos_left (by linarith) hN
    rcases le_total 0 A with hA0 | hA0
    · have b1 := mul_nonneg hA0 hs0
      have b2 : G * H ≤ N * H := mul_le_mul_of_nonneg_right h1' hH.le
      linarith
    · have b1 : A * V ≤ A * (τ * Δ) := mul_le_mul_of_nonpos_left hs1.le hA0
      linarith
  have h6 := mul_lt_mul_of_pos_left (hcl _ hτ0.le hτ1) hN
  have e1 : N * ((X - τ * D) ^ 2 + (Y - τ * (H + 2)) ^ 2) =
      (G - τ * F) ^ 2 + (V - τ * Δ) ^ 2 := by
    rw [hNd, hG, hF, hV, hΔ]; ring
  rw [hGF, sub_self] at e1
  have h7 : (V - τ * Δ) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [e1] at h6
  linarith

/-- **A Red blocker of the end `(A, H)` of the edge on the side of the path is on the edge.** -/
theorem ep_red {A B D H X Y p q δ : ℝ} (hH : 0 < H)
    (hD : D = δ * (H + 2)) (d1 : -(1 / 9) ≤ δ) (d2 : δ ≤ 1 / 9) (hAD : A ≤ D - 4) (hDB : D + 4 ≤ B)
    (h2 : 0 ≤ H * X - A * Y) (h4 : 0 < H * D - A * (H + 2)) (hY : Y ≤ H)
    (hA : (A - X) * p + (H - Y) * q ≤ 0) (hB : (B - X) * p + (H - Y) * q ≤ 0)
    (hdeep : 0 < X * p + Y * q) (hW : X * (H + 2) - Y * D ≤ 0) :
    Y = H ∧ A ≤ X ∧ X < B := by
  have hE : 0 < H + 2 := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = H * D - A * (H + 2) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = X * p + Y * q := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (H * X - A * Y) / Δ := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = -(X * (H + 2) - Y * D) / Δ := ⟨_, rfl⟩
  rw [← hΔ] at h4
  rw [← hM] at hdeep
  have hβ0 : 0 ≤ β := by rw [hβ]; exact div_nonneg h2 h4.le
  have hα0 : 0 ≤ α := by rw [hα]; exact div_nonneg (by linarith) h4.le
  have eβ : β * Δ = H * X - A * Y := by rw [hβ]; exact div_mul_cancel₀ _ h4.ne'
  have eα : α * Δ = -(X * (H + 2) - Y * D) := by rw [hα]; exact div_mul_cancel₀ _ h4.ne'
  have eX : X = α * A + β * D := by
    apply mul_right_cancel₀ h4.ne'
    linear_combination (-A) * eα - D * eβ + X * hΔ
  have eY : Y = α * H + β * (H + 2) := by
    apply mul_right_cancel₀ h4.ne'
    linear_combination (-H) * eα - (H + 2) * eβ + Y * hΔ
  -- the point `(D - 2 δ, H)` of the path on the edge line
  have hA' : A * p + H * q ≤ M := by rw [hM]; linarith
  have hB' : B * p + H * q ≤ M := by rw [hM]; linarith
  have hQ : (D - 2 * δ) * p + H * q ≤ M := by
    rcases le_total 0 p with hp | hp
    · have := mul_le_mul_of_nonneg_right (show D - 2 * δ ≤ B by linarith) hp
      linarith
    · have := mul_le_mul_of_nonpos_right (show A ≤ D - 2 * δ by linarith) hp
      linarith
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = β * (H + 2) / H := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγ]; exact div_nonneg (mul_nonneg hβ0 hE.le) hH.le
  have eγ : γ * H = β * (H + 2) := by rw [hγ]; exact div_mul_cancel₀ _ hH.ne'
  have eγD : γ * (D - 2 * δ) = β * D := by rw [hD]; linear_combination δ * eγ
  have hYs : Y = (α + γ) * H := by rw [eY]; linear_combination -eγ
  have hXs : X = α * A + γ * (D - 2 * δ) := by rw [eγD]; exact eX
  have hle : α + γ ≤ 1 := by
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h hH
    linarith
  have hge : 1 ≤ α + γ := by
    have e1 : M = α * (A * p + H * q) + γ * ((D - 2 * δ) * p + H * q) := by
      rw [hM, hYs]; linear_combination p * hXs
    have b1 := mul_le_mul_of_nonneg_left hA' hα0
    have b2 := mul_le_mul_of_nonneg_left hQ hγ0
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h hdeep
    linarith
  have h1' : α + γ = 1 := le_antisymm hle hge
  have hα' : α = 1 - γ := by linarith
  refine ⟨by rw [hYs, h1', one_mul], ?_, ?_⟩
  · have := mul_nonneg hγ0 (show 0 ≤ D - 2 * δ - A by linarith)
    rw [hXs, hα']; linarith
  · have b1 := mul_nonneg hα0 (show 0 ≤ B - A - 3 by linarith)
    have b2 := mul_nonneg hγ0 (show 0 ≤ B - (D - 2 * δ) - 3 by linarith)
    rw [hα'] at b1
    rw [hXs, hα']; linarith

/-- The two ends of an edge path can be swapped. -/
theorem EdgePath.symm {k : ℕ} {x : LConf k} {i ja jb : Fin k} {n p : P}
    (E : EdgePath x i ja jb n p) : EdgePath x i jb ja n p := by
  have e : (x ja).1 - (x jb).1 = -((x jb).1 - (x ja).1) := by abel
  have h0 : ∀ v : P, inner ℝ (v - (x jb).1) n = inner ℝ (v - (x ja).1) n := fun v => by
    have : v - (x jb).1 = (v - (x ja).1) - ((x jb).1 - (x ja).1) := by abel
    rw [this, inner_sub_left, E.perp, sub_zero]
  exact
    { off := E.off
      red_a := E.red_b
      red_b := E.red_a
      mem := by rw [segment_symm]; exact E.mem
      far_a := E.far_b
      far_b := E.far_a
      unit_n := E.unit_n
      perp := by rw [e, inner_neg_left, E.perp, neg_zero]
      support := fun l => by rw [h0]; exact E.support l
      consecutive := fun l => by rw [openSegment_symm]; exact E.consecutive l
      inside := by rw [h0]; exact E.inside
      away := E.away
      lean := by rw [e, inner_neg_right, abs_neg, norm_neg]; exact E.lean
      front_a := E.front_b
      front_b := E.front_a }

/-- The frame of an edge path, with the exiting robot at the origin. -/
theorem edge_frame {k : ℕ} (x : LConf k) (i ja jb : Fin k) {n p : P}
    (E : EdgePath x i ja jb n p) : ∃ (t : P) (A B D H δ : ℝ), ‖t‖ = 1 ∧ inner ℝ t n = 0 ∧
      0 < H ∧ inner ℝ (rl x i ja) t = A ∧ inner ℝ (rl x i ja) n = H ∧ inner ℝ (rl x i jb) t = B ∧
      inner ℝ (rl x i jb) n = H ∧ inner ℝ (p + (2 : ℝ) • n - (x i).1) t = D ∧
      inner ℝ (p + (2 : ℝ) • n - (x i).1) n = H + 2 ∧ D = δ * (H + 2) ∧ -(1 / 9) ≤ δ ∧ δ ≤ 1 / 9 ∧
      A ≤ D - 4 ∧ D + 4 ≤ B ∧ (∀ l, inner ℝ (rl x i l) n ≤ H) ∧
      (∀ l, inner ℝ (rl x i l) n = H → inner ℝ (rl x i l) t ≤ A ∨ B ≤ inner ℝ (rl x i l) t) := by
  set a := (x ja).1 with ha
  set b := (x jb).1 with hb
  set o := (x i).1 with ho
  have hn := E.unit_n
  obtain ⟨θ, ⟨h0, h1⟩, hp⟩ := Swept.seg_param.1 E.mem
  have hba : b - a ≠ 0 := by
    intro h
    have h2 := E.far_a
    rw [← hp, h, smul_zero, add_zero, dist_self] at h2; norm_num at h2
  set L := ‖b - a‖ with hL
  have hL0 : 0 < L := norm_pos_iff.mpr hba
  set t := unitV (b - a) with ht
  have hbat : b - a = L • t := norm_smul_unitV hba
  have ht1 : ‖t‖ = 1 := sf_unitV_norm hba
  have htn : inner ℝ t n = 0 := by rw [ht, unitV, real_inner_smul_left, E.perp, mul_zero]
  have hnt : inner ℝ n t = 0 := by rw [real_inner_comm]; exact htn
  have htt : inner ℝ t t = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ht1, one_pow]
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  set A := inner ℝ (a - o) t with hA
  set H := inner ℝ (a - o) n with hH
  have hH0 : 0 < H := by
    have := E.inside
    rw [hH, ← neg_sub o a, inner_neg_left]; linarith
  have eb : b - o = (a - o) + L • t := by rw [← hbat]; abel
  have ed : p + (2 : ℝ) • n - o = (a - o) + (θ * L) • t + (2 : ℝ) • n := by
    rw [← hp, hbat, smul_smul]; abel
  have hBt : inner ℝ (b - o) t = A + L := by
    rw [eb, inner_add_left, real_inner_smul_left, htt, mul_one]
  have hBn : inner ℝ (b - o) n = H := by
    rw [eb, inner_add_left, real_inner_smul_left, htn, mul_zero, add_zero]
  have hDt : inner ℝ (p + (2 : ℝ) • n - o) t = A + θ * L := by
    rw [ed, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, htt, hnt]
    ring
  have hDn : inner ℝ (p + (2 : ℝ) • n - o) n = H + 2 := by
    rw [ed, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, htn, hnn]
    ring
  have fa : 4 ≤ θ * L := by
    have h2 := E.far_a
    have e : p - a = (θ * L) • t := by rw [← hp, hbat, smul_smul]; abel
    rwa [dist_eq_norm, e, norm_smul, ht1, mul_one, Real.norm_of_nonneg (by positivity)] at h2
  have fb : 4 ≤ (1 - θ) * L := by
    have h2 := E.far_b
    have e : p - b = (-((1 - θ) * L)) • t := by
      have h3 : p - b = (θ - 1) • (b - a) := by
        rw [← hp, sub_smul, one_smul]; abel
      rw [h3, hbat, smul_smul]; congr 1; ring
    rwa [dist_eq_norm, e, norm_smul, ht1, mul_one, norm_neg,
      Real.norm_of_nonneg (mul_nonneg (by linarith) hL0.le)] at h2
  have hE : 0 < H + 2 := by linarith
  have hlean : 81 * (A + θ * L) ^ 2 ≤ (H + 2) ^ 2 := by
    have h2 := E.lean
    change |inner ℝ (p + (2 : ℝ) • n - o) (b - a)| ≤ 1 / 10 * (‖p + (2 : ℝ) • n - o‖ * L) at h2
    rw [hbat, real_inner_smul_right, hDt, abs_mul, abs_of_pos hL0] at h2
    have h3 : |A + θ * L| ≤ 1 / 10 * ‖p + (2 : ℝ) • n - o‖ := by
      by_contra h; push Not at h
      have := mul_lt_mul_of_pos_left h hL0; linarith
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h5 := bas_norm ht1 hn htn (p + (2 : ℝ) • n - o)
    rw [hDt, hDn] at h5
    rw [sq_abs, mul_pow, h5] at h4
    nlinarith [sq_nonneg (A + θ * L), sq_nonneg (H + 2)]
  have hδ := abs_le_of_sq_le_sq (show (9 * (A + θ * L)) ^ 2 ≤ (H + 2) ^ 2 by nlinarith) hE.le
  obtain ⟨g1, g2⟩ := abs_le.mp hδ
  refine ⟨t, A, A + L, A + θ * L, H, (A + θ * L) / (H + 2), ht1, htn, hH0, rfl, rfl, hBt, hBn, hDt,
    hDn, (div_mul_cancel₀ _ hE.ne').symm, ?_, ?_, by linarith, by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ hE]; linarith
  · rw [div_le_iff₀ hE]; linarith
  · intro l
    have h2 := E.support l
    have e : rl x i l = ((x l).1 - a) + (a - o) := by rw [rl]; abel
    rw [e, inner_add_left]; linarith
  · intro l hl
    by_contra hcon
    push Not at hcon
    obtain ⟨h2, h3⟩ := hcon
    refine E.consecutive l ?_
    rw [openSegment_eq_image']
    refine ⟨(inner ℝ (rl x i l) t - A) / L, ⟨div_pos (by linarith) hL0, ?_⟩, ?_⟩
    · rw [div_lt_one hL0]; linarith
    · have h4 : (x l).1 - a = inner ℝ ((x l).1 - a) t • t := by
        refine line_rep ht1 hn htn ?_
        have e : (x l).1 - a = rl x i l - (a - o) := by rw [rl]; abel
        rw [e, inner_sub_left, hl]; exact sub_self _
      have h5 : inner ℝ ((x l).1 - a) t = inner ℝ (rl x i l) t - A := by
        rw [hA, ← inner_sub_left]; congr 1; rw [rl]; abel
      show a + ((inner ℝ (rl x i l) t - A) / L) • (b - a) = (x l).1
      rw [hbat, smul_smul, div_mul_cancel₀ _ hL0.ne', ← h5, ← h4]; abel

/-- **Every Red robot is more than 3 from the path** of an edge path. -/
theorem edge_clear {k : ℕ} (x : LConf k) (hb : RedHull x) (hd : OffDeep x 4) (i ja jb : Fin k)
    {n p : P} (E : EdgePath x i ja jb n p) {t : P} {A B D H δ : ℝ} (ht : ‖t‖ = 1)
    (htn : inner ℝ t n = 0) (hH : 0 < H) (a1 : inner ℝ (rl x i ja) t = A)
    (a2 : inner ℝ (rl x i ja) n = H) (b1 : inner ℝ (rl x i jb) t = B)
    (b2 : inner ℝ (rl x i jb) n = H) (hD : D = δ * (H + 2)) (d1 : -(1 / 9) ≤ δ) (d2 : δ ≤ 1 / 9)
    (hAD : A ≤ D - 4) (hDB : D + 4 ≤ B) (hlow : ∀ l, inner ℝ (rl x i l) n ≤ H)
    (hline : ∀ l, inner ℝ (rl x i l) n = H →
      inner ℝ (rl x i l) t ≤ A ∨ B ≤ inner ℝ (rl x i l) t) (m : Fin k) (hm : (x m).2 = 1) :
    ∃ q1 q2 : ℝ, (A - inner ℝ (rl x i m) t) * q1 + (H - inner ℝ (rl x i m) n) * q2 ≤ 0 ∧
      (B - inner ℝ (rl x i m) t) * q1 + (H - inner ℝ (rl x i m) n) * q2 ≤ 0 ∧
      4 ≤ inner ℝ (rl x i m) t * q1 + inner ℝ (rl x i m) n * q2 ∧
      ∀ τ, 0 ≤ τ → 9 < (inner ℝ (rl x i m) t - τ * D) ^ 2 +
        (inner ℝ (rl x i m) n - τ * (H + 2)) ^ 2 := by
  obtain ⟨u, hu, hle, -⟩ := hb m hm
  obtain ⟨hB, -⟩ := bas ht E.unit_n htn
  have hrel : ∀ l, inner ℝ (rl x i l) u ≤ inner ℝ (rl x i m) u := fun l => by
    have e : (x l).1 - (x m).1 = rl x i l - rl x i m := by simp only [rl]; abel
    have h := hle l
    rw [e, inner_sub_left] at h; linarith
  have hA := hrel ja
  have hB' := hrel jb
  obtain ⟨l, hl⟩ := hd i E.off u hu
  have hdeep := le_trans hl (hrel l)
  have hN := bas_norm ht E.unit_n htn u
  rw [hu] at hN
  rw [hB (rl x i ja), hB (rl x i m), a1, a2] at hA
  rw [hB (rl x i jb), hB (rl x i m), b1, b2] at hB'
  rw [hB (rl x i m)] at hdeep
  refine ⟨inner ℝ u t, inner ℝ u n, by linarith, by linarith, hdeep, fun τ h0 => ?_⟩
  exact ep_clear (p := inner ℝ u t) (q := inner ℝ u n) (by linarith) hH hD d1 d2 hAD hDB
    (by linarith) (by linarith) (hlow m) hdeep (hline m) h0

/-- **The exiting robot sees the end `ja` of the edge.** -/
theorem edge_sees {k : ℕ} (x : LConf k) (hc : FatConfig (pos x)) (hb : RedHull x)
    (hd : OffDeep x 4) (i ja jb : Fin k) {n p : P} (E : EdgePath x i ja jb n p) :
    SeesFatBoundary (pos x) i ja := by
  by_contra hns
  obtain ⟨t, A, B, D, H, δ, ht, htn, hH, a1, a2, b1, b2, dt, dn, hD, d1, d2, hAD, hDB, hlow, hline⟩ :=
    edge_frame x i ja jb E
  obtain ⟨hB, s, hs, hcr⟩ := bas ht E.unit_n htn
  have hij : i ≠ ja := by
    rintro rfl
    have h1 := E.off
    rw [E.red_a] at h1; exact absurd h1 (by decide)
  obtain ⟨m, hmi, hms, h1, h1', h3, h4⟩ := hidden_side (pos x) hc i ja hij hns (-s)
    (by rcases hs with rfl | rfl <;> simp)
  change 0 < inner ℝ (rl x i m) (rl x i ja) at h1
  change inner ℝ (rl x i m) (rl x i ja) ≤ ‖rl x i ja‖ ^ 2 at h1'
  change 0 ≤ -s * cross (rl x i ja) (rl x i m) at h3
  change -s * cross (rl x i ja) (rl x i m) < 2 * ‖rl x i ja‖ at h4
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ecr : -s * cross (rl x i ja) (rl x i m) =
      H * inner ℝ (rl x i m) t - A * inner ℝ (rl x i m) n := by
    rw [hcr, a1, a2]
    linear_combination (H * inner ℝ (rl x i m) t - A * inner ℝ (rl x i m) n) * hss
  rw [ecr] at h3 h4
  rw [hB, a1, a2] at h1 h1'
  have hN := bas_norm ht E.unit_n htn (rl x i ja)
  rw [a1, a2] at hN
  rw [hN] at h1'
  have h5 : (H * inner ℝ (rl x i m) t - A * inner ℝ (rl x i m) n) ^ 2 < 4 * (A ^ 2 + H ^ 2) := by
    have := pow_lt_pow_left₀ h4 h3 two_ne_zero
    rw [mul_pow, hN] at this; linarith
  have hfr := E.front_a
  change 0 < inner ℝ (p + (2 : ℝ) • n - (x i).1) (rl x i ja) at hfr
  rw [hB, dt, dn, a1, a2] at hfr
  have h6 : 0 < H * D - A * (H + 2) := by nlinarith
  rcases (show (x m).2 = 0 ∨ (x m).2 = 1 by omega) with hm | hm
  · have h7 := E.away m hm
    change inner ℝ (p + (2 : ℝ) • n - (x i).1) (rl x i m) ≤ 0 at h7
    rw [hB, dt, dn] at h7
    have := ep_off hH (by linarith) h3 (by linarith) h6
    linarith
  · obtain ⟨q1, q2, g1, g2, g3, g4⟩ := edge_clear x hb hd i ja jb E ht htn hH a1 a2 b1 b2 hD d1 d2
      hAD hDB hlow hline m hm
    obtain ⟨e1, e2, e3⟩ := ep_red hH hD d1 d2 hAD hDB h3 h6 (hlow m) g1 g2 (by linarith)
      (ep_red_beyond hH (by linarith) (by linarith) (by linarith) h6 h5 (hlow m)
        (fun τ h0 _ => g4 τ h0))
    have e4 : inner ℝ (rl x i m) t = A := by
      rcases hline m e1 with h | h
      · exact le_antisymm h e2
      · linarith
    have e5 : (x m).1 - (x ja).1 = rl x i m - rl x i ja := by simp only [rl]; abel
    have h8 := bas_norm ht E.unit_n htn (rl x i m - rl x i ja)
    rw [inner_sub_left (rl x i m), inner_sub_left (rl x i m), e1, e4, a1, a2, sub_self, sub_self] at h8
    have h9 : rl x i m - rl x i ja = 0 := by
      rw [← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.mp (by rw [h8]; norm_num)
    rw [← e5] at h9
    have h10 : m = ja := hc.injective (sub_eq_zero.mp h9)
    rw [h10] at hms
    exact hns hms

/-- **The path over such an edge is an allowed exit** (PROOF.md, Lemma 2, (x1)-(x5) and the sight of
`a`, `b`). -/
theorem exit_of_edge : ∃ C₂ : ℕ, ∀ (k : ℕ) (x : LConf k), FatConfig (pos x) → RedSep x →
    RedHull x → OffDeep x C₂ → ∀ i ja jb n p, EdgePath x i ja jb n p →
      ExitCase (gview x i) := by
  refine ⟨4, fun k x hc _ hb hd i ja jb n p E => ?_⟩
  push_cast at hd
  classical
  -- no direction has all robots weakly on one side
  have nohalf : ∀ v : P, v ≠ 0 → ¬ ∀ q ∈ (gview x i).pts, inner ℝ v (q - (x i).1) ≤ 0 := by
    intro v hv h
    obtain ⟨l, hl⟩ := hd i E.off (unitV v) (sf_unitV_norm hv)
    have hli : l ≠ i := by
      rintro rfl; rw [sub_self, inner_zero_left] at hl; norm_num at hl
    have h1 := away_of_seen x hc i v h l hli
    rw [unitV, real_inner_smul_right, real_inner_comm] at hl
    have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg v)) h1
    linarith
  refine ⟨?_, ?_, E.off, (x ja).1, (x jb).1, n, p, ?_⟩
  · rintro (hL | hM)
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hL.2
      have hqm : q ∈ (gview x i).pts := by rw [hq]; exact Finset.mem_singleton_self _
      refine nohalf (-(q - (x i).1)) (neg_ne_zero.mpr (sub_ne_zero.mpr (pts_ne_own x i q hqm)))
        fun q' hq' => ?_
      rw [hq, Finset.mem_singleton] at hq'
      rw [hq', inner_neg_left]
      exact neg_nonpos.mpr real_inner_self_nonneg
    · obtain ⟨-, -, y, z, -, hyz, hop⟩ := hM
      obtain ⟨s, hs, hps⟩ := perp_unit (z - y)
      rw [openSegment_eq_image'] at hop
      obtain ⟨θ, -, hθ⟩ := hop
      change y + θ • (z - y) = (x i).1 at hθ
      refine nohalf s (by rintro rfl; rw [norm_zero] at hs; norm_num at hs) fun q hq => ?_
      rw [hyz, Finset.mem_insert, Finset.mem_singleton] at hq
      rw [real_inner_comm, ← hθ]
      rcases hq with rfl | rfl
      · have e : q - (q + θ • (z - q)) = (-θ) • (z - q) := by rw [neg_smul]; abel
        rw [e, real_inner_smul_left, hps, mul_zero]
      · have e : q - (y + θ • (q - y)) = (1 - θ) • (q - y) := by rw [sub_smul, one_smul]; abel
        rw [e, real_inner_smul_left, hps, mul_zero]
  · rintro ⟨u, c, hu⟩
    obtain ⟨s, hs0, -, hall⟩ := out_all x hc i hu
    refine nohalf u (by intro h; have := hu.unit_u; rw [h, norm_zero] at this; norm_num at this)
      fun q hq => ?_
    obtain ⟨j, hj, -, rfl⟩ := sees_of_pts x i hq
    rw [real_inner_comm]
    have h2 := hall j hj
    have h3 := mul_nonneg hs0 (norm_nonneg ((x j).1 - (x i).1))
    linarith
  have red_ne : ∀ {j}, (x j).2 = 1 → j ≠ i := by
    rintro j hj rfl
    have := E.off
    rw [hj] at this; exact absurd this (by decide)
  have sa := edge_sees x hc hb hd i ja jb E
  have sb := edge_sees x hc hb hd i jb ja E.symm
  refine
    { ha := ?_
      hb := ?_
      mem := E.mem
      unit_n := E.unit_n
      perp := E.perp
      inside := E.inside
      support := fun q hq => ?_
      away := fun g hg h0 => ?_
      clear := fun g hg h1 => ?_
      front_a := E.front_a
      front_b := E.front_b }
  · have h := mem_seen_of_sees x hc i ja (red_ne E.red_a) sa
    have e : x ja = ((x ja).1, 1) := by rw [← E.red_a]
    rwa [e] at h
  · have h := mem_seen_of_sees x hc i jb (red_ne E.red_b) sb
    have e : x jb = ((x jb).1, 1) := by rw [← E.red_b]
    rwa [e] at h
  · obtain ⟨j, -, -, rfl⟩ := sees_of_pts x i hq
    exact E.support j
  · obtain ⟨j, -, -, rfl⟩ := sees_of_mem_seen x i hg
    exact E.away j h0
  · obtain ⟨m, -, -, rfl⟩ := sees_of_mem_seen x i hg
    obtain ⟨t, A, B, D, H, δ, ht, htn, hH, a1, a2, b1, b2, dt, dn, hD, d1, d2, hAD, hDB, hlow,
      hline⟩ := edge_frame x i ja jb E
    obtain ⟨-, -, -, -, -, g4⟩ := edge_clear x hb hd i ja jb E ht htn hH a1 a2 b1 b2 hD d1 d2
      hAD hDB hlow hline m h1
    obtain ⟨y, hy, hyd⟩ := (Swept.seg_compact (x i).1 (p + (2 : ℝ) • n)).exists_infDist_eq_dist
      ⟨_, left_mem_segment ℝ _ _⟩ (x m).1
    change 3 < Metric.infDist (x m).1 (segment ℝ (x i).1 (p + (2 : ℝ) • n))
    rw [hyd]
    obtain ⟨τ, ⟨h0, -⟩, rfl⟩ := Swept.seg_param.1 hy
    have h2 := g4 τ h0
    have e : (x m).1 - ((x i).1 + τ • (p + (2 : ℝ) • n - (x i).1)) =
        rl x i m - τ • (p + (2 : ℝ) • n - (x i).1) := by rw [rl]; abel
    have h3 := bas_norm ht E.unit_n htn (rl x i m - τ • (p + (2 : ℝ) • n - (x i).1))
    rw [inner_sub_left (rl x i m), inner_sub_left (rl x i m), real_inner_smul_left,
      real_inner_smul_left, dt, dn] at h3
    rw [dist_eq_norm, e]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [h3]; linarith

/-- **An exit exists** once all Off robots are deep inside the hull (PROOF.md, Lemma 2). -/
theorem exit_exists : ∃ C₀ : ℕ, ∀ (k : ℕ) (x : LConf k), FatConfig (pos x) → RedSep x →
    RedHull x → (∃ i, (x i).2 = 0) → OffDeep x (C₀ * k) → ∃ i, ExitCase (gview x i) := by
  obtain ⟨C₀, h₀⟩ := exit_edge
  obtain ⟨C₂, h₂⟩ := exit_of_edge
  refine ⟨C₀ + C₂, fun k x hc hs hb hoff hd => ?_⟩
  have hk : (1 : ℝ) ≤ k := by
    obtain ⟨i, -⟩ := hoff
    exact_mod_cast i.pos
  have mono : ∀ ρ : ℝ, ρ ≤ ((C₀ + C₂ : ℕ) : ℝ) * k → OffDeep x ρ := fun ρ hρ i hi u hu => by
    obtain ⟨l, hl⟩ := hd i hi u hu
    exact ⟨l, hρ.trans hl⟩
  have h0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
  obtain ⟨i, ja, jb, n, p, E⟩ := h₀ k x hc hb hoff (mono _ (by push_cast; nlinarith))
  exact ⟨i, h₂ k x hc hs hb (mono _ (by push_cast; nlinarith)) i ja jb n p E⟩

/-- **Every robot turns Red within `O(k)` rounds** ([Alsaedi2022Fat] Lemmas 12-13 p. 15 with
Lemma 5, for the own program): one constant `C` for every team. -/
theorem all_red : ∃ C : ℕ, ∀ (k : ℕ) (c : Config k), 2 ≤ k → FatConfig c →
    ∀ xs : ℕ → LConf k, IsRun c xs → ∃ T ≤ C * k + C, ∀ i, (xs T i).2 = 1 := by
  classical
  obtain ⟨C₁, h₁⟩ := hull_gap
  obtain ⟨C₀, h₀⟩ := exit_exists
  refine ⟨C₀ + C₁ + 1, fun k c hk hc xs hr => ?_⟩
  by_contra hno
  push Not at hno
  set T₁ := C₀ * k + C₁ with hT₁
  have key : ∀ n, n ≤ k + 1 →
      (Finset.univ.filter (fun i => (xs (T₁ + n) i).2 = 0)).card + n ≤ k := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa using Finset.card_le_univ (Finset.univ.filter (fun i => (xs (T₁ + 0) i).2 = 0))
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      obtain ⟨h1, h2, h3⟩ := run_inv hc hr (T₁ + n)
      obtain ⟨i, hi⟩ := hno (T₁ + n) (by rw [hT₁]; nlinarith)
      have hdeep : OffDeep (xs (T₁ + n)) (C₀ * k) := fun i hi u hu => by
        obtain ⟨l, hl⟩ := h₁ k c hk hc xs hr (T₁ + n) i hi u hu
        refine ⟨l, le_trans ?_ hl⟩
        rw [hT₁]; push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        linarith
      obtain ⟨e, he⟩ := h₀ k _ h1 h2 h3 ⟨i, by omega⟩ hdeep
      have hlt : (Finset.univ.filter (fun i => (xs (T₁ + (n + 1)) i).2 = 0)).card <
          (Finset.univ.filter (fun i => (xs (T₁ + n) i).2 = 0)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2.2.1⟩, fun hm => ?_⟩
          have h5 := (exit_move _ h1 e he (hr.mem_moves (T₁ + n) e)).1
          have h6 : (xs (T₁ + n + 1) e).2 = 0 := (Finset.mem_filter.mp hm).2
          rw [h5] at h6; exact absurd h6 (by decide)
        · intro j hj
          have h6 : (xs (T₁ + n + 1) j).2 = 0 := (Finset.mem_filter.mp hj).2
          have h7 := off_stay _ j _ (hr.mem_moves (T₁ + n) j) h6
          rw [h7] at h6
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6⟩
      omega
  have := key (k + 1) le_rfl
  omega

end MobilityMatters.Survey.MutualVisibility.FatFsync.Alsaedi
