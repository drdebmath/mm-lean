module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.DefectedFsyncNonRigid
public import MobilityMatters.Plane.FrameDist
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The program for `(4, 2)`-defected FSYNC non-rigid gathering (hub task 6082)

Part 1 of the proof of the row in `Survey/Gathering/Rows/DefectedFsyncNonRigid.lean`: the program and
the reduction to rigid runs.

* Program (`wt`, `goal`, `alg`), for the triangle of the robot and the two points it sees: the
  midpoint of the unique longest side; `0.9 / 0.05 / 0.05` (apex first) for exactly two longest sides;
  the centroid of an equilateral triangle. Exception: a robot at a base vertex of a `30°-30°-120°`
  triangle (`Thin`) goes to `0.7` own point, `0.15` and `0.15` of the two others.
* Every destination is a convex combination of the four positions with a certificate (`Cert`), so the
  largest distance contracts geometrically, and from some round on every move is rigid
  (`eventually_rigid`).
* At most three points gather (`three_gather`), so it is enough to exclude rigid runs that keep four
  distinct points for ever (`gathers_of_rigid`, `gathers_of_injective`).
-/

namespace MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

open MobilityMatters.Plane (P Frame NonRigidMove)

noncomputable section

/-! ## Squared distances and convex combinations -/

/-- The squared distance, in coordinates. -/
def sq (p q : P) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

theorem sq_eq (p q : P) : sq p q = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, sq]

theorem sq_self (p : P) : sq p p = 0 := by simp [sq]

theorem sq_nonneg' (p q : P) : 0 ≤ sq p q := by unfold sq; positivity

/-- `d` is the combination of the four positions with the weights `W`. -/
def Comb (p : Fin 4 → P) (W : Fin 4 → ℝ) (d : P) : Prop :=
  (∀ k, 0 ≤ W k) ∧ ∑ k, W k = 1 ∧ ∀ c, d c = ∑ k, W k * p k c

theorem line_identity (W V x : Fin 4 → ℝ) (h : ∑ k, W k = ∑ k, V k) :
    (∑ k, W k * x k - ∑ k, V k * x k) ^ 2 =
      ∑ a, ∑ b, W a * V b * (x a - x b) ^ 2
        - (∑ a, ∑ b, W a * W b * (x a - x b) ^ 2) / 2
        - (∑ a, ∑ b, V a * V b * (x a - x b) ^ 2) / 2 := by
  simp only [Fin.sum_univ_four] at h ⊢
  linear_combination
    (W 0 * x 0 ^ 2 + W 1 * x 1 ^ 2 + W 2 * x 2 ^ 2 + W 3 * x 3 ^ 2
      - (V 0 * x 0 ^ 2 + V 1 * x 1 ^ 2 + V 2 * x 2 ^ 2 + V 3 * x 3 ^ 2)) * h

theorem comb_identity {p : Fin 4 → P} {W V : Fin 4 → ℝ} {d e : P} (hd : Comb p W d)
    (he : Comb p V e) :
    sq d e = ∑ a, ∑ b, W a * V b * sq (p a) (p b)
        - (∑ a, ∑ b, W a * W b * sq (p a) (p b)) / 2
        - (∑ a, ∑ b, V a * V b * sq (p a) (p b)) / 2 := by
  have h := hd.2.1.trans he.2.1.symm
  have h0 := line_identity W V (fun k => p k 0) h
  have h1 := line_identity W V (fun k => p k 1) h
  unfold sq
  rw [hd.2.2 0, hd.2.2 1, he.2.2 0, he.2.2 1, h0, h1]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- The basic estimate: one chosen cross pair `(a, b)` and one chosen inner pair `(u, v)`. -/
theorem comb_bound {p : Fin 4 → P} {W V : Fin 4 → ℝ} {d e : P} {M : ℝ} (hd : Comb p W d)
    (he : Comb p V e) (hM : ∀ a b, sq (p a) (p b) ≤ M) (a b u v : Fin 4) (huv : u ≠ v) :
    sq d e ≤ M - W a * V b * (M - sq (p a) (p b)) - W u * W v * sq (p u) (p v) := by
  have h1 : W a * V b * (M - sq (p a) (p b)) ≤
      ∑ a, ∑ b, W a * V b * (M - sq (p a) (p b)) := by
    have hn : ∀ a b, 0 ≤ W a * V b * (M - sq (p a) (p b)) := fun a b =>
      mul_nonneg (mul_nonneg (hd.1 a) (he.1 b)) (sub_nonneg.2 (hM a b))
    exact (Finset.single_le_sum (f := fun b => W a * V b * (M - sq (p a) (p b)))
      (fun b _ => hn a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, W a * V b * (M - sq (p a) (p b)))
        (fun a _ => Finset.sum_nonneg fun b _ => hn a b) (Finset.mem_univ a))
  have h2 : ∑ a, ∑ b, W a * V b * (M - sq (p a) (p b)) =
      M - ∑ a, ∑ b, W a * V b * sq (p a) (p b) := by
    have : ∑ a, ∑ b, W a * V b * M = M := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, he.2.1, hd.2.1, mul_one, one_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, this]
  have h3 : 2 * (W u * W v * sq (p u) (p v)) ≤ ∑ a, ∑ b, W a * W b * sq (p a) (p b) := by
    have hn : ∀ a b, 0 ≤ W a * W b * sq (p a) (p b) := fun a b =>
      mul_nonneg (mul_nonneg (hd.1 a) (hd.1 b)) (sq_nonneg' _ _)
    have hs : sq (p v) (p u) = sq (p u) (p v) := by unfold sq; ring
    have hu := Finset.single_le_sum (f := fun b => W u * W b * sq (p u) (p b))
      (fun b _ => hn u b) (Finset.mem_univ v)
    have hv := Finset.single_le_sum (f := fun b => W v * W b * sq (p v) (p b))
      (fun b _ => hn v b) (Finset.mem_univ u)
    have hp := Finset.add_le_sum (f := fun a => ∑ b, W a * W b * sq (p a) (p b))
      (s := Finset.univ) (fun a _ => Finset.sum_nonneg fun b _ => hn a b)
      (Finset.mem_univ u) (Finset.mem_univ v) huv
    simp only [hs] at hu hv hp
    linarith
  have h4 : 0 ≤ ∑ a, ∑ b, V a * V b * sq (p a) (p b) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (he.1 a) (he.1 b)) (sq_nonneg' _ _)
  rw [comb_identity hd he]
  linarith

/-! ## Certified destinations -/

/-- The two shapes of a destination: at least three weights `≥ 1/20`, or a point near the middle
of a side `u v` that is a longest side of a triangle `u v z`. -/
def Shape (p : Fin 4 → P) (W : Fin 4 → ℝ) : Prop :=
  (∃ e, ∀ k, k ≠ e → 1 / 20 ≤ W k) ∨
    ∃ u v z, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ 2 / 5 ≤ W u ∧ 2 / 5 ≤ W v ∧
      sq (p u) (p z) ≤ sq (p u) (p v) ∧ sq (p v) (p z) ≤ sq (p u) (p v)

def Cert (p : Fin 4 → P) (d : P) : Prop := ∃ W, Comb p W d ∧ Shape p W

theorem shared {p : Fin 4 → P} {W V : Fin 4 → ℝ} {d e : P} {M : ℝ} (hd : Comb p W d)
    (he : Comb p V e) (hM : ∀ a b, sq (p a) (p b) ≤ M) (z : Fin 4) (hW : 1 / 20 ≤ W z)
    (hV : 1 / 20 ≤ V z) : sq d e ≤ (1 - 1 / 400) * M := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 4, z ≠ v := by clear hW hV; revert z; decide
  have h := comb_bound hd he hM z z z v hv
  have hM0 : 0 ≤ M := (sq_nonneg' (p z) (p z)).trans (hM z z)
  rw [sq_self, sub_zero] at h
  have h1 : 0 ≤ W z * W v * sq (p z) (p v) :=
    mul_nonneg (mul_nonneg (hd.1 z) (hd.1 v)) (sq_nonneg' _ _)
  have h2 : 1 / 400 ≤ W z * V z := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hM0]

theorem cert_close {p : Fin 4 → P} {d e : P} {M : ℝ} (hd : Cert p d) (he : Cert p e)
    (hM : ∀ a b, sq (p a) (p b) ≤ M) : sq d e ≤ (1 - 1 / 400) * M := by
  obtain ⟨W, hW, sW⟩ := hd
  obtain ⟨V, hV, sV⟩ := he
  have hM0 : 0 ≤ M := (sq_nonneg' (p 0) (p 0)).trans (hM 0 0)
  rcases sW with ⟨i, hi⟩ | ⟨u, v, z, huv, huz, hvz, hu, hv, h1, h2⟩
  · rcases sV with ⟨j, hj⟩ | ⟨u', v', z', huv', -, -, hu', hv', -, -⟩
    · obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
        clear hi hj; revert i j; decide
      exact shared hW hV hM k (hi k hk1) (hj k hk2)
    · by_cases h : u' = i
      · exact shared hW hV hM v' (hi v' (fun h' => huv' (h.trans h'.symm))) (by linarith)
      · exact shared hW hV hM u' (hi u' h) (by linarith)
  · rcases sV with ⟨j, hj⟩ | ⟨u', v', z', huv', -, -, hu', hv', -, -⟩
    · by_cases h : u = j
      · exact shared hW hV hM v (by linarith) (hj v (fun h' => huv (h.trans h'.symm)))
      · exact shared hW hV hM u (by linarith) (hj u h)
    · by_cases hz : 2 / 5 ≤ V z
      · have h := comb_bound hW hV hM u z u v huv
        have g1 : 4 / 25 ≤ W u * V z := by nlinarith
        have g2 : 4 / 25 ≤ W u * W v := by nlinarith
        have g3 := mul_le_mul_of_nonneg_right g1 (sub_nonneg.2 (hM u z))
        have g4 := mul_le_mul_of_nonneg_right g2 (sq_nonneg' (p u) (p v))
        linarith
      · have hu'z : u' ≠ z := fun h => hz (h ▸ hu')
        have hv'z : v' ≠ z := fun h => hz (h ▸ hv')
        have hc : u' = u ∨ u' = v ∨ v' = u ∨ v' = v := by
          clear hz h1 h2 hu hv hu' hv'
          revert u v z u' v'; decide
        rcases hc with h | h | h | h
        · exact shared hW hV hM u' (by rw [h]; linarith) (by linarith)
        · exact shared hW hV hM u' (by rw [h]; linarith) (by linarith)
        · exact shared hW hV hM v' (by rw [h]; linarith) (by linarith)
        · exact shared hW hV hM v' (by rw [h]; linarith) (by linarith)

theorem comb_self (p : Fin 4 → P) (i : Fin 4) : Comb p (fun k => if k = i then 1 else 0) (p i) :=
  ⟨fun k => by dsimp only; split <;> norm_num, by simp, fun c => by simp⟩

theorem cert_near {p : Fin 4 → P} {d : P} {M : ℝ} (hd : Cert p d)
    (hM : ∀ a b, sq (p a) (p b) ≤ M) (i : Fin 4) : sq (p i) d ≤ M := by
  obtain ⟨W, hW, -⟩ := hd
  have h := comb_bound (comb_self p i) hW hM 0 0 0 1 (by decide)
  have h1 := mul_nonneg (mul_nonneg ((comb_self p i).1 0) (hW.1 0)) (sub_nonneg.2 (hM 0 0))
  have h2 := mul_nonneg (mul_nonneg ((comb_self p i).1 0) ((comb_self p i).1 1))
    (sq_nonneg' (p 0) (p 1))
  linarith

/-! ## One non-rigid round -/

theorem move_param {δ D w : ℝ} {p d q : P} (hw1 : w ≤ 1) (hwD : w * D ≤ δ) (hD : 0 < D)
    (hpd : dist p d ≤ D) (h : NonRigidMove δ p d q) :
    ∃ t, 0 ≤ t ∧ w ≤ t ∧ t ≤ 1 ∧ ∀ c, q c = (1 - t) * p c + t * d c := by
  obtain ⟨hs, hq⟩ := h
  rcases hq with hq | hq
  · exact ⟨1, by norm_num, hw1, le_rfl, fun c => by rw [hq]; ring⟩
  · obtain ⟨a, t, ha, ht, hat, rfl⟩ := hs
    have hc : ∀ c, (a • p + t • d) c = (1 - t) * p c + t * d c := fun c => by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← hat]; ring
    refine ⟨t, ht, ?_, by linarith, hc⟩
    have h1 : dist p (a • p + t • d) = t * dist p d := by
      have : p - (a • p + t • d) = t • (p - d) := by
        have ha' : a = 1 - t := by linarith
        rw [ha']; module
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg ht, dist_eq_norm]
    rw [h1] at hq
    have h2 : w * D ≤ t * D := hwD.trans (hq.trans (mul_le_mul_of_nonneg_left hpd ht))
    exact le_of_mul_le_mul_right h2 hD

theorem jensen4 {l₁ l₂ l₃ l₄ a b c d : ℝ} (h1 : 0 ≤ l₁) (h2 : 0 ≤ l₂) (h3 : 0 ≤ l₃)
    (h4 : 0 ≤ l₄) (hs : l₁ + l₂ + l₃ + l₄ = 1) :
    (l₁ * a + l₂ * b + l₃ * c + l₄ * d) ^ 2 ≤
      l₁ * a ^ 2 + l₂ * b ^ 2 + l₃ * c ^ 2 + l₄ * d ^ 2 := by
  have h : l₁ * a ^ 2 + l₂ * b ^ 2 + l₃ * c ^ 2 + l₄ * d ^ 2
      - (l₁ * a + l₂ * b + l₃ * c + l₄ * d) ^ 2 =
      l₁ * l₂ * (a - b) ^ 2 + l₁ * l₃ * (a - c) ^ 2 + l₁ * l₄ * (a - d) ^ 2
        + l₂ * l₃ * (b - c) ^ 2 + l₂ * l₄ * (b - d) ^ 2 + l₃ * l₄ * (c - d) ^ 2 := by
    linear_combination (-(l₁ * a ^ 2 + l₂ * b ^ 2 + l₃ * c ^ 2 + l₄ * d ^ 2)) * hs
  have : 0 ≤ l₁ * a ^ 2 + l₂ * b ^ 2 + l₃ * c ^ 2 + l₄ * d ^ 2
      - (l₁ * a + l₂ * b + l₃ * c + l₄ * d) ^ 2 := by rw [h]; positivity
  linarith

theorem pair_contract {M w t s : ℝ} {p p' d d' q q' : P} (hM : 0 ≤ M) (hw : 0 ≤ w)
    (ht : w ≤ t) (ht1 : t ≤ 1) (hs : w ≤ s) (hs1 : s ≤ 1)
    (hq : ∀ c, q c = (1 - t) * p c + t * d c) (hq' : ∀ c, q' c = (1 - s) * p' c + s * d' c)
    (h1 : sq p p' ≤ M) (h2 : sq p d' ≤ M) (h3 : sq d p' ≤ M)
    (h4 : sq d d' ≤ (1 - 1 / 400) * M) : sq q q' ≤ (1 - 1 / 400 * w ^ 2) * M := by
  have l1 : 0 ≤ (1 - t) * (1 - s) := mul_nonneg (by linarith) (by linarith)
  have l2 : 0 ≤ (1 - t) * s := mul_nonneg (by linarith) (by linarith)
  have l3 : 0 ≤ t * (1 - s) := mul_nonneg (by linarith) (by linarith)
  have l4 : 0 ≤ t * s := mul_nonneg (by linarith) (by linarith)
  have j := fun c : Fin 2 => jensen4 (a := p c - p' c) (b := p c - d' c) (c := d c - p' c)
    (d := d c - d' c) l1 l2 l3 l4 (by ring)
  have key : sq q q' ≤ (1 - t) * (1 - s) * sq p p' + (1 - t) * s * sq p d'
      + t * (1 - s) * sq d p' + t * s * sq d d' := by
    have e : ∀ c, q c - q' c = (1 - t) * (1 - s) * (p c - p' c) + (1 - t) * s * (p c - d' c)
        + t * (1 - s) * (d c - p' c) + t * s * (d c - d' c) := fun c => by
      rw [hq, hq']; ring
    have j0 := j 0
    have j1 := j 1
    unfold sq
    rw [e 0, e 1]
    linarith
  have hts : w ^ 2 ≤ t * s := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left h1 l1
  have m2 := mul_le_mul_of_nonneg_left h2 l2
  have m3 := mul_le_mul_of_nonneg_left h3 l3
  have m4 := mul_le_mul_of_nonneg_left h4 l4
  have m5 := mul_le_mul_of_nonneg_right hts hM
  linarith

/-! ## Eventually rigid -/

/-- A run whose moves go to certified destinations. -/
def CertRun (δ : ℝ) (pos : ℕ → Fin 4 → P) : Prop :=
  ∀ t i, ∃ d, Cert (pos t) d ∧ NonRigidMove δ (pos t i) d (pos (t + 1) i)

theorem dist_le_of_sq {p q : P} {D : ℝ} (hD : 0 ≤ D) (h : sq p q ≤ D ^ 2) : dist p q ≤ D := by
  rw [sq_eq] at h
  exact (sq_le_sq₀ dist_nonneg hD).1 h

theorem sq_comm' (p q : P) : sq p q = sq q p := by unfold sq; ring

theorem round_contract {δ D w M : ℝ} {pos : ℕ → Fin 4 → P} (h : CertRun δ pos) (hD : 0 < D)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hwD : w * D ≤ δ) (hMD : M ≤ D ^ 2) (t : ℕ)
    (hM : ∀ a b, sq (pos t a) (pos t b) ≤ M) (a b : Fin 4) :
    sq (pos (t + 1) a) (pos (t + 1) b) ≤ (1 - 1 / 400 * w ^ 2) * M := by
  obtain ⟨d, hd, hm⟩ := h t a
  obtain ⟨d', hd', hm'⟩ := h t b
  have hM0 : 0 ≤ M := (sq_nonneg' (pos t a) (pos t a)).trans (hM a a)
  obtain ⟨x, -, hx, hx1, ex⟩ := move_param hw1 hwD hD
    (dist_le_of_sq hD.le ((cert_near hd hM a).trans hMD)) hm
  obtain ⟨y, -, hy, hy1, ey⟩ := move_param hw1 hwD hD
    (dist_le_of_sq hD.le ((cert_near hd' hM b).trans hMD)) hm'
  exact pair_contract hM0 hw hx hx1 hy hy1 ex ey (hM a b) (cert_near hd' hM a)
    (by rw [sq_comm']; exact cert_near hd hM b) (cert_close hd hd' hM)

/-- **Phase 1.** From some round on every move reaches its destination. -/
theorem eventually_rigid {δ : ℝ} (hδ : 0 < δ) {pos : ℕ → Fin 4 → P} (h : CertRun δ pos) :
    ∃ T, ∀ t, T ≤ t → ∀ i d, Cert (pos t) d → NonRigidMove δ (pos t i) d (pos (t + 1) i) →
      pos (t + 1) i = d := by
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℝ, 0 < D ∧ ∀ a b, sq (pos 0 a) (pos 0 b) ≤ D ^ 2 := by
    refine ⟨1 + ∑ a, ∑ b, sq (pos 0 a) (pos 0 b), ?_, fun a b => ?_⟩
    · have : 0 ≤ ∑ a, ∑ b, sq (pos 0 a) (pos 0 b) :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg' _ _
      linarith
    · have h1 : sq (pos 0 a) (pos 0 b) ≤ ∑ a, ∑ b, sq (pos 0 a) (pos 0 b) :=
        (Finset.single_le_sum (f := fun b => sq (pos 0 a) (pos 0 b))
          (fun b _ => sq_nonneg' _ _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, sq (pos 0 a) (pos 0 b))
          (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg' _ _) (Finset.mem_univ a))
      nlinarith [sq_nonneg' (pos 0 a) (pos 0 b)]
  set w := min 1 (δ / D) with hwdef
  have hw : 0 < w := lt_min one_pos (div_pos hδ hD)
  have hw1 : w ≤ 1 := min_le_left _ _
  have hwD : w * D ≤ δ := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (δ / D)) hD.le
    rwa [div_mul_cancel₀ _ hD.ne'] at this
  set r := 1 - 1 / 400 * w ^ 2 with hr
  have hw2 : 0 < w ^ 2 := by positivity
  have hw3 : w ^ 2 ≤ 1 := pow_le_one₀ hw.le hw1
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have key : ∀ t, ∀ a b, sq (pos t a) (pos t b) ≤ r ^ t * D ^ 2 := by
    intro t
    induction t with
    | zero => simpa using hD0
    | succ t ih =>
      intro a b
      have hle : r ^ t * D ^ 2 ≤ D ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg D) (pow_le_one₀ hr0 hr1.le)
      have := round_contract h hD hw.le hw1 hwD hle t ih a b
      rw [pow_succ]
      calc _ ≤ _ := this
        _ = _ := by rw [← hr]; ring
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < δ ^ 2 / D ^ 2 by positivity) hr1
  refine ⟨T, fun t ht i d hd hm => DefectedPointsView.nonRigid_eq ?_ hm⟩
  refine dist_le_of_sq hδ.le (cert_near hd (fun a b => (key t a b).trans ?_) i)
  have h1 : r ^ t ≤ r ^ T := pow_le_pow_of_le_one hr0 hr1.le ht
  have h2 := mul_le_mul_of_nonneg_right (h1.trans hT.le) (sq_nonneg D)
  rwa [div_mul_cancel₀ _ (by positivity : D ^ 2 ≠ 0)] at h2

/-! ## The program -/

/-- The weights of the two seen points `a, b` (the own point `o` has the rest), from the squared
distances `X = |oa|²`, `Y = |ob|²`, `Z = |ab|²`. Unique longest side: its midpoint, except for a
robot at a base vertex of a `30°-30°-120°` triangle, which goes to `7/10 o + 3/20 a + 3/20 b`. Two
longest sides: `9/10` apex and `1/20` for each base vertex. Equilateral: the centroid. -/
def wt (X Y Z : ℝ) : ℝ × ℝ :=
  if X < Z ∧ Y < Z then (1 / 2, 1 / 2)
  else if Y < X ∧ Z < X then (if Y = Z ∧ X = 3 * Y then (3 / 20, 3 / 20) else (1 / 2, 0))
  else if X < Y ∧ Z < Y then (if X = Z ∧ Y = 3 * X then (3 / 20, 3 / 20) else (0, 1 / 2))
  else if Y < X then (9 / 10, 1 / 20)
  else if X < Y then (1 / 20, 9 / 10)
  else if Z < X then (1 / 20, 1 / 20)
  else (1 / 3, 1 / 3)

theorem wt_swap (X Y Z : ℝ) : wt Y X Z = ((wt X Y Z).2, (wt X Y Z).1) := by
  unfold wt
  by_cases h0 : X < Z ∧ Y < Z
  · simp only [h0, and_self, ↓reduceIte]
  · have h1 : ¬(Y < Z ∧ X < Z) := fun h => h0 h.symm
    rcases lt_trichotomy X Y with h | h | h
    · simp only [h0, h1, h, h.asymm, true_and, false_and, ↓reduceIte]
      split_ifs <;> rfl
    · subst h
      simp only [h0, lt_irrefl, false_and, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [h0, h1, h, h.asymm, true_and, false_and, ↓reduceIte]
      split_ifs <;> rfl

theorem wt_scale {k : ℝ} (hk : 0 < k) (X Y Z : ℝ) : wt (k * X) (k * Y) (k * Z) = wt X Y Z := by
  have hl : ∀ a b : ℝ, k * a < k * b ↔ a < b := fun a b => mul_lt_mul_iff_right₀ hk
  have he : ∀ a b : ℝ, k * a = k * b ↔ a = b := fun a b => mul_right_inj' hk.ne'
  have h3 : ∀ a b : ℝ, k * a = 3 * (k * b) ↔ a = 3 * b := fun a b => by
    rw [← he a (3 * b)]; constructor <;> intro h <;> linarith
  unfold wt
  simp only [hl, he, h3]

/-- The destination of a robot at `o` that sees `a` and `b`. -/
def goal (o a b : P) : P :=
  (1 - (wt (sq o a) (sq o b) (sq a b)).1 - (wt (sq o a) (sq o b) (sq a b)).2) • o
    + (wt (sq o a) (sq o b) (sq a b)).1 • a + (wt (sq o a) (sq o b) (sq a b)).2 • b

theorem goal_swap (o a b : P) : goal o b a = goal o a b := by
  unfold goal
  rw [sq_comm' b a, wt_swap (sq o a) (sq o b) (sq a b)]
  module

theorem sq_toLocal (F : Frame) (x y : P) :
    sq (F.toLocal x) (F.toLocal y) = F.scale ^ 2 * sq x y := by
  rw [sq_eq, sq_eq, PatternFormation.Shared.frame_dist_toLocal]; ring

theorem toGlobal_comb (F : Frame) (β γ : ℝ) (u v w : P) :
    F.toGlobal ((1 - β - γ) • u + β • v + γ • w) =
      (1 - β - γ) • F.toGlobal u + β • F.toGlobal v + γ • F.toGlobal w := by
  apply WithLp.ofLp_injective
  simp only [Frame.toGlobal, WithLp.ofLp_add, WithLp.ofLp_smul]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add]
  module

theorem goal_frame (F : Frame) (o a b : P) :
    F.toGlobal (goal (F.toLocal o) (F.toLocal a) (F.toLocal b)) = goal o a b := by
  unfold goal
  rw [sq_toLocal, sq_toLocal, sq_toLocal, wt_scale (pow_pos F.scale_pos 2), toGlobal_comb,
    Frame.toGlobal_toLocal, Frame.toGlobal_toLocal, Frame.toGlobal_toLocal]

open Classical in
/-- The program: no other point seen, stay; one, the midpoint; two, `goal`. -/
def alg : DefectedPointsView.Program := fun S =>
  if S.card = 1 then MobilityMatters.Plane.midpoint 0 (∑ x ∈ S, x)
  else if h : ∃ x y, x ≠ y ∧ S = {x, y} then goal 0 h.choose h.choose_spec.choose
  else 0

theorem alg_pair {a b : P} (hab : a ≠ b) : alg {a, b} = goal 0 a b := by
  classical
  have h : ∃ x y, x ≠ y ∧ ({a, b} : Finset P) = {x, y} := ⟨a, b, hab, rfl⟩
  unfold alg
  rw [ite_eq_right (by rw [Finset.card_pair hab]; norm_num), dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
  generalize h.choose_spec.choose = y at h1 h2
  generalize h.choose = x at h1 h2
  have hx : x = a ∨ x = b := by
    have : x ∈ ({a, b} : Finset P) := by rw [h2]; simp
    simpa using this
  have hy : y = a ∨ y = b := by
    have : y ∈ ({a, b} : Finset P) := by rw [h2]; simp
    simpa using this
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl h1
  · rfl
  · exact goal_swap _ _ _
  · exact absurd rfl h1

theorem toLocal_inj (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

open DefectedPointsView in
theorem dest_pair (F : Frame) (p : P) {a b : P} (hab : a ≠ b) :
    dest alg F p {a, b} = goal p a b := by
  classical
  have h : observe (framed F p) {a, b} = {(framed F p).toLocal a, (framed F p).toLocal b} := by
    unfold observe
    rw [Finset.image_insert, Finset.image_singleton]
  unfold dest
  rw [h, alg_pair (fun e => hab (toLocal_inj _ e)), ← toLocal_framed_self F p, goal_frame]

open DefectedPointsView in
theorem dest_single (F : Frame) (p q : P) :
    dest alg F p {q} = MobilityMatters.Plane.midpoint p q := by
  rw [← dest_midRule_single F p q]
  unfold dest observe midRule alg
  simp only [Finset.image_singleton, Finset.card_singleton, Finset.sum_singleton, ↓reduceIte]

open DefectedPointsView in
theorem dest_empty (F : Frame) (p : P) : dest alg F p ∅ = p := by
  refine dest_zero F p ∅ ?_
  unfold alg observe
  rw [Finset.image_empty, ite_eq_right (by simp), dite_eq_right]
  rintro ⟨x, y, -, h⟩
  have : x ∈ (∅ : Finset P) := by rw [h]; simp
  simp at this

/-! ## What a robot can do in a round -/

/-- The possible destinations of robot `i` in the configuration `c`. -/
inductive Dst (c : Fin 4 → P) (i : Fin 4) (d : P) : Prop
  | one (h : ∀ j, c j = c i) (e : d = c i)
  | two (j : Fin 4) (hj : c j ≠ c i) (h : ∀ k, c k = c i ∨ c k = c j)
      (e : d = MobilityMatters.Plane.midpoint (c i) (c j))
  | three (j k : Fin 4) (hj : c j ≠ c i) (hk : c k ≠ c i) (hjk : c j ≠ c k)
      (e : d = goal (c i) (c j) (c k))

open DefectedPointsView in
theorem view_dst {c : Fin 4 → P} {i : Fin 4} {S : Finset P} (F : Frame)
    (h : PointsView 2 c i S) : Dst c i (dest alg F (c i) S) := by
  classical
  have mem : ∀ q ∈ offPoints c i, ∃ j, c j ≠ c i ∧ c j = q := fun q hq => by
    simpa [offPoints] using hq
  have mem' : ∀ j, c j ≠ c i → c j ∈ offPoints c i := fun j hj => by
    simp only [offPoints, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, hj, rfl⟩
  have hc := h.card
  rcases Nat.lt_or_ge (offPoints c i).card 2 with h2 | h2
  · rw [min_eq_right h2.le] at hc
    have hS : S = offPoints c i := Finset.eq_of_subset_of_card_le h.sub hc.ge
    subst hS
    interval_cases hn : (offPoints c i).card
    · rw [Finset.card_eq_zero] at hn
      rw [hn, dest_empty]
      refine .one (fun j => ?_) rfl
      by_contra hj
      have := mem' j hj
      rw [hn] at this
      simp at this
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hn
      obtain ⟨j, hj, e⟩ := mem q (by rw [hq]; simp)
      rw [hq, dest_single, ← e]
      refine .two j hj (fun k => ?_) rfl
      by_cases hk : c k = c i
      · exact .inl hk
      · have := mem' k hk
        rw [hq, Finset.mem_singleton] at this
        exact .inr (this.trans e.symm)
  · rw [min_eq_left h2] at hc
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    obtain ⟨j, hj, ej⟩ := mem a (h.sub (by simp))
    obtain ⟨k, hk, ek⟩ := mem b (h.sub (by simp))
    subst ej ek
    exact .three j k hj hk hab (dest_pair F (c i) hab)

theorem comb_three (c : Fin 4 → P) (i j k : Fin 4) {β γ : ℝ} (h1 : 0 ≤ 1 - β - γ) (h2 : 0 ≤ β)
    (h3 : 0 ≤ γ) :
    Comb c (fun t => (if t = i then 1 - β - γ else 0) + (if t = j then β else 0)
      + (if t = k then γ else 0)) ((1 - β - γ) • c i + β • c j + γ • c k) := by
  refine ⟨fun t => ?_, ?_, fun x => ?_⟩
  · dsimp only
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split <;> first | assumption | exact le_rfl
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  · simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem wt_cases (X Y Z : ℝ) :
    (X ≤ Z ∧ Y ≤ Z ∧ (wt X Y Z).1 = 1 / 2 ∧ (wt X Y Z).2 = 1 / 2) ∨
    (Y ≤ X ∧ Z ≤ X ∧ 2 / 5 ≤ (wt X Y Z).1 ∧ (wt X Y Z).1 ≤ 1 / 2 ∧ (wt X Y Z).2 = 0) ∨
    (X ≤ Y ∧ Z ≤ Y ∧ 2 / 5 ≤ (wt X Y Z).2 ∧ (wt X Y Z).2 ≤ 1 / 2 ∧ (wt X Y Z).1 = 0) ∨
    (1 / 20 ≤ (wt X Y Z).1 ∧ 1 / 20 ≤ (wt X Y Z).2 ∧
      1 / 20 ≤ 1 - (wt X Y Z).1 - (wt X Y Z).2) := by
  unfold wt
  split_ifs with h1 h2 h3 h4 h5
  · exact .inl ⟨h1.1.le, h1.2.le, rfl, rfl⟩
  · exact .inr (.inr (.inr (by norm_num)))
  · exact .inr (.inl ⟨h2.1.le, h2.2.le, by norm_num, by norm_num, rfl⟩)
  · exact .inr (.inr (.inr (by norm_num)))
  · exact .inr (.inr (.inl ⟨h4.1.le, h4.2.le, by norm_num, by norm_num, rfl⟩))
  all_goals exact .inr (.inr (.inr (by norm_num)))

theorem goal_cert {c : Fin 4 → P} {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Cert c (goal (c i) (c j) (c k)) := by
  have hw := wt_cases (sq (c i) (c j)) (sq (c i) (c k)) (sq (c j) (c k))
  unfold goal
  generalize (wt (sq (c i) (c j)) (sq (c i) (c k)) (sq (c j) (c k))).1 = β at hw ⊢
  generalize (wt (sq (c i) (c j)) (sq (c i) (c k)) (sq (c j) (c k))).2 = γ at hw ⊢
  rcases hw with ⟨a, b, rfl, rfl⟩ | ⟨a, b, h1, h2, rfl⟩ | ⟨a, b, h1, h2, rfl⟩ | ⟨h1, h2, h3⟩
  · refine ⟨_, comb_three c i j k (by norm_num) (by norm_num) (by norm_num), .inr
      ⟨j, k, i, hjk, hij.symm, hik.symm, ?_, ?_, by rwa [sq_comm' (c j) (c i)],
        by rwa [sq_comm' (c k) (c i)]⟩⟩ <;> simp [hjk, hjk.symm, hij.symm, hik.symm] <;> norm_num
  · refine ⟨_, comb_three c i j k (by linarith) (by linarith) le_rfl, .inr
      ⟨i, j, k, hij, hik, hjk, ?_, ?_, a, b⟩⟩ <;> simp [hij, hij.symm, hik, hjk] <;> linarith
  · refine ⟨_, comb_three c i j k (by linarith) le_rfl (by linarith), .inr
      ⟨i, k, j, hik, hij, hjk.symm, ?_, ?_, a, by rwa [sq_comm' (c k) (c j)]⟩⟩ <;>
      simp [hij, hik, hik.symm, hjk.symm] <;> linarith
  · refine ⟨_, comb_three c i j k (by linarith) (by linarith) (by linarith), .inl ?_⟩
    obtain ⟨e, he⟩ : ∃ e : Fin 4, ∀ t, t ≠ e → t = i ∨ t = j ∨ t = k := by
      revert i j k; decide
    refine ⟨e, fun t ht => ?_⟩
    rcases he t ht with rfl | rfl | rfl
    · simpa [hij, hik] using h3
    · simpa [hij.symm, hjk] using h1
    · simpa [hik.symm, hjk.symm] using h2

theorem dst_cert {c : Fin 4 → P} {i : Fin 4} {d : P} (h : Dst c i d) : Cert c d := by
  have mid : ∀ j z, i ≠ j → i ≠ z → j ≠ z → sq (c i) (c z) ≤ sq (c i) (c j) →
      sq (c j) (c z) ≤ sq (c i) (c j) → Cert c (MobilityMatters.Plane.midpoint (c i) (c j)) := by
    intro j z hij hiz hjz h1 h2
    have e : MobilityMatters.Plane.midpoint (c i) (c j) =
        (1 - 1 / 2 - 0 : ℝ) • c i + (1 / 2 : ℝ) • c j + (0 : ℝ) • c z := by
      unfold MobilityMatters.Plane.midpoint; module
    rw [e]
    refine ⟨_, comb_three c i j z (by norm_num) (by norm_num) le_rfl, .inr
      ⟨i, j, z, hij, hiz, hjz, ?_, ?_, h1, h2⟩⟩ <;> simp [hij, hij.symm, hiz, hjz] <;> norm_num
  have third : ∀ i j : Fin 4, i ≠ j → ∃ z, i ≠ z ∧ j ≠ z := by decide
  cases h with
  | one h e =>
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by clear h e mid; revert i; decide
    obtain ⟨z, h1, h2⟩ := third i j hj
    have := mid j z hj h1 h2 (by rw [h z, h j]) (by rw [h z, h j])
    rw [h j] at this
    rw [e]
    have e' : MobilityMatters.Plane.midpoint (c i) (c i) = c i :=
      MobilityMatters.Plane.half_add_self _
    rwa [e'] at this
  | two j hj h e =>
    have hij : i ≠ j := fun h' => hj (by rw [h'])
    obtain ⟨z, h1, h2⟩ := third i j hij
    rw [e]
    refine mid j z hij h1 h2 ?_ ?_ <;> rcases h z with h' | h' <;> rw [h'] <;>
      simp only [sq_self, sq_comm' (c j) (c i), le_refl, sq_nonneg']
  | three j k hj hk hjk e =>
    rw [e]
    exact goal_cert (fun h => hj (by rw [h])) (fun h => hk (by rw [h])) (fun h => hjk (by rw [h]))

/-! ## Reduction to rigid runs -/

/-- A run in which every robot reaches its destination in every round. -/
def RigidRun (pos : ℕ → Fin 4 → P) : Prop := ∀ t i, Dst (pos t) i (pos (t + 1) i)

theorem gathered_stays {pos : ℕ → Fin 4 → P} (h : RigidRun pos) {T : ℕ}
    (hT : ∀ i j, pos T i = pos T j) (t : ℕ) (ht : T ≤ t) : pos t = pos T := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    funext i
    have h1 := h t i
    rw [ih] at h1
    cases h1 with
    | one _ e => exact e
    | two j hj _ _ => exact absurd (hT j i) hj
    | three j _ hj _ _ _ => exact absurd (hT j i) hj

/-- If every rigid run gathers, the program gathers from every start of every world. -/
theorem gathers_of_rigid (hR : ∀ pos, RigidRun pos → ∃ T, ∀ i j, pos T i = pos T j) {δ : ℝ}
    (hδ : 0 < δ) (start : Fin 4 → P) : DefectedPointsView.Gathers 2 δ alg start := by
  rintro pos ⟨-, fr, hs⟩
  have hd : ∀ t i, ∃ d, Dst (pos t) i d ∧ NonRigidMove δ (pos t i) d (pos (t + 1) i) := by
    intro t i
    obtain ⟨S, hS, hm⟩ := hs t i
    exact ⟨_, view_dst (fr i) hS, hm⟩
  obtain ⟨T, hT⟩ := eventually_rigid hδ (pos := pos) fun t i => by
    obtain ⟨d, h1, h2⟩ := hd t i
    exact ⟨d, dst_cert h1, h2⟩
  have hr : RigidRun (fun t => pos (T + t)) := fun t i => by
    obtain ⟨d, h1, h2⟩ := hd (T + t) i
    have := hT (T + t) (Nat.le_add_right _ _) i d (dst_cert h1) h2
    change Dst (pos (T + t)) i (pos (T + t + 1) i)
    rwa [this]
  obtain ⟨U, hU⟩ := hR _ hr
  refine ⟨T + U, hU, fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left ht)
  exact gathered_stays hr hU s (by omega)

/-! ## The destination by the shape of the triangle -/

local notation "mid" => MobilityMatters.Plane.midpoint

theorem mid_comm (a b : P) : mid a b = mid b a := MobilityMatters.Plane.midpoint_comm a b

/-- The destination for two longest sides, apex `a`. -/
def tall (a b c : P) : P := (9 / 10 : ℝ) • a + (1 / 20 : ℝ) • b + (1 / 20 : ℝ) • c

/-- The destination of the base robot `o` of a `30°-30°-120°` triangle with base `o a`, apex `b`. -/
def near (o a b : P) : P := (7 / 10 : ℝ) • o + (3 / 20 : ℝ) • a + (3 / 20 : ℝ) • b

theorem goal_of_wt {o a b : P} {β γ : ℝ} (h : wt (sq o a) (sq o b) (sq a b) = (β, γ)) :
    goal o a b = (1 - β - γ) • o + β • a + γ • b := by
  unfold goal; rw [h]

/-- `a b` is the unique longest side. -/
theorem goal_far {o a b : P} (h1 : sq o a < sq a b) (h2 : sq o b < sq a b) :
    goal o a b = mid a b := by
  rw [goal_of_wt (β := 1 / 2) (γ := 1 / 2) (by unfold wt; exact ite_eq_left ⟨h1, h2⟩)]
  unfold MobilityMatters.Plane.midpoint; module

theorem wt_own {X Y Z : ℝ} (h1 : Y < X) (h2 : Z < X) :
    wt X Y Z = if Y = Z ∧ X = 3 * Y then (3 / 20, 3 / 20) else (1 / 2, 0) := by
  unfold wt
  rw [ite_eq_right (fun h => h.1.asymm h2), ite_eq_left ⟨h1, h2⟩]

/-- `o a` is the unique longest side, and the triangle is not `30°-30°-120°`. -/
theorem goal_own {o a b : P} (h1 : sq o b < sq o a) (h2 : sq a b < sq o a)
    (h3 : ¬(sq o b = sq a b ∧ sq o a = 3 * sq o b)) : goal o a b = mid o a := by
  rw [goal_of_wt (β := 1 / 2) (γ := 0) (by rw [wt_own h1 h2, ite_eq_right h3])]
  unfold MobilityMatters.Plane.midpoint; module

theorem goal_near {o a b : P} (h1 : sq o b < sq o a) (h2 : sq a b < sq o a)
    (h3 : sq o b = sq a b ∧ sq o a = 3 * sq o b) : goal o a b = near o a b := by
  rw [goal_of_wt (β := 3 / 20) (γ := 3 / 20) (by rw [wt_own h1 h2, ite_eq_left h3])]
  unfold near; module

/-- Two longest sides `a o`, `a b`, seen from a base vertex. -/
theorem goal_tall_base {o a b : P} (h1 : sq o a = sq a b) (h2 : sq o b < sq o a) :
    goal o a b = tall a o b := by
  rw [goal_of_wt (β := 9 / 10) (γ := 1 / 20) (by
    unfold wt
    rw [ite_eq_right (fun h => h.1.ne h1), ite_eq_right (fun h => h.2.ne h1.symm),
      ite_eq_right (fun h => h.1.asymm h2), ite_eq_left h2])]
  unfold tall; module

/-- Two longest sides `o a`, `o b`, seen from the apex. -/
theorem goal_tall_apex {o a b : P} (h1 : sq o a = sq o b) (h2 : sq a b < sq o a) :
    goal o a b = tall o a b := by
  rw [goal_of_wt (β := 1 / 20) (γ := 1 / 20) (by
    unfold wt
    rw [ite_eq_right (fun h => h.1.asymm h2), ite_eq_right (fun h => h.1.ne h1.symm),
      ite_eq_right (fun h => h.1.ne h1), ite_eq_right (fun h => h.ne h1.symm),
      ite_eq_right (fun h => h.ne h1), ite_eq_left h2])]
  unfold tall; module

theorem goal_equi {o a b : P} (h1 : sq o a = sq o b) (h2 : sq a b = sq o a) :
    goal o a b = (1 / 3 : ℝ) • (o + a + b) := by
  rw [goal_of_wt (β := 1 / 3) (γ := 1 / 3) (by
    unfold wt
    rw [ite_eq_right (fun h => h.1.ne h2.symm), ite_eq_right (fun h => h.1.ne h1.symm),
      ite_eq_right (fun h => h.1.ne h1), ite_eq_right (fun h => h.ne h1.symm),
      ite_eq_right (fun h => h.ne h1), ite_eq_right (fun h => h.ne h2)])]
  module

theorem tall_comm (a b c : P) : tall a b c = tall a c b := by unfold tall; module

/-! ## At most three points -/

/-- `a b c` is a `30°-30°-120°` triangle with apex `c`. -/
def Thin (a b c : P) : Prop := sq a c = sq b c ∧ sq a b = 3 * sq a c

theorem Thin.symm {a b c : P} (h : Thin a b c) : Thin b a c :=
  ⟨h.1.symm, by rw [sq_comm' b a, h.2, h.1]⟩

/-- The three destinations in a triangle `a b c`: one point, or the three points of a
`30°-30°-120°` triangle `u v w`. -/
def Tri (a b c : P) : Prop :=
  (goal a b c = goal b a c ∧ goal a b c = goal c a b) ∨
    ∃ u v w, Thin u v w ∧ ∀ g, (g = goal a b c ∨ g = goal b a c ∨ g = goal c a b) →
      g = mid u v ∨ g = near u v w ∨ g = near v u w

theorem Tri.swap {a b c : P} (h : Tri a b c) : Tri b a c := by
  rcases h with ⟨h1, h2⟩ | ⟨u, v, w, ht, h⟩
  · exact .inl ⟨h1.symm, by rw [goal_swap c a b, ← h1, h2]⟩
  · exact .inr ⟨u, v, w, ht, fun g hg => h g (by rw [goal_swap c a b] at hg; tauto)⟩

theorem Tri.rot {a b c : P} (h : Tri a b c) : Tri a c b := by
  rcases h with ⟨h1, h2⟩ | ⟨u, v, w, ht, h⟩
  · exact .inl ⟨by rw [goal_swap a b c, h2],
      by rw [goal_swap a b c, h1]⟩
  · exact .inr ⟨u, v, w, ht, fun g hg => h g (by rw [goal_swap a b c] at hg; tauto)⟩

theorem tri_long {a b c : P} (h1 : sq a c < sq a b) (h2 : sq b c < sq a b) : Tri a b c := by
  have e3 : goal c a b = mid a b :=
    goal_far (by rwa [sq_comm' c a]) (by rwa [sq_comm' c b])
  by_cases h : sq a c = sq b c ∧ sq a b = 3 * sq a c
  · refine .inr ⟨a, b, c, h, ?_⟩
    have e1 : goal a b c = near a b c := goal_near h1 h2 h
    have e2 : goal b a c = near b a c := goal_near (by rwa [sq_comm' b a])
      (by rwa [sq_comm' b a]) ⟨h.1.symm, by rw [sq_comm' b a, h.2, h.1]⟩
    rintro g (rfl | rfl | rfl)
    · exact .inr (.inl e1)
    · exact .inr (.inr e2)
    · exact .inl e3
  · have e1 : goal a b c = mid a b := goal_own h1 h2 h
    have e2 : goal b a c = mid b a := goal_own (by rwa [sq_comm' b a])
      (by rwa [sq_comm' b a]) fun h' => h ⟨h'.1.symm, by rw [sq_comm' a b, h'.2, h'.1]⟩
    exact .inl ⟨by rw [e1, e2, mid_comm], by rw [e1, e3]⟩

theorem tri_apex {a b c : P} (h1 : sq a b = sq a c) (h2 : sq b c < sq a b) : Tri a b c := by
  have e1 : goal a b c = tall a b c := goal_tall_apex h1 h2
  have e2 : goal b a c = tall a b c :=
    goal_tall_base (by rw [sq_comm' b a, h1]) (by rwa [sq_comm' b a])
  have e3 : goal c a b = tall a c b :=
    goal_tall_base (by rw [sq_comm' c a, h1]) (by rwa [sq_comm' c a, sq_comm' c b, ← h1])
  exact .inl ⟨by rw [e1, e2], by rw [e1, e3, tall_comm]⟩

theorem tri_all (a b c : P) : Tri a b c := by
  rcases lt_trichotomy (sq a b) (sq a c) with h | h | h
  · rcases lt_trichotomy (sq b c) (sq a c) with h' | h' | h'
    · exact (tri_long h (by rwa [sq_comm' c b])).rot
    · exact (tri_apex (a := c) (b := a) (c := b) (by rw [sq_comm' c a, sq_comm' c b, h'])
        (by rwa [sq_comm' c a])).swap.rot
    · exact (tri_long (a := b) (b := c) (c := a) (by rw [sq_comm' b a]; exact h.trans h')
        (by rwa [sq_comm' c a])).rot.swap
  · rcases lt_trichotomy (sq b c) (sq a b) with h' | h' | h'
    · exact tri_apex h h'
    · have e1 : goal a b c = (1 / 3 : ℝ) • (a + b + c) := goal_equi h h'
      have e2 : goal b a c = (1 / 3 : ℝ) • (b + a + c) :=
        goal_equi (by rw [sq_comm' b a, h']) (by rw [sq_comm' b a, h])
      have e3 : goal c a b = (1 / 3 : ℝ) • (c + a + b) :=
        goal_equi (by rw [sq_comm' c a, sq_comm' c b, h', h]) (by rw [sq_comm' c a, h])
      exact .inl ⟨by rw [e1, e2]; module, by rw [e1, e3]; module⟩
    · exact (tri_long (a := b) (b := c) (c := a) (by rwa [sq_comm' b a])
        (by rw [sq_comm' c a, ← h]; exact h')).rot.swap
  · rcases lt_trichotomy (sq b c) (sq a b) with h' | h' | h'
    · exact tri_long h h'
    · exact (tri_apex (a := b) (b := a) (c := c) (by rw [sq_comm' b a, h'])
        (by rwa [sq_comm' b a])).swap
    · exact (tri_long (a := b) (b := c) (c := a) (by rwa [sq_comm' b a])
        (by rw [sq_comm' c a]; exact h.trans h')).rot.swap

/-- All robots on two points: the next configuration is gathered. -/
theorem two_points {c c' : Fin 4 → P} (h : ∀ i, Dst c i (c' i)) {A B : P}
    (hc : ∀ k, c k = A ∨ c k = B) (i j : Fin 4) : c' i = c' j := by
  have key : ∀ i, c' i = mid A B ∨ ∀ k, c k = c' i := by
    intro i
    cases h i with
    | one h e => exact .inr fun k => by rw [e, h k]
    | two k hk _ e =>
      left; rw [e]
      rcases hc i with h1 | h1 <;> rcases hc k with h2 | h2
      · exact absurd (h2.trans h1.symm) hk
      · rw [h1, h2]
      · rw [h1, h2]; exact mid_comm _ _
      · exact absurd (h2.trans h1.symm) hk
    | three k l hk hl hkl _ =>
      exfalso
      rcases hc i with h1 | h1 <;> rcases hc k with h2 | h2 <;> rcases hc l with h3 | h3 <;>
        simp_all
  have all : ∀ i, (∀ k, c k = c' i) → ∀ j, c' j = c' i := by
    intro i hi j
    cases h j with
    | one _ e => rw [e, hi j]
    | two k hk _ _ => exact absurd ((hi k).trans (hi j).symm) hk
    | three k _ hk _ _ _ => exact absurd ((hi k).trans (hi j).symm) hk
  rcases key i with h1 | h1
  · rcases key j with h2 | h2
    · rw [h1, h2]
    · exact all j h2 i
  · exact (all i h1 j).symm

/-- On three points either the next configuration is gathered or every robot sees both others. -/
theorem three_points {c c' : Fin 4 → P} (h : ∀ i, Dst c i (c' i)) {A B C : P}
    (hc : ∀ k, c k = A ∨ c k = B ∨ c k = C) :
    (∀ i j, c' i = c' j) ∨
      (A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ ∀ i, c' i = goal A B C ∨ c' i = goal B A C ∨ c' i = goal C A B) := by
  by_cases hn : ∃ U V, ∀ k, c k = U ∨ c k = V
  · obtain ⟨U, V, hUV⟩ := hn
    exact .inl (two_points h hUV)
  · right
    have hAB : A ≠ B := fun e => hn ⟨A, C, fun k => by have := hc k; rw [← e] at this; tauto⟩
    have hAC : A ≠ C := fun e => hn ⟨A, B, fun k => by have := hc k; rw [← e] at this; tauto⟩
    have hBC : B ≠ C := fun e => hn ⟨A, B, fun k => by have := hc k; rw [← e] at this; tauto⟩
    refine ⟨hAB, hAC, hBC, fun i => ?_⟩
    cases h i with
    | one h' _ => exact absurd ⟨c i, c i, fun k => .inl (h' k)⟩ hn
    | two j _ h' _ => exact absurd ⟨c i, c j, h'⟩ hn
    | three j k hj hk hjk e =>
      rw [e]
      rcases hc i with h1 | h1 | h1 <;> rcases hc j with h2 | h2 | h2 <;>
        rcases hc k with h3 | h3 | h3 <;>
        first
        | exact absurd (h2.trans h1.symm) hj
        | exact absurd (h3.trans h1.symm) hk
        | exact absurd (h2.trans h3.symm) hjk
        | skip
      all_goals
        rw [h1, h2, h3]
        first
        | exact .inl rfl
        | exact .inr (.inl rfl)
        | exact .inr (.inr rfl)
        | exact .inl (goal_swap _ _ _)
        | exact .inr (.inl (goal_swap _ _ _))
        | exact .inr (.inr (goal_swap _ _ _))

theorem near_apply (u v w : P) (x : Fin 2) :
    near u v w x = 7 / 10 * u x + 3 / 20 * v x + 3 / 20 * w x := by
  simp [near]

theorem mid_apply (u v : P) (x : Fin 2) : (mid u v) x = (u x + v x) / 2 := by
  simp [MobilityMatters.Plane.midpoint]; ring

/-- The three points `near u v w`, `mid u v`, `near v u w`: everybody goes to the same point. -/
theorem line_goals {u v w : P} (huv : u ≠ v) (ht : Thin u v w) :
    ∃ g, goal (mid u v) (near u v w) (near v u w) = g ∧
    goal (near u v w) (mid u v) (near v u w) = g ∧
    goal (near v u w) (mid u v) (near u v w) = g := by
  have hp : 0 < sq u v := by rw [sq_eq]; exact pow_pos (dist_pos.2 huv) 2
  obtain ⟨t1, t2⟩ := ht
  have e1 : sq (mid u v) (near u v w) = 93 / 400 * sq u w := by
    have : sq (mid u v) (near u v w) = 7 / 100 * sq u v - 3 / 100 * sq u w + 21 / 400 * sq v w := by
      simp only [sq, near_apply, mid_apply]; ring
    rw [this, ← t1, t2]; ring
  have e2 : sq (mid u v) (near v u w) = 93 / 400 * sq u w := by
    have : sq (mid u v) (near v u w) = 7 / 100 * sq u v + 21 / 400 * sq u w - 3 / 100 * sq v w := by
      simp only [sq, near_apply, mid_apply]; ring
    rw [this, ← t1, t2]; ring
  have e3 : sq (near u v w) (near v u w) = 363 / 400 * sq u w := by
    have : sq (near u v w) (near v u w) = 121 / 400 * sq u v := by
      simp only [sq, near_apply]; ring
    rw [this, t2]; ring
  have hs : 0 < sq u w := by linarith
  refine ⟨mid (near u v w) (near v u w), ?_, ?_, ?_⟩
  · rw [goal_far (by rw [e1, e3]; linarith) (by rw [e2, e3]; linarith)]
  · rw [goal_swap, goal_own (by rw [sq_comm' (near u v w) (mid u v), e1, e3]; linarith)
      (by rw [sq_comm' (near v u w) (mid u v), e2, e3]; linarith)
      (by rw [sq_comm' (near u v w) (mid u v), e1, e3]; rintro ⟨-, h⟩; linarith)]
  · rw [goal_swap, goal_own
      (by rw [sq_comm' (near v u w) (mid u v), e2, sq_comm' (near v u w), e3]; linarith)
      (by rw [sq_comm' (near u v w) (mid u v), e1, sq_comm' (near v u w), e3]; linarith)
      (by rw [sq_comm' (near v u w) (mid u v), e2, sq_comm' (near v u w), e3]
          rintro ⟨-, h⟩; linarith), mid_comm]

/-- **At most three points**: a rigid run that is on three points gathers in two more rounds. -/
theorem three_gather {pos : ℕ → Fin 4 → P} (h : RigidRun pos) {t : ℕ} {A B C : P}
    (hc : ∀ k, pos t k = A ∨ pos t k = B ∨ pos t k = C) : ∃ T, ∀ i j, pos T i = pos T j := by
  rcases three_points (h t) hc with h1 | ⟨-, -, -, h1⟩
  · exact ⟨t + 1, h1⟩
  · rcases tri_all A B C with ⟨e1, e2⟩ | ⟨u, v, w, ht, huv⟩
    · refine ⟨t + 1, fun i j => ?_⟩
      have : ∀ i, pos (t + 1) i = goal A B C := fun i => by
        rcases h1 i with h' | h' | h' <;> rw [h']
        · exact e1.symm
        · exact e2.symm
      rw [this i, this j]
    · have h2 : ∀ k, pos (t + 1) k = mid u v ∨ pos (t + 1) k = near u v w ∨
          pos (t + 1) k = near v u w := fun k => huv _ (h1 k)
      rcases three_points (h (t + 1)) h2 with h3 | ⟨n1, -, -, h3⟩
      · exact ⟨t + 2, h3⟩
      · have hne : u ≠ v := by
          rintro rfl
          have h0 : sq u w = 0 := by have := ht.2; rw [sq_self] at this; linarith
          have hw : u = w := by
            rw [sq_eq] at h0; exact dist_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h0)
          apply n1; rw [← hw]; unfold near MobilityMatters.Plane.midpoint; module
        obtain ⟨g, g1, g2, g3⟩ := line_goals hne ht
        refine ⟨t + 2, fun i j => ?_⟩
        have : ∀ i, pos (t + 2) i = g := fun i => by
          rcases h3 i with h' | h' | h' <;> rw [h'] <;> assumption
        rw [this i, this j]

/-- It is enough to exclude rigid runs that keep four distinct points for ever. -/
theorem gathers_of_injective
    (hI : ∀ pos, RigidRun pos → ¬ ∀ t, Function.Injective (pos t)) (pos : ℕ → Fin 4 → P)
    (h : RigidRun pos) : ∃ T, ∀ i j, pos T i = pos T j := by
  obtain ⟨t, ht⟩ := not_forall.1 (hI pos h)
  simp only [Function.Injective, not_forall] at ht
  obtain ⟨a, b, e, hab⟩ := ht
  obtain ⟨p, q, hpq⟩ : ∃ p q : Fin 4, ∀ k, k = a ∨ k = b ∨ k = p ∨ k = q := by
    clear e; revert a b; decide
  refine three_gather h (t := t) (A := pos t a) (B := pos t p) (C := pos t q) fun k => ?_
  rcases hpq k with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inl e.symm
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-! ## Four distinct points -/

/-- With four distinct points every robot omits exactly one robot `o i`. -/
theorem exists_omit {c c' : Fin 4 → P} (hc : Function.Injective c) (h : ∀ i, Dst c i (c' i)) :
    ∃ o : Fin 4 → Fin 4, (∀ i, o i ≠ i) ∧ ∀ i a b, a ≠ i → b ≠ i → a ≠ b → a ≠ o i → b ≠ o i →
      c' i = goal (c i) (c a) (c b) := by
  have key : ∀ i, ∃ o, o ≠ i ∧ ∀ a b, a ≠ i → b ≠ i → a ≠ b → a ≠ o → b ≠ o →
      c' i = goal (c i) (c a) (c b) := by
    intro i
    cases h i with
    | one h' _ =>
      obtain ⟨j, hj⟩ : ∃ j, j ≠ i := ⟨i + 1, by simp⟩
      exact absurd (hc (h' j)) hj
    | two j _ h' _ =>
      obtain ⟨k, h1, h2⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
        clear * -; revert i j; decide
      rcases h' k with e | e
      · exact absurd (hc e) h1
      · exact absurd (hc e) h2
    | three j k hj hk hjk e =>
      have hj' : j ≠ i := fun e => hj (by rw [e])
      have hk' : k ≠ i := fun e => hk (by rw [e])
      have hjk' : j ≠ k := fun e => hjk (by rw [e])
      obtain ⟨o, ho, hab⟩ : ∃ o : Fin 4, o ≠ i ∧ ∀ a b, a ≠ i → b ≠ i → a ≠ b → a ≠ o → b ≠ o →
          (a = j ∧ b = k) ∨ (a = k ∧ b = j) := by
        clear * - hj' hk' hjk'; revert i j k; decide
      refine ⟨o, ho, fun a b h1 h2 h3 h4 h5 => ?_⟩
      rcases hab a b h1 h2 h3 h4 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e
      · rw [e]; exact goal_swap _ _ _
  choose o h1 h2 using key
  exact ⟨o, h1, h2⟩

end

end MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid
