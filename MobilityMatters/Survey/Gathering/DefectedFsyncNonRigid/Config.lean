module

public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.Sound

@[expose] public section

/-!
# Soundness of the certificate checker (hub task 6082): configurations and destinations
-/

namespace MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

open MobilityMatters.Plane (P)

local notation "mid" => MobilityMatters.Plane.midpoint

/-! ## The six squared distances -/

def Dc (c : Fin 4 → P) : ℕ → ℝ
  | 0 => sq (c 0) (c 1)
  | 1 => sq (c 0) (c 2)
  | 2 => sq (c 0) (c 3)
  | 3 => sq (c 1) (c 2)
  | 4 => sq (c 1) (c 3)
  | 5 => sq (c 2) (c 3)
  | _ => 0

theorem Dc_nonneg (c : Fin 4 → P) (i : ℕ) : 0 ≤ Dc c i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact sq_nonneg' _ _
  | _ + 6 => exact le_rfl

theorem cuts_sat (c : Fin 4 → P) : Sat cuts (Dc c) := by
  have h := Dc_nonneg c
  have h3 : 0 ≤ Dc c 0 + Dc c 1 - Dc c 2 - Dc c 3 + Dc c 4 + Dc c 5 := by
    simp only [Dc, sq]
    nlinarith [sq_nonneg (c 0 0 - c 1 0 - c 2 0 + c 3 0), sq_nonneg (c 0 1 - c 1 1 - c 2 1 + c 3 1)]
  have h5 : 0 ≤ Dc c 0 - Dc c 1 + Dc c 2 + Dc c 3 - Dc c 4 + Dc c 5 := by
    simp only [Dc, sq]
    nlinarith [sq_nonneg (c 0 0 - c 1 0 + c 2 0 - c 3 0), sq_nonneg (c 0 1 - c 1 1 + c 2 1 - c 3 1)]
  have h8 : 0 ≤ -Dc c 0 + Dc c 1 + Dc c 2 + Dc c 3 + Dc c 4 - Dc c 5 := by
    simp only [Dc, sq]
    nlinarith [sq_nonneg (c 0 0 + c 1 0 - c 2 0 - c 3 0), sq_nonneg (c 0 1 + c 1 1 - c 2 1 - c 3 1)]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3' := h 3
  have h4 := h 4
  have h5' := h 5
  intro k hk
  simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨_, rep_pk _ (by decide), ?_⟩ <;> change (0 : ℝ) ≤ _ <;> push_cast <;> linarith

/-! ## Destinations as codes -/

/-- The point with the weights of a code. -/
noncomputable def pt (c : Fin 4 → P) (k : ℕ) : P := ∑ j : Fin 4, ((dig k j : ℝ) / 120) • c j

/-- The weights of a code have the sum `120`. -/
def okc (k : ℕ) : Prop := dig k 0 + dig k 1 + dig k 2 + dig k 3 = 120

theorem pt_apply (c : Fin 4 → P) (k : ℕ) (x : Fin 2) :
    pt c k x = (dig k 0 * c 0 x + dig k 1 * c 1 x + dig k 2 * c 2 x + dig k 3 * c 3 x) / 120 := by
  simp only [pt, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  ring

theorem sq_pt (c : Fin 4 → P) {a b : ℕ} (ha : okc a) (hb : okc b) :
    sq (pt c a) (pt c b) * 14400 =
      ((dig a 0 * dig b 1 + dig b 0 * dig a 1 : ℝ) - (dig a 0 * dig a 1 + dig b 0 * dig b 1))
        * Dc c 0 +
      ((dig a 0 * dig b 2 + dig b 0 * dig a 2 : ℝ) - (dig a 0 * dig a 2 + dig b 0 * dig b 2))
        * Dc c 1 +
      ((dig a 0 * dig b 3 + dig b 0 * dig a 3 : ℝ) - (dig a 0 * dig a 3 + dig b 0 * dig b 3))
        * Dc c 2 +
      ((dig a 1 * dig b 2 + dig b 1 * dig a 2 : ℝ) - (dig a 1 * dig a 2 + dig b 1 * dig b 2))
        * Dc c 3 +
      ((dig a 1 * dig b 3 + dig b 1 * dig a 3 : ℝ) - (dig a 1 * dig a 3 + dig b 1 * dig b 3))
        * Dc c 4 +
      ((dig a 2 * dig b 3 + dig b 2 * dig a 3 : ℝ) - (dig a 2 * dig a 3 + dig b 2 * dig b 3))
        * Dc c 5 := by
  have ha' : (dig a 0 + dig a 1 + dig a 2 + dig a 3 : ℝ) = 120 := by exact_mod_cast ha
  have hb' : (dig b 0 + dig b 1 + dig b 2 + dig b 3 : ℝ) = 120 := by exact_mod_cast hb
  simp only [sq, pt_apply, Dc]
  generalize (dig a 0 : ℝ) = a0 at *
  generalize (dig a 1 : ℝ) = a1 at *
  generalize (dig a 2 : ℝ) = a2 at *
  generalize (dig a 3 : ℝ) = a3 at *
  generalize (dig b 0 : ℝ) = b0 at *
  generalize (dig b 1 : ℝ) = b1 at *
  generalize (dig b 2 : ℝ) = b2 at *
  generalize (dig b 3 : ℝ) = b3 at *
  obtain rfl : a3 = 120 - a0 - a1 - a2 := by linarith
  obtain rfl : b3 = 120 - b0 - b1 - b2 := by linarith
  ring

/-- The forms `F` are `κ` times the squared distances of `c`. -/
def RealF (F : Fm) (x : ℕ → ℝ) (c : Fin 4 → P) (κ : ℝ) : Prop := ∀ i, Rep (fg F i) x (κ * Dc c i)

theorem F0_real (c : Fin 4 → P) : RealF F0 (Dc c) c 1 := by
  intro i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [F0, fg, List.getD_cons_zero, List.getD_cons_succ]
    convert rep_pk (Dc c) ?h using 1
    case h => decide
    push_cast; ring
  | n + 6 =>
    have : fg F0 (n + 6) = (0, 0) := by simp [F0, fg]
    rw [this]
    convert rep_zero (Dc c) using 1
    simp [Dc]

theorem dform_rep {F : Fm} {x : ℕ → ℝ} {c : Fin 4 → P} {κ : ℝ} (h : RealF F x c κ) {a b : ℕ}
    (ha : okc a) (hb : okc b) : Rep (dform F a b) x (κ * 14400 * sq (pt c a) (pt c b)) := by
  have key := rep_vma (dig a 0 * dig b 1 + dig b 0 * dig a 1) (dig a 0 * dig a 1 + dig b 0 * dig b 1)
    (h 0) (rep_vma (dig a 0 * dig b 2 + dig b 0 * dig a 2) (dig a 0 * dig a 2 + dig b 0 * dig b 2)
    (h 1) (rep_vma (dig a 0 * dig b 3 + dig b 0 * dig a 3) (dig a 0 * dig a 3 + dig b 0 * dig b 3)
    (h 2) (rep_vma (dig a 1 * dig b 2 + dig b 1 * dig a 2) (dig a 1 * dig a 2 + dig b 1 * dig b 2)
    (h 3) (rep_vma (dig a 1 * dig b 3 + dig b 1 * dig a 3) (dig a 1 * dig a 3 + dig b 1 * dig b 3)
    (h 4) (rep_vma (dig a 2 * dig b 3 + dig b 2 * dig a 3) (dig a 2 * dig a 3 + dig b 2 * dig b 3)
    (h 5) (rep_zero x))))))
  unfold dform
  convert key using 1
  rw [mul_assoc, mul_comm (14400 : ℝ), sq_pt c ha hb]
  push_cast
  ring

/-- The configuration of a set of destinations. -/
noncomputable def cfg (c : Fin 4 → P) (k : Key) : Fin 4 → P := fun i => pt c (k.getD i 0)

def okKey (k : Key) : Prop := ∀ i : Fin 4, okc (k.getD i 0)

theorem nextF_real {F : Fm} {x : ℕ → ℝ} {c : Fin 4 → P} {κ : ℝ} (h : RealF F x c κ) {k : Key}
    (hk : okKey k) : RealF (nextF F k) x (cfg c k) (κ * 14400) := by
  intro i
  match i with
  | 0 => exact dform_rep h (hk 0) (hk 1)
  | 1 => exact dform_rep h (hk 0) (hk 2)
  | 2 => exact dform_rep h (hk 0) (hk 3)
  | 3 => exact dform_rep h (hk 1) (hk 2)
  | 4 => exact dform_rep h (hk 1) (hk 3)
  | 5 => exact dform_rep h (hk 2) (hk 3)
  | n + 6 =>
    have : fg (nextF F k) (n + 6) = (0, 0) := by simp [nextF, fg]
    rw [this]
    convert rep_zero x using 1
    simp [Dc]

/-! ## Types of triangles -/

/-- The seven shapes of a triangle with the squared sides `p = xy`, `q = xz`, `r = yz`, and the
three `30°-30°-120°` triangles. -/
def TyR (p q r : ℝ) : ℕ → Prop
  | 0 => q < p ∧ r < p
  | 1 => p < q ∧ r < q
  | 2 => p < r ∧ q < r
  | 3 => p = q ∧ r < p
  | 4 => p = r ∧ q < p
  | 5 => q = r ∧ p < q
  | 6 => p = q ∧ p = r
  | 7 => q = r ∧ p = 3 * q
  | 8 => p = r ∧ q = 3 * p
  | 9 => p = q ∧ r = 3 * p
  | _ => False

def HasTy (c : Fin 4 → P) (t ty : ℕ) : Prop :=
  TyR (Dc c (ed t).1) (Dc c (ed t).2.1) (Dc c (ed t).2.2) ty

/-- The triangle `t` has the type `ty`, and it is not `30°-30°-120°` if `ty < 7`. -/
def TyOK (c : Fin 4 → P) (t ty : ℕ) : Prop := HasTy c t ty ∧ (ty < 3 → ¬ HasTy c t (ty + 7))

/-- The weights of the destination of the robot number `m` of a triangle. -/
def w3 : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (60, 60, 0) | 1, _ => (60, 0, 60) | 2, _ => (0, 60, 60)
  | 3, _ => (108, 6, 6) | 4, _ => (6, 108, 6) | 5, _ => (6, 6, 108) | 6, _ => (40, 40, 40)
  | 7, 0 => (84, 18, 18) | 7, 1 => (18, 84, 18) | 7, _ => (60, 60, 0)
  | 8, 0 => (84, 18, 18) | 8, 2 => (18, 18, 84) | 8, _ => (60, 0, 60)
  | _, 1 => (18, 84, 18) | _, 2 => (18, 18, 84) | _, _ => (0, 60, 60)

noncomputable def comb3 (x y z : P) (w : ℕ × ℕ × ℕ) : P :=
  ((w.1 : ℝ) / 120) • x + ((w.2.1 : ℝ) / 120) • y + ((w.2.2 : ℝ) / 120) • z

theorem comb3_apply (x y z : P) (w : ℕ × ℕ × ℕ) (k : Fin 2) :
    comb3 x y z w k = (w.1 * x k + w.2.1 * y k + w.2.2 * z k) / 120 := by
  simp only [comb3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem tall_apply (u v w : P) (x : Fin 2) :
    tall u v w x = 9 / 10 * u x + 1 / 20 * v x + 1 / 20 * w x := by
  simp [tall]

theorem third_apply (u v w : P) (x : Fin 2) :
    ((1 / 3 : ℝ) • (u + v + w)) x = (u x + v x + w x) / 3 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem tgt3 {x y z : P} (hq : 0 < sq x z) (hp : 0 < sq x y) {ty : ℕ}
    (h : TyR (sq x y) (sq x z) (sq y z) ty)
    (hn : ty < 3 → ¬ TyR (sq x y) (sq x z) (sq y z) (ty + 7)) :
    goal x y z = comb3 x y z (w3 ty 0) ∧ goal y x z = comb3 x y z (w3 ty 1) ∧
      goal z x y = comb3 x y z (w3 ty 2) := by
  have e1 := sq_comm' y x
  have e2 := sq_comm' z x
  have e3 := sq_comm' z y
  match ty with
  | 0 =>
    obtain ⟨h1, h2⟩ := h
    have hn' : ¬ (sq x z = sq y z ∧ sq x y = 3 * sq x z) := hn (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_own h1 h2 hn']
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
    · rw [goal_own (by rwa [e1]) (by rwa [e1]) (fun h => hn' ⟨h.1.symm, by linarith [h.1, h.2]⟩)]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
    · rw [goal_far (by rwa [e2]) (by rwa [e3])]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
  | 1 =>
    obtain ⟨h1, h2⟩ := h
    have hn' : ¬ (sq x y = sq y z ∧ sq x z = 3 * sq x y) := hn (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_swap, goal_own h1 (by rwa [e3]) (by rwa [e3])]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
    · rw [goal_far (by rwa [e1]) h2]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
    · rw [goal_own (by rwa [e2, e3]) (by rwa [e2])
        (fun h => hn' ⟨by linarith [h.1], by linarith [h.1, h.2]⟩)]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
  | 2 =>
    obtain ⟨h1, h2⟩ := h
    have hn' : ¬ (sq x y = sq x z ∧ sq y z = 3 * sq x y) := hn (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_far h1 h2]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
    · rw [goal_swap, goal_own (by rwa [e1]) (by rwa [e2]) (by rwa [e1, e2])]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
    · rw [goal_swap, goal_own (by rwa [e2, e3]) (by rwa [e1, e3])
        (fun h => hn' ⟨by linarith [h.1], by linarith [h.1, h.2]⟩)]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
  | 3 =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_tall_apex h1 h2]
      ext k; rw [comb3_apply, tall_apply]; simp only [w3]; push_cast; ring
    · rw [goal_tall_base (by rw [e1, h1]) (by rwa [e1])]
      ext k; rw [comb3_apply, tall_apply]; simp only [w3]; push_cast; ring
    · rw [goal_tall_base (by rw [e2, h1]) (by rwa [e2, e3, ← h1])]
      ext k; rw [comb3_apply, tall_apply]; simp only [w3]; push_cast; ring
  | 4 =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_tall_base h1 h2]
      ext k; rw [comb3_apply, tall_apply]; simp only [w3]; push_cast; ring
    · rw [goal_tall_apex (by rw [e1, h1]) (by rwa [e1])]
      ext k; rw [comb3_apply, tall_apply]; simp only [w3]; push_cast; ring
    · rw [goal_swap, goal_tall_base (by rw [e3, e1, h1]) (by rwa [e2, e3, ← h1])]
      ext k; rw [comb3_apply, tall_apply]; simp only [w3]; push_cast; ring
  | 5 =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_swap, goal_tall_base (by rw [e3, h1]) h2]
      ext k; rw [comb3_apply, tall_apply]; simp only [w3]; push_cast; ring
    · rw [goal_swap, goal_tall_base (by rw [e2, h1]) (by rwa [e1, ← h1])]
      ext k; rw [comb3_apply, tall_apply]; simp only [w3]; push_cast; ring
    · rw [goal_tall_apex (by rw [e2, e3, h1]) (by rwa [e2])]
      ext k; rw [comb3_apply, tall_apply]; simp only [w3]; push_cast; ring
  | 6 =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_equi h1 h2.symm]
      ext k; rw [comb3_apply, third_apply]; simp only [w3]; push_cast; ring
    · rw [goal_equi (by rw [e1, h2]) (by rw [e1, h1])]
      ext k; rw [comb3_apply, third_apply]; simp only [w3]; push_cast; ring
    · rw [goal_equi (by rw [e2, e3, ← h1, h2]) (by rw [e2, h1])]
      ext k; rw [comb3_apply, third_apply]; simp only [w3]; push_cast; ring
  | 7 =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_near (by linarith) (by linarith) ⟨h1, h2⟩]
      ext k; rw [comb3_apply, near_apply]; simp only [w3]; push_cast; ring
    · rw [goal_near (by linarith) (by linarith) ⟨h1.symm, by linarith⟩]
      ext k; rw [comb3_apply, near_apply]; simp only [w3]; push_cast; ring
    · rw [goal_far (by linarith) (by linarith)]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
  | 8 =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_swap, goal_near (by linarith) (by linarith) ⟨by linarith, by linarith⟩]
      ext k; rw [comb3_apply, near_apply]; simp only [w3]; push_cast; ring
    · rw [goal_far (by linarith) (by linarith)]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
    · rw [goal_near (by linarith) (by linarith) ⟨by linarith, by linarith⟩]
      ext k; rw [comb3_apply, near_apply]; simp only [w3]; push_cast; ring
  | 9 =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [goal_far (by linarith) (by linarith)]
      ext k; rw [comb3_apply, mid_apply]; simp only [w3]; push_cast; ring
    · rw [goal_swap, goal_near (by linarith) (by linarith) ⟨by linarith, by linarith⟩]
      ext k; rw [comb3_apply, near_apply]; simp only [w3]; push_cast; ring
    · rw [goal_swap, goal_near (by linarith) (by linarith) ⟨by linarith, by linarith⟩]
      ext k; rw [comb3_apply, near_apply]; simp only [w3]; push_cast; ring
  | _ + 10 => exact h.elim

/-- The number of robot `i` in triangle `t`. -/
def psn (t i : ℕ) : ℕ := if i < t then i else i - 1

def emb (t : ℕ) (w : ℕ × ℕ × ℕ) (k : ℕ) : ℕ :=
  if k = t then 0 else if psn t k = 0 then w.1 else if psn t k = 1 then w.2.1 else w.2.2

theorem dig_outc : ∀ t i : Fin 4, i ≠ t → ∀ ty < 10, ∀ k : Fin 4,
    dig (outc i t ty) k = emb t (w3 ty (psn t i)) k := by decide +kernel

theorem okc_outc : ∀ t i : Fin 4, ∀ ty < 10, okc (outc i t ty) := by
  unfold okc; decide +kernel

/-- **The destination of a robot in a triangle of a given type.** -/
theorem tgt {c : Fin 4 → P} (hc : Function.Injective c) {t i a b : Fin 4} (hi : i ≠ t)
    (ha : a ≠ i) (hb : b ≠ i) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) {ty : ℕ} (hty : ty < 10)
    (h : TyOK c t ty) : goal (c i) (c a) (c b) = pt c (outc i t ty) := by
  have hpos : ∀ u v : Fin 4, u ≠ v → 0 < sq (c u) (c v) := fun u v huv => by
    rw [sq_eq]; exact pow_pos (dist_pos.2 fun e => huv (hc e)) 2
  have hpt : pt c (outc i t ty) = ∑ j : Fin 4, ((emb t (w3 ty (psn t i)) j : ℝ) / 120) • c j := by
    unfold pt
    exact Finset.sum_congr rfl fun j _ => by rw [dig_outc t i hi ty hty j]
  rw [hpt]
  have key : ∀ x y z : Fin 4, x ≠ y → x ≠ z →
      TyR (sq (c x) (c y)) (sq (c x) (c z)) (sq (c y) (c z)) ty →
      (ty < 3 → ¬ TyR (sq (c x) (c y)) (sq (c x) (c z)) (sq (c y) (c z)) (ty + 7)) →
      _ := fun x y z hxy hxz h1 h2 => tgt3 (hpos x z hxz) (hpos x y hxy) h1 h2
  have hsw := goal_swap (c i) (c a) (c b)
  fin_cases t
  · obtain ⟨k1, k2, k3⟩ := key 1 2 3 (by decide) (by decide) h.1 h.2
    fin_cases i <;> simp at hi <;> fin_cases a <;> simp at ha hat <;> fin_cases b <;>
      simp at hb hbt hab <;> simp [Fin.sum_univ_four, emb, psn, comb3] at * <;>
      first | exact k1 | exact k2 | exact k3 | (rw [← hsw]; first | exact k1 | exact k2 | exact k3)
  · obtain ⟨k1, k2, k3⟩ := key 0 2 3 (by decide) (by decide) h.1 h.2
    fin_cases i <;> simp at hi <;> fin_cases a <;> simp at ha hat <;> fin_cases b <;>
      simp at hb hbt hab <;> simp [Fin.sum_univ_four, emb, psn, comb3] at * <;>
      first | exact k1 | exact k2 | exact k3 | (rw [← hsw]; first | exact k1 | exact k2 | exact k3)
  · obtain ⟨k1, k2, k3⟩ := key 0 1 3 (by decide) (by decide) h.1 h.2
    fin_cases i <;> simp at hi <;> fin_cases a <;> simp at ha hat <;> fin_cases b <;>
      simp at hb hbt hab <;> simp [Fin.sum_univ_four, emb, psn, comb3] at * <;>
      first | exact k1 | exact k2 | exact k3 | (rw [← hsw]; first | exact k1 | exact k2 | exact k3)
  · obtain ⟨k1, k2, k3⟩ := key 0 1 2 (by decide) (by decide) h.1 h.2
    fin_cases i <;> simp at hi <;> fin_cases a <;> simp at ha hat <;> fin_cases b <;>
      simp at hb hbt hab <;> simp [Fin.sum_univ_four, emb, psn, comb3] at * <;>
      first | exact k1 | exact k2 | exact k3 | (rw [← hsw]; first | exact k1 | exact k2 | exact k3)

end MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid
