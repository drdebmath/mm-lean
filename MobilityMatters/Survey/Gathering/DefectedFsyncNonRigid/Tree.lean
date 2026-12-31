module

public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.Config

@[expose] public section

/-!
# Soundness of the certificate checker (hub task 6082): runs and the plane
-/

namespace MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

open MobilityMatters.Plane (P)

/-! ## Triangles by their robots -/

def otF : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (1, 2, 3) | 1 => (0, 2, 3) | 2 => (0, 1, 3) | 3 => (0, 1, 2)

theorem edD (c : Fin 4 → P) (t : Fin 4) :
    Dc c (ed t).1 = sq (c (otF t).1) (c (otF t).2.1) ∧
    Dc c (ed t).2.1 = sq (c (otF t).1) (c (otF t).2.2) ∧
    Dc c (ed t).2.2 = sq (c (otF t).2.1) (c (otF t).2.2) := by
  fin_cases t <;> exact ⟨rfl, rfl, rfl⟩

theorem otF_cases : ∀ t i j k : Fin 4, i ≠ t → j ≠ t → k ≠ t → i ≠ j → i ≠ k → j ≠ k →
    (i = (otF t).1 ∧ j = (otF t).2.1 ∧ k = (otF t).2.2) ∨
    (i = (otF t).1 ∧ j = (otF t).2.2 ∧ k = (otF t).2.1) ∨
    (i = (otF t).2.1 ∧ j = (otF t).1 ∧ k = (otF t).2.2) ∨
    (i = (otF t).2.1 ∧ j = (otF t).2.2 ∧ k = (otF t).1) ∨
    (i = (otF t).2.2 ∧ j = (otF t).1 ∧ k = (otF t).2.1) ∨
    (i = (otF t).2.2 ∧ j = (otF t).2.1 ∧ k = (otF t).1) := by
  intro t i j k
  fin_cases t <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [otF]

theorem otF_ne : ∀ t : Fin 4, (otF t).1 ≠ t ∧ (otF t).2.1 ≠ t ∧ (otF t).2.2 ≠ t ∧
    (otF t).1 ≠ (otF t).2.1 ∧ (otF t).1 ≠ (otF t).2.2 ∧ (otF t).2.1 ≠ (otF t).2.2 := by decide

/-- The triangle `t` is not `30°-30°-120°`. -/
def NoThin (c : Fin 4 → P) (t : ℕ) : Prop := ∀ ty < 3, ¬ HasTy c t (ty + 7)

theorem noThin_iff (c : Fin 4 → P) (t : Fin 4) : NoThin c t ↔ ∀ i j k : Fin 4, i ≠ t → j ≠ t →
    k ≠ t → i ≠ j → i ≠ k → j ≠ k → ¬ Thin (c i) (c j) (c k) := by
  obtain ⟨d1, d2, d3⟩ := edD c t
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := otF_ne t
  constructor
  · intro h i j k h1 h2 h3 h4 h5 h6 ⟨e1, e2⟩
    have h0 := h 0 (by norm_num)
    have h1' := h 1 (by norm_num)
    have h2' := h 2 (by norm_num)
    simp only [HasTy, TyR, d1, d2, d3] at h0 h1' h2'
    have s1 := sq_comm' (c (otF t).1) (c (otF t).2.1)
    have s2 := sq_comm' (c (otF t).1) (c (otF t).2.2)
    have s3 := sq_comm' (c (otF t).2.1) (c (otF t).2.2)
    rcases otF_cases t i j k h1 h2 h3 h4 h5 h6 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h0 ⟨by linarith, by linarith⟩
    · exact h1' ⟨by linarith, by linarith⟩
    · exact h0 ⟨by linarith, by linarith⟩
    · exact h2' ⟨by linarith, by linarith⟩
    · exact h1' ⟨by linarith, by linarith⟩
    · exact h2' ⟨by linarith, by linarith⟩
  · intro h ty hty ht
    have s1 := sq_comm' (c (otF t).1) (c (otF t).2.1)
    have s2 := sq_comm' (c (otF t).1) (c (otF t).2.2)
    have s3 := sq_comm' (c (otF t).2.1) (c (otF t).2.2)
    match ty, hty with
    | 0, _ =>
      simp only [HasTy, TyR, d1, d2, d3] at ht
      exact h _ _ _ n1 n2 n3 n4 n5 n6 ⟨ht.1, ht.2⟩
    | 1, _ =>
      simp only [HasTy, TyR, d1, d2, d3] at ht
      exact h _ _ _ n1 n3 n2 n5 n4 n6.symm ⟨by linarith [ht.1], ht.2⟩
    | 2, _ =>
      simp only [HasTy, TyR, d1, d2, d3] at ht
      exact h _ _ _ n2 n3 n1 n6 n4.symm n5.symm ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-! ## Runs -/

/-- One rigid round from `c` to `c'` on four distinct points: robot `i` does not see `o i`. With
`nx`, no robot sees a `30°-30°-120°` triangle. -/
structure Env (nx : Bool) (c c' : Fin 4 → P) (o : Fin 4 → Fin 4) : Prop where
  inj : Function.Injective c
  inj' : Function.Injective c'
  om : ∀ i, o i ≠ i
  dst : ∀ i a b, a ≠ i → b ≠ i → a ≠ b → a ≠ o i → b ≠ o i → c' i = goal (c i) (c a) (c b)
  nt : nx = true → ∀ i, NoThin c (o i)

/-- There is an infinite rigid run on four distinct points from `c`. -/
def Live (nx : Bool) (c : Fin 4 → P) : Prop :=
  ∃ (pos : ℕ → Fin 4 → P) (o : ℕ → Fin 4 → Fin 4), pos 0 = c ∧
    ∀ t, Env nx (pos t) (pos (t + 1)) (o t)

theorem Live.inj {nx : Bool} {c : Fin 4 → P} (h : Live nx c) : Function.Injective c := by
  obtain ⟨pos, o, rfl, h⟩ := h; exact (h 0).inj

theorem Live.step {nx : Bool} {c : Fin 4 → P} (h : Live nx c) :
    ∃ c' o, Env nx c c' o ∧ Live nx c' := by
  obtain ⟨pos, o, rfl, h⟩ := h
  exact ⟨pos 1, o 0, h 0, fun t => pos (t + 1), fun t => o (t + 1), rfl, fun t => h (t + 1)⟩

theorem Env.perm {nx : Bool} {c c' : Fin 4 → P} {o : Fin 4 → Fin 4} (h : Env nx c c' o)
    (σ : Equiv.Perm (Fin 4)) : Env nx (c ∘ σ) (c' ∘ σ) (fun i => σ.symm (o (σ i))) where
  inj := h.inj.comp σ.injective
  inj' := h.inj'.comp σ.injective
  om i := fun e => h.om (σ i) ((Equiv.symm_apply_eq σ).1 e)
  dst i a b h1 h2 h3 h4 h5 := h.dst (σ i) (σ a) (σ b) (fun e => h1 (σ.injective e))
    (fun e => h2 (σ.injective e)) (fun e => h3 (σ.injective e))
    (fun e => h4 (by rw [← e]; simp)) (fun e => h5 (by rw [← e]; simp))
  nt hx i := (noThin_iff _ _).2 fun a b d h1 h2 h3 h4 h5 h6 =>
    (noThin_iff _ _).1 (h.nt hx (σ i)) (σ a) (σ b) (σ d) (fun e => h1 (by rw [← e]; simp))
      (fun e => h2 (by rw [← e]; simp)) (fun e => h3 (by rw [← e]; simp))
      (fun e => h4 (σ.injective e)) (fun e => h5 (σ.injective e)) (fun e => h6 (σ.injective e))

theorem Live.perm {nx : Bool} {c : Fin 4 → P} (h : Live nx c) (σ : Equiv.Perm (Fin 4)) :
    Live nx (c ∘ σ) := by
  obtain ⟨pos, o, rfl, h⟩ := h
  exact ⟨fun t => pos t ∘ σ, fun t i => σ.symm (o t (σ i)), rfl, fun t => (h t).perm σ⟩

/-- Only the set of the four points matters. -/
theorem Live.range {nx : Bool} {c d : Fin 4 → P} (h : Live nx c) (h1 : ∀ i, ∃ j, d i = c j)
    (h2 : ∀ j, ∃ i, d i = c j) : Live nx d := by
  choose σ hσ using h1
  have hs : Function.Surjective σ := fun j => by
    obtain ⟨i, hi⟩ := h2 j
    exact ⟨i, h.inj ((hσ i).symm.trans hi)⟩
  have hb : Function.Bijective σ := ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  have : d = c ∘ Equiv.ofBijective σ hb := funext fun i => hσ i
  rw [this]; exact h.perm _

theorem others : ∀ i t : Fin 4, i ≠ t → ∃ a b : Fin 4, a ≠ i ∧ b ≠ i ∧ a ≠ b ∧ a ≠ t ∧ b ≠ t := by
  decide

theorem Env.code {nx : Bool} {c c' : Fin 4 → P} {o : Fin 4 → Fin 4} (h : Env nx c c' o)
    (i : Fin 4) {ty : ℕ} (hty : ty < 10) (ht : TyOK c (o i) ty) :
    c' i = pt c (outc i (o i) ty) := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := others i (o i) (h.om i).symm
  rw [h.dst i a b h1 h2 h3 h4 h5]
  exact tgt h.inj (h.om i).symm h1 h2 h3 h4 h5 hty ht

theorem outc_indep {ty : ℕ} (h : ty < 7) (i j t : ℕ) : outc i t ty = outc j t ty := by
  match ty, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

/-! ## Two facts of plane geometry -/

/-- Four points of the plane are not pairwise at the same distance. -/
theorem no_tetra {c : Fin 4 → P} (h0 : 0 < Dc c 0) (h1 : Dc c 1 = Dc c 0) (h2 : Dc c 2 = Dc c 0)
    (h3 : Dc c 3 = Dc c 0) (h4 : Dc c 4 = Dc c 0) (h5 : Dc c 5 = Dc c 0) : False := by
  have g : ∀ u₀ u₁ v₀ v₁ w₀ w₁ : ℝ,
      (u₀ * u₀ + u₁ * u₁) * ((v₀ * v₀ + v₁ * v₁) * (w₀ * w₀ + w₁ * w₁) - (v₀ * w₀ + v₁ * w₁) ^ 2)
      - (u₀ * v₀ + u₁ * v₁) * ((u₀ * v₀ + u₁ * v₁) * (w₀ * w₀ + w₁ * w₁)
        - (v₀ * w₀ + v₁ * w₁) * (u₀ * w₀ + u₁ * w₁))
      + (u₀ * w₀ + u₁ * w₁) * ((u₀ * v₀ + u₁ * v₁) * (v₀ * w₀ + v₁ * w₁)
        - (v₀ * v₀ + v₁ * v₁) * (u₀ * w₀ + u₁ * w₁)) = 0 := by intros; ring
  have g := g (c 1 0 - c 0 0) (c 1 1 - c 0 1) (c 2 0 - c 0 0) (c 2 1 - c 0 1)
    (c 3 0 - c 0 0) (c 3 1 - c 0 1)
  simp only [Dc] at h0 h1 h2 h3 h4 h5
  generalize hs : sq (c 0) (c 1) = s at *
  unfold sq at hs h1 h2 h3 h4 h5
  have a1 : (c 1 0 - c 0 0) * (c 1 0 - c 0 0) + (c 1 1 - c 0 1) * (c 1 1 - c 0 1) = s := by
    linarith
  have a2 : (c 2 0 - c 0 0) * (c 2 0 - c 0 0) + (c 2 1 - c 0 1) * (c 2 1 - c 0 1) = s := by
    linarith
  have a3 : (c 3 0 - c 0 0) * (c 3 0 - c 0 0) + (c 3 1 - c 0 1) * (c 3 1 - c 0 1) = s := by
    linarith
  have b1 : (c 1 0 - c 0 0) * (c 2 0 - c 0 0) + (c 1 1 - c 0 1) * (c 2 1 - c 0 1) = s / 2 := by
    linarith
  have b2 : (c 1 0 - c 0 0) * (c 3 0 - c 0 0) + (c 1 1 - c 0 1) * (c 3 1 - c 0 1) = s / 2 := by
    linarith
  have b3 : (c 2 0 - c 0 0) * (c 3 0 - c 0 0) + (c 2 1 - c 0 1) * (c 3 1 - c 0 1) = s / 2 := by
    linarith
  rw [a1, a2, a3, b1, b2, b3] at g
  have : s ^ 3 / 2 = 0 := by linear_combination g
  have h : 0 < s ^ 3 := by positivity
  linarith

/-- The middle one of three vectors of length `√R` within `60°`. -/
theorem arc_mid {R p q s bd : ℝ} (hR : 0 < R) (hp : R < 2 * p) (hpR : p ≤ R) (hqR : q ≤ R)
    (hq : R < 2 * q) (hs : 0 ≤ s) (hs2 : s ^ 2 = (R ^ 2 - p ^ 2) * (R ^ 2 - q ^ 2))
    (hb : R * bd = p * q - s) (hpq : q ≤ p) : bd ≤ 2 * p + q - 2 * R := by
  have h1 : ((R - p) * (2 * R - q)) ^ 2 ≤ s ^ 2 := by
    rw [hs2]
    have a : (2 * R - q) ^ 2 ≤ (R + p) * (R + q) := by nlinarith
    have b : (R - p) * (R - p) ≤ (R - p) * (R - q) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e1 : ((R - p) * (2 * R - q)) ^ 2 = (R - p) * (R - p) * (2 * R - q) ^ 2 := by ring
    have e2 : (R ^ 2 - p ^ 2) * (R ^ 2 - q ^ 2) = (R - p) * (R - q) * ((R + p) * (R + q)) := by ring
    rw [e1, e2]
    exact mul_le_mul b a (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have h2 : (R - p) * (2 * R - q) ≤ s := le_of_sq_le_sq h1 hs
  have h3 : R * bd ≤ R * (2 * p + q - 2 * R) := by rw [hb]; nlinarith
  exact le_of_mul_le_mul_left h3 hR

theorem star_plane {a p q r : P} (h1 : sq a p = sq a q) (h2 : sq a p = sq a r)
    (h3 : sq p q < sq a p) (h4 : sq p r < sq a p) (h5 : sq q r < sq a p) :
    (sq p q ≤ sq p r ∧ 2 * sq p q + sq p r ≤ sq q r) ∨
    (sq p r ≤ sq p q ∧ 2 * sq p r + sq p q ≤ sq q r) ∨
    (sq p q ≤ sq q r ∧ 2 * sq p q + sq q r ≤ sq p r) ∨
    (sq q r ≤ sq p q ∧ 2 * sq q r + sq p q ≤ sq p r) ∨
    (sq p r ≤ sq q r ∧ 2 * sq p r + sq q r ≤ sq p q) ∨
    (sq q r ≤ sq p r ∧ 2 * sq q r + sq p r ≤ sq p q) := by
  have hR : 0 < sq a p := (sq_nonneg' p q).trans_lt h3
  generalize hRR : sq a p = R at *
  -- the vectors
  have key : ∀ e b d : P, sq a e = R → sq a b = R → sq a d = R → sq e b < R → sq e d < R →
      0 ≤ ((b 0 - a 0) * (e 1 - a 1) - (b 1 - a 1) * (e 0 - a 0)) *
        ((e 0 - a 0) * (d 1 - a 1) - (e 1 - a 1) * (d 0 - a 0)) →
      (sq e b ≤ sq e d → 2 * sq e b + sq e d ≤ sq b d) ∧
      (sq e d ≤ sq e b → 2 * sq e d + sq e b ≤ sq b d) := by
    intro e b d he hb hd heb hed hs
    set p' := (b 0 - a 0) * (e 0 - a 0) + (b 1 - a 1) * (e 1 - a 1) with hp'
    set q' := (d 0 - a 0) * (e 0 - a 0) + (d 1 - a 1) * (e 1 - a 1) with hq'
    set t' := (b 0 - a 0) * (d 0 - a 0) + (b 1 - a 1) * (d 1 - a 1) with ht'
    have e1 : sq e b = 2 * R - 2 * p' := by
      rw [two_mul]; nth_rewrite 1 [← he]; rw [← hb, hp']; unfold sq; ring
    have e2 : sq e d = 2 * R - 2 * q' := by
      rw [two_mul]; nth_rewrite 1 [← he]; rw [← hd, hq']; unfold sq; ring
    have e3 : sq b d = 2 * R - 2 * t' := by
      rw [two_mul]; nth_rewrite 1 [← hb]; rw [← hd, ht']; unfold sq; ring
    have n1 := sq_nonneg' e b
    have n2 := sq_nonneg' e d
    have he' : (e 0 - a 0) ^ 2 + (e 1 - a 1) ^ 2 = R := by rw [← he]; unfold sq; ring
    have hb' : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = R := by rw [← hb]; unfold sq; ring
    have hd' : (d 0 - a 0) ^ 2 + (d 1 - a 1) ^ 2 = R := by rw [← hd]; unfold sq; ring
    have l1 : ((b 0 - a 0) * (e 1 - a 1) - (b 1 - a 1) * (e 0 - a 0)) ^ 2 = R ^ 2 - p' ^ 2 := by
      have : R ^ 2 = ((e 0 - a 0) ^ 2 + (e 1 - a 1) ^ 2) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
        rw [he', hb']; ring
      rw [this, hp']; ring
    have l2 : ((e 0 - a 0) * (d 1 - a 1) - (e 1 - a 1) * (d 0 - a 0)) ^ 2 = R ^ 2 - q' ^ 2 := by
      have : R ^ 2 = ((e 0 - a 0) ^ 2 + (e 1 - a 1) ^ 2) * ((d 0 - a 0) ^ 2 + (d 1 - a 1) ^ 2) := by
        rw [he', hd']; ring
      rw [this, hq']; ring
    have hs2 : (((b 0 - a 0) * (e 1 - a 1) - (b 1 - a 1) * (e 0 - a 0)) *
        ((e 0 - a 0) * (d 1 - a 1) - (e 1 - a 1) * (d 0 - a 0))) ^ 2 =
        (R ^ 2 - p' ^ 2) * (R ^ 2 - q' ^ 2) := by rw [mul_pow, l1, l2]
    have hb2 : R * t' = p' * q' - ((b 0 - a 0) * (e 1 - a 1) - (b 1 - a 1) * (e 0 - a 0)) *
        ((e 0 - a 0) * (d 1 - a 1) - (e 1 - a 1) * (d 0 - a 0)) := by
      rw [← he', hp', hq', ht']; ring
    constructor
    · intro hle
      have := arc_mid hR (by linarith) (by linarith) (by linarith) (by linarith) hs hs2 hb2
        (by linarith)
      linarith
    · intro hle
      have := arc_mid hR (by linarith) (by linarith) (by linarith) (by linarith) hs
        (by rw [hs2]; ring) (by rw [hb2]; ring) (show p' ≤ q' by linarith)
      linarith
  have s1 := sq_comm' p q
  have s2 := sq_comm' p r
  have s3 := sq_comm' q r
  have kp := key p q r hRR h1.symm h2.symm h3 h4
  have kq := key q p r h1.symm hRR h2.symm (by linarith) h5
  have kr := key r p q h2.symm hRR h1.symm (by linarith) (by linarith)
  have sgn : ∀ x y z : ℝ, 0 ≤ x * y ∨ 0 ≤ y * z ∨ 0 ≤ z * x := by
    intro x y z
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 z with hz | hz <;>
      first
      | exact .inl (mul_nonneg hx hy)
      | exact .inl (mul_nonneg_of_nonpos_of_nonpos hx hy)
      | exact .inr (.inl (mul_nonneg hy hz))
      | exact .inr (.inl (mul_nonneg_of_nonpos_of_nonpos hy hz))
      | exact .inr (.inr (mul_nonneg hz hx))
      | exact .inr (.inr (mul_nonneg_of_nonpos_of_nonpos hz hx))
  rcases sgn ((q 0 - a 0) * (p 1 - a 1) - (q 1 - a 1) * (p 0 - a 0))
    ((p 0 - a 0) * (r 1 - a 1) - (p 1 - a 1) * (r 0 - a 0))
    ((r 0 - a 0) * (q 1 - a 1) - (r 1 - a 1) * (q 0 - a 0)) with h | h | h
  · obtain ⟨k1, k2⟩ := kp h
    rcases le_total (sq p q) (sq p r) with h' | h'
    · exact .inl ⟨h', k1 h'⟩
    · exact .inr (.inl ⟨h', k2 h'⟩)
  · obtain ⟨k1, k2⟩ := kr h
    rcases le_total (sq p r) (sq q r) with h' | h'
    · exact .inr (.inr (.inr (.inr (.inl ⟨h', by linarith [k1 (by linarith)]⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨h', by linarith [k2 (by linarith)]⟩))))
  · obtain ⟨k1, k2⟩ := kq (by nlinarith)
    rcases le_total (sq p q) (sq q r) with h' | h'
    · exact .inr (.inr (.inl ⟨h', by linarith [k1 (by linarith)]⟩))
    · exact .inr (.inr (.inr (.inl ⟨h', by linarith [k2 (by linarith)]⟩)))

end MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid
