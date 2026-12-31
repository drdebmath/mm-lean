module

public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.Step

@[expose] public section

/-!
# Kites (hub task 6082)

Two robots, each at the apex of a triangle with two longest sides over the same two robots.
-/

namespace MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

open MobilityMatters.Plane (P)

/-- Robots `0` and `1` are apexes over the robots `2` and `3`. -/
def Kite (c : Fin 4 → P) : Prop :=
  Dc c 1 = Dc c 2 ∧ Dc c 3 = Dc c 4 ∧ Dc c 5 < Dc c 1 ∧ Dc c 5 < Dc c 3

theorem kite_plane {c : Fin 4 → P} (h1 : Dc c 1 = Dc c 2) (h2 : Dc c 3 = Dc c 4)
    (h5 : 0 < Dc c 5) : ((Dc c 1 + Dc c 3 - Dc c 5 / 2 - Dc c 0) / 2) ^ 2 =
      (Dc c 1 - Dc c 5 / 4) * (Dc c 3 - Dc c 5 / 4) := by
  simp only [Dc, sq] at *
  generalize c 0 0 = a0 at *
  generalize c 0 1 = a1 at *
  generalize c 1 0 = b0 at *
  generalize c 1 1 = b1 at *
  generalize c 2 0 = p0 at *
  generalize c 2 1 = p1 at *
  generalize c 3 0 = q0 at *
  generalize c 3 1 = q1 at *
  have u : (2 * a0 - p0 - q0) * (q0 - p0) + (2 * a1 - p1 - q1) * (q1 - p1) = 0 := by linarith
  have v : (2 * b0 - p0 - q0) * (q0 - p0) + (2 * b1 - p1 - q1) * (q1 - p1) = 0 := by linarith
  have hx : ((2 * a0 - p0 - q0) * (2 * b1 - p1 - q1) - (2 * a1 - p1 - q1) * (2 * b0 - p0 - q0)) ^ 2
      * ((p0 - q0) ^ 2 + (p1 - q1) ^ 2) = 0 := by
    have : ((2 * a0 - p0 - q0) * (2 * b1 - p1 - q1) - (2 * a1 - p1 - q1) * (2 * b0 - p0 - q0)) ^ 2
      * ((p0 - q0) ^ 2 + (p1 - q1) ^ 2) =
      ((2 * a0 - p0 - q0) * ((2 * b0 - p0 - q0) * (q0 - p0) + (2 * b1 - p1 - q1) * (q1 - p1)) -
        (2 * b0 - p0 - q0) * ((2 * a0 - p0 - q0) * (q0 - p0) + (2 * a1 - p1 - q1) * (q1 - p1))) ^ 2 +
      ((2 * a1 - p1 - q1) * ((2 * b0 - p0 - q0) * (q0 - p0) + (2 * b1 - p1 - q1) * (q1 - p1)) -
        (2 * b1 - p1 - q1) * ((2 * a0 - p0 - q0) * (q0 - p0) + (2 * a1 - p1 - q1) * (q1 - p1))) ^ 2 := by
      ring
    rw [this, u, v]; ring
  have hx := (mul_eq_zero.1 hx).resolve_right h5.ne'
  have e1 : (a0 - p0) ^ 2 + (a1 - p1) ^ 2 =
      ((2 * a0 - p0 - q0) ^ 2 + (2 * a1 - p1 - q1) ^ 2 + (p0 - q0) ^ 2 + (p1 - q1) ^ 2) / 4 := by
    linarith
  have e2 : (b0 - p0) ^ 2 + (b1 - p1) ^ 2 =
      ((2 * b0 - p0 - q0) ^ 2 + (2 * b1 - p1 - q1) ^ 2 + (p0 - q0) ^ 2 + (p1 - q1) ^ 2) / 4 := by
    linarith
  rw [e1, e2]
  linear_combination (-1 / 16) * hx

/-- The heights of the two apexes, if they are on the same side. -/
theorem kite_coords {c : Fin 4 → P} (hc : Function.Injective c) (h : Kite c)
    (h13 : Dc c 3 ≤ Dc c 1) (h01 : Dc c 0 < Dc c 1) : ∃ a e w : ℝ, 0 < w ∧ 3 * w < e ^ 2 ∧
      0 < e ∧ e < a ∧ Dc c 0 = (a - e) ^ 2 ∧ Dc c 1 = a ^ 2 + w ∧ Dc c 3 = e ^ 2 + w ∧
      Dc c 5 = 4 * w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 := Dc_pos hc 5 (by norm_num)
  have h0 := Dc_pos hc 0 (by norm_num)
  have hp := kite_plane h1 h2 h5
  have hA : 0 < Dc c 1 - Dc c 5 / 4 := by linarith
  have hE : 0 < Dc c 3 - Dc c 5 / 4 := by linarith
  have ha := Real.sqrt_pos.2 hA
  have he := Real.sqrt_pos.2 hE
  have ha2 := Real.sq_sqrt hA.le
  have he2 := Real.sq_sqrt hE.le
  set a := √(Dc c 1 - Dc c 5 / 4)
  set e := √(Dc c 3 - Dc c 5 / 4)
  rw [← ha2, ← he2, ← mul_pow] at hp
  have hae : e ≤ a := by
    refine le_of_sq_le_sq ?_ ha.le
    rw [ha2, he2]; linarith
  have h0' : Dc c 0 = (a - e) ^ 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with h | h
    · nlinarith
    · exfalso
      have : 0 < a * e := mul_pos ha he
      nlinarith
  refine ⟨a, e, Dc c 5 / 4, by linarith, by linarith, he, lt_of_le_of_ne hae ?_, h0',
    by linarith, by linarith, by ring⟩
  intro h; rw [h] at h0'; simp at h0'; linarith

theorem okKey_kiteK : okKey kiteK := by unfold okKey okc; decide +kernel

/-- The next kite. -/
theorem kite_next (c : Fin 4 → P) (h1 : Dc c 1 = Dc c 2) (h2 : Dc c 3 = Dc c 4) :
    Dc (cfg c kiteK) 0 = 4 / 25 * Dc c 1 + 9 / 400 * Dc c 5 ∧
    Dc (cfg c kiteK) 1 = 9 / 20 * Dc c 0 + 9 / 25 * Dc c 3 - 1 / 5 * Dc c 1 + 9 / 400 * Dc c 5 ∧
    Dc (cfg c kiteK) 2 = 1 / 4 * Dc c 5 ∧ Dc (cfg c kiteK) 3 = 81 / 100 * Dc c 0 := by
  have ok := okKey_kiteK
  have e0 := sq_pt c (ok 0) (ok 1)
  have e1 := sq_pt c (ok 0) (ok 2)
  have e2 := sq_pt c (ok 0) (ok 3)
  have e3 := sq_pt c (ok 1) (ok 2)
  have g : ∀ i j : Fin 4, dig (kiteK.getD i 0) j = ((![![60, 0, 60, 0], ![108, 0, 6, 6],
      ![0, 108, 6, 6], ![60, 0, 0, 60]] : Fin 4 → Fin 4 → ℕ) i j) := by decide +kernel
  have g' : ∀ i : Fin 4, dig (kiteK.getD i 0) 0 = _ ∧ dig (kiteK.getD i 0) 1 = _ ∧
      dig (kiteK.getD i 0) 2 = _ ∧ dig (kiteK.getD i 0) 3 = _ :=
    fun i => ⟨g i 0, g i 1, g i 2, g i 3⟩
  obtain ⟨a0, a1, a2, a3⟩ := g' 0
  obtain ⟨b0, b1, b2, b3⟩ := g' 1
  obtain ⟨c0, c1, c2, c3⟩ := g' 2
  obtain ⟨d0, d1, d2, d3⟩ := g' 3
  rw [a0, a1, a2, a3, b0, b1, b2, b3] at e0
  rw [a0, a1, a2, a3, c0, c1, c2, c3] at e1
  rw [a0, a1, a2, a3, d0, d1, d2, d3] at e2
  rw [b0, b1, b2, b3, c0, c1, c2, c3] at e3
  simp at e0 e1 e2 e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · change sq (pt c _) (pt c _) = _; simp; linarith
  · change sq (pt c _) (pt c _) = _; simp; linarith
  · change sq (pt c _) (pt c _) = _; simp; linarith
  · change sq (pt c _) (pt c _) = _; simp; linarith

/-! ## Relabelling -/

theorem exists_perm {u v p q : Fin 4} (h1 : u ≠ v) (h2 : u ≠ p) (h3 : u ≠ q) (h4 : v ≠ p)
    (h5 : v ≠ q) (h6 : p ≠ q) : ∃ σ : Equiv.Perm (Fin 4), σ 0 = u ∧ σ 1 = v ∧ σ 2 = p ∧ σ 3 = q := by
  have hi : Function.Injective ![u, v, p, q] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨Equiv.ofBijective _ ⟨hi, Finite.injective_iff_surjective.1 hi⟩, rfl, rfl, rfl, rfl⟩

theorem Env.weak {nx : Bool} {c c' : Fin 4 → P} {o : Fin 4 → Fin 4} (h : Env nx c c' o) :
    Env false c c' o := ⟨h.inj, h.inj', h.om, h.dst, fun h => by simp at h⟩

theorem Env.strong {nx : Bool} {c c' : Fin 4 → P} {o : Fin 4 → Fin 4} (h : Env nx c c' o)
    (hn : ∀ i, NoThin c (o i)) : Env true c c' o := ⟨h.inj, h.inj', h.om, h.dst, fun _ => hn⟩

theorem Live.weak {nx : Bool} {c : Fin 4 → P} (h : Live nx c) : Live false c := by
  obtain ⟨pos, o, h0, h⟩ := h; exact ⟨pos, o, h0, fun t => (h t).weak⟩

theorem noThin_of_tyOK {c : Fin 4 → P} (hc : Function.Injective c) {t ty : ℕ} (ht : t < 4)
    (h7 : ty < 7) (h : TyOK c t ty) : NoThin c t := by
  intro ty' h' ht'
  have hp := Dc_pos hc _ (lab_lt t ht ty' h').2.1
  obtain ⟨g1, g2⟩ := (hasTy_thin h').1 ht'
  have hs : HasTy c t ty' := (hasTy_lt3 h').2 ⟨by linarith, by linarith⟩
  have : ty = ty' := by
    have h1 := h.1
    unfold HasTy at h1 hs
    generalize Dc c (ed t).1 = p at h1 hs
    generalize Dc c (ed t).2.1 = q at h1 hs
    generalize Dc c (ed t).2.2 = r at h1 hs
    interval_cases ty' <;> interval_cases ty <;> first | rfl | (exfalso; simp only [TyR] at h1 hs; linarith)
  subst this
  exact h.2 h' ht'

/-- An apex sees its two longest sides. -/
theorem apex_sq {c : Fin 4 → P} {t u b b' : Fin 4} {ty : ℕ} (h : HasTy c t ty)
    (hi : isT ty = true) (hu : apx t ty = u) (h1 : u ≠ t) (h2 : b ≠ t) (h3 : b' ≠ t) (h4 : u ≠ b)
    (h5 : u ≠ b') (h6 : b ≠ b') : sq (c u) (c b) = sq (c u) (c b') ∧
      sq (c b) (c b') < sq (c u) (c b) := by
  obtain ⟨d1, d2, d3⟩ := edD c t
  obtain ⟨-, -, -, n4, n5, n6⟩ := otF_ne t
  have s1 := sq_comm' (c (otF t).1) (c (otF t).2.1)
  have s2 := sq_comm' (c (otF t).1) (c (otF t).2.2)
  have s3 := sq_comm' (c (otF t).2.1) (c (otF t).2.2)
  have hot : ∀ t : Fin 4, (ot t).1 = ((otF t).1 : ℕ) ∧ (ot t).2.1 = ((otF t).2.1 : ℕ) ∧
      (ot t).2.2 = ((otF t).2.2 : ℕ) := by decide
  obtain ⟨o1, o2, o3⟩ := hot t
  unfold HasTy at h
  rw [d1, d2, d3] at h
  rcases apex_facts (c := c) (t := t) (ty := ty) (by unfold HasTy; rw [d1, d2, d3]; exact h) hi with
    ⟨a1, rfl⟩ | ⟨a1, rfl⟩ | ⟨a1, rfl⟩ <;> simp only [TyR] at h
  · have hu' : u = (otF t).1 := Fin.ext (by rw [← hu, a1, o1])
    rcases otF_cases t u b b' h1 h2 h3 h4 h5 h6 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ |
      ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · rw [e]; exact ⟨by linarith, by linarith⟩
    · rw [e]; exact ⟨by linarith, by linarith⟩
    all_goals exact absurd hu' (by assumption)
  · have hu' : u = (otF t).2.1 := Fin.ext (by rw [← hu, a1, o2])
    rcases otF_cases t u b b' h1 h2 h3 h4 h5 h6 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ |
      ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact absurd hu' (by assumption)
    · exact absurd hu' (by assumption)
    · rw [e]; exact ⟨by linarith, by linarith⟩
    · rw [e]; exact ⟨by linarith, by linarith⟩
    all_goals exact absurd hu' (by assumption)
  · have hu' : u = (otF t).2.2 := Fin.ext (by rw [← hu, a1, o3])
    rcases otF_cases t u b b' h1 h2 h3 h4 h5 h6 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ |
      ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    iterate 4 exact absurd hu' (by assumption)
    · rw [e]; exact ⟨by linarith, by linarith⟩
    · rw [e]; exact ⟨by linarith, by linarith⟩

/-! ## No infinite run through a kite -/

theorem df_rep (c : Fin 4 → P) (u v : ℕ) : Rep (df u v) (Dc c) (Dc c u - Dc c v) := by
  have := rep_sub (F0_real c u) (F0_real c v)
  rwa [one_mul, one_mul] at this

theorem posC0 {c : Fin 4 → P} (hc : Function.Injective c) : Sat (posC F0) (Dc c) :=
  posC_sat one_pos (F0_real c) rfl hc

theorem kiteC_sat {c : Fin 4 → P} (hc : Function.Injective c) (h : Kite c)
    (h13 : Dc c 3 ≤ Dc c 1) : Sat kiteC (Dc c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact (((((posC0 hc).cons (c := (1, _)) (df_rep c 1 3) (show (0 : ℝ) ≤ _ by linarith)).cons
    (c := (2, _)) (df_rep c 3 5) (show (0 : ℝ) < _ by linarith)).cons
    (c := (2, _)) (df_rep c 1 5) (show (0 : ℝ) < _ by linarith)).cons
    (c := (0, _)) (df_rep c 3 4) (show _ = (0 : ℝ) by linarith)).cons
    (c := (0, _)) (df_rep c 1 2) (show _ = (0 : ℝ) by linarith)

theorem isSome_iff {α : Type} {a : Option α} (h : isSome a = true) : ∃ b, a = some b := by
  cases a with
  | none => simp [isSome] at h
  | some b => exact ⟨b, rfl⟩

/-- The kites whose apexes are far from each other. -/
theorem kite_far {s : ℕ} (hs : chkK0 s = true) {c c' : Fin 4 → P} {o : Fin 4 → Fin 4}
    (hE : Env true c c' o) (hl : Live false c') (hk : Kite c) (h13 : Dc c 3 ≤ Dc c 1)
    (h01 : Dc c 1 ≤ Dc c 0) : False := by
  obtain ⟨s', hs⟩ := isSome_iff hs
  have A : Amb false (tree false noEsc 9) F0 (Dc c) c c' 1 o :=
    ⟨tree_sound (noEsc_at false) 9, one_pos, F0_real c, cuts_sat c, hE.weak, hl⟩
  exact nonflag_sound A (noEsc_at _ _) ((kiteC_sat hE.inj hk h13).cons (c := (1, _)) (df_rep c 0 1)
    (show (0 : ℝ) ≤ _ by linarith)) (by intro e he; simp at he) hs (hE.nt rfl)

/-- The destinations of a kite with the apexes on the same side. -/
theorem kite_dest {c c' : Fin 4 → P} {o : Fin 4 → Fin 4} (hE : Env true c c' o)
    (hl : Live false c') (hk : Kite c) (h01 : Dc c 0 < Dc c 1) (h31 : Dc c 3 < Dc c 1) :
    Live false (cfg c kiteK) := by
  have A : Amb false (tree false noEsc 9) F0 (Dc c) c c' 1 o :=
    ⟨tree_sound (noEsc_at false) 9, one_pos, F0_real c, cuts_sat c, hE.weak, hl⟩
  have hs := used_all A (hE.nt rfl)
  obtain ⟨h1, h2, h3, h4⟩ := hk
  have ht : ∀ t : Fin 4, HasTy c t ((![3, 3, 1, 1] : Fin 4 → ℕ) t) := by
    intro t
    fin_cases t
    · exact ⟨h2, h4⟩
    · exact ⟨h1, h3⟩
    · exact ⟨h1 ▸ h01, by show Dc c 4 < Dc c 2; linarith⟩
    · exact ⟨h01, h31⟩
  have hd : ∀ i, c' i = cfg c kiteK ((![2, 1, 3, 0] : Fin 4 → Fin 4) (o i)) := by
    intro i
    have hty : (![3, 3, 1, 1] : Fin 4 → ℕ) (o i) < 7 := by generalize o i = t; revert t; decide
    rw [A.env.code i (by omega) ⟨ht (o i), fun h3 => hE.nt rfl i _ h3⟩, outc_indep hty i 0]
    show _ = pt c _
    congr 1
    generalize o i = t
    revert t; decide +kernel
  refine hl.range (fun i => ?_) fun j => ⟨_, (hd j).symm⟩
  have : ∀ i : Fin 4, ∃ t, (![2, 1, 3, 0] : Fin 4 → Fin 4) t = i := by decide
  obtain ⟨t, rfl⟩ := this i
  obtain ⟨j, rfl⟩ := hs t
  exact ⟨j, (hd j).symm⟩

theorem kite_near {s₀ s : ℕ} (hs₀ : chkK0 s₀ = true) (hs : chkK s = true) (n : ℕ) :
    ∀ (c c' : Fin 4 → P) (o : Fin 4 → Fin 4), Env true c c' o → Live false c' → Kite c →
      Dc c 3 ≤ Dc c 1 → Dc c 1 - Dc c 5 / 4 ≤ 3 * (25 / 16) ^ n * (Dc c 5 / 4) → False := by
  induction n with
  | zero =>
    intro c c' o _ _ hk h13 hn
    have := hk.2.2.1
    rw [pow_zero] at hn; linarith
  | succ n ih =>
    intro c c' o hE hl hk h13 hn
    rcases le_or_gt (Dc c 1) (Dc c 0) with h01 | h01
    · exact kite_far hs₀ hE hl hk h13 h01
    obtain ⟨a, e, w, hw, hew, he, hea, d0, d1, d3, d5⟩ := kite_coords hE.inj hk h13 h01
    have hae : 0 < e * (a - e) := mul_pos he (sub_pos.2 hea)
    have h31 : Dc c 3 < Dc c 1 := by rw [d1, d3]; nlinarith
    have hl' := kite_dest hE hl hk h01 h31
    obtain ⟨k0, k1, k2, k3⟩ := kite_next c hk.1 hk.2.1
    have hesc : EscAt escOne false (cfg c kiteK) := by
      intro d' o' T hE' hT hf hT1 hd'
      have hn' : ∀ i, NoThin (cfg c kiteK) (o' i) := fun i => by
        obtain ⟨ty, h7, hm⟩ := hf (o' i)
        exact noThin_of_tyOK hE'.inj (o' i).2 h7 (hT _ hm).2.2.1
      have hk' : ∃ t₁ t₂, HasTy (cfg c kiteK) 1 t₁ ∧ isT t₁ = true ∧ apx 1 t₁ = 2 ∧
          HasTy (cfg c kiteK) 2 t₂ ∧ isT t₂ = true ∧ apx 2 t₂ = 1 := by
        unfold escOne at hT1
        obtain ⟨p, hp, h⟩ := List.any_eq_true.1 hT1
        obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
        unfold kite at h
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          Bool.and_eq_true] at h
        obtain ⟨⟨a1, a2⟩, ⟨⟨a3, a4⟩, a5⟩, a6⟩ := h
        have a1 := Nat.eq_of_beq_eq_true a1
        have a2 := Nat.eq_of_beq_eq_true a2
        have a5 := Nat.eq_of_beq_eq_true a5
        have a6 := Nat.eq_of_beq_eq_true a6
        have b1 := (hT p hp).2.2.1.1
        have b2 := (hT q hq).2.2.1.1
        rw [a1] at b1 a5 a6
        rw [a2] at b2 a5 a6
        exact ⟨_, _, b1, a3, a5, b2, a4, a6⟩
      obtain ⟨t₁, t₂, b1, b2, b3, b4, b5, b6⟩ := hk'
      obtain ⟨m1, m2⟩ := apex_sq (t := 1) (u := 2) (b := 0) (b' := 3) b1 b2 b3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨m3, m4⟩ := apex_sq (t := 2) (u := 1) (b := 0) (b' := 3) b4 b5 b6 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hE'' := hE'.strong hn'
      have k0' : sq (cfg c kiteK 1) (cfg c kiteK 0) = _ := (sq_comm' _ _).trans k0
      have k1' : sq (cfg c kiteK 2) (cfg c kiteK 0) = _ := (sq_comm' _ _).trans k1
      have k2' : sq (cfg c kiteK 0) (cfg c kiteK 3) = _ := k2
      have k3' : sq (cfg c kiteK 1) (cfg c kiteK 2) = _ := k3
      have k3'' : sq (cfg c kiteK 2) (cfg c kiteK 1) = _ := (sq_comm' _ _).trans k3
      rw [d1, d5] at k0'
      rw [d0, d1, d3, d5] at k1'
      rw [d5] at k2'
      rw [d0] at k3' k3''
      rcases le_or_gt (sq (cfg c kiteK 2) (cfg c kiteK 0)) (sq (cfg c kiteK 1) (cfg c kiteK 0)) with
        hle | hle
      · obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm (u := 1) (v := 2) (p := 0) (q := 3) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        refine ih _ _ _ (hE''.perm σ) (hd'.perm σ) ?_ ?_ ?_
        · simp only [Kite, Dc, Function.comp, s0, s1, s2, s3]
          exact ⟨m3, m1, m4, m2⟩
        · simp only [Dc, Function.comp, s0, s1, s2]; exact hle
        · simp only [Dc, Function.comp, s0, s2, s3]
          rw [k0', k2']
          rw [d1, d5, pow_succ (25 / 16 : ℝ) n] at hn
          linarith
      · obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm (u := 2) (v := 1) (p := 0) (q := 3) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
        refine kite_far hs₀ (hE''.perm σ) (hd'.perm σ) ?_ ?_ ?_
        · simp only [Kite, Dc, Function.comp, s0, s1, s2, s3]
          exact ⟨m1, m3, m2, m4⟩
        · simp only [Dc, Function.comp, s0, s1, s2]; exact hle.le
        · simp only [Dc, Function.comp, s0, s1, s2]
          rw [k1', k3'']
          rw [k0', k1'] at hle
          have h9 : 9 * e < a := by
            by_contra hcon
            nlinarith
          nlinarith
    obtain ⟨s', hs'⟩ := isSome_iff hs
    have hc := cuts_sat c
    have hr' := nextF_real (F0_real c) okKey_kiteK
    have hκ : (0 : ℝ) < 1 * 14400 := by norm_num
    have hR : Sat rootK (Dc c) := by
      refine Sat.cons (c := (2, _)) (df_rep c 1 0) (show (0 : ℝ) < _ by linarith) ?_
      have e13 := rep_sub (df_rep c 1 3) (F0_real c 0)
      refine Sat.cons (c := (1, _)) e13 (show (0 : ℝ) ≤ _ from ?_) (kiteC_sat hE.inj hk h13)
      rw [d0, d1, d3]; nlinarith
    have hS := (posC_sat hκ hr' rfl hl'.inj).append hR
    unfold node at hs'
    rw [forceF_eq] at hs'
    cases ho : odd s with
    | true => rw [ho, Bool.cond_true] at hs'; exact leaf_sound hs' hS hc
    | false =>
      rw [ho, Bool.cond_false] at hs'
      exact step_sound (tree_sound (noEsc_at false) 8) hesc hs' hκ hr' hS hc hl'

theorem kite_dead {s₀ s : ℕ} (hs₀ : chkK0 s₀ = true) (hs : chkK s = true) {c c' : Fin 4 → P}
    {o : Fin 4 → Fin 4} (hE : Env true c c' o) (hl : Live false c') (hk : Kite c)
    (h13 : Dc c 3 ≤ Dc c 1) : False := by
  have h5 := Dc_pos hE.inj 5 (by norm_num)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((Dc c 1 - Dc c 5 / 4) / (3 * (Dc c 5 / 4)))
    (show (1 : ℝ) < 25 / 16 by norm_num)
  rw [div_lt_iff₀ (by linarith)] at hn
  exact kite_near hs₀ hs n c c' o hE hl hk h13 (by linarith)

/-- **The exception of the case trees is justified.** -/
theorem escKite_at {s₀ s : ℕ} (hs₀ : chkK0 s₀ = true) (hs : chkK s = true) (nx : Bool)
    (c : Fin 4 → P) : EscAt escKite nx c := by
  intro c' o T hE hT hf hT1 hl
  have hn : ∀ i, NoThin c (o i) := fun i => by
    obtain ⟨ty, h7, hm⟩ := hf (o i)
    exact noThin_of_tyOK hE.inj (o i).2 h7 (hT _ hm).2.2.1
  unfold escKite at hT1
  obtain ⟨p, hp, h⟩ := List.any_eq_true.1 hT1
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  unfold kite at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a3, a4⟩, a5⟩, a6⟩ := h
  have a5 := Nat.eq_of_beq_eq_true a5
  have a6 := Nat.eq_of_beq_eq_true a6
  obtain ⟨p4, -, b1, -⟩ := hT p hp
  obtain ⟨q4, -, b2, -⟩ := hT q hq
  obtain ⟨t, tt, ht⟩ : ∃ (t : Fin 4) (tt : ℕ), p = ((t : ℕ), tt) := ⟨⟨p.1, p4⟩, p.2, rfl⟩
  obtain ⟨u, uu, hu⟩ : ∃ (u : Fin 4) (uu : ℕ), q = ((u : ℕ), uu) := ⟨⟨q.1, q4⟩, q.2, rfl⟩
  subst ht hu
  simp only at a3 a4 a5 a6 b1 b2
  have hne : ∀ t : Fin 4, ∀ ty, apx t ty ≠ t := by
    intro t ty
    unfold apx
    split <;> (revert t; decide)
  have htu : u ≠ t := fun e => hne t tt (by rw [a5, e])
  obtain ⟨b, b', w1, w2, w3, w4, w5⟩ := others u t htu
  obtain ⟨m1, m2⟩ := apex_sq b1.1 a3 a5 htu w4 w5 w1.symm w2.symm w3
  obtain ⟨m3, m4⟩ := apex_sq b2.1 a4 a6 htu.symm w1 w2 w4.symm w5.symm w3
  have hE' := hE.strong hn
  rcases le_total (sq (c t) (c b)) (sq (c u) (c b)) with hle | hle
  · obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm htu w1.symm w2.symm w4.symm w5.symm w3
    refine kite_dead hs₀ hs (hE'.perm σ) (hl.weak.perm σ) ?_ ?_
    · simp only [Kite, Dc, Function.comp, s0, s1, s2, s3]
      exact ⟨m1, m3, m2, m4⟩
    · simp only [Dc, Function.comp, s0, s1, s2]; exact hle
  · obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm htu.symm w4.symm w5.symm w1.symm w2.symm w3
    refine kite_dead hs₀ hs (hE'.perm σ) (hl.weak.perm σ) ?_ ?_
    · simp only [Kite, Dc, Function.comp, s0, s1, s2, s3]
      exact ⟨m3, m1, m4, m2⟩
    · simp only [Dc, Function.comp, s0, s1, s2]; exact hle

end MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid
