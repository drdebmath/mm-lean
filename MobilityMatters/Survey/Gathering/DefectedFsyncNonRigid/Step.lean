module

public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.Round
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Soundness of the certificate checker (hub task 6082): the case tree
-/

namespace MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

open MobilityMatters.Plane (P)

/-- The rounds from `c` that the exception `esc` leaves out have no infinite run. -/
def EscAt (esc : Ty → Bool) (nx : Bool) (c : Fin 4 → P) : Prop :=
  ∀ (c' : Fin 4 → P) (o : Fin 4 → Fin 4) (T : Ty), Env nx c c' o → TOK c o T →
    (∀ i : Fin 4, ∃ ty < 7, ((i : ℕ), ty) ∈ T) → esc T = true → ¬ Live nx c'

theorem full_of_length {T : Ty} (hn : (T.map Prod.fst).Nodup) (hl : T.length = 4)
    (h4 : ∀ p ∈ T, p.1 < 4) (h7 : ∀ p ∈ T, p.2 < 7) : ∀ i : Fin 4, ∃ ty < 7, ((i : ℕ), ty) ∈ T := by
  intro i
  have h1 : (T.map Prod.fst).toFinset ⊆ Finset.range 4 := fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact Finset.mem_range.2 (h4 p hp)
  have h2 : (T.map Prod.fst).toFinset = Finset.range 4 := by
    refine Finset.eq_of_subset_of_card_le h1 ?_
    rw [List.toFinset_card_of_nodup hn, List.length_map, hl, Finset.card_range]
  have h3 : (i : ℕ) ∈ (T.map Prod.fst).toFinset := by rw [h2]; exact Finset.mem_range.2 i.2
  obtain ⟨p, hp, he⟩ := List.mem_map.1 (List.mem_toFinset.1 h3)
  exact ⟨p.2, h7 p hp, by rw [← he]; exact hp⟩

theorem hasTy_lt3 {c : Fin 4 → P} {t ty : ℕ} (h : ty < 3) :
    HasTy c t ty ↔ Dc c (lab t ty).2.1 < Dc c (lab t ty).1 ∧
      Dc c (lab t ty).2.2 < Dc c (lab t ty).1 := by
  match ty, h with
  | 0, _ | 1, _ | 2, _ => exact Iff.rfl

theorem hasTy_thin {c : Fin 4 → P} {t ty : ℕ} (h : ty < 3) :
    HasTy c t (ty + 7) ↔ Dc c (lab t ty).2.1 = Dc c (lab t ty).2.2 ∧
      Dc c (lab t ty).1 = 3 * Dc c (lab t ty).2.1 := by
  match ty, h with
  | 0, _ | 1, _ | 2, _ => exact Iff.rfl

theorem lab_lt : ∀ t < 4, ∀ ty < 3, (lab t ty).1 < 6 ∧ (lab t ty).2.1 < 6 ∧ (lab t ty).2.2 < 6 := by
  decide

theorem exists_ty (c : Fin 4 → P) (t : ℕ) : ∃ ty < 7, HasTy c t ty := by
  unfold HasTy
  generalize Dc c (ed t).1 = p
  generalize Dc c (ed t).2.1 = q
  generalize Dc c (ed t).2.2 = r
  rcases lt_trichotomy p q with h | h | h
  · rcases lt_trichotomy q r with g | g | g
    · exact ⟨2, by norm_num, h.trans g, g⟩
    · exact ⟨5, by norm_num, g, h⟩
    · exact ⟨1, by norm_num, h, g⟩
  · rcases lt_trichotomy p r with g | g | g
    · exact ⟨2, by norm_num, g, h ▸ g⟩
    · exact ⟨6, by norm_num, h, g⟩
    · exact ⟨3, by norm_num, h, g⟩
  · rcases lt_trichotomy p r with g | g | g
    · exact ⟨2, by norm_num, g, h.trans g⟩
    · exact ⟨4, by norm_num, g, h⟩
    · exact ⟨0, by norm_num, h, g⟩

/-- An apex with two longest sides. -/
theorem apex_facts {c : Fin 4 → P} {t ty : ℕ} (h : HasTy c t ty) (hi : isT ty = true) :
    (apx t ty = (ot t).1 ∧ ty = 3) ∨ (apx t ty = (ot t).2.1 ∧ ty = 4) ∨
      (apx t ty = (ot t).2.2 ∧ ty = 5) := by
  match ty, hi with
  | 3, _ => exact .inl ⟨rfl, rfl⟩
  | 4, _ => exact .inr (.inl ⟨rfl, rfl⟩)
  | 5, _ => exact .inr (.inr ⟨rfl, rfl⟩)

/-- The two sides at the apex `a` of the triangle `t` and its base. -/
def apS : ℕ → ℕ → ℕ × ℕ × ℕ
  | t, 3 => ((ed t).1, (ed t).2.1, (ed t).2.2)
  | t, 4 => ((ed t).1, (ed t).2.2, (ed t).2.1)
  | t, _ => ((ed t).2.1, (ed t).2.2, (ed t).1)

theorem apS_spec {c : Fin 4 → P} {t ty : ℕ} (h : HasTy c t ty) (hi : isT ty = true) :
    Dc c (apS t ty).1 = Dc c (apS t ty).2.1 ∧ Dc c (apS t ty).2.2 < Dc c (apS t ty).1 := by
  match ty, hi with
  | 3, _ => exact h
  | 4, _ => exact h
  | 5, _ => exact ⟨h.1, h.1 ▸ h.2⟩

section
variable {nx : Bool} {next : Fm → Cs → ℕ → Option ℕ} {F : Fm} {x : ℕ → ℝ} {c c' : Fin 4 → P}
  {κ : ℝ} {o : Fin 4 → Fin 4}

theorem thin_sat (A : Amb nx next F x c c' κ o) {C : Cs} (hC : Sat C x) {t ty : ℕ} (h : ty < 3)
    (ht : HasTy c t (ty + 7)) : Sat (thinC F t ty ++ C) x := by
  obtain ⟨h1, h2⟩ := (hasTy_thin h).1 ht
  refine Sat.append ?_ hC
  have e2 := rep_vma 0 3 (A.real (lab t ty).2.1) (A.real (lab t ty).1)
  refine Sat.cons (c := (0, _)) (A.rsub _ _) (show _ = (0 : ℝ) by rw [h1]; ring) ?_
  refine Sat.cons (c := (0, _)) e2 (show _ = (0 : ℝ) by rw [h2]; push_cast; ring) ?_
  intro d hd; simp at hd

/-! ## The star -/

theorem star_arcs {T : Ty} {a : ℕ} (hT : TOK c o T)
    (hf : ∀ i : Fin 4, ∃ ty < 7, ((i : ℕ), ty) ∈ T) (ha : a < 4) (hs : starAt T a = true) :
    ∃ y ∈ arcs a, Dc c y.1 ≤ Dc c y.2.1 ∧ 2 * Dc c y.1 + Dc c y.2.1 ≤ Dc c y.2.2 := by
  have key : ∀ b : Fin 4, (b : ℕ) ≠ a → ∃ ty, isT ty = true ∧ apx b ty = a ∧ HasTy c b ty := by
    intro b hb
    obtain ⟨ty, -, hm⟩ := hf b
    have h := List.all_eq_true.1 hs _ hm
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd (Nat.eq_of_beq_eq_true h) hb
    · exact ⟨ty, h1, Nat.eq_of_beq_eq_true h2, (hT _ hm).2.2.1.1⟩
  have key' : ∀ b : Fin 4, (b : ℕ) ≠ a → ∃ ty, (ty = 3 ∨ ty = 4 ∨ ty = 5) ∧ apx b ty = a ∧
      Dc c (apS b ty).1 = Dc c (apS b ty).2.1 ∧ Dc c (apS b ty).2.2 < Dc c (apS b ty).1 := by
    intro b hb
    obtain ⟨ty, h1, h2, h3⟩ := key b hb
    refine ⟨ty, ?_, h2, apS_spec h3 h1⟩
    rcases apex_facts h3 h1 with h | h | h
    · exact .inl h.2
    · exact .inr (.inl h.2)
    · exact .inr (.inr h.2)
  have conv : ∀ {p q r : ℝ} {i j k : ℕ}, arcs a = [(i, j, k), (j, i, k), (i, k, j), (k, i, j),
      (j, k, i), (k, j, i)] → Dc c i = p → Dc c j = q → Dc c k = r →
      ((p ≤ q ∧ 2 * p + q ≤ r) ∨ (q ≤ p ∧ 2 * q + p ≤ r) ∨ (p ≤ r ∧ 2 * p + r ≤ q) ∨
        (r ≤ p ∧ 2 * r + p ≤ q) ∨ (q ≤ r ∧ 2 * q + r ≤ p) ∨ (r ≤ q ∧ 2 * r + q ≤ p)) →
      ∃ y ∈ arcs a, Dc c y.1 ≤ Dc c y.2.1 ∧ 2 * Dc c y.1 + Dc c y.2.1 ≤ Dc c y.2.2 := by
    intro p q r i j k he hp hq hr h
    subst hp hq hr
    rw [he]
    rcases h with h | h | h | h | h | h
    · exact ⟨(i, j, k), by simp, h⟩
    · exact ⟨(j, i, k), by simp, h⟩
    · exact ⟨(i, k, j), by simp, h⟩
    · exact ⟨(k, i, j), by simp, h⟩
    · exact ⟨(j, k, i), by simp, h⟩
    · exact ⟨(k, j, i), by simp, h⟩
  have s01 := sq_comm' (c 0) (c 1)
  have s02 := sq_comm' (c 0) (c 2)
  have s03 := sq_comm' (c 0) (c 3)
  have s12 := sq_comm' (c 1) (c 2)
  have s13 := sq_comm' (c 1) (c 3)
  have s23 := sq_comm' (c 2) (c 3)
  match a, ha with
  | 0, _ =>
    obtain ⟨t1, h1, e1, f1, g1⟩ := key' 1 (by decide)
    obtain ⟨t2, h2, e2, f2, g2⟩ := key' 2 (by decide)
    obtain ⟨t3, h3, e3, f3, g3⟩ := key' 3 (by decide)
    refine conv (i := 3) (j := 4) (k := 5) rfl rfl rfl rfl (star_plane (a := c 0) (p := c 1)
      (q := c 2) (r := c 3) ?_ ?_ ?_ ?_ ?_)
    all_goals
      rcases h1 with rfl | rfl | rfl <;> simp [apx, ot] at e1
      rcases h2 with rfl | rfl | rfl <;> simp [apx, ot] at e2
      rcases h3 with rfl | rfl | rfl <;> simp [apx, ot] at e3
      simp only [apS, ed, Dc, Fin.isValue, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl] at f1 g1 f2 g2 f3 g3
      linarith
  | 1, _ =>
    obtain ⟨t1, h1, e1, f1, g1⟩ := key' 0 (by decide)
    obtain ⟨t2, h2, e2, f2, g2⟩ := key' 2 (by decide)
    obtain ⟨t3, h3, e3, f3, g3⟩ := key' 3 (by decide)
    refine conv (i := 1) (j := 2) (k := 5) rfl rfl rfl rfl (star_plane (a := c 1) (p := c 0)
      (q := c 2) (r := c 3) ?_ ?_ ?_ ?_ ?_)
    all_goals
      rcases h1 with rfl | rfl | rfl <;> simp [apx, ot] at e1
      rcases h2 with rfl | rfl | rfl <;> simp [apx, ot] at e2
      rcases h3 with rfl | rfl | rfl <;> simp [apx, ot] at e3
      simp only [apS, ed, Dc, Fin.isValue, Fin.val_two, Fin.val_zero,
        show ((3 : Fin 4) : ℕ) = 3 from rfl] at f1 g1 f2 g2 f3 g3
      linarith
  | 2, _ =>
    obtain ⟨t1, h1, e1, f1, g1⟩ := key' 0 (by decide)
    obtain ⟨t2, h2, e2, f2, g2⟩ := key' 1 (by decide)
    obtain ⟨t3, h3, e3, f3, g3⟩ := key' 3 (by decide)
    refine conv (i := 0) (j := 2) (k := 4) rfl rfl rfl rfl (star_plane (a := c 2) (p := c 0)
      (q := c 1) (r := c 3) ?_ ?_ ?_ ?_ ?_)
    all_goals
      rcases h1 with rfl | rfl | rfl <;> simp [apx, ot] at e1
      rcases h2 with rfl | rfl | rfl <;> simp [apx, ot] at e2
      rcases h3 with rfl | rfl | rfl <;> simp [apx, ot] at e3
      simp only [apS, ed, Dc, Fin.isValue, Fin.val_one, Fin.val_zero,
        show ((3 : Fin 4) : ℕ) = 3 from rfl] at f1 g1 f2 g2 f3 g3
      linarith
  | 3, _ =>
    obtain ⟨t1, h1, e1, f1, g1⟩ := key' 0 (by decide)
    obtain ⟨t2, h2, e2, f2, g2⟩ := key' 1 (by decide)
    obtain ⟨t3, h3, e3, f3, g3⟩ := key' 2 (by decide)
    refine conv (i := 0) (j := 1) (k := 3) rfl rfl rfl rfl (star_plane (a := c 3) (p := c 0)
      (q := c 1) (r := c 2) ?_ ?_ ?_ ?_ ?_)
    all_goals
      rcases h1 with rfl | rfl | rfl <;> simp [apx, ot] at e1
      rcases h2 with rfl | rfl | rfl <;> simp [apx, ot] at e2
      rcases h3 with rfl | rfl | rfl <;> simp [apx, ot] at e3
      simp only [apS, ed, Dc, Fin.isValue, Fin.val_one, Fin.val_two, Fin.val_zero]
        at f1 g1 f2 g2 f3 g3
      linarith

theorem arc_sat (A : Amb nx next F x c c' κ o) {C : Cs} (hC : Sat C x) {y : ℕ × ℕ × ℕ}
    (h1 : Dc c y.1 ≤ Dc c y.2.1) (h2 : 2 * Dc c y.1 + Dc c y.2.1 ≤ Dc c y.2.2) :
    Sat (arcC F y ++ C) x := by
  refine Sat.append ?_ hC
  have e := rep_sub (rep_vma 0 2 (A.real y.1) (A.real y.2.2)) (A.real y.2.1)
  refine Sat.cons (c := (1, _)) (A.rsub _ _) (show (0 : ℝ) ≤ _ from
    mul_nonneg A.pos.le (sub_nonneg.2 h1)) ?_
  refine Sat.cons (c := (1, _)) e (show (0 : ℝ) ≤ _ from ?_) ?_
  · have := mul_nonneg A.pos.le (sub_nonneg.2 h2)
    push_cast; linarith
  · intro d hd; simp at hd

/-! ## The end of a round -/

theorem ok_stuck (A : Amb nx next F x c c' κ o) {Dn : Key → Prop} (C : Cs) (p : ℕ × ℕ) :
    Ok Dn (stuck F C p) (Sat C x → TyOK c p.1 p.2 → False) := by
  intro st st' e hd
  unfold stuck at e
  cases hb : Nat.blt p.2 3 with
  | false => rw [hb, Bool.cond_false] at e; simp at e
  | true =>
    rw [hb, Bool.cond_true] at e
    have h3 : p.2 < 3 := blt_iff.1 hb
    have := ok_seqL (Dn := Dn) (f := fun v st => match leaf ((2, v) :: C) st.1 with
      | none => none
      | some s => some (s, st.2)) (Q := fun v => Sat C x → ∀ y, Rep v x y → ¬ 0 < y)
      ((thin F p.1 p.2).flatMap fun v => [v, vsub (0, 0) v]) (fun v _ st st' e hd => by
        simp only at e
        split at e
        · simp at e
        · rename_i s hs
          simp only [Option.some.injEq] at e
          rw [← e]
          exact ⟨hd, fun hC y hy h0 => leaf_sound hs (hC.cons (c := (2, v)) hy h0) A.cuts⟩)
      _ _ e hd
    refine ⟨this.1, fun hC ht => ?_⟩
    have hz : ∀ v ∈ thin F p.1 p.2, ∀ y, Rep v x y → y = 0 := by
      intro v hv y hy
      have a1 := this.2 v (List.mem_flatMap.2 ⟨v, hv, by simp⟩) hC y hy
      have a2 := this.2 (vsub (0, 0) v) (List.mem_flatMap.2 ⟨v, hv, by simp⟩) hC _
        (rep_sub (rep_zero x) hy)
      linarith [not_lt.1 a1, not_lt.1 a2]
    refine ht.2 h3 ((hasTy_thin h3).2 ?_)
    have b1 := hz _ (by simp [thin]) _ (A.rsub (lab p.1 p.2).2.1 (lab p.1 p.2).2.2)
    have b2 := hz _ (by simp [thin]) _ (rep_vma 0 3 (A.real (lab p.1 p.2).2.1)
      (A.real (lab p.1 p.2).1))
    have hκ := A.pos.ne'
    have c1 : Dc c (lab p.1 p.2).2.1 - Dc c (lab p.1 p.2).2.2 = 0 :=
      (mul_eq_zero.1 b1).resolve_left hκ
    have c2 : Dc c (lab p.1 p.2).1 - 3 * Dc c (lab p.1 p.2).2.1 = 0 :=
      (mul_eq_zero.1 (show κ * _ = 0 by push_cast at b2; linarith)).resolve_left hκ
    exact ⟨by linarith, by linarith⟩

theorem ok_fin (A : Amb nx next F x c c' κ o) {al : ℕ → ℕ → Bool} {esc : Ty → Bool}
    (hesc : EscAt esc nx c) (hal : ∀ i : Fin 4, al i (o i) = true) {C₀ : Cs} (h0 : Sat C₀ x)
    (C : Cs) (T : Ty) :
    Ok (Dead nx c) (fin al esc next F C₀ C T)
      (Sat C x → TOK c o T ∧ Cov o T ∧ (T.map Prod.fst).Nodup → False) := by
  intro st st' e hd
  unfold fin at e
  simp only at e
  have hnf : ∀ {b : Bool}, ((Nat.beq T.length 4 && T.all fun x => Nat.blt x.2 7) && b) = true →
      TOK c o T → (T.map Prod.fst).Nodup →
      b = true ∧ ∀ i : Fin 4, ∃ ty < 7, ((i : ℕ), ty) ∈ T := by
    intro b h hT hn
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨h3, full_of_length hn (Nat.eq_of_beq_eq_true h1) (fun p hp => (hT p hp).1)
      fun p hp => blt_iff.1 (List.all_eq_true.1 h2 p hp)⟩
  cases hb : ((Nat.beq T.length 4 && T.all fun x => Nat.blt x.2 7) &&
      ((T.all fun x => Nat.beq x.2 6) || esc T)) with
  | true =>
    rw [hb, Bool.cond_true] at e
    simp only [Option.some.injEq] at e
    rw [← e]
    refine ⟨hd, fun _ ⟨hT, _, hn⟩ => ?_⟩
    obtain ⟨h1, h2⟩ := hnf hb hT hn
    rcases (Iff.of_eq (Bool.or_eq_true _ _)).1 h1 with h1 | h1
    · have h6 : ∀ i : Fin 4, HasTy c i 6 := fun i => by
        obtain ⟨ty, -, hm⟩ := h2 i
        have : ty = 6 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 h1 _ hm)
        rw [← this]; exact (hT _ hm).2.2.1.1
      have a1 : Dc c 1 = Dc c 2 ∧ Dc c 1 = Dc c 5 := h6 1
      have a2 : Dc c 0 = Dc c 2 ∧ Dc c 0 = Dc c 4 := h6 2
      have a3 : Dc c 0 = Dc c 1 ∧ Dc c 0 = Dc c 3 := h6 3
      exact no_tetra (Dc_pos A.env.inj 0 (by norm_num)) a3.1.symm a2.1.symm a3.2.symm a2.2.symm
        (by linarith [a1.2, a3.1])
    · exact hesc c' o T A.env hT h2 h1 A.live
  | false =>
    rw [hb, Bool.cond_false] at e
    split at e
    · rename_i j hj
      split at e
      · simp at e
      · rename_i p hp
        obtain ⟨d, q⟩ := ok_stuck A C p _ _ e hd
        exact ⟨d, fun hC ⟨hT, _, _⟩ => q hC (hT p (nth_mem _ _ _ hp)).2.2.1⟩
    · generalize ha : (bif starAt T 0 then 0 else bif starAt T 1 then 1 else
        bif starAt T 2 then 2 else 3) = a at e
      have ha4 : a < 4 := by
        rw [← ha]
        cases starAt T 0 <;> cases starAt T 1 <;> cases starAt T 2 <;> decide
      cases hs : ((Nat.beq T.length 4 && T.all fun x => Nat.blt x.2 7) && starAt T a) with
      | true =>
        rw [hs, Bool.cond_true] at e
        have := ok_seqL (Dn := Dead nx c) (f := fun y st => br (arcC F y ++ C)
          (kids next F C₀ (arcC F y ++ C) (keys al T)) st)
          (Q := fun y => Sat (arcC F y ++ C) x → TOK c o T ∧ Cov o T → False) (arcs a)
          (fun y _ => ok_br A.cuts ((ok_kids A h0 _).imp fun q hS ⟨hT, hcv⟩ => by
            obtain ⟨k, hk, hk'⟩ := keys_live A hT hcv hal
            exact hk' (q hS k hk))) _ _ e hd
        refine ⟨this.1, fun hC ⟨hT, hcv, hn⟩ => ?_⟩
        obtain ⟨h1, h2⟩ := hnf hs hT hn
        obtain ⟨y, hy, h3, h4⟩ := star_arcs hT h2 ha4 h1
        exact this.2 y hy (arc_sat A hC h3 h4) ⟨hT, hcv⟩
      | false =>
        rw [hs, Bool.cond_false] at e
        obtain ⟨d, q⟩ := ok_kids A h0 _ _ _ e hd
        refine ⟨d, fun hC ⟨hT, hcv, _⟩ => ?_⟩
        obtain ⟨k, hk, hk'⟩ := keys_live A hT hcv hal
        exact hk' (q hC k hk)

/-! ## The types of the triangles -/

/-- What is known when the triangles `r` are still to be classified. -/
def Todo (c : Fin 4 → P) (o : Fin 4 → Fin 4) (fl : ℕ → Bool) (r : List ℕ) (T : Ty) : Prop :=
  TOK c o T ∧ (r ++ T.map Prod.fst).Nodup ∧
    (∀ t ∈ r, t < 4 ∧ (∃ i, (o i : ℕ) = t) ∧ (fl t = false → NoThin c t)) ∧
    ∀ i, (o i : ℕ) ∈ r ∨ ∃ p ∈ T, p.1 = (o i : ℕ)

theorem Todo.push {fl : ℕ → Bool} {t : ℕ} {r : List ℕ} {T : Ty} (h : Todo c o fl (t :: r) T)
    {ty : ℕ} (hty : ty < 10) (ht : TyOK c t ty) : Todo c o fl r ((t, ty) :: T) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun p hp => ?_, ?_, fun s hs => h3 s (by simp [hs]), fun i => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨(h3 t (by simp)).1, hty, ht, (h3 t (by simp)).2.1⟩
    · exact h1 p hp
  · rw [List.map_cons]; exact (List.perm_middle.nodup_iff).2 h2
  · rcases h4 i with h | ⟨p, hp, he⟩
    · rcases List.mem_cons.1 h with h | h
      · exact .inr ⟨(t, ty), by simp, h.symm⟩
      · exact .inl h
    · exact .inr ⟨p, by simp [hp], he⟩

theorem ok_setT (A : Amb nx next F x c c' κ o) {Dn : Key → Prop} {fl : ℕ → Bool} {t : ℕ}
    {r : List ℕ} {ty : ℕ} (hty : ty < 7) {T : Ty} {go : Cs → Kn → Ty → St → Option St}
    (hgo : ∀ C K T, Ok Dn (go C K T) (Sat C x → KOK K c ∧ Todo c o fl r T → False))
    (C : Cs) (K : Kn) :
    Ok Dn (setT (fl t) F t ty T go C K)
      (Sat C x → KOK K c ∧ HasTy c t ty ∧ Todo c o fl (t :: r) T → False) := by
  intro st st' e hd
  unfold setT at e
  -- the triangle is not `30°-30°-120°`
  have first : ∀ st₁, (bif coll t ty T then some st else go C K ((t, ty) :: T) st) = some st₁ →
      (∀ k ∈ st₁.2, Dn k) ∧ (Sat C x → KOK K c ∧ TyOK c t ty ∧ Todo c o fl (t :: r) T → False) := by
    intro st₁ e
    cases hc : coll t ty T with
    | true =>
      rw [hc, Bool.cond_true] at e
      simp only [Option.some.injEq] at e
      rw [← e]
      refine ⟨hd, fun _ ⟨_, ht, h1, h2, h3, h4⟩ => ?_⟩
      unfold coll at hc
      obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 hc
      rw [Bool.and_eq_true] at hpe
      have p7 : p.2 < 7 := blt_iff.1 hpe.1
      have pe := Nat.eq_of_beq_eq_true hpe.2
      obtain ⟨-, -, p3, i, hi⟩ := h1 p hp
      obtain ⟨-, ⟨j, hj⟩, -⟩ := h3 t (by simp)
      have e1 := A.env.code i (ty := p.2) (by omega) (by rw [hi]; exact p3)
      have e2 := A.env.code j (ty := ty) (by omega) (by rw [hj]; exact ht)
      rw [hi, outc_indep p7 i 0, pe, outc_indep hty 0 j, ← hj, ← e2] at e1
      have hij := A.env.inj' e1
      have : t = p.1 := by rw [← hi, ← hj, hij]
      have hn := h2
      rw [List.cons_append, List.nodup_cons] at hn
      exact hn.1 (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, this.symm⟩))
    | false =>
      rw [hc, Bool.cond_false] at e
      obtain ⟨d, q⟩ := hgo _ _ _ _ _ e hd
      exact ⟨d, fun hC ⟨hK, ht, h⟩ => q hC ⟨hK, h.push (by omega) ht⟩⟩
  split at e
  · simp at e
  · rename_i st₁ h1
    obtain ⟨d1, q1⟩ := first _ h1
    cases hb : (fl t && Nat.blt ty 3) with
    | false =>
      rw [hb, Bool.cond_false] at e
      simp only [Option.some.injEq] at e
      rw [← e]
      refine ⟨d1, fun hC ⟨hK, ht, h⟩ => q1 hC ⟨hK, ⟨ht, fun h3 => ?_⟩, h⟩⟩
      rw [Bool.and_eq_false_iff] at hb
      rcases hb with hb | hb
      · exact (h.2.2.1 t (by simp)).2.2 hb ty h3
      · rw [blt_iff.2 h3] at hb; simp at hb
    | true =>
      rw [hb, Bool.cond_true] at e
      rw [Bool.and_eq_true] at hb
      have h3 : ty < 3 := blt_iff.1 hb.2
      -- the triangle is `30°-30°-120°`
      have thn : ∀ st', br (thinC F t ty ++ C) (go (thinC F t ty ++ C)
          (((lab t ty).2.1, (lab t ty).2.2, false) :: K) ((t, ty + 7) :: T)) st₁ = some st' →
          (∀ k ∈ st'.2, Dn k) ∧ (Sat C x → KOK K c ∧ HasTy c t ty ∧
            Todo c o fl (t :: r) T → False) := by
        intro st' e
        obtain ⟨d, q⟩ := ok_br A.cuts (hgo _ _ _) _ _ e d1
        refine ⟨d, fun hC ⟨hK, ht, h⟩ => ?_⟩
        by_cases h7 : HasTy c t (ty + 7)
        · exact q (thin_sat A hC h3 h7) ⟨hK.cons ((hasTy_thin h3).1 h7).1,
            h.push (by omega) ⟨h7, fun h => absurd h (by omega)⟩⟩
        · exact q1 hC ⟨hK, ⟨ht, fun _ => h7⟩, h⟩
      split at e
      · exact thn _ e
      · exact thn _ e
      · rename_i n0 n2
        simp only [Option.some.injEq] at e
        rw [← e]
        refine ⟨d1, fun hC ⟨hK, ht, h⟩ => q1 hC ⟨hK, ⟨ht, fun _ h7 => ?_⟩, h⟩⟩
        have hr := rel_sound hK (lab t ty).2.1 (lab t ty).2.2
        rw [((hasTy_thin h3).1 h7).1] at hr
        generalize rel K (lab t ty).2.1 (lab t ty).2.2 = m at hr n0 n2
        match m, hr with
        | 0, _ => exact n0 rfl
        | 1, hr => exact lt_irrefl _ (show _ < _ from hr)
        | 2, _ => exact n2 rfl
        | _ + 3, hr => exact lt_irrefl _ (show _ < _ from hr)

theorem cls_lt (a b : ℕ) : cls a b < 7 := by
  unfold cls; split <;> norm_num

theorem cls_sound {c : Fin 4 → P} {t a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : RelR a (Dc c (ed t).1) (Dc c (ed t).2.1))
    (h2 : RelR b (Dc c (bif Nat.beq a 3 then (ed t).2.1 else (ed t).1)) (Dc c (ed t).2.2))
    (ha4 : a < 4) : HasTy c t (cls a b) := by
  unfold HasTy
  match a, b, ha, hb, ha4, h1, h2 with
  | 1, 1, _, _, _, h1, h2 => exact ⟨h1, h2⟩
  | 1, 2, _, _, _, h1, h2 => exact ⟨h2, h1⟩
  | 1, _ + 3, _, _, _, h1, h2 => exact ⟨h2, lt_trans h1 h2⟩
  | 2, 1, _, _, _, h1, h2 => exact ⟨h1, h2⟩
  | 2, 2, _, _, _, h1, h2 => exact ⟨h1, h2⟩
  | 2, _ + 3, _, _, _, h1, h2 =>
    have h1 : Dc c (ed t).1 = Dc c (ed t).2.1 := h1
    exact ⟨h2, h1 ▸ h2⟩
  | 3, 1, _, _, _, h1, h2 => exact ⟨h1, h2⟩
  | 3, 2, _, _, _, h1, h2 => exact ⟨h2, h1⟩
  | 3, _ + 3, _, _, _, h1, h2 => exact ⟨lt_trans h1 h2, h2⟩

theorem ok_types (A : Amb nx next F x c c' κ o) {Dn : Key → Prop} {fl : ℕ → Bool}
    {fn : Cs → Ty → St → Option St}
    (hfn : ∀ C T, Ok Dn (fn C T) (Sat C x → TOK c o T ∧ Cov o T ∧ (T.map Prod.fst).Nodup → False)) :
    ∀ (r : List ℕ) (C : Cs) (K : Kn) (T : Ty), Ok Dn (types fl F fn r C K T)
      (Sat C x → KOK K c ∧ Todo c o fl r T → False)
  | [], C, K, T => by
    refine (hfn C T).imp fun q hC ⟨_, h1, h2, _, h4⟩ => q hC ⟨h1, fun i => ?_, by simpa using h2⟩
    rcases h4 i with h | h
    · simp at h
    · exact h
  | t :: r, C, K, T => by
    have hset : ∀ ty < 7, ∀ C K, Ok Dn (setT (fl t) F t ty T (types fl F fn r) C K)
        (Sat C x → KOK K c ∧ HasTy c t ty ∧ Todo c o fl (t :: r) T → False) :=
      fun ty hty C K => ok_setT A hty (fun C K T => ok_types A hfn r C K T) C K
    intro st st' e hd
    rw [types] at e
    cases hb : (Nat.beq (rel K (ed t).2.2 (ed t).1) 1 && Nat.beq (rel K (ed t).2.2 (ed t).2.1) 1) with
    | true =>
      rw [hb, Bool.cond_true] at e
      rw [Bool.and_eq_true] at hb
      obtain ⟨d, q⟩ := hset 2 (by norm_num) C K _ _ e hd
      refine ⟨d, fun hC ⟨hK, h⟩ => q hC ⟨hK, ?_, h⟩⟩
      have r1 := rel_sound hK (ed t).2.2 (ed t).1
      have r2 := rel_sound hK (ed t).2.2 (ed t).2.1
      rw [Nat.eq_of_beq_eq_true hb.1] at r1
      rw [Nat.eq_of_beq_eq_true hb.2] at r2
      exact ⟨r1, r2⟩
    | false =>
      rw [hb, Bool.cond_false] at e
      refine ok_cmpF A (H := Todo c o fl (t :: r) T) ?_ C K _ _ e hd
      intro C K a
      refine (ok_cmpF A (H := a ≠ 0 ∧ a < 4 ∧ RelR a (Dc c (ed t).1) (Dc c (ed t).2.1) ∧
        Todo c o fl (t :: r) T) ?_ C K).imp
          fun q hC ⟨hK, n0, a4, h1, h⟩ => q hC ⟨hK, n0, a4, h1, h⟩
      intro C K b
      exact (hset _ (cls_lt a b) C K).imp fun q hC ⟨hK, b0, _, h2, a0, a4, h1, h⟩ =>
        q hC ⟨hK, cls_sound a0 b0 h1 h2 a4, h⟩

/-! ## One round -/

theorem facts_sound (A : Amb nx next F x c c' κ o) {C : Cs} (hC : Sat C x) : ∀ (n : ℕ) (K : Kn)
    (s : ℕ) (K' : Kn) (s' : ℕ), facts F C n K s = some (K', s') → KOK K c → KOK K' c
  | 0, K, s, K', s', h, hK => by
    simp only [facts, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact hK
  | n + 1, K, s, K', s', h, hK => by
    rw [facts] at h
    split at h
    · simp at h
    · rename_i s₁ hs
      refine facts_sound A hC n _ _ _ _ h (hK.cons ?_)
      by_contra hn
      exact leaf_sound hs (A.ge hC (not_lt.1 hn)) A.cuts

/-- The triangle `t` is `30°-30°-120°` and in use; the other triangles in use are in a list of
`sb`. -/
theorem flagged_sound (A : Amb nx next F x c c' κ o) {al : ℕ → ℕ → Bool} {fl : ℕ → Bool}
    {sb : List (List ℕ)} {esc : Ty → Bool} (hesc : EscAt esc nx c)
    (hal : ∀ i : Fin 4, al i (o i) = true) {C : Cs} (hC : Sat C x) {K : Kn} (hK : KOK K c)
    {t ty : ℕ} (ht : t < 4) (hty : ty < 3) (h7 : HasTy c t (ty + 7)) (hu : ∃ i, (o i : ℕ) = t)
    {d : List Key} (hd : ∀ k ∈ d, Dead nx c k) {s : ℕ} {st : St}
    (h : flagged al fl sb esc next F C K t ty d s = some st) {ks : List ℕ} (hks : ks ∈ sb)
    (h1 : (ks ++ [t]).Nodup)
    (h2 : ∀ t' ∈ ks, t' < 4 ∧ (∃ i, (o i : ℕ) = t') ∧ (fl t' = false → NoThin c t'))
    (h3 : ∀ i, (o i : ℕ) ∈ ks ∨ (o i : ℕ) = t) : False := by
  have hS := thin_sat A hC hty h7
  obtain ⟨g1, g2⟩ := (hasTy_thin hty).1 h7
  have hp := Dc_pos A.env.inj _ (lab_lt t ht ty hty).2.1
  have hK0 : KOK (((lab t ty).2.1, (lab t ty).2.2, false) ::
      ((lab t ty).1, (lab t ty).2.1, true) :: K) c :=
    (hK.cons (g := true) (show _ < _ by linarith)).cons (g := false) g1
  unfold flagged at h
  simp only at h
  split at h
  · simp at h
  · rename_i K' s₁ hf
    have hK' := facts_sound A hS _ _ _ _ _ hf hK0
    refine (ok_seqL (Dn := Dead nx c) sb (fun ks _ => ok_types A (fl := fl)
      (ok_fin A hesc hal hS) ks _ _ [(t, ty + 7)]) _ _ h hd).2 ks hks hS ⟨hK', ?_, ?_, h2, ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨ht, show ty + 7 < 10 by omega, ⟨h7, fun h => absurd (show ty + 7 < 3 from h) (by omega)⟩, hu⟩
    · simpa using h1
    · intro i
      rcases h3 i with h | h
      · exact .inl h
      · exact .inr ⟨(t, ty + 7), by simp, h.symm⟩

theorem used_all (A : Amb nx next F x c c' κ o) (h : ∀ i, NoThin c (o i)) :
    Function.Surjective o := by
  refine Finite.injective_iff_surjective.1 fun i j hij => ?_
  obtain ⟨ty, h1, h2⟩ := exists_ty c (o i)
  have ht : TyOK c (o i) ty := ⟨h2, fun h3 => h i ty h3⟩
  have e1 := A.env.code i (by omega) ht
  have e2 := A.env.code j (ty := ty) (by omega) (hij ▸ ht)
  rw [outc_indep h1 i j, hij, ← e2] at e1
  exact A.env.inj' e1

theorem nonflag_sound (A : Amb nx next F x c c' κ o) {esc : Ty → Bool} (hesc : EscAt esc nx c)
    {C : Cs} (hC : Sat C x) {K : Kn} (hK : KOK K c) {s s' : ℕ}
    (h : nonflag esc next F C K s = some s') (hn : ∀ i, NoThin c (o i)) : False := by
  have hs := used_all A hn
  unfold nonflag at h
  split at h
  · simp at h
  · rename_i st hst
    refine (ok_types A (Dn := Dead nx c) (fl := fun _ => false)
      (ok_fin A hesc (al := fun _ _ => true) (fun _ => rfl) hC) [0, 1, 2, 3] C K [] _ _ hst
      (by simp)).2 hC ⟨hK, by intro p hp; simp at hp, by simp, ?_, ?_⟩
    · have : ∀ t : Fin 4, (t : ℕ) < 4 ∧ (∃ i, (o i : ℕ) = t) ∧ (false = false → NoThin c t) := by
        intro t
        obtain ⟨i, hi⟩ := hs t
        exact ⟨t.2, ⟨i, by rw [hi]⟩, fun _ => hi ▸ hn i⟩
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact this 0
      · exact this 1
      · exact this 2
      · exact this 3
    · intro i
      left
      generalize o i = j
      revert j; decide

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
theorem subs_spec : ∀ (t : Fin 4) (p : Fin 4 → Bool), (∃ j, j ≠ t ∧ p j = true) →
    ∃ ks ∈ subs t, (ks ++ [(t : ℕ)]).Nodup ∧ (∀ t' ∈ ks, ∃ j : Fin 4, (j : ℕ) = t' ∧ p j = true) ∧
      ∀ j : Fin 4, p j = true → (j : ℕ) ∈ ks ∨ j = t := by decide +kernel

theorem flags_sound (A : Amb nx next F x c c' κ o) {esc : Ty → Bool} (hesc : EscAt esc nx c)
    {C : Cs} (hC : Sat C x) {K : Kn} (hK : KOK K c) : ∀ (l : List (ℕ × ℕ)) (s s' : ℕ),
    flags esc next F C K l s = some s' → ∀ (t : Fin 4) (ty : ℕ), ((t : ℕ), ty) ∈ l → ty < 3 →
    HasTy c t (ty + 7) → (∃ i, o i = t) → (∀ i, o i < t → NoThin c (o i)) → False
  | [], _, _, _, _, _, hm, _, _, _, _ => by simp at hm
  | (t₀, ty₀) :: l, s, s', h, t, ty, hm, hty, h7, hu, hlt => by
    rw [flags] at h
    have ih := fun s h hm => flags_sound A hesc hC hK l s s' h t ty hm hty h7 hu hlt
    by_cases he : ((t : ℕ), ty) = (t₀, ty₀)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨g1, g2⟩ := (hasTy_thin hty).1 h7
      have hp := Dc_pos A.env.inj _ (lab_lt t t.2 ty hty).2.1
      have r1 := rel_sound hK (lab t ty).2.1 (lab t ty).2.2
      have r2 := rel_sound hK (lab t ty).1 (lab t ty).2.1
      have r3 := rel_sound hK (lab t ty).1 (lab t ty).2.2
      have big : ∀ m a b, RelR m a b → Nat.blt 1 m = true → a ≤ b := by
        intro m a b hr hb
        match m, hr, blt_iff.1 hb with
        | 2, hr, _ => exact le_of_eq hr
        | _ + 3, hr, _ => exact le_of_lt hr
      cases hb : (Nat.beq (rel K (lab t ty).2.1 (lab t ty).2.2) 1 ||
          Nat.beq (rel K (lab t ty).2.1 (lab t ty).2.2) 3 ||
          Nat.blt 1 (rel K (lab t ty).1 (lab t ty).2.1) ||
          Nat.blt 1 (rel K (lab t ty).1 (lab t ty).2.2)) with
      | true =>
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hb
        rcases hb with ((hb | hb) | hb) | hb
        · rw [Nat.eq_of_beq_eq_true hb] at r1
          have r1 : Dc c (lab t ty).2.2 < Dc c (lab t ty).2.1 := r1
          linarith
        · rw [Nat.eq_of_beq_eq_true hb] at r1
          have r1 : Dc c (lab t ty).2.1 < Dc c (lab t ty).2.2 := r1
          linarith
        · linarith [big _ _ _ r2 hb]
        · linarith [big _ _ _ r3 hb]
      | false =>
        rw [hb, Bool.cond_false] at h
        cases ho : odd s with
        | true =>
          rw [ho, Bool.cond_true] at h
          split at h
          · simp at h
          · rename_i s₁ hs
            exact leaf_sound hs (thin_sat A hC hty h7) A.cuts
        | false =>
          rw [ho, Bool.cond_false] at h
          split at h
          · simp at h
          · rename_i st hst
            obtain ⟨i, hi⟩ := hu
            obtain ⟨ks, k1, k2, k3, k4⟩ := subs_spec t (fun j => decide (∃ i, o i = j))
              ⟨o t, A.env.om t, by simp⟩
            refine flagged_sound A hesc (fun _ => rfl) hC hK t.2 hty h7 ⟨i, by rw [hi]⟩
              (by simp) hst k1 k2 (fun t' ht' => ?_) (fun i => ?_)
            · obtain ⟨j, rfl, hj⟩ := k3 t' ht'
              obtain ⟨i, rfl⟩ := of_decide_eq_true hj
              refine ⟨(o i).2, ⟨i, rfl⟩, fun hf => hlt i ?_⟩
              by_contra hn
              rw [Nat.ble_eq_true_of_le (not_lt.1 hn)] at hf
              simp at hf
            · rcases k4 (o i) (by simp) with h | h
              · exact .inl h
              · exact .inr (by rw [h])
    · have hm' : ((t : ℕ), ty) ∈ l := (List.mem_cons.1 hm).resolve_left he
      generalize (Nat.beq (rel K (lab t₀ ty₀).2.1 (lab t₀ ty₀).2.2) 1 ||
          Nat.beq (rel K (lab t₀ ty₀).2.1 (lab t₀ ty₀).2.2) 3 ||
          Nat.blt 1 (rel K (lab t₀ ty₀).1 (lab t₀ ty₀).2.1) ||
          Nat.blt 1 (rel K (lab t₀ ty₀).1 (lab t₀ ty₀).2.2)) = b at h
      cases b with
      | true => rw [Bool.cond_true] at h; exact ih _ h hm'
      | false =>
        rw [Bool.cond_false] at h
        cases ho : odd s with
        | true =>
          rw [ho, Bool.cond_true] at h
          split at h
          · simp at h
          · exact ih _ h hm'
        | false =>
          rw [ho, Bool.cond_false] at h
          split at h
          · simp at h
          · exact ih _ h hm'

end

theorem step_sound {nx : Bool} {next : Fm → Cs → ℕ → Option ℕ} (hns : NS nx next)
    {esc : Ty → Bool} {F : Fm} {C : Cs} {s s' : ℕ} {x : ℕ → ℝ} {c : Fin 4 → P} {κ : ℝ}
    (hesc : EscAt esc nx c) (h : step nx esc next F C s = some s') (hκ : 0 < κ)
    (hr : RealF F x c κ) (hC : Sat C x) (hcu : Sat cuts x) : ¬ Live nx c := by
  intro hl
  obtain ⟨c', o, hE, hl'⟩ := hl.step
  have A : Amb nx next F x c c' κ o := ⟨hns, hκ, hr, hcu, hE, hl'⟩
  unfold step at h
  split at h
  · simp at h
  · rename_i K s₁ hf
    have hK := facts_sound A hC _ _ _ _ _ hf (by intro e he; simp at he)
    split at h
    · simp at h
    · rename_i s₂ hs
      refine nonflag_sound A hesc hC hK h ?_
      cases nx with
      | true => exact hE.nt rfl
      | false =>
        rw [Bool.cond_false] at hs
        have key : ∀ n : ℕ, ∀ i, (o i : ℕ) = n → NoThin c (o i) := by
          intro n
          induction n using Nat.strong_induction_on with
          | _ n ih =>
            intro i hi ty hty h7
            refine flags_sound A hesc hC hK pairs _ _ hs (o i) ty ?_ hty h7 ⟨i, rfl⟩
              fun j hj => ih _ (hi ▸ hj) j rfl
            generalize o i = t
            clear h7
            revert t; revert ty; decide
        exact fun i => key _ i rfl

theorem tree_sound {nx : Bool} {esc : Ty → Bool} (hesc : ∀ c, EscAt esc nx c) :
    ∀ n, NS nx (tree nx esc n)
  | 0 => fun _ _ _ _ _ _ _ h => by simp [tree] at h
  | n + 1 => fun _ _ _ _ _ c _ h hκ hr hC hcu =>
    step_sound (tree_sound hesc n) (hesc c) h hκ hr hC hcu

theorem noEsc_at (nx : Bool) (c : Fin 4 → P) : EscAt noEsc nx c :=
  fun _ _ _ _ _ _ h => by simp [noEsc] at h

end MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid
