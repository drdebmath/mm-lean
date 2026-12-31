module

public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.Tree

@[expose] public section

/-!
# Soundness of the certificate checker (hub task 6082): the end of one round
-/

namespace MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

open MobilityMatters.Plane (P)

/-! ## The setting of one round -/

/-- The function `next` accepts only constraints without an infinite run. -/
def NS (nx : Bool) (next : Fm → Cs → ℕ → Option ℕ) : Prop :=
  ∀ (F : Fm) (C : Cs) (s s' : ℕ) (x : ℕ → ℝ) (c : Fin 4 → P) (κ : ℝ), next F C s = some s' →
    0 < κ → RealF F x c κ → Sat C x → Sat cuts x → ¬ Live nx c

/-- One round from `c` to `c'`; `F` are the forms of `c`. -/
structure Amb (nx : Bool) (next : Fm → Cs → ℕ → Option ℕ) (F : Fm) (x : ℕ → ℝ) (c c' : Fin 4 → P)
    (κ : ℝ) (o : Fin 4 → Fin 4) : Prop where
  ns : NS nx next
  pos : 0 < κ
  real : RealF F x c κ
  cuts : Sat cuts x
  env : Env nx c c' o
  live : Live nx c'

/-- `f` keeps the property `Dn` of the stored sets, and its success implies `Q`. -/
def Ok (Dn : Key → Prop) (f : St → Option St) (Q : Prop) : Prop :=
  ∀ st st', f st = some st' → (∀ k ∈ st.2, Dn k) → (∀ k ∈ st'.2, Dn k) ∧ Q

theorem Ok.imp {Dn : Key → Prop} {f : St → Option St} {Q Q' : Prop} (h : Ok Dn f Q) (hq : Q → Q') :
    Ok Dn f Q' := fun st st' e hd => ⟨(h st st' e hd).1, hq (h st st' e hd).2⟩

theorem ok_some {Dn : Key → Prop} {Q : Prop} (h : Q) : Ok Dn (fun st => some st) Q := by
  intro st st' e hd
  simp only [Option.some.injEq] at e
  rw [← e]; exact ⟨hd, h⟩

theorem ok_seqL {α : Type} {Dn : Key → Prop} {f : α → St → Option St} {Q : α → Prop} :
    ∀ l : List α, (∀ a ∈ l, Ok Dn (f a) (Q a)) → Ok Dn (seqL f l) (∀ a ∈ l, Q a)
  | [], _ => ok_some (by simp)
  | a :: l, h => by
    intro st st' e hd
    rw [seqL] at e
    split at e
    · simp at e
    · rename_i st₁ h1
      obtain ⟨d1, q1⟩ := h a (by simp) _ _ h1 hd
      obtain ⟨d2, q2⟩ := ok_seqL l (fun b hb => h b (by simp [hb])) _ _ e d1
      exact ⟨d2, by simpa using ⟨q1, q2⟩⟩

theorem ok_br {Dn : Key → Prop} {D : Cs} {f : St → Option St} {x : ℕ → ℝ} (hc : Sat cuts x)
    {H : Prop} (h : Ok Dn f (Sat D x → H → False)) : Ok Dn (br D f) (Sat D x → H → False) := by
  intro st st' e hd
  unfold br at e
  cases ho : odd st.1 with
  | true =>
    rw [ho, Bool.cond_true] at e
    split at e
    · simp at e
    · rename_i s hs
      simp only [Option.some.injEq] at e
      rw [← e]; exact ⟨hd, fun hD _ => leaf_sound hs hD hc⟩
  | false =>
    rw [ho, Bool.cond_false] at e
    exact h _ _ e hd

section
variable {nx : Bool} {next : Fm → Cs → ℕ → Option ℕ} {F : Fm} {x : ℕ → ℝ} {c c' : Fin 4 → P}
  {κ : ℝ} {o : Fin 4 → Fin 4}

theorem Amb.rsub (A : Amb nx next F x c c' κ o) (u v : ℕ) :
    Rep (vsub (fg F u) (fg F v)) x (κ * (Dc c u - Dc c v)) := by
  have := rep_sub (A.real u) (A.real v)
  rwa [← mul_sub] at this

theorem Amb.gt (A : Amb nx next F x c c' κ o) {C : Cs} (h : Sat C x) {u v : ℕ}
    (hd : Dc c v < Dc c u) : Sat ((2, vsub (fg F u) (fg F v)) :: C) x :=
  h.cons (A.rsub u v) (show 0 < _ from mul_pos A.pos (sub_pos.2 hd))

theorem Amb.eq (A : Amb nx next F x c c' κ o) {C : Cs} (h : Sat C x) {u v : ℕ}
    (hd : Dc c u = Dc c v) : Sat ((0, vsub (fg F u) (fg F v)) :: C) x :=
  h.cons (A.rsub u v) (show _ = (0 : ℝ) by rw [hd]; ring)

theorem Amb.ge (A : Amb nx next F x c c' κ o) {C : Cs} (h : Sat C x) {u v : ℕ}
    (hd : Dc c v ≤ Dc c u) : Sat ((1, vsub (fg F u) (fg F v)) :: C) x :=
  h.cons (A.rsub u v) (show 0 ≤ _ from mul_nonneg A.pos.le (sub_nonneg.2 hd))

/-! ## Known order relations -/

def RelR : ℕ → ℝ → ℝ → Prop
  | 0, _, _ => True
  | 1, a, b => b < a
  | 2, a, b => a = b
  | _ + 3, a, b => a < b

def KOK (K : Kn) (c : Fin 4 → P) : Prop :=
  ∀ e ∈ K, RelR (bif e.2.2 then 1 else 2) (Dc c e.1) (Dc c e.2.1)

theorem KOK.cons {K : Kn} {c : Fin 4 → P} {u v : ℕ} {g : Bool}
    (h : RelR (bif g then 1 else 2) (Dc c u) (Dc c v)) (hK : KOK K c) : KOK ((u, v, g) :: K) c := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact h
  · exact hK e he

theorem direct_sound {c : Fin 4 → P} (u v : ℕ) : ∀ K : Kn, KOK K c →
    RelR (direct u v K) (Dc c u) (Dc c v)
  | [], _ => trivial
  | (a, b, g) :: K, h => by
    have h0 := h (a, b, g) (by simp)
    have h1 := direct_sound u v K fun e he => h e (by simp [he])
    rw [direct]
    cases e1 : Nat.beq a u && Nat.beq b v with
    | true =>
      rw [Bool.and_eq_true] at e1
      rw [← Nat.eq_of_beq_eq_true e1.1, ← Nat.eq_of_beq_eq_true e1.2]
      exact h0
    | false =>
      cases e2 : Nat.beq a v && Nat.beq b u with
      | true =>
        rw [Bool.and_eq_true] at e2
        rw [← Nat.eq_of_beq_eq_true e2.1, ← Nat.eq_of_beq_eq_true e2.2]
        cases g with
        | true => exact h0
        | false => exact Eq.symm h0
      | false => exact h1

theorem comp_sound {a b d : ℝ} : ∀ m n : ℕ, RelR m a b → RelR n b d → RelR (comp m n) a d
  | 0, _, _, _ => trivial
  | 1, 0, _, _ => trivial
  | 1, 1, h, h' => lt_trans h' h
  | 1, 2, h, h' => by have h : b < a := h; have h' : b = d := h'; exact h' ▸ h
  | 1, _ + 3, _, _ => trivial
  | 2, 0, _, _ => trivial
  | 2, 1, h, h' => by have h : a = b := h; have h' : d < b := h'; exact h ▸ h'
  | 2, 2, h, h' => Eq.trans h h'
  | 2, 3, h, h' => by have h : a = b := h; have h' : b < d := h'; exact h ▸ h'
  | 2, _ + 4, _, _ => trivial
  | 3, 0, _, _ => trivial
  | 3, 1, _, _ => trivial
  | 3, 2, h, h' => by have h : a < b := h; have h' : b = d := h'; exact h' ▸ h
  | 3, 3, h, h' => lt_trans (show a < b from h) h'
  | 3, _ + 4, _, _ => trivial
  | _ + 4, _, _, _ => trivial

theorem via_sound {K : Kn} {c : Fin 4 → P} (hK : KOK K c) (u v : ℕ) : ∀ l : List ℕ,
    RelR (via K u v l) (Dc c u) (Dc c v)
  | [] => trivial
  | m :: l => by
    have h := comp_sound _ _ (direct_sound u m K hK) (direct_sound m v K hK)
    rw [via]
    split
    · exact via_sound hK u v l
    · rename_i r hr; rw [hr] at h; exact h

theorem rel_sound {K : Kn} {c : Fin 4 → P} (hK : KOK K c) (u v : ℕ) :
    RelR (rel K u v) (Dc c u) (Dc c v) := by
  have h := direct_sound u v K hK
  rw [rel_eq]
  split
  · exact via_sound hK u v _
  · rename_i r hr; rw [hr] at h; exact h

theorem direct_lt (u v : ℕ) : ∀ K : Kn, direct u v K < 4
  | [] => by simp [direct]
  | (a, b, g) :: K => by
    rw [direct]
    cases Nat.beq a u && Nat.beq b v <;> cases Nat.beq a v && Nat.beq b u <;> cases g <;>
      first | exact direct_lt u v K | (simp only [Bool.cond_true, Bool.cond_false]; norm_num)

theorem comp_lt (a b : ℕ) : comp a b < 4 := by unfold comp; split <;> norm_num

theorem via_lt (K : Kn) (u v : ℕ) : ∀ l : List ℕ, via K u v l < 4
  | [] => by simp [via]
  | m :: l => by
    have h := comp_lt (direct u m K) (direct m v K)
    rw [via]
    split
    · exact via_lt K u v l
    · rename_i r hr; rw [hr] at h; exact h

theorem rel_lt (K : Kn) (u v : ℕ) : rel K u v < 4 := by
  have h := direct_lt u v K
  rw [rel_eq]
  split
  · exact via_lt K u v _
  · rename_i r hr; rw [hr] at h; exact h

theorem ok_cmpF (A : Amb nx next F x c c' κ o) {Dn : Key → Prop} {u v : ℕ} {H : Prop}
    {f : Cs → Kn → ℕ → St → Option St}
    (hf : ∀ C K r, Ok Dn (f C K r) (Sat C x → KOK K c ∧ r ≠ 0 ∧ r < 4 ∧ RelR r (Dc c u) (Dc c v) ∧ H →
      False)) (C : Cs) (K : Kn) :
    Ok Dn (cmpF F C K u v f) (Sat C x → KOK K c ∧ H → False) := by
  intro st st' e hd
  unfold cmpF at e
  split at e
  · simp only at e
    split at e
    · simp at e
    · rename_i st₁ h1
      split at e
      · simp at e
      · rename_i st₂ h2
        obtain ⟨d1, q1⟩ := ok_br A.cuts (hf _ _ _) _ _ h1 hd
        obtain ⟨d2, q2⟩ := ok_br A.cuts (hf _ _ _) _ _ h2 d1
        obtain ⟨d3, q3⟩ := ok_br A.cuts (hf _ _ _) _ _ e d2
        refine ⟨d3, fun hC ⟨hK, h⟩ => ?_⟩
        rcases lt_trichotomy (Dc c u) (Dc c v) with g | g | g
        · exact q3 (A.gt hC g) ⟨hK.cons g, by simp, by simp, g, h⟩
        · exact q2 (A.eq hC g) ⟨hK.cons g, by simp, by simp, g, h⟩
        · exact q1 (A.gt hC g) ⟨hK.cons g, by simp, by simp, g, h⟩
  · rename_i r hr
    obtain ⟨d, q⟩ := hf _ _ _ _ _ e hd
    refine ⟨d, fun hC ⟨hK, h⟩ => q hC ⟨hK, by simp, ?_, ?_, h⟩⟩
    · have := rel_lt K u v
      rw [hr] at this; exact this
    have := rel_sound hK u v
    rw [hr] at this; exact this

/-! ## Sets of destinations -/

theorem getD_lt {α : Type} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD, h]


theorem keq_iff : ∀ k l : Key, keq k l = true ↔ k = l
  | [], [] => by simp [keq]
  | [], _ :: _ => by simp [keq]
  | _ :: _, [] => by simp [keq]
  | a :: k, b :: l => by
    rw [keq, Bool.and_eq_true, keq_iff k l, List.cons.injEq]
    exact and_congr_left' ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem mem_iff (k : Key) : ∀ l : List Key, mem k l = true → k ∈ l
  | [], h => by simp [mem] at h
  | a :: l, h => by
    have h : ((Nat.beq (code k) (code a) && keq k a) || mem k l) = true := h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [(keq_iff k a).1 h.2]; simp
    · exact List.mem_cons_of_mem _ (mem_iff k l h)

theorem mem_dedup {k : Key} : ∀ (l acc : List Key), k ∈ l ∨ k ∈ acc → k ∈ dedup l acc
  | [], _, h => by simpa [dedup] using h
  | a :: l, acc, h => by
    rw [dedup]
    cases hm : mem a acc with
    | true =>
      refine mem_dedup l acc ?_
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (mem_iff _ _ hm)
        · exact .inl h
      · exact .inr h
    | false =>
      refine mem_dedup l _ ?_
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (by simp)
        · exact .inl h
      · exact .inr (by simp [h])

theorem ins_perm (a : ℕ) : ∀ l : List ℕ, (ins a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    rw [ins]
    cases Nat.ble a b with
    | true => exact List.Perm.refl _
    | false => exact ((ins_perm a l).cons b).trans (List.Perm.swap a b l)

theorem srt_perm : ∀ l : List ℕ, (srt l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (ins_perm a _).trans ((srt_perm l).cons a)

/-- No infinite run from the set of destinations `k`. -/
def Dead (nx : Bool) (c : Fin 4 → P) (k : Key) : Prop := okKey k → ¬ Live nx (cfg c k)

theorem Dc_pos {d : Fin 4 → P} (h : Function.Injective d) : ∀ i < 6, 0 < Dc d i := by
  have hpos : ∀ u v : Fin 4, u ≠ v → 0 < sq (d u) (d v) := fun u v huv => by
    rw [sq_eq]; exact pow_pos (dist_pos.2 fun e => huv (h e)) 2
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact hpos _ _ (by decide)

theorem posC_sat {G : Fm} {d : Fin 4 → P} {μ : ℝ} (hμ : 0 < μ) (hG : RealF G x d μ)
    (hl : G.length = 6) (h : Function.Injective d) : Sat (posC G) x := by
  intro e he
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  refine ⟨_, ?_, show 0 < μ * Dc d i from mul_pos hμ (Dc_pos h i (hl ▸ hi))⟩
  have := hG i
  rwa [fg, getD_lt _ _ hi] at this

theorem node_sound (hns : NS nx next) (hκ : 0 < κ) (hr : RealF F x c κ) (hcu : Sat cuts x)
    {C : Cs} {k : Key} {s s' : ℕ} (h : node next F C k s = some s') (hC : Sat C x) :
    Dead nx c k := by
  intro hk hl
  have hr' := nextF_real hr hk
  have hκ' : 0 < κ * 14400 := by positivity
  have hS := (posC_sat hκ' hr' rfl hl.inj).append hC
  unfold node at h
  rw [forceF_eq] at h
  cases ho : odd s with
  | true =>
    rw [ho, Bool.cond_true] at h
    generalize nextF F k = F' at *
    exact leaf_sound h hS hcu
  | false =>
    rw [ho, Bool.cond_false] at h
    generalize nextF F k = F' at *
    exact hns _ _ _ _ _ _ _ h hκ' hr' hS hcu hl

theorem ok_kidsG {Dn : Key → Prop} {n₀ n₁ : Key → ℕ → Option ℕ} {H : Prop}
    (h₀ : ∀ k s s', n₀ k s = some s' → Dn k) (h₁ : ∀ k s s', n₁ k s = some s' → H → Dn k) :
    ∀ l : List Key, Ok Dn (kidsG n₀ n₁ l) (H → ∀ k ∈ l, Dn k)
  | [] => ok_some (by simp)
  | k :: l => by
    intro st st' e hd
    rw [kidsG] at e
    cases hm : mem k st.2 with
    | true =>
      rw [hm, Bool.cond_true] at e
      obtain ⟨d, q⟩ := ok_kidsG h₀ h₁ l _ _ e hd
      exact ⟨d, fun hC => by simpa using ⟨hd k (mem_iff _ _ hm), q hC⟩⟩
    | false =>
      rw [hm, Bool.cond_false] at e
      cases ho : odd st.1 with
      | true =>
        rw [ho, Bool.cond_true] at e
        split at e
        · simp at e
        · rename_i s hs
          obtain ⟨d, q⟩ := ok_kidsG h₀ h₁ l _ _ e (by simpa using ⟨h₀ _ _ _ hs, hd⟩)
          exact ⟨d, fun hC => by simpa using ⟨h₀ _ _ _ hs, q hC⟩⟩
      | false =>
        rw [ho, Bool.cond_false] at e
        split at e
        · simp at e
        · rename_i s hs
          obtain ⟨d, q⟩ := ok_kidsG h₀ h₁ l _ _ e hd
          exact ⟨d, fun hC => by simpa using ⟨h₁ _ _ _ hs hC, q hC⟩⟩

theorem ok_kids (A : Amb nx next F x c c' κ o) {C₀ C : Cs} (h0 : Sat C₀ x) (l : List Key) :
    Ok (Dead nx c) (kids next F C₀ C l) (Sat C x → ∀ k ∈ l, Dead nx c k) :=
  ok_kidsG (fun _ _ _ h => node_sound A.ns A.pos A.real A.cuts h h0)
    (fun _ _ _ h hC => node_sound A.ns A.pos A.real A.cuts h hC) l

/-! ## The triangles in use -/

/-- `T` lists triangles in use with their types. -/
def TOK (c : Fin 4 → P) (o : Fin 4 → Fin 4) (T : Ty) : Prop :=
  ∀ p ∈ T, p.1 < 4 ∧ p.2 < 10 ∧ TyOK c p.1 p.2 ∧ ∃ i, (o i : ℕ) = p.1

/-- Every triangle in use is in `T`. -/
def Cov (o : Fin 4 → Fin 4) (T : Ty) : Prop := ∀ i, ∃ p ∈ T, p.1 = (o i : ℕ)

theorem outs_mem {al : ℕ → ℕ → Bool} {T : Ty} {i : ℕ} {r : List ℕ} {cur : List (ℕ × ℕ)}
    {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ T) (h1 : p.1 ≠ i) (h2 : al i p.1 = true)
    (h3 : ∀ y ∈ cur, y.2 ≠ outc i p.1 p.2)
    (h : l ∈ outs al T r ((p.1, outc i p.1 p.2) :: cur)) : l ∈ outs al T (i :: r) cur := by
  rw [outs, List.mem_flatMap]
  refine ⟨p, hp, ?_⟩
  have e1 : (Nat.beq p.1 i || !al i p.1) = false := by
    rw [h2]
    cases hb : Nat.beq p.1 i with
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) h1
    | false => rfl
  have e2 : (cur.any fun y => Nat.beq y.2 (outc i p.1 p.2)) = false := by
    rw [List.any_eq_false]
    intro y hy hb
    exact h3 y hy (Nat.eq_of_beq_eq_true hb)
  rw [e1, Bool.cond_false]
  simp only
  rw [e2, Bool.cond_false]
  exact h

theorem keys_live (A : Amb nx next F x c c' κ o) {al : ℕ → ℕ → Bool} {T : Ty} (hT : TOK c o T)
    (hc : Cov o T) (hal : ∀ i : Fin 4, al i (o i) = true) : ∃ k ∈ keys al T, ¬ Dead nx c k := by
  choose p hp hpo using hc
  have hcode : ∀ i, c' i = pt c (outc i (p i).1 (p i).2) := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := hT _ (hp i)
    rw [hpo i] at h3 ⊢
    exact A.env.code i h2 h3
  have hne : ∀ i j : Fin 4, i ≠ j → outc i (p i).1 (p i).2 ≠ outc j (p j).1 (p j).2 :=
    fun i j hij e => hij (A.env.inj' (by rw [hcode i, hcode j, e]))
  have hok : ∀ i : Fin 4, okc (outc i (p i).1 (p i).2) := fun i => by
    rw [hpo i]; exact okc_outc _ _ _ (hT _ (hp i)).2.1
  have h1 : ∀ i : Fin 4, (p i).1 ≠ i := fun i e =>
    A.env.om i (Fin.ext (by rw [← hpo i, e]))
  have h2 : ∀ i : Fin 4, al i (p i).1 = true := fun i => by rw [hpo i]; exact hal i
  set l : List (ℕ × ℕ) := [((p 3).1, outc 3 (p 3).1 (p 3).2), ((p 2).1, outc 2 (p 2).1 (p 2).2),
    ((p 1).1, outc 1 (p 1).1 (p 1).2), ((p 0).1, outc 0 (p 0).1 (p 0).2)] with hl
  have hm : l ∈ outs al T [0, 1, 2, 3] [] := by
    refine outs_mem (hp 0) (h1 0) (h2 0) (by simp) ?_
    refine outs_mem (hp 1) (h1 1) (h2 1) ?_ ?_
    · simpa using hne 0 1 (by decide)
    refine outs_mem (hp 2) (h1 2) (h2 2) ?_ ?_
    · simpa using ⟨hne 1 2 (by decide), hne 0 2 (by decide)⟩
    refine outs_mem (hp 3) (h1 3) (h2 3) ?_ ?_
    · simpa using ⟨hne 2 3 (by decide), hne 1 3 (by decide), hne 0 3 (by decide)⟩
    simp [outs, hl]
  have hper := srt_perm (l.map Prod.snd)
  refine ⟨srt (l.map Prod.snd), ?_, ?_⟩
  · refine mem_dedup _ _ (.inl (List.mem_map.2 ⟨l, ?_, rfl⟩))
    refine List.mem_filter.2 ⟨hm, ?_⟩
    rw [List.all_eq_true]
    intro q hq
    rw [List.any_eq_true]
    obtain ⟨-, -, -, i, hi⟩ := hT q hq
    refine ⟨((p i).1, outc i (p i).1 (p i).2), ?_, ?_⟩
    · fin_cases i <;> simp [hl]
    · rw [← hi, hpo i]; exact Nat.beq_refl _
  · generalize srt (l.map Prod.snd) = k at hper
    have hlen : k.length = 4 := by rw [hper.length_eq]; simp [hl]
    have hmem : ∀ n, n ∈ k ↔ ∃ j : Fin 4, n = outc j (p j).1 (p j).2 := by
      intro n
      rw [hper.mem_iff, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
      simp only [hl, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | h | h | h)
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl h))
        · exact .inr (.inl h)
        · exact .inl h
      · rintro (h | h | h | h)
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl h))
        · exact .inr (.inl h)
        · exact .inl h
    have hget : ∀ i : Fin 4, k.getD i 0 ∈ k := fun i => by
      have hi : (i : ℕ) < k.length := by rw [hlen]; exact i.2
      rw [getD_lt _ _ hi]; exact List.getElem_mem hi
    intro hD
    refine hD (fun i => ?_) (A.live.range (fun i => ?_) fun j => ?_)
    · obtain ⟨j, hj⟩ := (hmem _).1 (hget i)
      rw [hj]; exact hok j
    · obtain ⟨j, hj⟩ := (hmem _).1 (hget i)
      exact ⟨j, by rw [hcode j, ← hj]; rfl⟩
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((hmem _).2 ⟨j, rfl⟩)
      refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
      rw [hcode j, ← he]
      simp only [cfg]
      rw [getD_lt _ _ hi]

end

end MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid
