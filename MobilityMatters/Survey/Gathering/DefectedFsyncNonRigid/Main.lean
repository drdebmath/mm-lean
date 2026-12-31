module

public import MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid.Kite

@[expose] public section

/-!
# Four points do not stay four points (hub task 6082)
-/

namespace MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid

open MobilityMatters.Plane (P)

/-- The certificates of the seven roots. -/
structure Certs : Prop where
  k0 : ∃ s, chkK0 s = true
  k : ∃ s, chkK s = true
  a : ∃ s, chkA s = true
  rel1 : ∀ k ∈ keysB1, ∃ s, relB1 k s = true
  b1 : ∀ ks ∈ subs 3, ∃ s, chkB1 keysB1 [ks] s = true
  rel2 : ∀ k ∈ keysB2, ∃ s, relB2 k s = true
  b2 : ∀ ks ∈ subs 3, ∃ s, chkB2 keysB2 [ks] s = true
  b3 : ∃ s, chkB3 s = true

variable {c c' : Fin 4 → P} {o : Fin 4 → Fin 4}

theorem Certs.esc (H : Certs) (nx : Bool) (c : Fin 4 → P) : EscAt escKite nx c := by
  obtain ⟨s₀, h₀⟩ := H.k0
  obtain ⟨s, h⟩ := H.k
  exact escKite_at h₀ h nx c

theorem Certs.amb (H : Certs) (hE : Env false c c' o) (hl : Live false c') :
    Amb false next0 F0 (Dc c) c c' 1 o :=
  ⟨tree_sound (H.esc false) 9, one_pos, F0_real c, cuts_sat c, hE, hl⟩

/-- Robot `3` sees a `30°-30°-120°` triangle with the longest side `01`; its use by the robots
`0, 1, 2` is described by `al`. -/
theorem thin_round (H : Certs) (hE : Env false c c' o) (hl : Live false c') (h7 : HasTy c 3 7)
    {al : ℕ → ℕ → Bool} (hal : ∀ i : Fin 4, al i (o i) = true) (hu : ∃ i, o i = 3) {C : Cs}
    (hC : Sat C (Dc c)) {d : List Key} (hd : ∀ k ∈ d, Dead false c k)
    (hc : ∀ ks ∈ subs 3, ∃ sb s, ks ∈ sb ∧
      isSome (flagged al (fun _ => true) sb escKite next0 F0 C [] 3 0 d s) = true) : False := by
  have A := H.amb hE hl
  obtain ⟨ks, k1, k2, k3, k4⟩ := subs_spec 3 (fun j => decide (∃ i, o i = j))
    ⟨o 3, hE.om 3, by simp⟩
  obtain ⟨sb, s, hsb, hs⟩ := hc ks k1
  obtain ⟨st, hst⟩ := isSome_iff hs
  obtain ⟨i, hi⟩ := hu
  refine flagged_sound A (H.esc false c) hal hC (K := []) (by intro e he; simp at he)
    (by norm_num) (by norm_num) h7 ⟨i, by rw [hi]; rfl⟩ hd hst hsb k2 (fun t' ht' => ?_)
    (fun i => ?_)
  · obtain ⟨j, rfl, hj⟩ := k3 t' ht'
    obtain ⟨i, rfl⟩ := of_decide_eq_true hj
    exact ⟨(o i).2, ⟨i, rfl⟩, fun hf => by simp at hf⟩
  · rcases k4 (o i) (by simp) with h | h
    · exact .inl h
    · exact .inr (by rw [h]; rfl)

/-- Both base robots use the thin triangle. -/
theorem thin_both (H : Certs) (hE : Env false c c' o) (hl : Live false c') (h7 : HasTy c 3 7)
    (h0 : o 0 = 3) (h1 : o 1 = 3) (h24 : Dc c 2 ≤ Dc c 4) : False := by
  have A := H.amb hE hl
  have hC : Sat rootB1 (Dc c) := (posC0 hE.inj).cons (c := (1, _)) (df_rep c 4 2)
    (show (0 : ℝ) ≤ _ by linarith)
  refine thin_round H hE hl h7 (al := al1) (fun i => ?_) ⟨0, h0⟩ hC (d := keysB1) (fun k hk => ?_)
    fun ks hks => ?_
  · fin_cases i
    · simp only [Fin.zero_eta, h0]; decide
    · simp only [Fin.mk_one, h1]; decide
    · rfl
    · rfl
  · obtain ⟨s, hs⟩ := H.rel1 k hk
    obtain ⟨s', hs⟩ := isSome_iff hs
    exact node_sound A.ns A.pos A.real A.cuts hs (thin_sat A hC (t := 3) (ty := 0) (by norm_num) h7)
  · obtain ⟨s, hs⟩ := H.b1 ks hks
    exact ⟨[ks], s, by simp, hs⟩

/-- Only the base robot `0` uses the thin triangle. -/
theorem thin_one (H : Certs) (hE : Env false c c' o) (hl : Live false c') (h7 : HasTy c 3 7)
    (h0 : o 0 = 3) (h1 : o 1 ≠ 3) : False := by
  have A := H.amb hE hl
  refine thin_round H hE hl h7 (al := al2) (fun i => ?_) ⟨0, h0⟩ (posC0 hE.inj) (d := keysB2)
    (fun k hk => ?_) fun ks hks => ?_
  · fin_cases i
    · simp only [Fin.zero_eta, h0]; decide
    · simp only [Fin.mk_one]
      generalize o 1 = t at h1
      revert t; decide
    · rfl
    · rfl
  · obtain ⟨s, hs⟩ := H.rel2 k hk
    obtain ⟨s', hs⟩ := isSome_iff hs
    exact node_sound A.ns A.pos A.real A.cuts hs (thin_sat A (posC0 hE.inj) (t := 3) (ty := 0) (by norm_num) h7)
  · obtain ⟨s, hs⟩ := H.b2 ks hks
    exact ⟨[ks], s, by simp, hs⟩

/-- Only the apex robot `2` uses the thin triangle. -/
theorem thin_apex (H : Certs) (hE : Env false c c' o) (hl : Live false c') (h7 : HasTy c 3 7)
    (h0 : o 0 ≠ 3) (h1 : o 1 ≠ 3) (h2 : o 2 = 3) : False := by
  refine thin_round H hE hl h7 (al := al3) (fun i => ?_) ⟨2, h2⟩ (posC0 hE.inj) (d := [])
    (by simp) fun ks hks => ?_
  · have h3 := hE.om 3
    fin_cases i
    · simp only [Fin.zero_eta]; generalize o 0 = t at h0; revert t; decide
    · simp only [Fin.mk_one]; generalize o 1 = t at h1; revert t; decide
    · simp only [Fin.reduceFinMk, h2]; decide
    · simp only [Fin.reduceFinMk]; generalize o 3 = t at h3; revert t; decide
  · obtain ⟨s, hs⟩ := H.b3
    exact ⟨subs 3, s, hks, hs⟩

/-- A swap of the base robots. -/
theorem swap01 : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 :=
  exists_perm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **No robot uses a `30°-30°-120°` triangle.** -/
theorem thin_unused (H : Certs) (hE : Env false c c' o) (hl : Live false c') :
    ∀ i, NoThin c (o i) := by
  -- the thin triangle is `012` with the longest side `01`
  have base : ∀ {c c' : Fin 4 → P} {o : Fin 4 → Fin 4}, Env false c c' o → Live false c' →
      HasTy c 3 7 → (∃ i, o i = 3) → False := by
    intro c c' o hE hl h7 ⟨i, hi⟩
    obtain ⟨σ, s0, s1, s2, s3⟩ := swap01
    have s3' : σ.symm 3 = 3 := (Equiv.symm_apply_eq σ).2 s3.symm
    have h7' : HasTy (c ∘ σ) 3 7 := by
      obtain ⟨g1, g2⟩ : Dc c 1 = Dc c 3 ∧ Dc c 0 = 3 * Dc c 1 := h7
      have a1 : Dc (c ∘ σ) 0 = Dc c 0 := by
        simp only [Dc, Function.comp, s0, s1]; exact sq_comm' _ _
      have a2 : Dc (c ∘ σ) 1 = Dc c 3 := by simp only [Dc, Function.comp, s0, s2]
      have a3 : Dc (c ∘ σ) 3 = Dc c 1 := by simp only [Dc, Function.comp, s1, s2]
      show Dc (c ∘ σ) 1 = Dc (c ∘ σ) 3 ∧ Dc (c ∘ σ) 0 = 3 * Dc (c ∘ σ) 1
      rw [a1, a2, a3]; exact ⟨g1.symm, by rw [g2, g1]⟩
    have hE' := hE.perm σ
    have hl' := hl.perm σ
    by_cases h0 : o 0 = 3
    · by_cases h1 : o 1 = 3
      · rcases le_total (Dc c 2) (Dc c 4) with h | h
        · exact thin_both H hE hl h7 h0 h1 h
        · refine thin_both H hE' hl' h7' (by simp only [s0, h1, s3']) (by simp only [s1, h0, s3']) ?_
          simp only [Dc, Function.comp, s0, s1, s3]; exact h
      · exact thin_one H hE hl h7 h0 h1
    · by_cases h1 : o 1 = 3
      · refine thin_one H hE' hl' h7' (by simp only [s0, h1, s3']) ?_
        simp only [s1]
        exact fun e => h0 (by rw [(Equiv.symm_apply_eq σ).1 e, s3])
      · refine thin_apex H hE hl h7 h0 h1 ?_
        have h3 := hE.om 3
        fin_cases i
        · exact absurd hi h0
        · exact absurd hi h1
        · exact hi
        · exact absurd hi h3
  intro i
  refine (noThin_iff c (o i)).2 fun u v w h1 h2 h3 h4 h5 h6 ⟨e1, e2⟩ => ?_
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm h4 h5 h1 h6 h2 h3
  refine base (hE.perm σ) (hl.perm σ) ?_ ⟨σ.symm i, by simp [← s3]⟩
  show Dc (c ∘ σ) 1 = Dc (c ∘ σ) 3 ∧ Dc (c ∘ σ) 0 = 3 * Dc (c ∘ σ) 1
  simp only [Dc, Function.comp, s0, s1, s2]
  exact ⟨e1, e2⟩

/-- Without `30°-30°-120°` triangles there is no infinite run. -/
theorem no_live_nx (H : Certs) (c : Fin 4 → P) : ¬ Live true c := by
  intro hl
  obtain ⟨⟨u, v⟩, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 × Fin 4))
    (fun p => sq (c p.1) (c p.2)) ⟨(0, 0), Finset.mem_univ _⟩
  have hm : ∀ a b, sq (c a) (c b) ≤ sq (c u) (c v) := fun a b => hm (a, b) (Finset.mem_univ _)
  have huv : u ≠ v := by
    rintro rfl
    have h1 := hm 0 1
    have h2 := Dc_pos hl.inj 0 (by norm_num)
    rw [sq_self] at h1
    exact absurd h2 (not_lt.2 h1)
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := others u v huv
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm huv h1.symm h2.symm h4.symm h5.symm h3
  have hl' := hl.perm σ
  have hD : ∀ i, Dc (c ∘ σ) i ≤ Dc (c ∘ σ) 0 := by
    have h0 : Dc (c ∘ σ) 0 = sq (c u) (c v) := by simp only [Dc, Function.comp, s0, s1]
    intro i
    rw [h0]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact hm _ _
    | _ + 6 => exact sq_nonneg' _ _
  have hC : Sat rootA (Dc (c ∘ σ)) := by
    refine Sat.append ?_ (posC0 hl'.inj)
    have g := fun i => sub_nonneg.2 (hD i)
    refine Sat.cons (c := (1, _)) (df_rep _ 0 1) (g 1) ?_
    refine Sat.cons (c := (1, _)) (df_rep _ 0 2) (g 2) ?_
    refine Sat.cons (c := (1, _)) (df_rep _ 0 3) (g 3) ?_
    refine Sat.cons (c := (1, _)) (df_rep _ 0 4) (g 4) ?_
    refine Sat.cons (c := (1, _)) (df_rep _ 0 5) (g 5) ?_
    intro d hd; simp at hd
  obtain ⟨s, hs⟩ := H.a
  obtain ⟨s', hs⟩ := isSome_iff hs
  exact tree_sound (H.esc true) 9 _ _ _ _ _ _ _ hs one_pos (F0_real _) hC (cuts_sat _) hl'

/-- **No rigid run keeps four distinct points for ever.** -/
theorem no_injective_run (H : Certs) (pos : ℕ → Fin 4 → P) (h : RigidRun pos) :
    ¬ ∀ t, Function.Injective (pos t) := by
  intro hi
  choose o h1 h2 using fun t => exists_omit (hi t) (h t)
  have hE : ∀ t, Env false (pos t) (pos (t + 1)) (o t) := fun t =>
    ⟨hi t, hi (t + 1), h1 t, h2 t, fun h => by simp at h⟩
  have hl : ∀ t, Live false (pos t) := fun t =>
    ⟨fun n => pos (t + n), fun n => o (t + n), rfl, fun n => hE (t + n)⟩
  exact no_live_nx H (pos 0) ⟨pos, o, rfl, fun t =>
    (hE t).strong (thin_unused H (hE t) (hl (t + 1)))⟩

end MobilityMatters.Survey.Gathering.DefectedFsyncNonRigid
