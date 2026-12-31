module

public import MobilityMatters.Survey.Gathering.NakaiLineLive3
public import MobilityMatters.Survey.Gathering.NakaiLineEval3

@[expose] public section

/-!
# Nakai et al., three robots: the gathering modes end (GPa, GPb)

`proof/gathering-lights-async.md` §8, step 3.  In a fair run, `GPa` (gathering on the E point)
cannot last forever without becoming settled (`GPa_ends`), and `GPb` (gathering on the midpoint after
the all-E stage) cannot last forever without everybody reaching the midpoint (`GPb_ends`).  In both,
the colours change monotonically and so stabilise; then the S robots are forced on, and the M robots
reach the gathering point cycle by cycle.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

/-- Colours that only climb a ranking stabilise. -/
theorem colours_stabilize {s : ℕ → S1} (rk : Fin 3 → ℕ) (hinj : Function.Injective rk)
    (hle : ∀ k, rk k ≤ 2) {T : ℕ} (hmono : ∀ t ≥ T, ∀ k, rk ((s t).c k) ≤ rk ((s (t + 1)).c k)) :
    ∃ T₂ ≥ T, ∀ t ≥ T₂, ∀ k, (s t).c k = (s T₂).c k := by
  let F : ℕ → ℕ := fun u =>
    6 - (rk ((s (T + u)).c 0) + rk ((s (T + u)).c 1) + rk ((s (T + u)).c 2))
  obtain ⟨U, hU⟩ := nat_eventually_const F (fun u => by
    have h0 := hmono (T + u) (by omega) 0
    have h1 := hmono (T + u) (by omega) 1
    have h2 := hmono (T + u) (by omega) 2
    have b0 := hle ((s (T + u + 1)).c 0); have b1 := hle ((s (T + u + 1)).c 1)
    have b2 := hle ((s (T + u + 1)).c 2)
    simp only [F]; rw [show T + (u + 1) = T + u + 1 by ring]; omega)
  have chain : ∀ t ≥ T + U, ∀ k, rk ((s (T + U)).c k) ≤ rk ((s t).c k) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro k; exact le_rfl
    | succ t ht ih => intro k; exact (ih k).trans (hmono t (by omega) k)
  refine ⟨T + U, by omega, fun t ht k => hinj ?_⟩
  have hF := hU (t - T) (by omega)
  simp only [F] at hF
  rw [show T + (t - T) = t by omega] at hF
  have c0 := chain t ht 0; have c1 := chain t ht 1; have c2 := chain t ht 2
  have b0 := hle ((s t).c 0); have b1 := hle ((s t).c 1); have b2 := hle ((s t).c 2)
  fin_cases k <;> simp <;> omega

variable {s : ℕ → S1} (hR : IsRun1 s)
include hR

/-! ## GPa -/

/-- **The gathering on the E point ends** (it becomes settled). -/
theorem GPa_ends {g : ℝ} {T : ℕ} (hI : ∀ t ≥ T, InvGPa g (s t)) (hnG : ∀ t ≥ T, ¬ InvG g (s t)) :
    False := by
  obtain ⟨T₂, hT₂, hcc⟩ := colours_stabilize (s := s) (fun k => k.val) Fin.val_injective
    (fun k => by omega) (T := T) (fun t ht k => by
      rcases c_step (hR.step t) k with e | ⟨w, d, h0, e⟩
      · rw [e]
      · rw [e]
        rcases col3 ((s t).c k) with h1 | h1 | h1
        · rw [h1]; exact Nat.zero_le _
        · rcases (hI t ht).mPend k h1 w d h0 with f | ⟨f, -⟩ <;> rw [h1, f] <;> decide
        · rw [h1, ((hI t ht).eAt k h1).2.2 w d h0 |>.1])
  by_cases hM : ∃ i, (s T₂).c i = cM
  · obtain ⟨i, hi⟩ := hM
    -- no S robot is left
    have hnS : ∀ t ≥ T₂, ∀ k, (s t).c k ≠ cS := by
      intro t ht k hk
      rw [hcc t ht k] at hk
      obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR k T₂
      obtain ⟨l, a, b, hl, hla, -, -, hca⟩ := cycle_colour hR t₀ hidle
      have h := hI l (by omega)
      have hout := eval_GPa_SM (cf := cur1 (s l)) h.someE (fun j hj => (h.eAt j hj).1)
        (fun j hj => (h.sAt j hj).1) ⟨i, by rw [cur1_snd, hcc l (by omega) i]; exact hi⟩ (i := k)
        (by rw [cur1_snd, hcc l (by omega)]; exact hk) b
      have := hcc (a + 1) (by omega) k
      rw [hca, hout, hk] at this; exact absurd this cS_ne_cE'.symm
    -- every M robot settles on `g`
    have settle : ∀ k, (s T₂).c k = cM → ∃ t ≥ T₂, ∀ u ≥ t, (s u).x k = g ∧ MvIn (s u) k (· = g) ∧
        PendIs (s u) k (fun _ d => d = g) := by
      intro k hk
      have hkM : ∀ t ≥ T₂, (s t).c k = cM := fun t ht => by rw [hcc t ht k]; exact hk
      have reach : ∃ t ≥ T₂, (s t).ph k = .idle ∧ (s t).x k = g := by
        by_contra hno
        push_neg at hno
        obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR k T₂
        refine descent (fun t => |(s t).x k - g|) (fun t => t ≥ T₂ ∧ (s t).ph k = .idle)
          (fun t ht => abs_pos.2 (sub_ne_zero.2 (hno t ht.1 ht.2))) (fun t ht => ?_) t₀ ⟨ht₀, hidle⟩
        obtain ⟨l, c', a', b, y, hl, hlc, hca, hxcy, -, -, hcut, -, ha1, -, ha3⟩ := cycle_from_idle hR t ht.2
        have hxl := (hxcy l hl (by omega)).1
        have h := hI l (by omega)
        have hout := eval_GPa_M_far (cf := cur1 (s l)) h.someE (fun j hj => (h.eAt j hj).1)
          (fun ⟨j, hj⟩ => hnS l (by omega) j hj) (i := k) (hkM l (by omega))
          (by rw [cur1_fst, hxl]; exact hno t ht.1 ht.2) b
        rw [hout] at hcut; simp only at hcut
        refine ⟨a' + 1, ⟨by omega, ha1⟩, ?_⟩
        simp only [ha3]
        rcases hcut.2 with e | e
        · exact absurd (by rw [ha3, e]) (hno (a' + 1) (by omega) ha1)
        · exact abs_toward_one hcut.1 e
      obtain ⟨t₁, ht₁, hid, hx⟩ := reach
      refine ⟨t₁, ht₁, fun u hu => ?_⟩
      induction u, hu using Nat.le_induction with
      | base => exact ⟨hx, mvIn_idle hid, pendIs_idle hid⟩
      | succ u hu ih =>
        obtain ⟨e1, e2, e3⟩ := ih
        have hs := hR.step u
        cases hph : (s u).ph k with
        | idle =>
          rcases step_idle hs hph with ⟨f1, f2, -⟩ | ⟨b, f1, f2, -⟩
          · exact ⟨by rw [f2, e1], mvIn_idle f1, pendIs_idle f1⟩
          · refine ⟨by rw [f2, e1], mvIn_pend f1, pendIs_pend f1 ?_⟩
            have h := hI u (by omega)
            have ev := (eval_GPa (cf := cur1 (s u)) h.someE (fun j hj => (h.eAt j hj).1)
              (fun j hj => (h.sAt j hj).1) k b).2.2 (hkM u (by omega))
            simp only [cur1_fst] at ev
            rcases ev with f | f | ⟨f, -⟩ <;> rw [f] <;> simp [e1]
        | pend w d =>
          have hd := e3 w d hph
          rcases step_pend hs hph with ⟨f1, f2, -⟩ | ⟨-, f2, y, f3, f4⟩
          · exact ⟨by rw [f2, e1], mvIn_pend f1, pendIs_pend f1 hd⟩
          · rw [hd, e1] at f4
            exact ⟨by rw [f2, e1], mvIn_mv f3 (cut_self f4), pendIs_mv f3⟩
        | mv y =>
          have hy := e2 y hph
          rcases step_mv hs hph with ⟨f1, -, f3⟩ | ⟨f1, -, f3⟩
          · rw [e1, hy] at f3
            exact ⟨uIcc_self_eq f3, mvIn_mv f1 hy, pendIs_mv f1⟩
          · exact ⟨by rw [f3, hy], mvIn_idle f1, pendIs_idle f1⟩
    have hk : ∀ k, ∃ t ≥ T₂, ∀ u ≥ t, (s T₂).c k = cM →
        ((s u).x k = g ∧ MvIn (s u) k (· = g) ∧ PendIs (s u) k (fun _ d => d = g)) := by
      intro k
      by_cases hkM : (s T₂).c k = cM
      · obtain ⟨t, ht, h⟩ := settle k hkM; exact ⟨t, ht, fun u hu _ => h u hu⟩
      · exact ⟨T₂, le_rfl, fun u _ h => absurd h hkM⟩
    choose tk htk hP using hk
    have hT₃ : ∀ k, max (tk 0) (max (tk 1) (tk 2)) ≥ tk k := by
      intro k; fin_cases k <;> simp
    have hge : max (tk 0) (max (tk 1) (tk 2)) ≥ T₂ := (hT₃ 0).trans' (htk 0)
    apply hnG _ (by omega : max (tk 0) (max (tk 1) (tk 2)) ≥ T)
    intro k
    have h := hI _ (by omega : max (tk 0) (max (tk 1) (tk 2)) ≥ T)
    rcases col3 ((s T₂).c k) with h1 | h1 | h1
    · exact absurd h1 (hnS T₂ le_rfl k)
    · exact hP k _ (hT₃ k) h1
    · have hE : (s (max (tk 0) (max (tk 1) (tk 2)))).c k = cE := by rw [hcc _ hge k]; exact h1
      obtain ⟨x1, x2, x3⟩ := h.eAt k hE
      exact ⟨x1, fun y hy => by rw [x2 y hy, x1], fun w d hwd => (x3 w d hwd).2⟩
  · push_neg at hM
    apply hnG T₂ hT₂
    intro k
    have h := hI T₂ hT₂
    rcases col3 ((s T₂).c k) with h1 | h1 | h1
    · obtain ⟨x1, x2, x3⟩ := h.sAt k h1
      refine ⟨x1, fun y hy => by rw [x2 y hy, x1], fun w d hwd => ?_⟩
      rcases x3 w d hwd with e | ⟨-, e⟩
      · exfalso
        obtain ⟨c', hc', -, hc1, -⟩ := pend_comp hR T₂ hwd
        have := hcc (c' + 1) (by omega) k
        rw [hc1, e] at this; exact hM k this.symm
      · exact e
    · exact absurd h1 (hM k)
    · obtain ⟨x1, x2, x3⟩ := h.eAt k h1
      exact ⟨x1, fun y hy => by rw [x2 y hy, x1], fun w d hwd => (x3 w d hwd).2⟩

omit hR in
/-- The `GPb` facts that the evaluation of a snapshot needs. -/
theorem GPbR_facts {L R : ℝ} {t : S1} {j : Fin 3} {o : Fin 3 → ℝ} (hr : GPbR L R t j o) :
    (∀ k, k ≠ j → t.c k ≠ cM → t.x k = o k) ∧ ((∃ k, t.c k = cS) → ∀ k, k ≠ j → t.x k = o k) ∧
      ((∃ k, t.c k = cM) → ∀ k, k ≠ j → t.c k ≠ cE) := by
  have hxo : ∀ k, k ≠ j → t.c k ≠ cM → t.x k = o k := by
    intro k hkj hk
    rcases col3 (t.c k) with h1 | h1 | h1
    · exact (hr.sR k hkj h1).1
    · exact absurd h1 hk
    · exact (hr.eR k hkj h1).1
  refine ⟨hxo, fun hS k hkj => ?_, fun ⟨k, hk⟩ => hr.mE ⟨k, fun e => ?_, hk⟩⟩
  · by_cases hk : t.c k = cM
    · by_contra hne
      obtain ⟨k', hk'⟩ := hS
      exact (hr.mR k hkj hk).2.2.2 (Or.inl hne) k' hk'
    · exact hxo k hkj hk
  · subst e; exact absurd (hr.jE.symm.trans hk) (by decide)

/-- **The gathering on the midpoint ends**: everybody reaches the midpoint. -/
theorem GPb_ends {L R : ℝ} {T : ℕ} (hI : ∀ t ≥ T, InvGPb L R (s t)) : False := by
  obtain ⟨j, o, hr0⟩ := (hI T le_rfl).roles
  have hr : ∀ t ≥ T, GPbR L R (s t) j o := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hr0
    | succ t ht ih => exact pres_GPbR (hI t ht) ih (hR.step t)
  have hLR := (hI T le_rfl).lt
  obtain ⟨a, c, haj, hcj, hac, hoa, hoc, hall⟩ := ends_pair (x := o) hLR.ne hr0.ends hr0.dist
  -- colours climb E → S → M
  have hinj : Function.Injective (fun k : Fin 3 => (k.val + 1) % 3) := by
    intro p q h; fin_cases p <;> fin_cases q <;> simp_all
  obtain ⟨T₂, hT₂, hcc⟩ := colours_stabilize (s := s) (fun k => (k.val + 1) % 3) hinj
    (fun k => by omega) (T := T) (fun t ht k => by
      rcases c_step (hR.step t) k with e | ⟨w, d, h0, e⟩
      · rw [e]
      · rw [e]
        have hrt := hr t ht
        by_cases hkj : k = j
        · subst hkj; rw [hrt.jE, (hrt.jPend w d h0).1]
        · rcases col3 ((s t).c k) with h1 | h1 | h1
          · obtain ⟨-, -, h3⟩ := hrt.sR k hkj h1
            rcases (h3 w d h0).2 with f | ⟨f, -⟩ <;> rw [h1, f] <;> decide
          · obtain ⟨-, -, h3, -⟩ := hrt.mR k hkj h1
            rw [h1, (h3 w d h0).1]
          · rw [h1]; simp [cE])
  have hjE : ∀ t ≥ T, (s t).c j = cE := fun t ht => (hr t ht).jE
  -- no end robot shows E after `T₂`
  have hnoE : ∀ k, k ≠ j → (s T₂).c k ≠ cE := by
    intro k hkj hk
    obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR k T₂
    obtain ⟨l, a', b, hl, hla, -, -, hca⟩ := cycle_colour hR t₀ hidle
    have hrl := hr l (by omega)
    obtain ⟨hxo, hSo, hME⟩ := GPbR_facts hrl
    have ev := eval_GPb (cf := cur1 (s l)) haj hac (Ne.symm hcj) hLR hrl.jE hrl.jx
      (fun e => by rw [← hoa]; exact hxo a haj e) (fun e => by rw [← hoc]; exact hxo c hcj e)
      (fun hS => ⟨by rw [← hoa]; exact hSo hS a haj, by rw [← hoc]; exact hSo hS c hcj⟩)
      (fun hM => ⟨hME hM a haj, hME hM c hcj⟩) (hI l (by omega)).notAll k b
    have hkl : (s l).c k = cE := by rw [hcc l (by omega)]; exact hk
    have := hcc (a' + 1) (by omega) k
    rw [hca, ev.2.1 hkj hkl] at this; rw [hk] at this; exact absurd this cS_ne_cE'
  -- no S robot after `T₂`
  have hnoS : ∀ k, (s T₂).c k ≠ cS := by
    intro k hk
    have hkj : k ≠ j := by intro e; subst e; rw [hjE T₂ hT₂] at hk; exact absurd hk (by decide)
    obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR k T₂
    obtain ⟨l, a', b, hl, hla, -, -, hca⟩ := cycle_colour hR t₀ hidle
    have hrl := hr l (by omega)
    obtain ⟨-, hSo, -⟩ := GPbR_facts hrl
    have hcl : ∀ k', (s l).c k' = (s T₂).c k' := hcc l (by omega)
    have hS : ∃ k', (s l).c k' = cS := ⟨k, by rw [hcl]; exact hk⟩
    have hout := eval_GPb_S (cf := cur1 (s l)) haj hac (Ne.symm hcj) hLR hrl.jE hrl.jx
      (by rw [cur1_fst, hSo hS a haj, hoa]) (by rw [cur1_fst, hSo hS c hcj, hoc])
      (by rw [cur1_snd, hcl]; exact hnoE a haj) (by rw [cur1_snd, hcl]; exact hnoE c hcj) hkj
      (by rw [cur1_snd, hcl]; exact hk) b
    have := hcc (a' + 1) (by omega) k
    rw [hca, hout, hk] at this; exact absurd this cS_ne_cM'.symm
  have hendM : ∀ t ≥ T₂, ∀ k, k ≠ j → (s t).c k = cM := by
    intro t ht k hkj
    rw [hcc t ht k]
    rcases col3 ((s T₂).c k) with h1 | h1 | h1
    · exact absurd h1 (hnoS k)
    · exact h1
    · exact absurd h1 (hnoE k hkj)
  have hnS : ∀ t ≥ T₂, ¬ ∃ k, (s t).c k = cS := by
    rintro t ht ⟨k, hk⟩; rw [hcc t ht k] at hk; exact hnoS k hk
  set m := (L + R) / 2 with hm
  -- each end robot reaches the midpoint and stays there
  have reach : ∀ k, k ≠ j → ∃ t ≥ T₂, ∀ u ≥ t, (s u).x k = m := by
    intro k hkj
    have hex : ∃ t ≥ T₂, (s t).x k = m := by
      by_contra hno
      push_neg at hno
      obtain ⟨t₀, ht₀, hidle⟩ := to_idle hR k T₂
      refine descent (fun t => |(s t).x k - m|) (fun t => t ≥ T₂ ∧ (s t).ph k = .idle)
        (fun t ht => abs_pos.2 (sub_ne_zero.2 (hno t ht.1))) (fun t ht => ?_) t₀ ⟨ht₀, hidle⟩
      obtain ⟨l, c', a', b, y, hl, hlc, hca, hxcy, -, -, hcut, -, ha1, -, ha3⟩ := cycle_from_idle hR t ht.2
      have hxl := (hxcy l hl (by omega)).1
      have hrl := hr l (by omega)
      have hout := eval_GPb_M_far (cf := cur1 (s l)) haj hac (Ne.symm hcj) hrl.jE hrl.jx
        (by rw [cur1_snd, hendM l (by omega) a haj]; decide)
        (by rw [cur1_snd, hendM l (by omega) c hcj]; decide)
        (fun ⟨k', hk'⟩ => hnS l (by omega) ⟨k', hk'⟩) (i := k) (hendM l (by omega) k hkj)
        (by rw [cur1_fst, hxl]; exact hno t ht.1) b
      rw [hout] at hcut; simp only at hcut
      refine ⟨a' + 1, ⟨by omega, ha1⟩, ?_⟩
      simp only [ha3]
      rcases hcut.2 with e | e
      · exact absurd (by rw [ha3, e]) (hno (a' + 1) (by omega))
      · exact abs_toward_one hcut.1 e
    obtain ⟨t₁, ht₁, hx⟩ := hex
    refine ⟨t₁, ht₁, fun u hu => ?_⟩
    induction u, hu using Nat.le_induction with
    | base => exact hx
    | succ u hu ih =>
      have hmv := ((hr u (by omega)).mR k hkj (hendM u (by omega) k hkj)).2.1
      cases hph : (s u).ph k with
      | idle => rcases step_idle (hR.step u) hph with ⟨-, e, -⟩ | ⟨-, -, e, -⟩ <;> rw [e, ih]
      | pend w d => rcases step_pend (hR.step u) hph with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e, ih]
      | mv y =>
        have hy := hmv y hph
        rw [ih, Set.uIcc_self, Set.mem_singleton_iff] at hy
        rcases step_mv (hR.step u) hph with ⟨-, -, e⟩ | ⟨-, -, e⟩
        · rw [ih, hy, Set.uIcc_self, Set.mem_singleton_iff] at e; exact e
        · rw [e, hy]
  obtain ⟨ta, hta, hxa⟩ := reach a haj
  obtain ⟨tc, htc, hxc⟩ := reach c hcj
  apply (hI (max ta tc) (by omega)).notAll
  intro k
  rcases hall k with rfl | rfl | rfl
  · exact hxa _ (le_max_left _ _)
  · exact (hr _ (by omega)).jx
  · exact hxc _ (le_max_right _ _)

end MobilityMatters.Survey.Gathering.Nakai
