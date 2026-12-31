module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.ColumnContracts
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.GeneralProofs

@[expose] public section

/-!
| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2021Opaque, Algorithm 2 and Lemma 4, PDF pp. 12, 20 | `column_prefix_rules`, `column_reset_rules` | PROVED |
| Bose2021Opaque, Lemma 4, PDF p. 20 | `column_prefix_run`, `column_reset_run` | PROVED |

Subtask of hub task 1994 (phase 1, one column). The view lemmas reuse the
`generalRules_*` machinery of `GeneralProofs.lean` (hub task 2018).
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs

theorem colp_dispatch {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {w : OView 0} {Fr : Frame} {g : GS n (Fin 6)} {i : Fin n} (hw : generalRules_W w Fr g i)
    (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1)
    (hlights : ∀ j, g.lt j = off ∨ g.lt j = terminal ∨ g.lt j = candidate)
    (hcc : ∀ j k, j ≠ k → g.lt j = candidate → g.lt k = candidate → g.pos j 1 ≠ g.pos k 1) :
    dispatch phaseTwo form F w = phaseOne w := by
  have hcol : ∀ q ∈ (show Finset (P × Fin 6) from w.othersLights),
      q.2 = off ∨ q.2 = terminal ∨ q.2 = candidate := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := (hw.ol q).1 hq
    exact hlights j
  have hc : ∀ c : Fin 6, c ≠ off → c ≠ terminal → c ≠ candidate → ¬ hasColour w c := by
    rintro c c1 c2 c3 ⟨q, hq, rfl⟩
    rcases hcol q hq with h | h | h
    · exact c1 h
    · exact c2 h
    · exact c3 h
  have h1' : ¬ (F.card ≤ 2 ∨ w.ownLight = some done) := by
    rintro (h | h)
    · omega
    · rw [hw.ownLight] at h
      have := Option.some_injective _ h
      rcases hlights i with h' | h' | h' <;> rw [h'] at this <;>
        exact absurd this (by decide)
  have h3 : ¬ usePhaseTwo w := by
    rintro (hsym | ⟨q, hq, q', hq', hc1, hc2, hne, heq⟩)
    · exact hc symmetry (by decide) (by decide) (by decide) hsym
    · obtain ⟨j, -, rfl⟩ := (hw.ol q).1 hq
      obtain ⟨k, -, rfl⟩ := (hw.ol q').1 hq'
      have hjk : j ≠ k := fun h => hne (by rw [h])
      apply hcc j k hjk hc1 hc2
      change (Fr.toLocal (g.pos j)) 1 = (Fr.toLocal (g.pos k)) 1 at heq
      rw [generalRules_loc1 h1 h2, generalRules_loc1 h1 h2] at heq
      have := mul_left_cancel₀ Fr.scale_pos.ne' heq
      linarith
  unfold dispatch
  rw [ite_eq_right h1', ite_eq_right (hc leader (by decide) (by decide) (by decide)), ite_eq_right h3]

/-- Common hypotheses of the column views. -/
structure ColV {n : ℕ} (g : GS n (Fin 6)) (Fr : Frame) : Prop where
  inj : Function.Injective g.pos
  h1 : Fr.R 0 1 = 0
  h2 : Fr.R 1 1 = 1
  lights : ∀ j, g.lt j = off ∨ g.lt j = terminal ∨ g.lt j = candidate
  cc : ∀ j k, j ≠ k → g.lt j = candidate → g.lt k = candidate → g.pos j 1 ≠ g.pos k 1

theorem colp_out {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) (i : Fin n) :
    columnGlobalOut (runRule phaseTwo form F) Fr g i =
      ((phaseOne (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i))).1,
        Fr.toGlobal (phaseOne (generalRules_r0
          (oview .unlimited (opaqueSight n) Fr (cur g) i))).2) := by
  unfold columnGlobalOut
  rw [generalRules_runRule, colp_dispatch phaseTwo form F hF
    (generalRules_view g Fr i V.inj) V.h1 V.h2 V.lights V.cc]

theorem colp_notT {n : ℕ} {g : GS n (Fin 6)} {i lo : Fin n} (hlo : GeneralVisible g i lo)
    (hlt : g.pos lo 1 < g.pos i 1)
    (hc2 : ∀ j, GeneralVisible g i j → g.pos j 1 < g.pos i 1 → g.lt j = candidate →
      ∃ k, GeneralVisible g i k ∧ g.pos k 1 < g.pos i 1 ∧ k ≠ j) :
    ¬ generalRules_T (GeneralVisible g i) g.lt (fun j => g.pos j 0) (fun j => g.pos j 1) i := by
  intro h
  unfold generalRules_T at h
  rcases h with ⟨hA, -⟩ | ⟨j, hj, hjl, hjc, hu, -⟩
  · exact absurd (hA lo hlo) (not_le.2 hlt)
  · obtain ⟨k, hk, hkl, hkj⟩ := hc2 j hj hjl hjc
    exact hkj (hu k hk hkl)

theorem colp_stayOff {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) {i lo : Fin n} (hoff : g.lt i = off)
    (hlo : GeneralVisible g i lo) (hlt : g.pos lo 1 ≤ g.pos i 1)
    (hnT : ¬ generalRules_T (GeneralVisible g i) g.lt (fun j => g.pos j 0)
      (fun j => g.pos j 1) i) :
    columnGlobalOut (runRule phaseTwo form F) Fr g i = (off, g.pos i) := by
  have hw := generalRules_view g Fr i V.inj
  rw [colp_out phaseTwo form F hF V]
  have hnl : ¬ ∀ q ∈ otherPositions
      (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)),
      (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)).own 1 < q 1 := by
    intro h
    have := h _ ((hw.op _).2 ⟨lo, hlo, rfl⟩)
    rw [hw.own, generalRules_lt1 V.h1 V.h2] at this
    linarith
  have hLT := (generalRules_LT hw V.h1 V.h2 ⟨lo, hlo, hlt⟩).trans
    (generalRules_T_local V.h1 V.h2 _ _ g.pos i)
  rw [generalRules_phaseOne_off _ (by rw [hw.ownLight, hoff]) hnl, ite_eq_right (mt hLT.1 hnT)]
  simp only [hw.own, Frame.toGlobal_toLocal]

theorem colp_candStay {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) {i : Fin n} (hc : g.lt i = candidate)
    (hno : ∀ j, GeneralVisible g i j →
      ¬ ((g.lt j = candidate ∧ g.pos i 1 < g.pos j 1) ∨ (g.lt j = off ∧ g.pos j 1 < g.pos i 1))) :
    columnGlobalOut (runRule phaseTwo form F) Fr g i = (candidate, g.pos i) := by
  have hw := generalRules_view g Fr i V.inj
  rw [colp_out phaseTwo form F hF V, generalRules_phaseOne_cand _ (by rw [hw.ownLight, hc])]
  · simp only [hw.own, Frame.toGlobal_toLocal]
  · rintro ⟨q, hq, hq'⟩
    obtain ⟨j, hj | hj, rfl⟩ := (hw.ol q).1 hq
    · subst hj
      rcases hq' with ⟨-, h⟩ | ⟨-, h⟩ <;> exact lt_irrefl _ h
    · apply hno j hj
      rcases hq' with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [hw.own, generalRules_lt1 V.h1 V.h2] at h'
        exact Or.inl ⟨h, h'⟩
      · rw [hw.own, generalRules_lt1 V.h1 V.h2] at h'
        exact Or.inr ⟨h, h'⟩

theorem colp_phaseOne_candOff (w : OView 0) (hown : w.ownLight = some candidate)
    (h : ∃ q ∈ (show Finset (P × Fin 6) from w.othersLights),
      (q.2 = candidate ∧ w.own 1 < q.1 1) ∨ (q.2 = off ∧ q.1 1 < w.own 1)) :
    phaseOne w = (off, w.own) := by
  unfold phaseOne
  simp only [hown, Option.getD_some]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left trivial]
  split_ifs with h'
  · rfl
  · exact absurd h h'

theorem colp_candOff {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) {i j : Fin n} (hc : g.lt i = candidate)
    (hj : GeneralVisible g i j)
    (hjc : (g.lt j = candidate ∧ g.pos i 1 < g.pos j 1) ∨ (g.lt j = off ∧ g.pos j 1 < g.pos i 1)) :
    columnGlobalOut (runRule phaseTwo form F) Fr g i = (off, g.pos i) := by
  have hw := generalRules_view g Fr i V.inj
  rw [colp_out phaseTwo form F hF V, colp_phaseOne_candOff _ (by rw [hw.ownLight, hc])]
  · simp only [hw.own, Frame.toGlobal_toLocal]
  · refine ⟨(Fr.toLocal (g.pos j), g.lt j), (hw.ol _).2 ⟨j, Or.inr hj, rfl⟩, ?_⟩
    rcases hjc with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine Or.inl ⟨h, ?_⟩
      rw [hw.own]
      exact (generalRules_lt1 V.h1 V.h2 _ _).2 h'
    · refine Or.inr ⟨h, ?_⟩
      rw [hw.own]
      exact (generalRules_lt1 V.h1 V.h2 _ _).2 h'

theorem colp_wait {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) {i j : Fin n} (hoff : g.lt i = off)
    (hlow : ∀ k, k ≠ i → g.pos i 1 < g.pos k 1) (hj : GeneralVisible g i j)
    (hjc : g.lt j = candidate) :
    columnGlobalOut (runRule phaseTwo form F) Fr g i = (off, g.pos i) := by
  have hw := generalRules_view g Fr i V.inj
  rw [colp_out phaseTwo form F hF V, phaseOne_waitForReset _ (by rw [hw.ownLight, hoff])]
  · simp only [hw.own, Frame.toGlobal_toLocal]
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := (hw.op q).1 hq
    rw [hw.own]
    exact (generalRules_lt1 V.h1 V.h2 _ _).2 (hlow k hk.1)
  · intro q hq
    obtain ⟨k, hk | hk, rfl⟩ := (hw.ol q).1 hq
    · subst hk
      rw [hw.own]
    · rw [hw.own]
      exact ((generalRules_lt1 V.h1 V.h2 _ _).2 (hlow k hk.1)).le
  · exact ⟨(Fr.toLocal (g.pos j), g.lt j), (hw.ol _).2 ⟨j, Or.inr hj, rfl⟩, hjc⟩

theorem colp_lead {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) {i : Fin n}
    (hoff : ∀ k, g.lt k = off) (hlow : ∀ k, k ≠ i → g.pos i 1 < g.pos k 1)
    (hext : (∀ k, k ≠ i → g.pos i 0 < g.pos k 0) ∨ (∀ k, k ≠ i → g.pos k 0 < g.pos i 0)) :
    columnGlobalOut (runRule phaseTwo form F) Fr g i = (leader, g.pos i) := by
  have hw := generalRules_view g Fr i V.inj
  rw [colp_out phaseTwo form F hF V]
  have hph : phaseOne (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)) =
      becomeLeader (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)) := by
    unfold phaseOne
    simp only [hw.ownLight, hoff i, Option.getD_some, ↓reduceIte]
    rw [ite_eq_left]
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := (hw.op q).1 hq
      rw [hw.own]
      exact (generalRules_lt1 V.h1 V.h2 _ _).2 (hlow k hk.1)
    · obtain ⟨k, -, rfl⟩ := (hw.ol q).1 hq
      exact hoff k
  have hbl : becomeLeader (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)) =
      (leader, (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)).own) := by
    unfold becomeLeader
    rw [ite_eq_left]
    have hs := Fr.scale_pos
    have key : ∀ k, (Fr.toLocal (g.pos k)) 0 - (Fr.toLocal (g.pos i)) 0 =
        Fr.scale * (Fr.R 0 0 * (g.pos k 0 - g.pos i 0)) := by
      intro k
      rw [generalRules_loc0 V.h1, generalRules_loc0 V.h1]
      ring
    rcases generalRules_sign V.h1 V.h2 with hσ | hσ <;> rcases hext with hx | hx
    · left
      intro q hq
      obtain ⟨k, hk, rfl⟩ := (hw.op q).1 hq
      rw [hw.own]
      have := key k
      rw [hσ] at this
      nlinarith [hx k hk.1]
    · right
      intro q hq
      obtain ⟨k, hk, rfl⟩ := (hw.op q).1 hq
      rw [hw.own]
      have := key k
      rw [hσ] at this
      nlinarith [hx k hk.1]
    · right
      intro q hq
      obtain ⟨k, hk, rfl⟩ := (hw.op q).1 hq
      rw [hw.own]
      have := key k
      rw [hσ] at this
      nlinarith [hx k hk.1]
    · left
      intro q hq
      obtain ⟨k, hk, rfl⟩ := (hw.op q).1 hq
      rw [hw.own]
      have := key k
      rw [hσ] at this
      nlinarith [hx k hk.1]
  rw [hph, hbl]
  simp only [hw.own, Frame.toGlobal_toLocal]

/-! ### Before the second candidate -/

theorem colp_term {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) {i : Fin n} (ht : g.lt i = terminal) :
    columnGlobalOut (runRule phaseTwo form F) Fr g i = (candidate, g.pos i) := by
  have hw := generalRules_view g Fr i V.inj
  rw [colp_out phaseTwo form F hF V, generalRules_phaseOne_term _ (by rw [hw.ownLight, ht])]
  simp only [hw.own, Frame.toGlobal_toLocal]

theorem colp_gap_one {n : ℕ} {w : OView 0} {Fr : Frame} {g : GS n (Fin 6)} {i : Fin n}
    (hw : generalRules_W w Fr g i) (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1)
    (htop : ∀ j, g.pos j 1 ≤ g.pos i 1) : rightGap w = 1 := by
  have hne : ¬ (nearestRight w).Nonempty := by
    rintro ⟨x, hx⟩
    simp only [nearestRight, Finset.mem_filter] at hx
    obtain ⟨⟨hxo, hxr⟩, -⟩ := hx
    obtain ⟨k, -, rfl⟩ := (hw.op x).1 hxo
    rw [hw.own, generalRules_lt1 h1 h2] at hxr
    linarith [htop k]
  simp [rightGap, hne]

theorem colp_terminal {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) {i : Fin n} (hoff : g.lt i = off)
    (hns : ∃ j, GeneralVisible g i j ∧ g.pos j 1 ≤ g.pos i 1)
    (htop : ∀ j, g.pos j 1 ≤ g.pos i 1)
    (hT : generalRules_T (GeneralVisible g i) g.lt (fun j => g.pos j 0)
      (fun j => g.pos j 1) i) :
    columnGlobalOut (runRule phaseTwo form F) Fr g i =
      (terminal, pt (g.pos i 0) (g.pos i 1 - 1 / Fr.scale)) := by
  have hw := generalRules_view g Fr i V.inj
  rw [colp_out phaseTwo form F hF V]
  obtain ⟨j, hj, hle⟩ := hns
  have hnl : ¬ ∀ q ∈ otherPositions
      (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)),
      (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)).own 1 < q 1 := by
    intro h
    have := h _ ((hw.op _).2 ⟨j, hj, rfl⟩)
    rw [hw.own, generalRules_lt1 V.h1 V.h2] at this
    linarith
  have hLT := (generalRules_LT hw V.h1 V.h2 ⟨j, hj, hle⟩).trans
    (generalRules_T_local V.h1 V.h2 _ _ g.pos i)
  rw [generalRules_phaseOne_off _ (by rw [hw.ownLight, hoff]) hnl, ite_eq_left (hLT.2 hT)]
  simp only
  rw [colp_gap_one hw V.h1 V.h2 htop, hw.own]
  have := generalRules_target V.h1 V.h2 (g.pos i) (1 / Fr.scale)
  rw [show Fr.scale * (1 / Fr.scale) = 1 by field_simp [Fr.scale_pos.ne']] at this
  rw [this]

theorem colp_endOff {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) {e e' m0 : Fin n} {c : ℝ}
    (hee : e ≠ e') (hm0 : m0 ≠ e ∧ m0 ≠ e')
    (hmid : ∀ k, k ≠ e → k ≠ e' → g.pos k 1 = c)
    (hoff : g.lt e = off) (hyc : g.pos e 1 = c) (hy' : g.pos e' 1 ≤ c)
    (hl' : g.lt e' = off → g.pos e' 1 = c)
    (hc' : g.lt e' = off ∨ g.lt e' = terminal ∨ g.lt e' = candidate)
    (hext : (∀ k, k ≠ e → g.pos e 0 < g.pos k 0) ∨ (∀ k, k ≠ e → g.pos k 0 < g.pos e 0)) :
    columnGlobalOut (runRule phaseTwo form F) Fr g e =
      if g.lt e' = terminal ∧ g.pos e' 1 < c then (off, g.pos e)
      else (terminal, pt (g.pos e 0) (g.pos e 1 - 1 / Fr.scale)) := by
  have hyle : ∀ k, g.pos k 1 ≤ c := by
    intro k
    by_cases h1 : k = e
    · rw [h1, hyc]
    by_cases h2 : k = e'
    · rw [h2]; exact hy'
    rw [hmid k h1 h2]
  obtain ⟨m, hme, hmv, t, ht0, ht1, hmk⟩ := gs_visSeg V.inj hm0.1
  have hns : ∃ j, GeneralVisible g e j ∧ g.pos j 1 ≤ g.pos e 1 := by
    refine ⟨m, ⟨hme, hmv⟩, ?_⟩
    rw [hmk 1, hmid m0 hm0.1 hm0.2, hyc]
    linarith
  have hvis' : g.pos e' 1 < c → GeneralVisible g e e' := by
    intro hlt
    refine ⟨hee.symm, fun k hke hke' hk => ?_⟩
    obtain ⟨t, ht0, ht1, hk1⟩ := gs_oseg hk
    have := hk1 1
    rw [hmid k hke hke', hyc] at this
    nlinarith [mul_pos ht0 (sub_pos.2 hlt)]
  split_ifs with hcond
  · obtain ⟨hterm, hlt⟩ := hcond
    rw [colp_stayOff phaseTwo form F hF V hoff (hvis' hlt) (by rw [hyc]; exact hlt.le) ?_]
    refine colp_notT (hvis' hlt) (by rw [hyc]; exact hlt) ?_
    intro j hj hjl hjc
    exfalso
    have : j = e' := by
      by_contra hne
      rw [hmid j hj.1 hne, hyc] at hjl
      exact lt_irrefl _ hjl
    rw [this, hterm] at hjc
    exact absurd hjc (by decide)
  · apply colp_terminal phaseTwo form F hF V hoff hns (fun k => by rw [hyc]; exact hyle k)
    unfold generalRules_T
    by_cases hy'c : g.pos e' 1 = c
    · left
      refine ⟨fun j hj => ?_, ?_⟩
      · show g.pos e 1 ≤ g.pos j 1
        rw [hyc]
        by_cases hje : j = e'
        · rw [hje, hy'c]
        · rw [hmid j hj.1 hje]
      · rcases hext with hx | hx
        · exact Or.inr fun j hj _ => (hx j hj.1).le
        · exact Or.inl fun j hj _ => (hx j hj.1).le
    · have hlt : g.pos e' 1 < c := lt_of_le_of_ne hy' hy'c
      have hcand : g.lt e' = candidate := by
        rcases hc' with h | h | h
        · exact absurd (hl' h) hy'c
        · exact absurd ⟨h, hlt⟩ hcond
        · exact h
      right
      refine ⟨e', hvis' hlt, by show g.pos e' 1 < g.pos e 1; rw [hyc]; exact hlt, hcand,
        fun k hk hkl => ?_, ?_⟩
      · by_contra hne
        change g.pos k 1 < g.pos e 1 at hkl
        rw [hmid k hk.1 hne, hyc] at hkl
        exact lt_irrefl _ hkl
      · rcases hext with hx | hx
        · exact Or.inl ⟨hx e' hee.symm, fun k hk _ => (hx k hk.1).le⟩
        · exact Or.inr ⟨hx e' hee.symm, fun k hk _ => (hx k hk.1).le⟩

theorem colp_mid {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {g : GS n (Fin 6)} {Fr : Frame} (V : ColV g Fr) {a b i : Fin n} {c : ℝ}
    (hab : a ≠ b) (hia : i ≠ a) (hib : i ≠ b)
    (hmid : ∀ k, k ≠ a → k ≠ b → g.pos k 1 = c)
    (hoff : g.lt i = off) (hya : g.pos a 1 ≤ c) (hyb : g.pos b 1 ≤ c)
    (hxa : g.pos a 0 < g.pos i 0) (hxb : g.pos i 0 < g.pos b 0) :
    columnGlobalOut (runRule phaseTwo form F) Fr g i = (off, g.pos i) := by
  have hyi : g.pos i 1 = c := hmid i hia hib
  have Va : g.pos a 1 < c → GeneralVisible g i a := by
    intro hlt
    refine ⟨Ne.symm hia, fun k hki hka hk => ?_⟩
    obtain ⟨t, ht0, ht1, hk1⟩ := gs_oseg hk
    have e1 := hk1 1
    have e0 := hk1 0
    rw [hyi] at e1
    by_cases hkb : k = b
    · rw [hkb] at e0
      nlinarith [mul_pos ht0 (sub_pos.2 hxa)]
    · rw [hmid k hka hkb] at e1
      nlinarith [mul_pos ht0 (sub_pos.2 hlt)]
  have Vb : g.pos b 1 < c → GeneralVisible g i b := by
    intro hlt
    refine ⟨Ne.symm hib, fun k hki hkb hk => ?_⟩
    obtain ⟨t, ht0, ht1, hk1⟩ := gs_oseg hk
    have e1 := hk1 1
    have e0 := hk1 0
    rw [hyi] at e1
    by_cases hka : k = a
    · rw [hka] at e0
      nlinarith [mul_pos ht0 (sub_pos.2 hxb)]
    · rw [hmid k hka hkb] at e1
      nlinarith [mul_pos ht0 (sub_pos.2 hlt)]
  have Na : g.pos a 1 = c → ∃ m, GeneralVisible g i m ∧ g.pos m 1 = g.pos i 1 ∧
      g.pos m 0 < g.pos i 0 := by
    intro hya'
    obtain ⟨m, hmi, hmv, t, ht0, ht1, hk⟩ := gs_visSeg V.inj (Ne.symm hia)
    refine ⟨m, ⟨hmi, hmv⟩, ?_, ?_⟩
    · rw [hk 1, hyi, hya']; ring
    · rw [hk 0]; nlinarith [mul_pos ht0 (sub_pos.2 hxa)]
  have Nb : g.pos b 1 = c → ∃ m, GeneralVisible g i m ∧ g.pos m 1 = g.pos i 1 ∧
      g.pos i 0 < g.pos m 0 := by
    intro hyb'
    obtain ⟨m, hmi, hmv, t, ht0, ht1, hk⟩ := gs_visSeg V.inj (Ne.symm hib)
    refine ⟨m, ⟨hmi, hmv⟩, ?_, ?_⟩
    · rw [hk 1, hyi, hyb']; ring
    · rw [hk 0]; nlinarith [mul_pos ht0 (sub_pos.2 hxb)]
  have hlow : ∀ j, GeneralVisible g i j → g.pos j 1 < g.pos i 1 → j = a ∨ j = b := by
    intro j _ hjl
    by_contra h
    push Not at h
    rw [hmid j h.1 h.2, hyi] at hjl
    exact lt_irrefl _ hjl
  have hns : ∃ j, GeneralVisible g i j ∧ g.pos j 1 ≤ g.pos i 1 := by
    rcases eq_or_lt_of_le hya with h | h
    · obtain ⟨m, hm, hm1, -⟩ := Na h
      exact ⟨m, hm, hm1.le⟩
    · exact ⟨a, Va h, by rw [hyi]; exact h.le⟩
  obtain ⟨j0, hj0, hle0⟩ := hns
  rw [colp_stayOff phaseTwo form F hF V hoff hj0 hle0]
  intro hT
  unfold generalRules_T at hT
  have hyaE : (∀ j, GeneralVisible g i j → g.pos i 1 ≤ g.pos j 1) → g.pos a 1 = c := by
    intro hA
    by_contra h
    have hlt := lt_of_le_of_ne hya h
    have := hA a (Va hlt)
    rw [hyi] at this
    linarith
  have hybE : (∀ j, GeneralVisible g i j → g.pos i 1 ≤ g.pos j 1) → g.pos b 1 = c := by
    intro hA
    by_contra h
    have hlt := lt_of_le_of_ne hyb h
    have := hA b (Vb hlt)
    rw [hyi] at this
    linarith
  rcases hT with ⟨hA, hE | hE⟩ | ⟨j, hj, hjl, hjc, hu, ⟨hx1, hE⟩ | ⟨hx1, hE⟩⟩
  · obtain ⟨m, hm, hm1, hm0⟩ := Nb (hybE hA)
    linarith [hE m hm hm1]
  · obtain ⟨m, hm, hm1, hm0⟩ := Na (hyaE hA)
    linarith [hE m hm hm1]
  · rcases hlow j hj hjl with rfl | rfl
    · exact absurd hx1 (not_lt.2 hxa.le)
    · rcases eq_or_lt_of_le hya with h | h
      · obtain ⟨m, hm, hm1, hm0⟩ := Na h
        linarith [hE m hm hm1]
      · exact hab (hu _ (Va h) (by show g.pos a 1 < g.pos i 1; rw [hyi]; exact h))
  · rcases hlow j hj hjl with rfl | rfl
    · rcases eq_or_lt_of_le hyb with h | h
      · obtain ⟨m, hm, hm1, hm0⟩ := Nb h
        linarith [hE m hm hm1]
      · exact hab (hu _ (Vb h) (by show g.pos b 1 < g.pos i 1; rw [hyi]; exact h)).symm
    · exact absurd hx1 (not_lt.2 hxb.le)

theorem colp_prefix_oriented {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (p : Config n) (a b : Fin n)
    (hcolp : SameColumn p) (hpinj : Function.Injective p) (hab : a ≠ b)
    (hm : ∃ i, i ≠ a ∧ i ≠ b)
    (hA : ∀ i, i ≠ a → p a 0 < p i 0) (hB : ∀ i, i ≠ b → p i 0 < p b 0) :
    ColumnPrefixRules p a b (runRule phaseTwo form F) := by
  classical
  intro g Fr i hS h1 h2
  obtain ⟨hs0, hsm, hse, hnb⟩ := hS
  obtain ⟨m0, hm0a, hm0b⟩ := hm
  have hpc : ∀ i, p i 1 = p a 1 := fun i => hcolp i a
  have hmid : ∀ k, k ≠ a → k ≠ b → g.pos k 1 = p a 1 := fun k h1 h2 => by
    rw [(hsm k h1 h2).1, hpc]
  have hya : g.pos a 1 ≤ p a 1 := (hse a (Or.inl rfl)).1
  have hyb : g.pos b 1 ≤ p a 1 := by rw [← hpc b]; exact (hse b (Or.inr rfl)).1
  have hinj : Function.Injective g.pos := by
    intro i j hij
    apply hpinj
    apply gs_pext
    · rw [← hs0 i, ← hs0 j, hij]
    · exact hcolp i j
  have hcE : ∀ j, g.lt j = candidate → j = a ∨ j = b := by
    intro j hj
    by_contra h
    push Not at h
    rw [(hsm j h.1 h.2).2] at hj
    exact absurd hj (by decide)
  have hoffc : ∀ j, g.lt j = off → g.pos j 1 = p a 1 := by
    intro j hj
    by_cases ja : j = a
    · rw [ja] at hj ⊢; exact (hse a (Or.inl rfl)).2.2.1 hj
    by_cases jb : j = b
    · rw [jb] at hj ⊢; rw [← hpc b]; exact (hse b (Or.inr rfl)).2.2.1 hj
    exact hmid j ja jb
  have V : ColV g Fr := by
    refine ⟨hinj, h1, h2, fun j => ?_, fun j k hjk hj hk => ?_⟩
    · by_cases hja : j = a
      · exact (hse j (Or.inl hja)).2.1
      by_cases hjb : j = b
      · exact (hse j (Or.inr hjb)).2.1
      · exact Or.inl (hsm j hja hjb).2
    · exfalso
      rcases hcE j hj with rfl | rfl <;> rcases hcE k hk with rfl | rfl
      · exact hjk rfl
      · exact hnb ⟨hj, hk⟩
      · exact hnb ⟨hk, hj⟩
      · exact hjk rfl
  show columnGlobalOut _ Fr g i = columnPrefixExpected p a b Fr g i
  unfold columnPrefixExpected
  by_cases hiab : i = a ∨ i = b
  · rw [ite_eq_left hiab]
    rcases (hse i hiab).2.1 with hoff | hterm | hcand
    · rw [ite_eq_left hoff]
      rcases hiab with rfl | rfl
      · have hout := colp_endOff phaseTwo form F hF V (e := i) (e' := b) (m0 := m0) (c := p i 1)
          hab ⟨hm0a, hm0b⟩ hmid hoff ((hse i (Or.inl rfl)).2.2.1 hoff) hyb
          (fun h => hoffc b h) (hse b (Or.inr rfl)).2.1
          (Or.inl fun k hk => by rw [hs0, hs0]; exact hA k hk)
        rw [hout]
        have hc : (∃ j, (j = i ∨ j = b) ∧ g.lt j = terminal ∧ g.pos j 1 < p j 1) ↔
            (g.lt b = terminal ∧ g.pos b 1 < p i 1) := by
          constructor
          · rintro ⟨j, hj | hj, hjt, hjl⟩
            · rw [hj, hoff] at hjt; exact absurd hjt (by decide)
            · rw [hj] at hjt hjl; rw [hpc b] at hjl; exact ⟨hjt, hjl⟩
          · rintro ⟨h1, h2⟩
            exact ⟨b, Or.inr rfl, h1, by rw [hpc b]; exact h2⟩
        by_cases hC : g.lt b = terminal ∧ g.pos b 1 < p i 1
        · rw [ite_eq_left hC, ite_eq_left (hc.2 hC)]
        · rw [ite_eq_right hC, ite_eq_right (mt hc.1 hC)]
      · have hout := colp_endOff phaseTwo form F hF V (e := i) (e' := a) (m0 := m0) (c := p a 1)
          hab.symm ⟨hm0b, hm0a⟩ (fun k h1 h2 => hmid k h2 h1) hoff (hoffc i hoff) hya
          (fun h => hoffc a h) (hse a (Or.inl rfl)).2.1
          (Or.inr fun k hk => by rw [hs0, hs0]; exact hB k hk)
        rw [hout]
        have hc : (∃ j, (j = a ∨ j = i) ∧ g.lt j = terminal ∧ g.pos j 1 < p j 1) ↔
            (g.lt a = terminal ∧ g.pos a 1 < p a 1) := by
          constructor
          · rintro ⟨j, hj | hj, hjt, hjl⟩
            · rw [hj] at hjt hjl; exact ⟨hjt, hjl⟩
            · rw [hj, hoff] at hjt; exact absurd hjt (by decide)
          · rintro ⟨h1, h2⟩
            exact ⟨a, Or.inl rfl, h1, h2⟩
        by_cases hC : g.lt a = terminal ∧ g.pos a 1 < p a 1
        · rw [ite_eq_left hC, ite_eq_left (hc.2 hC)]
        · rw [ite_eq_right hC, ite_eq_right (mt hc.1 hC)]
    · rw [ite_eq_right (by rw [hterm]; decide), colp_term phaseTwo form F hF V hterm]
    · rw [ite_eq_right (by rw [hcand]; decide)]
      have hi' : g.pos i 1 < p a 1 := by
        rw [← hpc i]; exact (hse i hiab).2.2.2 hcand
      refine colp_candStay phaseTwo form F hF V hcand ?_
      rintro j hj (⟨hjc, -⟩ | ⟨hjo, hjl⟩)
      · rcases hiab with h | h <;> rcases hcE j hjc with h' | h' <;> rw [h] at hcand
        · exact hj.1 (h'.trans h.symm)
        · rw [h'] at hjc; exact hnb ⟨hcand, hjc⟩
        · rw [h'] at hjc; exact hnb ⟨hjc, hcand⟩
        · exact hj.1 (h'.trans h.symm)
      · rw [hoffc j hjo] at hjl
        linarith
  · rw [ite_eq_right hiab]
    push Not at hiab
    exact colp_mid phaseTwo form F hF V hab hiab.1 hiab.2 hmid (hsm i hiab.1 hiab.2).2 hya hyb
      (by rw [hs0, hs0]; exact hA i hiab.1) (by rw [hs0, hs0]; exact hB i hiab.2)

theorem column_prefix_rules {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (p : Config n) (a b : Fin n) (hL : ColumnLayout p a b) :
    ColumnPrefixRules p a b (runRule phaseTwo form F) := by
  obtain ⟨hcolp, hpinj, hab, hm, hord⟩ := hL
  rcases hord with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact colp_prefix_oriented phaseTwo form F hF p a b hcolp hpinj hab hm hA hB
  · intro g Fr i hS h1 h2
    have hS' : ColumnPrefixShape p b a g := by
      obtain ⟨s1, s2, s3, s4⟩ := hS
      exact ⟨s1, fun i hb ha => s2 i ha hb, fun i hi => s3 i hi.symm,
        fun h => s4 ⟨h.2, h.1⟩⟩
    have := colp_prefix_oriented phaseTwo form F hF p b a hcolp hpinj hab.symm
      (by obtain ⟨i, h1, h2⟩ := hm; exact ⟨i, h2, h1⟩) hB hA g Fr i hS' h1 h2
    rw [this]
    simp only [columnPrefixExpected, or_comm]

/-! ### The reset stages -/

theorem colp_reset_sees {n : ℕ} {q : Config n} {lo hi : Fin n} {c : ℝ}
    (hmid : ∀ i, i ≠ lo → i ≠ hi → q i 1 = c) (hlo : q lo 1 < c) (hhi : q hi 1 < c)
    (hx : ((∀ i, i ≠ lo → q lo 0 < q i 0) ∧ (∀ i, i ≠ hi → q i 0 < q hi 0)) ∨
          ((∀ i, i ≠ lo → q i 0 < q lo 0) ∧ (∀ i, i ≠ hi → q hi 0 < q i 0)))
    {i e : Fin n} (he : e = lo ∨ e = hi) (hie : e ≠ i) :
    SeesOpaque q i e := by
  intro m hmi hme hm
  obtain ⟨t, ht0, ht1, hk⟩ := gs_oseg hm
  have h0 := hk 0
  have h1 := hk 1
  by_cases hmlo : m = lo
  · subst hmlo
    have heh : e = hi := he.resolve_left (Ne.symm hme)
    subst heh
    have hil : i ≠ m := Ne.symm hmi
    have hih : i ≠ e := Ne.symm hie
    rcases hx with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have := hA i hil
      have := hB i hih
      nlinarith [mul_pos ht0 (sub_pos.2 (hB i hih))]
    · have := hA i hil
      have := hB i hih
      nlinarith [mul_pos ht0 (sub_pos.2 (hB i hih))]
  by_cases hmhi : m = hi
  · subst hmhi
    have hel : e = lo := he.resolve_right (Ne.symm hme)
    subst hel
    have hil : i ≠ e := Ne.symm hie
    have hih : i ≠ m := Ne.symm hmi
    rcases hx with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · nlinarith [mul_pos ht0 (sub_pos.2 (hA i hil)), hB i hih]
    · nlinarith [mul_pos ht0 (sub_pos.2 (hA i hil)), hB i hih]
  · have hmc := hmid m hmlo hmhi
    have hec : q e 1 < c := by rcases he with rfl | rfl <;> assumption
    have hic : q i 1 ≤ c := by
      by_cases h1' : i = lo
      · subst h1'; exact hlo.le
      by_cases h2' : i = hi
      · subst h2'; exact hhi.le
      exact (hmid i h1' h2').le
    nlinarith [mul_pos ht0 (sub_pos.2 hec)]

theorem column_reset_rules {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (p q : Config n) (a b lo hi : Fin n) (hL : ColumnLayout p a b)
    (hq0 : ∀ i, q i 0 = p i 0) (hqm : ∀ i, i ≠ a → i ≠ b → q i = p i)
    (hqe : q a 1 < p a 1 ∧ q b 1 < p b 1)
    (hlohi : (lo = a ∧ hi = b) ∨ (lo = b ∧ hi = a)) (hlt : q lo 1 < q hi 1) :
    ColumnResetRules q lo hi (runRule phaseTwo form F) := by
  classical
  obtain ⟨hcolp, hpinj, hab, -, hord⟩ := hL
  have hne : lo ≠ hi := by
    rcases hlohi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab, hab.symm]
  have hmid : ∀ i, i ≠ lo → i ≠ hi → q i 1 = p a 1 := by
    intro i h1 h2
    have : i ≠ a ∧ i ≠ b := by
      rcases hlohi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
    rw [hqm i this.1 this.2]
    exact hcolp i a
  have hhi : q hi 1 < p a 1 := by
    rcases hlohi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lt_of_lt_of_eq hqe.2 (hcolp _ _)
    · exact hqe.1
  have hlo : q lo 1 < p a 1 := hlt.trans hhi
  have hx : ((∀ i, i ≠ lo → q lo 0 < q i 0) ∧ (∀ i, i ≠ hi → q i 0 < q hi 0)) ∨
      ((∀ i, i ≠ lo → q i 0 < q lo 0) ∧ (∀ i, i ≠ hi → q hi 0 < q i 0)) := by
    simp only [hq0]
    rcases hlohi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hord
    · rcases hord with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inr ⟨hB, hA⟩
      · exact Or.inl ⟨hB, hA⟩
  have hqinj : Function.Injective q := by
    intro i j hij
    apply hpinj
    apply gs_pext
    · rw [← hq0 i, ← hq0 j, hij]
    · exact hcolp i j
  have hcandOf : ∀ (k : Fin 3) j, columnResetLights lo hi k j = candidate → j = lo ∨ j = hi := by
    intro k j h
    by_cases h1 : j = lo
    · exact Or.inl h1
    by_cases h2 : j = hi
    · exact Or.inr h2
    simp [columnResetLights, h1, h2] at h
    exact absurd h (by decide)
  intro g Fr i k hg hl h1 h2
  have V : ColV g Fr := by
    refine ⟨hg ▸ hqinj, h1, h2, fun j => ?_, fun j k' hjk hj hk => ?_⟩
    · rw [hl]
      unfold columnResetLights
      split_ifs <;> decide
    · rw [hl] at hj hk
      rw [hg]
      rcases hcandOf k j hj with rfl | rfl <;> rcases hcandOf k k' hk with rfl | rfl
      · exact absurd rfl hjk
      · exact ne_of_lt hlt
      · exact (ne_of_lt hlt).symm
      · exact absurd rfl hjk
  have hvis : ∀ j e, (e = lo ∨ e = hi) → e ≠ j → GeneralVisible g j e := fun j e he hej =>
    ⟨hej, by rw [hg]; exact colp_reset_sees hmid hlo hhi hx he hej⟩
  have hy : ∀ j, j ≠ lo → q lo 1 < q j 1 := by
    intro j hj
    by_cases hjh : j = hi
    · rw [hjh]; exact hlt
    · rw [hmid j hj hjh]; exact hlo
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  have hlo_lt : ∀ j, (g.lt j = candidate) → j = lo ∨ j = hi := fun j hj =>
    hcandOf k j (hl ▸ hj)
  by_cases hil : i = lo
  · subst hil
    rcases hk3 with rfl | rfl | rfl
    · have hc : g.lt i = candidate := by rw [hl]; simp [columnResetLights]
      have hhc : g.lt hi = candidate := by rw [hl]; simp [columnResetLights, hne.symm]
      rw [colp_candOff phaseTwo form F hF V hc (hvis i hi (Or.inr rfl) hne.symm)
        (Or.inl ⟨hhc, by rw [hg]; exact hlt⟩), hg]
      simp [columnResetExpected]
    · have hoff : g.lt i = off := by rw [hl]; simp [columnResetLights]
      have hhc : g.lt hi = candidate := by rw [hl]; simp [columnResetLights, hne.symm]
      rw [colp_wait phaseTwo form F hF V hoff (fun j hj => by rw [hg]; exact hy j hj)
        (hvis i hi (Or.inr rfl) hne.symm) hhc, hg]
      simp [columnResetExpected, columnResetLights]
    · have hoff : ∀ j, g.lt j = off := by
        intro j; rw [hl]; simp [columnResetLights]
      have hext : (∀ j, j ≠ i → g.pos i 0 < g.pos j 0) ∨ (∀ j, j ≠ i → g.pos j 0 < g.pos i 0) := by
        rw [hg]
        rcases hx with ⟨hA, -⟩ | ⟨hA, -⟩
        · exact Or.inl hA
        · exact Or.inr hA
      rw [colp_lead phaseTwo form F hF V hoff (fun j hj => by rw [hg]; exact hy j hj) hext, hg]
      simp [columnResetExpected]
  by_cases hih : i = hi
  · subst hih
    rcases hk3 with rfl | rfl | rfl
    · have hc : g.lt i = candidate := by rw [hl]; simp [columnResetLights, hil]
      rw [colp_candStay phaseTwo form F hF V hc ?_, hg]
      · simp [columnResetExpected, columnResetLights, hil]
      · rintro j hj (⟨hjc, hjl⟩ | ⟨hjo, hjl⟩)
        · rcases hlo_lt j hjc with rfl | rfl
          · rw [hg] at hjl; exact absurd (hjl.trans hlt) (lt_irrefl _)
          · exact hj.1 rfl
        · have hjl' : j ≠ lo ∧ j ≠ i := by
            constructor
            · rintro rfl; rw [hl] at hjo; simp [columnResetLights] at hjo; exact absurd hjo (by decide)
            · exact hj.1
          rw [hg, hmid j hjl'.1 hjl'.2] at hjl
          exact absurd (hjl.trans hhi) (lt_irrefl _)
    · have hc : g.lt i = candidate := by rw [hl]; simp [columnResetLights, hil]
      have hlc : g.lt lo = off := by rw [hl]; simp [columnResetLights]
      rw [colp_candOff phaseTwo form F hF V hc (hvis i lo (Or.inl rfl) hne)
        (Or.inr ⟨hlc, by rw [hg]; exact hlt⟩), hg]
      simp [columnResetExpected, hil]
    · have hoff : g.lt i = off := by rw [hl]; simp [columnResetLights, hil]
      rw [colp_stayOff phaseTwo form F hF V hoff (hvis i lo (Or.inl rfl) hne)
        (by rw [hg]; exact hlt.le) ?_, hg]
      · simp [columnResetExpected, columnResetLights, hil]
      · refine colp_notT (hvis i lo (Or.inl rfl) hne) (by rw [hg]; exact hlt) ?_
        intro j _ _ hjc
        rw [hl] at hjc
        simp [columnResetLights] at hjc; exact absurd hjc (by decide)
  -- a middle robot
  have hoff : g.lt i = off := by rw [hl]; simp [columnResetLights, hil, hih]
  have hlow : g.pos lo 1 < g.pos i 1 := by rw [hg]; exact hy i hil
  have hlowh : g.pos hi 1 < g.pos i 1 := by rw [hg, hmid i hil hih]; exact hhi
  rw [colp_stayOff phaseTwo form F hF V hoff (hvis i lo (Or.inl rfl) (Ne.symm hil)) hlow.le ?_, hg]
  · rcases hk3 with rfl | rfl | rfl <;> simp [columnResetExpected, columnResetLights, hil, hih]
  · refine colp_notT (hvis i lo (Or.inl rfl) (Ne.symm hil)) hlow ?_
    intro j hj hjl hjc
    rcases hlo_lt j hjc with rfl | rfl
    · exact ⟨hi, hvis i hi (Or.inr rfl) (Ne.symm hih), hlowh, hne.symm⟩
    · refine ⟨lo, hvis i lo (Or.inl rfl) (Ne.symm hil), hlow, hne⟩

/-! ### Fair runs -/

theorem prefixRun_seg {x y z : P} (h : y ∈ segment ℝ x z) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ k, y k = x k + t * (z k - x k) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  refine ⟨v, hv, by linarith, fun k => ?_⟩
  obtain rfl : u = 1 - v := by linarith
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The held output of a Look, as a colour and a global destination. -/
noncomputable def prefixRun_Out {n : ℕ} (rule : Rule n) (Fr : Frame) (cf : OSnap n (Fin 6))
    (j : Fin n) : Fin 6 × P :=
  let o := rule (oview .unlimited (opaqueSight n) Fr cf j)
  (o.1, Fr.toGlobal o.2)

/-- The admissible held outputs. -/
def prefixRun_Act {n : ℕ} (a b j : Fin n) (c : Fin 6) (x : P) (o : Fin 6 × P) : Prop :=
  o = (c, x) ∨ (c = off ∧ (j = a ∨ j = b) ∧ o.1 = terminal ∧ o.2 0 = x 0 ∧ o.2 1 < x 1) ∨
    (c = terminal ∧ o = (candidate, x))

/-- The per-robot invariant. -/
def prefixRun_Good {n : ℕ} (p : Config n) (a b : Fin n) (rule : Rule n) (j : Fin n)
    (x : P) (c : Fin 6) (ph : GPh n (Fin 6)) : Prop :=
  x 0 = p j 0 ∧ (j ≠ a → j ≠ b → x = p j ∧ c = off) ∧
  ((j = a ∨ j = b) → x 1 ≤ p j 1 ∧ (c = off ∨ c = terminal ∨ c = candidate) ∧
      (c = off → x 1 = p j 1) ∧ (c = candidate → x 1 < p j 1)) ∧
  (match ph with
    | .idle => c = terminal → x 1 < p j 1
    | .looked Fr _ cf => (c = terminal → x 1 < p j 1) ∧
        prefixRun_Act a b j c x (prefixRun_Out rule Fr cf j)
    | .moving y => y 0 = p j 0 ∧ y 1 ≤ x 1 ∧ (c = terminal → y 1 < p j 1) ∧
        (c ≠ terminal → y = x))

theorem prefixRun_shape {n : ℕ} {p : Config n} {a b : Fin n} {rule : Rule n}
    {g : GS n (Fin 6)} (h : ∀ j, prefixRun_Good p a b rule j (g.pos j) (g.lt j) (g.ph j))
    (hnb : ¬ (g.lt a = candidate ∧ g.lt b = candidate)) : ColumnPrefixShape p a b g :=
  ⟨fun i => (h i).1, fun i ha hb => (h i).2.1 ha hb, fun i hi => (h i).2.2.1 hi, hnb⟩

theorem prefixRun_act_expected {n : ℕ} {p : Config n} {a b : Fin n} {g : GS n (Fin 6)}
    (hs : ColumnPrefixShape p a b g) (Fr : Frame) (j : Fin n) :
    prefixRun_Act a b j (g.lt j) (g.pos j) (columnPrefixExpected p a b Fr g j) := by
  unfold columnPrefixExpected
  by_cases hj : j = a ∨ j = b
  · rw [ite_eq_left hj]
    obtain ⟨-, hl, -, -⟩ := hs.2.2.1 j hj
    by_cases ho : g.lt j = off
    · rw [ite_eq_left ho]
      split_ifs
      · exact Or.inl (by rw [ho])
      · refine Or.inr (Or.inl ⟨ho, hj, rfl, by simp [pt], ?_⟩)
        have := Fr.scale_pos
        have : 0 < 1 / Fr.scale := by positivity
        simp only [pt]
        simp
        linarith
    · rw [ite_eq_right ho]
      rcases hl with h | h | h
      · exact absurd h ho
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
      · exact Or.inl (by rw [h])
  · rw [ite_eq_right hj]
    have h := (hs.2.1 j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))).2
    exact Or.inl (by rw [h])

theorem prefixRun_look {n : ℕ} {p : Config n} {a b : Fin n} {rule : Rule n} {j : Fin n}
    {x : P} {c : Fin 6} {Fr : Frame} {τ : ℝ} {cf : OSnap n (Fin 6)}
    (h : prefixRun_Good p a b rule j x c .idle)
    (hact : prefixRun_Act a b j c x (prefixRun_Out rule Fr cf j)) :
    prefixRun_Good p a b rule j x c (.looked Fr τ cf) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hact⟩

theorem prefixRun_compute {n : ℕ} {p : Config n} {a b : Fin n} {rule : Rule n} {j : Fin n}
    {x : P} {c : Fin 6} {Fr : Frame} {τ : ℝ} {cf : OSnap n (Fin 6)}
    (h : prefixRun_Good p a b rule j x c (.looked Fr τ cf)) :
    prefixRun_Good p a b rule j x (prefixRun_Out rule Fr cf j).1
        (.moving (prefixRun_Out rule Fr cf j).2) ∧
      c.val ≤ (prefixRun_Out rule Fr cf j).1.val := by
  obtain ⟨h0, hmid, hend, hterm, hact⟩ := h
  generalize prefixRun_Out rule Fr cf j = o at hact ⊢
  rcases hact with rfl | ⟨rfl, hj, h1, h20, h21⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨h0, hmid, hend, h0, le_rfl, hterm, fun _ => rfl⟩, le_rfl⟩
  · obtain ⟨hle, -, hoff, -⟩ := hend hj
    have hx1 := hoff rfl
    refine ⟨⟨h0, fun ha hb => (hj.elim ha hb).elim, fun _ => ⟨hle, Or.inr (Or.inl h1),
      fun h => absurd (h1.symm.trans h) (by decide),
      fun h => absurd (h1.symm.trans h) (by decide)⟩,
      h20.trans h0, h21.le, fun _ => by linarith, fun h => absurd h1 h⟩, ?_⟩
    rw [h1]; decide
  · refine ⟨⟨h0, fun ha hb => absurd (hmid ha hb).2 (by decide), fun hj => ?_, h0, le_rfl,
      fun h => absurd h (by decide : (candidate : Fin 6) ≠ terminal), fun _ => rfl⟩,
      (by decide : (terminal : Fin 6).val ≤ (candidate : Fin 6).val)⟩
    obtain ⟨hle, -, -, -⟩ := hend hj
    exact ⟨hle, Or.inr (Or.inr rfl), fun h => absurd h (by decide : (candidate : Fin 6) ≠ off),
      fun _ => hterm rfl⟩

theorem prefixRun_progress {n : ℕ} {p : Config n} {a b : Fin n} {rule : Rule n} {j : Fin n}
    {x q y : P} {c : Fin 6}
    (h : prefixRun_Good p a b rule j x c (.moving y)) (hq : q ∈ segment ℝ x y) :
    prefixRun_Good p a b rule j q c (.moving y) := by
  obtain ⟨h0, hmid, hend, hy0, hy1, hyt, hyn⟩ := h
  by_cases ht : c = terminal
  · subst ht
    have hj : j = a ∨ j = b := by
      by_contra hj
      push Not at hj
      exact absurd (hmid hj.1 hj.2).2 (by decide)
    obtain ⟨t, ht0, ht1, hk⟩ := prefixRun_seg hq
    obtain ⟨hle, hl, -, -⟩ := hend hj
    have hq0 : q 0 = p j 0 := by rw [hk 0, hy0, h0]; ring
    have hq1 : y 1 ≤ q 1 ∧ q 1 ≤ x 1 := by
      rw [hk 1]
      constructor <;> nlinarith [mul_nonneg ht0 (sub_nonneg.2 hy1),
        mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hy1)]
    refine ⟨hq0, fun ha hb => (hj.elim ha hb).elim, fun _ => ⟨by linarith, hl,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, hy0, hq1.1, hyt,
      fun h => absurd rfl h⟩
  · have hyx := hyn ht
    subst hyx
    rw [segment_same, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨h0, hmid, hend, hy0, hy1, hyt, hyn⟩

theorem prefixRun_arrive {n : ℕ} {p : Config n} {a b : Fin n} {rule : Rule n} {j : Fin n}
    {x y : P} {c : Fin 6}
    (h : prefixRun_Good p a b rule j x c (.moving y)) :
    prefixRun_Good p a b rule j y c .idle := by
  obtain ⟨h0, hmid, hend, hy0, hy1, hyt, hyn⟩ := h
  by_cases ht : c = terminal
  · subst ht
    have hj : j = a ∨ j = b := by
      by_contra hj
      push Not at hj
      exact absurd (hmid hj.1 hj.2).2 (by decide)
    obtain ⟨hle, hl, -, -⟩ := hend hj
    exact ⟨hy0, fun ha hb => (hj.elim ha hb).elim, fun _ => ⟨by linarith, hl,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, hyt⟩
  · have hyx := hyn ht
    subst hyx
    exact ⟨h0, hmid, hend, fun h => absurd h ht⟩

theorem prefixRun_step {n : ℕ} {p : Config n} {a b : Fin n} {rule : Rule n}
    (hR : ColumnPrefixRules p a b rule)
    (g : GS n (Fin 6)) (fr : Fin n → Frame) (tr : Fin n → ℝ) (e : Ev n P)
    (hax : ∀ i, (fr i).R 0 1 = 0 ∧ (fr i).R 1 1 = 1)
    (hg : ∀ j, prefixRun_Good p a b rule j (g.pos j) (g.lt j) (g.ph j))
    (hnb : ¬ (g.lt a = candidate ∧ g.lt b = candidate)) :
    let g' := gstep .unlimited (opaqueSight n) .rigid rule g fr tr e
    ∀ j, prefixRun_Good p a b rule j (g'.pos j) (g'.lt j) (g'.ph j) ∧
      (g.lt j).val ≤ (g'.lt j).val := by
  intro g' j
  have hs := prefixRun_shape hg hnb
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact ⟨hg j, le_rfl⟩
  · cases hp : g.ph i with
    | idle =>
      by_cases hj : j = i
      · subst hj
        have h0 := hg j
        rw [hp] at h0
        simp only [g', gstep, hp, Function.update_self]
        refine ⟨prefixRun_look h0 ?_, le_rfl⟩
        have := hR g (fr j) j hs (hax j).1 (hax j).2
        change prefixRun_Act a b j (g.lt j) (g.pos j) (columnGlobalOut rule (fr j) g j)
        rw [this]
        exact prefixRun_act_expected hs (fr j) j
      · simp only [g', gstep, hp, Function.update_of_ne hj]
        exact ⟨hg j, le_rfl⟩
    | looked Fr τ cf => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | moving y => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
  · cases hp : g.ph i with
    | idle => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | looked Fr τ cf =>
      by_cases hj : j = i
      · subst hj
        have h0 := hg j
        rw [hp] at h0
        simp only [g', gstep, hp, Function.update_self, moveTo]
        exact prefixRun_compute h0
      · simp only [g', gstep, hp, Function.update_of_ne hj]
        exact ⟨hg j, le_rfl⟩
    | moving y => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
  · cases hp : g.ph i with
    | idle => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | looked Fr τ cf => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | moving y =>
      by_cases hq : q ∈ segment ℝ (g.pos i) y
      · by_cases hj : j = i
        · subst hj
          have h0 := hg j
          rw [hp] at h0
          simp only [g', gstep, hp, hq, ite_true, Function.update_self]
          exact ⟨prefixRun_progress h0 hq, le_rfl⟩
        · simp only [g', gstep, hp, hq, ite_true, Function.update_of_ne hj]
          exact ⟨hg j, le_rfl⟩
      · simp only [g', gstep, hp, hq, ite_false]
        exact ⟨hg j, le_rfl⟩
  · cases hp : g.ph i with
    | idle => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | looked Fr τ cf => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | moving y =>
      by_cases hj : j = i
      · subst hj
        have h0 := hg j
        rw [hp] at h0
        simp only [g', gstep, hp, Function.update_self]
        exact ⟨prefixRun_arrive h0, le_rfl⟩
      · simp only [g', gstep, hp, Function.update_of_ne hj]
        exact ⟨hg j, le_rfl⟩

theorem prefixRun_inv {n : ℕ} {p : Config n} {a b : Fin n} {rule : Rule n}
    (hR : ColumnPrefixRules p a b rule)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun rule g fr tr ev) (hax : OneAxis fr) (h0 : g 0 = initial p) :
    ∀ t, (∀ s < t, ¬ ((g s).lt a = candidate ∧ (g s).lt b = candidate)) →
      (∀ j, prefixRun_Good p a b rule j ((g t).pos j) ((g t).lt j) ((g t).ph j)) ∧
      (∀ s < t, ∀ j, ((g s).lt j).val ≤ ((g (s + 1)).lt j).val) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun j => ?_, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
    rw [h0]
    refine ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨le_rfl, Or.inl rfl, fun _ => rfl,
      fun h => absurd h (by decide : (off : Fin 6) ≠ candidate)⟩, ?_⟩
    show off = terminal → _
    intro h; exact absurd h (by decide)
  | succ t ih =>
    intro hnb
    obtain ⟨hg, hm⟩ := ih (fun s hs => hnb s (by omega))
    have hst := prefixRun_step hR (g t) (fr t) (tr t) (ev t) (hax t) hg (hnb t (by omega))
    rw [← hrun.step] at hst
    refine ⟨fun j => (hst j).1, fun s hs j => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact hm s hs j
    · exact (hst j).2

theorem prefixRun_exp_cand {n : ℕ} {p : Config n} {a b : Fin n} {Fr : Frame}
    {g : GS n (Fin 6)} {i : Fin n} (hi : i = a ∨ i = b) (ho : g.lt i ≠ off) :
    (columnPrefixExpected p a b Fr g i).1 = candidate := by
  simp [columnPrefixExpected, hi, ho]

theorem prefixRun_exp_term {n : ℕ} {p : Config n} {a b : Fin n} {Fr : Frame}
    {g : GS n (Fin 6)} {i : Fin n} (hi : i = a ∨ i = b) (ho : g.lt i = off)
    (hfree : ¬ ∃ j, (j = a ∨ j = b) ∧ g.lt j = terminal ∧ g.pos j 1 < p j 1) :
    (columnPrefixExpected p a b Fr g i).1 = terminal := by
  unfold columnPrefixExpected
  rw [ite_eq_left hi, ite_eq_left ho, ite_eq_right hfree]

theorem prefixRun_reach {n : ℕ} {p : Config n} {a b : Fin n} {rule : Rule n}
    (hab : a ≠ b) (hR : ColumnPrefixRules p a b rule)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun rule g fr tr ev) (hax : OneAxis fr) (h0 : g 0 = initial p) :
    ∃ t, (g t).lt a = candidate ∧ (g t).lt b = candidate := by
  by_contra hno
  have hnb : ∀ t, ¬ ((g t).lt a = candidate ∧ (g t).lt b = candidate) :=
    fun t h => hno ⟨t, h⟩
  have hall : ∀ t j, prefixRun_Good p a b rule j ((g t).pos j) ((g t).lt j) ((g t).ph j) :=
    fun t => (prefixRun_inv hR g fr tr ev hrun hax h0 t (fun s _ => hnb s)).1
  have hm : ∀ t i, ((g t).lt i).val ≤ ((g (t + 1)).lt i).val := fun t i =>
    (prefixRun_inv hR g fr tr ev hrun hax h0 (t + 1) (fun s _ => hnb s)).2 t
      (Nat.lt_succ_self t) i
  have hs : ∀ t, ColumnPrefixShape p a b (g t) := fun t => prefixRun_shape (hall t) (hnb t)
  have mono : ∀ i s k, ((g s).lt i).val ≤ ((g (s + k)).lt i).val := by
    intro i s k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hm (s + k) i)
  have mono' : ∀ i s t, s ≤ t → ((g s).lt i).val ≤ ((g t).lt i).val := by
    intro i s t hst
    have := mono i s (t - s)
    rwa [Nat.add_sub_cancel' hst] at this
  have le2 : ∀ t i, (i = a ∨ i = b) → ((g t).lt i).val ≤ 2 := by
    intro t i hi
    rcases ((hall t i).2.2.1 hi).2.1 with h | h | h <;> rw [h] <;> decide
  have persist : ∀ i s t, (i = a ∨ i = b) → s ≤ t → (g s).lt i = candidate →
      (g t).lt i = candidate := by
    intro i s t hi hst hc
    have h1 := mono' i s t hst
    have h2 := le2 t i hi
    rw [hc] at h1
    apply Fin.ext
    have : (candidate : Fin 6).val = 2 := rfl
    omega
  have stable : ∀ i s t, s ≤ t → (g s).lt i ≠ off → (g t).lt i ≠ off := by
    intro i s t hst hne heq
    have h1 := mono' i s t hst
    rw [heq] at h1
    exact hne (Fin.ext (by have : (off : Fin 6).val = 0 := rfl; omega))
  have expect : ∀ l c i, (i = a ∨ i = b) →
      (g c).ph i = .looked (fr l i) (tr l i) (cur (g l)) → ev c = .compute i →
      (g (c + 1)).lt i = (columnPrefixExpected p a b (fr l i) (g l) i).1 := by
    intro l c i _ hc1 hc2
    have hout := congrArg Prod.fst (hR (g l) (fr l i) i (hs l) (hax l i).1 (hax l i).2)
    exact (light_after hrun hc1 hc2).trans hout
  have lookA : ∀ i l c, (i = a ∨ i = b) →
      (g c).ph i = .looked (fr l i) (tr l i) (cur (g l)) → ev c = .compute i →
      (g l).lt i ≠ off → ∃ t, (g t).lt i = candidate := by
    intro i l c hi hc1 hc2 hne
    exact ⟨c + 1, (expect l c i hi hc1 hc2).trans (prefixRun_exp_cand hi hne)⟩
  have stepE : ∀ i t, (i = a ∨ i = b) → (g t).lt i ≠ off → ∃ u, (g u).lt i = candidate := by
    intro i t hi hne
    obtain ⟨l, c, htl, -, hc1, hc2⟩ := activity hrun i t
    exact lookA i l c hi hc1 hc2 (stable i t l htl hne)
  have lookB : ∀ i l c, (i = a ∨ i = b) →
      (g c).ph i = .looked (fr l i) (tr l i) (cur (g l)) → ev c = .compute i →
      (g l).lt i = off →
      (¬ ∃ j, (j = a ∨ j = b) ∧ (g l).lt j = terminal ∧ (g l).pos j 1 < p j 1) →
      ∃ t, (g t).lt i = candidate := by
    intro i l c hi hc1 hc2 hoff hfree
    have ht := (expect l c i hi hc1 hc2).trans (prefixRun_exp_term hi hoff hfree)
    exact stepE i (c + 1) hi (by rw [ht]; decide)
  have endE : ∀ i, (i = a ∨ i = b) → ∃ t, (g t).lt i = candidate := by
    intro i hi
    obtain ⟨l, c, -, -, hc1, hc2⟩ := activity hrun i 0
    by_cases hoff : (g l).lt i = off
    · by_cases hblk : ∃ j, (j = a ∨ j = b) ∧ (g l).lt j = terminal ∧ (g l).pos j 1 < p j 1
      · obtain ⟨j, hj, hjt, -⟩ := hblk
        have hji : j ≠ i := by
          rintro rfl
          rw [hoff] at hjt
          exact absurd hjt (by decide)
        obtain ⟨u, hu⟩ := stepE j l hj (by rw [hjt]; decide)
        obtain ⟨l2, c2, hul, -, hd1, hd2⟩ := activity hrun i u
        by_cases hoff2 : (g l2).lt i = off
        · refine lookB i l2 c2 hi hd1 hd2 hoff2 ?_
          rintro ⟨k, hk, hkt, -⟩
          have hjc := persist j u l2 hj hul hu
          have hki : k ≠ i := by
            rintro rfl
            rw [hoff2] at hkt
            exact absurd hkt (by decide)
          have hkj : k ≠ j := by
            rintro rfl
            rw [hjc] at hkt
            exact absurd hkt (by decide)
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            rcases hk with rfl | rfl <;> simp_all
        · exact lookA i l2 c2 hi hd1 hd2 hoff2
      · exact lookB i l c hi hc1 hc2 hoff hblk
    · exact lookA i l c hi hc1 hc2 hoff
  obtain ⟨t1, h1⟩ := endE a (Or.inl rfl)
  obtain ⟨t2, h2⟩ := endE b (Or.inr rfl)
  exact hnb (max t1 t2) ⟨persist a t1 _ (Or.inl rfl) (le_max_left _ _) h1,
    persist b t2 _ (Or.inr rfl) (le_max_right _ _) h2⟩

theorem column_prefix_run {n : ℕ} (rule : Rule n) (p : Config n) (a b : Fin n)
    (hL : ColumnLayout p a b) (hR : ColumnPrefixRules p a b rule)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun rule g fr tr ev) (hax : OneAxis fr) (h0 : g 0 = initial p) :
    ∃ t, ColumnCandidates p a b (g t) ∧ PendingNoops rule (g t) := by
  classical
  have hex := prefixRun_reach hL.2.2.1 hR g fr tr ev hrun hax h0
  refine ⟨Nat.find hex, ?_⟩
  have hboth := Nat.find_spec hex
  have hg := (prefixRun_inv hR g fr tr ev hrun hax h0 (Nat.find hex)
    (fun s hs => Nat.find_min hex hs)).1
  set T := Nat.find hex
  have hnt : ∀ j, (g T).lt j ≠ terminal := by
    intro j hj
    by_cases hje : j = a ∨ j = b
    · rcases hje with rfl | rfl
      · rw [hboth.1] at hj; exact absurd hj (by decide)
      · rw [hboth.2] at hj; exact absurd hj (by decide)
    · push Not at hje
      rw [((hg j).2.1 hje.1 hje.2).2] at hj
      exact absurd hj (by decide)
  have hcand : ∀ j, (j = a ∨ j = b) → (g T).lt j = candidate := by
    rintro j (rfl | rfl)
    · exact hboth.1
    · exact hboth.2
  refine ⟨⟨fun i => (hg i).1, fun i ha hb => (hg i).2.1 ha hb, fun i hi =>
    ⟨((hg i).2.2.1 hi).2.2.2 (hcand i hi), hcand i hi⟩⟩, fun i => ?_⟩
  have hgi := hg i
  cases hp : (g T).ph i with
  | idle => trivial
  | moving y =>
    rw [hp] at hgi
    exact hgi.2.2.2.2.2.2 (hnt i)
  | looked Fr τ cf =>
    rw [hp] at hgi
    obtain ⟨-, -, hend, -, hact⟩ := hgi
    rcases hact with hact | ⟨hoff, hi, -⟩ | ⟨ht, -⟩
    · exact ⟨congrArg Prod.fst hact, congrArg Prod.snd hact⟩
    · rw [hcand i hi] at hoff; exact absurd hoff (by decide)
    · exact absurd ht (hnt i)

def columnStagePending {n : ℕ} (rule : Rule n) (a : Fin n)
    (new : Fin 6) (s : GS n (Fin 6)) : Prop :=
  ∀ i, match s.ph i with
    | .idle => True
    | .moving y => y = s.pos i
    | .looked Fr _ cf =>
        let out := rule (oview .unlimited (opaqueSight n) Fr cf i)
        (out.1 = s.lt i ∨ (i = a ∧ out.1 = new)) ∧ Fr.toGlobal out.2 = s.pos i

theorem column_stage_step {n : ℕ} (rule : Rule n) (a : Fin n) (new : Fin 6)
    (s : GS n (Fin 6)) (fs : Fin n → Frame) (ts : Fin n → ℝ) (e : Ev n P)
    (h : columnStagePending rule a new s)
    (hlook : ∀ i, columnGlobalOut rule (fs i) s i =
      ((if i = a then new else s.lt i), s.pos i)) :
    let s' := gstep .unlimited (opaqueSight n) .rigid rule s fs ts e
    s'.pos = s.pos ∧
      ((s'.lt = s.lt ∧ columnStagePending rule a new s') ∨
       (s'.lt = Function.update s.lt a new ∧ PendingNoops rule s')) := by
  classical
  cases e with
  | idle =>
    exact ⟨rfl, Or.inl ⟨rfl, h⟩⟩
  | look i =>
    cases he : s.ph i with
    | moving y => simp [gstep, he, h]
    | looked Fr τ cf => simp [gstep, he, h]
    | idle =>
      simp only [gstep, he]
      refine ⟨trivial, Or.inl ⟨trivial, fun j => ?_⟩⟩
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        have hl := congrArg Prod.fst (hlook i)
        have ht := congrArg Prod.snd (hlook i)
        refine ⟨?_, ht⟩
        by_cases hi : i = a
        · exact Or.inr ⟨hi, by simpa [columnGlobalOut, hi] using hl⟩
        · exact Or.inl (by simpa [columnGlobalOut, hi] using hl)
      · simpa only [Function.update_of_ne hj] using h j
  | compute i =>
    cases he : s.ph i with
    | idle => simp [gstep, he, h]
    | moving y => simp [gstep, he, h]
    | looked Fr τ cf =>
      let out := rule (oview .unlimited (opaqueSight n) Fr cf i)
      have hi : (out.1 = s.lt i ∨ i = a ∧ out.1 = new) ∧
          Fr.toGlobal out.2 = s.pos i := by simpa [columnStagePending, he, out] using h i
      simp only [gstep, he, moveTo]
      change True ∧
        ((Function.update s.lt i out.1 = s.lt ∧ _) ∨
          (Function.update s.lt i out.1 = Function.update s.lt a new ∧ _))
      refine ⟨trivial, ?_⟩
      rcases hi.1 with hs | ⟨ha, hs⟩
      · rw [hs, Function.update_eq_self]
        refine Or.inl ⟨rfl, fun j => ?_⟩
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self] using hi.2
        · simpa only [Function.update_of_ne hj] using h j
      · subst a
        refine Or.inr ⟨by rw [hs], fun j => ?_⟩
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self] using hi.2
        · have hj' := h j
          simp only [Function.update_of_ne hj]
          cases hjph : s.ph j with
          | idle => simp
          | moving y => simpa [hjph] using hj'
          | looked Fr' τ' cf' =>
            simpa [hjph, hj] using hj'
  | progress i q =>
    cases he : s.ph i with
    | idle => simp [gstep, he, h]
    | looked Fr τ cf => simp [gstep, he, h]
    | moving y =>
      have hy : y = s.pos i := by simpa [he] using h i
      by_cases hq : q ∈ segment ℝ (s.pos i) y
      · have hq' : q = s.pos i := by simpa [hy] using hq
        simp [gstep, he, hq', Function.update_eq_self, h]
      · simp [gstep, he, hq, h]
  | arrive i =>
    cases he : s.ph i with
    | idle => simp [gstep, he, h]
    | looked Fr τ cf => simp [gstep, he, h]
    | moving y =>
      have hy : y = s.pos i := by simpa [he] using h i
      simp only [gstep, he, hy, Function.update_eq_self]
      refine ⟨trivial, Or.inl ⟨trivial, fun j => ?_⟩⟩
      by_cases hj : j = i
      · subst j
        simp [Function.update_self]
      · simpa only [Function.update_of_ne hj] using h j

theorem column_stage_progress {n : ℕ} (rule : Rule n) (a : Fin n) (new : Fin 6)
    (q : Config n) (ls : Fin n → Fin 6) (hne : ls a ≠ new)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun rule g fr tr ev) (hax : OneAxis fr) (t : ℕ)
    (hpos : (g t).pos = q) (hlt : (g t).lt = ls) (hN : PendingNoops rule (g t))
    (hRule : ∀ (s : GS n (Fin 6)) (Fr : Frame) (i : Fin n), s.pos = q → s.lt = ls →
      Fr.R 0 1 = 0 → Fr.R 1 1 = 1 → columnGlobalOut rule Fr s i =
        ((if i = a then new else ls i), q i)) :
    ∃ u ≥ t, (g u).pos = q ∧ (g u).lt = Function.update ls a new ∧ PendingNoops rule (g u) := by
  classical
  by_contra! hfail
  have hg (k : ℕ) : (g (t + k)).pos = q ∧ (g (t + k)).lt = ls ∧
      columnStagePending rule a new (g (t + k)) := by
    induction k with
    | zero =>
      refine ⟨hpos, hlt, fun i => ?_⟩
      have hi := hN i
      simp only [Nat.add_zero]
      cases he : (g t).ph i with
      | idle => trivial
      | moving y => simpa [he] using hi
      | looked Fr τ cf =>
        have hh := hi
        rw [he] at hh
        exact ⟨Or.inl hh.1, hh.2⟩
    | succ k ih =>
      have hs := column_stage_step rule a new (g (t + k)) (fr (t + k)) (tr (t + k))
        (ev (t + k)) ih.2.2 (fun i => by
          rw [ih.1, ih.2.1]
          exact hRule _ _ _ ih.1 ih.2.1 (hax _ _).1 (hax _ _).2)
      rw [← hrun.step] at hs
      refine ⟨hs.1.trans ih.1, ?_⟩
      rcases hs.2 with ⟨hs', hpend⟩ | ⟨hs', hpend⟩
      · exact ⟨hs'.trans ih.2.1, hpend⟩
      · have heq := hs'.trans (congrArg (fun f => Function.update f a new) ih.2.1)
        exact False.elim (hfail (t + k + 1) (by omega) (hs.1.trans ih.1) heq hpend)
  have hafter (u : ℕ) (hu : t ≤ u) := by
    have hs := hg (u - t)
    rwa [Nat.add_sub_of_le hu] at hs
  obtain ⟨l, c, htl, hlc, hph, he⟩ := activity hrun a t
  have hl := hafter l htl
  have hc := hafter (c+1) (by omega)
  have hout := hRule (g l) (fr l a) a hl.1 hl.2.1 (hax _ _).1 (hax _ _).2
  have hn := light_after hrun hph he
  rw [hc.2.1] at hn
  exact hne (hn.trans (by simpa [columnGlobalOut] using congrArg Prod.fst hout))

theorem column_reset_run {n : ℕ} (rule : Rule n) (q : Config n) (lo hi : Fin n)
    (hne : lo ≠ hi) (hR : ColumnResetRules q lo hi rule)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun rule g fr tr ev) (hax : OneAxis fr) (t0 : ℕ)
    (hpos : (g t0).pos = q) (hlt : (g t0).lt = columnResetLights lo hi 0)
    (hpend : PendingNoops rule (g t0)) :
    ∃ t, (g t).pos = q ∧ (g t).lt = Function.update (columnResetLights lo hi 2) lo leader ∧
      PendingNoops rule (g t) := by
  classical
  let ls := columnResetLights lo hi
  have hl0 : ls 0 lo ≠ off := by
    simp [ls, columnResetLights]; decide
  have hl1 : ls 1 hi ≠ off := by
    simp [ls, columnResetLights, hne.symm]; decide
  have hl2 : ls 2 lo ≠ leader := by
    simp [ls, columnResetLights]; decide
  have hu01 : Function.update (ls 0) lo off = ls 1 := by
    funext i
    by_cases hil : i = lo
    · subst i
      simp [ls, columnResetLights]
    · simp [ls, columnResetLights, hil]
  have hu12 : Function.update (ls 1) hi off = ls 2 := by
    funext i
    by_cases hih : i = hi
    · subst i
      simp [ls, columnResetLights, hne.symm]
    · by_cases hil : i = lo
      · subst i
        simp [ls, columnResetLights, hne]
      · simp [ls, columnResetLights, hih, hil]
  obtain ⟨u, -, hpu, hlu, hnu⟩ :=
    column_stage_progress rule lo off q (ls 0) hl0 g fr tr ev hrun hax t0 hpos hlt hpend
      (fun s Fr i hp hl h0 h1 => by
        rw [hR s Fr i 0 hp hl h0 h1]
        simp [columnResetExpected, ls])
  rw [hu01] at hlu
  obtain ⟨v, -, hpv, hlv, hnv⟩ :=
    column_stage_progress rule hi off q (ls 1) hl1 g fr tr ev hrun hax u hpu hlu hnu
      (fun s Fr i hp hl h0 h1 => by
        rw [hR s Fr i 1 hp hl h0 h1]
        simp [columnResetExpected, ls])
  rw [hu12] at hlv
  obtain ⟨w, -, hpw, hlw, hnw⟩ :=
    column_stage_progress rule lo leader q (ls 2) hl2 g fr tr ev hrun hax v hpv hlv hnv
      (fun s Fr i hp hl h0 h1 => by
        rw [hR s Fr i 2 hp hl h0 h1]
        simp [columnResetExpected, ls])
  exact ⟨w, hpw, hlw, hnw⟩

end MobilityMatters.Survey.PatternFormation.BoseOpaque
