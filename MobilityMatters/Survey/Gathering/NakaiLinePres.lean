module

public import MobilityMatters.Survey.Gathering.NakaiLineInv

@[expose] public section

/-!
# Nakai et al., three robots: the line-phase modes are kept by every step (G, GPa, C3a)

`proof/gathering-lights-async.md` §8, step 3.  Preservation of the gathered mode `G`, of the
gathering on the E point `GPa` and of the return to S `C3a` (with its hand-over to stage 1 of the
next cycle, `C1` on the two points, clean).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

variable {s s' : S1} {i : Fin 3}

/-! ## Small facts -/

theorem cur1_fst (s : S1) (j : Fin 3) : (cur1 s j).1 = s.x j := rfl
theorem cur1_snd (s : S1) (j : Fin 3) : (cur1 s j).2 = s.c j := rfl

theorem cur1_congr (hx : s'.x = s.x) (hc : s'.c = s.c) : cur1 s' = cur1 s := by
  funext j; simp [cur1, hx, hc]

theorem stat_pend {w : Fin 3} {d : ℝ} (h : s.ph i = .pend w d) : Stat s i := by
  intro y hy; rw [h] at hy; cases hy

theorem stat_idle (h : s.ph i = .idle) : Stat s i := by
  intro y hy; rw [h] at hy; cases hy

theorem pendIs_mv {y : ℝ} {Q : Fin 3 → ℝ → Prop} (h : s.ph i = .mv y) : PendIs s i Q := by
  intro w d hd; rw [h] at hd; cases hd

theorem pendIs_idle {Q : Fin 3 → ℝ → Prop} (h : s.ph i = .idle) : PendIs s i Q := by
  intro w d hd; rw [h] at hd; cases hd

theorem mvIn_pend {w : Fin 3} {d : ℝ} {Q : ℝ → Prop} (h : s.ph i = .pend w d) : MvIn s i Q := by
  intro y hy; rw [h] at hy; cases hy

theorem mvIn_idle {Q : ℝ → Prop} (h : s.ph i = .idle) : MvIn s i Q := by
  intro y hy; rw [h] at hy; cases hy

theorem pendIs_pend {w : Fin 3} {d : ℝ} {Q : Fin 3 → ℝ → Prop} (h : s.ph i = .pend w d)
    (hQ : Q w d) : PendIs s i Q := by
  intro w' d' hd; rw [h] at hd; cases hd; exact hQ

theorem pendIs_get {w : Fin 3} {d : ℝ} {Q : Fin 3 → ℝ → Prop} (hP : PendIs s i Q)
    (h : s.ph i = .pend w d) : Q w d := hP w d h

theorem mvIn_mv {y : ℝ} {Q : ℝ → Prop} (h : s.ph i = .mv y) (hQ : Q y) : MvIn s i Q := by
  intro y' hy; rw [h] at hy; cases hy; exact hQ

theorem stat_mv {y : ℝ} (h : s.ph i = .mv y) (hy : y = s.x i) : Stat s i := by
  intro y' hy'; rw [h] at hy'; cases hy'; exact hy

theorem stat_congr {j : Fin 3} (hx : s'.x j = s.x j) (hph : s'.ph j = s.ph j) : Stat s' j ↔ Stat s j := by
  unfold Stat; rw [hx, hph]

theorem pendIs_congr {j : Fin 3} {Q : Fin 3 → ℝ → Prop} (hph : s'.ph j = s.ph j) :
    PendIs s' j Q ↔ PendIs s j Q := by
  unfold PendIs; rw [hph]

theorem mvIn_congr {j : Fin 3} {Q : ℝ → Prop} (hph : s'.ph j = s.ph j) : MvIn s' j Q ↔ MvIn s j Q := by
  unfold MvIn; rw [hph]

/-- A stationary robot's progress or arrival leaves it where it is. -/
theorem prog_stat (hP : Prog i s s') (hs : Stat s i) : s' = s := by
  obtain ⟨y, z, h0, hz, hc, hph, hx, hxi⟩ := hP.view
  have hy := hs y h0
  rw [hy] at hz
  have := uIcc_self_eq hz
  apply S1.ext' _ hc hph
  funext j; by_cases hj : j = i
  · subst hj; rw [hxi, this]
  · exact hx j hj

theorem arr_stat (hA : Arr i s s') (hs : Stat s i) :
    s'.x = s.x ∧ s'.c = s.c ∧ (∀ j, j ≠ i → s'.ph j = s.ph j) ∧ s'.ph i = .idle := by
  obtain ⟨y, h0, hc, hj, hxi, hph⟩ := hA.view
  have hy := hs y h0
  refine ⟨?_, hc, fun j h => (hj j h).2, hph⟩
  funext j; by_cases h : j = i
  · subst h; rw [hxi, hy]
  · exact (hj j h).1

/-- Two occupied points: they are the ends, and every robot is on one of them. -/
theorem two_pts {cf : Cf1} (h : (occ1 cf).card = 2) :
    lo1 cf < hi1 cf ∧ ∀ j, (cf j).1 = lo1 cf ∨ (cf j).1 = hi1 cf := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h
  have hlo := lo1_mem cf; have hhi := hi1_mem cf
  rw [he] at hlo hhi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hlo hhi
  have hlt : lo1 cf < hi1 cf := by
    rcases lt_or_eq_of_le (lo1_le_hi1 cf) with h1 | h1
    · exact h1
    · exfalso
      have ha : a ∈ occ1 cf := by rw [he]; simp
      have hb : b ∈ occ1 cf := by rw [he]; simp
      have := lo1_le cf ha; have := le_hi1 cf ha; have := lo1_le cf hb; have := le_hi1 cf hb
      exact hab (by linarith)
  refine ⟨hlt, fun j => ?_⟩
  have hj := mem_occ1 cf j
  rw [he] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hlo with h1 | h1 <;> rcases hhi with h2 | h2 <;> rcases hj with h3 | h3
  all_goals first
    | (left; rw [h3, h1]; done)
    | (right; rw [h3, h2]; done)
    | (exfalso; rw [h1, h2] at hlt; exact lt_irrefl _ hlt)

/-! ## Where `lumi1` sends a robot -/

/-- `lumi1` sends a robot to its own point, to the midpoint, to an end or to the E point. -/
theorem lumi1_dest (cf : Cf1) (i : Fin 3) (b : Bool) :
    (lumi1 cf i b).2 = (cf i).1 ∨ (lumi1 cf i b).2 = mid1 cf ∨ (lumi1 cf i b).2 = lo1 cf ∨
      (lumi1 cf i b).2 = hi1 cf ∨ (lumi1 cf i b).2 ∈ ptsOf cf cE := by
  have hpn : pn1 cf i b = lo1 cf ∨ pn1 cf i b = hi1 cf := by
    unfold pn1; split_ifs <;> simp
  have hpE : num1 cf cE = 1 → pE1 cf ∈ ptsOf cf cE := by
    intro h1
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 (by rw [← num1_eq]; exact h1)
    rw [pE1, ePts1_eq, he, avg1_singleton]; simp
  rcases colset1_cases cf with ⟨-, -, -, hc⟩ | ⟨-, -, -, hc⟩ | ⟨-, -, -, hc⟩ | ⟨-, -, -, hc⟩ |
    ⟨-, -, -, hc⟩ | ⟨-, -, -, hc⟩ | ⟨-, -, -, hc⟩
  · rw [lumi1_S hc]; split_ifs
    · left; rfl
    · right; left; rfl
    · left; rfl
    · rcases hpn with h | h
      · right; right; left; exact h
      · right; right; right; left; exact h
  · rw [lumi1_M hc]; left; rfl
  · rw [lumi1_E hc]; split_ifs <;> first | (left; rfl) | (right; left; rfl)
  · rw [lumi1_SM hc]; split_ifs <;> first | (left; rfl) | (right; left; rfl)
  · rw [lumi1_SE hc]; split_ifs <;> first | (left; rfl) | (right; left; rfl)
  · rw [lumi1_ME hc]; split_ifs with h1
    · right; right; right; right; exact hpE h1.1
    · left; rfl
    · left; rfl
    · left; rfl
  · rw [lumi1_SME hc]; split_ifs <;> first | (left; rfl) | (right; left; rfl)

/-- On one point, `lumi1` keeps every robot there. -/
theorem lumi1_one {cf : Cf1} {g : ℝ} (h : ∀ j, (cf j).1 = g) (i : Fin 3) (b : Bool) :
    (lumi1 cf i b).2 = g := by
  have hlo : lo1 cf = g := lo1_eq ⟨0, h 0⟩ (fun j => (h j).ge)
  have hhi : hi1 cf = g := hi1_eq ⟨0, h 0⟩ (fun j => (h j).le)
  rcases lumi1_dest cf i b with h1 | h1 | h1 | h1 | h1
  · rw [h1, h i]
  · rw [h1, mid1, hlo, hhi]; ring
  · rw [h1, hlo]
  · rw [h1, hhi]
  · obtain ⟨j, -, hj⟩ := mem_ptsOf.1 h1; rw [← hj, h j]

/-! ## G -/

theorem pres_G {g : ℝ} (h : InvG g s) (hs : Step1 s s') : InvG g s' := by
  rcases hs with rfl | ⟨i, hL | hC | hP | hA⟩
  · exact h
  · obtain ⟨hx, hc, hph, -, b, hpi⟩ := hL.view
    intro j
    by_cases hj : j = i
    · subst hj
      exact ⟨by rw [hx]; exact (h j).1, mvIn_pend hpi,
        pendIs_pend hpi (lumi1_one (fun k => (h k).1) j b)⟩
    · obtain ⟨h1, h2, h3⟩ := h j
      exact ⟨by rw [hx]; exact h1, (mvIn_congr (hph j hj)).2 h2, (pendIs_congr (hph j hj)).2 h3⟩
  · obtain ⟨w, d, y, h0, hcut, hx, hj, hci, hphi⟩ := hC.view
    intro j
    by_cases hji : j = i
    · subst hji
      have hd := (h j).2.2 w d h0
      have hy : y = g := by rw [hd, ← (h j).1] at hcut; rw [cut_self hcut, (h j).1]
      exact ⟨by rw [hx]; exact (h j).1, mvIn_mv hphi hy, pendIs_mv hphi⟩
    · obtain ⟨h1, h2, h3⟩ := h j
      exact ⟨by rw [hx]; exact h1, (mvIn_congr (hj j hji).2).2 h2, (pendIs_congr (hj j hji).2).2 h3⟩
  · have hst : Stat s i := fun y hy => by rw [(h i).2.1 y hy, (h i).1]
    rw [prog_stat hP hst]; exact h
  · have hst : Stat s i := fun y hy => by rw [(h i).2.1 y hy, (h i).1]
    obtain ⟨hx, -, hph, hphi⟩ := arr_stat hA hst
    intro j
    by_cases hji : j = i
    · subst hji
      exact ⟨by rw [hx]; exact (h j).1, mvIn_idle hphi, pendIs_idle hphi⟩
    · obtain ⟨h1, h2, h3⟩ := h j
      exact ⟨by rw [hx]; exact h1, (mvIn_congr (hph j hji)).2 h2, (pendIs_congr (hph j hji)).2 h3⟩

/-! ## GPa -/

theorem pres_GPa {g : ℝ} (h : InvGPa g s) (hs : Step1 s s') : InvGPa g s' := by
  rcases hs with rfl | ⟨i, hL | hC | hP | hA⟩
  · exact h
  · obtain ⟨hx, hc, hph, -, b, hpi⟩ := hL.view
    have ev := eval_GPa (cf := cur1 s) (g := g) h.someE (fun j hj => (h.eAt j hj).1)
      (fun j hj => (h.sAt j hj).1) i b
    simp only [cur1_snd, cur1_fst] at ev
    refine ⟨by rw [hc]; exact h.someE, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hc] at hj
      obtain ⟨h1, h2, h3⟩ := h.eAt j hj
      by_cases hji : j = i
      · subst hji
        refine ⟨by rw [hx]; exact h1, stat_pend hpi, pendIs_pend hpi ?_⟩
        rw [ev.1 hj]; exact ⟨rfl, rfl⟩
      · exact ⟨by rw [hx]; exact h1, (stat_congr (by rw [hx]) (hph j hji)).2 h2,
          (pendIs_congr (hph j hji)).2 h3⟩
    · rw [hc] at hj
      obtain ⟨h1, h2, h3⟩ := h.sAt j hj
      by_cases hji : j = i
      · subst hji
        refine ⟨by rw [hx]; exact h1, stat_pend hpi, pendIs_pend hpi ?_⟩
        rcases ev.2.1 hj with e | e
        · rw [e]; exact Or.inr ⟨cS_ne_cM', rfl⟩
        · rw [e]; exact Or.inr ⟨cM_ne_cE'.symm, rfl⟩
      · exact ⟨by rw [hx]; exact h1, (stat_congr (by rw [hx]) (hph j hji)).2 h2,
          (pendIs_congr (hph j hji)).2 h3⟩
    · rw [hc] at hj
      by_cases hji : j = i
      · subst hji
        refine pendIs_pend hpi ?_
        rcases ev.2.2 hj with e | e | ⟨e, he⟩
        · rw [e]; left; rfl
        · rw [e]; left; rfl
        · rw [e, hx]; right; exact ⟨rfl, he, he⟩
      · exact (pendIs_congr (hph j hji)).2 (by rw [hx]; exact h.mPend j hj)
  · obtain ⟨w, d, y, h0, hcut, hx, hj, hci, hphi⟩ := hC.view
    -- the outcome of robot i
    have hout : (s.c i = cE → w = cE ∧ y = g ∧ s.x i = g) ∧
        (s.c i = cS → (w = cM) ∨ (w ≠ cM ∧ y = g ∧ s.x i = g)) ∧
        (s.c i = cM → w = cM ∨ (w = cE ∧ y = g ∧ s.x i = g)) := by
      refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
      · obtain ⟨h1, -, h3⟩ := h.eAt i hi
        obtain ⟨rfl, rfl⟩ := h3 w d h0
        rw [h1] at hcut; exact ⟨rfl, cut_self hcut, h1⟩
      · obtain ⟨h1, -, h3⟩ := h.sAt i hi
        rcases h3 w d h0 with h4 | ⟨h4, rfl⟩
        · exact Or.inl h4
        · rw [h1] at hcut; exact Or.inr ⟨h4, cut_self hcut, h1⟩
      · rcases h.mPend i hi w d h0 with h4 | ⟨h4, rfl, h5⟩
        · exact Or.inl h4
        · rw [h5] at hcut; exact Or.inr ⟨h4, cut_self hcut, h5⟩
    refine ⟨?_, fun j hj' => ?_, fun j hj' => ?_, fun j hj' => ?_⟩
    · obtain ⟨k, hk⟩ := h.someE
      by_cases hki : k = i
      · subst hki; exact ⟨k, by rw [hci]; exact (hout.1 hk).1⟩
      · exact ⟨k, by rw [(hj k hki).1]; exact hk⟩
    · by_cases hji : j = i
      · subst hji
        rw [hci] at hj'; subst hj'
        have hy : y = g ∧ s.x j = g := by
          rcases col3 (s.c j) with hc' | hc' | hc'
          · rcases hout.2.1 hc' with h4 | ⟨-, h5, h6⟩
            · exact absurd h4 (by decide)
            · exact ⟨h5, h6⟩
          · rcases hout.2.2 hc' with h4 | ⟨-, h5, h6⟩
            · exact absurd h4 (by decide)
            · exact ⟨h5, h6⟩
          · exact ⟨(hout.1 hc').2.1, (hout.1 hc').2.2⟩
        refine ⟨by rw [hx]; exact hy.2, stat_mv hphi (by rw [hx, hy.1, hy.2]), pendIs_mv hphi⟩
      · rw [(hj j hji).1] at hj'
        obtain ⟨h1, h2, h3⟩ := h.eAt j hj'
        exact ⟨by rw [hx]; exact h1, (stat_congr (by rw [hx]) (hj j hji).2).2 h2,
          (pendIs_congr (hj j hji).2).2 h3⟩
    · by_cases hji : j = i
      · subst hji
        rw [hci] at hj'; subst hj'
        have hy : y = g ∧ s.x j = g := by
          rcases col3 (s.c j) with hc' | hc' | hc'
          · rcases hout.2.1 hc' with h4 | ⟨-, h5, h6⟩
            · exact absurd h4 (by decide)
            · exact ⟨h5, h6⟩
          · rcases hout.2.2 hc' with h4 | ⟨h4, -⟩
            · exact absurd h4 (by decide)
            · exact absurd h4 (by decide)
          · exact absurd (hout.1 hc').1 (by decide)
        refine ⟨by rw [hx]; exact hy.2, stat_mv hphi (by rw [hx, hy.1, hy.2]), pendIs_mv hphi⟩
      · rw [(hj j hji).1] at hj'
        obtain ⟨h1, h2, h3⟩ := h.sAt j hj'
        exact ⟨by rw [hx]; exact h1, (stat_congr (by rw [hx]) (hj j hji).2).2 h2,
          (pendIs_congr (hj j hji).2).2 h3⟩
    · by_cases hji : j = i
      · subst hji; exact pendIs_mv hphi
      · rw [(hj j hji).1] at hj'
        exact (pendIs_congr (hj j hji).2).2 (by rw [hx]; exact h.mPend j hj')
  · obtain ⟨y, z, h0, hz, hc, hph, hx, hxi⟩ := hP.view
    by_cases hM : s.c i = cM
    · refine ⟨by rw [hc]; exact h.someE, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hc] at hj
        have hji : j ≠ i := by intro e; subst e; rw [hM] at hj; exact absurd hj (by decide)
        obtain ⟨h1, h2, h3⟩ := h.eAt j hj
        exact ⟨by rw [hx j hji]; exact h1, (stat_congr (hx j hji) (by rw [hph])).2 h2,
          (pendIs_congr (by rw [hph])).2 h3⟩
      · rw [hc] at hj
        have hji : j ≠ i := by intro e; subst e; rw [hM] at hj; exact absurd hj (by decide)
        obtain ⟨h1, h2, h3⟩ := h.sAt j hj
        exact ⟨by rw [hx j hji]; exact h1, (stat_congr (hx j hji) (by rw [hph])).2 h2,
          (pendIs_congr (by rw [hph])).2 h3⟩
      · rw [hc] at hj
        by_cases hji : j = i
        · subst hji; exact (pendIs_congr (s := s) (s' := s') (by rw [hph])).2 (pendIs_mv h0)
        · rw [hx j hji]; exact (pendIs_congr (s := s) (s' := s') (by rw [hph])).2 (h.mPend j hj)
    · have hst : Stat s i := by
        rcases col3 (s.c i) with hc' | hc' | hc'
        · exact (h.sAt i hc').2.1
        · exact absurd hc' hM
        · exact (h.eAt i hc').2.1
      rw [prog_stat hP hst]; exact h
  · obtain ⟨y, h0, hc, hj, hxi, hphi⟩ := hA.view
    refine ⟨by rw [hc]; exact h.someE, fun j hj' => ?_, fun j hj' => ?_, fun j hj' => ?_⟩
    · rw [hc] at hj'
      obtain ⟨h1, h2, h3⟩ := h.eAt j hj'
      by_cases hji : j = i
      · subst hji
        refine ⟨by rw [hxi, h2 y h0, h1], stat_idle hphi, pendIs_idle hphi⟩
      · exact ⟨by rw [(hj j hji).1]; exact h1, (stat_congr (hj j hji).1 (hj j hji).2).2 h2,
          (pendIs_congr (hj j hji).2).2 h3⟩
    · rw [hc] at hj'
      obtain ⟨h1, h2, h3⟩ := h.sAt j hj'
      by_cases hji : j = i
      · subst hji
        refine ⟨by rw [hxi, h2 y h0, h1], stat_idle hphi, pendIs_idle hphi⟩
      · exact ⟨by rw [(hj j hji).1]; exact h1, (stat_congr (hj j hji).1 (hj j hji).2).2 h2,
          (pendIs_congr (hj j hji).2).2 h3⟩
    · rw [hc] at hj'
      by_cases hji : j = i
      · subst hji; exact pendIs_idle hphi
      · rw [pendIs_congr (hj j hji).2, (hj j hji).1]; exact h.mPend j hj'

/-- The record of `GPa` either stays or turns into `G`; the invariant follows. -/
theorem upd_GPa (g : ℝ) (s : S1) : upd s (.GPa g) = if InvG g s then .G g else .GPa g := rfl

end MobilityMatters.Survey.Gathering.Nakai
