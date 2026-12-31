module

public import MobilityMatters.Survey.Gathering.NakaiLinePres

@[expose] public section

/-!
# Nakai et al., three robots: the cycle modes are kept by every step (C1, C2, C3a)

`proof/gathering-lights-async.md` §8, step 3.  Stage 1 (`C1`) hands over to stage 2 (`C2`) when the
last S robot leaves for the midpoint, or to `GPa` when an S robot turns E; stage 2 hands over to
`C3a` / `C3b` / `G` when the last M robot turns E, or to `GPa` (one E point, nobody off it will write
E); `C3a` hands over to a clean stage 1 on its two points.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

variable {s s' : S1} {i : Fin 3}

theorem ePos_eq {g : ℝ} (hE : ∃ i, s.c i = cE) (h : ∀ i, s.c i = cE → s.x i = g) : ePos s = g := by
  unfold ePos; rw [dif_pos hE]; exact h _ hE.choose_spec

theorem upd_C1_eq (P Q : ℝ) (d : Bool) (s : S1) : upd s (.C1 P Q d) =
    if ∃ i, s.c i = cE then .GPa (ePos s) else if ∀ i, s.c i ≠ cS then .C2 P Q d else .C1 P Q d := rfl

theorem upd_C2_eq (P Q : ℝ) (d : Bool) (s : S1) : upd s (.C2 P Q d) =
    if ∀ i, s.c i ≠ cM then
        (if (occ1 (cur1 s)).card = 1 then .G (s.x 0)
          else if (occ1 (cur1 s)).card = 2 then .C3a P Q d
          else .C3b (lo1 (cur1 s)) (hi1 (cur1 s)))
      else if GPaCond s then .GPa (ePos s) else .C2 P Q d := rfl

theorem upd_C3a_eq (P Q : ℝ) (d : Bool) (s : S1) : upd s (.C3a P Q d) =
    if ∀ i, s.c i = cS then .C1 (lo1 (cur1 s)) (hi1 (cur1 s)) false else .C3a P Q d := rfl

theorem stay_C1 {P Q : ℝ} {d : Bool} (h : InvC1 P Q d s) : LInv s (upd s (.C1 P Q d)) := by
  rw [upd_C1_eq, if_neg (fun ⟨i, hi⟩ => h.noE i hi)]
  obtain ⟨k, hk⟩ := h.someS
  rw [if_neg (fun h' => h' k hk)]; exact h

/-! ## C3a -/

/-- Two points, all S, nobody moving, every pending outcome `(S, own)`: a clean stage 1. -/
theorem C1_of_two (htwo : (occ1 (cur1 s)).card = 2) (hS : ∀ i, s.c i = cS) (hst : ∀ i, Stat s i)
    (hp : ∀ i, PendIs s i (fun w d => w = cS ∧ d = s.x i)) :
    InvC1 (lo1 (cur1 s)) (hi1 (cur1 s)) false s := by
  obtain ⟨hlt, hpos⟩ := two_pts htwo
  simp only [cur1_fst] at hpos
  have hlo := lo1_mem (cur1 s); have hhi := hi1_mem (cur1 s)
  obtain ⟨a, ha⟩ := mem_occ1_iff.1 hlo; obtain ⟨b, hb⟩ := mem_occ1_iff.1 hhi
  refine ⟨hlt, fun j hj => ?_, ⟨0, hS 0⟩, fun j _ => hpos j, fun j _ => hst j, fun j _ => ?_,
    fun j => ?_, fun j y hy => ?_, fun j hj => absurd (hS j ▸ hj) (by decide), fun _ => ⟨⟨a, ha⟩, ⟨b, hb⟩⟩,
    fun _ j hj => absurd (hS j ▸ hj) (by decide)⟩
  · rw [hS j] at hj; exact absurd hj (by decide)
  · intro w d' hwd
    exact Or.inr (Or.inl (hp j w d' hwd))
  · exact ⟨lo1_le _ (mem_occ1 (cur1 s) j), le_hi1 _ (mem_occ1 (cur1 s) j)⟩
  · rw [hst j y hy]; exact ⟨lo1_le _ (mem_occ1 (cur1 s) j), le_hi1 _ (mem_occ1 (cur1 s) j)⟩

theorem pres_C3a {P Q : ℝ} {d : Bool} (h : InvC3a P Q d s) (hs : Step1 s s') :
    LInv s' (upd s' (.C3a P Q d)) := by
  have notAllS : ∀ t : S1, (∃ j, t.c j = cE) → ¬ ∀ j, t.c j = cS := by
    rintro t ⟨k, hk⟩ h'; rw [h' k] at hk; exact absurd hk (by decide)
  rcases hs with rfl | ⟨i, hL | hC | hP | hA⟩
  · rw [upd_C3a_eq, if_neg (notAllS _ h.someE)]; exact h
  · obtain ⟨hx, hc, hph, -, b, hpi⟩ := hL.view
    have ev := eval_C3a (cf := cur1 s) h.noM h.someE h.two i b
    rw [upd_C3a_eq, if_neg (by rw [hc]; exact notAllS s h.someE)]
    have hcur := cur1_congr hx hc
    refine ⟨h.lt, by rw [hc]; exact h.noM, by rw [hc]; exact h.someE, by rw [hcur]; exact h.two,
      fun j => ?_, fun j => ?_, fun j => by rw [hx]; exact h.inI j, fun hd j => by rw [hx]; exact h.inJ hd j⟩
    · by_cases hji : j = i
      · subst hji; exact stat_pend hpi
      · exact (stat_congr (by rw [hx]) (hph j hji)).2 (h.stat j)
    · by_cases hji : j = i
      · subst hji
        refine pendIs_pend hpi ?_
        rw [ev, hx, hc]; exact ⟨cS_ne_cM', rfl, fun _ => rfl⟩
      · rw [hx, hc]; exact (pendIs_congr (hph j hji)).2 (h.pend j)
  · obtain ⟨w, d', y, h0, hcut, hx, hj, hci, hphi⟩ := hC.view
    obtain ⟨hw, hd, hwS⟩ := h.pend i w d' h0
    rw [hd] at hcut
    have hy := cut_self hcut
    have hcur : ∀ j, s'.x j = s.x j := fun j => by rw [hx]
    have hst' : ∀ j, Stat s' j := by
      intro j
      by_cases hji : j = i
      · subst hji; exact stat_mv hphi (by rw [hy, hx])
      · exact (stat_congr (hcur j) (hj j hji).2).2 (h.stat j)
    have hpend' : ∀ j, PendIs s' j (fun w d => w ≠ cM ∧ d = s'.x j ∧ (s'.c j = cS → w = cS)) := by
      intro j
      by_cases hji : j = i
      · subst hji; exact pendIs_mv hphi
      · rw [hx, (hj j hji).1]; exact (pendIs_congr (hj j hji).2).2 (h.pend j)
    have htwo : (occ1 (cur1 s')).card = 2 := by
      have : cur1 s' = fun j => (s.x j, s'.c j) := by funext j; simp [cur1, hx]
      have e : occ1 (cur1 s') = occ1 (cur1 s) := by simp [occ1, cur1, hx]
      rw [e]; exact h.two
    have hnM : ∀ j, s'.c j ≠ cM := by
      intro j
      by_cases hji : j = i
      · subst hji; rw [hci]; exact hw
      · rw [(hj j hji).1]; exact h.noM j
    rw [upd_C3a_eq]
    by_cases hall : ∀ j, s'.c j = cS
    · rw [if_pos hall]
      refine C1_of_two htwo hall hst' (fun j w' d'' hwd => ?_)
      obtain ⟨-, h2, h3⟩ := hpend' j w' d'' hwd
      exact ⟨h3 (hall j), h2⟩
    · rw [if_neg hall]
      have hE : ∃ j, s'.c j = cE := by
        push_neg at hall; obtain ⟨j, hj'⟩ := hall
        rcases col3 (s'.c j) with h1 | h1 | h1
        · exact absurd h1 hj'
        · exact absurd h1 (hnM j)
        · exact ⟨j, h1⟩
      exact ⟨h.lt, hnM, hE, htwo, hst', hpend', fun j => by rw [hx]; exact h.inI j,
        fun hd j => by rw [hx]; exact h.inJ hd j⟩
  · rw [prog_stat hP (h.stat i), upd_C3a_eq, if_neg (notAllS s h.someE)]; exact h
  · obtain ⟨hx, hc, hph, hphi⟩ := arr_stat hA (h.stat i)
    rw [upd_C3a_eq, if_neg (by rw [hc]; exact notAllS s h.someE)]
    have hcur := cur1_congr hx hc
    refine ⟨h.lt, by rw [hc]; exact h.noM, by rw [hc]; exact h.someE, by rw [hcur]; exact h.two,
      fun j => ?_, fun j => ?_, fun j => by rw [hx]; exact h.inI j, fun hd j => by rw [hx]; exact h.inJ hd j⟩
    · by_cases hji : j = i
      · subst hji; exact stat_idle hphi
      · exact (stat_congr (by rw [hx]) (hph j hji)).2 (h.stat j)
    · by_cases hji : j = i
      · subst hji; exact pendIs_idle hphi
      · rw [hx, hc]; exact (pendIs_congr (hph j hji)).2 (h.pend j)

/-! ## C1 -/

/-- The pending outcomes allowed for an S robot in stage 1. -/
def SPend1 (P Q : ℝ) (dty : Bool) (s : S1) (j : Fin 3) (w : Fin 3) (d : ℝ) : Prop :=
  (w = cM ∧ d = (P + Q) / 2) ∨ (w = cS ∧ d = s.x j) ∨
    (w = cE ∧ d = s.x j ∧ ∀ k, s.c k = cS → s.x k = s.x j) ∨
    (dty = true ∧ w = cM ∧ (d = s.x j ∨ d = P ∨ d = Q))

theorem sPend1_mono {P Q : ℝ} {dty : Bool} {j : Fin 3} {w : Fin 3} {d : ℝ}
    (hxj : s'.x j = s.x j) (hS : ∀ k, s'.c k = cS → s.c k = cS ∧ s'.x k = s.x k)
    (h : SPend1 P Q dty s j w d) : SPend1 P Q dty s' j w d := by
  unfold SPend1 at h ⊢
  rw [hxj]
  rcases h with h | h | ⟨h1, h2, h3⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, fun k hk => ?_⟩))
    obtain ⟨a, b⟩ := hS k hk; rw [b]; exact h3 k a
  · exact Or.inr (Or.inr (Or.inr h))

/-- A *Compute* in stage 1 after which robot `i` shows M, inside the segment (and, in a clean cycle,
in the shrunk segment, which it never left if it does not move). -/
theorem C1_comp_M {P Q : ℝ} {d : Bool} (h : InvC1 P Q d s) {y : ℝ}
    (hx : s'.x = s.x) (hj : ∀ j, j ≠ i → s'.c j = s.c j ∧ s'.ph j = s.ph j)
    (hci : s'.c i = cM) (hphi : s'.ph i = .mv y) (hyI : P ≤ y ∧ y ≤ Q)
    (hJ : d = false → (y = s.x i → InJ P Q (s.x i)) ∧ InJ P Q y) :
    LInv s' (upd s' (.C1 P Q d)) := by
  have hnE : ∀ j, s'.c j ≠ cE := by
    intro j; by_cases hji : j = i
    · subst hji; rw [hci]; decide
    · rw [(hj j hji).1]; exact h.noE j
  have hSS : ∀ k, s'.c k = cS → s.c k = cS ∧ s'.x k = s.x k := by
    intro k hk
    by_cases hki : k = i
    · subst hki; rw [hci] at hk; exact absurd hk (by decide)
    · rw [(hj k hki).1] at hk; exact ⟨hk, by rw [hx]⟩
  have hne : ∀ k, s'.c k = cS → k ≠ i := by
    intro k hk e; subst e; rw [hci] at hk; exact absurd hk (by decide)
  have hmv : ∀ j, MvIn s' j (fun y => P ≤ y ∧ y ≤ Q) := by
    intro j; by_cases hji : j = i
    · subst hji; exact mvIn_mv hphi hyI
    · exact (mvIn_congr (hj j hji).2).2 (h.mvI j)
  have hjM : d = false → ∀ j, s'.c j = cM → (Stat s' j → InJ P Q (s'.x j)) ∧ MvIn s' j (InJ P Q) := by
    intro hd j hj'
    by_cases hji : j = i
    · subst hji
      refine ⟨fun hst => ?_, mvIn_mv hphi (hJ hd).2⟩
      have := hst y hphi; rw [hx] at this ⊢; exact (hJ hd).1 this
    · rw [(hj j hji).1] at hj'
      obtain ⟨a, b⟩ := h.jM hd j hj'
      exact ⟨fun hst => by rw [hx]; exact a ((stat_congr (by rw [hx]) (hj j hji).2).1 hst),
        (mvIn_congr (hj j hji).2).2 b⟩
  rw [upd_C1_eq, if_neg (fun ⟨k, hk⟩ => hnE k hk)]
  by_cases hS : ∀ k, s'.c k ≠ cS
  · -- the last S robot left: stage 2
    rw [if_pos hS]
    refine ⟨h.lt, hS, ⟨i, hci⟩, fun j => by rw [hx]; exact h.inI j, hmv,
      fun j hj' => absurd hj' (hnE j), fun j hj' => absurd hj' (hnE j), fun j hj' => ?_, fun hd j => ?_⟩
    · by_cases hji : j = i
      · subst hji; exact pendIs_mv hphi
      · rw [(hj j hji).1] at hj'
        rw [hx]
        exact (pendIs_congr (hj j hji).2).2 (fun w d' hwd => Or.inl (h.mPend j hj' w d' hwd))
    · have hcj : s'.c j = cM := by
        rcases col3 (s'.c j) with h1 | h1 | h1
        · exact absurd h1 (hS j)
        · exact h1
        · exact absurd h1 (hnE j)
      by_cases hji : j = i
      · exact hjM hd j hcj
      · exact hjM hd j hcj
  · rw [if_neg hS]
    push_neg at hS
    refine ⟨h.lt, hnE, hS, fun j hj' => ?_, fun j hj' => ?_, fun j hj' => ?_, fun j => by rw [hx]; exact h.inI j,
      hmv, fun j hj' => ?_, fun hall => absurd (hall i) (by rw [hci]; decide), hjM⟩
    · obtain ⟨a, b⟩ := hSS j hj'; rw [b]; exact h.sPos j a
    · have hji := hne j hj'
      rw [(hj j hji).1] at hj'
      exact (stat_congr (by rw [hx]) (hj j hji).2).2 (h.sStat j hj')
    · have hji := hne j hj'
      rw [(hj j hji).1] at hj'
      exact (pendIs_congr (hj j hji).2).2 (fun w d' hwd =>
        sPend1_mono (by rw [hx]) hSS (h.sPend j hj' w d' hwd))
    · by_cases hji : j = i
      · subst hji; exact pendIs_mv hphi
      · rw [(hj j hji).1] at hj'
        rw [hx]; exact (pendIs_congr (hj j hji).2).2 (h.mPend j hj')

theorem pres_C1 {P Q : ℝ} {d : Bool} (h : InvC1 P Q d s) (hs : Step1 s s') :
    LInv s' (upd s' (.C1 P Q d)) := by
  have hm : P ≤ (P + Q) / 2 ∧ (P + Q) / 2 ≤ Q := by constructor <;> linarith [h.lt]
  rcases hs with rfl | ⟨i, hL | hC | hP | hA⟩
  · exact stay_C1 h
  · -- a Look
    obtain ⟨hx, hc, hph, hidle, b, hpi⟩ := hL.view
    have ev := eval_C1 (cf := cur1 s) h.lt h.noE h.someS h.sPos h.inI h.allS i b
    apply stay_C1
    refine ⟨h.lt, by rw [hc]; exact h.noE, by rw [hc]; exact h.someS, by rw [hc, hx]; exact h.sPos,
      fun j hj' => ?_, fun j hj' => ?_, by rw [hx]; exact h.inI, fun j => ?_, fun j hj' => ?_,
      by rw [hc, hx]; exact h.allS, fun hd j hj' => ?_⟩
    · rw [hc] at hj'
      by_cases hji : j = i
      · subst hji; exact stat_pend hpi
      · exact (stat_congr (by rw [hx]) (hph j hji)).2 (h.sStat j hj')
    · rw [hc] at hj'
      by_cases hji : j = i
      · subst hji
        refine pendIs_pend hpi ?_
        rcases ev.1 hj' with e | ⟨e, he⟩
        · rw [e]; exact Or.inl ⟨rfl, rfl⟩
        · rw [e, hx, hc]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, he⟩))
      · rw [hx, hc]; exact (pendIs_congr (hph j hji)).2 (h.sPend j hj')
    · by_cases hji : j = i
      · subst hji; exact mvIn_pend hpi
      · exact (mvIn_congr (hph j hji)).2 (h.mvI j)
    · rw [hc] at hj'
      by_cases hji : j = i
      · subst hji
        refine pendIs_pend hpi ?_
        rw [ev.2 hj', hx]; exact ⟨rfl, rfl⟩
      · rw [hx]; exact (pendIs_congr (hph j hji)).2 (h.mPend j hj')
    · rw [hc] at hj'
      obtain ⟨a, b'⟩ := h.jM hd j hj'
      by_cases hji : j = i
      · subst hji
        exact ⟨fun _ => by rw [hx]; exact a (stat_idle hidle), mvIn_pend hpi⟩
      · exact ⟨fun hst => by rw [hx]; exact a ((stat_congr (by rw [hx]) (hph j hji)).1 hst),
          (mvIn_congr (hph j hji)).2 b'⟩
  · -- a Compute
    obtain ⟨w, d', y, h0, hcut, hx, hj, hci, hphi⟩ := hC.view
    rcases col3 (s.c i) with hcS | hcM | hcE
    · have hxi := h.sPos i hcS
      have hxI := h.inI i
      rcases h.sPend i hcS w d' h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hall⟩ | ⟨hd, rfl, hd'⟩
      · -- to the midpoint
        refine C1_comp_M h hx hj hci hphi (cut_mem hxI hm hcut) (fun _ => ⟨fun e => ?_, cut_inJ h.lt hxi hcut⟩)
        exact absurd e (cut_ne h.lt hxi hcut)
      · -- stays S
        have hy := cut_self hcut
        apply stay_C1
        have hSS : ∀ k, s'.c k = cS → s.c k = cS ∧ s'.x k = s.x k := by
          intro k hk; by_cases hki : k = i
          · subst hki; exact ⟨hcS, by rw [hx]⟩
          · rw [(hj k hki).1] at hk; exact ⟨hk, by rw [hx]⟩
        refine ⟨h.lt, fun j => ?_, ⟨i, hci⟩, fun j hj' => ?_, fun j hj' => ?_, fun j hj' => ?_,
          by rw [hx]; exact h.inI, fun j => ?_, fun j hj' => ?_, fun hall => ?_, fun hd j hj' => ?_⟩
        · by_cases hji : j = i
          · subst hji; rw [hci]; decide
          · rw [(hj j hji).1]; exact h.noE j
        · obtain ⟨a, b⟩ := hSS j hj'; rw [b]; exact h.sPos j a
        · by_cases hji : j = i
          · subst hji; exact stat_mv hphi (by rw [hy, hx])
          · rw [(hj j hji).1] at hj'
            exact (stat_congr (by rw [hx]) (hj j hji).2).2 (h.sStat j hj')
        · by_cases hji : j = i
          · subst hji; exact pendIs_mv hphi
          · rw [(hj j hji).1] at hj'
            exact (pendIs_congr (hj j hji).2).2 (fun w d' hwd =>
              sPend1_mono (by rw [hx]) hSS (h.sPend j hj' w d' hwd))
        · by_cases hji : j = i
          · subst hji; exact mvIn_mv hphi (by rw [hy]; exact hxI)
          · exact (mvIn_congr (hj j hji).2).2 (h.mvI j)
        · by_cases hji : j = i
          · subst hji; rw [hci] at hj'; exact absurd hj' (by decide)
          · rw [(hj j hji).1] at hj'
            rw [hx]; exact (pendIs_congr (hj j hji).2).2 (h.mPend j hj')
        · have : ∀ k, s.c k = cS := by
            intro k; by_cases hki : k = i
            · subst hki; exact hcS
            · rw [← (hj k hki).1]; exact hall k
          rw [hx]; exact h.allS this
        · by_cases hji : j = i
          · subst hji; rw [hci] at hj'; exact absurd hj' (by decide)
          · rw [(hj j hji).1] at hj'
            obtain ⟨a, b⟩ := h.jM hd j hj'
            exact ⟨fun hst => by rw [hx]; exact a ((stat_congr (by rw [hx]) (hj j hji).2).1 hst),
              (mvIn_congr (hj j hji).2).2 b⟩
      · -- turns E: gathering on its point
        have hy := cut_self hcut
        have hE : ∀ k, s'.c k = cE → k = i := by
          intro k hk; by_contra hki; rw [(hj k hki).1] at hk; exact h.noE k hk
        have hpos : ePos s' = s.x i := ePos_eq ⟨i, hci⟩ (fun k hk => by rw [hE k hk, hx])
        rw [upd_C1_eq, if_pos ⟨i, hci⟩, hpos]
        refine ⟨⟨i, hci⟩, fun j hj' => ?_, fun j hj' => ?_, fun j hj' => ?_⟩
        · rw [hE j hj']
          exact ⟨by rw [hx], stat_mv hphi (by rw [hy, hx]), pendIs_mv hphi⟩
        · have hji : j ≠ i := by intro e; subst e; rw [hci] at hj'; exact absurd hj' (by decide)
          rw [(hj j hji).1] at hj'
          refine ⟨by rw [hx]; exact hall j hj', (stat_congr (by rw [hx]) (hj j hji).2).2 (h.sStat j hj'),
            (pendIs_congr (hj j hji).2).2 (fun w d' hwd => ?_)⟩
          rcases h.sPend j hj' w d' hwd with ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨-, h1, -⟩
          · exact Or.inl h1
          · exact Or.inr ⟨by rw [h1]; decide, by rw [h2, hall j hj']⟩
          · exact Or.inr ⟨by rw [h1]; decide, by rw [h2, hall j hj']⟩
          · exact Or.inl h1
        · have hji : j ≠ i := by intro e; subst e; rw [hci] at hj'; exact absurd hj' (by decide)
          rw [(hj j hji).1] at hj'
          exact (pendIs_congr (hj j hji).2).2 (fun w d' hwd => Or.inl (h.mPend j hj' w d' hwd).1)
      · -- dirty: to its own point or to an end
        have hdI : P ≤ d' ∧ d' ≤ Q := by
          rcases hd' with rfl | rfl | rfl
          · exact hxI
          · exact ⟨le_rfl, h.lt.le⟩
          · exact ⟨h.lt.le, le_rfl⟩
        exact C1_comp_M h hx hj hci hphi (cut_mem hxI hdI hcut) (fun hd2 => absurd (hd.symm.trans hd2) (by decide))
    · -- an M robot
      obtain ⟨rfl, rfl⟩ := h.mPend i hcM w d' h0
      have hy := cut_self hcut
      exact C1_comp_M h hx hj hci hphi (by rw [hy]; exact h.inI i) (fun hd => by
        have := (h.jM hd i hcM).1 (stat_pend h0)
        exact ⟨fun _ => this, by rw [hy]; exact this⟩)
    · exact absurd hcE (h.noE i)
  · -- a progress
    by_cases hcS : s.c i = cS
    · rw [prog_stat hP (h.sStat i hcS)]; exact stay_C1 h
    · obtain ⟨y, z, h0, hz, hc, hph, hx, hxi⟩ := hP.view
      have hyI := h.mvI i y h0
      have hzI : P ≤ z ∧ z ≤ Q := uIcc_sub (h.inI i) hyI hz
      have hSS : ∀ k, s'.c k = cS → s'.x k = s.x k := by
        intro k hk; rw [hc] at hk; by_cases hki : k = i
        · subst hki; exact absurd hk hcS
        · exact hx k hki
      apply stay_C1
      refine ⟨h.lt, by rw [hc]; exact h.noE, by rw [hc]; exact h.someS, fun j hj' => ?_, fun j hj' => ?_,
        fun j hj' => ?_, fun j => ?_, fun j => (mvIn_congr (by rw [hph])).2 (h.mvI j), fun j hj' => ?_,
        fun hall => absurd (hc ▸ hall i) hcS, fun hd j hj' => ?_⟩
      · rw [hSS j hj']; rw [hc] at hj'; exact h.sPos j hj'
      · rw [hc] at hj'
        have hji : j ≠ i := by intro e; subst e; exact hcS hj'
        exact (stat_congr (hx j hji) (by rw [hph])).2 (h.sStat j hj')
      · rw [hc] at hj'
        have hji : j ≠ i := by intro e; subst e; exact hcS hj'
        exact (pendIs_congr (by rw [hph])).2 (fun w d' hwd =>
          sPend1_mono (hx j hji) (fun k hk => ⟨by rw [← hc]; exact hk, hSS k hk⟩) (h.sPend j hj' w d' hwd))
      · by_cases hji : j = i
        · subst hji; rw [hxi]; exact hzI
        · rw [hx j hji]; exact h.inI j
      · rw [hc] at hj'
        by_cases hji : j = i
        · subst hji; exact (pendIs_congr (by rw [hph])).2 (pendIs_mv h0)
        · rw [hx j hji]; exact (pendIs_congr (by rw [hph])).2 (h.mPend j hj')
      · rw [hc] at hj'
        obtain ⟨a, b⟩ := h.jM hd j hj'
        by_cases hji : j = i
        · subst hji
          refine ⟨fun hst => ?_, (mvIn_congr (by rw [hph])).2 b⟩
          have e := hst y (by rw [hph]; exact h0)
          rw [← e]; exact b y h0
        · exact ⟨fun hst => by rw [hx j hji]; exact a ((stat_congr (hx j hji) (by rw [hph])).1 hst),
            (mvIn_congr (by rw [hph])).2 b⟩
  · -- an arrival
    by_cases hcS : s.c i = cS
    · obtain ⟨hx, hc, hph, hphi⟩ := arr_stat hA (h.sStat i hcS)
      apply stay_C1
      refine ⟨h.lt, by rw [hc]; exact h.noE, by rw [hc]; exact h.someS, by rw [hc, hx]; exact h.sPos,
        fun j hj' => ?_, fun j hj' => ?_, by rw [hx]; exact h.inI, fun j => ?_, fun j hj' => ?_,
        by rw [hc, hx]; exact h.allS, fun hd j hj' => ?_⟩
      · rw [hc] at hj'
        by_cases hji : j = i
        · subst hji; exact stat_idle hphi
        · exact (stat_congr (by rw [hx]) (hph j hji)).2 (h.sStat j hj')
      · rw [hc] at hj'
        by_cases hji : j = i
        · subst hji; exact pendIs_idle hphi
        · rw [hx, hc]; exact (pendIs_congr (hph j hji)).2 (h.sPend j hj')
      · by_cases hji : j = i
        · subst hji; exact mvIn_idle hphi
        · exact (mvIn_congr (hph j hji)).2 (h.mvI j)
      · rw [hc] at hj'
        by_cases hji : j = i
        · subst hji; exact pendIs_idle hphi
        · rw [hx]; exact (pendIs_congr (hph j hji)).2 (h.mPend j hj')
      · rw [hc] at hj'
        have hji : j ≠ i := by intro e; subst e; rw [hcS] at hj'; exact absurd hj' (by decide)
        obtain ⟨a, b⟩ := h.jM hd j hj'
        exact ⟨fun hst => by rw [hx]; exact a ((stat_congr (by rw [hx]) (hph j hji)).1 hst),
          (mvIn_congr (hph j hji)).2 b⟩
    · obtain ⟨y, h0, hc, hj, hxi, hphi⟩ := hA.view
      have hyI := h.mvI i y h0
      have hSS : ∀ k, s'.c k = cS → s'.x k = s.x k := by
        intro k hk; rw [hc] at hk; by_cases hki : k = i
        · subst hki; exact absurd hk hcS
        · exact (hj k hki).1
      apply stay_C1
      refine ⟨h.lt, by rw [hc]; exact h.noE, by rw [hc]; exact h.someS, fun j hj' => ?_, fun j hj' => ?_,
        fun j hj' => ?_, fun j => ?_, fun j => ?_, fun j hj' => ?_,
        fun hall => absurd (hc ▸ hall i) hcS, fun hd j hj' => ?_⟩
      · rw [hSS j hj']; rw [hc] at hj'; exact h.sPos j hj'
      · rw [hc] at hj'
        have hji : j ≠ i := by intro e; subst e; exact hcS hj'
        exact (stat_congr (hj j hji).1 (hj j hji).2).2 (h.sStat j hj')
      · rw [hc] at hj'
        have hji : j ≠ i := by intro e; subst e; exact hcS hj'
        exact (pendIs_congr (hj j hji).2).2 (fun w d' hwd =>
          sPend1_mono (hj j hji).1 (fun k hk => ⟨by rw [← hc]; exact hk, hSS k hk⟩) (h.sPend j hj' w d' hwd))
      · by_cases hji : j = i
        · subst hji; rw [hxi]; exact hyI
        · rw [(hj j hji).1]; exact h.inI j
      · by_cases hji : j = i
        · subst hji; exact mvIn_idle hphi
        · exact (mvIn_congr (hj j hji).2).2 (h.mvI j)
      · rw [hc] at hj'
        by_cases hji : j = i
        · subst hji; exact pendIs_idle hphi
        · rw [(hj j hji).1]; exact (pendIs_congr (hj j hji).2).2 (h.mPend j hj')
      · rw [hc] at hj'
        obtain ⟨a, b⟩ := h.jM hd j hj'
        by_cases hji : j = i
        · subst hji
          exact ⟨fun _ => by rw [hxi]; exact b y h0, mvIn_idle hphi⟩
        · exact ⟨fun hst => by rw [(hj j hji).1]; exact a ((stat_congr (hj j hji).1 (hj j hji).2).1 hst),
            (mvIn_congr (hj j hji).2).2 b⟩

/-! ## C2 -/

/-- Three occupied points: one robot strictly inside, the two others on the two ends. -/
theorem three_pts {cf : Cf1} (h : (occ1 cf).card = 3) :
    ∃ j, lo1 cf < (cf j).1 ∧ (cf j).1 < hi1 cf ∧ (∀ k, k ≠ j → (cf k).1 = lo1 cf ∨ (cf k).1 = hi1 cf) ∧
      (∀ k k', k ≠ j → k' ≠ j → k ≠ k' → (cf k).1 ≠ (cf k').1) := by
  have hinj : Function.Injective fun j => (cf j).1 := by
    have h' : (Finset.univ.image fun j => (cf j).1).card = (Finset.univ : Finset (Fin 3)).card := by
      rw [← occ1, h]; simp
    intro a b hab
    exact Finset.injOn_of_card_image_eq h' (Finset.mem_univ a) (Finset.mem_univ b) hab
  obtain ⟨a, ha⟩ := mem_occ1_iff.1 (lo1_mem cf)
  obtain ⟨b, hb⟩ := mem_occ1_iff.1 (hi1_mem cf)
  have hab : a ≠ b := by
    intro e; subst e
    have hall : ∀ k, (cf k).1 = (cf a).1 := fun k => le_antisymm
      (by rw [hb]; exact le_hi1 cf (mem_occ1 cf k)) (by rw [ha]; exact lo1_le cf (mem_occ1 cf k))
    have := hinj ((hall 0).trans (hall 1).symm); exact absurd this (by decide)
  obtain ⟨j, hja, hjb⟩ := exists_third a b hab
  have hall : ∀ k, k = a ∨ k = b ∨ k = j := fun k => fin3_third hab hja.symm hjb.symm k
  have hlo := lo1_le cf (mem_occ1 cf j); have hhi := le_hi1 cf (mem_occ1 cf j)
  refine ⟨j, lt_of_le_of_ne hlo (fun e => hja (hinj (ha.trans e))),
    lt_of_le_of_ne hhi (fun e => hjb (hinj (e.trans hb.symm)).symm), fun k hk => ?_, fun k k' hk hk' hkk' => ?_⟩
  · rcases hall k with rfl | rfl | rfl
    · exact Or.inl ha
    · exact Or.inr hb
    · exact absurd rfl hk
  · exact fun e => hkk' (hinj e)

/-- The pending outcomes allowed for an M robot in stage 2. -/
def MPend2 (s : S1) (j : Fin 3) (w : Fin 3) (d : ℝ) : Prop :=
  (w = cM ∧ d = s.x j) ∨ (w = cE ∧ d = s.x j) ∨ (w = cM ∧ ∃ k, s.c k = cE ∧ d = s.x k)

theorem mPend2_mono {j : Fin 3} {w : Fin 3} {d : ℝ} (hxj : s'.x j = s.x j)
    (hE : ∀ k, s.c k = cE → s'.c k = cE ∧ s'.x k = s.x k) (h : MPend2 s j w d) : MPend2 s' j w d := by
  unfold MPend2 at h ⊢
  rw [hxj]
  rcases h with h | h | ⟨h1, k, hk, hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨a, b⟩ := hE k hk
    exact Or.inr (Or.inr ⟨h1, k, a, by rw [b, hd]⟩)

/-- Stage 2 without the requirement that an M robot is left. -/
structure W2 (P Q : ℝ) (dty : Bool) (s : S1) : Prop where
  lt : P < Q
  noS : ∀ i, s.c i ≠ cS
  inI : ∀ i, P ≤ s.x i ∧ s.x i ≤ Q
  mvI : ∀ i, MvIn s i (fun y => P ≤ y ∧ y ≤ Q)
  eStat : ∀ i, s.c i = cE → Stat s i
  ePend : ∀ i, s.c i = cE → PendIs s i (fun w d => w = cE ∧ d = s.x i)
  mPend : ∀ i, s.c i = cM → PendIs s i (MPend2 s i)
  jA : dty = false → ∀ i, (Stat s i → InJ P Q (s.x i)) ∧ MvIn s i (InJ P Q)

theorem W2.of (h : InvC2 P Q d s) : W2 P Q d s :=
  ⟨h.lt, h.noS, h.inI, h.mvI, h.eStat, h.ePend, h.mPend, h.jA⟩

/-- **The hand-over of stage 2.** -/
theorem C2_handover {P Q : ℝ} {d : Bool} (h : W2 P Q d s) : LInv s (upd s (.C2 P Q d)) := by
  rw [upd_C2_eq]
  by_cases hnM : ∀ i, s.c i ≠ cM
  · rw [if_pos hnM]
    have hallE : ∀ i, s.c i = cE := by
      intro i; rcases col3 (s.c i) with h1 | h1 | h1
      · exact absurd h1 (h.noS i)
      · exact absurd h1 (hnM i)
      · exact h1
    have hst : ∀ i, Stat s i := fun i => h.eStat i (hallE i)
    have hpd : ∀ i, PendIs s i (fun w d => w = cE ∧ d = s.x i) := fun i => h.ePend i (hallE i)
    by_cases h1 : (occ1 (cur1 s)).card = 1
    · rw [if_pos h1]
      have hall : ∀ i, s.x i = s.x 0 := by
        intro i
        exact Finset.card_le_one.1 h1.le _ (mem_occ1 (cur1 s) i) _ (mem_occ1 (cur1 s) 0)
      intro i
      refine ⟨hall i, fun y hy => by rw [hst i y hy, hall i], fun w d' hwd => ?_⟩
      rw [(hpd i w d' hwd).2, hall i]
    · rw [if_neg h1]
      by_cases h2 : (occ1 (cur1 s)).card = 2
      · rw [if_pos h2]
        exact ⟨h.lt, hnM, ⟨0, hallE 0⟩, h2, hst, fun i w d' hwd => ⟨by rw [(hpd i w d' hwd).1]; decide,
          (hpd i w d' hwd).2, fun hS => absurd hS (h.noS i)⟩, h.inI, fun hd i => (h.jA hd i).1 (hst i)⟩
      · rw [if_neg h2]
        have h3 : (occ1 (cur1 s)).card = 3 := by
          have : (occ1 (cur1 s)).card ≤ 3 := by
            unfold occ1; exact Finset.card_image_le.trans (by simp)
          have hne := (occ1_ne (cur1 s)).card_pos
          omega
        obtain ⟨j, hj1, hj2, hk, hkk⟩ := three_pts h3
        refine ⟨lt_trans hj1 hj2, hallE, j, hj1, hj2, hk, hkk, fun y hy => ?_, fun w d' hwd => ?_,
          fun k _ => ⟨hst k, fun w d' hwd => ⟨(hpd k w d' hwd).2, Or.inl (hpd k w d' hwd).1⟩⟩⟩
        · rw [hst j y hy]; exact Set.left_mem_uIcc
        · exact ⟨(hpd j w d' hwd).1, Or.inl (hpd j w d' hwd).2⟩
  · rw [if_neg hnM]
    push_neg at hnM
    by_cases hG : GPaCond s
    · rw [if_pos hG]
      obtain ⟨hE, hEg, hMg⟩ := hG
      refine ⟨hE, fun i hi => ⟨hEg i hi, h.eStat i hi, fun w d' hwd => ?_⟩, fun i hi => absurd hi (h.noS i),
        fun i hi w d' hwd => ?_⟩
      · obtain ⟨a, b⟩ := h.ePend i hi w d' hwd; exact ⟨a, by rw [b, hEg i hi]⟩
      · rcases h.mPend i hi w d' hwd with ⟨a, -⟩ | ⟨a, b⟩ | ⟨a, -⟩
        · exact Or.inl a
        · have := hMg i hi w d' hwd a
          exact Or.inr ⟨a, by rw [b, this], this⟩
        · exact Or.inl a
    · rw [if_neg hG]
      exact ⟨h.lt, h.noS, hnM, h.inI, h.mvI, h.eStat, h.ePend, h.mPend, h.jA⟩

theorem pres_C2 {P Q : ℝ} {d : Bool} (h : InvC2 P Q d s) (hs : Step1 s s') :
    LInv s' (upd s' (.C2 P Q d)) := by
  apply C2_handover
  rcases hs with rfl | ⟨i, hL | hC | hP | hA⟩
  · exact W2.of h
  · obtain ⟨hx, hc, hph, hidle, b, hpi⟩ := hL.view
    have ev := eval_C2 (cf := cur1 s) h.noS h.someM i b
    have hE : ∀ k, s.c k = cE → s'.c k = cE ∧ s'.x k = s.x k := fun k hk => ⟨by rw [hc]; exact hk, by rw [hx]⟩
    refine ⟨h.lt, by rw [hc]; exact h.noS, by rw [hx]; exact h.inI, fun j => ?_, fun j hj' => ?_,
      fun j hj' => ?_, fun j hj' => ?_, fun hd j => ?_⟩
    · by_cases hji : j = i
      · subst hji; exact mvIn_pend hpi
      · exact (mvIn_congr (hph j hji)).2 (h.mvI j)
    · rw [hc] at hj'
      by_cases hji : j = i
      · subst hji; exact stat_pend hpi
      · exact (stat_congr (by rw [hx]) (hph j hji)).2 (h.eStat j hj')
    · rw [hc] at hj'
      by_cases hji : j = i
      · subst hji; refine pendIs_pend hpi ?_; rw [ev.2 hj', hx]; exact ⟨rfl, rfl⟩
      · rw [hx]; exact (pendIs_congr (hph j hji)).2 (h.ePend j hj')
    · rw [hc] at hj'
      by_cases hji : j = i
      · subst hji
        refine pendIs_pend hpi ?_
        rcases ev.1 hj' with e | e | ⟨k, hk, e⟩
        · rw [e]; exact Or.inr (Or.inl ⟨rfl, by rw [hx]; rfl⟩)
        · rw [e]; exact Or.inl ⟨rfl, by rw [hx]; rfl⟩
        · rw [e]; exact Or.inr (Or.inr ⟨rfl, k, by rw [hc]; exact hk, by rw [hx]; rfl⟩)
      · exact (pendIs_congr (hph j hji)).2 (fun w d' hwd =>
          mPend2_mono (by rw [hx]) hE (h.mPend j hj' w d' hwd))
    · obtain ⟨a, b'⟩ := h.jA hd j
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ => by rw [hx]; exact a (stat_idle hidle), mvIn_pend hpi⟩
      · exact ⟨fun hst => by rw [hx]; exact a ((stat_congr (by rw [hx]) (hph j hji)).1 hst),
          (mvIn_congr (hph j hji)).2 b'⟩
  · obtain ⟨w, d', y, h0, hcut, hx, hj, hci, hphi⟩ := hC.view
    have hxI := h.inI i
    -- what robot `i` becomes
    have hout : (w = cM ∨ w = cE) ∧ (P ≤ y ∧ y ≤ Q) ∧ (w = cE → y = s.x i ∧ PendIs s i (fun _ _ => True)) ∧
        (d = false → (y = s.x i → InJ P Q (s.x i)) ∧ InJ P Q y) ∧
        (s.c i = cE → w = cE) := by
      rcases col3 (s.c i) with hcS | hcM | hcE
      · exact absurd hcS (h.noS i)
      · have hJi : d = false → InJ P Q (s.x i) := fun hd => (h.jA hd i).1 (stat_pend h0)
        rcases h.mPend i hcM w d' h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, k, hk, rfl⟩
        · have hy := cut_self hcut
          exact ⟨Or.inl rfl, by rw [hy]; exact hxI, fun e => absurd e (by decide),
            fun hd => ⟨fun _ => hJi hd, by rw [hy]; exact hJi hd⟩, fun e => absurd (hcM.symm.trans e) (by decide)⟩
        · have hy := cut_self hcut
          exact ⟨Or.inr rfl, by rw [hy]; exact hxI, fun _ => ⟨hy, fun _ _ _ => trivial⟩,
            fun hd => ⟨fun _ => hJi hd, by rw [hy]; exact hJi hd⟩, fun _ => rfl⟩
        · refine ⟨Or.inl rfl, cut_mem hxI (h.inI k) hcut, fun e => absurd e (by decide), fun hd => ⟨fun _ => hJi hd,
            inJ_sub (hJi hd) ((h.jA hd k).1 (h.eStat k hk)) hcut.1⟩, fun e => absurd (hcM.symm.trans e) (by decide)⟩
      · obtain ⟨rfl, rfl⟩ := h.ePend i hcE w d' h0
        have hy := cut_self hcut
        exact ⟨Or.inr rfl, by rw [hy]; exact hxI, fun _ => ⟨hy, fun _ _ _ => trivial⟩,
          fun hd => ⟨fun _ => (h.jA hd i).1 (stat_pend h0), by rw [hy]; exact (h.jA hd i).1 (stat_pend h0)⟩,
          fun _ => rfl⟩
    obtain ⟨hw, hyI, hwE, hJ, hEE⟩ := hout
    have hE : ∀ k, s.c k = cE → s'.c k = cE ∧ s'.x k = s.x k := by
      intro k hk; refine ⟨?_, by rw [hx]⟩
      by_cases hki : k = i
      · subst hki; rw [hci]; exact hEE hk
      · rw [(hj k hki).1]; exact hk
    refine ⟨h.lt, fun j => ?_, by rw [hx]; exact h.inI, fun j => ?_, fun j hj' => ?_, fun j hj' => ?_,
      fun j hj' => ?_, fun hd j => ?_⟩
    · by_cases hji : j = i
      · subst hji; rw [hci]; rcases hw with e | e <;> rw [e] <;> decide
      · rw [(hj j hji).1]; exact h.noS j
    · by_cases hji : j = i
      · subst hji; exact mvIn_mv hphi hyI
      · exact (mvIn_congr (hj j hji).2).2 (h.mvI j)
    · by_cases hji : j = i
      · subst hji; rw [hci] at hj'; exact stat_mv hphi (by rw [(hwE hj').1, hx])
      · rw [(hj j hji).1] at hj'; exact (stat_congr (by rw [hx]) (hj j hji).2).2 (h.eStat j hj')
    · by_cases hji : j = i
      · subst hji; exact pendIs_mv hphi
      · rw [(hj j hji).1] at hj'; rw [hx]; exact (pendIs_congr (hj j hji).2).2 (h.ePend j hj')
    · by_cases hji : j = i
      · subst hji; exact pendIs_mv hphi
      · rw [(hj j hji).1] at hj'
        exact (pendIs_congr (hj j hji).2).2 (fun w d' hwd =>
          mPend2_mono (by rw [hx]) hE (h.mPend j hj' w d' hwd))
    · by_cases hji : j = i
      · subst hji
        exact ⟨fun hst => by rw [hx]; exact (hJ hd).1 (by rw [← hx]; exact hst y hphi), mvIn_mv hphi (hJ hd).2⟩
      · obtain ⟨a, b'⟩ := h.jA hd j
        exact ⟨fun hst => by rw [hx]; exact a ((stat_congr (by rw [hx]) (hj j hji).2).1 hst),
          (mvIn_congr (hj j hji).2).2 b'⟩
  · by_cases hcE : s.c i = cE
    · rw [prog_stat hP (h.eStat i hcE)]; exact W2.of h
    · obtain ⟨y, z, h0, hz, hc, hph, hx, hxi⟩ := hP.view
      have hyI := h.mvI i y h0
      have hzI : P ≤ z ∧ z ≤ Q := uIcc_sub (h.inI i) hyI hz
      have hE : ∀ k, s.c k = cE → s'.c k = cE ∧ s'.x k = s.x k := by
        intro k hk; refine ⟨by rw [hc]; exact hk, ?_⟩
        have hki : k ≠ i := by intro e; subst e; exact hcE hk
        exact hx k hki
      refine ⟨h.lt, by rw [hc]; exact h.noS, fun j => ?_, fun j => (mvIn_congr (by rw [hph])).2 (h.mvI j),
        fun j hj' => ?_, fun j hj' => ?_, fun j hj' => ?_, fun hd j => ?_⟩
      · by_cases hji : j = i
        · subst hji; rw [hxi]; exact hzI
        · rw [hx j hji]; exact h.inI j
      · rw [hc] at hj'
        have hji : j ≠ i := by intro e; subst e; exact hcE hj'
        exact (stat_congr (hx j hji) (by rw [hph])).2 (h.eStat j hj')
      · rw [hc] at hj'
        have hji : j ≠ i := by intro e; subst e; exact hcE hj'
        rw [hx j hji]; exact (pendIs_congr (by rw [hph])).2 (h.ePend j hj')
      · rw [hc] at hj'
        by_cases hji : j = i
        · subst hji; exact (pendIs_congr (by rw [hph])).2 (pendIs_mv h0)
        · exact (pendIs_congr (by rw [hph])).2 (fun w d' hwd =>
            mPend2_mono (hx j hji) hE (h.mPend j hj' w d' hwd))
      · obtain ⟨a, b'⟩ := h.jA hd j
        by_cases hji : j = i
        · subst hji
          refine ⟨fun hst => ?_, (mvIn_congr (by rw [hph])).2 b'⟩
          have e := hst y (by rw [hph]; exact h0)
          rw [← e]; exact b' y h0
        · exact ⟨fun hst => by rw [hx j hji]; exact a ((stat_congr (hx j hji) (by rw [hph])).1 hst),
            (mvIn_congr (by rw [hph])).2 b'⟩
  · obtain ⟨y, h0, hc, hj, hxi, hphi⟩ := hA.view
    have hyI := h.mvI i y h0
    have hE : ∀ k, s.c k = cE → s'.c k = cE ∧ s'.x k = s.x k := by
      intro k hk; refine ⟨by rw [hc]; exact hk, ?_⟩
      by_cases hki : k = i
      · subst hki; rw [hxi, h.eStat k hk y h0]
      · exact (hj k hki).1
    refine ⟨h.lt, by rw [hc]; exact h.noS, fun j => ?_, fun j => ?_,
      fun j hj' => ?_, fun j hj' => ?_, fun j hj' => ?_, fun hd j => ?_⟩
    · by_cases hji : j = i
      · subst hji; rw [hxi]; exact hyI
      · rw [(hj j hji).1]; exact h.inI j
    · by_cases hji : j = i
      · subst hji; exact mvIn_idle hphi
      · exact (mvIn_congr (hj j hji).2).2 (h.mvI j)
    · by_cases hji : j = i
      · subst hji; exact stat_idle hphi
      · rw [hc] at hj'; exact (stat_congr (hj j hji).1 (hj j hji).2).2 (h.eStat j hj')
    · by_cases hji : j = i
      · subst hji; exact pendIs_idle hphi
      · rw [hc] at hj'; rw [(hj j hji).1]; exact (pendIs_congr (hj j hji).2).2 (h.ePend j hj')
    · by_cases hji : j = i
      · subst hji; exact pendIs_idle hphi
      · rw [hc] at hj'
        exact (pendIs_congr (hj j hji).2).2 (fun w d' hwd =>
          mPend2_mono (hj j hji).1 hE (h.mPend j hj' w d' hwd))
    · obtain ⟨a, b'⟩ := h.jA hd j
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ => by rw [hxi]; exact b' y h0, mvIn_idle hphi⟩
      · exact ⟨fun hst => by rw [(hj j hji).1]; exact a ((stat_congr (hj j hji).1 (hj j hji).2).1 hst),
          (mvIn_congr (hj j hji).2).2 b'⟩

end MobilityMatters.Survey.Gathering.Nakai
