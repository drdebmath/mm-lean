module

public import MobilityMatters.Survey.Gathering.NakaiLinePres2
public import MobilityMatters.Survey.Gathering.NakaiLineEval2

@[expose] public section

/-!
# Nakai et al., three robots: the three-point modes are kept by every step (A0, C3b, GPb)

`proof/gathering-lights-async.md` §8, step 3.  A start on three points (`A0`) hands over to a clean
stage 1 once the inner robot reaches an end; the all-E stage (`C3b`) hands over to the gathering on
the midpoint (`GPb`) once an end robot turns S; `GPb` hands over to `G` once everybody is on the
midpoint.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

variable {s s' : S1} {i : Fin 3}

/-! ## Interval facts -/

theorem mem_uIcc_of {a b z : ℝ} (h : (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a)) : z ∈ Set.uIcc a b :=
  Set.mem_uIcc.2 h

/-- Moving toward `m` from a point between `o` and `m`. -/
theorem uIcc_toward {o x y m z : ℝ} (hx : x ∈ Set.uIcc o m) (hy : y ∈ Set.uIcc x m)
    (hz : z ∈ Set.uIcc x y) : z ∈ Set.uIcc o m ∧ y ∈ Set.uIcc z m := by
  rw [Set.mem_uIcc] at hx hy hz
  constructor <;> apply mem_uIcc_of <;>
    rcases hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hy with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases hz with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
    first | (left; constructor <;> linarith) | (right; constructor <;> linarith)

/-- The inner robot of a start moves toward an end. -/
theorem toward_end {P Q x y z : ℝ} (hx1 : P < x) (hx2 : x < Q)
    (hy : y ∈ Set.uIcc x P ∨ y ∈ Set.uIcc x Q) (hz : z ∈ Set.uIcc x y) :
    (z = P ∧ y = P) ∨ (z = Q ∧ y = Q) ∨ (P < z ∧ z < Q ∧ (y ∈ Set.uIcc z P ∨ y ∈ Set.uIcc z Q)) := by
  rw [Set.mem_uIcc] at hz
  rcases hy with hy | hy <;> rw [Set.mem_uIcc] at hy
  · rcases hy with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exfalso; linarith
    · rcases hz with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · have : z = x := le_antisymm (by linarith) c1
        right; right; refine ⟨by linarith, by linarith, Or.inl (mem_uIcc_of (Or.inr ⟨a1, by linarith⟩))⟩
      · by_cases hzP : z = P
        · left; exact ⟨hzP, by linarith⟩
        · right; right
          refine ⟨lt_of_le_of_ne (by linarith) (Ne.symm hzP), by linarith,
            Or.inl (mem_uIcc_of (Or.inr ⟨a1, c1⟩))⟩
  · rcases hy with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rcases hz with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · by_cases hzQ : z = Q
        · right; left; exact ⟨hzQ, by linarith⟩
        · right; right
          refine ⟨by linarith, lt_of_le_of_ne (by linarith) hzQ, Or.inr (mem_uIcc_of (Or.inl ⟨c2, a2⟩))⟩
      · have : z = x := le_antisymm c2 (by linarith)
        right; right; refine ⟨by linarith, by linarith, Or.inr (mem_uIcc_of (Or.inl ⟨by linarith, a2⟩))⟩
    · exfalso; linarith

/-- The two robots other than `j`, on two distinct points `P` and `Q`. -/
theorem ends_pair {x : Fin 3 → ℝ} {j : Fin 3} {P Q : ℝ} (hPQ : P ≠ Q)
    (h1 : ∀ k, k ≠ j → x k = P ∨ x k = Q) (h2 : ∀ k k', k ≠ j → k' ≠ j → k ≠ k' → x k ≠ x k') :
    ∃ a c, a ≠ j ∧ c ≠ j ∧ a ≠ c ∧ x a = P ∧ x c = Q ∧ ∀ k, k = a ∨ k = j ∨ k = c := by
  obtain ⟨k1, k2, h1j, h2j, h12, hall⟩ : ∃ k1 k2 : Fin 3, k1 ≠ j ∧ k2 ≠ j ∧ k1 ≠ k2 ∧
      ∀ k, k = k1 ∨ k = j ∨ k = k2 := by
    fin_cases j
    · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
  have hne := h2 k1 k2 h1j h2j h12
  rcases h1 k1 h1j with e1 | e1 <;> rcases h1 k2 h2j with e2 | e2
  · exact absurd (e1.trans e2.symm) hne
  · exact ⟨k1, k2, h1j, h2j, h12, e1, e2, hall⟩
  · exact ⟨k2, k1, h2j, h1j, Ne.symm h12, e2, e1, fun k => by rcases hall k with h | h | h <;> simp [h]⟩
  · exact absurd (e1.trans e2.symm) hne

/-! ## A0 -/

theorem upd_A0_eq (P Q : ℝ) (s : S1) : upd s (.A0 P Q) =
    if ∀ i, s.x i = P ∨ s.x i = Q then .C1 P Q false else .A0 P Q := rfl

/-- The inner robot reached an end: a clean stage 1. -/
theorem C1_of_A0 {P Q : ℝ} (hPQ : P < Q) {a c : Fin 3} (hS : ∀ k, s.c k = cS)
    (hpos : ∀ k, s.x k = P ∨ s.x k = Q) (ha : s.x a = P) (hc : s.x c = Q) (hst : ∀ k, Stat s k)
    (hp : ∀ k, PendIs s k (fun w d => w = cS ∧ d = s.x k)) : InvC1 P Q false s := by
  refine ⟨hPQ, fun k hk => absurd (hS k ▸ hk) (by decide), ⟨0, hS 0⟩, fun k _ => hpos k,
    fun k _ => hst k, fun k _ w d hwd => Or.inr (Or.inl (hp k w d hwd)), fun k => ?_, fun k y hy => ?_,
    fun k hk => absurd (hS k ▸ hk) (by decide), fun _ => ⟨⟨a, ha⟩, ⟨c, hc⟩⟩,
    fun _ k hk => absurd (hS k ▸ hk) (by decide)⟩
  · rcases hpos k with h | h <;> rw [h] <;> constructor <;> linarith
  · rw [hst k y hy]; rcases hpos k with h | h <;> rw [h] <;> constructor <;> linarith

theorem pres_A0 {P Q : ℝ} (h : InvA0 P Q s) (hs : Step1 s s') : LInv s' (upd s' (.A0 P Q)) := by
  obtain ⟨j, hj1, hj2, hk, hkk, hjmv, hjpd, hother⟩ := h.roles
  obtain ⟨a, c, haj, hcj, hac, hxa, hxc, hall⟩ := ends_pair h.lt.ne hk hkk
  have notEnds : ∀ t : S1, P < t.x j → t.x j < Q → ¬ ∀ i, t.x i = P ∨ t.x i = Q := by
    intro t h1 h2 h'; rcases h' j with e | e <;> rw [e] at h1 h2 <;> linarith
  rcases hs with rfl | ⟨i, hL | hC | hP | hA⟩
  · rw [upd_A0_eq, if_neg (notEnds _ hj1 hj2)]; exact h
  · obtain ⟨hx, hc, hph, hidle, b, hpi⟩ := hL.view
    have ev := eval_A0 (cf := cur1 s) haj hac (Ne.symm hcj) h.allS hxa hxc hj1 hj2 i b
    rw [upd_A0_eq, if_neg (by rw [hx]; exact notEnds _ hj1 hj2)]
    refine ⟨h.lt, by rw [hc]; exact h.allS, j, by rw [hx]; exact hj1, by rw [hx]; exact hj2,
      by rw [hx]; exact hk, by rw [hx]; exact hkk, ?_, ?_, fun k hkj => ?_⟩
    · by_cases hji : j = i
      · subst hji; exact mvIn_pend hpi
      · rw [hx]; exact (mvIn_congr (hph j hji)).2 hjmv
    · by_cases hji : j = i
      · subst hji; refine pendIs_pend hpi ?_
        rcases ev.2 with e | e <;> rw [e]
        · exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨rfl, Or.inr rfl⟩
      · exact (pendIs_congr (hph j hji)).2 hjpd
    · obtain ⟨h1, h2⟩ := hother k hkj
      by_cases hki : k = i
      · subst hki
        refine ⟨stat_pend hpi, pendIs_pend hpi ?_⟩
        rw [ev.1 hkj, hx]; exact ⟨rfl, rfl⟩
      · rw [hx]; exact ⟨(stat_congr (by rw [hx]) (hph k hki)).2 h1, (pendIs_congr (hph k hki)).2 h2⟩
  · obtain ⟨w, d, y, h0, hcut, hx, hj, hci, hphi⟩ := hC.view
    rw [upd_A0_eq, if_neg (by rw [hx]; exact notEnds _ hj1 hj2)]
    have hS' : ∀ k, s'.c k = cS := by
      intro k; by_cases hki : k = i
      · subst hki; rw [hci]
        by_cases hkj : k = j
        · subst hkj; exact (hjpd w d h0).1
        · exact ((hother k hkj).2 w d h0).1
      · rw [(hj k hki).1]; exact h.allS k
    refine ⟨h.lt, hS', j, by rw [hx]; exact hj1, by rw [hx]; exact hj2, by rw [hx]; exact hk,
      by rw [hx]; exact hkk, ?_, ?_, fun k hkj => ?_⟩
    · by_cases hji : j = i
      · subst hji
        obtain ⟨-, hd⟩ := hjpd w d h0
        refine mvIn_mv hphi ?_
        rw [hx]
        rcases hd with rfl | rfl
        · exact Or.inl hcut.1
        · exact Or.inr hcut.1
      · rw [hx]; exact (mvIn_congr (hj j hji).2).2 hjmv
    · by_cases hji : j = i
      · subst hji; exact pendIs_mv hphi
      · exact (pendIs_congr (hj j hji).2).2 hjpd
    · obtain ⟨h1, h2⟩ := hother k hkj
      by_cases hki : k = i
      · subst hki
        obtain ⟨-, rfl⟩ := h2 w d h0
        exact ⟨stat_mv hphi (by rw [cut_self hcut, hx]), pendIs_mv hphi⟩
      · rw [hx]; exact ⟨(stat_congr (by rw [hx]) (hj k hki).2).2 h1, (pendIs_congr (hj k hki).2).2 h2⟩
  · by_cases hij : i = j
    · subst hij
      obtain ⟨y, z, h0, hz, hc, hph, hx, hxi⟩ := hP.view
      rcases toward_end hj1 hj2 (hjmv y h0) hz with ⟨hzP, hyP⟩ | ⟨hzQ, hyQ⟩ | ⟨hz1, hz2, hyz⟩
      · -- reached `P`: stage 1
        have hpos : ∀ k, s'.x k = P ∨ s'.x k = Q := by
          intro k; by_cases hki : k = i
          · subst hki; rw [hxi]; exact Or.inl hzP
          · rw [hx k hki]; exact hk k hki
        rw [upd_A0_eq, if_pos hpos]
        refine C1_of_A0 h.lt (by rw [hc]; exact h.allS) hpos (a := a) (c := c)
          (by rw [hx a haj]; exact hxa) (by rw [hx c hcj]; exact hxc) (fun k => ?_) (fun k => ?_)
        · by_cases hki : k = i
          · subst hki; intro y' hy'; rw [hph, h0] at hy'; cases hy'; rw [hxi, hzP, hyP]
          · exact (stat_congr (hx k hki) (by rw [hph])).2 (hother k hki).1
        · by_cases hki : k = i
          · subst hki; exact (pendIs_congr (by rw [hph])).2 (pendIs_mv h0)
          · rw [hx k hki]; exact (pendIs_congr (by rw [hph])).2 (hother k hki).2
      · have hpos : ∀ k, s'.x k = P ∨ s'.x k = Q := by
          intro k; by_cases hki : k = i
          · subst hki; rw [hxi]; exact Or.inr hzQ
          · rw [hx k hki]; exact hk k hki
        rw [upd_A0_eq, if_pos hpos]
        refine C1_of_A0 h.lt (by rw [hc]; exact h.allS) hpos (a := a) (c := c)
          (by rw [hx a haj]; exact hxa) (by rw [hx c hcj]; exact hxc) (fun k => ?_) (fun k => ?_)
        · by_cases hki : k = i
          · subst hki; intro y' hy'; rw [hph, h0] at hy'; cases hy'; rw [hxi, hzQ, hyQ]
          · exact (stat_congr (hx k hki) (by rw [hph])).2 (hother k hki).1
        · by_cases hki : k = i
          · subst hki; exact (pendIs_congr (by rw [hph])).2 (pendIs_mv h0)
          · rw [hx k hki]; exact (pendIs_congr (by rw [hph])).2 (hother k hki).2
      · rw [upd_A0_eq, if_neg (notEnds s' (by rw [hxi]; exact hz1) (by rw [hxi]; exact hz2))]
        refine ⟨h.lt, by rw [hc]; exact h.allS, i, by rw [hxi]; exact hz1, by rw [hxi]; exact hz2,
          fun k hki => by rw [hx k hki]; exact hk k hki,
          fun k k' h1 h2 h3 => by rw [hx k h1, hx k' h2]; exact hkk k k' h1 h2 h3, ?_,
          (pendIs_congr (by rw [hph])).2 hjpd, fun k hki => ?_⟩
        · intro y' hy'; rw [hph, h0] at hy'; cases hy'; rw [hxi]; exact hyz
        · obtain ⟨h1, h2⟩ := hother k hki
          rw [hx k hki]
          exact ⟨(stat_congr (hx k hki) (by rw [hph])).2 h1, (pendIs_congr (by rw [hph])).2 h2⟩
    · rw [prog_stat hP (hother i hij).1, upd_A0_eq, if_neg (notEnds _ hj1 hj2)]; exact h
  · by_cases hij : i = j
    · subst hij
      obtain ⟨y, h0, hc, hj, hxi, hphi⟩ := hA.view
      rcases toward_end hj1 hj2 (hjmv y h0) Set.right_mem_uIcc with ⟨hzP, -⟩ | ⟨hzQ, -⟩ | ⟨hz1, hz2, -⟩
      · have hpos : ∀ k, s'.x k = P ∨ s'.x k = Q := by
          intro k; by_cases hki : k = i
          · subst hki; rw [hxi]; exact Or.inl hzP
          · rw [(hj k hki).1]; exact hk k hki
        rw [upd_A0_eq, if_pos hpos]
        refine C1_of_A0 h.lt (by rw [hc]; exact h.allS) hpos (a := a) (c := c)
          (by rw [(hj a haj).1]; exact hxa) (by rw [(hj c hcj).1]; exact hxc) (fun k => ?_) (fun k => ?_)
        · by_cases hki : k = i
          · subst hki; exact stat_idle hphi
          · exact (stat_congr (hj k hki).1 (hj k hki).2).2 (hother k hki).1
        · by_cases hki : k = i
          · subst hki; exact pendIs_idle hphi
          · rw [(hj k hki).1]; exact (pendIs_congr (hj k hki).2).2 (hother k hki).2
      · have hpos : ∀ k, s'.x k = P ∨ s'.x k = Q := by
          intro k; by_cases hki : k = i
          · subst hki; rw [hxi]; exact Or.inr hzQ
          · rw [(hj k hki).1]; exact hk k hki
        rw [upd_A0_eq, if_pos hpos]
        refine C1_of_A0 h.lt (by rw [hc]; exact h.allS) hpos (a := a) (c := c)
          (by rw [(hj a haj).1]; exact hxa) (by rw [(hj c hcj).1]; exact hxc) (fun k => ?_) (fun k => ?_)
        · by_cases hki : k = i
          · subst hki; exact stat_idle hphi
          · exact (stat_congr (hj k hki).1 (hj k hki).2).2 (hother k hki).1
        · by_cases hki : k = i
          · subst hki; exact pendIs_idle hphi
          · rw [(hj k hki).1]; exact (pendIs_congr (hj k hki).2).2 (hother k hki).2
      · rw [upd_A0_eq, if_neg (notEnds s' (by rw [hxi]; exact hz1) (by rw [hxi]; exact hz2))]
        refine ⟨h.lt, by rw [hc]; exact h.allS, i, by rw [hxi]; exact hz1, by rw [hxi]; exact hz2,
          fun k hki => by rw [(hj k hki).1]; exact hk k hki,
          fun k k' h1 h2 h3 => by rw [(hj k h1).1, (hj k' h2).1]; exact hkk k k' h1 h2 h3,
          mvIn_idle hphi, pendIs_idle hphi, fun k hki => ?_⟩
        obtain ⟨h1, h2⟩ := hother k hki
        rw [(hj k hki).1]
        exact ⟨(stat_congr (hj k hki).1 (hj k hki).2).2 h1, (pendIs_congr (hj k hki).2).2 h2⟩
    · obtain ⟨hx, hc, hph, hphi⟩ := arr_stat hA (hother i hij).1
      rw [upd_A0_eq, if_neg (by rw [hx]; exact notEnds _ hj1 hj2)]
      refine ⟨h.lt, by rw [hc]; exact h.allS, j, by rw [hx]; exact hj1, by rw [hx]; exact hj2,
        by rw [hx]; exact hk, by rw [hx]; exact hkk, ?_, ?_, fun k hkj => ?_⟩
      · rw [hx]; exact (mvIn_congr (hph j (Ne.symm hij))).2 hjmv
      · exact (pendIs_congr (hph j (Ne.symm hij))).2 hjpd
      · obtain ⟨h1, h2⟩ := hother k hkj
        by_cases hki : k = i
        · subst hki; exact ⟨stat_idle hphi, pendIs_idle hphi⟩
        · rw [hx]; exact ⟨(stat_congr (by rw [hx]) (hph k hki)).2 h1, (pendIs_congr (hph k hki)).2 h2⟩

/-! ## C3b -/

theorem upd_C3b_eq (L R : ℝ) (s : S1) : upd s (.C3b L R) =
    if ∃ i, s.c i = cS then .GPb L R else .C3b L R := rfl

theorem pres_C3b {L R : ℝ} (h : InvC3b L R s) (hs : Step1 s s') : LInv s' (upd s' (.C3b L R)) := by
  obtain ⟨j, hj1, hj2, hk, hkk, hjmv, hjpd, hother⟩ := h.roles
  obtain ⟨a, c, haj, hcj, hac, hxa, hxc, hall⟩ := ends_pair h.lt.ne hk hkk
  have hm1 : L < (L + R) / 2 := by linarith [h.lt]
  have hm2 : (L + R) / 2 < R := by linarith [h.lt]
  have noS : ∀ t : S1, (∀ k, t.c k = cE) → ¬ ∃ k, t.c k = cS := by
    rintro t ht ⟨k, hk'⟩; rw [ht k] at hk'; exact absurd hk' (by decide)
  rcases hs with rfl | ⟨i, hL | hC | hP | hA⟩
  · rw [upd_C3b_eq, if_neg (noS _ h.allE)]; exact h
  · obtain ⟨hx, hc, hph, hidle, b, hpi⟩ := hL.view
    have ev := eval_C3b (cf := cur1 s) haj hac (Ne.symm hcj) h.allE hxa hxc hj1 hj2 i b
    rw [upd_C3b_eq, if_neg (by rw [hc]; exact noS _ h.allE)]
    refine ⟨h.lt, by rw [hc]; exact h.allE, j, by rw [hx]; exact hj1, by rw [hx]; exact hj2,
      by rw [hx]; exact hk, by rw [hx]; exact hkk, ?_, ?_, fun k hkj => ?_⟩
    · by_cases hji : j = i
      · subst hji; exact mvIn_pend hpi
      · rw [hx]; exact (mvIn_congr (hph j hji)).2 hjmv
    · by_cases hji : j = i
      · subst hji; refine pendIs_pend hpi ?_
        rcases ev.2 with e | e <;> rw [e, hx]
        · exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨rfl, Or.inr rfl⟩
      · rw [hx]; exact (pendIs_congr (hph j hji)).2 hjpd
    · obtain ⟨h1, h2⟩ := hother k hkj
      by_cases hki : k = i
      · subst hki
        refine ⟨stat_pend hpi, pendIs_pend hpi ?_⟩
        rcases ev.1 hkj with e | ⟨e, he⟩ <;> rw [e, hx]
        · exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨rfl, Or.inr ⟨rfl, he⟩⟩
      · rw [hx]; exact ⟨(stat_congr (by rw [hx]) (hph k hki)).2 h1, (pendIs_congr (hph k hki)).2 h2⟩
  · obtain ⟨w, d, y, h0, hcut, hx, hj, hci, hphi⟩ := hC.view
    by_cases hij : i = j
    · subst hij
      obtain ⟨hw, hd⟩ := hjpd w d h0
      have hall' : ∀ k, s'.c k = cE := by
        intro k; by_cases hki : k = i
        · subst hki; rw [hci, hw]
        · rw [(hj k hki).1]; exact h.allE k
      rw [upd_C3b_eq, if_neg (noS _ hall')]
      refine ⟨h.lt, hall', i, by rw [hx]; exact hj1, by rw [hx]; exact hj2, by rw [hx]; exact hk,
        by rw [hx]; exact hkk, mvIn_mv hphi ?_, pendIs_mv hphi, fun k hki => ?_⟩
      · rw [hx]
        rcases hd with rfl | rfl
        · rw [cut_self hcut]; exact Set.left_mem_uIcc
        · exact hcut.1
      · obtain ⟨h1, h2⟩ := hother k hki
        rw [hx]
        refine ⟨(stat_congr (by rw [hx]) (hj k hki).2).2 h1, (pendIs_congr (hj k hki).2).2 ?_⟩
        intro w' d' hwd
        obtain ⟨e1, e2⟩ := h2 w' d' hwd
        exact ⟨e1, e2⟩
    · obtain ⟨h1, h2⟩ := hother i hij
      obtain ⟨hd, hw⟩ := h2 w d h0
      rw [hd] at hcut
      have hy := cut_self hcut
      rcases hw with hwE | ⟨hwS, hjm⟩
      · have hall' : ∀ k, s'.c k = cE := by
          intro k; by_cases hki : k = i
          · subst hki; rw [hci, hwE]
          · rw [(hj k hki).1]; exact h.allE k
        rw [upd_C3b_eq, if_neg (noS _ hall')]
        refine ⟨h.lt, hall', j, by rw [hx]; exact hj1, by rw [hx]; exact hj2, by rw [hx]; exact hk,
          by rw [hx]; exact hkk, ?_, ?_, fun k hkj => ?_⟩
        · rw [hx]; exact (mvIn_congr (hj j (Ne.symm hij)).2).2 hjmv
        · rw [hx]; exact (pendIs_congr (hj j (Ne.symm hij)).2).2 hjpd
        · obtain ⟨k1, k2⟩ := hother k hkj
          by_cases hki : k = i
          · subst hki; exact ⟨stat_mv hphi (by rw [hy, hx]), pendIs_mv hphi⟩
          · rw [hx]; exact ⟨(stat_congr (by rw [hx]) (hj k hki).2).2 k1, (pendIs_congr (hj k hki).2).2 k2⟩
      · -- an end robot turns S: gathering on the midpoint
        rw [upd_C3b_eq, if_pos ⟨i, by rw [hci, hwS]⟩]
        have hjx : s'.x j = (L + R) / 2 := by rw [hx]; exact hjm
        refine ⟨h.lt, fun hall' => ?_, j, s.x, ⟨fun k hkj => hk k hkj, fun k k' h1 h2 h3 => hkk k k' h1 h2 h3,
          by rw [(hj j (Ne.symm hij)).1]; exact h.allE j, hjx, ?_, ?_, fun k hkj hkE => ?_, fun k hkj hkS => ?_,
          fun k hkj hkM => ?_, fun ⟨k, hkj, hkM⟩ => ?_⟩⟩
        · have := hall' i; rw [hx] at this
          rcases hk i hij with e | e <;> rw [e] at this <;> linarith
        · intro y' hy'
          rw [(hj j (Ne.symm hij)).2] at hy'
          have := hjmv y' hy'; rw [hjm, Set.uIcc_self, Set.mem_singleton_iff] at this
          rw [this, hjx]
        · refine (pendIs_congr (hj j (Ne.symm hij)).2).2 (fun w' d' hwd => ?_)
          obtain ⟨e1, e2⟩ := hjpd w' d' hwd
          exact ⟨e1, by rcases e2 with e2 | e2 <;> rw [e2]; exact hjm⟩
        · have hki : k ≠ i := by intro e; subst e; rw [hci, hwS] at hkE; exact absurd hkE (by decide)
          obtain ⟨k1, k2⟩ := hother k hkj
          refine ⟨by rw [hx], (stat_congr (by rw [hx]) (hj k hki).2).2 k1,
            (pendIs_congr (hj k hki).2).2 (fun w' d' hwd => ?_)⟩
          obtain ⟨e1, e2⟩ := k2 w' d' hwd
          exact ⟨e1, by rcases e2 with e2 | ⟨e2, -⟩ <;> [exact Or.inl e2; exact Or.inr e2]⟩
        · have hki : k = i := by
            by_contra hki; rw [(hj k hki).1, h.allE k] at hkS; exact absurd hkS (by decide)
          subst hki
          exact ⟨by rw [hx], stat_mv hphi (by rw [hy, hx]), pendIs_mv hphi⟩
        · have hki : k ≠ i := by intro e; subst e; rw [hci, hwS] at hkM; exact absurd hkM (by decide)
          rw [(hj k hki).1, h.allE k] at hkM; exact absurd hkM (by decide)
        · have hki : k ≠ i := by intro e; subst e; rw [hci, hwS] at hkM; exact absurd hkM (by decide)
          rw [(hj k hki).1, h.allE k] at hkM; exact absurd hkM (by decide)
  · by_cases hij : i = j
    · subst hij
      obtain ⟨y, z, h0, hz, hc, hph, hx, hxi⟩ := hP.view
      have hxm : s.x i ∈ Set.uIcc (s.x i) ((L + R) / 2) := Set.left_mem_uIcc
      obtain ⟨hz1, hyz⟩ := uIcc_toward hxm (hjmv y h0) hz
      have hzin : L < z ∧ z < R := by
        rw [Set.mem_uIcc] at hz1
        rcases hz1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
      rw [upd_C3b_eq, if_neg (by rw [hc]; exact noS _ h.allE)]
      refine ⟨h.lt, by rw [hc]; exact h.allE, i, by rw [hxi]; exact hzin.1, by rw [hxi]; exact hzin.2,
        fun k hki => by rw [hx k hki]; exact hk k hki,
        fun k k' h1 h2 h3 => by rw [hx k h1, hx k' h2]; exact hkk k k' h1 h2 h3, ?_, ?_, fun k hki => ?_⟩
      · intro y' hy'; rw [hph, h0] at hy'; cases hy'; rw [hxi]; exact hyz
      · exact (pendIs_congr (by rw [hph])).2 (pendIs_mv h0)
      · obtain ⟨h1, h2⟩ := hother k hki
        rw [hx k hki]
        refine ⟨(stat_congr (hx k hki) (by rw [hph])).2 h1,
          (pendIs_congr (s := s) (s' := s') (by rw [hph])).2 (fun w d hwd => ?_)⟩
        obtain ⟨e1, e2⟩ := h2 w d hwd
        refine ⟨e1, ?_⟩
        rcases e2 with e2 | ⟨e2, e3⟩
        · exact Or.inl e2
        · -- the inner robot was already on the midpoint: it stays there
          have := hjmv y h0; rw [e3, Set.uIcc_self, Set.mem_singleton_iff] at this
          rw [this, e3, Set.uIcc_self, Set.mem_singleton_iff] at hz
          exact Or.inr ⟨e2, by rw [hxi, hz]⟩
    · rw [prog_stat hP (hother i hij).1, upd_C3b_eq, if_neg (noS _ h.allE)]; exact h
  · by_cases hij : i = j
    · subst hij
      obtain ⟨y, h0, hc, hj, hxi, hphi⟩ := hA.view
      have hxm : s.x i ∈ Set.uIcc (s.x i) ((L + R) / 2) := Set.left_mem_uIcc
      obtain ⟨hz1, -⟩ := uIcc_toward hxm (hjmv y h0) Set.right_mem_uIcc
      have hzin : L < y ∧ y < R := by
        rw [Set.mem_uIcc] at hz1
        rcases hz1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
      rw [upd_C3b_eq, if_neg (by rw [hc]; exact noS _ h.allE)]
      refine ⟨h.lt, by rw [hc]; exact h.allE, i, by rw [hxi]; exact hzin.1, by rw [hxi]; exact hzin.2,
        fun k hki => by rw [(hj k hki).1]; exact hk k hki,
        fun k k' h1 h2 h3 => by rw [(hj k h1).1, (hj k' h2).1]; exact hkk k k' h1 h2 h3,
        mvIn_idle hphi, pendIs_idle hphi, fun k hki => ?_⟩
      · obtain ⟨h1, h2⟩ := hother k hki
        rw [(hj k hki).1]
        refine ⟨(stat_congr (hj k hki).1 (hj k hki).2).2 h1, (pendIs_congr (hj k hki).2).2 (fun w d hwd => ?_)⟩
        obtain ⟨e1, e2⟩ := h2 w d hwd
        refine ⟨e1, ?_⟩
        rcases e2 with e2 | ⟨e2, e3⟩
        · exact Or.inl e2
        · have := hjmv y h0; rw [e3, Set.uIcc_self, Set.mem_singleton_iff] at this
          exact Or.inr ⟨e2, by rw [hxi, this]⟩
    · obtain ⟨hx, hc, hph, hphi⟩ := arr_stat hA (hother i hij).1
      rw [upd_C3b_eq, if_neg (by rw [hc]; exact noS _ h.allE)]
      refine ⟨h.lt, by rw [hc]; exact h.allE, j, by rw [hx]; exact hj1, by rw [hx]; exact hj2,
        by rw [hx]; exact hk, by rw [hx]; exact hkk, ?_, ?_, fun k hkj => ?_⟩
      · rw [hx]; exact (mvIn_congr (hph j (Ne.symm hij))).2 hjmv
      · rw [hx]; exact (pendIs_congr (hph j (Ne.symm hij))).2 hjpd
      · obtain ⟨h1, h2⟩ := hother k hkj
        by_cases hki : k = i
        · subst hki; exact ⟨stat_idle hphi, pendIs_idle hphi⟩
        · rw [hx]; exact ⟨(stat_congr (by rw [hx]) (hph k hki)).2 h1, (pendIs_congr (hph k hki)).2 h2⟩

/-! ## GPb -/

theorem upd_GPb_eq (L R : ℝ) (s : S1) : upd s (.GPb L R) =
    if InvG ((L + R) / 2) s then .G ((L + R) / 2) else .GPb L R := rfl

/-- **The hand-over of GPb**: once everybody is on the midpoint, it is settled. -/
theorem GPb_handover {L R : ℝ} (hLR : L < R) {j : Fin 3} {o : Fin 3 → ℝ} (hr : GPbR L R s j o) :
    LInv s (upd s (.GPb L R)) := by
  rw [upd_GPb_eq]
  have hm1 : L < (L + R) / 2 := by linarith
  have hm2 : (L + R) / 2 < R := by linarith
  by_cases hall : ∀ k, s.x k = (L + R) / 2
  · have hG : InvG ((L + R) / 2) s := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        exact ⟨hall k, fun y hy => by rw [hr.jStat y hy, hall k], fun w d hwd => (hr.jPend w d hwd).2⟩
      · have hnot : s.x k ≠ o k := by
          rw [hall k]; rcases hr.ends k hkj with e | e <;> rw [e] <;> [exact hm1.ne'; exact hm2.ne]
        rcases col3 (s.c k) with hS | hM | hE
        · exact absurd (hr.sR k hkj hS).1 hnot
        · obtain ⟨-, hmv, hpd, -⟩ := hr.mR k hkj hM
          refine ⟨hall k, fun y hy => ?_, fun w d hwd => ?_⟩
          · have := hmv y hy; rw [hall k, Set.uIcc_self, Set.mem_singleton_iff] at this; exact this
          · obtain ⟨-, e | e⟩ := hpd w d hwd
            · rw [e, hall k]
            · exact e
        · exact absurd (hr.eR k hkj hE).1 hnot
    rw [if_pos hG]; exact hG
  · rw [if_neg (fun hG => hall (fun k => (hG k).1))]
    exact ⟨hLR, hall, j, o, hr⟩

/-- The roles of `GPb` are kept by every step (with the same inner robot and origins). -/
theorem pres_GPbR {L R : ℝ} (h : InvGPb L R s) {j : Fin 3} {o : Fin 3 → ℝ} (hr : GPbR L R s j o)
    (hs : Step1 s s') : GPbR L R s' j o := by
  obtain ⟨a, c, haj, hcj, hac, hoa, hoc, hall⟩ := ends_pair (x := o) h.lt.ne hr.ends hr.dist
  -- the trigger of an M robot
  have trig : ∀ (t : S1) k, t.c k = cM →
      (t.x k ≠ o k ∨ (∃ y, t.ph k = .mv y ∧ y ≠ t.x k) ∨
        (∃ w, t.ph k = .pend w ((L + R) / 2) ∧ t.x k ≠ (L + R) / 2)) → True := fun _ _ _ _ => trivial
  clear trig
  rcases hs with rfl | ⟨i, hL | hC | hP | hA⟩
  · exact hr
  · -- a Look
    obtain ⟨hx, hc, hph, hidle, b, hpi⟩ := hL.view
    have hxo : ∀ k, k ≠ j → s.c k ≠ cM → s.x k = o k := by
      intro k hkj hk
      rcases col3 (s.c k) with h1 | h1 | h1
      · exact (hr.sR k hkj h1).1
      · exact absurd h1 hk
      · exact (hr.eR k hkj h1).1
    have hSo : (∃ k, s.c k = cS) → ∀ k, k ≠ j → s.x k = o k := by
      intro hS k hkj
      by_cases hk : s.c k = cM
      · by_contra hne
        obtain ⟨k', hk'⟩ := hS
        exact (hr.mR k hkj hk).2.2.2 (Or.inl hne) k' hk'
      · exact hxo k hkj hk
    have ev := eval_GPb (cf := cur1 s) haj hac (Ne.symm hcj) h.lt hr.jE hr.jx
      (fun e => by rw [← hoa]; exact hxo a haj e) (fun e => by rw [← hoc]; exact hxo c hcj e)
      (fun hS => ⟨by rw [← hoa]; exact hSo hS a haj, by rw [← hoc]; exact hSo hS c hcj⟩)
      (fun ⟨k, hk⟩ => ⟨hr.mE ⟨k, fun e => by subst e; exact absurd (hr.jE.symm.trans hk) (by decide), hk⟩ a haj,
        hr.mE ⟨k, fun e => by subst e; exact absurd (hr.jE.symm.trans hk) (by decide), hk⟩ c hcj⟩)
      h.notAll i b
    simp only [cur1_fst, cur1_snd] at ev
    have hendE : ∀ k, k ≠ j → (s.c a ≠ cE ∧ s.c c ≠ cE) → s.c k ≠ cE := by
      intro k hkj ⟨e1, e2⟩; rcases hall k with rfl | rfl | rfl
      · exact e1
      · exact absurd rfl hkj
      · exact e2
    refine ⟨hr.ends, hr.dist, by rw [hc]; exact hr.jE, by rw [hx]; exact hr.jx, ?_, ?_,
      fun k hkj hkE => ?_, fun k hkj hkS => ?_, fun k hkj hkM => ?_, by rw [hc]; exact hr.mE⟩
    · by_cases hji : j = i
      · subst hji; exact stat_pend hpi
      · exact (stat_congr (by rw [hx]) (hph j hji)).2 hr.jStat
    · by_cases hji : j = i
      · subst hji; refine pendIs_pend hpi ?_
        rw [ev.1 rfl]; exact ⟨rfl, hr.jx⟩
      · exact (pendIs_congr (hph j hji)).2 hr.jPend
    · rw [hc] at hkE
      obtain ⟨h1, h2, h3⟩ := hr.eR k hkj hkE
      by_cases hki : k = i
      · subst hki
        refine ⟨by rw [hx]; exact h1, stat_pend hpi, pendIs_pend hpi ?_⟩
        rw [ev.2.1 hkj hkE]; exact ⟨h1, Or.inr rfl⟩
      · exact ⟨by rw [hx]; exact h1, (stat_congr (by rw [hx]) (hph k hki)).2 h2, (pendIs_congr (hph k hki)).2 h3⟩
    · rw [hc] at hkS
      obtain ⟨h1, h2, h3⟩ := hr.sR k hkj hkS
      by_cases hki : k = i
      · subst hki
        refine ⟨by rw [hx]; exact h1, stat_pend hpi, pendIs_pend hpi ?_⟩
        rcases ev.2.2.1 hkj hkS with e | ⟨e, hae⟩
        · rw [e]; exact ⟨h1, Or.inl rfl⟩
        · rw [e, hc]; exact ⟨h1, Or.inr ⟨rfl, fun k' hk' => hendE k' hk' hae⟩⟩
      · rw [hc]
        exact ⟨by rw [hx]; exact h1, (stat_congr (by rw [hx]) (hph k hki)).2 h2, (pendIs_congr (hph k hki)).2 h3⟩
    · rw [hc] at hkM
      obtain ⟨h1, h2, h3, h4⟩ := hr.mR k hkj hkM
      by_cases hki : k = i
      · subst hki
        have hnew : (lumi1 (cur1 s) k b) = (cM, s.x k) ∨
            ((lumi1 (cur1 s) k b) = (cM, (L + R) / 2) ∧ ∀ k', s.c k' ≠ cS) := ev.2.2.2 hkj hkM
        refine ⟨by rw [hx]; exact h1, mvIn_pend hpi, pendIs_pend hpi ?_, fun htr => ?_⟩
        · rcases hnew with e | ⟨e, -⟩ <;> rw [e, hx]
          · exact ⟨rfl, Or.inl rfl⟩
          · exact ⟨rfl, Or.inr rfl⟩
        · rw [hc, hx] at *
          rcases htr with t1 | ⟨y, hy, -⟩ | ⟨w, hw, hxm⟩
          · exact h4 (Or.inl t1)
          · rw [hpi] at hy; cases hy
          · rw [hpi] at hw
            injection hw with e1 e2
            rcases hnew with e | ⟨-, hnS⟩
            · rw [e] at e2; exact absurd e2 hxm
            · exact hnS
      · rw [hc, hx]
        refine ⟨h1, (mvIn_congr (hph k hki)).2 h2, (pendIs_congr (hph k hki)).2 h3, fun htr => h4 ?_⟩
        rw [hph k hki] at htr; exact htr
  · -- a Compute
    obtain ⟨w, d, y, h0, hcut, hx, hj, hci, hphi⟩ := hC.view
    by_cases hij : i = j
    · subst hij
      obtain ⟨rfl, rfl⟩ := hr.jPend w d h0
      rw [← hr.jx] at hcut
      have hy := cut_self hcut
      have hc' : s'.c = s.c := by
        funext k; by_cases hki : k = i
        · subst hki; rw [hci, hr.jE]
        · exact (hj k hki).1
      refine ⟨hr.ends, hr.dist, by rw [hc']; exact hr.jE, by rw [hx]; exact hr.jx,
        stat_mv hphi (by rw [hy, hx]), pendIs_mv hphi, fun k hkj hkE => ?_, fun k hkj hkS => ?_,
        fun k hkj hkM => ?_, by rw [hc']; exact hr.mE⟩
      · rw [hc'] at hkE; obtain ⟨h1, h2, h3⟩ := hr.eR k hkj hkE
        exact ⟨by rw [hx]; exact h1, (stat_congr (by rw [hx]) (hj k hkj).2).2 h2, (pendIs_congr (hj k hkj).2).2 h3⟩
      · rw [hc'] at hkS ⊢; obtain ⟨h1, h2, h3⟩ := hr.sR k hkj hkS
        exact ⟨by rw [hx]; exact h1, (stat_congr (by rw [hx]) (hj k hkj).2).2 h2, (pendIs_congr (hj k hkj).2).2 h3⟩
      · rw [hc'] at hkM ⊢; obtain ⟨h1, h2, h3, h4⟩ := hr.mR k hkj hkM
        rw [hx]
        exact ⟨h1, (mvIn_congr (hj k hkj).2).2 h2, (pendIs_congr (hj k hkj).2).2 h3,
          fun htr => h4 (by rw [(hj k hkj).2] at htr; exact htr)⟩
    · rcases col3 (s.c i) with hiS | hiM | hiE
      · -- an S end robot
        obtain ⟨h1, -, h3⟩ := hr.sR i hij hiS
        obtain ⟨hd, hw⟩ := h3 w d h0
        rw [hd, ← h1] at hcut
        have hy := cut_self hcut
        rcases hw with rfl | ⟨rfl, hnoE⟩
        · have hc' : s'.c = s.c := by
            funext k; by_cases hki : k = i
            · subst hki; rw [hci, hiS]
            · exact (hj k hki).1
          refine ⟨hr.ends, hr.dist, by rw [hc']; exact hr.jE, by rw [hx]; exact hr.jx,
            (stat_congr (by rw [hx]) (hj j (Ne.symm hij)).2).2 hr.jStat,
            (pendIs_congr (hj j (Ne.symm hij)).2).2 hr.jPend, fun k hkj hkE => ?_, fun k hkj hkS => ?_,
            fun k hkj hkM => ?_, by rw [hc']; exact hr.mE⟩
          · rw [hc'] at hkE
            have hki : k ≠ i := by intro e; subst e; rw [hiS] at hkE; exact absurd hkE (by decide)
            obtain ⟨k1, k2, k3⟩ := hr.eR k hkj hkE
            exact ⟨by rw [hx]; exact k1, (stat_congr (by rw [hx]) (hj k hki).2).2 k2, (pendIs_congr (hj k hki).2).2 k3⟩
          · rw [hc'] at hkS ⊢
            obtain ⟨k1, k2, k3⟩ := hr.sR k hkj hkS
            by_cases hki : k = i
            · subst hki; exact ⟨by rw [hx]; exact k1, stat_mv hphi (by rw [hy, hx]), pendIs_mv hphi⟩
            · exact ⟨by rw [hx]; exact k1, (stat_congr (by rw [hx]) (hj k hki).2).2 k2,
                (pendIs_congr (hj k hki).2).2 k3⟩
          · rw [hc'] at hkM ⊢
            have hki : k ≠ i := by intro e; subst e; rw [hiS] at hkM; exact absurd hkM (by decide)
            obtain ⟨k1, k2, k3, k4⟩ := hr.mR k hkj hkM
            rw [hx]
            exact ⟨k1, (mvIn_congr (hj k hki).2).2 k2, (pendIs_congr (hj k hki).2).2 k3,
              fun htr => k4 (by rw [(hj k hki).2] at htr; exact htr)⟩
        · -- turns M on its end
          have hSsub : ∀ k, s'.c k = cS → s.c k = cS := by
            intro k hk; by_cases hki : k = i
            · subst hki; rw [hci] at hk; exact absurd hk (by decide)
            · rw [(hj k hki).1] at hk; exact hk
          have hnoE' : ∀ k, k ≠ j → s'.c k ≠ cE := by
            intro k hkj; by_cases hki : k = i
            · subst hki; rw [hci]; decide
            · rw [(hj k hki).1]; exact hnoE k hkj
          refine ⟨hr.ends, hr.dist, by rw [(hj j (Ne.symm hij)).1]; exact hr.jE, by rw [hx]; exact hr.jx,
            (stat_congr (by rw [hx]) (hj j (Ne.symm hij)).2).2 hr.jStat,
            (pendIs_congr (hj j (Ne.symm hij)).2).2 hr.jPend, fun k hkj hkE => absurd hkE (hnoE' k hkj),
            fun k hkj hkS => ?_, fun k hkj hkM => ?_, fun _ => hnoE'⟩
          · have hki : k ≠ i := by intro e; subst e; rw [hci] at hkS; exact absurd hkS (by decide)
            rw [(hj k hki).1] at hkS
            obtain ⟨k1, k2, k3⟩ := hr.sR k hkj hkS
            refine ⟨by rw [hx]; exact k1, (stat_congr (by rw [hx]) (hj k hki).2).2 k2,
              (pendIs_congr (hj k hki).2).2 (fun w' d' hwd => ?_)⟩
            obtain ⟨e1, e2⟩ := k3 w' d' hwd
            exact ⟨e1, by rcases e2 with e2 | ⟨e2, -⟩ <;> [exact Or.inl e2; exact Or.inr ⟨e2, hnoE'⟩]⟩
          · by_cases hki : k = i
            · subst hki
              refine ⟨by rw [hx, h1]; exact Set.left_mem_uIcc, mvIn_mv hphi (by rw [hy, hx]; exact Set.left_mem_uIcc),
                pendIs_mv hphi, fun htr => ?_⟩
              rw [hx] at htr
              rcases htr with t1 | ⟨y', hy', hne⟩ | ⟨w', hw', -⟩
              · exact absurd h1 t1
              · rw [hphi] at hy'; cases hy'; exact absurd hy hne
              · rw [hphi] at hw'; cases hw'
            · rw [(hj k hki).1] at hkM
              obtain ⟨k1, k2, k3, k4⟩ := hr.mR k hkj hkM
              rw [hx]
              refine ⟨k1, (mvIn_congr (hj k hki).2).2 k2, (pendIs_congr (hj k hki).2).2 k3, fun htr k' hk' => ?_⟩
              rw [(hj k hki).2] at htr
              exact k4 htr k' (hSsub k' hk')
      · -- an M end robot
        obtain ⟨h1, h2, h3, h4⟩ := hr.mR i hij hiM
        obtain ⟨-, hd⟩ := h3 w d h0
        obtain rfl : w = cM := (h3 w d h0).1
        have hc' : s'.c = s.c := by
          funext k; by_cases hki : k = i
          · subst hki; rw [hci, hiM]
          · exact (hj k hki).1
        have hyI : y ∈ Set.uIcc (s.x i) ((L + R) / 2) := by
          rcases hd with rfl | rfl
          · rw [cut_self hcut]; exact Set.left_mem_uIcc
          · exact hcut.1
        refine ⟨hr.ends, hr.dist, by rw [hc']; exact hr.jE, by rw [hx]; exact hr.jx,
          (stat_congr (by rw [hx]) (hj j (Ne.symm hij)).2).2 hr.jStat,
          (pendIs_congr (hj j (Ne.symm hij)).2).2 hr.jPend, fun k hkj hkE => ?_, fun k hkj hkS => ?_,
          fun k hkj hkM => ?_, by rw [hc']; exact hr.mE⟩
        · rw [hc'] at hkE
          have hki : k ≠ i := by intro e; subst e; rw [hiM] at hkE; exact absurd hkE (by decide)
          obtain ⟨k1, k2, k3⟩ := hr.eR k hkj hkE
          exact ⟨by rw [hx]; exact k1, (stat_congr (by rw [hx]) (hj k hki).2).2 k2, (pendIs_congr (hj k hki).2).2 k3⟩
        · rw [hc'] at hkS ⊢
          have hki : k ≠ i := by intro e; subst e; rw [hiM] at hkS; exact absurd hkS (by decide)
          obtain ⟨k1, k2, k3⟩ := hr.sR k hkj hkS
          exact ⟨by rw [hx]; exact k1, (stat_congr (by rw [hx]) (hj k hki).2).2 k2, (pendIs_congr (hj k hki).2).2 k3⟩
        · rw [hc'] at hkM ⊢
          by_cases hki : k = i
          · subst hki
            refine ⟨by rw [hx]; exact h1, mvIn_mv hphi (by rw [hx]; exact hyI), pendIs_mv hphi, fun htr => ?_⟩
            rw [hx] at htr
            rcases htr with t1 | ⟨y', hy', hne⟩ | ⟨w', hw', -⟩
            · exact h4 (Or.inl t1)
            · rw [hphi] at hy'; cases hy'
              rcases hd with rfl | rfl
              · exact absurd (cut_self hcut) hne
              · by_cases hxm : s.x k = (L + R) / 2
                · rw [hxm] at hcut; exact absurd (by rw [cut_self hcut, hxm]) hne
                · exact h4 (Or.inr (Or.inr ⟨_, h0, hxm⟩))
            · rw [hphi] at hw'; cases hw'
          · obtain ⟨k1, k2, k3, k4⟩ := hr.mR k hkj hkM
            rw [hx]
            exact ⟨k1, (mvIn_congr (hj k hki).2).2 k2, (pendIs_congr (hj k hki).2).2 k3,
              fun htr => k4 (by rw [(hj k hki).2] at htr; exact htr)⟩
      · -- an E end robot
        obtain ⟨h1, -, h3⟩ := hr.eR i hij hiE
        obtain ⟨hd, hw⟩ := h3 w d h0
        rw [hd, ← h1] at hcut
        have hy := cut_self hcut
        -- no M robot while an end robot shows E
        have hnoM : ∀ k, s.c k ≠ cM := by
          intro k hk
          have hkj : k ≠ j := by intro e; subst e; rw [hr.jE] at hk; exact absurd hk (by decide)
          exact hr.mE ⟨k, hkj, hk⟩ i hij hiE
        have hnoM' : ∀ k, s'.c k ≠ cM := by
          intro k; by_cases hki : k = i
          · subst hki; rw [hci]; rcases hw with rfl | rfl <;> decide
          · rw [(hj k hki).1]; exact hnoM k
        refine ⟨hr.ends, hr.dist, by rw [(hj j (Ne.symm hij)).1]; exact hr.jE, by rw [hx]; exact hr.jx,
          (stat_congr (by rw [hx]) (hj j (Ne.symm hij)).2).2 hr.jStat,
          (pendIs_congr (hj j (Ne.symm hij)).2).2 hr.jPend, fun k hkj hkE => ?_, fun k hkj hkS => ?_,
          fun k hkj hkM => absurd hkM (hnoM' k), fun ⟨k, _, hkM⟩ => absurd hkM (hnoM' k)⟩
        · by_cases hki : k = i
          · subst hki; exact ⟨by rw [hx]; exact h1, stat_mv hphi (by rw [hy, hx]), pendIs_mv hphi⟩
          · rw [(hj k hki).1] at hkE
            obtain ⟨k1, k2, k3⟩ := hr.eR k hkj hkE
            exact ⟨by rw [hx]; exact k1, (stat_congr (by rw [hx]) (hj k hki).2).2 k2, (pendIs_congr (hj k hki).2).2 k3⟩
        · by_cases hki : k = i
          · subst hki; exact ⟨by rw [hx]; exact h1, stat_mv hphi (by rw [hy, hx]), pendIs_mv hphi⟩
          · rw [(hj k hki).1] at hkS
            obtain ⟨k1, k2, k3⟩ := hr.sR k hkj hkS
            refine ⟨by rw [hx]; exact k1, (stat_congr (by rw [hx]) (hj k hki).2).2 k2,
              (pendIs_congr (hj k hki).2).2 (fun w' d' hwd => ?_)⟩
            obtain ⟨e1, e2⟩ := k3 w' d' hwd
            refine ⟨e1, ?_⟩
            rcases e2 with e2 | ⟨-, hnE⟩
            · exact Or.inl e2
            · exact absurd hiE (hnE i hij)
  · -- a progress
    by_cases hst : Stat s i
    · rw [prog_stat hP hst]; exact hr
    · have hij : i ≠ j := by intro e; subst e; exact hst hr.jStat
      have hiM : s.c i = cM := by
        rcases col3 (s.c i) with h1 | h1 | h1
        · exact absurd (hr.sR i hij h1).2.1 hst
        · exact h1
        · exact absurd (hr.eR i hij h1).2.1 hst
      obtain ⟨y, z, h0, hz, hc, hph, hx, hxi⟩ := hP.view
      obtain ⟨h1, h2, h3, h4⟩ := hr.mR i hij hiM
      obtain ⟨hz1, hyz⟩ := uIcc_toward h1 (h2 y h0) hz
      have hyx : y ≠ s.x i := fun e => hst (fun y' hy' => by rw [h0] at hy'; cases hy'; exact e)
      have hnoS : ∀ k', s.c k' ≠ cS := h4 (Or.inr (Or.inl ⟨y, h0, hyx⟩))
      refine ⟨hr.ends, hr.dist, by rw [hc]; exact hr.jE, by rw [hx j (Ne.symm hij)]; exact hr.jx,
        (stat_congr (hx j (Ne.symm hij)) (by rw [hph])).2 hr.jStat, (pendIs_congr (by rw [hph])).2 hr.jPend,
        fun k hkj hkE => ?_, fun k hkj hkS => ?_, fun k hkj hkM => ?_, by rw [hc]; exact hr.mE⟩
      · rw [hc] at hkE
        have hki : k ≠ i := by intro e; subst e; rw [hiM] at hkE; exact absurd hkE (by decide)
        obtain ⟨k1, k2, k3⟩ := hr.eR k hkj hkE
        exact ⟨by rw [hx k hki]; exact k1, (stat_congr (hx k hki) (by rw [hph])).2 k2,
          (pendIs_congr (by rw [hph])).2 k3⟩
      · rw [hc] at hkS; exact absurd hkS (hnoS k)
      · rw [hc] at hkM ⊢
        by_cases hki : k = i
        · subst hki
          refine ⟨by rw [hxi]; exact hz1, fun y' hy' => ?_, pendIs_mv (by rw [hph]; exact h0),
            fun _ => hnoS⟩
          rw [hph, h0] at hy'; cases hy'; rw [hxi]; exact hyz
        · obtain ⟨k1, k2, k3, k4⟩ := hr.mR k hkj hkM
          rw [hx k hki]
          exact ⟨k1, (mvIn_congr (by rw [hph])).2 k2, (pendIs_congr (by rw [hph])).2 k3, fun _ => hnoS⟩
  · -- an arrival
    by_cases hst : Stat s i
    · obtain ⟨hx, hc, hph, hphi⟩ := arr_stat hA hst
      refine ⟨hr.ends, hr.dist, by rw [hc]; exact hr.jE, by rw [hx]; exact hr.jx, ?_, ?_,
        fun k hkj hkE => ?_, fun k hkj hkS => ?_, fun k hkj hkM => ?_, by rw [hc]; exact hr.mE⟩
      · by_cases hji : j = i
        · subst hji; exact stat_idle hphi
        · exact (stat_congr (by rw [hx]) (hph j hji)).2 hr.jStat
      · by_cases hji : j = i
        · subst hji; exact pendIs_idle hphi
        · exact (pendIs_congr (hph j hji)).2 hr.jPend
      · rw [hc] at hkE
        obtain ⟨k1, k2, k3⟩ := hr.eR k hkj hkE
        by_cases hki : k = i
        · subst hki; exact ⟨by rw [hx]; exact k1, stat_idle hphi, pendIs_idle hphi⟩
        · exact ⟨by rw [hx]; exact k1, (stat_congr (by rw [hx]) (hph k hki)).2 k2, (pendIs_congr (hph k hki)).2 k3⟩
      · rw [hc] at hkS ⊢
        obtain ⟨k1, k2, k3⟩ := hr.sR k hkj hkS
        by_cases hki : k = i
        · subst hki; exact ⟨by rw [hx]; exact k1, stat_idle hphi, pendIs_idle hphi⟩
        · exact ⟨by rw [hx]; exact k1, (stat_congr (by rw [hx]) (hph k hki)).2 k2, (pendIs_congr (hph k hki)).2 k3⟩
      · rw [hc] at hkM ⊢
        obtain ⟨k1, k2, k3, k4⟩ := hr.mR k hkj hkM
        rw [hx]
        by_cases hki : k = i
        · subst hki
          refine ⟨k1, mvIn_idle hphi, pendIs_idle hphi, fun htr => k4 ?_⟩
          rcases htr with t1 | ⟨y', hy', -⟩ | ⟨w', hw', -⟩
          · exact Or.inl t1
          · rw [hphi] at hy'; cases hy'
          · rw [hphi] at hw'; cases hw'
        · exact ⟨k1, (mvIn_congr (hph k hki)).2 k2, (pendIs_congr (hph k hki)).2 k3,
            fun htr => k4 (by rw [hph k hki] at htr; exact htr)⟩
    · have hij : i ≠ j := by intro e; subst e; exact hst hr.jStat
      have hiM : s.c i = cM := by
        rcases col3 (s.c i) with h1 | h1 | h1
        · exact absurd (hr.sR i hij h1).2.1 hst
        · exact h1
        · exact absurd (hr.eR i hij h1).2.1 hst
      obtain ⟨y, h0, hc, hj, hxi, hphi⟩ := hA.view
      obtain ⟨h1, h2, h3, h4⟩ := hr.mR i hij hiM
      obtain ⟨hz1, -⟩ := uIcc_toward h1 (h2 y h0) Set.right_mem_uIcc
      have hyx : y ≠ s.x i := fun e => hst (fun y' hy' => by rw [h0] at hy'; cases hy'; exact e)
      have hnoS : ∀ k', s.c k' ≠ cS := h4 (Or.inr (Or.inl ⟨y, h0, hyx⟩))
      refine ⟨hr.ends, hr.dist, by rw [hc]; exact hr.jE, by rw [(hj j (Ne.symm hij)).1]; exact hr.jx,
        (stat_congr (hj j (Ne.symm hij)).1 (hj j (Ne.symm hij)).2).2 hr.jStat,
        (pendIs_congr (hj j (Ne.symm hij)).2).2 hr.jPend,
        fun k hkj hkE => ?_, fun k hkj hkS => ?_, fun k hkj hkM => ?_, by rw [hc]; exact hr.mE⟩
      · rw [hc] at hkE
        have hki : k ≠ i := by intro e; subst e; rw [hiM] at hkE; exact absurd hkE (by decide)
        obtain ⟨k1, k2, k3⟩ := hr.eR k hkj hkE
        exact ⟨by rw [(hj k hki).1]; exact k1, (stat_congr (hj k hki).1 (hj k hki).2).2 k2,
          (pendIs_congr (hj k hki).2).2 k3⟩
      · rw [hc] at hkS; exact absurd hkS (hnoS k)
      · rw [hc] at hkM ⊢
        by_cases hki : k = i
        · subst hki
          exact ⟨by rw [hxi]; exact hz1, mvIn_idle hphi, pendIs_idle hphi, fun _ => hnoS⟩
        · obtain ⟨k1, k2, k3, k4⟩ := hr.mR k hkj hkM
          rw [(hj k hki).1]
          exact ⟨k1, (mvIn_congr (hj k hki).2).2 k2, (pendIs_congr (hj k hki).2).2 k3, fun _ => hnoS⟩

theorem pres_GPb {L R : ℝ} (h : InvGPb L R s) (hs : Step1 s s') : LInv s' (upd s' (.GPb L R)) := by
  obtain ⟨j, o, hr⟩ := h.roles
  exact GPb_handover h.lt (pres_GPbR h hr hs)

end MobilityMatters.Survey.Gathering.Nakai
