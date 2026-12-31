module

public import MobilityMatters.Papers.Dobrev2006TimeStuck

@[expose] public section

/-!
# A phase that never ends: the simulation on the witness graph

(`proof/bhs-time-lower-bound.md`, §4, Case 1.)
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {M d : ℕ}

/-! ## The links that the witness redirects are exactly the blocked ones -/

section Labels

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

omit hM hd in
lemma getElem_inj_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) {p q : ℕ} (hp : p < l.length)
    (hq : q < l.length) (h : l[p] = l[q]) : p = q :=
  (List.Nodup.getElem_inj_iff hl).mp h

/-- At a node with a chord, the hub of the cell is behind the label of the chord only. -/
lemma chord_index (hub : Nd M d → Bool) (s : Bool) (j : Fin M) (o : Fin d) (ho : o.val + 2 < d)
    (p : ℕ) (hp : p < (nb (cF M d) hub (.cell s j o)).length)
    (h : (nb (cF M d) hub (.cell s j o))[p] = nd s j.val (d - 1)) :
    p = yLabH hub (.cell s j o) := by
  have hc : (cF M d).Ok := cF_ok hM hd
  have hnd := hc.nodup hub (.cell s j o)
  have hl := nb_chord hM hd hub s j o ho
  have hy : yLabH hub (.cell s j o) < (nb (cF M d) hub (.cell s j o)).length := by
    rw [hl]; simp only [yLabH, if_pos ho]; cases hub (.cell s j o) <;> simp
  apply getElem_inj_of_nodup hnd hp hy
  rw [h]
  simp only [List.getElem_of_eq hl, yLabH, if_pos ho]
  by_cases hh : hub (.cell s j o) = true <;> simp [hh]

lemma home_index (hub : Nd M d → Bool) (s : Bool) (p : ℕ)
    (hp : p < (nb (cF M d) hub .home).length)
    (h : (nb (cF M d) hub .home)[p] = nd s 0 0) : p = if s then 1 else 0 := by
  have hl := nb_home hM hd hub
  have hp2 : p < 2 := by have := hp; simp only [hl] at this; simpa using this
  rw [List.getElem_of_eq hl] at h
  have hne : (nd false 0 0 : Nd M d) ≠ nd true 0 0 := by
    rw [nd00 hM (by omega), nd00 hM (by omega)]; simp
  interval_cases p <;> cases s <;> simp_all

lemma hub_index (hub : Nd M d → Bool) (s : Bool) (j : ℕ) (hj : j + 1 < M) (p : ℕ)
    (hp : p < (nb (cF M d) hub (nd s j (d - 1))).length)
    (h : (nb (cF M d) hub (nd s j (d - 1)))[p] = nd s (j + 1) 0) : p = d - 1 := by
  have hc : (cF M d).Ok := cF_ok hM hd
  have hnd := hc.nodup hub (nd s j (d - 1))
  have hx : (nd s j (d - 1) : Nd M d) = .cell s ⟨j, by omega⟩ ⟨d - 1, by omega⟩ :=
    nd_eq s (by omega) (by omega)
  have hl := nb_hub hM hd hub s ⟨j, by omega⟩ ⟨d - 1, by omega⟩ (by simp; omega)
  rw [← hx] at hl
  have hlen : (nb (cF M d) hub (nd s j (d - 1))).length = d := by rw [hl]; simp; omega
  have hlast : (nb (cF M d) hub (nd s j (d - 1)))[d - 1]'(by omega) = nd s (j + 1) 0 := by
    simp only [List.getElem_of_eq hl]
    rw [getElem_hubList]
    simp only [show ¬ (d - 1 = 0) by omega, show ¬ (d - 1 ≤ d - 2) by omega, if_false, outN]
    rw [if_neg (by simp; omega), if_pos hj]
  exact getElem_inj_of_nodup hnd hp (by omega) (by rw [h, hlast])

/-- At the closed end, the node behind the boundary is behind the label of the boundary only. -/
lemma closed_index (hub : Nd M d → Bool) (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) (p : ℕ)
    (hp : p < (nb (cF M d) hub (closedEnd ph)).length)
    (h : (nb (cF M d) hub (closedEnd ph))[p] = closedTgt ph) : p = closedLab (d := d) ph := by
  have hjc := jc_lt hM hd ph hb
  generalize hx : (closedEnd ph : Nd M d) = x at hp h
  unfold closedEnd at hx
  unfold closedLab closedTgt at *
  by_cases h0 : ph.jc = 0
  · rw [if_pos h0] at hx ⊢
    subst hx
    rw [h0] at h
    have := home_index hM hd hub (!ph.lft) p hp h
    cases hl : ph.lft <;> simp_all
  · rw [if_neg h0] at hx ⊢
    subst hx
    exact hub_index hM hd hub (!ph.lft) (ph.jc - 1) (by omega) p hp
      (by rw [h]; congr 1; omega)

lemma chord_at_yLab (hub : Nd M d → Bool) (s : Bool) (j : Fin M) (o : Fin d) (ho : o.val + 2 < d)
    (hp : yLabH hub (.cell s j o) < (nb (cF M d) hub (.cell s j o)).length) :
    (nb (cF M d) hub (.cell s j o))[yLabH hub (.cell s j o)] = nd s j.val (d - 1) := by
  have hl := nb_chord hM hd hub s j o ho
  simp only [List.getElem_of_eq hl, yLabH, if_pos ho]
  by_cases hh : hub (.cell s j o) = true <;> simp [hh]

lemma closed_at_lab (hub : Nd M d → Bool) (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M)
    (hp : closedLab (d := d) ph < (nb (cF M d) hub (closedEnd ph)).length) :
    (nb (cF M d) hub (closedEnd ph))[closedLab (d := d) ph] = closedTgt ph := by
  have hjc := jc_lt hM hd ph hb
  generalize hx : (closedEnd ph : Nd M d) = x at hp ⊢
  unfold closedEnd at hx
  have key : ∀ (q : ℕ) (hq : q < (nb (cF M d) hub x).length), q = closedLab (d := d) ph →
      (nb (cF M d) hub x)[q] = closedTgt ph := by
    intro q hq hqe
    unfold closedLab closedTgt at *
    by_cases h0 : ph.jc = 0
    · rw [if_pos h0] at hx hqe
      subst hx
      have hl := nb_home hM hd hub
      rw [List.getElem_of_eq hl, h0]
      cases hlf : ph.lft <;> simp_all
    · rw [if_neg h0] at hx hqe
      subst hx; subst hqe
      have hx' : (nd (!ph.lft) (ph.jc - 1) (d - 1) : Nd M d) =
          .cell (!ph.lft) ⟨ph.jc - 1, by omega⟩ ⟨d - 1, by omega⟩ := nd_eq _ (by omega) (by omega)
      have hl := nb_hub hM hd hub (!ph.lft) ⟨ph.jc - 1, by omega⟩ ⟨d - 1, by omega⟩ (by simp; omega)
      rw [← hx'] at hl
      simp only [List.getElem_of_eq hl]
      rw [getElem_hubList]
      simp only [show ¬ (d - 1 = 0) by omega, show ¬ (d - 1 ≤ d - 2) by omega, if_false, outN]
      rw [if_neg (by simp; omega), if_pos (by omega)]
      congr 1; omega
  exact key _ hp rfl

lemma chord_at_yLab' (hub : Nd M d → Bool) (x : Nd M d) (s : Bool) (j : Fin M) (o : Fin d)
    (hx : x = .cell s j o) (ho : o.val + 2 < d) (hp : yLabH hub x < (nb (cF M d) hub x).length) :
    (nb (cF M d) hub x)[yLabH hub x] = nd s j.val (d - 1) := by
  subst hx; exact chord_at_yLab hM hd hub s j o ho hp

lemma closed_at_lab' (hub : Nd M d → Bool) (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) (x : Nd M d)
    (hx : x = closedEnd ph) (q : ℕ) (hq : q = closedLab (d := d) ph)
    (hlt : q < (nb (cF M d) hub x).length) : (nb (cF M d) hub x)[q] = closedTgt ph := by
  subst hx; subst hq; exact closed_at_lab hM hd hub ph hb hlt

end Labels

/-! ## Facts along a play that never ends -/

section Never

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)
  (hF : F + 4 ≤ 2 * M) (hF1 : 1 ≤ F)
include hF hF1

/-- The reads of an agent in transit on the final graph are its reads in the play. -/
lemma nbr_dinf (hS : ∀ t, ¬ Ended F (vrun hcF P F hk t).ph) (t : ℕ) (i : Fin k) (p : Fin d)
    (hp : (vrun hcF P F hk t).cfg.status i = .transit p) :
    (vnet hcF (dinf hcF P F hk)).nbr ((vrun hcF P F hk t).cfg.pos i) p =
      (vnet hcF (vrun hcF P F hk t).dec).nbr ((vrun hcF P F hk t).cfg.pos i) p := by
  have hg := (inv_vrun hcF P F hk hF hF1 t).game (hS t)
  apply vnet_nbr_congr
  set x := (vrun hcF P F hk t).cfg.pos i
  by_cases hxc : ChordP x
  · by_cases hdx : (vrun hcF P F hk t).dec x = none
    · right
      have hxo : openP (vrun hcF P F hk t).ph x := by
        rcases hg.pos i with h1 | h1
        · exact absurd hdx (hg.decK x hxc h1)
        · exact h1
      by_contra hp0
      exact hg.lab0 i p hp hxo hxc hp0 hdx
    · left; intro; exact hubOf_dinf hcF P F hk t x hdx
  · left; intro h; exact absurd h hxc

/-- The phase of the last flip is reached exactly at its first time. -/
lemma ph_eq_iff (hS : ∀ t, ¬ Ended F (vrun hcF P F hk t).ph) (t₀ : ℕ)
    (hph : ∀ t, t₀ ≤ t → (vrun hcF P F hk t).ph = (vrun hcF P F hk t₀).ph)
    (hfirst : 0 < t₀ → (vrun hcF P F hk (t₀ - 1)).ph ≠ (vrun hcF P F hk t₀).ph) (t : ℕ) :
    (vrun hcF P F hk t).ph = (vrun hcF P F hk t₀).ph ↔ t₀ ≤ t := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    apply hfirst (by omega)
    apply ph_eq_of_nflips (inv_vrun hcF P F hk hF hF1 _).shape (inv_vrun hcF P F hk hF hF1 _).shape
    have h1 := nflips_mono hcF P F hk (show t ≤ t₀ - 1 by omega)
    have h2 := nflips_mono hcF P F hk (show t₀ - 1 ≤ t₀ by omega)
    simp only at h1 h2
    rw [h] at h1
    omega
  · exact hph t

/-- **Fewer than `d - 1` agents are ever blocked at the open hub of the last phase.** -/
lemma openCount_lt (hS : ∀ t, ¬ Ended F (vrun hcF P F hk t).ph) (t₀ : ℕ)
    (hph : ∀ t, t₀ ≤ t → (vrun hcF P F hk t).ph = (vrun hcF P F hk t₀).ph)
    (hfirst : 0 < t₀ → (vrun hcF P F hk (t₀ - 1)).ph ≠ (vrun hcF P F hk t₀).ph) (t : ℕ)
    (ht : t₀ ≤ t) :
    openCount (vrun hcF P F hk t₀).ph (vrun hcF P F hk t).dec (vrun hcF P F hk t).cfg < d - 1 := by
  classical
  have hd := hcF.hd; have hM := hcF.hM
  rcases Nat.eq_or_lt_of_le ht with rfl | hlt
  · -- just after the last flip (or at the start), no agent is in the open cell
    have hnone : ∀ i, ¬ BlockedY (vrun hcF P F hk t₀).ph (vrun hcF P F hk t₀).dec
        (vrun hcF P F hk t₀).cfg i := by
      rintro i ⟨p, hp, hio, -⟩
      rcases Nat.eq_zero_or_pos t₀ with h0 | h0
      · subst h0; simp [vrun, init] at hp
      · obtain ⟨s, rfl⟩ : ∃ s, t₀ = s + 1 := ⟨t₀ - 1, by omega⟩
        have hne := hfirst (by omega)
        simp only [Nat.add_sub_cancel] at hne
        rcases vstep_ph hcF P F hk s (vrun hcF P F hk s) with h1 | ⟨h1, -, -⟩
        · exact hne h1.symm
        · have hb := bounds_of F _ (inv_vrun hcF P F hk hF hF1 s).shape (hS s) hF
          have hg := gameInv_step hcF P F _ hb (hS s) _ _ ((inv_vrun hcF P F hk hF hF1 s).game (hS s))
            (ev F hk s (vrun hcF P F hk s)) (by
              intro he; simp only [ev, decide_eq_true_eq] at he; exact he)
          have hpos := hg.pos i
          have hcfg : (vrun hcF P F hk (s + 1)).cfg =
              step (vnet hcF (departDec hcF P F (vrun hcF P F hk s).ph (vrun hcF P F hk s).dec
                (vrun hcF P F hk s).cfg (ev F hk s (vrun hcF P F hk s)))) .bh P
                (vrun hcF P F hk s).cfg (ev F hk s (vrun hcF P F hk s)) := by
            show (vstep hcF P F hk s _).cfg = _
            unfold vstep; simp only; split_ifs <;> rfl
          rw [← hcfg] at hpos
          have h1' : (vrun hcF P F hk (s + 1)).ph = (vrun hcF P F hk s).ph.flip := h1
          rw [h1'] at hio
          exact openP_flip hM hd hio hpos
    have : Finset.univ.filter (fun i => BlockedY (vrun hcF P F hk t₀).ph (vrun hcF P F hk t₀).dec
        (vrun hcF P F hk t₀).cfg i) = ∅ := by
      ext i; simp [hnone i]
    unfold openCount
    rw [show (Finset.univ.filter fun i => BlockedY (vrun hcF P F hk t₀).ph
      (vrun hcF P F hk t₀).dec (vrun hcF P F hk t₀).cfg i) = ∅ from by convert this]
    simp; omega
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have e1 := hph t' (by omega)
    have e2 := hph (t' + 1) (by omega)
    have hnf := vstep_noflip hcF P F hk t' (vrun hcF P F hk t') (hS t') (by
      show (vrun hcF P F hk (t' + 1)).ph = _; rw [e1, e2])
    rw [← e1]
    exact hnf.2

end Never

/-! ## The links of the agents, read on the witness -/

section Links

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)
  (hF : F + 4 ≤ 2 * M) (hF1 : 1 ≤ F)
  (hS : ∀ t, ¬ Ended F (vrun hcF P F hk t).ph) (t₀ t₁ : ℕ) (h01 : t₀ ≤ t₁)
  (hph : ∀ t, t₀ ≤ t → (vrun hcF P F hk t).ph = (vrun hcF P F hk t₀).ph)
  (hfirst : 0 < t₀ → (vrun hcF P F hk (t₀ - 1)).ph ≠ (vrun hcF P F hk t₀).ph)
  (hdec : ∀ t, t₁ ≤ t → (vrun hcF P F hk t).dec = (vrun hcF P F hk t₁).dec)
  (m : ℕ) (hm : m + 2 ≤ d)
  (hpost : ∀ o, m ≤ o → o + 2 < d →
    (vrun hcF P F hk t₁).dec (nd (vrun hcF P F hk t₀).ph.lft (vrun hcF P F hk t₀).ph.jo o) = none)
include hF hF1 hS h01 hph hfirst hdec hm hpost

/-- The agents are in `KO` of the last phase. -/
lemma pos_KO₀ (t : ℕ) (i : Fin k) :
    KO (vrun hcF P F hk t₀).ph ((vrun hcF P F hk t).cfg.pos i) := by
  have h1 := pos_reg hcF P F hk hF hF1 hS t i
  by_cases ht : t₀ ≤ t
  · rwa [hph t ht] at h1
  · rcases reg_mono hcF P F hk hF hF1 hS (show t ≤ t₀ by omega) with h | h
    · rw [h]; exact h1
    · exact h _ (Or.inl h1)

/-- **The link of an agent in transit**: blocked in the last phase, the witness sends it to `bh`;
otherwise its end is in `KO` of the last phase. -/
lemma link_facts (t : ℕ) (i : Fin k) (p : Fin d)
    (hp : (vrun hcF P F hk t).cfg.status i = .transit p) :
    ((Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec (vrun hcF P F hk t).cfg i ∧
        t₀ ≤ t) →
      repl (vrun hcF P F hk t₀).ph m ((vrun hcF P F hk t).cfg.pos i)
        ((vnet hcF (dinf hcF P F hk)).nbr ((vrun hcF P F hk t).cfg.pos i) p) = .bh) ∧
    (¬ (Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec (vrun hcF P F hk t).cfg i ∧
        t₀ ≤ t) →
      KO (vrun hcF P F hk t₀).ph
        ((vnet hcF (dinf hcF P F hk)).nbr ((vrun hcF P F hk t).cfg.pos i) p)) := by
  have hM := hcF.hM; have hd := hcF.hd
  set ph₀ := (vrun hcF P F hk t₀).ph with hph₀
  set st := vrun hcF P F hk t with hst
  have hg := (inv_vrun hcF P F hk hF hF1 t).game (hS t)
  rw [← hst] at hg
  have hb := bounds_of F _ (inv_vrun hcF P F hk hF hF1 t).shape (hS t) hF
  rw [← hst] at hb
  rw [nbr_dinf hcF P F hk hF hF1 hS t i p hp]
  obtain ⟨hpl, hdr⟩ := hg.tr i p hp
  constructor
  · rintro ⟨⟨-, hbl⟩, ht⟩
    have e := hph t ht
    have hb₀ : ph₀.a + 1 < M ∧ ph₀.c + 1 < M := by rw [← e]; exact hb
    rcases hbl with ⟨q, hq, hio, hql⟩ | ⟨q, hq, hce, hql⟩
    · rw [hp] at hq; cases hq
      -- blocked on the link to the open hub: the node is a decided node with a chord
      have hcnt : openCount st.ph st.dec st.cfg < d - 1 := by
        rw [e]; exact openCount_lt hcF P F hk hF hF1 hS t₀ hph hfirst t ht
      have hxc := blockedY_chord hcF st.ph hb st.dec st.cfg hg hcnt i ⟨p, hp, hio, hql⟩
      have hdx : st.dec (st.cfg.pos i) ≠ none := by
        apply hg.lab0 i p hp hio hxc
        rw [hql]; obtain ⟨j, o, hxe, -, -⟩ := openP_cell hio
        rw [hxe]; simp only [yLab]; split_ifs <;> omega
      have hd₁ : (vrun hcF P F hk t₁).dec (st.cfg.pos i) ≠ none := by
        by_cases htt : t ≤ t₁
        · rw [dec_stable hcF P F hk htt _ hdx]; exact hdx
        · rw [← hdec t (by omega)]; exact hdx
      rw [e] at hio
      obtain ⟨j, o, hxe, hj, ho⟩ := openP_cell hio
      have hoc : o.val + 2 < d := by rw [hxe] at hxc; exact hxc
      have hcell : (Nd.cell ph₀.lft j o : Nd M d) = nd ph₀.lft ph₀.jo o.val := by
        rw [← hj, nd_val]
      have hred : RedN ph₀ m (st.cfg.pos i) := by
        refine ⟨o.val, ?_, by rw [hxe, hcell]⟩
        by_contra hmo; push Not at hmo
        apply hd₁
        rw [hxe, hcell]
        exact hpost o.val hmo hoc
      have hz : (vnet hcF st.dec).nbr (st.cfg.pos i) p = openHub ph₀ := by
        rw [vnet_nbr hcF st.dec _ p hpl]
        have hpy : p.val = yLabH (hubOf st.dec) (st.cfg.pos i) := by rw [hql, yLab_eq]
        simp only [hpy]
        rw [chord_at_yLab' hM hd _ _ _ _ _ hxe hoc]
        unfold openHub; rw [hj]
      rw [hz]
      unfold repl; rw [if_pos (Or.inl ⟨hred, rfl⟩)]
    · rw [hp] at hq; cases hq
      -- blocked on the closed boundary
      rw [e] at hce hql
      have hz : (vnet hcF st.dec).nbr (st.cfg.pos i) p = closedTgt ph₀ := by
        rw [vnet_nbr hcF st.dec _ p hpl]
        exact closed_at_lab' hM hd _ ph₀ hb₀ _ hce p.val hql hpl
      rw [hz]
      unfold repl; rw [if_pos (Or.inr ⟨hce, rfl⟩)]
  · intro hnb
    by_cases ht : t₀ ≤ t
    · have e := hph t ht
      have hnb' : ¬ Blocked F st.ph st.dec st.cfg i := fun h => hnb ⟨h, ht⟩
      rcases hdr with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | h3
      · exact absurd ⟨hS t, Or.inl ⟨p, hp, h1, by rw [yLab_eq]; exact h2⟩⟩ hnb'
      · exact absurd ⟨hS t, Or.inr ⟨p, hp, h1, h2⟩⟩ hnb'
      · rw [← e]; exact h3.1
    · have hreg : Reg st.ph ((vnet hcF st.dec).nbr (st.cfg.pos i) p) := by
        rcases hdr with ⟨-, -, h⟩ | ⟨-, -, h⟩ | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h.1
      rcases reg_mono hcF P F hk hF hF1 hS (show t ≤ t₀ by omega) with h | h
      · exfalso
        have := (ph_eq_iff hcF P F hk hF hF1 hS t₀ hph hfirst t).mp h.symm
        omega
      · exact h _ hreg

end Links

/-! ## The witness network against the final network -/

section WitNet

variable (hM : 1 ≤ M) (hd : 4 ≤ d) (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) (m : ℕ)
  (hm : m + 2 ≤ d) (hcW : (cW ph m : Cfg M d).Ok) (hcF : (cF M d).Ok) (hub : Nd M d → Bool)
include hM hd hb hm

omit hM hd hb hm in
lemma idxOf_map_repl (a z : Nd M d) (ha : a ≠ .bh) (ha2 : a ≠ openHub ph) (ha3 : a ≠ closedTgt ph)
    (l : List (Nd M d)) : (l.map (repl ph m z)).idxOf a = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.map_cons, List.idxOf_cons, ih]
    have : (repl ph m z w == a) = (w == a) := by
      unfold repl
      split_ifs with h
      · have hw : w ≠ a := by
          rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Ne.symm ha2
          · exact Ne.symm ha3
        simp [Ne.symm ha, hw]
      · rfl
    rw [this]

lemma wit_degree {x : Nd M d} (hx : KO ph x) :
    (net (ring (cW ph m) hub hcW)).degree x = (net (ring (cF M d) hub hcF)).degree x := by
  show (nb (cW ph m) hub x).length = (nb (cF M d) hub x).length
  rw [nb_cW hM hd ph hb m hub hx hm, List.length_map]

lemma wit_nbr {x : Nd M d} (hx : KO ph x) (p : Fin d)
    (hp : p.val < (nb (cF M d) hub x).length) :
    (net (ring (cW ph m) hub hcW)).nbr x p = repl ph m x ((net (ring (cF M d) hub hcF)).nbr x p) := by
  have e := nb_cW hM hd ph hb m hub hx hm
  have hp' : p.val < (nb (cW ph m) hub x).length := by rw [e, List.length_map]; exact hp
  show lnbr _ x p = repl ph m x (lnbr _ x p)
  simp only [lnbr, hp, hp', dite_true]
  simp only [List.getElem_of_eq e, List.getElem_map]

lemma wit_rev {x : Nd M d} (hx : KO ph x) (p : Fin d) (hp : p.val < (nb (cF M d) hub x).length)
    (hz : KO ph ((net (ring (cF M d) hub hcF)).nbr x p)) :
    (net (ring (cW ph m) hub hcW)).rev x p = (net (ring (cF M d) hub hcF)).rev x p := by
  have hn := wit_nbr hM hd ph hb m hm hcW hcF hub hx p hp
  rw [repl_of_KO hM hd ph hb m hz] at hn
  have hxb := (KO_ne hM hd ph hb hx).1
  apply Fin.ext
  show (nb (cW ph m) hub (lnbr (nb (cW ph m) hub) x p)).idxOf x % d =
    (nb (cF M d) hub (lnbr (nb (cF M d) hub) x p)).idxOf x % d
  have hn' : lnbr (nb (cW ph m) hub) x p = lnbr (nb (cF M d) hub) x p := hn
  have hz' : KO ph (lnbr (nb (cF M d) hub) x p) := hz
  obtain ⟨-, hx2, hx3, -, -⟩ := KO_ne hM hd ph hb hx
  rw [hn', nb_cW hM hd ph hb m hub hz' hm, idxOf_map_repl ph m _ _ hxb hx3 hx2]

end WitNet

/-! ## Case 1 is impossible: the game ends -/

lemma step_dead_any {S W : Type*} {k : ℕ} (P : Protocol S W d) {V : Type*} [DecidableEq V]
    (N : Net V d) (b : V) (c : Config V S W d k) (i : Fin k) (hd : c.status i = .dead)
    (x y : Bool) : step N b P c (i, x) = step N b P c (i, y) := by
  cases x <;> cases y <;> simp [step_dead _ _ _ c i hd]

section Main

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)
  (hF : F + 4 ≤ 2 * M) (hF1 : 1 ≤ F)
include hF hF1

/-- **If the protocol solves every ring of fan cells, the game ends**: a phase that never ends
gives a witness graph on which it fails (`proof/bhs-time-lower-bound.md`, §4, Case 1). -/
theorem game_ends
    (hsolve : ∀ (c : Cfg M d) (hc : c.Ok) (b : Nd M d), b ≠ .home →
      SolvesCover (ring c (hubOf (dinf hcF P F hk)) hc) .home b P k) :
    ∃ t, Ended F (vrun hcF P F hk t).ph := by
  classical
  have hM := hcF.hM; have hd := hcF.hd
  by_contra hS'
  push Not at hS'
  have hS : ∀ t, ¬ Ended F (vrun hcF P F hk t).ph := hS'
  obtain ⟨t₀, hph, hfirst⟩ := ph_const hcF P F hk hF hF1 hS
  obtain ⟨t₁', hdec'⟩ := dec_const hcF P F hk
  set t₁ := max t₀ t₁' with ht₁
  have h01 : t₀ ≤ t₁ := le_max_left _ _
  have hdec : ∀ t, t₁ ≤ t → (vrun hcF P F hk t).dec = (vrun hcF P F hk t₁).dec := fun t ht =>
    (hdec' t (le_trans (le_max_right _ _) ht)).trans (hdec' t₁ (le_max_right _ _)).symm
  set ph₀ := (vrun hcF P F hk t₀).ph with hph₀
  have hb₀ : ph₀.a + 1 < M ∧ ph₀.c + 1 < M :=
    bounds_of F _ (inv_vrun hcF P F hk hF hF1 t₀).shape (hS t₀) hF
  have hjo : ph₀.jo < M := by have := jo_lt hM hd ph₀ hb₀; omega
  have hjc : ph₀.jc < M := by have := jc_lt hM hd ph₀ hb₀; omega
  have hg₁ : GameInv hcF ph₀ (vrun hcF P F hk t₁).dec (vrun hcF P F hk t₁).cfg := by
    have := (inv_vrun hcF P F hk hF hF1 t₁).game (hS t₁)
    rwa [hph t₁ h01] at this
  obtain ⟨m, hm, -, hpost⟩ := prefix_exists hcF ph₀ _ _ hg₁ hjo
  have hcW : (cW ph₀ m : Cfg M d).Ok := cW_ok hM hd ph₀ m hjc hjo hm
  set hubF := hubOf (dinf hcF P F hk) with hhubF
  set NW := net (ring (cW ph₀ m) hubF hcW) with hNW
  set NF := vnet hcF (dinf hcF P F hk) with hNF
  have hNF' : NF = net (ring (cF M d) hubF hcF) := rfl
  -- the schedule on the witness
  let σW : ℕ → Fin k × Bool := fun t =>
    if t < t₁ then σF hcF P F hk t else (⟨t % k, Nat.mod_lt _ hk⟩, true)
  have hσW1 : ∀ t, (σW t).1 = ⟨t % k, Nat.mod_lt _ hk⟩ := by
    intro t; simp only [σW]; split_ifs <;> rfl
  have hfair : Fair σW := by
    intro i t
    refine ⟨k * (t + t₁) + i.val, ?_, ?_⟩
    · have : t ≤ k * (t + t₁) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hk)
      omega
    · have h1 : ¬ (k * (t + t₁) + i.val < t₁) := by
        have : t₁ ≤ k * (t + t₁) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hk)
        omega
      simp only [σW, if_neg h1]
      congr 1; apply Fin.ext
      simp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  -- the facts on the links, at every time
  have hpos : ∀ t i, KO ph₀ ((vrun hcF P F hk t).cfg.pos i) := fun t i =>
    pos_KO₀ hcF P F hk hF hF1 hS t₀ t₁ h01 hph hfirst hdec m hm hpost t i
  have hlink := link_facts hcF P F hk hF hF1 hS t₀ t₁ h01 hph hfirst hdec m hm hpost
  have hvalid : ∀ t (i : Fin k) (p : Fin d), (vrun hcF P F hk t).cfg.status i = .transit p →
      p.val < (nb (cF M d) hubF ((vrun hcF P F hk t).cfg.pos i)).length := by
    intro t i p hp
    have := ((inv_vrun hcF P F hk hF hF1 t).game (hS t)).tr i p hp
    rw [nb_length_hub _ _ hubF] at this; exact this.1
  -- the witness link of an agent in transit: `bh` exactly when the agent is blocked (last phase)
  have hwl : ∀ t (i : Fin k) (p : Fin d), (vrun hcF P F hk t).cfg.status i = .transit p →
      (NW.nbr ((vrun hcF P F hk t).cfg.pos i) p = .bh ↔
        (Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec (vrun hcF P F hk t).cfg i ∧
          t₀ ≤ t)) ∧
      (NW.nbr ((vrun hcF P F hk t).cfg.pos i) p ≠ .bh →
        NW.nbr ((vrun hcF P F hk t).cfg.pos i) p = NF.nbr ((vrun hcF P F hk t).cfg.pos i) p ∧
        NW.rev ((vrun hcF P F hk t).cfg.pos i) p = NF.rev ((vrun hcF P F hk t).cfg.pos i) p ∧
        KO ph₀ (NF.nbr ((vrun hcF P F hk t).cfg.pos i) p)) := by
    intro t i p hp
    have hx := hpos t i
    have hn : NW.nbr ((vrun hcF P F hk t).cfg.pos i) p =
        repl ph₀ m ((vrun hcF P F hk t).cfg.pos i) (NF.nbr ((vrun hcF P F hk t).cfg.pos i) p) :=
      wit_nbr hM hd ph₀ hb₀ m hm hcW hcF hubF hx p (hvalid t i p hp)
    obtain ⟨h1, h2⟩ := hlink t i p hp
    have h1' : (Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec (vrun hcF P F hk t).cfg i ∧
        t₀ ≤ t) → repl ph₀ m ((vrun hcF P F hk t).cfg.pos i)
          (NF.nbr ((vrun hcF P F hk t).cfg.pos i) p) = .bh := h1
    have h2' : ¬ (Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec (vrun hcF P F hk t).cfg i ∧
        t₀ ≤ t) → KO ph₀ (NF.nbr ((vrun hcF P F hk t).cfg.pos i) p) := h2
    refine ⟨⟨fun hbh => ?_, fun hbl => ?_⟩, fun hne => ?_⟩
    · by_contra hnb
      have hz := h2' hnb
      rw [hn, repl_of_KO hM hd ph₀ hb₀ m hz] at hbh
      exact (KO_ne hM hd ph₀ hb₀ hz).1 hbh
    · rw [hn]; exact h1' hbl
    · have hnb : ¬ (Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec
          (vrun hcF P F hk t).cfg i ∧ t₀ ≤ t) := fun hbl => hne (by rw [hn]; exact h1' hbl)
      have hz := h2' hnb
      refine ⟨by rw [hn, repl_of_KO hM hd ph₀ hb₀ m hz], ?_, hz⟩
      exact wit_rev hM hd ph₀ hb₀ m hm hcW hcF hubF hx p (hvalid t i p hp) hz
  -- the simulation
  have hsim : ∀ t, SlowSimRel NW .bh id id (run NW .bh .home P σW t) (vrun hcF P F hk t).cfg := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, rfl, rfl, rfl, fun j => Or.inl rfl⟩
      funext j; rfl
    | succ t ih =>
      set c₁ := run NW .bh .home P σW t with hc₁
      set c₂ := (vrun hcF P F hk t).cfg with hc₂
      obtain ⟨hpe, hent, hsta, hbd, hst⟩ := ih
      have hpe' : ∀ j, c₁.pos j = c₂.pos j := fun j => (congrFun hpe j).symm
      set i : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩ with hi
      have hσF : σF hcF P F hk t = (i, decide (¬ Blocked F (vrun hcF P F hk t).ph
          (vrun hcF P F hk t).dec (vrun hcF P F hk t).cfg i)) := rfl
      have hσW : σW t = if t < t₁ then σF hcF P F hk t else (i, true) := rfl
      -- the play's next configuration
      have hnext : (vrun hcF P F hk (t + 1)).cfg = step NF .bh P c₂ (σF hcF P F hk t) := by
        rw [← agree hcF P F hk hF hF1 (t + 1), hc₂, ← agree hcF P F hk hF hF1 t]; rfl
      -- the step relation
      have hstep := slowSimRel_step NW NF .bh .bh P id id c₁ c₂ (σW t) ⟨hpe, hent, hsta, hbd, hst⟩
      have hact : (σW t).2 = true → c₁.status (σW t).1 = .here →
          (∀ y, id y = c₁.pos (σW t).1 → y = id (c₁.pos (σW t).1)) ∧
          id (id (c₁.pos (σW t).1)) = c₁.pos (σW t).1 ∧
          NF.degree (id (c₁.pos (σW t).1)) = NW.degree (c₁.pos (σW t).1) := by
        intro _ _
        refine ⟨fun y h => h, rfl, ?_⟩
        rw [hσW1, ← hi, hpe' i]
        exact (wit_degree hM hd ph₀ hb₀ m hm hcW hcF hubF (hpos t i)).symm
      have harr : ∀ p, (σW t).2 = true → c₁.status (σW t).1 = .transit p →
          NW.nbr (c₁.pos (σW t).1) p ≠ .bh →
          NF.nbr (id (c₁.pos (σW t).1)) p = id (NW.nbr (c₁.pos (σW t).1) p) ∧
          NF.rev (id (c₁.pos (σW t).1)) p = NW.rev (c₁.pos (σW t).1) p ∧
          NF.nbr (id (c₁.pos (σW t).1)) p ≠ .bh := by
        intro p _ hp hne
        rw [hσW1, ← hi] at hp hne ⊢
        rw [hpe' i] at hne ⊢
        have hp2 : c₂.status i = .transit p := by
          rcases hst i with h | ⟨h, -⟩
          · rw [h]; exact hp
          · rw [hp] at h; cases h
        obtain ⟨-, h3⟩ := hwl t i p hp2
        obtain ⟨e1, e2, hz⟩ := h3 hne
        exact ⟨e1.symm, e2.symm, (KO_ne hM hd ph₀ hb₀ hz).1⟩
      have hR := hstep hact harr
      -- the events agree on the play
      have hE : step NF .bh P c₂ (slowEvent NW .bh c₁ (σW t)) =
          step NF .bh P c₂ (σF hcF P F hk t) := by
        have hfst : (slowEvent NW .bh c₁ (σW t)).1 = i := by
          unfold slowEvent; split_ifs <;> exact hσW1 t
        have hev1 : slowEvent NW .bh c₁ (σW t) = (i, (slowEvent NW .bh c₁ (σW t)).2) :=
          Prod.ext hfst rfl
        by_cases hdead : c₂.status i = .dead
        · rw [hev1, hσF]; exact step_dead_any P NF .bh c₂ i hdead _ _
        · -- the condition of the delay is the blocking (of the last phase)
          have hcond : ((∃ p, c₁.status i = .transit p ∧ NW.nbr (c₁.pos i) p = .bh) ∨
              c₁.status i = .dead) ↔
              (Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec c₂ i ∧ t₀ ≤ t) := by
            constructor
            · rintro (⟨p, hp1, hpb⟩ | hd1)
              · have hp2 : c₂.status i = .transit p := by
                  rcases hst i with h | ⟨h, -⟩
                  · rw [h]; exact hp1
                  · rw [hp1] at h; cases h
                rw [hpe' i] at hpb
                exact ((hwl t i p hp2).1).mp hpb
              · rcases hst i with h | ⟨-, p, hp2, hpb⟩
                · rw [h] at hdead; exact absurd hd1 hdead
                · rw [hpe' i] at hpb
                  exact ((hwl t i p hp2).1).mp hpb
            · intro hbl
              have htr : ∃ p, c₂.status i = .transit p := by
                rcases hbl.1.2 with ⟨p, hp, -⟩ | ⟨p, hp, -⟩ <;> exact ⟨p, hp⟩
              obtain ⟨p, hp2⟩ := htr
              have hpb := ((hwl t i p hp2).1).mpr hbl
              rcases hst i with h | ⟨h, -⟩
              · left; exact ⟨p, by rw [← h]; exact hp2, by rw [hpe' i]; exact hpb⟩
              · right; exact h
          rw [hσF]
          unfold slowEvent
          rw [hσW1, ← hi]
          have hdF : ∀ hbl : Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec c₂ i,
              decide (¬ Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec
                (vrun hcF P F hk t).cfg i) = false := fun hbl => by simpa using hbl
          have hdT : ¬ Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec c₂ i →
              decide (¬ Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec
                (vrun hcF P F hk t).cfg i) = true := fun hnb => by simpa using hnb
          by_cases ht1 : t < t₁
          · have hW : σW t = σF hcF P F hk t := by simp only [hσW, if_pos ht1]
            split_ifs with hc
            · rw [hdF (hcond.mp hc).1]
            · rw [hW, hσF]
          · have hW : σW t = (i, true) := by simp only [hσW, if_neg ht1]
            split_ifs with hc
            · rw [hdF (hcond.mp hc).1]
            · rw [hW, hdT (fun hbl => hc (hcond.mpr ⟨hbl, by omega⟩))]
      show SlowSimRel NW .bh id id (step NW .bh P c₁ (σW t)) (vrun hcF P F hk (t + 1)).cfg
      rw [hnext, ← hE]; exact hR
  -- the witness, with the black hole at `bh`, is solved at some time
  have hbh : (Nd.bh : Nd M d) ≠ .home := by simp
  obtain ⟨-, hsolW⟩ := hsolve _ hcW .bh hbh
  obtain ⟨T, hT⟩ := hsolW σW hfair
  have hoh : openHub ph₀ ≠ (Nd.home : Nd M d) := by
    unfold openHub; rw [nd_eq _ hjo (by omega)]; simp
  have hohb : (Nd.bh : Nd M d) ≠ openHub ph₀ := by
    unfold openHub; rw [nd_eq _ hjo (by omega)]; simp
  -- with the black hole at the open hub instead, the same outputs are wrong
  obtain ⟨σ', hσ', hno⟩ := transfer_by NW NW .bh .home (openHub ph₀) .home P (CoversSafe NW)
    (CoversSafe NW) id id rfl σW T (fun t _ _ _ => ⟨fun y h => h, rfl, rfl⟩) (by
      intro t _ p _ hp hne
      obtain ⟨hpe, -, -, -, hst⟩ := hsim t
      have hpe' : ∀ j, (run NW .bh .home P σW t).pos j = (vrun hcF P F hk t).cfg.pos j :=
        fun j => (congrFun hpe j).symm
      rw [hσW1] at hp hne ⊢
      rw [hpe'] at hne ⊢
      have hp2 : (vrun hcF P F hk t).cfg.status ⟨t % k, Nat.mod_lt _ hk⟩ = .transit p := by
        rcases hst ⟨t % k, Nat.mod_lt _ hk⟩ with h | ⟨h, -⟩
        · rw [h]; exact hp
        · rw [hp] at h; cases h
      obtain ⟨-, h3⟩ := hwl t _ p hp2
      obtain ⟨e1, -, hz⟩ := h3 hne
      refine ⟨rfl, rfl, ?_⟩
      show NW.nbr ((vrun hcF P F hk t).cfg.pos ⟨t % k, Nat.mod_lt _ hk⟩) p ≠ openHub ph₀
      rw [e1]; exact (KO_ne hM hd ph₀ hb₀ hz).2.2.1) hT (by
      obtain ⟨⟨i, hi⟩, hall⟩ := hT
      obtain ⟨out, hdn, hcov⟩ := hall i hi
      refine ⟨i, out, hdn, fun h => ?_⟩
      exact hohb (coversSafe_decodes NW _ _ _ _ hcov h))
  obtain ⟨-, hs'⟩ := hsolve _ hcW (openHub ph₀) hoh
  obtain ⟨T', hT'⟩ := hs' σ' hσ'
  exact hno T' hT'

end Main

end MobilityMatters.Papers.Dobrev2006TimeLower
