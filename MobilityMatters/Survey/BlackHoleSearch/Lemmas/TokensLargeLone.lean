module

public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.TokensLargeMap

@[expose] public section

/-!
# Black hole search, `tokens`, large graphs: the rounds of the lone explorer

A lemma file of the family (hub task 6155): it proves no generated row. The shallow round and the deep round of an agent that is alone in its layer of digits.

The protocol is **not** the one of [Balamohan2016Tokens] Thm 4 (p. 179), whose agents know `m`; it is
our own, with `d + 2` agents (a secretary at the home node and `d + 1` workers). Nothing here says that
`d + 1` agents are insufficient.

| source | Lean name | status |
|---|---|---|
| (own) shallow round | `shWalk_reaches` | PROVED |
| (own) shallow round, scan | `shScan_reaches` | PROVED |
| (own) deep round, labels | `dpLabel_reaches` | PROVED |
| (own) deep round, search | `dpDFS_reaches` | PROVED |
| (own) deep round, last walk | `dpWalk_reaches` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

section DetHoare
open Classical

/-! ### Phase 2 round proofs (`loneProto_spec`) -/

/-- Label-board invariant during a Phase 2 round: every nonzero label is in `1..nextLab`,
distinct nodes have distinct nonzero labels, and `nextLab ≤ bnd`. -/
structure LabInv {V : Type*} (bd : V → ℕ) (nextLab bnd : ℕ) : Prop where
  le_next : ∀ x, bd x ≤ nextLab
  next_le : nextLab ≤ bnd
  inj : ∀ x y, bd x ≠ 0 → bd x = bd y → x = y

lemma labInv_boardOk {V : Type*} [Fintype V] {bd : V → ℕ} {nextLab bnd : ℕ}
    (h : LabInv bd nextLab bnd) : BoardOk bd bnd := by
  refine ⟨fun x => (h.le_next x).trans h.next_le, ?_⟩
  have hle : (Finset.univ.filter (fun x : V => bd x ≠ 0)).card ≤
      (Finset.Icc 1 nextLab).card := by
    refine Finset.card_le_card_of_injOn bd ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx, h.le_next x⟩)
    · intro x hx y _ hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact h.inj x y hx hxy
  simpa using hle.trans (by simp [h.next_le])

lemma labInv_zero {V : Type*} (bnd : ℕ) : LabInv (fun _ : V => 0) 0 bnd where
  le_next _ := le_rfl
  next_le := Nat.zero_le _
  inj _ _ h := absurd rfl h

lemma labInv_add {V : Type*} {bd : V → ℕ} {nextLab bnd : ℕ}
    (h : LabInv bd nextLab bnd) {x : V} (hx0 : bd x = 0) (hle : nextLab + 1 ≤ bnd) :
    LabInv (Function.update bd x (nextLab + 1)) (nextLab + 1) bnd where
  le_next y := by
    by_cases hy : y = x
    · subst hy; simp
    · rw [Function.update_of_ne hy]; exact (h.le_next y).trans (Nat.le_succ _)
  next_le := hle
  inj y z hy hyz := by
    by_cases hyx : y = x <;> by_cases hzx : z = x
    · rw [hyx, hzx]
    · subst hyx
      rw [Function.update_self, Function.update_of_ne hzx] at hyz
      have := h.le_next z; omega
    · subst hzx
      rw [Function.update_of_ne hyx, Function.update_self] at hyz
      have := h.le_next y; omega
    · rw [Function.update_of_ne hyx] at hy hyz
      rw [Function.update_of_ne hzx] at hyz
      exact h.inj y z hy hyz

/-- `cleanup M remTour` clears every visited node on `remTour` and returns to `roundStart M` at `h`. -/
lemma cleanup_reaches {V : Type*} [Fintype V] {n B D : ℕ}
    {G : PortGraph V D} {h b : V} {M : GMap D} {emb : ℕ → V}
    (hc : MapCorrect G h b M emb) :
    ∀ remTour cur (c₀ : Config V (LoneState D) ℕ D 1),
      c₀.pos 0 = emb cur → c₀.status 0 = .here →
      c₀.state 0 = .cleanup M remTour →
      TourValidTo G M emb cur 0 remTour →
      BoardOk c₀.board (2 * B) →
      DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
        c.pos 0 = h ∧ c.status 0 = .here ∧ c.state 0 = .roundStart M ∧
        mv = remTour.length ∧
        (∀ x, c.board x ≠ 0 → c₀.board x ≠ 0 ∧ x ≠ emb cur ∧ ∀ p u, (p, u) ∈ remTour → x ≠ emb u)) := by
  intro remTour
  induction remTour with
  | nil =>
    intro cur c₀ hpos hst hstate hval hbok
    simp only [TourValidTo] at hval; subst hval
    have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
        (.roundStart M, 0, .wait) := by simp [loneProto, loneAct, hstate]
    refine detReaches_weaken (detReaches_wait hst hact hbok (boardOk_update_zero hbok _)) ?_
    rintro c mv ⟨hp, hs, -, hst', hbd, rfl⟩
    refine ⟨by rw [hp, hpos, hc.emb_zero], hs, hst', rfl, fun x hx => ?_⟩
    rw [hbd, hpos] at hx
    by_cases hxe : x = emb 0
    · subst hxe; simp at hx
    · rw [Function.update_of_ne hxe] at hx
      exact ⟨hx, hxe, fun _ _ hm => by simp at hm⟩
  | cons step0 rest ih =>
    rcases step0 with ⟨p, v⟩
    intro cur c₀ hpos hst hstate hval hbok
    obtain ⟨hcur, hv, hp, hnbr, hval_rest⟩ := hval
    have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
        (.cleanup M rest, 0, .go p) := by simp [loneProto, loneAct, hstate]
    have hgo := detReaches_go (b := b) hst (by rw [hpos]; exact hp) hact hbok (boardOk_update_zero hbok _)
    refine detReaches_trans hgo ?_
    rintro c₁ mv₁ ⟨rfl, hbd1, hcase⟩
    rcases hcase with ⟨hnb, -⟩ | ⟨-, hp1, hs1, -, hst1⟩
    · rw [hpos] at hnb; exact absurd (hnbr.symm.trans hnb) (hc.emb_ne_b v hv)
    · rw [hpos] at hp1 hbd1
      change c₁.pos 0 = G.nbr (emb cur) p at hp1
      rw [hnbr] at hp1
      refine detReaches_weaken (ih v c₁ hp1 hs1 hst1 hval_rest (by rw [hbd1]; exact boardOk_update_zero hbok _)) ?_
      rintro c₂ mv₂ ⟨hp2, hs2, hst2, rfl, hbd2⟩
      refine ⟨hp2, hs2, hst2, by simp; omega, fun x hx => ?_⟩
      obtain ⟨hx1, hxv, hxrest⟩ := hbd2 x hx
      rw [hbd1] at hx1
      by_cases hxcur : x = emb cur
      · subst hxcur; simp at hx1
      · rw [Function.update_of_ne hxcur] at hx1
        refine ⟨hx1, hxcur, fun p' u' hm => ?_⟩
        rcases List.mem_cons.mp hm with heq | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hxv
        · exact hxrest p' u' hm

/-- `shWalk` crosses all ports in `portsHere` and `batchLeft` while walking `remTour`,
returning either `.dead` or `shScan` at `h`. -/
lemma shWalk_reaches {V : Type*} [Fintype V] {n B D : ℕ}
    {G : PortGraph V D} {h b : V} {M : GMap D} {emb : ℕ → V}
    (hc : MapCorrect G h b M emb) :
    ∀ remTour portsHere curU batchLeft nextLab dg tgt (c₀ : Config V (LoneState D) ℕ D 1),
      c₀.pos 0 = emb curU → c₀.status 0 = .here →
      c₀.state 0 = .shWalk M remTour curU batchLeft portsHere nextLab dg tgt →
      TourValidTo G M emb curU 0 remTour →
      curU < M.sz →
      LabInv c₀.board nextLab (2 * B) →
      nextLab + portsHere.length + batchLeft.length ≤ B →
      (∀ r ∈ portsHere, r.val < G.degree (emb curU)) →
      (∀ e ∈ batchLeft, e.1 < M.sz ∧ e.2.val < G.degree (emb e.1) ∧ ∃ p, (p, e.1) ∈ remTour) →
      (∀ cd ∈ dg, cd.1 ≠ 0 ∧ ∃ x, c₀.board x = cd.1 ∧ cd.2 = G.degree x) →
      (∀ x, c₀.board x ≠ 0 → dg.lookup (c₀.board x) = some (G.degree x)) →
      (∀ t ∈ tgt, t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
        G.nbr (emb t.1.1) t.1.2 ≠ b ∧
        t.2.1 ≠ 0 ∧ c₀.board (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧
        G.rev (emb t.1.1) t.1.2 = t.2.2) →
      (∀ x, c₀.board x ≠ 0 → ∃ t ∈ tgt, G.nbr (emb t.1.1) t.1.2 = x) →
      DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
        (c.status 0 = .dead ∧ mv ≤ remTour.length + 2 * (portsHere.length + batchLeft.length)) ∨
        (∃ nextLab' dg' tgt',
          c.pos 0 = h ∧ c.status 0 = .here ∧
          c.state 0 = .shScan M M.tour 0 dg' tgt' [] ∧
          mv = remTour.length + 2 * (portsHere.length + batchLeft.length) ∧
          LabInv c.board nextLab' (2 * B) ∧ nextLab' ≤ B ∧
          (∀ x, c.board x ≠ 0 → dg'.lookup (c.board x) = some (G.degree x)) ∧
          (∀ t ∈ tgt', t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
            G.nbr (emb t.1.1) t.1.2 ≠ b ∧
            t.2.1 ≠ 0 ∧ c.board (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧
            G.rev (emb t.1.1) t.1.2 = t.2.2) ∧
          (∀ x, c.board x ≠ 0 → ∃ t ∈ tgt', G.nbr (emb t.1.1) t.1.2 = x) ∧
          (∀ e ∈ tgt.map Prod.fst, e ∈ tgt'.map Prod.fst) ∧
          (∀ r ∈ portsHere, (curU, r) ∈ tgt'.map Prod.fst) ∧
          (∀ e ∈ batchLeft, e ∈ tgt'.map Prod.fst))) := by
  have hlen_split_gen : ∀ (l : List (ℕ × Fin D)) (u' : ℕ),
      (l.filter (fun e => decide (e.1 = u'))).length +
      (l.filter (fun e => !decide (e.1 = u'))).length = l.length := by
    intro l u'
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.filter_cons]
      by_cases he : e.1 = u' <;> simp [he] <;> omega
  intro remTour
  induction remTour with
  | nil =>
    intro portsHere
    induction portsHere with
    | nil =>
      intro curU batchLeft nextLab dg tgt c₀ hpos hst hstate hval hcur hlab hbud hph hbl hdg hdgl htgt hsup
      simp only [TourValidTo] at hval; subst hval
      have hbl_nil : batchLeft = [] := by
        cases batchLeft with
        | nil => rfl
        | cons e _ => obtain ⟨-, -, p, hp⟩ := hbl e (List.mem_cons_self ..); simp at hp
      subst hbl_nil
      have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
          (.shScan M M.tour 0 dg tgt [], c₀.board (c₀.pos 0), .wait) := by
        simp [loneProto, loneAct, hstate, viewOf]
      have hupd : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
        Function.update_eq_self _ _
      refine detReaches_weaken (detReaches_wait hst hact (labInv_boardOk hlab)
        (by rw [hupd]; exact labInv_boardOk hlab)) ?_
      rintro c mv ⟨hp, hs, -, hst', hbd, rfl⟩
      rw [hupd] at hbd
      right
      refine ⟨nextLab, dg, tgt, by rw [hp, hpos, hc.emb_zero], hs, hst', by simp,
        by rw [hbd]; exact hlab, by omega, by rw [hbd]; exact hdgl, by rw [hbd]; exact htgt,
        by rw [hbd]; exact hsup, fun _ h => h, by simp, by simp⟩
    | cons r rs ihr =>
      intro curU batchLeft nextLab dg tgt c₀ hpos hst hstate hval hcur hlab hbud hph hbl hdg hdgl htgt hsup
      have hr : r.val < G.degree (emb curU) := hph r (List.mem_cons_self ..)
      have hact1 : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
          (.shAtTarget M [] curU batchLeft r rs nextLab dg tgt, c₀.board (c₀.pos 0), .go r) := by
        simp [loneProto, loneAct, hstate, viewOf, net, hpos, hr]
      have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
        Function.update_eq_self _ _
      have hgo1 := detReaches_go (b := b) hst (by rw [hpos]; exact hr) hact1 (labInv_boardOk hlab)
        (by rw [hupd0]; exact labInv_boardOk hlab)
      refine detReaches_trans hgo1 ?_
      rintro c₁ mv₁ ⟨rfl, hbd1, hcase1⟩
      rw [hupd0] at hbd1
      rcases hcase1 with ⟨-, hdead⟩ | ⟨hnb, hp1, hs1, hent1, hst1⟩
      · refine detReaches_refl (by rw [hbd1]; exact labInv_boardOk hlab) ?_
        left; exact ⟨hdead, by simp; omega⟩
      · rw [hpos] at hp1 hent1 hnb
        set y := G.nbr (emb curU) r
        set q := G.rev (emb curU) r
        change c₁.pos 0 = y at hp1
        change c₁.entry 0 = some q at hent1
        have hq : q.val < G.degree y := G.rev_valid (emb curU) r hr
        have hnbr_q : G.nbr y q = emb curU := G.rev_spec (emb curU) r hr
        by_cases hbd_y : c₁.board y = 0
        · -- Unlabelled target: write nextLab + 1 and return on q
          have hact2 : (loneProto n B D).act (c₁.state 0) (viewOf (net G) c₁ 0) =
              (.shWalk M [] curU batchLeft rs (nextLab + 1) ((nextLab + 1, G.degree y) :: dg)
                (((curU, r), (nextLab + 1, q)) :: tgt), nextLab + 1, .go q) := by
            simp [loneProto, loneAct, hst1, viewOf, hp1, hent1, hbd_y, net]
          have hlab' : LabInv (Function.update c₁.board y (nextLab + 1)) (nextLab + 1) (2 * B) :=
            labInv_add (by rw [hbd1]; exact hlab) hbd_y (by simp at hbud; omega)
          have hgo2 := detReaches_go (b := b) hs1 (by rw [hp1]; exact hq) hact2
            (by rw [hbd1]; exact labInv_boardOk hlab) (by rw [hp1]; exact labInv_boardOk hlab')
          refine detReaches_trans hgo2 ?_
          rintro c₂ mv₂ ⟨rfl, hbd2, hcase2⟩
          rw [hp1] at hbd2
          rcases hcase2 with ⟨hnb2, -⟩ | ⟨-, hp2, hs2, -, hst2⟩
          · rw [hp1] at hnb2; exact absurd (hnbr_q.symm.trans hnb2) (hc.emb_ne_b curU hcur)
          · rw [hp1] at hp2; change c₂.pos 0 = G.nbr y q at hp2; rw [hnbr_q] at hp2
            have hdg' : ∀ cd ∈ (nextLab + 1, G.degree y) :: dg,
                cd.1 ≠ 0 ∧ ∃ x, c₂.board x = cd.1 ∧ cd.2 = G.degree x := by
              intro cd hcd
              rcases List.mem_cons.mp hcd with rfl | hcd
              · exact ⟨by omega, y, by rw [hbd2, Function.update_self], rfl⟩
              · obtain ⟨hne, x, hbx, hdx⟩ := hdg cd hcd
                have hxy : x ≠ y := by intro he; subst he; rw [hbd1] at hbd_y; omega
                exact ⟨hne, x, by rw [hbd2, Function.update_of_ne hxy, hbd1]; exact hbx, hdx⟩
            have hdgl' : ∀ x, c₂.board x ≠ 0 →
                ((nextLab + 1, G.degree y) :: dg).lookup (c₂.board x) = some (G.degree x) := by
              intro x hx
              rw [hbd2] at hx ⊢
              by_cases hxy : x = y
              · subst hxy; simp [Function.update_self, List.lookup]
              · rw [Function.update_of_ne hxy, hbd1] at hx ⊢
                have hlt : c₀.board x ≤ nextLab := hlab.le_next x
                have hne : (c₀.board x == nextLab + 1) = false := by
                  simp only [beq_eq_false_iff_ne]; omega
                simp only [List.lookup, hne]
                exact hdgl x hx
            have htgt' : ∀ t ∈ ((curU, r), (nextLab + 1, q)) :: tgt,
                t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
                G.nbr (emb t.1.1) t.1.2 ≠ b ∧
                t.2.1 ≠ 0 ∧ c₂.board (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧
                G.rev (emb t.1.1) t.1.2 = t.2.2 := by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact ⟨hcur, hr, hnb, Nat.succ_ne_zero _, by rw [hbd2, Function.update_self], rfl⟩
              · obtain ⟨h1, h2, h2b, h3, h4, h5⟩ := htgt t ht
                have hxy : G.nbr (emb t.1.1) t.1.2 ≠ y := by
                  intro he; rw [he] at h4; rw [hbd1] at hbd_y; omega
                exact ⟨h1, h2, h2b, h3, by rw [hbd2, Function.update_of_ne hxy, hbd1]; exact h4, h5⟩
            have hsup' : ∀ x, c₂.board x ≠ 0 →
                ∃ t ∈ ((curU, r), (nextLab + 1, q)) :: tgt, G.nbr (emb t.1.1) t.1.2 = x := by
              intro x hx
              rw [hbd2] at hx
              by_cases hxy : x = y
              · subst hxy; exact ⟨((curU, r), (nextLab + 1, q)), List.mem_cons_self .., rfl⟩
              · rw [Function.update_of_ne hxy, hbd1] at hx
                obtain ⟨t, ht, htx⟩ := hsup x hx
                exact ⟨t, List.mem_cons_of_mem _ ht, htx⟩
            refine detReaches_weaken (ihr curU batchLeft (nextLab + 1) _ _ c₂ hp2 hs2 hst2 hval hcur
              (by rw [hbd2]; exact hlab') (by simp at hbud ⊢; omega)
              (fun r' hr' => hph r' (List.mem_cons_of_mem _ hr')) hbl hdg' hdgl' htgt' hsup') ?_
            rintro c₃ mv₃ (⟨hd, hmv⟩ | ⟨nl', dg', tgt', hp3, hs3, hst3, hmv, hlab3, hnl3, hdgl3, htgt3, hsup3, hsub1, hsub2, hsub3⟩)
            · left; exact ⟨hd, by simp at hmv ⊢; omega⟩
            · right
              refine ⟨nl', dg', tgt', hp3, hs3, hst3, by simp at hmv ⊢; omega, hlab3, hnl3, hdgl3, htgt3, hsup3,
                fun e he => hsub1 e (List.mem_cons_of_mem _ he),
                fun r' hr' => by
                  rcases List.mem_cons.mp hr' with rfl | hr'
                  · exact hsub1 (curU, r') (List.mem_cons_self ..)
                  · exact hsub2 r' hr',
                hsub3⟩
        · -- Already labelled target: keep label and return on q
          have hact2 : (loneProto n B D).act (c₁.state 0) (viewOf (net G) c₁ 0) =
              (.shWalk M [] curU batchLeft rs nextLab dg (((curU, r), (c₁.board y, q)) :: tgt),
                c₁.board y, .go q) := by
            simp [loneProto, loneAct, hst1, viewOf, hp1, hent1, hbd_y]
          have hupd1 : Function.update c₁.board (c₁.pos 0) (c₁.board y) = c₁.board := by
            rw [hp1]; exact Function.update_eq_self _ _
          have hgo2 := detReaches_go (b := b) hs1 (by rw [hp1]; exact hq) hact2
            (by rw [hbd1]; exact labInv_boardOk hlab) (by rw [hupd1, hbd1]; exact labInv_boardOk hlab)
          refine detReaches_trans hgo2 ?_
          rintro c₂ mv₂ ⟨rfl, hbd2, hcase2⟩
          rw [hupd1, hbd1] at hbd2
          rcases hcase2 with ⟨hnb2, -⟩ | ⟨-, hp2, hs2, -, hst2⟩
          · rw [hp1] at hnb2; exact absurd (hnbr_q.symm.trans hnb2) (hc.emb_ne_b curU hcur)
          · rw [hp1] at hp2; change c₂.pos 0 = G.nbr y q at hp2; rw [hnbr_q] at hp2
            have htgt' : ∀ t ∈ ((curU, r), (c₁.board y, q)) :: tgt,
                t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
                G.nbr (emb t.1.1) t.1.2 ≠ b ∧
                t.2.1 ≠ 0 ∧ c₂.board (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧
                G.rev (emb t.1.1) t.1.2 = t.2.2 := by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact ⟨hcur, hr, hnb, hbd_y, by rw [hbd2, hbd1], rfl⟩
              · obtain ⟨h1, h2, h2b, h3, h4, h5⟩ := htgt t ht
                exact ⟨h1, h2, h2b, h3, by rw [hbd2]; exact h4, h5⟩
            refine detReaches_weaken (ihr curU batchLeft nextLab dg _ c₂ hp2 hs2 hst2 hval hcur
              (by rw [hbd2]; exact hlab) (by simp at hbud ⊢; omega)
              (fun r' hr' => hph r' (List.mem_cons_of_mem _ hr')) hbl
              (by rw [hbd2]; exact hdg) (by rw [hbd2]; exact hdgl) htgt'
              (fun x hx => by
                rw [hbd2] at hx
                obtain ⟨t, ht, htx⟩ := hsup x hx
                exact ⟨t, List.mem_cons_of_mem _ ht, htx⟩)) ?_
            rintro c₃ mv₃ (⟨hd, hmv⟩ | ⟨nl', dg', tgt', hp3, hs3, hst3, hmv, hlab3, hnl3, hdgl3, htgt3, hsup3, hsub1, hsub2, hsub3⟩)
            · left; exact ⟨hd, by simp at hmv ⊢; omega⟩
            · right
              refine ⟨nl', dg', tgt', hp3, hs3, hst3, by simp at hmv ⊢; omega, hlab3, hnl3, hdgl3, htgt3, hsup3,
                fun e he => hsub1 e (List.mem_cons_of_mem _ he),
                fun r' hr' => by
                  rcases List.mem_cons.mp hr' with rfl | hr'
                  · exact hsub1 (curU, r') (List.mem_cons_self ..)
                  · exact hsub2 r' hr',
                hsub3⟩
  | cons step0 rest ih =>
    rcases step0 with ⟨p, u'⟩
    intro portsHere
    induction portsHere with
    | nil =>
      intro curU batchLeft nextLab dg tgt c₀ hpos hst hstate hval hcur hlab hbud hph hbl hdg hdgl htgt hsup
      obtain ⟨_, hu', hp, hnbr, hval_rest⟩ := hval
      let ports' := (batchLeft.filter (fun e => decide (e.1 = u'))).map Prod.snd
      let batch' := batchLeft.filter (fun e => !decide (e.1 = u'))
      have hlen_split : ports'.length + batch'.length = batchLeft.length := by
        simp only [ports', batch', List.length_map]
        exact hlen_split_gen batchLeft u'
      have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
          (.shWalk M rest u' batch' ports' nextLab dg tgt, c₀.board (c₀.pos 0), .go p) := by
        simp [loneProto, loneAct, hstate, viewOf, ports', batch']
      have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
        Function.update_eq_self _ _
      have hgo := detReaches_go (b := b) hst (by rw [hpos]; exact hp) hact (labInv_boardOk hlab)
        (by rw [hupd0]; exact labInv_boardOk hlab)
      refine detReaches_trans hgo ?_
      rintro c₁ mv₁ ⟨rfl, hbd1, hcase1⟩
      rw [hupd0] at hbd1
      rcases hcase1 with ⟨hnb, -⟩ | ⟨-, hp1, hs1, -, hst1⟩
      · rw [hpos] at hnb; exact absurd (hnbr.symm.trans hnb) (hc.emb_ne_b u' hu')
      · rw [hpos] at hp1; change c₁.pos 0 = G.nbr (emb curU) p at hp1; rw [hnbr] at hp1
        have hph' : ∀ r ∈ ports', r.val < G.degree (emb u') := by
          intro r hr
          simp only [ports', List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
          obtain ⟨e, ⟨he, rfl⟩, rfl⟩ := hr
          exact (hbl e he).2.1
        have hbl' : ∀ e ∈ batch', e.1 < M.sz ∧ e.2.val < G.degree (emb e.1) ∧ ∃ p', (p', e.1) ∈ rest := by
          intro e he
          simp only [batch', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
          obtain ⟨he_in, hne⟩ := he
          obtain ⟨h1, h2, p', hp'⟩ := hbl e he_in
          rcases List.mem_cons.mp hp' with heq | hp'
          · exact absurd (Prod.mk.inj heq).2 hne
          · exact ⟨h1, h2, p', hp'⟩
        refine detReaches_weaken (ih ports' u' batch' nextLab dg tgt c₁ hp1 hs1 hst1 hval_rest hu'
          (by rw [hbd1]; exact hlab) (by simp at hbud; omega) hph' hbl'
          (by rw [hbd1]; exact hdg) (by rw [hbd1]; exact hdgl) (by rw [hbd1]; exact htgt)
          (by rw [hbd1]; exact hsup)) ?_
        rintro c₂ mv₂ (⟨hd, hmv⟩ | ⟨nl', dg', tgt', hp2, hs2, hst2, hmv, hlab2, hnl2, hdgl2, htgt2, hsup2, hsub1, hsub2, hsub3⟩)
        · left; exact ⟨hd, by simp at hmv ⊢; omega⟩
        · right
          refine ⟨nl', dg', tgt', hp2, hs2, hst2, by simp at hmv ⊢; omega, hlab2, hnl2, hdgl2, htgt2, hsup2,
            hsub1, by simp, fun e he => ?_⟩
          rcases e with ⟨e1, e2⟩
          by_cases heu : e1 = u'
          · subst heu
            have hr : e2 ∈ ports' := by
              simp only [ports', List.mem_map, List.mem_filter, decide_eq_true_eq]
              exact ⟨(e1, e2), ⟨he, rfl⟩, rfl⟩
            exact hsub2 e2 hr
          · have hb : (e1, e2) ∈ batch' := by
              simp only [batch', List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
              exact ⟨he, heu⟩
            exact hsub3 (e1, e2) hb
    | cons r rs ihr =>
      intro curU batchLeft nextLab dg tgt c₀ hpos hst hstate hval hcur hlab hbud hph hbl hdg hdgl htgt hsup
      have hr : r.val < G.degree (emb curU) := hph r (List.mem_cons_self ..)
      have hact1 : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
          (.shAtTarget M ((p, u') :: rest) curU batchLeft r rs nextLab dg tgt, c₀.board (c₀.pos 0), .go r) := by
        simp [loneProto, loneAct, hstate, viewOf, net, hpos, hr]
      have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
        Function.update_eq_self _ _
      have hgo1 := detReaches_go (b := b) hst (by rw [hpos]; exact hr) hact1 (labInv_boardOk hlab)
        (by rw [hupd0]; exact labInv_boardOk hlab)
      refine detReaches_trans hgo1 ?_
      rintro c₁ mv₁ ⟨rfl, hbd1, hcase1⟩
      rw [hupd0] at hbd1
      rcases hcase1 with ⟨-, hdead⟩ | ⟨hnb, hp1, hs1, hent1, hst1⟩
      · refine detReaches_refl (by rw [hbd1]; exact labInv_boardOk hlab) ?_
        left; exact ⟨hdead, by simp; omega⟩
      · rw [hpos] at hp1 hent1 hnb
        set y := G.nbr (emb curU) r
        set q := G.rev (emb curU) r
        change c₁.pos 0 = y at hp1
        change c₁.entry 0 = some q at hent1
        have hq : q.val < G.degree y := G.rev_valid (emb curU) r hr
        have hnbr_q : G.nbr y q = emb curU := G.rev_spec (emb curU) r hr
        by_cases hbd_y : c₁.board y = 0
        · have hact2 : (loneProto n B D).act (c₁.state 0) (viewOf (net G) c₁ 0) =
              (.shWalk M ((p, u') :: rest) curU batchLeft rs (nextLab + 1)
                ((nextLab + 1, G.degree y) :: dg) (((curU, r), (nextLab + 1, q)) :: tgt),
                nextLab + 1, .go q) := by
            simp [loneProto, loneAct, hst1, viewOf, hp1, hent1, hbd_y, net]
          have hlab' : LabInv (Function.update c₁.board y (nextLab + 1)) (nextLab + 1) (2 * B) :=
            labInv_add (by rw [hbd1]; exact hlab) hbd_y (by simp at hbud; omega)
          have hgo2 := detReaches_go (b := b) hs1 (by rw [hp1]; exact hq) hact2
            (by rw [hbd1]; exact labInv_boardOk hlab) (by rw [hp1]; exact labInv_boardOk hlab')
          refine detReaches_trans hgo2 ?_
          rintro c₂ mv₂ ⟨rfl, hbd2, hcase2⟩
          rw [hp1] at hbd2
          rcases hcase2 with ⟨hnb2, -⟩ | ⟨-, hp2, hs2, -, hst2⟩
          · rw [hp1] at hnb2; exact absurd (hnbr_q.symm.trans hnb2) (hc.emb_ne_b curU hcur)
          · rw [hp1] at hp2; change c₂.pos 0 = G.nbr y q at hp2; rw [hnbr_q] at hp2
            have hdg' : ∀ cd ∈ (nextLab + 1, G.degree y) :: dg,
                cd.1 ≠ 0 ∧ ∃ x, c₂.board x = cd.1 ∧ cd.2 = G.degree x := by
              intro cd hcd
              rcases List.mem_cons.mp hcd with rfl | hcd
              · exact ⟨by omega, y, by rw [hbd2, Function.update_self], rfl⟩
              · obtain ⟨hne, x, hbx, hdx⟩ := hdg cd hcd
                have hxy : x ≠ y := by intro he; subst he; rw [hbd1] at hbd_y; omega
                exact ⟨hne, x, by rw [hbd2, Function.update_of_ne hxy, hbd1]; exact hbx, hdx⟩
            have hdgl' : ∀ x, c₂.board x ≠ 0 →
                ((nextLab + 1, G.degree y) :: dg).lookup (c₂.board x) = some (G.degree x) := by
              intro x hx
              rw [hbd2] at hx ⊢
              by_cases hxy : x = y
              · subst hxy; simp [Function.update_self, List.lookup]
              · rw [Function.update_of_ne hxy, hbd1] at hx ⊢
                have hlt : c₀.board x ≤ nextLab := hlab.le_next x
                have hne : (c₀.board x == nextLab + 1) = false := by
                  simp only [beq_eq_false_iff_ne]; omega
                simp only [List.lookup, hne]
                exact hdgl x hx
            have htgt' : ∀ t ∈ ((curU, r), (nextLab + 1, q)) :: tgt,
                t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
                G.nbr (emb t.1.1) t.1.2 ≠ b ∧
                t.2.1 ≠ 0 ∧ c₂.board (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧
                G.rev (emb t.1.1) t.1.2 = t.2.2 := by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact ⟨hcur, hr, hnb, Nat.succ_ne_zero _, by rw [hbd2, Function.update_self], rfl⟩
              · obtain ⟨h1, h2, h2b, h3, h4, h5⟩ := htgt t ht
                have hxy : G.nbr (emb t.1.1) t.1.2 ≠ y := by
                  intro he; rw [he] at h4; rw [hbd1] at hbd_y; omega
                exact ⟨h1, h2, h2b, h3, by rw [hbd2, Function.update_of_ne hxy, hbd1]; exact h4, h5⟩
            have hsup' : ∀ x, c₂.board x ≠ 0 →
                ∃ t ∈ ((curU, r), (nextLab + 1, q)) :: tgt, G.nbr (emb t.1.1) t.1.2 = x := by
              intro x hx
              rw [hbd2] at hx
              by_cases hxy : x = y
              · subst hxy; exact ⟨((curU, r), (nextLab + 1, q)), List.mem_cons_self .., rfl⟩
              · rw [Function.update_of_ne hxy, hbd1] at hx
                obtain ⟨t, ht, htx⟩ := hsup x hx
                exact ⟨t, List.mem_cons_of_mem _ ht, htx⟩
            refine detReaches_weaken (ihr curU batchLeft (nextLab + 1) _ _ c₂ hp2 hs2 hst2 hval hcur
              (by rw [hbd2]; exact hlab') (by simp at hbud ⊢; omega)
              (fun r' hr' => hph r' (List.mem_cons_of_mem _ hr')) hbl hdg' hdgl' htgt' hsup') ?_
            rintro c₃ mv₃ (⟨hd, hmv⟩ | ⟨nl', dg', tgt', hp3, hs3, hst3, hmv, hlab3, hnl3, hdgl3, htgt3, hsup3, hsub1, hsub2, hsub3⟩)
            · left; exact ⟨hd, by simp at hmv ⊢; omega⟩
            · right
              refine ⟨nl', dg', tgt', hp3, hs3, hst3, by simp at hmv ⊢; omega, hlab3, hnl3, hdgl3, htgt3, hsup3,
                fun e he => hsub1 e (List.mem_cons_of_mem _ he),
                fun r' hr' => by
                  rcases List.mem_cons.mp hr' with rfl | hr'
                  · exact hsub1 (curU, r') (List.mem_cons_self ..)
                  · exact hsub2 r' hr',
                hsub3⟩
        · have hact2 : (loneProto n B D).act (c₁.state 0) (viewOf (net G) c₁ 0) =
              (.shWalk M ((p, u') :: rest) curU batchLeft rs nextLab dg (((curU, r), (c₁.board y, q)) :: tgt),
                c₁.board y, .go q) := by
            simp [loneProto, loneAct, hst1, viewOf, hp1, hent1, hbd_y]
          have hupd1 : Function.update c₁.board (c₁.pos 0) (c₁.board y) = c₁.board := by
            rw [hp1]; exact Function.update_eq_self _ _
          have hgo2 := detReaches_go (b := b) hs1 (by rw [hp1]; exact hq) hact2
            (by rw [hbd1]; exact labInv_boardOk hlab) (by rw [hupd1, hbd1]; exact labInv_boardOk hlab)
          refine detReaches_trans hgo2 ?_
          rintro c₂ mv₂ ⟨rfl, hbd2, hcase2⟩
          rw [hupd1, hbd1] at hbd2
          rcases hcase2 with ⟨hnb2, -⟩ | ⟨-, hp2, hs2, -, hst2⟩
          · rw [hp1] at hnb2; exact absurd (hnbr_q.symm.trans hnb2) (hc.emb_ne_b curU hcur)
          · rw [hp1] at hp2; change c₂.pos 0 = G.nbr y q at hp2; rw [hnbr_q] at hp2
            have htgt' : ∀ t ∈ ((curU, r), (c₁.board y, q)) :: tgt,
                t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
                G.nbr (emb t.1.1) t.1.2 ≠ b ∧
                t.2.1 ≠ 0 ∧ c₂.board (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧
                G.rev (emb t.1.1) t.1.2 = t.2.2 := by
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · exact ⟨hcur, hr, hnb, hbd_y, by rw [hbd2, hbd1], rfl⟩
              · obtain ⟨h1, h2, h2b, h3, h4, h5⟩ := htgt t ht
                exact ⟨h1, h2, h2b, h3, by rw [hbd2]; exact h4, h5⟩
            refine detReaches_weaken (ihr curU batchLeft nextLab dg _ c₂ hp2 hs2 hst2 hval hcur
              (by rw [hbd2]; exact hlab) (by simp at hbud ⊢; omega)
              (fun r' hr' => hph r' (List.mem_cons_of_mem _ hr')) hbl
              (by rw [hbd2]; exact hdg) (by rw [hbd2]; exact hdgl) htgt'
              (fun x hx => by
                rw [hbd2] at hx
                obtain ⟨t, ht, htx⟩ := hsup x hx
                exact ⟨t, List.mem_cons_of_mem _ ht, htx⟩)) ?_
            rintro c₃ mv₃ (⟨hd, hmv⟩ | ⟨nl', dg', tgt', hp3, hs3, hst3, hmv, hlab3, hnl3, hdgl3, htgt3, hsup3, hsub1, hsub2, hsub3⟩)
            · left; exact ⟨hd, by simp at hmv ⊢; omega⟩
            · right
              refine ⟨nl', dg', tgt', hp3, hs3, hst3, by simp at hmv ⊢; omega, hlab3, hnl3, hdgl3, htgt3, hsup3,
                fun e he => hsub1 e (List.mem_cons_of_mem _ he),
                fun r' hr' => by
                  rcases List.mem_cons.mp hr' with rfl | hr'
                  · exact hsub1 (curU, r') (List.mem_cons_self ..)
                  · exact hsub2 r' hr',
                hsub3⟩

/-- `applyShallow` preserves `MapCorrect`, resolves every port in `tgt`, and adds every labelled
node outside `M` to `M'`. -/
lemma applyShallow_spec {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {bd : V → ℕ} {nextLab bnd : ℕ} (hlab : LabInv bd nextLab bnd)
    {dg : List (ℕ × ℕ)} (hdgl : ∀ x, bd x ≠ 0 → dg.lookup (bd x) = some (G.degree x)) :
    ∀ (tgt : List ((ℕ × Fin D) × ℕ × Fin D)) (M : GMap D) (emb : ℕ → V) (atMap : List (ℕ × ℕ)),
      MapCorrect G h b M emb →
      (∀ t ∈ tgt, t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
        G.nbr (emb t.1.1) t.1.2 ≠ b ∧
        t.2.1 ≠ 0 ∧ bd (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧
        G.rev (emb t.1.1) t.1.2 = t.2.2) →
      (∀ c u, atMap.lookup c = some u → u < M.sz ∧ c ≠ 0 ∧ bd (emb u) = c) →
      (∀ u < M.sz, bd (emb u) ≠ 0 → ∃ u', atMap.lookup (bd (emb u)) = some u') →
      ∃ emb',
        MapCorrect G h b (applyShallow M dg tgt atMap) emb' ∧
        resSet M ⊆ resSet (applyShallow M dg tgt atMap) ∧
        (∀ t ∈ tgt, t.1 ∈ resSet (applyShallow M dg tgt atMap)) ∧
        (∀ u < M.sz, emb' u = emb u) ∧
        M.sz ≤ (applyShallow M dg tgt atMap).sz ∧
        (∀ t ∈ tgt, ∃ v < (applyShallow M dg tgt atMap).sz, emb' v = G.nbr (emb t.1.1) t.1.2) := by
  intro tgt
  induction tgt with
  | nil =>
    intro M emb atMap hc _ _ _
    exact ⟨emb, hc, Finset.Subset.refl _, by simp, fun _ _ => rfl, le_rfl, by simp⟩
  | cons entry rest ih =>
    rcases entry with ⟨⟨u, r⟩, ⟨c, q⟩⟩
    intro M emb atMap hc htgt hat hat_cov
    obtain ⟨hu, hr, hnb, hc0, hbd_y, hrev⟩ := htgt _ (List.mem_cons_self ..)
    set y := G.nbr (emb u) r
    have hrest_t : ∀ t ∈ rest, t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
        G.nbr (emb t.1.1) t.1.2 ≠ b ∧ t.2.1 ≠ 0 ∧
        bd (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧ G.rev (emb t.1.1) t.1.2 = t.2.2 :=
      fun t ht => htgt t (List.mem_cons_of_mem _ ht)
    unfold applyShallow
    simp only [List.foldl_cons]
    by_cases hres : M.isRes u r = true
    · simp only [hres, ↓reduceIte]
      obtain ⟨emb', hc', hsub, hmem, hemb_eq, hsz_le, hcov⟩ := ih M emb atMap hc hrest_t hat hat_cov
      refine ⟨emb', hc', hsub, fun t ht => ?_, hemb_eq, hsz_le, fun t ht => ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact hsub ((mem_resSet_iff M u r).mpr hres)
        · exact hmem t ht
      · rcases List.mem_cons.mp ht with rfl | ht
        · -- (u, r) is already in M.res, so y = emb v for some v < M.sz
          simp only [GMap.isRes, List.any_eq_true, decide_eq_true_eq] at hres
          obtain ⟨e, he, he1⟩ := hres
          obtain ⟨-, hv, -, hnbr', -⟩ := hc.res_spec e he
          rw [he1] at hnbr'
          exact ⟨e.2.1, lt_of_lt_of_le hv hsz_le, by rw [hemb_eq e.2.1 hv, ← hnbr']⟩
        · exact hcov t ht
    · simp only [Bool.not_eq_true] at hres
      simp only [hres, Bool.false_eq_true, ↓reduceIte]
      cases hlu : atMap.lookup c with
      | some v =>
        obtain ⟨hv, -, hbd_v⟩ := hat c v hlu
        have hyv : y = emb v := hlab.inj y (emb v) (by rw [hbd_y]; exact hc0) (hbd_y.trans hbd_v.symm)
        have hc1 : MapCorrect G h b (M.link u r v q) emb :=
          mapCorrect_link hc hu hv hr hyv hrev
        have hsub0 : resSet M ⊆ resSet (M.link u r v q) := by
          intro x hx; simp only [resSet, GMap.link, List.map_cons, List.mem_toFinset,
            List.mem_cons] at hx ⊢; right; right; exact hx
        have hmem0 : (u, r) ∈ resSet (M.link u r v q) := by
          simp [resSet, GMap.link]
        obtain ⟨emb', hc', hsub, hmem, hemb_eq, hsz_le, hcov⟩ :=
          ih (M.link u r v q) emb atMap hc1 hrest_t hat hat_cov
        refine ⟨emb', hc', hsub0.trans hsub, fun t ht => ?_, hemb_eq, hsz_le, fun t ht => ?_⟩
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact hsub hmem0
          · exact hmem t ht
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨v, lt_of_lt_of_le hv hsz_le, by rw [hemb_eq v hv, ← hyv]⟩
          · exact hcov t ht
      | none =>
        have hnew : ∀ w < M.sz, emb w ≠ y := by
          intro w hw heq
          have hbw : bd (emb w) ≠ 0 := by rw [heq, hbd_y]; exact hc0
          obtain ⟨u', hu'⟩ := hat_cov w hw hbw
          rw [heq, hbd_y, hlu] at hu'
          simp at hu'
        have hdgy : (dg.lookup c).getD 0 = G.degree y := by
          have := hdgl y (by rw [hbd_y]; exact hc0)
          rw [hbd_y] at this; simp [this]
        rw [hdgy]
        set M1 := (M.add u r (G.degree y) q).1
        set emb1 : ℕ → V := fun k => if k = M.sz then y else emb k
        have hc1 : MapCorrect G h b M1 emb1 := mapCorrect_add hc hu hr hnb hnew hrev
        have hsz1 : M1.sz = M.sz + 1 := by simp [M1, GMap.add, GMap.sz]
        have hemb1_lt : ∀ k < M.sz, emb1 k = emb k := fun k hk => by simp [emb1, show k ≠ M.sz by omega]
        have hemb1_eq : emb1 M.sz = y := by simp [emb1]
        have hsub0 : resSet M ⊆ resSet M1 := by
          intro x hx; simp only [resSet, M1, GMap.add, List.map_cons, List.mem_toFinset,
            List.mem_cons] at hx ⊢; right; right; exact hx
        have hmem0 : (u, r) ∈ resSet M1 := by simp [resSet, M1, GMap.add]
        have hrest1 : ∀ t ∈ rest, t.1.1 < M1.sz ∧ t.1.2.val < G.degree (emb1 t.1.1) ∧
            G.nbr (emb1 t.1.1) t.1.2 ≠ b ∧ t.2.1 ≠ 0 ∧
            bd (G.nbr (emb1 t.1.1) t.1.2) = t.2.1 ∧ G.rev (emb1 t.1.1) t.1.2 = t.2.2 := by
          intro t ht
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrest_t t ht
          rw [← hemb1_lt t.1.1 h1] at h2 h3 h5 h6
          exact ⟨by omega, h2, h3, h4, h5, h6⟩
        have hat1 : ∀ c' u', ((c, M.sz) :: atMap).lookup c' = some u' →
            u' < M1.sz ∧ c' ≠ 0 ∧ bd (emb1 u') = c' := by
          intro c' u' hl
          simp only [List.lookup] at hl
          by_cases hcc : c' = c
          · subst hcc; simp only [beq_self_eq_true, Option.some.injEq] at hl
            subst hl; exact ⟨by omega, hc0, by rw [hemb1_eq]; exact hbd_y⟩
          · have hbf : (c' == c) = false := by simp [hcc]
            simp only [hbf] at hl
            obtain ⟨hu', hc'0, hbu'⟩ := hat c' u' hl
            exact ⟨by omega, hc'0, by rw [hemb1_lt u' hu']; exact hbu'⟩
        have hat_cov1 : ∀ w < M1.sz, bd (emb1 w) ≠ 0 →
            ∃ u', ((c, M.sz) :: atMap).lookup (bd (emb1 w)) = some u' := by
          intro w hw hbw
          by_cases hwm : w = M.sz
          · subst hwm; rw [hemb1_eq, hbd_y]; exact ⟨M.sz, by simp [List.lookup]⟩
          · rw [hemb1_lt w (by omega)] at hbw ⊢
            by_cases hcc : bd (emb w) = c
            · exact ⟨M.sz, by simp [List.lookup, hcc]⟩
            · have hbf : (bd (emb w) == c) = false := by simp [hcc]
              simp only [List.lookup, hbf]
              exact hat_cov w (by omega) hbw
        obtain ⟨emb', hc', hsub, hmem, hemb_eq, hsz_le, hcov⟩ :=
          ih M1 emb1 ((c, M.sz) :: atMap) hc1 hrest1 hat1 hat_cov1
        refine ⟨emb', hc', hsub0.trans hsub, fun t ht => ?_,
          fun w hw => (hemb_eq w (by omega)).trans (hemb1_lt w hw),
          by change M.sz ≤ (applyShallow M1 dg rest ((c, M.sz) :: atMap)).sz; omega, fun t ht => ?_⟩
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact hsub hmem0
          · exact hmem t ht
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨M.sz, by change M.sz < (applyShallow M1 dg rest ((c, M.sz) :: atMap)).sz; omega,
              by rw [hemb_eq M.sz (by omega), hemb1_eq]⟩
          · obtain ⟨v, hv, hveq⟩ := hcov t ht
            have h1 := (hrest_t t ht).1
            rw [hemb1_lt t.1.1 h1] at hveq
            exact ⟨v, hv, hveq⟩

/-- `shScan` tours `M.tour` to locate all labelled nodes in `M`, then updates `M` via `applyShallow`
and enters `cleanup M' M'.tour` at `h`. -/
lemma shScan_reaches {V : Type*} [Fintype V] {n B D : ℕ}
    {G : PortGraph V D} {h b : V} {M : GMap D} {emb : ℕ → V}
    (hc : MapCorrect G h b M emb)
    {dg : List (ℕ × ℕ)} {tgt : List ((ℕ × Fin D) × ℕ × Fin D)} {nextLab : ℕ} :
    ∀ remTour curU atMap (c₀ : Config V (LoneState D) ℕ D 1),
      c₀.pos 0 = emb curU → c₀.status 0 = .here →
      c₀.state 0 = .shScan M remTour curU dg tgt atMap →
      TourValidTo G M emb curU 0 remTour →
      curU < M.sz →
      LabInv c₀.board nextLab (2 * B) →
      (∀ x, c₀.board x ≠ 0 → dg.lookup (c₀.board x) = some (G.degree x)) →
      (∀ t ∈ tgt, t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
        G.nbr (emb t.1.1) t.1.2 ≠ b ∧
        t.2.1 ≠ 0 ∧ c₀.board (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧
        G.rev (emb t.1.1) t.1.2 = t.2.2) →
      (∀ x, c₀.board x ≠ 0 → ∃ t ∈ tgt, G.nbr (emb t.1.1) t.1.2 = x) →
      (∀ c u, atMap.lookup c = some u → u < M.sz ∧ c ≠ 0 ∧ c₀.board (emb u) = c) →
      (∀ u < M.sz, c₀.board (emb u) ≠ 0 →
        (∃ u', atMap.lookup (c₀.board (emb u)) = some u') ∨ u = curU ∨ ∃ p, (p, u) ∈ remTour) →
      DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
        ∃ M' emb',
          c.pos 0 = h ∧ c.status 0 = .here ∧
          c.state 0 = .cleanup M' M'.tour ∧
          mv = remTour.length ∧
          MapCorrect G h b M' emb' ∧
          resSet M ⊆ resSet M' ∧
          M.sz ≤ M'.sz ∧
          (∀ t ∈ tgt, t.1 ∈ resSet M') ∧
          BoardOk c.board (2 * B) ∧
          (∀ x, c.board x ≠ 0 → ∃ v < M'.sz, emb' v = x)) := by
  intro remTour
  induction remTour with
  | nil =>
    intro curU atMap c₀ hpos hst hstate hval hcur hlab hdgl htgt hsup hat hcov
    simp only [TourValidTo] at hval; subst hval
    let at' := if c₀.board (c₀.pos 0) ≠ 0 then (c₀.board (c₀.pos 0), 0) :: atMap else atMap
    have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
        (.cleanup (applyShallow M dg tgt at') (applyShallow M dg tgt at').tour, 0, .wait) := by
      simp [loneProto, loneAct, hstate, viewOf, at']
    have hat' : ∀ c u, at'.lookup c = some u → u < M.sz ∧ c ≠ 0 ∧ c₀.board (emb u) = c := by
      intro c u hl
      dsimp only [at'] at hl
      split_ifs at hl with hne
      · simp only [List.lookup] at hl
        by_cases hcc : c = c₀.board (c₀.pos 0)
        · subst hcc; simp only [beq_self_eq_true, Option.some.injEq] at hl
          subst hl; exact ⟨hc.sz_pos, hne, by rw [← hpos]⟩
        · have hbf : (c == c₀.board (c₀.pos 0)) = false := by simp [hcc]
          simp only [hbf] at hl
          exact hat c u hl
      · exact hat c u hl
    have hcov' : ∀ u < M.sz, c₀.board (emb u) ≠ 0 → ∃ u', at'.lookup (c₀.board (emb u)) = some u' := by
      intro u hu hbu
      rcases hcov u hu hbu with ⟨u', hu'⟩ | rfl | ⟨p, hp⟩
      · dsimp only [at']
        split_ifs with hne
        · by_cases hcc : c₀.board (emb u) = c₀.board (c₀.pos 0)
          · exact ⟨0, by simp [List.lookup, hcc]⟩
          · have hbf : (c₀.board (emb u) == c₀.board (c₀.pos 0)) = false := by simp [hcc]
            simp only [List.lookup, hbf]; exact ⟨u', hu'⟩
        · exact ⟨u', hu'⟩
      · dsimp only [at']
        rw [hpos]
        simp [hbu]
      · simp at hp
    obtain ⟨emb', hc', hsub, hmem, -, hsz_le, hcov_tgt⟩ :=
      applyShallow_spec hlab hdgl tgt M emb at' hc htgt hat' hcov'
    refine detReaches_weaken (detReaches_wait hst hact (labInv_boardOk hlab)
      (boardOk_update_zero (labInv_boardOk hlab) _)) ?_
    rintro c mv ⟨hp, hs, -, hst', hbd, rfl⟩
    refine ⟨applyShallow M dg tgt at', emb', by rw [hp, hpos, hc.emb_zero], hs, hst', rfl,
      hc', hsub, hsz_le, hmem, by rw [hbd]; exact boardOk_update_zero (labInv_boardOk hlab) _, fun x hx => ?_⟩
    rw [hbd] at hx
    by_cases hxp : x = c₀.pos 0
    · subst hxp; simp at hx
    · rw [Function.update_of_ne hxp] at hx
      obtain ⟨t, ht, rfl⟩ := hsup x hx
      exact hcov_tgt t ht
  | cons step0 rest ih =>
    rcases step0 with ⟨p, u'⟩
    intro curU atMap c₀ hpos hst hstate hval hcur hlab hdgl htgt hsup hat hcov
    obtain ⟨_, hu', hp, hnbr, hval_rest⟩ := hval
    let at' := if c₀.board (c₀.pos 0) ≠ 0 then (c₀.board (c₀.pos 0), curU) :: atMap else atMap
    have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
        (.shScan M rest u' dg tgt at', c₀.board (c₀.pos 0), .go p) := by
      simp [loneProto, loneAct, hstate, viewOf, at']
    have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
      Function.update_eq_self _ _
    have hgo := detReaches_go (b := b) hst (by rw [hpos]; exact hp) hact (labInv_boardOk hlab)
      (by rw [hupd0]; exact labInv_boardOk hlab)
    refine detReaches_trans hgo ?_
    rintro c₁ mv₁ ⟨rfl, hbd1, hcase1⟩
    rw [hupd0] at hbd1
    rcases hcase1 with ⟨hnb, -⟩ | ⟨-, hp1, hs1, -, hst1⟩
    · rw [hpos] at hnb; exact absurd (hnbr.symm.trans hnb) (hc.emb_ne_b u' hu')
    · rw [hpos] at hp1; change c₁.pos 0 = G.nbr (emb curU) p at hp1; rw [hnbr] at hp1
      have hat' : ∀ c u, at'.lookup c = some u → u < M.sz ∧ c ≠ 0 ∧ c₁.board (emb u) = c := by
        intro c u hl
        rw [hbd1]
        dsimp only [at'] at hl
        split_ifs at hl with hne
        · simp only [List.lookup] at hl
          by_cases hcc : c = c₀.board (c₀.pos 0)
          · subst hcc; simp only [beq_self_eq_true, Option.some.injEq] at hl
            subst hl; exact ⟨hcur, hne, by rw [← hpos]⟩
          · have hbf : (c == c₀.board (c₀.pos 0)) = false := by simp [hcc]
            simp only [hbf] at hl
            exact hat c u hl
        · exact hat c u hl
      have hcov' : ∀ u < M.sz, c₁.board (emb u) ≠ 0 →
          (∃ v', at'.lookup (c₁.board (emb u)) = some v') ∨ u = u' ∨ ∃ p', (p', u) ∈ rest := by
        intro u hu hbu
        rw [hbd1] at hbu ⊢
        rcases hcov u hu hbu with ⟨v', hv'⟩ | rfl | ⟨p', hp'⟩
        · left
          dsimp only [at']
          split_ifs with hne
          · by_cases hcc : c₀.board (emb u) = c₀.board (c₀.pos 0)
            · exact ⟨curU, by simp [List.lookup, hcc]⟩
            · have hbf : (c₀.board (emb u) == c₀.board (c₀.pos 0)) = false := by simp [hcc]
              simp only [List.lookup, hbf]; exact ⟨v', hv'⟩
          · exact ⟨v', hv'⟩
        · left; dsimp only [at']; rw [hpos]; simp [hbu]
        · rcases List.mem_cons.mp hp' with heq | hp'
          · right; left; exact (Prod.mk.inj heq).2
          · right; right; exact ⟨p', hp'⟩
      refine detReaches_weaken (ih u' at' c₁ hp1 hs1 hst1 hval_rest hu'
        (by rw [hbd1]; exact hlab) (by rw [hbd1]; exact hdgl) (by rw [hbd1]; exact htgt)
        (by rw [hbd1]; exact hsup) hat' hcov') ?_
      rintro c₂ mv₂ ⟨M', emb', hp2, hs2, hst2, hmv, hc', hsub, hsz_le, hmem, hbok, hsup2⟩
      exact ⟨M', emb', hp2, hs2, hst2, by simp; omega, hc', hsub, hsz_le, hmem, hbok, hsup2⟩

/-! ### Deep round (`dpLabel`, `dpDFS`, `dpWalk`) -/

/-- Deep-round label invariant: every unresolved node of `M` is labelled, all labels are in
`1..nextLab` with `nextLab ≤ B + newCnt` and `newCnt ≤ B`, and `labMap` inverts `bd` on `M`. -/
structure DeepLabInv {V : Type*} {D : ℕ} (G : PortGraph V D) (M : GMap D) (emb : ℕ → V)
    (bd : V → ℕ) (nextLab : ℕ) (labMap : List (ℕ × ℕ)) (newCnt B : ℕ) : Prop where
  lab : LabInv bd nextLab (2 * B)
  next_le : nextLab ≤ B + newCnt
  new_le : newCnt ≤ B
  map_ok : ∀ c u, labMap.lookup c = some u → u < M.sz ∧ c ≠ 0 ∧ bd (emb u) = c
  sup_ok : ∀ x, bd x ≠ 0 → ∃ u < M.sz, emb u = x ∧ labMap.lookup (bd x) = some u
  unres_lab : ∀ u < M.sz, ∀ p : Fin D, p.val < G.degree (emb u) → M.isRes u p = false →
    bd (emb u) ≠ 0

lemma dpLabel_reaches {V : Type*} [Fintype V] {n B D : ℕ}
    {G : PortGraph V D} {h b : V} {M : GMap D} {emb : ℕ → V}
    (hc : MapCorrect G h b M emb) {X : List ℕ} (hXB : X.length ≤ B)
    (_hX_sub : ∀ u ∈ X, u < M.sz)
    (hX_unres : ∀ u < M.sz, ∀ p : Fin D, p.val < G.degree (emb u) → M.isRes u p = false → u ∈ X) :
    ∀ remTour curU nextLab labMap (c₀ : Config V (LoneState D) ℕ D 1),
      c₀.pos 0 = emb curU → c₀.status 0 = .here →
      c₀.state 0 = .dpLabel M remTour curU X nextLab labMap →
      TourValidTo G M emb curU 0 remTour →
      curU < M.sz →
      LabInv c₀.board nextLab (2 * B) →
      nextLab = (Finset.univ.filter (fun x : V => c₀.board x ≠ 0)).card →
      (∀ x, c₀.board x ≠ 0 → ∃ u ∈ X, u < M.sz ∧ emb u = x ∧ labMap.lookup (c₀.board x) = some u) →
      (∀ c u, labMap.lookup c = some u → u < M.sz ∧ c ≠ 0 ∧ c₀.board (emb u) = c) →
      (∀ u ∈ X, c₀.board (emb u) ≠ 0 ∨ u = curU ∨ ∃ p, (p, u) ∈ remTour) →
      DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
        ∃ nextLab' labMap',
          c.pos 0 = h ∧ c.status 0 = .here ∧
          c.state 0 = .dpWalk M M.tour 0 X [] nextLab' labMap' 0 ∧
          mv = remTour.length ∧
          DeepLabInv G M emb c.board nextLab' labMap' 0 B) := by
  intro remTour
  induction remTour with
  | nil =>
    intro curU nextLab labMap c₀ hpos hst hstate hval hcur hlab hcnt hsup hmap hcov
    simp only [TourValidTo] at hval; subst hval
    by_cases hcond : 0 ∈ X ∧ c₀.board (c₀.pos 0) = 0
    · obtain ⟨h0X, hbd0⟩ := hcond
      have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
          (.dpWalk M M.tour 0 X [] (nextLab + 1) ((nextLab + 1, 0) :: labMap) 0,
            nextLab + 1, .wait) := by
        simp [loneProto, loneAct, hstate, viewOf, h0X, hbd0]
      -- Bound nextLab + 1 ≤ X.length ≤ B
      have hcard_le : nextLab + 1 ≤ X.length := by
        have hsub : insert (emb 0) (Finset.univ.filter (fun x : V => c₀.board x ≠ 0)) ⊆
            X.toFinset.image emb := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_image.mpr ⟨0, List.mem_toFinset.mpr h0X, rfl⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            obtain ⟨u, huX, -, rfl, -⟩ := hsup x hx
            exact Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr huX, rfl⟩
        have hnm : emb 0 ∉ Finset.univ.filter (fun x : V => c₀.board x ≠ 0) := by
          simp [← hpos, hbd0]
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnm, ← hcnt] at h1
        exact h1.trans (Finset.card_image_le.trans (List.toFinset_card_le X))
      have hlab' : LabInv (Function.update c₀.board (c₀.pos 0) (nextLab + 1)) (nextLab + 1) (2 * B) :=
        labInv_add hlab hbd0 (by omega)
      refine detReaches_weaken (detReaches_wait hst hact (labInv_boardOk hlab) (labInv_boardOk hlab')) ?_
      rintro c mv ⟨hp, hs, -, hst', hbd, rfl⟩
      refine ⟨nextLab + 1, (nextLab + 1, 0) :: labMap, by rw [hp, hpos, hc.emb_zero], hs, hst', rfl, ?_⟩
      refine ⟨by rw [hbd]; exact hlab', by omega, Nat.zero_le _, ?_, ?_, ?_⟩
      · intro cl u hl
        simp only [List.lookup] at hl
        by_cases hcc : cl = nextLab + 1
        · subst hcc; simp only [beq_self_eq_true, Option.some.injEq] at hl
          subst hl; exact ⟨hc.sz_pos, Nat.succ_ne_zero _, by rw [hbd, ← hpos, Function.update_self]⟩
        · have hbf : (cl == nextLab + 1) = false := by simp [hcc]
          simp only [hbf] at hl
          obtain ⟨hu, hcl0, hbu⟩ := hmap cl u hl
          have hne : emb u ≠ c₀.pos 0 := by intro he; rw [he, hbd0] at hbu; exact hcl0 hbu.symm
          exact ⟨hu, hcl0, by rw [hbd, Function.update_of_ne hne]; exact hbu⟩
      · intro x hx
        rw [hbd] at hx ⊢
        by_cases hxp : x = c₀.pos 0
        · subst hxp; exact ⟨0, hc.sz_pos, hpos.symm, by simp [Function.update_self, List.lookup]⟩
        · rw [Function.update_of_ne hxp] at hx ⊢
          obtain ⟨u, -, hu, rfl, hlu⟩ := hsup x hx
          have hlt : c₀.board (emb u) ≤ nextLab := hlab.le_next _
          have hbf : (c₀.board (emb u) == nextLab + 1) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          exact ⟨u, hu, rfl, by simp only [List.lookup, hbf]; exact hlu⟩
      · intro u hu p hp hres
        have huX := hX_unres u hu p hp hres
        rw [hbd]
        by_cases hu0 : emb u = c₀.pos 0
        · rw [hu0, Function.update_self]; exact Nat.succ_ne_zero _
        · rw [Function.update_of_ne hu0]
          rcases hcov u huX with hne | rfl | ⟨p', hp'⟩
          · exact hne
          · exact absurd hpos.symm hu0
          · simp at hp'
    · have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
          (.dpWalk M M.tour 0 X [] nextLab labMap 0, c₀.board (c₀.pos 0), .wait) := by
        simp [loneProto, loneAct, hstate, viewOf, hcond]
      have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
        Function.update_eq_self _ _
      have hcard_le : nextLab ≤ X.length := by
        have hsub : Finset.univ.filter (fun x : V => c₀.board x ≠ 0) ⊆ X.toFinset.image emb := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨u, huX, -, rfl, -⟩ := hsup x hx
          exact Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr huX, rfl⟩
        rw [hcnt]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (List.toFinset_card_le X))
      refine detReaches_weaken (detReaches_wait hst hact (labInv_boardOk hlab)
        (by rw [hupd0]; exact labInv_boardOk hlab)) ?_
      rintro c mv ⟨hp, hs, -, hst', hbd, rfl⟩
      rw [hupd0] at hbd
      refine ⟨nextLab, labMap, by rw [hp, hpos, hc.emb_zero], hs, hst', rfl, ?_⟩
      refine ⟨by rw [hbd]; exact hlab, by omega, Nat.zero_le _,
        by rw [hbd]; exact hmap,
        fun x hx => by
          rw [hbd] at hx ⊢
          obtain ⟨u, -, hu, h1, h2⟩ := hsup x hx
          exact ⟨u, hu, h1, h2⟩,
        fun u hu p hp hres => by
          rw [hbd]
          have huX := hX_unres u hu p hp hres
          rcases hcov u huX with hne | rfl | ⟨p', hp'⟩
          · exact hne
          · rw [← hpos]; exact fun h0 => hcond ⟨huX, h0⟩
          · simp at hp'⟩
  | cons step0 rest ih =>
    rcases step0 with ⟨p, u'⟩
    intro curU nextLab labMap c₀ hpos hst hstate hval hcur hlab hcnt hsup hmap hcov
    obtain ⟨_, hu', hp, hnbr, hval_rest⟩ := hval
    by_cases hcond : curU ∈ X ∧ c₀.board (c₀.pos 0) = 0
    · obtain ⟨hcurX, hbd0⟩ := hcond
      have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
          (.dpLabel M rest u' X (nextLab + 1) ((nextLab + 1, curU) :: labMap),
            nextLab + 1, .go p) := by
        simp [loneProto, loneAct, hstate, viewOf, hcurX, hbd0]
      have hcard_le : nextLab + 1 ≤ X.length := by
        have hsub : insert (emb curU) (Finset.univ.filter (fun x : V => c₀.board x ≠ 0)) ⊆
            X.toFinset.image emb := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_image.mpr ⟨curU, List.mem_toFinset.mpr hcurX, rfl⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            obtain ⟨u, huX, -, rfl, -⟩ := hsup x hx
            exact Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr huX, rfl⟩
        have hnm : emb curU ∉ Finset.univ.filter (fun x : V => c₀.board x ≠ 0) := by
          simp [← hpos, hbd0]
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnm, ← hcnt] at h1
        exact h1.trans (Finset.card_image_le.trans (List.toFinset_card_le X))
      have hlab' : LabInv (Function.update c₀.board (c₀.pos 0) (nextLab + 1)) (nextLab + 1) (2 * B) :=
        labInv_add hlab hbd0 (by omega)
      have hgo := detReaches_go (b := b) hst (by rw [hpos]; exact hp) hact
        (labInv_boardOk hlab) (labInv_boardOk hlab')
      refine detReaches_trans hgo ?_
      rintro c₁ mv₁ ⟨rfl, hbd1, hcase1⟩
      rcases hcase1 with ⟨hnb, -⟩ | ⟨-, hp1, hs1, -, hst1⟩
      · rw [hpos] at hnb; exact absurd (hnbr.symm.trans hnb) (hc.emb_ne_b u' hu')
      · rw [hpos] at hp1; change c₁.pos 0 = G.nbr (emb curU) p at hp1; rw [hnbr] at hp1
        have hcnt' : nextLab + 1 = (Finset.univ.filter (fun x : V => c₁.board x ≠ 0)).card := by
          have hfeq : Finset.univ.filter (fun x : V => c₁.board x ≠ 0) =
              insert (c₀.pos 0) (Finset.univ.filter (fun x : V => c₀.board x ≠ 0)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hbd1]
            by_cases hxp : x = c₀.pos 0
            · subst hxp; simp
            · simp [hxp]
          rw [hfeq, Finset.card_insert_of_notMem (by simp [hbd0]), ← hcnt]
        have hsup' : ∀ x, c₁.board x ≠ 0 →
            ∃ u ∈ X, u < M.sz ∧ emb u = x ∧ ((nextLab + 1, curU) :: labMap).lookup (c₁.board x) = some u := by
          intro x hx
          rw [hbd1] at hx ⊢
          by_cases hxp : x = c₀.pos 0
          · subst hxp; exact ⟨curU, hcurX, hcur, hpos.symm, by simp [Function.update_self, List.lookup]⟩
          · rw [Function.update_of_ne hxp] at hx ⊢
            obtain ⟨u, huX, hu, rfl, hlu⟩ := hsup x hx
            have hlt : c₀.board (emb u) ≤ nextLab := hlab.le_next _
            have hbf : (c₀.board (emb u) == nextLab + 1) = false := by
              simp only [beq_eq_false_iff_ne]; omega
            exact ⟨u, huX, hu, rfl, by simp only [List.lookup, hbf]; exact hlu⟩
        have hmap' : ∀ cl u, ((nextLab + 1, curU) :: labMap).lookup cl = some u →
            u < M.sz ∧ cl ≠ 0 ∧ c₁.board (emb u) = cl := by
          intro cl u hl
          simp only [List.lookup] at hl
          by_cases hcc : cl = nextLab + 1
          · subst hcc; simp only [beq_self_eq_true, Option.some.injEq] at hl
            subst hl; exact ⟨hcur, Nat.succ_ne_zero _, by rw [hbd1, ← hpos, Function.update_self]⟩
          · have hbf : (cl == nextLab + 1) = false := by simp [hcc]
            simp only [hbf] at hl
            obtain ⟨hu, hcl0, hbu⟩ := hmap cl u hl
            have hne : emb u ≠ c₀.pos 0 := by intro he; rw [he, hbd0] at hbu; exact hcl0 hbu.symm
            exact ⟨hu, hcl0, by rw [hbd1, Function.update_of_ne hne]; exact hbu⟩
        have hcov' : ∀ u ∈ X, c₁.board (emb u) ≠ 0 ∨ u = u' ∨ ∃ p', (p', u) ∈ rest := by
          intro u huX
          rw [hbd1]
          by_cases hu0 : emb u = c₀.pos 0
          · left; rw [hu0, Function.update_self]; exact Nat.succ_ne_zero _
          · rw [Function.update_of_ne hu0]
            rcases hcov u huX with hne | rfl | ⟨p', hp'⟩
            · exact Or.inl hne
            · exact absurd hpos.symm hu0
            · rcases List.mem_cons.mp hp' with heq | hp'
              · exact Or.inr (Or.inl (Prod.mk.inj heq).2)
              · exact Or.inr (Or.inr ⟨p', hp'⟩)
        refine detReaches_weaken (ih u' (nextLab + 1) _ c₁ hp1 hs1 hst1 hval_rest hu'
          (by rw [hbd1]; exact hlab') hcnt' hsup' hmap' hcov') ?_
        rintro c₂ mv₂ ⟨nl', lm', hp2, hs2, hst2, hmv, hdli⟩
        exact ⟨nl', lm', hp2, hs2, hst2, by simp; omega, hdli⟩
    · have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
          (.dpLabel M rest u' X nextLab labMap, c₀.board (c₀.pos 0), .go p) := by
        simp [loneProto, loneAct, hstate, viewOf, hcond]
      have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
        Function.update_eq_self _ _
      have hgo := detReaches_go (b := b) hst (by rw [hpos]; exact hp) hact
        (labInv_boardOk hlab) (by rw [hupd0]; exact labInv_boardOk hlab)
      refine detReaches_trans hgo ?_
      rintro c₁ mv₁ ⟨rfl, hbd1, hcase1⟩
      rw [hupd0] at hbd1
      rcases hcase1 with ⟨hnb, -⟩ | ⟨-, hp1, hs1, -, hst1⟩
      · rw [hpos] at hnb; exact absurd (hnbr.symm.trans hnb) (hc.emb_ne_b u' hu')
      · rw [hpos] at hp1; change c₁.pos 0 = G.nbr (emb curU) p at hp1; rw [hnbr] at hp1
        have hcov' : ∀ u ∈ X, c₁.board (emb u) ≠ 0 ∨ u = u' ∨ ∃ p', (p', u) ∈ rest := by
          intro u huX
          rw [hbd1]
          rcases hcov u huX with hne | rfl | ⟨p', hp'⟩
          · exact Or.inl hne
          · left; rw [← hpos]; exact fun h0 => hcond ⟨huX, h0⟩
          · rcases List.mem_cons.mp hp' with heq | hp'
            · exact Or.inr (Or.inl (Prod.mk.inj heq).2)
            · exact Or.inr (Or.inr ⟨p', hp'⟩)
        refine detReaches_weaken (ih u' nextLab labMap c₁ hp1 hs1 hst1 hval_rest hu'
          (by rw [hbd1]; exact hlab) (by rw [hbd1]; exact hcnt) (by rw [hbd1]; exact hsup)
          (by rw [hbd1]; exact hmap) hcov') ?_
        rintro c₂ mv₂ ⟨nl', lm', hp2, hs2, hst2, hmv, hdli⟩
        exact ⟨nl', lm', hp2, hs2, hst2, by simp; omega, hdli⟩

/-- Invariant on the DFS stack `stk` rooted at `rootU` (all frames live in `M`). -/
inductive StkInv {V : Type*} {D : ℕ} (G : PortGraph V D) (M : GMap D) (emb : ℕ → V) (rootU : ℕ) :
    List (ℕ × List (Fin D) × Option (Fin D)) → Prop where
  | base (ps : List (Fin D)) :
      rootU < M.sz →
      (∀ p ∈ ps, p.val < G.degree (emb rootU)) →
      (∀ r : Fin D, r.val < G.degree (emb rootU) → r ∉ ps → M.isRes rootU r = true) →
      StkInv G M emb rootU [(rootU, ps, none)]
  | push (u : ℕ) (ps : List (Fin D)) (q : Fin D) (u' : ℕ) (ps' : List (Fin D)) (ret' : Option (Fin D))
      (rest : List (ℕ × List (Fin D) × Option (Fin D))) :
      StkInv G M emb rootU ((u', ps', ret') :: rest) →
      u < M.sz →
      (∀ p ∈ ps, p.val < G.degree (emb u)) →
      (∀ r : Fin D, r.val < G.degree (emb u) → r ∉ ps → M.isRes u r = true) →
      q.val < G.degree (emb u) →
      G.nbr (emb u) q = emb u' →
      StkInv G M emb rootU ((u, ps, some q) :: (u', ps', ret') :: rest)

lemma stkInv_mono {V : Type*} {D : ℕ} {G : PortGraph V D} {M M' : GMap D} {emb emb' : ℕ → V}
    {rootU : ℕ} {stk : List (ℕ × List (Fin D) × Option (Fin D))}
    (h : StkInv G M emb rootU stk) (hsz : M.sz ≤ M'.sz) (hemb : ∀ u < M.sz, emb' u = emb u)
    (hres : resSet M ⊆ resSet M') : StkInv G M' emb' rootU stk := by
  induction h with
  | base ps hr hp hnr =>
    refine .base ps (lt_of_lt_of_le hr hsz) (fun p hpm => by rw [hemb _ hr]; exact hp p hpm)
      (fun r hrg hrn => ?_)
    rw [hemb _ hr] at hrg
    exact (mem_resSet_iff M' _ _).mp (hres ((mem_resSet_iff M _ _).mpr (hnr r hrg hrn)))
  | push u ps q u' ps' ret' rest hs hu hp hnr hq hnbr ih =>
    have hu' : u' < M.sz := by cases hs <;> assumption
    refine .push u ps q u' ps' ret' rest ih (lt_of_lt_of_le hu hsz)
      (fun p hpm => by rw [hemb _ hu]; exact hp p hpm)
      (fun r hrg hrn => ?_)
      (by rw [hemb _ hu]; exact hq)
      (by rw [hemb _ hu, hemb _ hu']; exact hnbr)
    rw [hemb _ hu] at hrg
    exact (mem_resSet_iff M' _ _).mp (hres ((mem_resSet_iff M _ _).mpr (hnr r hrg hrn)))

lemma dropWhile_nil_all {α : Type*} {p : α → Bool} {l : List α} (h : l.dropWhile p = []) :
    ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.dropWhile_cons] at h
    cases hpa : p a <;> simp [hpa] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hpa
    · exact ih h x hx

lemma dropWhile_cons_spec {α : Type*} {p : α → Bool} {l : List α} {a : α} {t : List α}
    (h : l.dropWhile p = a :: t) :
    p a = false ∧ a ∈ l ∧ (∀ x ∈ t, x ∈ l) ∧ ∀ x ∈ l, x ∉ t → x ≠ a → p x = true := by
  induction l with
  | nil => simp at h
  | cons b s ih =>
    simp only [List.dropWhile_cons] at h
    cases hpb : p b with
    | true =>
      simp only [hpb] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨h1, List.mem_cons_of_mem _ h2, fun x hx => List.mem_cons_of_mem _ (h3 x hx),
        fun x hx hnt hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hpb
      · exact h4 x hx hnt hne
    | false =>
      simp only [hpb] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hpb, List.mem_cons_self .., fun x hx => List.mem_cons_of_mem _ hx,
        fun x hx hnt hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd rfl hne
      · exact absurd hx hnt

/-- `dpDFS` explores depth-first from `rootU` until `M.sz = n - 1` or `newCnt = B` or all
reachable unresolved ports are resolved, returning to `dpWalk` at `emb rootU` (or dying at `b`). -/
lemma dpDFS_reaches {V : Type*} [Fintype V] {n B D : ℕ}
    {G : PortGraph V D} {h b : V}
    {remTour : List (Fin D × ℕ)} {rootU : ℕ} {X doneX : List ℕ} :
    ∀ μ (M : GMap D) (emb : ℕ → V) (nextLab : ℕ) (labMap : List (ℕ × ℕ)) (newCnt : ℕ)
      (stk : List (ℕ × List (Fin D) × Option (Fin D))) (c₀ : Config V (LoneState D) ℕ D 1),
      2 * (∑ x : V, G.degree x - (resSet M).card) + stk.length ≤ μ →
      MapCorrect G h b M emb →
      DeepLabInv G M emb c₀.board nextLab labMap newCnt B →
      StkInv G M emb rootU stk →
      (∃ top, stk.head? = some top ∧ c₀.pos 0 = emb top.1) →
      c₀.status 0 = .here →
      c₀.state 0 = .dpDFS M remTour rootU X doneX nextLab labMap newCnt stk →
      DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
        (c.status 0 = .dead ∧ mv ≤ 2 * (∑ x : V, G.degree x - (resSet M).card) + stk.length) ∨
        (∃ M' emb' nextLab' labMap' newCnt',
          c.pos 0 = emb' rootU ∧ c.status 0 = .here ∧
          c.state 0 = .dpWalk M' remTour rootU X doneX nextLab' labMap' newCnt' ∧
          MapCorrect G h b M' emb' ∧
          DeepLabInv G M' emb' c.board nextLab' labMap' newCnt' B ∧
          resSet M ⊆ resSet M' ∧
          M.sz ≤ M'.sz ∧ (∀ u < M.sz, emb' u = emb u) ∧
          newCnt ≤ newCnt' ∧ M'.sz - M.sz = newCnt' - newCnt ∧
          mv ≤ 2 * ((resSet M').card - (resSet M).card) + (stk.length - 1) ∧
          (M'.sz < n - 1 → newCnt' < B →
            (∀ fr ∈ stk, ∀ r : Fin D, r.val < G.degree (emb' fr.1) → M'.isRes fr.1 r = true) ∧
            (∀ v, M.sz ≤ v → v < M'.sz → ∀ r : Fin D, r.val < G.degree (emb' v) → M'.isRes v r = true)))) := by
  intro μ
  induction μ with
  | zero =>
    intro M emb nextLab labMap newCnt stk c₀ hμ _ _ hstk _ _ _
    cases hstk <;> simp at hμ
  | succ μ ih =>
    intro M emb nextLab labMap newCnt stk c₀ hμ hc hdli hstk htop hst hstate
    obtain ⟨top, hhead, hpos⟩ := htop
    have hcard_le : (resSet M).card ≤ ∑ x : V, G.degree x := resSet_card_le hc
    -- Extract the head frame (u, ps, ret) :: rest uniformly from StkInv
    have hstk_parts : ∃ u ps ret rest, stk = (u, ps, ret) :: rest ∧
        u < M.sz ∧
        (∀ p ∈ ps, p.val < G.degree (emb u)) ∧
        (∀ r : Fin D, r.val < G.degree (emb u) → r ∉ ps → M.isRes u r = true) ∧
        ((ret = none ∧ rest = [] ∧ u = rootU) ∨
         (∃ q u' ps' ret' rest', ret = some q ∧ rest = (u', ps', ret') :: rest' ∧
           StkInv G M emb rootU rest ∧ u' < M.sz ∧
           q.val < G.degree (emb u) ∧ G.nbr (emb u) q = emb u')) := by
      cases hstk with
      | base ps hroot hps hnr =>
        exact ⟨rootU, ps, none, [], rfl, hroot, hps, hnr, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | push u ps q u' ps' ret' rest' hs hu hps hnr hq hnbr =>
        have hu' : u' < M.sz := by cases hs <;> assumption
        exact ⟨u, ps, some q, (u', ps', ret') :: rest', rfl, hu, hps, hnr,
          Or.inr ⟨q, u', ps', ret', rest', rfl, rfl, hs, hu', hq, hnbr⟩⟩
    obtain ⟨u, ps, ret, rest, rfl, hu, hps, hnr, hret_spec⟩ := hstk_parts
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    dsimp only at hpos
    -- Helper: pop the top frame (u, ps, ret)
    have hpop : (n - 1 ≤ M.sz ∨ B ≤ newCnt ∨ ps.dropWhile (fun p => M.isRes u p) = []) →
        DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
          (c.status 0 = .dead ∧ mv ≤ 2 * (∑ x : V, G.degree x - (resSet M).card) + ((u, ps, ret) :: rest).length) ∨
          (∃ M' emb' nextLab' labMap' newCnt',
            c.pos 0 = emb' rootU ∧ c.status 0 = .here ∧
            c.state 0 = .dpWalk M' remTour rootU X doneX nextLab' labMap' newCnt' ∧
            MapCorrect G h b M' emb' ∧
            DeepLabInv G M' emb' c.board nextLab' labMap' newCnt' B ∧
            resSet M ⊆ resSet M' ∧
            M.sz ≤ M'.sz ∧ (∀ w < M.sz, emb' w = emb w) ∧
            newCnt ≤ newCnt' ∧ M'.sz - M.sz = newCnt' - newCnt ∧
            mv ≤ 2 * ((resSet M').card - (resSet M).card) + (((u, ps, ret) :: rest).length - 1) ∧
            (M'.sz < n - 1 → newCnt' < B →
              (∀ fr ∈ (u, ps, ret) :: rest, ∀ r : Fin D, r.val < G.degree (emb' fr.1) → M'.isRes fr.1 r = true) ∧
              (∀ v, M.sz ≤ v → v < M'.sz → ∀ r : Fin D, r.val < G.degree (emb' v) → M'.isRes v r = true)))) := by
      intro hcond
      have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
        Function.update_eq_self _ _
      rcases hret_spec with ⟨rfl, rfl, rfl⟩ | ⟨q, u', ps', ret', rest', rfl, rfl, hstk_rest, hu', hq_ret, hnbr_ret⟩
      · have hact_pop : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
            (.dpWalk M remTour u X doneX nextLab labMap newCnt, c₀.board (c₀.pos 0), .wait) := by
          rw [hstate]; simp only [loneProto, loneAct, viewOf]
          split_ifs with hs
          · rfl
          · rcases hcond with h1 | h2 | hdw
            · exact absurd (Or.inl h1) hs
            · exact absurd (Or.inr h2) hs
            · rw [hdw]
        refine detReaches_weaken (detReaches_wait hst hact_pop (labInv_boardOk hdli.lab)
          (by rw [hupd0]; exact labInv_boardOk hdli.lab)) ?_
        rintro c mv ⟨hp, hs, -, hst', hbd, rfl⟩
        rw [hupd0] at hbd
        right
        refine ⟨M, emb, nextLab, labMap, newCnt, by rw [hp, hpos], hs, hst', hc,
          by rw [hbd]; exact hdli, Finset.Subset.refl _, le_rfl, fun _ _ => rfl, le_rfl,
          by omega, by simp, fun h1 h2 => ?_⟩
        rcases hcond with hs1 | hs2 | hdw
        · omega
        · omega
        · refine ⟨fun fr hfr => ?_, fun v hv1 hv2 => by omega⟩
          simp only [List.mem_singleton] at hfr; subst hfr
          intro r hr
          by_cases hrm : r ∈ ps
          · exact dropWhile_nil_all hdw r hrm
          · exact hnr r hr hrm
      · have hact_pop : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
            (.dpDFS M remTour rootU X doneX nextLab labMap newCnt ((u', ps', ret') :: rest'),
              c₀.board (c₀.pos 0), .go q) := by
          rw [hstate]; simp only [loneProto, loneAct, viewOf]
          split_ifs with hs
          · rfl
          · rcases hcond with h1 | h2 | hdw
            · exact absurd (Or.inl h1) hs
            · exact absurd (Or.inr h2) hs
            · rw [hdw]
        have hgo := detReaches_go (b := b) hst (by rw [hpos]; exact hq_ret) hact_pop
          (labInv_boardOk hdli.lab) (by rw [hupd0]; exact labInv_boardOk hdli.lab)
        refine detReaches_trans hgo ?_
        rintro c₁ mv₁ ⟨rfl, hbd1, hcase1⟩
        rw [hupd0] at hbd1
        rcases hcase1 with ⟨hnb, -⟩ | ⟨-, hp1, hs1, -, hst1⟩
        · rw [hpos] at hnb; exact absurd (hnbr_ret.symm.trans hnb) (hc.emb_ne_b u' hu')
        · rw [hpos] at hp1; change c₁.pos 0 = G.nbr (emb u) q at hp1; rw [hnbr_ret] at hp1
          have hrec := ih M emb nextLab labMap newCnt ((u', ps', ret') :: rest') c₁
            (by simp only [List.length_cons] at hμ ⊢; omega) hc (by rw [hbd1]; exact hdli)
            hstk_rest ⟨_, rfl, hp1⟩ hs1 hst1
          refine detReaches_weaken hrec ?_
          rintro c₂ mv₂ (⟨hd, hmv⟩ | ⟨M', emb', nl', lm', nc', hp2, hs2, hst2, hc', hdli', hsub', hsz', hemb', hnc', hdiff', hmv', hall'⟩)
          · left; exact ⟨hd, by simp only [List.length_cons] at hmv ⊢; omega⟩
          · right
            refine ⟨M', emb', nl', lm', nc', hp2, hs2, hst2, hc', hdli', hsub', hsz', hemb',
              hnc', hdiff', by simp only [List.length_cons] at hmv' ⊢; omega, fun h1 h2 => ?_⟩
            rcases hcond with hs1 | hs2 | hdw
            · omega
            · omega
            · obtain ⟨ha, hb'⟩ := hall' h1 h2
              refine ⟨fun fr hfr => ?_, hb'⟩
              rcases List.mem_cons.mp hfr with rfl | hfr
              · intro r hr; rw [hemb' u hu] at hr
                have hall_u : M.isRes u r = true := by
                  by_cases hrm : r ∈ ps
                  · exact dropWhile_nil_all hdw r hrm
                  · exact hnr r hr hrm
                exact (mem_resSet_iff M' u r).mp (hsub' ((mem_resSet_iff M u r).mpr hall_u))
              · exact ha fr hfr
    by_cases hstop : n - 1 ≤ M.sz ∨ B ≤ newCnt
    · rcases hstop with h1 | h2
      · exact hpop (Or.inl h1)
      · exact hpop (Or.inr (Or.inl h2))
    · cases hdw : ps.dropWhile (fun p => M.isRes u p) with
      | nil => exact hpop (Or.inr (Or.inr hdw))
      | cons p ps'' =>
        obtain ⟨hpres, hpmem, hps''_sub, hdrop⟩ := dropWhile_cons_spec hdw
        have hp_deg : p.val < G.degree (emb u) := hps p hpmem
        have hp_not_res : (u, p) ∉ resSet M := by
          intro hm; have := (mem_resSet_iff M u p).mp hm; rw [hpres] at this; cases this
        have hact1 : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
            (.dpAtTarget M remTour rootU X doneX nextLab labMap newCnt u p ps'' ret rest,
              c₀.board (c₀.pos 0), .go p) := by
          simp only [loneProto, loneAct, hstate, viewOf, hstop, ↓reduceIte, hdw, net, hpos, hp_deg]
        have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
          Function.update_eq_self _ _
        have hgo1 := detReaches_go (b := b) hst (by rw [hpos]; exact hp_deg) hact1
          (labInv_boardOk hdli.lab) (by rw [hupd0]; exact labInv_boardOk hdli.lab)
        refine detReaches_trans hgo1 ?_
        rintro c₁ mv₁ ⟨rfl, hbd1, hcase1⟩
        rw [hupd0] at hbd1
        rcases hcase1 with ⟨-, hdead⟩ | ⟨hnb, hp1, hs1, hent1, hst1⟩
        · refine detReaches_refl (by rw [hbd1]; exact labInv_boardOk hdli.lab) ?_
          left; exact ⟨hdead, by simp only [List.length_cons]; omega⟩
        · rw [hpos] at hp1 hent1 hnb
          set y := G.nbr (emb u) p
          set q' := G.rev (emb u) p
          change c₁.pos 0 = y at hp1
          change c₁.entry 0 = some q' at hent1
          have hq'_deg : q'.val < G.degree y := G.rev_valid (emb u) p hp_deg
          have hnbr_q' : G.nbr y q' = emb u := G.rev_spec (emb u) p hp_deg
          -- Helper to rebuild StkInv for ((u, ps'', ret) :: rest) after resolving (u, p)
          have hmk_stk : ∀ (M1 : GMap D) (emb1 : ℕ → V),
              M.sz ≤ M1.sz → (∀ w < M.sz, emb1 w = emb w) → resSet M ⊆ resSet M1 →
              (u, p) ∈ resSet M1 → StkInv G M1 emb1 rootU ((u, ps'', ret) :: rest) := by
            intro M1 emb1 hsz1 hemb1 hsub1 hmem1
            have hps''_ok : ∀ r ∈ ps'', r.val < G.degree (emb1 u) :=
              fun r hr => by rw [hemb1 u hu]; exact hps r (hps''_sub r hr)
            have hnr''_ok : ∀ r : Fin D, r.val < G.degree (emb1 u) → r ∉ ps'' → M1.isRes u r = true := by
              intro r hr hnr'
              rw [hemb1 u hu] at hr
              by_cases hrm : r ∈ ps
              · by_cases hrp : r = p
                · subst hrp; exact (mem_resSet_iff M1 u r).mp hmem1
                · exact (mem_resSet_iff M1 u r).mp (hsub1 ((mem_resSet_iff M u r).mpr (hdrop r hrm hnr' hrp)))
              · exact (mem_resSet_iff M1 u r).mp (hsub1 ((mem_resSet_iff M u r).mpr (hnr r hr hrm)))
            rcases hret_spec with ⟨rfl, rfl, rfl⟩ | ⟨q, u', ps', ret', rest', rfl, rfl, hstk_rest, hu', hq_ret, hnbr_ret⟩
            · exact .base ps'' (lt_of_lt_of_le hu hsz1) hps''_ok hnr''_ok
            · exact .push u ps'' q u' ps' ret' rest' (stkInv_mono hstk_rest hsz1 hemb1 hsub1)
                (lt_of_lt_of_le hu hsz1) hps''_ok hnr''_ok
                (by rw [hemb1 u hu]; exact hq_ret)
                (by rw [hemb1 u hu, hemb1 u' hu']; exact hnbr_ret)
          by_cases hbd_y : c₁.board y ≠ 0
          · -- Target is already labelled: M.link and return on q'
            obtain ⟨vIdx, hvIdx, hyv, hlu⟩ := hdli.sup_ok y (by rw [← hbd1]; exact hbd_y)
            rw [← hbd1] at hlu
            set M1 := M.link u p vIdx q'
            have hc1 : MapCorrect G h b M1 emb :=
              mapCorrect_link hc hu hvIdx hp_deg hyv.symm rfl
            have hsub1 : resSet M ⊆ resSet M1 := by
              intro x hx; simp only [resSet, M1, GMap.link, List.map_cons, List.mem_toFinset,
                List.mem_cons] at hx ⊢; right; right; exact hx
            have hmem1 : (u, p) ∈ resSet M1 := by simp [resSet, M1, GMap.link]
            have hcard_lt : (resSet M).card < (resSet M1).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, fun he => hp_not_res (he ▸ hmem1)⟩)
            have hcard_m1_le : (resSet M1).card ≤ ∑ x : V, G.degree x := resSet_card_le hc1
            have hact2 : (loneProto n B D).act (c₁.state 0) (viewOf (net G) c₁ 0) =
                (.dpDFS M1 remTour rootU X doneX nextLab labMap newCnt ((u, ps'', ret) :: rest),
                  c₁.board y, .go q') := by
              have hv : viewOf (net G) c₁ 0 = ⟨G.degree y, c₁.board y, some q'⟩ := by
                simp only [viewOf, net, hp1, hent1]
              rw [hst1, hv]; simp only [loneProto, loneAct, Option.getD_some]
              split_ifs
              · simp only [hlu, Option.getD_some, M1]
            have hupd1 : Function.update c₁.board (c₁.pos 0) (c₁.board y) = c₁.board := by
              rw [hp1]; exact Function.update_eq_self _ _
            have hgo2 := detReaches_go (b := b) hs1 (by rw [hp1]; exact hq'_deg) hact2
              (by rw [hbd1]; exact labInv_boardOk hdli.lab)
              (by rw [hupd1, hbd1]; exact labInv_boardOk hdli.lab)
            refine detReaches_trans hgo2 ?_
            rintro c₂ mv₂ ⟨rfl, hbd2, hcase2⟩
            rw [hupd1, hbd1] at hbd2
            rcases hcase2 with ⟨hnb2, -⟩ | ⟨-, hp2, hs2, -, hst2⟩
            · rw [hp1] at hnb2; exact absurd (hnbr_q'.symm.trans hnb2) (hc.emb_ne_b u hu)
            · rw [hp1] at hp2; change c₂.pos 0 = G.nbr y q' at hp2; rw [hnbr_q'] at hp2
              have hdli1 : DeepLabInv G M1 emb c₂.board nextLab labMap newCnt B := by
                rw [hbd2]
                exact ⟨hdli.lab, hdli.next_le, hdli.new_le, hdli.map_ok, hdli.sup_ok,
                  fun w hw r hr hres => hdli.unres_lab w hw r hr (Bool.eq_false_iff.mpr fun htr => by
                    have := (mem_resSet_iff M1 w r).mp (hsub1 ((mem_resSet_iff M w r).mpr htr))
                    rw [hres] at this; cases this)⟩
              have hstk1 := hmk_stk M1 emb le_rfl (fun _ _ => rfl) hsub1 hmem1
              have hμ1 : 2 * (∑ x : V, G.degree x - (resSet M1).card) + ((u, ps'', ret) :: rest).length ≤ μ := by
                simp only [List.length_cons] at hμ ⊢
                have h1 : (resSet M).card < (resSet M1).card := hcard_lt
                have h2 : (resSet M1).card ≤ ∑ x : V, G.degree x := hcard_m1_le
                have h3 : 2 * (∑ x : V, G.degree x - (resSet M).card) + (rest.length + 1) ≤ μ + 1 := hμ
                clear * - h1 h2 h3; omega
              have hrec := ih M1 emb nextLab labMap newCnt ((u, ps'', ret) :: rest) c₂
                hμ1 hc1 hdli1 hstk1 ⟨_, rfl, hp2⟩ hs2 hst2
              refine detReaches_weaken hrec ?_
              rintro c₃ mv₃ (⟨hd, hmv⟩ | ⟨M', emb', nl', lm', nc', hp3, hs3, hst3, hc', hdli', hsub', hsz', hemb', hnc', hdiff', hmv', hall'⟩)
              · left
                refine ⟨hd, ?_⟩
                simp only [List.length_cons] at hmv ⊢
                have h1 : (resSet M).card < (resSet M1).card := hcard_lt
                have h2 : (resSet M1).card ≤ ∑ x : V, G.degree x := hcard_m1_le
                clear * - h1 h2 hmv; omega
              · right
                have hcard_m1 := Finset.card_le_card hsub'
                refine ⟨M', emb', nl', lm', nc', hp3, hs3, hst3, hc', hdli', hsub1.trans hsub',
                  hsz', hemb', hnc', hdiff', by simp only [List.length_cons] at hmv' ⊢; omega, fun h1 h2 => ?_⟩
                obtain ⟨ha, hb'⟩ := hall' h1 h2
                refine ⟨fun fr hfr => ?_, hb'⟩
                rcases List.mem_cons.mp hfr with rfl | hfr
                · exact ha (u, ps'', ret) (List.mem_cons_self ..)
                · exact ha fr (List.mem_cons_of_mem _ hfr)
          · -- Target is unlabelled: M.add and push new frame!
            push Not at hbd_y
            have hnew : ∀ w < M.sz, emb w ≠ y := by
              intro w hw heq
              have hq_unres : M.isRes w q' = false := by
                rw [Bool.eq_false_iff]
                intro hres
                simp only [GMap.isRes, List.any_eq_true, decide_eq_true_eq] at hres
                obtain ⟨e, he, he1⟩ := hres
                have hsym := hc.res_sym _ _ _ _ he
                obtain ⟨-, hu0, -, hnbr', hrev'⟩ := hc.res_spec _ he
                rw [he1] at hnbr' hrev'
                rw [heq, hnbr_q'] at hnbr'
                have hu_eq : e.2.1 = u := hc.emb_inj _ hu0 _ hu hnbr'.symm
                have hp_eq : e.2.2 = p := by
                  rw [← hrev', heq]
                  have h1 := G.rev_spec y q' hq'_deg
                  rw [hnbr_q'] at h1
                  have h2 := G.rev_valid y q' hq'_deg
                  rw [hnbr_q'] at h2
                  by_contra hne
                  exact G.nbr_inj (emb u) _ p h2 hp_deg hne (h1.trans rfl)
                have hm : M.isRes u p = true := by
                  simp only [GMap.isRes, List.any_eq_true, decide_eq_true_eq]
                  exact ⟨(e.2, e.1), hsym, Prod.ext hu_eq hp_eq⟩
                rw [hpres] at hm; cases hm
              have hne0 := hdli.unres_lab w hw q' (by rw [heq]; exact hq'_deg) hq_unres
              rw [heq, ← hbd1] at hne0
              exact hne0 hbd_y
            set M1 := (M.add u p (G.degree y) q').1
            set emb1 : ℕ → V := fun k => if k = M.sz then y else emb k
            have hc1 : MapCorrect G h b M1 emb1 := mapCorrect_add hc hu hp_deg hnb hnew rfl
            have hsz1 : M1.sz = M.sz + 1 := by simp [M1, GMap.add, GMap.sz]
            have hemb1_lt : ∀ k < M.sz, emb1 k = emb k := fun k hk => by simp [emb1, show k ≠ M.sz by omega]
            have hemb1_eq : emb1 M.sz = y := by simp [emb1]
            have hsub1 : resSet M ⊆ resSet M1 := by
              intro x hx; simp only [resSet, M1, GMap.add, List.map_cons, List.mem_toFinset,
                List.mem_cons] at hx ⊢; right; right; exact hx
            have hmem1 : (u, p) ∈ resSet M1 := by simp [resSet, M1, GMap.add]
            have hcard_lt : (resSet M).card < (resSet M1).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, fun he => hp_not_res (he ▸ hmem1)⟩)
            have hcard_m1_le : (resSet M1).card ≤ ∑ x : V, G.degree x := resSet_card_le hc1
            set psX := (List.finRange D).filter (fun r' => decide (r'.val < G.degree y))
            have hadd_snd : (M.add u p (G.degree y) q').2 = M.sz := rfl
            have hact2 : (loneProto n B D).act (c₁.state 0) (viewOf (net G) c₁ 0) =
                (.dpDFS M1 remTour rootU X doneX (nextLab + 1) ((nextLab + 1, M.sz) :: labMap)
                  (newCnt + 1) ((M.sz, psX, some q') :: (u, ps'', ret) :: rest),
                  nextLab + 1, .wait) := by
              have hv : viewOf (net G) c₁ 0 = ⟨G.degree y, c₁.board y, some q'⟩ := by
                simp only [viewOf, net, hp1, hent1]
              rw [hst1, hv]; simp only [loneProto, loneAct, Option.getD_some]
              split_ifs with hne
              · exact absurd hbd_y hne
              · simp only [hadd_snd, M1, psX]
            have hlab1 : LabInv (Function.update c₁.board y (nextLab + 1)) (nextLab + 1) (2 * B) :=
              labInv_add (by rw [hbd1]; exact hdli.lab) hbd_y (by have := hdli.next_le; omega)
            have hwait := detReaches_wait (b := b) hs1 hact2
              (by rw [hbd1]; exact labInv_boardOk hdli.lab) (by rw [hp1]; exact labInv_boardOk hlab1)
            refine detReaches_trans hwait ?_
            rintro c₂ mv₂ ⟨hp2, hs2, -, hst2, hbd2, rfl⟩
            rw [hp1] at hp2 hbd2
            have hdli1 : DeepLabInv G M1 emb1 c₂.board (nextLab + 1)
                ((nextLab + 1, M.sz) :: labMap) (newCnt + 1) B := by
              refine ⟨by rw [hbd2]; exact hlab1, by have := hdli.next_le; omega, by omega, ?_, ?_, ?_⟩
              · intro cl w hl
                simp only [List.lookup] at hl
                by_cases hcc : cl = nextLab + 1
                · subst hcc; simp only [beq_self_eq_true, Option.some.injEq] at hl
                  subst hl; exact ⟨by omega, Nat.succ_ne_zero _, by rw [hbd2, hemb1_eq, Function.update_self]⟩
                · have hbf : (cl == nextLab + 1) = false := by simp [hcc]
                  simp only [hbf] at hl
                  obtain ⟨hw, hcl0, hbw⟩ := hdli.map_ok cl w hl
                  exact ⟨by omega, hcl0, by rw [hbd2, hemb1_lt w hw, Function.update_of_ne (hnew w hw), hbd1]; exact hbw⟩
              · intro x hx
                rw [hbd2] at hx ⊢
                by_cases hxy : x = y
                · subst hxy; exact ⟨M.sz, by omega, hemb1_eq, by simp [Function.update_self, List.lookup]⟩
                · rw [Function.update_of_ne hxy, hbd1] at hx ⊢
                  obtain ⟨w, hw, rfl, hlu⟩ := hdli.sup_ok x hx
                  have hlt : c₀.board (emb w) ≤ nextLab := hdli.lab.le_next _
                  have hbf : (c₀.board (emb w) == nextLab + 1) = false := by
                    simp only [beq_eq_false_iff_ne]; omega
                  exact ⟨w, by omega, hemb1_lt w hw, by simp only [List.lookup, hbf]; exact hlu⟩
              · intro w hw r hr hres
                rw [hbd2]
                by_cases hwm : w = M.sz
                · subst hwm; rw [hemb1_eq, Function.update_self]; exact Nat.succ_ne_zero _
                · have hwlt : w < M.sz := by omega
                  rw [hemb1_lt w hwlt] at hr ⊢
                  rw [Function.update_of_ne (hnew w hwlt), hbd1]
                  exact hdli.unres_lab w hwlt r hr (Bool.eq_false_iff.mpr fun htr => by
                    have := (mem_resSet_iff M1 w r).mp (hsub1 ((mem_resSet_iff M w r).mpr htr))
                    rw [hres] at this; cases this)
            have hstk_u := hmk_stk M1 emb1 (by omega) hemb1_lt hsub1 hmem1
            have hstk1 : StkInv G M1 emb1 rootU
                ((M.sz, psX, some q') :: (u, ps'', ret) :: rest) :=
              .push M.sz psX q' u ps'' ret rest hstk_u (by omega)
                (fun r hr => by
                  rw [hemb1_eq]; simp only [psX, List.mem_filter, List.mem_finRange, true_and,
                    decide_eq_true_eq] at hr; exact hr)
                (fun r hr hnr' => by
                  rw [hemb1_eq] at hr
                  exfalso; apply hnr'
                  simp only [psX, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; exact hr)
                (by rw [hemb1_eq]; exact hq'_deg)
                (by rw [hemb1_eq, hemb1_lt u hu]; exact hnbr_q')
            have hμ1 : 2 * (∑ x : V, G.degree x - (resSet M1).card) +
                ((M.sz, psX, some q') :: (u, ps'', ret) :: rest).length ≤ μ := by
              simp only [List.length_cons] at hμ ⊢
              have h1 : (resSet M).card < (resSet M1).card := hcard_lt
              have h2 : (resSet M1).card ≤ ∑ x : V, G.degree x := hcard_m1_le
              have h3 : 2 * (∑ x : V, G.degree x - (resSet M).card) + (rest.length + 1) ≤ μ + 1 := hμ
              clear * - h1 h2 h3; omega
            have hrec := ih M1 emb1 (nextLab + 1) ((nextLab + 1, M.sz) :: labMap) (newCnt + 1)
              ((M.sz, psX, some q') :: (u, ps'', ret) :: rest) c₂
              hμ1 hc1 hdli1 hstk1
              ⟨_, rfl, by rw [hp2, hemb1_eq]⟩ hs2 hst2
            refine detReaches_weaken hrec ?_
            rintro c₃ mv₃ (⟨hd, hmv⟩ | ⟨M', emb', nl', lm', nc', hp3, hs3, hst3, hc', hdli', hsub', hsz', hemb', hnc', hdiff', hmv', hall'⟩)
            · left
              refine ⟨hd, ?_⟩
              simp only [List.length_cons] at hmv ⊢
              have h1 : (resSet M).card < (resSet M1).card := hcard_lt
              have h2 : (resSet M1).card ≤ ∑ x : V, G.degree x := hcard_m1_le
              clear * - h1 h2 hmv; omega
            · right
              have hcard_m1 := Finset.card_le_card hsub'
              refine ⟨M', emb', nl', lm', nc', hp3, hs3, hst3, hc', hdli', hsub1.trans hsub',
                by omega, fun w hw => (hemb' w (by omega)).trans (hemb1_lt w hw),
                by omega, by omega, by simp only [List.length_cons] at hmv' ⊢; omega, fun h1 h2 => ?_⟩
              obtain ⟨ha, hb'⟩ := hall' h1 h2
              refine ⟨fun fr hfr => ?_, fun v hv1 hv2 => ?_⟩
              · rcases List.mem_cons.mp hfr with rfl | hfr
                · exact ha (u, ps'', ret) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                · exact ha fr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hfr))
              · by_cases hvm : v = M.sz
                · subst hvm; exact ha (M.sz, psX, some q') (List.mem_cons_self ..)
                · exact hb' v (by omega) hv2

/-- `dpWalk` tours `remTour` (a valid tour of the initial map `M₀`), calling `dpDFS` at each
unvisited node of `X` while `M.sz < n - 1` and `newCnt < B`, then enters `cleanup` at `h`. -/
lemma dpWalk_reaches {V : Type*} [Fintype V] {n B D : ℕ}
    {G : PortGraph V D} {h b : V} {M₀ : GMap D} {emb₀ : ℕ → V}
    (_hc₀ : MapCorrect G h b M₀ emb₀) {X : List ℕ} :
    ∀ remTour curU M emb doneX nextLab labMap newCnt (c₀ : Config V (LoneState D) ℕ D 1),
      TourValidTo G M₀ emb₀ curU 0 remTour →
      curU < M₀.sz →
      MapCorrect G h b M emb →
      M₀.sz ≤ M.sz → (∀ u < M₀.sz, emb u = emb₀ u) →
      DeepLabInv G M emb c₀.board nextLab labMap newCnt B →
      c₀.pos 0 = emb curU → c₀.status 0 = .here →
      c₀.state 0 = .dpWalk M remTour curU X doneX nextLab labMap newCnt →
      DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
        (c.status 0 = .dead ∧ mv ≤ remTour.length + 2 * (∑ x : V, G.degree x - (resSet M).card) + 1) ∨
        (∃ M' emb' newCnt',
          c.pos 0 = h ∧ c.status 0 = .here ∧
          c.state 0 = .cleanup M' M'.tour ∧
          MapCorrect G h b M' emb' ∧
          BoardOk c.board (2 * B) ∧
          (∀ x, c.board x ≠ 0 → ∃ v < M'.sz, emb' v = x) ∧
          resSet M ⊆ resSet M' ∧
          M.sz ≤ M'.sz ∧ (∀ u < M.sz, emb' u = emb u) ∧
          newCnt ≤ newCnt' ∧ M'.sz - M.sz = newCnt' - newCnt ∧ newCnt' ≤ B ∧
          mv ≤ remTour.length + 2 * ((resSet M').card - (resSet M).card) ∧
          (M'.sz < n - 1 → newCnt' < B →
            (∀ u ∈ X, u ∉ doneX → (u = curU ∨ ∃ p, (p, u) ∈ remTour) →
              ∀ r : Fin D, r.val < G.degree (emb' u) → M'.isRes u r = true) ∧
            (∀ v, M.sz ≤ v → v < M'.sz →
              ∀ r : Fin D, r.val < G.degree (emb' v) → M'.isRes v r = true)))) := by
  intro remTour
  induction remTour with
  | nil =>
    intro curU M emb doneX nextLab labMap newCnt c₀ hval hcur hc hsz₀ hemb₀ hdli hpos hst hstate
    simp only [TourValidTo] at hval; subst hval
    have hcard_le : (resSet M).card ≤ ∑ x : V, G.degree x := resSet_card_le hc
    -- Step A: optionally run dpDFS at 0
    have hstepA : DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
        (c.status 0 = .dead ∧ BoardOk c.board (2 * B) ∧ mv ≤ 2 * (∑ x : V, G.degree x - (resSet M).card) + 1) ∨
        (∃ M₁ emb₁ doneX₁ nextLab₁ labMap₁ newCnt₁,
          c.pos 0 = emb₁ 0 ∧ c.status 0 = .here ∧
          c.state 0 = .dpWalk M₁ [] 0 X doneX₁ nextLab₁ labMap₁ newCnt₁ ∧
          ¬(0 ∈ X ∧ 0 ∉ doneX₁ ∧ M₁.sz < n - 1 ∧ newCnt₁ < B) ∧
          MapCorrect G h b M₁ emb₁ ∧
          DeepLabInv G M₁ emb₁ c.board nextLab₁ labMap₁ newCnt₁ B ∧
          resSet M ⊆ resSet M₁ ∧
          M.sz ≤ M₁.sz ∧ (∀ u < M.sz, emb₁ u = emb u) ∧
          newCnt ≤ newCnt₁ ∧ M₁.sz - M.sz = newCnt₁ - newCnt ∧
          mv ≤ 2 * ((resSet M₁).card - (resSet M).card) ∧
          (M₁.sz < n - 1 → newCnt₁ < B →
            (0 ∈ X → 0 ∉ doneX → ∀ r : Fin D, r.val < G.degree (emb₁ 0) → M₁.isRes 0 r = true) ∧
            (∀ v, M.sz ≤ v → v < M₁.sz → ∀ r : Fin D, r.val < G.degree (emb₁ v) → M₁.isRes v r = true)))) := by
      by_cases hcond : 0 ∈ X ∧ 0 ∉ doneX ∧ M.sz < n - 1 ∧ newCnt < B
      · set ps := (List.finRange D).filter (fun p => decide (p.val < M.degOf 0))
        have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
            (.dpDFS M [] 0 X (0 :: doneX) nextLab labMap newCnt [(0, ps, none)],
              c₀.board (c₀.pos 0), .wait) := by
          rw [hstate]; simp only [loneProto, loneAct, viewOf, ps]
          split_ifs; rfl
        have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
          Function.update_eq_self _ _
        refine detReaches_trans (detReaches_wait hst hact (labInv_boardOk hdli.lab)
          (by rw [hupd0]; exact labInv_boardOk hdli.lab)) ?_
        rintro c₁ mv₁ ⟨hp1, hs1, -, hst1, hbd1, rfl⟩
        rw [hupd0] at hbd1
        have hstk : StkInv G M emb 0 [(0, ps, none)] :=
          .base ps hc.sz_pos
            (fun r hr => by
              simp only [ps, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hr
              rwa [hc.deg_eq 0 hc.sz_pos] at hr)
            (fun r hr hnr => by
              exfalso; apply hnr
              simp only [ps, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
                hc.deg_eq 0 hc.sz_pos]; exact hr)
        have hdfs := dpDFS_reaches (n := n) (2 * (∑ x : V, G.degree x - (resSet M).card) + 1)
          M emb nextLab labMap newCnt [(0, ps, none)] c₁ le_rfl hc (by rw [hbd1]; exact hdli)
          hstk ⟨_, rfl, by rw [hp1, hpos]⟩ hs1 hst1
        obtain ⟨k, hbk, hres⟩ := hdfs
        refine ⟨k, hbk, ?_⟩
        rcases hres with ⟨hd, hmv⟩ | ⟨M₁, emb₁, nl₁, lm₁, nc₁, hp2, hs2, hst2, hc₁, hdli₁, hsub₁, hsz₁, hemb₁, hnc₁, hdiff₁, hmv₁, hall₁⟩
        · left; exact ⟨hd, hbk k le_rfl, by simp only [List.length_singleton] at hmv; omega⟩
        · right
          refine ⟨M₁, emb₁, 0 :: doneX, nl₁, lm₁, nc₁, hp2, hs2, hst2, by simp, hc₁, hdli₁,
            hsub₁, hsz₁, hemb₁, hnc₁, hdiff₁, by simp at hmv₁; omega, fun h1 h2 => ?_⟩
          obtain ⟨ha, hb'⟩ := hall₁ h1 h2
          exact ⟨fun _ _ => ha (0, ps, none) (List.mem_cons_self ..), hb'⟩
      · refine detReaches_refl (labInv_boardOk hdli.lab) ?_
        right
        exact ⟨M, emb, doneX, nextLab, labMap, newCnt, hpos, hst, hstate, hcond, hc, hdli,
          Finset.Subset.refl _, le_rfl, fun _ _ => rfl, le_rfl, by omega, by simp,
          fun h1 h2 => ⟨fun hx hnx => absurd ⟨hx, hnx, h1, h2⟩ hcond, fun v hv1 hv2 => by omega⟩⟩
    refine detReaches_trans hstepA ?_
    rintro c₁ mv₁ (⟨hd, hbok1, hmv⟩ | ⟨M₁, emb₁, doneX₁, nl₁, lm₁, nc₁, hp1, hs1, hst1, hcond1, hc₁, hdli₁, hsub₁, hsz₁, hemb₁, hnc₁, hdiff₁, hmv₁, hall₁⟩)
    · refine detReaches_refl hbok1 (Or.inl ⟨hd, by simp; omega⟩)
    · have hact : (loneProto n B D).act (c₁.state 0) (viewOf (net G) c₁ 0) =
          (.cleanup M₁ M₁.tour, 0, .wait) := by
        rw [hst1]; simp only [loneProto, loneAct, viewOf]
        split_ifs; rfl
      refine detReaches_weaken (detReaches_wait hs1 hact (labInv_boardOk hdli₁.lab)
        (boardOk_update_zero (labInv_boardOk hdli₁.lab) _)) ?_
      rintro c₂ mv₂ ⟨hp2, hs2, -, hst2, hbd2, rfl⟩
      right
      refine ⟨M₁, emb₁, nc₁, by rw [hp2, hp1, hc₁.emb_zero], hs2, hst2, hc₁,
        by rw [hbd2]; exact boardOk_update_zero (labInv_boardOk hdli₁.lab) _, fun x hx => ?_,
        hsub₁, hsz₁, hemb₁, hnc₁, hdiff₁, hdli₁.new_le, by simp; omega, fun h1 h2 => ?_⟩
      · rw [hbd2] at hx
        by_cases hxp : x = c₁.pos 0
        · subst hxp; simp at hx
        · rw [Function.update_of_ne hxp] at hx
          obtain ⟨v, hv, hveq, -⟩ := hdli₁.sup_ok x hx
          exact ⟨v, hv, hveq⟩
      · obtain ⟨ha, hb'⟩ := hall₁ h1 h2
        refine ⟨fun u huX huD hmem => ?_, hb'⟩
        rcases hmem with rfl | ⟨p, hp⟩
        · exact ha huX huD
        · simp at hp
  | cons step0 rest ih =>
    rcases step0 with ⟨p, u'⟩
    intro curU M emb doneX nextLab labMap newCnt c₀ hval hcur hc hsz₀ hemb₀ hdli hpos hst hstate
    obtain ⟨_, hu', hp_deg₀, hnbr₀, hval_rest⟩ := hval
    have hcard_le : (resSet M).card ≤ ∑ x : V, G.degree x := resSet_card_le hc
    -- Step A: optionally run dpDFS at curU
    have hstepA : DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
        (c.status 0 = .dead ∧ BoardOk c.board (2 * B) ∧ mv ≤ 2 * (∑ x : V, G.degree x - (resSet M).card) + 1) ∨
        (∃ M₁ emb₁ doneX₁ nextLab₁ labMap₁ newCnt₁,
          c.pos 0 = emb₁ curU ∧ c.status 0 = .here ∧
          c.state 0 = .dpWalk M₁ ((p, u') :: rest) curU X doneX₁ nextLab₁ labMap₁ newCnt₁ ∧
          ¬(curU ∈ X ∧ curU ∉ doneX₁ ∧ M₁.sz < n - 1 ∧ newCnt₁ < B) ∧
          (∀ w, w ∈ doneX₁ → w ∈ doneX ∨ w = curU) ∧
          MapCorrect G h b M₁ emb₁ ∧
          DeepLabInv G M₁ emb₁ c.board nextLab₁ labMap₁ newCnt₁ B ∧
          resSet M ⊆ resSet M₁ ∧
          M.sz ≤ M₁.sz ∧ (∀ u < M.sz, emb₁ u = emb u) ∧
          newCnt ≤ newCnt₁ ∧ M₁.sz - M.sz = newCnt₁ - newCnt ∧
          mv ≤ 2 * ((resSet M₁).card - (resSet M).card) ∧
          (M₁.sz < n - 1 → newCnt₁ < B →
            (curU ∈ X → curU ∉ doneX → ∀ r : Fin D, r.val < G.degree (emb₁ curU) → M₁.isRes curU r = true) ∧
            (∀ v, M.sz ≤ v → v < M₁.sz → ∀ r : Fin D, r.val < G.degree (emb₁ v) → M₁.isRes v r = true)))) := by
      by_cases hcond : curU ∈ X ∧ curU ∉ doneX ∧ M.sz < n - 1 ∧ newCnt < B
      · set ps := (List.finRange D).filter (fun p' => decide (p'.val < M.degOf curU))
        have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
            (.dpDFS M ((p, u') :: rest) curU X (curU :: doneX) nextLab labMap newCnt [(curU, ps, none)],
              c₀.board (c₀.pos 0), .wait) := by
          rw [hstate]; simp only [loneProto, loneAct, viewOf, ps]
          split_ifs; rfl
        have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
          Function.update_eq_self _ _
        refine detReaches_trans (detReaches_wait hst hact (labInv_boardOk hdli.lab)
          (by rw [hupd0]; exact labInv_boardOk hdli.lab)) ?_
        rintro c₁ mv₁ ⟨hp1, hs1, -, hst1, hbd1, rfl⟩
        rw [hupd0] at hbd1
        have hcurM : curU < M.sz := lt_of_lt_of_le hcur hsz₀
        have hstk : StkInv G M emb curU [(curU, ps, none)] :=
          .base ps hcurM
            (fun r hr => by
              simp only [ps, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hr
              rwa [hc.deg_eq curU hcurM] at hr)
            (fun r hr hnr => by
              exfalso; apply hnr
              simp only [ps, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
                hc.deg_eq curU hcurM]; exact hr)
        have hdfs := dpDFS_reaches (n := n) (2 * (∑ x : V, G.degree x - (resSet M).card) + 1)
          M emb nextLab labMap newCnt [(curU, ps, none)] c₁ le_rfl hc (by rw [hbd1]; exact hdli)
          hstk ⟨_, rfl, by rw [hp1, hpos]⟩ hs1 hst1
        -- Keep BoardOk from DetReaches itself!
        obtain ⟨k, hbk, hres⟩ := hdfs
        refine ⟨k, hbk, ?_⟩
        rcases hres with ⟨hd, hmv⟩ | ⟨M₁, emb₁, nl₁, lm₁, nc₁, hp2, hs2, hst2, hc₁, hdli₁, hsub₁, hsz₁, hemb₁, hnc₁, hdiff₁, hmv₁, hall₁⟩
        · left; exact ⟨hd, hbk k le_rfl, by simp only [List.length_singleton] at hmv; omega⟩
        · right
          refine ⟨M₁, emb₁, curU :: doneX, nl₁, lm₁, nc₁, hp2, hs2, hst2, by simp,
            fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact Or.inr rfl; exact Or.inl hw,
            hc₁, hdli₁, hsub₁, hsz₁, hemb₁, hnc₁, hdiff₁, by simp at hmv₁; omega, fun h1 h2 => ?_⟩
          obtain ⟨ha, hb'⟩ := hall₁ h1 h2
          exact ⟨fun _ _ => ha (curU, ps, none) (List.mem_cons_self ..), hb'⟩
      · refine detReaches_refl (labInv_boardOk hdli.lab) ?_
        right
        exact ⟨M, emb, doneX, nextLab, labMap, newCnt, hpos, hst, hstate, hcond,
          fun _ h => Or.inl h, hc, hdli, Finset.Subset.refl _, le_rfl, fun _ _ => rfl, le_rfl,
          by omega, by simp,
          fun h1 h2 => ⟨fun hx hnx => absurd ⟨hx, hnx, h1, h2⟩ hcond, fun v hv1 hv2 => by omega⟩⟩
    refine detReaches_trans hstepA ?_
    rintro c₁ mv₁ (⟨hd, hbok1, hmv⟩ | ⟨M₁, emb₁, doneX₁, nl₁, lm₁, nc₁, hp1, hs1, hst1, hcond1, hdx1, hc₁, hdli₁, hsub₁, hsz₁, hemb₁, hnc₁, hdiff₁, hmv₁, hall₁⟩)
    · refine detReaches_refl hbok1 (Or.inl ⟨hd, by simp; omega⟩)
    · have hp_deg₁ : p.val < G.degree (emb₁ curU) := by
        rw [hemb₁ curU (lt_of_lt_of_le hcur hsz₀), hemb₀ curU hcur]; exact hp_deg₀
      have hnbr₁ : G.nbr (emb₁ curU) p = emb₁ u' := by
        rw [hemb₁ curU (lt_of_lt_of_le hcur hsz₀), hemb₀ curU hcur,
          hemb₁ u' (lt_of_lt_of_le hu' hsz₀), hemb₀ u' hu']; exact hnbr₀
      have hact : (loneProto n B D).act (c₁.state 0) (viewOf (net G) c₁ 0) =
          (.dpWalk M₁ rest u' X doneX₁ nl₁ lm₁ nc₁, c₁.board (c₁.pos 0), .go p) := by
        rw [hst1]; simp only [loneProto, loneAct, viewOf]
        split_ifs; rfl
      have hupd1 : Function.update c₁.board (c₁.pos 0) (c₁.board (c₁.pos 0)) = c₁.board :=
        Function.update_eq_self _ _
      have hgo := detReaches_go (b := b) hs1 (by rw [hp1]; exact hp_deg₁) hact
        (labInv_boardOk hdli₁.lab) (by rw [hupd1]; exact labInv_boardOk hdli₁.lab)
      refine detReaches_trans hgo ?_
      rintro c₂ mv₂ ⟨rfl, hbd2, hcase2⟩
      rw [hupd1] at hbd2
      rcases hcase2 with ⟨hnb, -⟩ | ⟨-, hp2, hs2, -, hst2⟩
      · rw [hp1] at hnb; exact absurd (hnbr₁.symm.trans hnb) (hc₁.emb_ne_b u' (lt_of_lt_of_le hu' (hsz₀.trans hsz₁)))
      · rw [hp1] at hp2; change c₂.pos 0 = G.nbr (emb₁ curU) p at hp2; rw [hnbr₁] at hp2
        have hrec := ih u' M₁ emb₁ doneX₁ nl₁ lm₁ nc₁ c₂ hval_rest hu' hc₁ (hsz₀.trans hsz₁)
          (fun w hw => (hemb₁ w (lt_of_lt_of_le hw hsz₀)).trans (hemb₀ w hw))
          (by rw [hbd2]; exact hdli₁) hp2 hs2 hst2
        refine detReaches_weaken hrec ?_
        rintro c₃ mv₃ (⟨hd, hmv⟩ | ⟨M', emb', nc', hp3, hs3, hst3, hc', hbok3, hsup3, hsub', hsz', hemb', hnc', hdiff', hncB, hmv', hall'⟩)
        · left
          have hcard_m1 := Finset.card_le_card hsub₁
          have hcard_m1_le := resSet_card_le hc₁
          refine ⟨hd, ?_⟩
          simp only [List.length_cons] at hmv ⊢
          clear * - hcard_m1 hcard_m1_le hmv₁ hmv; omega
        · right
          have hcard_m1 := Finset.card_le_card hsub₁
          have hcard_m' := Finset.card_le_card hsub'
          refine ⟨M', emb', nc', hp3, hs3, hst3, hc', hbok3, hsup3, hsub₁.trans hsub',
            hsz₁.trans hsz', fun w hw => (hemb' w (lt_of_lt_of_le hw hsz₁)).trans (hemb₁ w hw),
            hnc₁.trans hnc', by omega, hncB, ?_, fun h1 h2 => ?_⟩
          · simp only [List.length_cons] at hmv' ⊢
            clear * - hcard_m1 hcard_m' hmv₁ hmv'; omega
          · obtain ⟨ha', hb'⟩ := hall' h1 h2
            obtain ⟨ha₁, hb₁⟩ := hall₁ (lt_of_le_of_lt hsz' h1) (lt_of_le_of_lt hnc' h2)
            refine ⟨fun u huX huD hmem r hr => ?_, fun v hv1 hv2 r hr => ?_⟩
            · by_cases hu_eq : u = curU
              · subst hu_eq
                rw [hemb' u (lt_of_lt_of_le hcur (hsz₀.trans hsz₁))] at hr
                exact (mem_resSet_iff M' u r).mp (hsub' ((mem_resSet_iff M₁ u r).mpr (ha₁ huX huD r hr)))
              · have huD1 : u ∉ doneX₁ := fun hm => by
                  rcases hdx1 u hm with h | h
                  · exact huD h
                  · exact hu_eq h
                rcases hmem with rfl | ⟨p', hp'⟩
                · exact absurd rfl hu_eq
                · rcases List.mem_cons.mp hp' with heq | hp'
                  · exact ha' u huX huD1 (Or.inl (Prod.mk.inj heq).2) r hr
                  · exact ha' u huX huD1 (Or.inr ⟨p', hp'⟩) r hr
            · by_cases hvm : v < M₁.sz
              · rw [hemb' v hvm] at hr
                exact (mem_resSet_iff M' v r).mp (hsub' ((mem_resSet_iff M₁ v r).mpr (hb₁ v hv1 hvm r hr)))
              · exact hb' v (by omega) hv2 r hr

end DetHoare

end MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs
