module

public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.TokensLargeLone

@[expose] public section

/-!
# Black hole search, `tokens`, large graphs: the protocol of the team

A lemma file of the family (hub task 6155): it proves no generated row. The specification of the lone explorer, then the protocol of the secretary and the workers: handshake at the home node, digits, codings, and the projection of Phase 2.

The protocol is **not** the one of [Balamohan2016Tokens] Thm 4 (p. 179), whose agents know `m`; it is
our own, with `d + 2` agents (a secretary at the home node and `d + 1` workers). Nothing here says that
`d + 1` agents are insufficient.

| source | Lean name | status |
|---|---|---|
| (own) the lone explorer completes its map and covers | `loneProto_spec` | PROVED |
| (own) a worker in Phase 2 is a lone explorer | `phase2_proj` | PROVED |
| (own) at most `d` workers die in Phase 1 | `at_most_d_dead_p1` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

section DetHoare
open Classical

/-- `M.unres` has no duplicates. -/
lemma unres_nodup {D : ℕ} (M : GMap D) : M.unres.Nodup := by
  unfold GMap.unres
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => (Prod.mk.inj h).2) ?_
    exact (List.nodup_finRange D).filter _
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro a b _ _ hab
    dsimp only [Function.onFun]
    rw [List.disjoint_iff_ne]
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    intro heq; exact hab (Prod.mk.inj heq).1

/-- Main round-by-round theorem for `loneProto`: starting at `roundStart M` at `h` with a clean
board, reaches `.dead` or `.done out` with `CoversSafe`, bounded by the potential. -/
lemma roundStart_reaches {V : Type*} [Fintype V] {B D : ℕ}
    {G : PortGraph V D} {h b : V} (h2 : TwoConnected G)
    (hB1 : 1 ≤ B) (hBn : B ≤ Fintype.card V) :
    let n := Fintype.card V
    ∀ K (M : GMap D) (emb : ℕ → V) (c₀ : Config V (LoneState D) ℕ D 1),
      (∑ x : V, G.degree x - (resSet M).card) + (n - M.sz) ≤ K →
      MapCorrect G h b M emb →
      c₀.pos 0 = h → c₀.status 0 = .here →
      c₀.state 0 = .roundStart M →
      (∀ x, c₀.board x = 0) →
      DetReaches (net G) b (loneProto n B D) (2 * B) c₀ (fun c mv =>
        (c.status 0 = .dead ∨ ∃ out, c.status 0 = .done out ∧ CoversSafe (net G) b (c.pos 0) out) ∧
        B * mv ≤ 6 * n * ((∑ x : V, G.degree x - (resSet M).card) + (n - M.sz)) +
          2 * B * (∑ x : V, G.degree x - (resSet M).card) + 8 * B * n) := by
  intro n K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro M emb c₀ hK hc hpos hst hstate hbd0
    have hn3 : 3 ≤ n := h2.1
    have hcard_le : (resSet M).card ≤ ∑ x : V, G.degree x := resSet_card_le hc
    have hsz_le_n : M.sz ≤ n - 1 := by
      let S : Finset V := (Finset.univ : Finset (Fin M.sz)).image (fun i => emb i.val)
      have hSsub : S ⊆ Finset.univ.erase b := by
        intro x hx
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Finset.mem_erase.mpr ⟨hc.emb_ne_b i.val i.isLt, Finset.mem_univ _⟩
      have hScard : S.card = M.sz := by
        rw [Finset.card_image_of_injective _ (fun i j hij => Fin.ext (hc.emb_inj i.val i.isLt j.val j.isLt hij)),
          Finset.card_fin]
      have herase : (Finset.univ.erase b : Finset V).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
      have := Finset.card_le_card hSsub
      omega
    have hlab0 : LabInv c₀.board 0 (2 * B) := by
      have hfeq : c₀.board = fun _ => 0 := funext hbd0
      rw [hfeq]; exact labInv_zero (2 * B)
    have hupd0 : Function.update c₀.board (c₀.pos 0) (c₀.board (c₀.pos 0)) = c₀.board :=
      Function.update_eq_self _ _
    by_cases hdone : n - 1 ≤ M.sz
    · -- Done: stop with M.tourPorts!
      have hsz_eq : M.sz = n - 1 := by omega
      have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
          (.roundStart M, c₀.board (c₀.pos 0), .stop M.tourPorts) := by
        rw [hstate]; simp only [loneProto, loneAct, viewOf, hdone, ↓reduceIte]
      refine detReaches_weaken (detReaches_stop hst hact (labInv_boardOk hlab0)
        (by rw [hupd0]; exact labInv_boardOk hlab0)) ?_
      rintro c mv ⟨hp, hs, rfl⟩
      exact ⟨Or.inr ⟨M.tourPorts, hs, by rw [hp, hpos]; exact coversSafe_of_sz hc hsz_eq⟩, by simp⟩
    · -- Not done: shallow or deep round
      set un := M.unres
      set X := (un.map Prod.fst).dedup
      by_cases hsh : B < X.length
      · -- SHALLOW ROUND
        set batch := un.take B
        set ports0 := (batch.filter (fun e => decide (e.1 = 0))).map Prod.snd
        set batchRest := batch.filter (fun e => !decide (e.1 = 0))
        have hun_len : B ≤ un.length := by
          have h1 : X.length ≤ (un.map Prod.fst).length := List.Sublist.length_le (List.dedup_sublist _)
          rw [List.length_map] at h1; omega
        have hbatch_len : batch.length = B := by simp [batch, hun_len]
        have hbatch_nodup : batch.Nodup := (unres_nodup M).take
        have hsplit_len : ports0.length + batchRest.length = B := by
          have hgen : ∀ l : List (ℕ × Fin D),
              (l.filter (fun e => decide (e.1 = 0))).length +
              (l.filter (fun e => !decide (e.1 = 0))).length = l.length := by
            intro l; induction l with | nil => simp | cons e es ihes =>
              simp only [List.filter_cons]; by_cases he : e.1 = 0 <;> simp [he] <;> omega
          simpa [ports0, batchRest, hbatch_len] using hgen batch
        have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
            (.shWalk M M.tour 0 batchRest ports0 0 [] [], c₀.board (c₀.pos 0), .wait) := by
          rw [hstate]; simp only [loneProto, loneAct, viewOf, hdone, ↓reduceIte, un, X, hsh,
            batch, ports0, batchRest]
        refine detReaches_trans (detReaches_wait hst hact (labInv_boardOk hlab0)
          (by rw [hupd0]; exact labInv_boardOk hlab0)) ?_
        rintro c₁ mv₁ ⟨hp1, hs1, -, hst1, hbd1, rfl⟩
        rw [hupd0] at hbd1
        have hbatch_mem : ∀ e ∈ batch, e.1 < M.sz ∧ e.2.val < G.degree (emb e.1) ∧ e ∉ resSet M := by
          intro e he
          have he' : e ∈ M.unres := List.mem_of_mem_take he
          simp only [GMap.unres, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at he'
          obtain ⟨u, hu, p, ⟨hp, hnr⟩, rfl⟩ := he'
          refine ⟨hu, by rwa [← hc.deg_eq u hu], fun hm => ?_⟩
          have := (mem_resSet_iff M u p).mp hm; rw [hnr] at this; cases this
        have hph0 : ∀ r ∈ ports0, r.val < G.degree (emb 0) := by
          intro r hr
          simp only [ports0, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
          obtain ⟨e, ⟨he, he0⟩, rfl⟩ := hr
          have := (hbatch_mem e he).2.1; rwa [he0] at this
        have hbl0 : ∀ e ∈ batchRest, e.1 < M.sz ∧ e.2.val < G.degree (emb e.1) ∧ ∃ p, (p, e.1) ∈ M.tour := by
          intro e he
          simp only [batchRest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
          obtain ⟨he_in, hne0⟩ := he
          obtain ⟨hu, hp, -⟩ := hbatch_mem e he_in
          rcases tour_visits hc e.1 hu with h0 | ⟨p, hp'⟩
          · exact absurd h0 hne0
          · exact ⟨hu, hp, p, hp'⟩
        have hshw := shWalk_reaches (n := n) hc M.tour ports0 0 batchRest 0 [] [] c₁
          (by rw [hp1, hpos, hc.emb_zero]) hs1 hst1 (tour_valid hc) hc.sz_pos
          (by rw [hbd1]; exact hlab0) (by omega) hph0 hbl0 (by simp)
          (fun x hx => by rw [hbd1, hbd0] at hx; exact absurd rfl hx) (by simp)
          (fun x hx => by rw [hbd1, hbd0] at hx; exact absurd rfl hx)
        have htour_len : M.tour.length = 2 * (M.sz - 1) := tour_length hc
        obtain ⟨k₁, hbk₁, hres₁⟩ := hshw
        have hshw' : DetReaches (net G) b (loneProto n B D) (2 * B) c₁ (fun c mv =>
            BoardOk c.board (2 * B) ∧
            ((c.status 0 = .dead ∧ mv ≤ M.tour.length + 2 * (ports0.length + batchRest.length)) ∨
             (∃ nextLab' dg' tgt',
               c.pos 0 = h ∧ c.status 0 = .here ∧
               c.state 0 = .shScan M M.tour 0 dg' tgt' [] ∧
               mv = M.tour.length + 2 * (ports0.length + batchRest.length) ∧
               LabInv c.board nextLab' (2 * B) ∧ nextLab' ≤ B ∧
               (∀ x, c.board x ≠ 0 → dg'.lookup (c.board x) = some (G.degree x)) ∧
               (∀ t ∈ tgt', t.1.1 < M.sz ∧ t.1.2.val < G.degree (emb t.1.1) ∧
                 G.nbr (emb t.1.1) t.1.2 ≠ b ∧
                 t.2.1 ≠ 0 ∧ c.board (G.nbr (emb t.1.1) t.1.2) = t.2.1 ∧
                 G.rev (emb t.1.1) t.1.2 = t.2.2) ∧
               (∀ x, c.board x ≠ 0 → ∃ t ∈ tgt', G.nbr (emb t.1.1) t.1.2 = x) ∧
               (∀ e ∈ ([] : List ((ℕ × Fin D) × ℕ × Fin D)).map Prod.fst, e ∈ tgt'.map Prod.fst) ∧
               (∀ r ∈ ports0, (0, r) ∈ tgt'.map Prod.fst) ∧
               (∀ e ∈ batchRest, e ∈ tgt'.map Prod.fst)))) :=
          ⟨k₁, hbk₁, hbk₁ k₁ le_rfl, hres₁⟩
        refine detReaches_trans hshw' ?_
        rintro c₂ mv₂ ⟨hbok2, (⟨hd, hmv2⟩ | ⟨nl', dg', tgt', hp2, hs2, hst2, hmv2, hlab2, hnl2, hdgl2, htgt2, hsup2, -, hsub_p0, hsub_br⟩)⟩
        · refine detReaches_refl hbok2 ⟨Or.inl hd, ?_⟩
          have : mv₂ ≤ 4 * n := by omega
          nlinarith
        · have hscan := shScan_reaches (n := n) hc M.tour 0 [] c₂ (by rw [hp2, hc.emb_zero]) hs2 hst2
            (tour_valid hc) hc.sz_pos hlab2 hdgl2 htgt2 hsup2 (by simp)
            (fun u hu _ => by rcases tour_visits hc u hu with rfl | ⟨p, hp⟩; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr ⟨p, hp⟩))
          refine detReaches_trans hscan ?_
          rintro c₃ mv₃ ⟨M', emb', hp3, hs3, hst3, hmv3, hc', hsub', hsz_mono, hmem', hbok3, hsup3⟩
          have hcln := cleanup_reaches (n := n) hc' M'.tour 0 c₃ (by rw [hp3, hc'.emb_zero]) hs3 hst3
            (tour_valid hc') hbok3
          refine detReaches_trans hcln ?_
          rintro c₄ mv₄ ⟨hp4, hs4, hst4, hmv4, hbd4⟩
          have hbd4_zero : ∀ x, c₄.board x = 0 := by
            intro x
            by_contra hx
            obtain ⟨hx3, hx0, hxt⟩ := hbd4 x hx
            obtain ⟨v, hv, rfl⟩ := hsup3 x hx3
            rcases tour_visits hc' v hv with rfl | ⟨p, hp⟩
            · exact hx0 rfl
            · exact hxt p v hp rfl
          -- Show (resSet M').card ≥ (resSet M).card + B
          have hbatch_sub : batch.toFinset ⊆ resSet M' \ resSet M := by
            intro e he
            have heb : e ∈ batch := List.mem_toFinset.mp he
            refine Finset.mem_sdiff.mpr ⟨?_, (hbatch_mem e heb).2.2⟩
            have he_tgt : e ∈ tgt'.map Prod.fst := by
              rcases e with ⟨e1, e2⟩
              by_cases he0 : e1 = 0
              · subst he0
                have hr : e2 ∈ ports0 := by
                  simp only [ports0, List.mem_map, List.mem_filter, decide_eq_true_eq]
                  exact ⟨(0, e2), ⟨heb, rfl⟩, rfl⟩
                exact hsub_p0 e2 hr
              · have hb : (e1, e2) ∈ batchRest := by
                  simp only [batchRest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
                  exact ⟨heb, he0⟩
                exact hsub_br (e1, e2) hb
            simp only [List.mem_map] at he_tgt
            obtain ⟨t, ht, rfl⟩ := he_tgt
            exact hmem' t ht
          have hcard_gain : (resSet M).card + B ≤ (resSet M').card := by
            have h1 : batch.toFinset.card ≤ (resSet M' \ resSet M).card := Finset.card_le_card hbatch_sub
            rw [List.toFinset_card_of_nodup hbatch_nodup, hbatch_len,
              Finset.card_sdiff_of_subset hsub'] at h1
            have := Finset.card_le_card hsub'
            omega
          have hcard_m'_le : (resSet M').card ≤ ∑ x : V, G.degree x := resSet_card_le hc'
          have hsz'_le : M'.sz ≤ n - 1 := by
            let S : Finset V := (Finset.univ : Finset (Fin M'.sz)).image (fun i => emb' i.val)
            have hSsub : S ⊆ Finset.univ.erase b := by
              intro x hx; simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
              obtain ⟨i, rfl⟩ := hx; exact Finset.mem_erase.mpr ⟨hc'.emb_ne_b i.val i.isLt, Finset.mem_univ _⟩
            have hScard : S.card = M'.sz := by
              rw [Finset.card_image_of_injective _ (fun i j hij => Fin.ext (hc'.emb_inj i.val i.isLt j.val j.isLt hij)),
                Finset.card_fin]
            have herase : (Finset.univ.erase b : Finset V).card = n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
            have := Finset.card_le_card hSsub; omega
          have htour'_len : M'.tour.length = 2 * (M'.sz - 1) := tour_length hc'
          have hK' : (∑ x : V, G.degree x - (resSet M').card) + (n - M'.sz) < K := by
            clear * - hcard_gain hcard_m'_le hsz_mono hK hB1; omega
          have hrec := ih _ hK' M' emb' c₄ le_rfl hc' hp4 hs4 hst4 hbd4_zero
          refine detReaches_weaken hrec ?_
          rintro c₅ mv₅ ⟨hterm5, hmv5⟩
          refine ⟨hterm5, ?_⟩
          have hmv_round : 0 + mv₂ + mv₃ + mv₄ ≤ 6 * n + 2 * B := by
            clear * - hmv2 hmv3 hmv4 htour_len htour'_len hsplit_len hsz_le_n hsz'_le; omega
          have hΔR : B + (∑ x : V, G.degree x - (resSet M').card) ≤
              ∑ x : V, G.degree x - (resSet M).card := by
            clear * - hcard_gain hcard_m'_le; omega
          have hsub_S : n - M'.sz ≤ n - M.sz := by
            clear * - hsz_mono; omega
          clear * - hmv5 hmv_round hΔR hsub_S hB1
          nlinarith
      · -- DEEP ROUND
        push Not at hsh
        have hact : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
            (.dpLabel M M.tour 0 X 0 [], c₀.board (c₀.pos 0), .wait) := by
          rw [hstate]; simp only [loneProto, loneAct, viewOf, hdone, ↓reduceIte, un, X]
          split_ifs with hlt
          · exact absurd hlt (by dsimp only [X, un] at hsh; omega)
          · rfl
        refine detReaches_trans (detReaches_wait hst hact (labInv_boardOk hlab0)
          (by rw [hupd0]; exact labInv_boardOk hlab0)) ?_
        rintro c₁ mv₁ ⟨hp1, hs1, -, hst1, hbd1, rfl⟩
        rw [hupd0] at hbd1
        have hX_unres : ∀ u < M.sz, ∀ p : Fin D, p.val < G.degree (emb u) → M.isRes u p = false → u ∈ X := by
          intro u hu p hp hnr
          simp only [X, List.mem_dedup, List.mem_map, un, GMap.unres, List.mem_flatMap,
            List.mem_range, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true']
          exact ⟨(u, p), ⟨u, hu, p, ⟨by rw [hc.deg_eq u hu]; exact hp, hnr⟩, rfl⟩, rfl⟩
        have hX_sub : ∀ u ∈ X, u < M.sz := by
          intro u hu
          simp only [X, List.mem_dedup, List.mem_map, un, GMap.unres, List.mem_flatMap,
            List.mem_range, List.mem_filter, List.mem_finRange, true_and] at hu
          obtain ⟨_, ⟨u', hu', _, -, rfl⟩, rfl⟩ := hu
          exact hu'
        have hdpl := dpLabel_reaches (n := n) hc hsh hX_sub hX_unres M.tour 0 0 [] c₁
          (by rw [hp1, hpos, hc.emb_zero]) hs1 hst1 (tour_valid hc) hc.sz_pos
          (by rw [hbd1]; exact hlab0)
          (by symm; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ hx => hx (by rw [hbd1, hbd0])))
          (fun x hx => by rw [hbd1, hbd0] at hx; exact absurd rfl hx) (by simp)
          (fun u huX => by
            rcases tour_visits hc u (hX_sub u huX) with rfl | ⟨p, hp⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨p, hp⟩))
        refine detReaches_trans hdpl ?_
        rintro c₂ mv₂ ⟨nl2, lm2, hp2, hs2, hst2, hmv2, hdli2⟩
        have hdpw := dpWalk_reaches (n := n) hc M.tour 0 M emb [] nl2 lm2 0 c₂
          (tour_valid hc) hc.sz_pos hc le_rfl (fun _ _ => rfl) hdli2
          (by rw [hp2, hc.emb_zero]) hs2 hst2
        obtain ⟨k₂, hbk₂, hres₂⟩ := hdpw
        have hdpw' : DetReaches (net G) b (loneProto n B D) (2 * B) c₂ (fun c mv =>
            BoardOk c.board (2 * B) ∧
            ((c.status 0 = .dead ∧ mv ≤ M.tour.length + 2 * (∑ x : V, G.degree x - (resSet M).card) + 1) ∨
             (∃ M' emb' newCnt',
               c.pos 0 = h ∧ c.status 0 = .here ∧
               c.state 0 = .cleanup M' M'.tour ∧
               MapCorrect G h b M' emb' ∧
               BoardOk c.board (2 * B) ∧
               (∀ x, c.board x ≠ 0 → ∃ v < M'.sz, emb' v = x) ∧
               resSet M ⊆ resSet M' ∧
               M.sz ≤ M'.sz ∧ (∀ u < M.sz, emb' u = emb u) ∧
               0 ≤ newCnt' ∧ M'.sz - M.sz = newCnt' - 0 ∧ newCnt' ≤ B ∧
               mv ≤ M.tour.length + 2 * ((resSet M').card - (resSet M).card) ∧
               (M'.sz < n - 1 → newCnt' < B →
                 (∀ u ∈ X, u ∉ ([] : List ℕ) → (u = 0 ∨ ∃ p, (p, u) ∈ M.tour) →
                   ∀ r : Fin D, r.val < G.degree (emb' u) → M'.isRes u r = true) ∧
                 (∀ v, M.sz ≤ v → v < M'.sz →
                   ∀ r : Fin D, r.val < G.degree (emb' v) → M'.isRes v r = true))))) :=
          ⟨k₂, hbk₂, hbk₂ k₂ le_rfl, hres₂⟩
        refine detReaches_trans hdpw' ?_
        rintro c₃ mv₃ ⟨hbok3, (⟨hd, hmv3⟩ | ⟨M', emb', nc', hp3, hs3, hst3, hc', hbok3', hsup3, hsub', hsz', hemb', -, hdiff', hncB, hmv3, hall3⟩)⟩
        · refine detReaches_refl hbok3 ⟨Or.inl hd, ?_⟩
          have htour_len : M.tour.length = 2 * (M.sz - 1) := tour_length hc
          have : 0 + mv₂ + mv₃ ≤ 5 * n + 2 * (∑ x : V, G.degree x - (resSet M).card) := by omega
          nlinarith
        · have hcln := cleanup_reaches (n := n) hc' M'.tour 0 c₃ (by rw [hp3, hc'.emb_zero]) hs3 hst3
            (tour_valid hc') hbok3'
          refine detReaches_trans hcln ?_
          rintro c₄ mv₄ ⟨hp4, hs4, hst4, hmv4, hbd4⟩
          have hbd4_zero : ∀ x, c₄.board x = 0 := by
            intro x
            by_contra hx
            obtain ⟨hx3, hx0, hxt⟩ := hbd4 x hx
            obtain ⟨v, hv, rfl⟩ := hsup3 x hx3
            rcases tour_visits hc' v hv with rfl | ⟨p, hp⟩
            · exact hx0 rfl
            · exact hxt p v hp rfl
          have htour_len : M.tour.length = 2 * (M.sz - 1) := tour_length hc
          have htour'_len : M'.tour.length = 2 * (M'.sz - 1) := tour_length hc'
          have hcard_m' := Finset.card_le_card hsub'
          have hcard_m'_le := resSet_card_le hc'
          have hsz'_le : M'.sz ≤ n - 1 := by
            let S : Finset V := (Finset.univ : Finset (Fin M'.sz)).image (fun i => emb' i.val)
            have hSsub : S ⊆ Finset.univ.erase b := by
              intro x hx; simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx
              obtain ⟨i, rfl⟩ := hx; exact Finset.mem_erase.mpr ⟨hc'.emb_ne_b i.val i.isLt, Finset.mem_univ _⟩
            have hScard : S.card = M'.sz := by
              rw [Finset.card_image_of_injective _ (fun i j hij => Fin.ext (hc'.emb_inj i.val i.isLt j.val j.isLt hij)),
                Finset.card_fin]
            have herase : (Finset.univ.erase b : Finset V).card = n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
            have := Finset.card_le_card hSsub; omega
          by_cases hdone' : n - 1 ≤ M'.sz
          · -- Next step stops immediately with 0 moves!
            have hsz'_eq : M'.sz = n - 1 := by omega
            have hlab4 : LabInv c₄.board 0 (2 * B) := by
              have hfeq : c₄.board = fun _ => 0 := funext hbd4_zero
              rw [hfeq]; exact labInv_zero (2 * B)
            have hupd4 : Function.update c₄.board (c₄.pos 0) (c₄.board (c₄.pos 0)) = c₄.board :=
              Function.update_eq_self _ _
            have hact4 : (loneProto n B D).act (c₄.state 0) (viewOf (net G) c₄ 0) =
                (.roundStart M', c₄.board (c₄.pos 0), .stop M'.tourPorts) := by
              rw [hst4]; simp only [loneProto, loneAct, viewOf, hdone', ↓reduceIte]
            refine detReaches_weaken (detReaches_stop hs4 hact4 (labInv_boardOk hlab4)
              (by rw [hupd4]; exact labInv_boardOk hlab4)) ?_
            rintro c₅ mv₅ ⟨hp5, hs5, rfl⟩
            refine ⟨Or.inr ⟨M'.tourPorts, hs5, by rw [hp5, hp4]; exact coversSafe_of_sz hc' hsz'_eq⟩, ?_⟩
            have h1 : 0 + mv₂ + mv₃ + mv₄ + 0 ≤ 6 * n + 2 * ((resSet M').card - (resSet M).card) := by
              clear * - hmv2 hmv3 hmv4 htour_len htour'_len hsz_le_n hsz'_le; omega
            have h2 : (resSet M').card - (resSet M).card ≤ ∑ x : V, G.degree x - (resSet M).card := by
              clear * - hcard_m' hcard_m'_le; omega
            clear * - h1 h2 hB1; nlinarith
          · -- Not done yet: must have nc' = B!
            have hnc_eq : nc' = B := by
              by_contra hne
              have hlt : nc' < B := by clear * - hncB hne; omega
              obtain ⟨ha, hb'⟩ := hall3 (by clear * - hdone'; omega) hlt
              obtain ⟨u, p, hmem_un, -, -⟩ := exists_unres_safe_edge hc' h2 (by clear * - hdone'; omega)
              simp only [GMap.unres, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
                List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmem_un
              obtain ⟨u0, hu0, p0, ⟨hp0, hnr0⟩, heq⟩ := hmem_un
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              rw [hc'.deg_eq u0 hu0] at hp0
              by_cases hum : u0 < M.sz
              · by_cases hres_old : M.isRes u0 p0 = true
                · have := (mem_resSet_iff M' u0 p0).mp (hsub' ((mem_resSet_iff M u0 p0).mpr hres_old))
                  rw [hnr0] at this; cases this
                · have hres_f : M.isRes u0 p0 = false := Bool.eq_false_iff.mpr hres_old
                  have huX : u0 ∈ X := hX_unres u0 hum p0 (by rw [← hemb' u0 hum]; exact hp0) hres_f
                  have hvis : u0 = 0 ∨ ∃ p', (p', u0) ∈ M.tour := tour_visits hc u0 hum
                  have := ha u0 huX (by simp) hvis p0 hp0
                  rw [hnr0] at this; cases this
              · have := hb' u0 (by omega) hu0 p0 hp0
                rw [hnr0] at this; cases this
            have hK' : (∑ x : V, G.degree x - (resSet M').card) + (n - M'.sz) < K := by
              clear * - hcard_m' hcard_m'_le hsz' hdiff' hnc_eq hsz'_le hK hB1; omega
            have hrec := ih _ hK' M' emb' c₄ le_rfl hc' hp4 hs4 hst4 hbd4_zero
            refine detReaches_weaken hrec ?_
            rintro c₅ mv₅ ⟨hterm5, hmv5⟩
            refine ⟨hterm5, ?_⟩
            have hmv_round : 0 + mv₂ + mv₃ + mv₄ ≤ 6 * n + 2 * ((resSet M').card - (resSet M).card) := by
              clear * - hmv2 hmv3 hmv4 htour_len htour'_len hsz_le_n hsz'_le; omega
            have hΔS : B + (n - M'.sz) = n - M.sz := by
              clear * - hsz' hdiff' hnc_eq hsz'_le; omega
            have hΔR : ((resSet M').card - (resSet M).card) + (∑ x : V, G.degree x - (resSet M').card) =
                ∑ x : V, G.degree x - (resSet M).card := by
              clear * - hcard_m' hcard_m'_le; omega
            clear * - hmv5 hmv_round hΔS hΔR hB1
            nlinarith

/-- **Phase 2 (`loneProto`) specification**: on any simple 2-connected graph `G` with `n = |V|`,
`h ≠ b`, `1 ≤ B ≤ n`, the 1-agent lone explorer `loneProto n B D`:
1. keeps every node's label `≤ 2 * B` and at most `2 * B` nodes nonzero at every step;
2. makes `mv` moves with `B * mv ≤ 6 * n * (E + n) + 2 * B * E + 8 * B * n` (`E = ∑ deg`);
3. in every fair execution, either dies at `b` or terminates with `CoversSafe`. -/
theorem loneProto_spec {V : Type*} [Fintype V] {B D : ℕ}
    {G : PortGraph V D} {h b : V} (h2 : TwoConnected G) (hhb : h ≠ b)
    (hB1 : 1 ≤ B) (hBn : B ≤ Fintype.card V) :
    let n := Fintype.card V
    let E := ∑ x : V, G.degree x
    (∀ (σ : ℕ → Fin 1 × Bool) T,
      BoardOk (run (net G) b h (loneProto n B D) σ T).board (2 * B) ∧
      B * movesBefore (net G) b h (loneProto n B D) σ T ≤ 6 * n * (E + n) + 2 * B * E + 8 * B * n) ∧
    (∀ (σ : ℕ → Fin 1 × Bool), Fair σ → ∃ T,
      (run (net G) b h (loneProto n B D) σ T).status (0 : Fin 1) = .dead ∨
      ∃ out, (run (net G) b h (loneProto n B D) σ T).status (0 : Fin 1) = .done out ∧
        CoversSafe (net G) b ((run (net G) b h (loneProto n B D) σ T).pos (0 : Fin 1)) out) := by
  intro n E
  have hreach : DetReaches (net G) b (loneProto n B D) (2 * B)
      (Papers.BlackHoleModel.init (loneProto n B D) h) (fun c mv =>
        (c.status 0 = .dead ∨ ∃ out, c.status 0 = .done out ∧ CoversSafe (net G) b (c.pos 0) out) ∧
        mv ≤ (6 * n * (E + n) + 2 * B * E + 8 * B * n) / B) := by
    set c₀ := Papers.BlackHoleModel.init (k := 1) (loneProto n B D) h
    have hlab0 : LabInv c₀.board 0 (2 * B) := labInv_zero (2 * B)
    have hact0 : (loneProto n B D).act (c₀.state 0) (viewOf (net G) c₀ 0) =
        (.roundStart (GMap.init (G.degree h)), 0, .wait) := by
      simp [c₀, Papers.BlackHoleModel.init, loneProto, loneAct, viewOf, net]
    have hupd0 : Function.update c₀.board (c₀.pos 0) 0 = c₀.board := by
      funext x; by_cases hx : x = c₀.pos 0 <;> simp [hx, c₀, Papers.BlackHoleModel.init, loneProto]
    refine detReaches_trans (detReaches_wait rfl hact0 (labInv_boardOk hlab0)
      (by rw [hupd0]; exact labInv_boardOk hlab0)) ?_
    rintro c₁ mv₁ ⟨hp1, hs1, -, hst1, hbd1, rfl⟩
    rw [hupd0] at hbd1
    have hc0 : MapCorrect G h b (GMap.init (G.degree h)) (fun _ => h) := mapCorrect_init G h b hhb
    have hrs := roundStart_reaches h2 hB1 hBn (E + n) (GMap.init (G.degree h)) (fun _ => h) c₁
      (by omega) hc0 hp1 hs1 hst1 (fun x => by rw [hbd1]; rfl)
    refine detReaches_weaken hrs ?_
    rintro c₂ mv₂ ⟨hterm, hmv⟩
    refine ⟨hterm, ?_⟩
    have hle1 : B * mv₂ ≤ 6 * n * (E + n) + 2 * B * E + 8 * B * n := by
      have : (E - (resSet (GMap.init (D := D) (G.degree h))).card) +
          (n - (GMap.init (D := D) (G.degree h)).sz) ≤ E + n := by omega
      have : E - (resSet (GMap.init (D := D) (G.degree h))).card ≤ E := Nat.sub_le _ _
      nlinarith
    exact (Nat.le_div_iff_mul_le hB1).mpr (by simpa [Nat.zero_add, Nat.mul_comm] using hle1)
  obtain ⟨h1, h2'⟩ := detReaches_to_run hreach
  refine ⟨fun σ T => ⟨(h1 σ T).1, ?_⟩, h2'⟩
  have := (h1 σ T).2
  calc B * movesBefore (net G) b h (loneProto n B D) σ T
      ≤ B * ((6 * n * (E + n) + 2 * B * E + 8 * B * n) / B) := Nat.mul_le_mul_left B this
    _ ≤ 6 * n * (E + n) + 2 * B * E + 8 * B * n := Nat.mul_div_le _ _

end DetHoare

/-! ## Part 4: Phase 1 (Secretary + `d + 1` workers + Home handshake + Phase 2 handoff) -/

/-- A safe walk from `x` to `y` avoiding `b`. -/
def WalkValid {V : Type*} {D : ℕ} (G : PortGraph V D) (b : V) : V → V → List (Fin D) → Prop
  | x, y, [] => x = y ∧ x ≠ b
  | x, y, p :: ps => x ≠ b ∧ p.val < G.degree x ∧ WalkValid G b (G.nbr x p) y ps

/-- Concatenating two safe walks gives a safe walk.
If `h₁ : WalkValid G b x y ps` and `h₂ : WalkValid G b y z qs`, then `ps ++ qs` is a
`WalkValid G b x z` walk: every step stays at a node different from `b`, uses a port
below the degree of the current node, and the walk ends at `z`. -/
lemma walkValid_append {V : Type*} {D : ℕ} {G : PortGraph V D} {b x y z : V} {ps qs : List (Fin D)}
    (h₁ : WalkValid G b x y ps) (h₂ : WalkValid G b y z qs) :
    WalkValid G b x z (ps ++ qs) := by
  induction ps generalizing x with
  | nil => obtain ⟨rfl, -⟩ := h₁; exact h₂
  | cons p ps' ih => obtain ⟨hxb, hp, hrest⟩ := h₁; exact ⟨hxb, hp, ih hrest⟩

/-- The fuel-bounded forward path in a correct map is a safe walk of bounded length.
Assuming `hc : MapCorrect G h b M emb`, for `fuel` and `u` with `u < M.sz` and `u ≤ fuel`,
`M.pathAux fuel u` is a `WalkValid G b h (emb u)` walk (it follows parent pointers from
node `0`, i.e. from `h`, to `u`, avoiding `b`) and its length is at most `u`. The bound
`u ≤ fuel` guarantees enough fuel to reach `u` through decreasing parent indices. -/
lemma pathAux_valid {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) :
    ∀ fuel u, u < M.sz → u ≤ fuel →
      WalkValid G b h (emb u) (M.pathAux fuel u) ∧ (M.pathAux fuel u).length ≤ u := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hu hle
    obtain rfl : u = 0 := Nat.le_zero.mp hle
    exact ⟨⟨hc.emb_zero.symm, by rw [← hc.emb_zero]; exact hc.emb_ne_b 0 hu⟩, by simp [GMap.pathAux]⟩
  | succ fuel ih =>
    intro u hu hle
    cases u with
    | zero =>
      simp only [GMap.pathAux, hc.par_zero]
      exact ⟨⟨hc.emb_zero.symm, by rw [← hc.emb_zero]; exact hc.emb_ne_b 0 hu⟩, by simp⟩
    | succ u' =>
      obtain ⟨par, p_down, q_up, hpar, hlt, hp, hnbr, -⟩ := hc.par_spec (u' + 1) hu (Nat.succ_pos _)
      simp only [GMap.pathAux, hpar]
      obtain ⟨hw, hl⟩ := ih par (lt_trans hlt hu) (by omega)
      refine ⟨walkValid_append hw ⟨hc.emb_ne_b par (lt_trans hlt hu), hp, hnbr, by rw [hnbr]; exact hc.emb_ne_b (u' + 1) hu⟩, ?_⟩
      simp only [List.length_append, List.length_singleton]; omega

/-- The fuel-bounded return path in a correct map is a safe walk of bounded length.
Assuming `hc : MapCorrect G h b M emb`, for `fuel` and `u` with `u < M.sz` and `u ≤ fuel`,
`M.backAux fuel u` is a `WalkValid G b (emb u) h` walk (it follows the return ports of
parent pointers from `u` back to node `0`, i.e. to `h`, avoiding `b`) and its length is
at most `u`. The bound `u ≤ fuel` guarantees enough fuel to return through decreasing
parent indices. -/
lemma backAux_valid {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) :
    ∀ fuel u, u < M.sz → u ≤ fuel →
      WalkValid G b (emb u) h (M.backAux fuel u) ∧ (M.backAux fuel u).length ≤ u := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hu hle
    obtain rfl : u = 0 := Nat.le_zero.mp hle
    exact ⟨⟨hc.emb_zero, hc.emb_ne_b 0 hu⟩, by simp [GMap.backAux]⟩
  | succ fuel ih =>
    intro u hu hle
    cases u with
    | zero =>
      simp only [GMap.backAux, hc.par_zero]
      exact ⟨⟨hc.emb_zero, hc.emb_ne_b 0 hu⟩, by simp⟩
    | succ u' =>
      obtain ⟨par, p_down, q_up, hpar, hlt, hp, hnbr, hrev⟩ := hc.par_spec (u' + 1) hu (Nat.succ_pos _)
      simp only [GMap.backAux, hpar]
      obtain ⟨hw, hl⟩ := ih par (lt_trans hlt hu) (by omega)
      have hq : q_up.val < G.degree (emb (u' + 1)) := by
        rw [← hrev, ← hnbr]; exact G.rev_valid _ _ hp
      have hnbr_q : G.nbr (emb (u' + 1)) q_up = emb par := by
        rw [← hrev, ← hnbr]; exact G.rev_spec _ _ hp
      refine ⟨⟨hc.emb_ne_b (u' + 1) hu, hq, by rw [hnbr_q]; exact hw⟩, ?_⟩
      simp only [List.length_cons]; omega

/-- `M.path u` is a safe walk from the home node to `emb u`, of length at most `u`.
This is `pathAux_valid` with `fuel := u`: `M.path u` is `M.pathAux u u`. It applies
when `hc : MapCorrect G h b M emb` and `u < M.sz`. -/
lemma path_valid {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) {u : ℕ} (hu : u < M.sz) :
    WalkValid G b h (emb u) (M.path u) ∧ (M.path u).length ≤ u :=
  pathAux_valid hc u u hu le_rfl

/-- `M.back u` is a safe walk from `emb u` back to the home node, of length at most `u`.
This is `backAux_valid` with `fuel := u`: `M.back u` is `M.backAux u u`. It applies
when `hc : MapCorrect G h b M emb` and `u < M.sz`. -/
lemma back_valid {V : Type*} {D : ℕ} {G : PortGraph V D} {h b : V}
    {M : GMap D} {emb : ℕ → V} (hc : MapCorrect G h b M emb) {u : ℕ} (hu : u < M.sz) :
    WalkValid G b (emb u) h (M.back u) ∧ (M.back u).length ≤ u :=
  backAux_valid hc u u hu le_rfl

/-! ### Bit encoding and 0-move home handshake on `Fin 7` digits -/

/-- Binary expansion of `n`, least-significant bit first: `natToBits 0 = []` and
`natToBits (n + 1)` is the parity bit of `n + 1` (whether `(n + 1) % 2 = 1`) consed onto
`natToBits ((n + 1) / 2)`. -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => (decide ((n + 1) % 2 = 1)) :: natToBits ((n + 1) / 2)
termination_by n => n

/-- Read a least-significant-bit-first list of bits as a natural number:
`bitsToNat [] = 0` and `bitsToNat (b :: bs)` is `1` if `b` is true and `0` otherwise,
plus `2 * bitsToNat bs`. This is the inverse of `natToBits`. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat` undoes `natToBits`: decoding the least-significant-bit-first binary
expansion of `n` recovers `n`. -/
lemma bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToBits, bitsToNat]
    | succ n =>
      unfold natToBits
      simp only [bitsToNat]
      rw [ih ((n + 1) / 2) (by omega)]
      by_cases hmod : (n + 1) % 2 = 1 <;> simp [hmod] <;> omega

/-- Channel symbol `1..6` for `(parity, bit/eof)`. `0` means idle. -/
def encSym (par : Bool) : Option Bool → ℕ
  | some false => if par then 4 else 1
  | some true  => if par then 5 else 2
  | none       => if par then 6 else 3

/-- Acknowledgement symbol for a parity `par`: `2` when `par` is true and `1` when
`par` is false. -/
def ackSym (par : Bool) : ℕ := if par then 2 else 1

/-- Decode a channel symbol `1..6` if it matches parity `par`. -/
def decSym (par : Bool) (sym : ℕ) : Option (Option Bool) :=
  if par then
    match sym with
    | 4 => some (some false)
    | 5 => some (some true)
    | 6 => some none
    | _ => none
  else
    match sym with
    | 1 => some (some false)
    | 2 => some (some true)
    | 3 => some none
    | _ => none

/-- Decoding an encoded symbol at the same parity recovers the encoded value.
For every `par : Bool` and `o : Option Bool`, `decSym par (encSym par o) = some o`, so
`encSym` and `decSym` are inverse at matching parity. -/
lemma decSym_encSym (par : Bool) (o : Option Bool) : decSym par (encSym par o) = some o := by
  cases par <;> cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- Every channel symbol is below `7`: `encSym par o < 7` for all `par` and `o`, since
`encSym` takes only the values `1` through `6` (with `0` reserved for idle). -/
lemma encSym_lt_seven (par : Bool) (o : Option Bool) : encSym par o < 7 := by
  cases par <;> cases o with
  | none => decide
  | some b => cases b <;> decide

/-- Every channel symbol is nonzero: `encSym par o ≠ 0` for all `par` and `o`, so an
encoded symbol never collides with the idle symbol `0`. -/
lemma encSym_ne_zero (par : Bool) (o : Option Bool) : encSym par o ≠ 0 := by
  cases par <;> cases o with
  | none => decide
  | some b => cases b <;> decide

/-- The acknowledgement symbol `ackSym par` is `2` when `par` is `true` and `1` when `par` is `false`, so it is always below `3`. No hypothesis is needed. -/
lemma ackSym_lt_three (par : Bool) : ackSym par < 3 := by
  cases par <;> decide

/-- The acknowledgement symbol `ackSym par` is `2` when `par` is `true` and `1` when `par` is `false`, so it is never `0`: it does not collide with the idle symbol. No hypothesis is needed. -/
lemma ackSym_ne_zero (par : Bool) : ackSym par ≠ 0 := by
  cases par <;> decide

/-- Decoding an encoded symbol at the opposite parity gives `none`: `decSym (!par) (encSym par o) = none` for every `par` and `o`. Thus `decSym` rejects symbols sent under the other parity. No hypothesis is needed. -/
lemma decSym_wrong_par (par : Bool) (o : Option Bool) : decSym (!par) (encSym par o) = none := by
  cases par <;> cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- The idle symbol `0` decodes to `none` at either parity: `decSym par 0 = none`. It carries no bit and no end-of-message marker. No hypothesis is needed. -/
lemma decSym_zero (par : Bool) : decSym par 0 = none := by
  cases par <;> rfl

/-- Sender state of a 0-move simplex handshake (no `closing` state needed with separate ack channel). -/
structure SndState where
  rem : List Bool
  par : Bool
  deriving DecidableEq

/-- Receiver state of a 0-move simplex handshake. -/
inductive RcvState where
  | recving (acc : List Bool) (par : Bool)
  | closing (res : List Bool)
  deriving DecidableEq

/-- One step of the Sender reading `ackD ∈ {0,1,2}` and returning `(newDatD < 7, Sum.inl next | Sum.inr done)`. -/
def sndStep (st : SndState) (ackD : ℕ) : ℕ × (SndState ⊕ Unit) :=
  if ackD = ackSym st.par then
    match st.rem with
    | [] => (0, .inr ())
    | _ :: rest => (encSym (!st.par) rest.head?, .inl ⟨rest, !st.par⟩)
  else
    (encSym st.par st.rem.head?, .inl st)

/-- One step of the Receiver reading `datD ∈ {0..6}` and returning `(newAckD < 3, Sum.inl next | Sum.inr bits)`. -/
def rcvStep (st : RcvState) (datD : ℕ) : ℕ × (RcvState ⊕ List Bool) :=
  match st with
  | .recving acc par =>
    match decSym par datD with
    | some (some b) => (ackSym par, .inl (.recving (b :: acc) (!par)))
    | some none     => (ackSym par, .inl (.closing acc.reverse))
    | none          => (if acc.isEmpty then 0 else ackSym (!par), .inl (.recving acc par))
  | .closing res =>
    if datD = 0 then (0, .inr res)
    else (ackSym (decide (res.length % 2 = 1)), .inl (.closing res))

/-- One sender step always returns a data symbol below `7`, for every sender state `st : SndState` and every acknowledgement digit `ackD`: the first component of `sndStep st ackD` is either `0` (when the acknowledgement matches `ackSym st.par` and `st.rem` is empty) or an `encSym` value, which lies in `1..6`. No hypothesis on `ackD` is needed. -/
lemma sndStep_lt (st : SndState) (ackD : ℕ) : (sndStep st ackD).1 < 7 := by
  unfold sndStep
  split_ifs
  · cases st.rem with
    | nil => dsimp only; decide
    | cons _ rest => dsimp only; exact encSym_lt_seven _ _
  · exact encSym_lt_seven _ _

/-- One receiver step always returns an acknowledgement digit below `3`, for every receiver state `st : RcvState` and every data digit `datD`: the first component of `rcvStep st datD` is either `0` or an `ackSym` value, which is `1` or `2`. No hypothesis on `datD` is needed. -/
lemma rcvStep_lt (st : RcvState) (datD : ℕ) : (rcvStep st datD).1 < 3 := by
  cases st with
  | recving acc par =>
    unfold rcvStep; dsimp only
    cases decSym par datD with
    | none => dsimp only; split_ifs <;> first | decide | exact ackSym_lt_three _
    | some o =>
      cases o with
      | none => dsimp only; exact ackSym_lt_three _
      | some _ => dsimp only; exact ackSym_lt_three _
  | closing res =>
    unfold rcvStep; dsimp only
    split_ifs
    · exact Nat.zero_lt_succ 2
    · exact ackSym_lt_three _

/-! ### Phase 1 messages and digit packing -/

/-- Request from a worker to the secretary at home. -/
inductive Req (D : ℕ) where
  | idle
  | lock
  | res (u : ℕ) (p : Fin D) (q : Fin D) (dg : ℕ) (found : Option ℕ)
  deriving DecidableEq

/-- Reply from the secretary to a worker at home. -/
inductive Rep (D : ℕ) where
  | tryPort (u : ℕ) (p : Fin D) (pa : List (Fin D)) (ba : List (Fin D))
  | tourMap (tour : List (Fin D × ℕ))
  | ack
  deriving DecidableEq

/-- Worker's continuation after receiving a reply from the secretary. -/
inductive WrkAfter (D : ℕ) where
  | wantTry
  | wantLock (u : ℕ) (p q : Fin D) (dg : ℕ) (pa ba : List (Fin D))
  | wantAck
  deriving DecidableEq

/-- Secretary's internal state (agent `0`). -/
inductive SecState (D d : ℕ) where
  | init
  | main (M : GMap D) (out : List (ℕ × Fin D)) (lock : Option (Fin (d + 1)))
      (pending : Fin (d + 1) → Option (Req D)) (nextJ : Fin (d + 1))
  | recving (M : GMap D) (out : List (ℕ × Fin D)) (lock : Option (Fin (d + 1)))
      (pending : Fin (d + 1) → Option (Req D)) (j : Fin (d + 1)) (rcv : RcvState)
  | sending (M : GMap D) (out : List (ℕ × Fin D)) (lock : Option (Fin (d + 1)))
      (pending : Fin (d + 1) → Option (Req D)) (nextJ : Fin (d + 1))
      (j : Fin (d + 1)) (snd : SndState)

/-- Worker's internal state (agent `j.succ`). -/
inductive WrkState (D : ℕ) where
  | sendReq (snd : SndState) (after : WrkAfter D)
  | recvRep (rcv : RcvState) (after : WrkAfter D)
  | goOut (u : ℕ) (p : Fin D) (pa ba rem : List (Fin D))
  | atTarget (u : ℕ) (p : Fin D) (pa ba : List (Fin D))
  | goBack (u : ℕ) (p q : Fin D) (dg : ℕ) (pa ba rem : List (Fin D))
  | doTour (u : ℕ) (p q : Fin D) (dg : ℕ) (pa ba : List (Fin D))
      (curU : ℕ) (remTour : List (Fin D × ℕ)) (found : Option ℕ)
  | clearOut (u : ℕ) (p q : Fin D) (dg : ℕ) (pa ba : List (Fin D))
      (found : Option ℕ) (rem : List (Fin D))
  | clearAt (u : ℕ) (p q : Fin D) (dg : ℕ) (pa ba : List (Fin D)) (found : Option ℕ)
  | clearBack (u : ℕ) (p q : Fin D) (dg : ℕ) (found : Option ℕ) (rem : List (Fin D))
  | phase2 (st : LoneState D)
  deriving DecidableEq

/-- Combined team state (carrying the agent's own ID `Fin (d + 2)`). -/
inductive TeamState (D d : ℕ) where
  | sec (st : SecState D d)
  | wrk (j : Fin (d + 1)) (st : WrkState D)

/-- The index of the agent owning a team state: `0` for a secretary state `.sec _`, and `j.succ` for a worker state `.wrk j _`, where `j : Fin (d + 1)` indexes the `d + 1` workers. The result is an index in `Fin (d + 2)`: the secretary plus the workers. No hypothesis is needed. -/
def teamOwner {D d : ℕ} : TeamState D d → Fin (d + 2)
  | .sec _ => 0
  | .wrk j _ => j.succ

/-- Radix bound `R` for the uniform-radix digit layer with `B = d + 1`. -/
def teamRadix (d : ℕ) : ℕ := max (2 * 21 ^ (d + 1)) (42 * (2 * (d + 1) + 1))

/-- The team radix `teamRadix d = max (2 * 21 ^ (d + 1)) (42 * (2 * (d + 1) + 1))` is positive for every `d`. No hypothesis is needed. -/
lemma teamRadix_pos (d : ℕ) : 0 < teamRadix d := by
  unfold teamRadix; positivity

/-- Pack secretary's digit: `doneFlag ∈ Bool`, and per worker `j`: `(sAck j < 3, sDat j < 7)`
packed as `sAck j + 3 * sDat j < 21`. -/
def packSec {d : ℕ} (doneFlag : Bool) (sack sdat : Fin (d + 1) → ℕ) : ℕ :=
  (if doneFlag then 1 else 0) + 2 * encodeDigits 21 (fun j => sack j + 3 * sdat j)

/-- The overflow flag of a packed secretary value `x`: `true` exactly when `x` is odd (`x % 2 = 1`). In `packSec` this low bit carries `doneFlag`. No hypothesis is needed. -/
def getOver (x : ℕ) : Bool := decide (x % 2 = 1)
/-- The acknowledgement digit for worker `j : Fin (d + 1)` extracted from a packed secretary value `x`: the `j`-th base-`21` digit of `x / 2` (the digits after removing the overflow bit), reduced modulo `3`, so the result is in `0..2`. No hypothesis is needed. -/
def getSAck {d : ℕ} (x : ℕ) (j : Fin (d + 1)) : ℕ := getDigit 21 j.val (x / 2) % 3
/-- The data digit for worker `j : Fin (d + 1)` extracted from a packed secretary value `x`: the `j`-th base-`21` digit of `x / 2` (after removing the overflow bit), divided by `3`, so the result recovers the quotient of the packed value `sack j + 3 * sdat j`. No hypothesis is needed. -/
def getSDat {d : ℕ} (x : ℕ) (j : Fin (d + 1)) : ℕ := getDigit 21 j.val (x / 2) / 3

/-- A packed secretary value stays below the radix. Under `ha : ∀ j, sack j < 3` (each acknowledgement digit fits in `0..2`) and `hd : ∀ j, sdat j < 7` (each data digit fits in `0..6`), every packed digit `sack j + 3 * sdat j` is below `21`, so `packSec doneFlag sack sdat < 2 * 21 ^ (d + 1) ≤ teamRadix d`. The flag `doneFlag` contributes only the low bit `1` or `0`. -/
lemma packSec_lt {d : ℕ} (doneFlag : Bool) (sack sdat : Fin (d + 1) → ℕ)
    (ha : ∀ j, sack j < 3) (hd : ∀ j, sdat j < 7) :
    packSec doneFlag sack sdat < teamRadix d := by
  have h1 : encodeDigits 21 (fun j => sack j + 3 * sdat j) < 21 ^ (d + 1) :=
    sum_lt_pow _ (fun j => by have := ha j; have := hd j; omega)
  have h2 : packSec doneFlag sack sdat < 2 * 21 ^ (d + 1) := by
    unfold packSec; cases doneFlag <;> simp <;> omega
  exact lt_of_lt_of_le h2 (le_max_left _ _)

lemma getOver_packSec {d : ℕ} (doneFlag : Bool) (sack sdat : Fin (d + 1) → ℕ) :
    getOver (packSec doneFlag sack sdat) = doneFlag := by
  unfold getOver packSec; cases doneFlag <;> simp

lemma getSAck_packSec {d : ℕ} (doneFlag : Bool) (sack sdat : Fin (d + 1) → ℕ)
    (ha : ∀ j, sack j < 3) (hd : ∀ j, sdat j < 7) (j : Fin (d + 1)) :
    getSAck (packSec doneFlag sack sdat) j = sack j := by
  unfold getSAck packSec
  have hdiv : ((if doneFlag then 1 else 0) + 2 * encodeDigits 21 (fun i => sack i + 3 * sdat i)) / 2 =
      encodeDigits 21 (fun i => sack i + 3 * sdat i) := by
    cases doneFlag <;> simp
    omega
  rw [hdiv, getDigit_encodeDigits _ (fun i => by have := ha i; have := hd i; omega) j]
  have := ha j; omega

lemma getSDat_packSec {d : ℕ} (doneFlag : Bool) (sack sdat : Fin (d + 1) → ℕ)
    (ha : ∀ j, sack j < 3) (hd : ∀ j, sdat j < 7) (j : Fin (d + 1)) :
    getSDat (packSec doneFlag sack sdat) j = sdat j := by
  unfold getSDat packSec
  have hdiv : ((if doneFlag then 1 else 0) + 2 * encodeDigits 21 (fun i => sack i + 3 * sdat i)) / 2 =
      encodeDigits 21 (fun i => sack i + 3 * sdat i) := by
    cases doneFlag <;> simp
    omega
  rw [hdiv, getDigit_encodeDigits _ (fun i => by have := ha i; have := hd i; omega) j]
  have := ha j; omega

/-- Pack worker's digit: `wdat < 7`, `wack < 3`, `tok < 2`, `lab ≤ 2 * (d + 1)`. -/
def packWrk (wdat wack tok lab : ℕ) : ℕ := wdat + 7 * (wack + 3 * (tok + 2 * lab))

def getWDat (x : ℕ) : ℕ := x % 7
def getWAck (x : ℕ) : ℕ := (x / 7) % 3
def getTok (x : ℕ) : ℕ := (x / 21) % 2
def getLab (x : ℕ) : ℕ := x / 42

lemma packWrk_lt {d : ℕ} {wdat wack tok lab : ℕ} (hd : wdat < 7) (ha : wack < 3) (ht : tok < 2)
    (hl : lab ≤ 2 * (d + 1)) : packWrk wdat wack tok lab < teamRadix d := by
  have h1 : packWrk wdat wack tok lab < 42 * (2 * (d + 1) + 1) := by unfold packWrk; omega
  exact lt_of_lt_of_le h1 (le_max_right _ _)

lemma getWDat_packWrk {wdat wack tok lab : ℕ} (hd : wdat < 7) :
    getWDat (packWrk wdat wack tok lab) = wdat := by unfold getWDat packWrk; omega

lemma getWAck_packWrk {wdat wack tok lab : ℕ} (hd : wdat < 7) (ha : wack < 3) :
    getWAck (packWrk wdat wack tok lab) = wack := by unfold getWAck packWrk; omega

lemma getTok_packWrk {wdat wack tok lab : ℕ} (hd : wdat < 7) (ha : wack < 3) (ht : tok < 2) :
    getTok (packWrk wdat wack tok lab) = tok := by unfold getTok packWrk; omega

lemma getLab_packWrk {wdat wack tok lab : ℕ} (hd : wdat < 7) (ha : wack < 3) (ht : tok < 2) :
    getLab (packWrk wdat wack tok lab) = lab := by unfold getLab packWrk; omega

/-! ### Countable codings for `Req`, `Rep`, and `TeamState` -/

lemma countable_req (D : ℕ) : Countable (Req D) := by
  let f : Req D → ℕ × ℕ × Option (Fin D × Fin D × ℕ × Option ℕ)
    | .idle => (0, 0, none)
    | .lock => (1, 0, none)
    | .res u p q dg fd => (2, u, some (p, q, dg, fd))
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

lemma countable_rep (D : ℕ) : Countable (Rep D) := by
  let f : Rep D → ℕ × Option (ℕ × Fin D × List (Fin D) × List (Fin D)) × Option (List (Fin D × ℕ))
    | .tryPort u p pa ba => (0, some (u, p, pa, ba), none)
    | .tourMap t => (1, none, some t)
    | .ack => (2, none, none)
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

lemma countable_gmap (D : ℕ) : Countable (GMap D) := by
  let f : GMap D → List (ℕ × Option (ℕ × Fin D × Fin D)) × List ((ℕ × Fin D) × (ℕ × Fin D)) :=
    fun M => (M.nodes.map fun nd => (nd.deg, nd.par), M.res)
  refine Function.Injective.countable (f := f) fun a b h => ?_
  rcases a with ⟨na, ra⟩; rcases b with ⟨nb, rb⟩
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨hn, rfl⟩ := h
  congr 1
  exact List.map_injective_iff.mpr (fun x y hxy => by
    rcases x with ⟨dx, px⟩; rcases y with ⟨dy, py⟩; simp_all) hn

lemma countable_loneState (D : ℕ) : Countable (LoneState D) := by
  have : Countable (GMap D) := countable_gmap D
  let f : LoneState D → ℕ × Option (GMap D) × Option (List (Fin D × ℕ)) × (ℕ × ℕ × ℕ) ×
      (List (ℕ × Fin D) × List (Fin D) × List (ℕ × ℕ) × List (ℕ × ℕ) ×
       List ((ℕ × Fin D) × ℕ × Fin D)) ×
      (List ℕ × List ℕ × List (ℕ × List (Fin D) × Option (Fin D)) ×
       Option (ℕ × Fin D × Option (Fin D)))
    | .init => (0, none, none, (0, 0, 0), ([], [], [], [], []), ([], [], [], none))
    | .roundStart M => (1, some M, none, (0, 0, 0), ([], [], [], [], []), ([], [], [], none))
    | .shWalk M rt cu bl ph nl dg tgt =>
        (2, some M, some rt, (cu, nl, 0), (bl, ph, dg, [], tgt), ([], [], [], none))
    | .shAtTarget M rt cu bl cp pr nl dg tgt =>
        (3, some M, some rt, (cu, nl, 0), (bl, pr, dg, [], tgt), ([], [], [], some (0, cp, none)))
    | .shScan M rt cu dg tgt am =>
        (4, some M, some rt, (cu, 0, 0), ([], [], dg, am, tgt), ([], [], [], none))
    | .dpLabel M rt cu X nl lm =>
        (5, some M, some rt, (cu, nl, 0), ([], [], lm, [], []), (X, [], [], none))
    | .dpWalk M rt cu X dx nl lm nc =>
        (6, some M, some rt, (cu, nl, nc), ([], [], lm, [], []), (X, dx, [], none))
    | .dpDFS M rt ru X dx nl lm nc stk =>
        (7, some M, some rt, (ru, nl, nc), ([], [], lm, [], []), (X, dx, stk, none))
    | .dpAtTarget M rt ru X dx nl lm nc u p ps ret stk =>
        (8, some M, some rt, (ru, nl, nc), ([], ps, lm, [], []), (X, dx, stk, some (u, p, ret)))
    | .cleanup M rt =>
        (9, some M, some rt, (0, 0, 0), ([], [], [], [], []), ([], [], [], none))
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

lemma countable_sndState : Countable SndState := by
  let f : SndState → List Bool × Bool := fun s => (s.rem, s.par)
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a; cases b; simp_all [f]

lemma countable_rcvState : Countable RcvState := by
  let f : RcvState → Bool × List Bool × Bool
    | .recving a p => (false, a, p)
    | .closing r => (true, r, false)
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

lemma countable_wrkAfter (D : ℕ) : Countable (WrkAfter D) := by
  let f : WrkAfter D → ℕ × Option (ℕ × Fin D × Fin D × ℕ × List (Fin D) × List (Fin D))
    | .wantTry => (0, none)
    | .wantLock u p q dg pa ba => (1, some (u, p, q, dg, pa, ba))
    | .wantAck => (2, none)
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

lemma countable_secState (D d : ℕ) : Countable (SecState D d) := by
  have : Countable (GMap D) := countable_gmap D
  have : Countable (Req D) := countable_req D
  have : Countable SndState := countable_sndState
  have : Countable RcvState := countable_rcvState
  let f : SecState D d → ℕ × Option (GMap D) × List (ℕ × Fin D) × Option (Fin (d + 1)) ×
      (Fin (d + 1) → Option (Req D)) × Option (Fin (d + 1)) × Option (Fin (d + 1)) ×
      Option RcvState × Option SndState
    | .init => (0, none, [], none, fun _ => none, none, none, none, none)
    | .main M out lk pend nj => (1, some M, out, lk, pend, some nj, none, none, none)
    | .recving M out lk pend j rcv => (2, some M, out, lk, pend, none, some j, some rcv, none)
    | .sending M out lk pend nj j snd => (3, some M, out, lk, pend, some nj, some j, none, some snd)
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

lemma countable_wrkState (D : ℕ) : Countable (WrkState D) := by
  have : Countable (LoneState D) := countable_loneState D
  have : Countable SndState := countable_sndState
  have : Countable RcvState := countable_rcvState
  have : Countable (WrkAfter D) := countable_wrkAfter D
  let f : WrkState D → ℕ × Option SndState × Option RcvState × Option (WrkAfter D) ×
      Option (LoneState D) × (ℕ × ℕ × Option ℕ) ×
      (Option (Fin D) × Option (Fin D)) ×
      (List (Fin D) × List (Fin D) × List (Fin D) × List (Fin D × ℕ))
    | .sendReq s af => (0, some s, none, some af, none, (0, 0, none), (none, none), ([], [], [], []))
    | .recvRep r af => (1, none, some r, some af, none, (0, 0, none), (none, none), ([], [], [], []))
    | .goOut u p pa ba rem => (2, none, none, none, none, (u, 0, none), (some p, none), (pa, ba, rem, []))
    | .atTarget u p pa ba => (3, none, none, none, none, (u, 0, none), (some p, none), (pa, ba, [], []))
    | .goBack u p q dg pa ba rem => (4, none, none, none, none, (u, dg, none), (some p, some q), (pa, ba, rem, []))
    | .doTour u p q dg pa ba cu rt fd => (5, none, none, none, none, (u, dg, fd), (some p, some q), (pa, ba, List.replicate cu p, rt))
    | .clearOut u p q dg pa ba fd rem => (6, none, none, none, none, (u, dg, fd), (some p, some q), (pa, ba, rem, []))
    | .clearAt u p q dg pa ba fd => (7, none, none, none, none, (u, dg, fd), (some p, some q), (pa, ba, [], []))
    | .clearBack u p q dg fd rem => (8, none, none, none, none, (u, dg, fd), (some p, some q), ([], [], rem, []))
    | .phase2 st => (9, none, none, none, some st, (0, 0, none), (none, none), ([], [], [], []))
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

lemma countable_teamState (D d : ℕ) : Countable (TeamState D d) := by
  have : Countable (SecState D d) := countable_secState D d
  have : Countable (WrkState D) := countable_wrkState D
  let f : TeamState D d → SecState D d ⊕ (Fin (d + 1) × WrkState D)
    | .sec s => .inl s
    | .wrk j s => .inr (j, s)
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

noncomputable def encReq (D : ℕ) : Req D → ℕ :=
  (@Countable.exists_injective_nat (Req D) (countable_req D)).choose

noncomputable def decReq (D : ℕ) (k : ℕ) : Req D := by
  classical
  exact if h : ∃ r : Req D, encReq D r = k then h.choose else .idle

lemma decReq_encReq (D : ℕ) (r : Req D) : decReq D (encReq D r) = r := by
  classical
  have h : ∃ r' : Req D, encReq D r' = encReq D r := ⟨r, rfl⟩
  simp only [decReq, h, ↓reduceDIte]
  exact (@Countable.exists_injective_nat (Req D) (countable_req D)).choose_spec h.choose_spec

noncomputable def encRep (D : ℕ) : Rep D → ℕ :=
  (@Countable.exists_injective_nat (Rep D) (countable_rep D)).choose

noncomputable def decRep (D : ℕ) (k : ℕ) : Rep D := by
  classical
  exact if h : ∃ r : Rep D, encRep D r = k then h.choose else .ack

lemma decRep_encRep (D : ℕ) (r : Rep D) : decRep D (encRep D r) = r := by
  classical
  have h : ∃ r' : Rep D, encRep D r' = encRep D r := ⟨r, rfl⟩
  simp only [decRep, h, ↓reduceDIte]
  exact (@Countable.exists_injective_nat (Rep D) (countable_rep D)).choose_spec h.choose_spec

noncomputable def encReqBits (D : ℕ) (r : Req D) : List Bool := natToBits (encReq D r)
noncomputable def decReqBits (D : ℕ) (bs : List Bool) : Req D := decReq D (bitsToNat bs)
noncomputable def encRepBits (D : ℕ) (r : Rep D) : List Bool := natToBits (encRep D r)
noncomputable def decRepBits (D : ℕ) (bs : List Bool) : Rep D := decRep D (bitsToNat bs)

lemma decReqBits_encReqBits (D : ℕ) (r : Req D) : decReqBits D (encReqBits D r) = r := by
  simp [decReqBits, encReqBits, bitsToNat_natToBits, decReq_encReq]

lemma decRepBits_encRepBits (D : ℕ) (r : Rep D) : decRepBits D (encRepBits D r) = r := by
  simp [decRepBits, encRepBits, bitsToNat_natToBits, decRep_encRep]

noncomputable def encTeam (D d : ℕ) : TeamState D d → ℕ :=
  (@Countable.exists_injective_nat (TeamState D d) (countable_teamState D d)).choose

noncomputable def decTeam (D d : ℕ) (k : ℕ) : TeamState D d := by
  classical
  exact if h : ∃ s : TeamState D d, encTeam D d s = k then h.choose else .sec .init

lemma decTeam_encTeam (D d : ℕ) (s : TeamState D d) : decTeam D d (encTeam D d s) = s := by
  classical
  have h : ∃ s' : TeamState D d, encTeam D d s' = encTeam D d s := ⟨s, rfl⟩
  simp only [decTeam, h, ↓reduceDIte]
  exact (@Countable.exists_injective_nat (TeamState D d) (countable_teamState D d)).choose_spec h.choose_spec

/-! ### The combined `d + 2`-agent protocol `teamProto n d D` -/

/-- Next worker index in round-robin order on `Fin (d + 1)`. -/
def nextRR {d : ℕ} (j : Fin (d + 1)) : Fin (d + 1) :=
  ⟨(j.val + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩

/-- Find the first worker `j` (starting from `nextJ` in round-robin order) satisfying `P`. -/
def findRR {d : ℕ} (nextJ : Fin (d + 1)) (P : Fin (d + 1) → Bool) : Option (Fin (d + 1)) :=
  (List.range (d + 1)).findSome? fun t =>
    let j : Fin (d + 1) := ⟨(nextJ.val + t) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
    if P j then some j else none

/-- Secretary's transition function (agent `0`). -/
noncomputable def secAct (n d D : ℕ) (st : SecState D d) (v : View (Fin (d + 2) → ℕ) D) :
    SecState D d × (Fin (d + 2) → ℕ) × Action D :=
  let bd := v.board
  let curSAck : Fin (d + 1) → ℕ := fun i => getSAck (bd 0) i
  let curSDat : Fin (d + 1) → ℕ := fun i => getSDat (bd 0) i % 7
  match st with
  | .init =>
    (.main (GMap.init v.deg) [] none (fun _ => none) ⟨0, Nat.succ_pos d⟩,
      Function.update bd 0 (packSec (d := d) false (fun _ => 0) (fun _ => 0)), .wait)
  | .main M out lk pend nextJ =>
    if n - 1 ≤ M.sz then
      (.main M out lk pend nextJ,
        Function.update bd 0 (packSec (d := d) true (fun _ => 0) (fun _ => 0)), .stop M.tourPorts)
    else
      match findRR nextJ (fun j => decide (getWDat (bd j.succ) ≠ 0)) with
      | some j =>
        (.recving M out lk pend j (.recving [] false),
          Function.update bd 0 (packSec (d := d) false curSAck curSDat), .wait)
      | none =>
        match lk, findRR nextJ (fun j => decide (pend j = some .lock)) with
        | none, some j =>
          (.sending M out (some j) (Function.update pend j none) nextJ j
            ⟨encRepBits D (.tourMap M.tour), false⟩,
            Function.update bd 0 (packSec (d := d) false curSAck curSDat), .wait)
        | _, _ =>
          match findRR nextJ (fun j => decide (pend j = some .idle)),
                M.unres.filter (fun e => decide (e ∉ out)) with
          | some j, e :: _ =>
            (.sending M (e :: out) lk (Function.update pend j none) nextJ j
              ⟨encRepBits D (.tryPort e.1 e.2 (M.path e.1) (M.back e.1)), false⟩,
              Function.update bd 0 (packSec (d := d) false curSAck curSDat), .wait)
          | _, _ =>
            (.main M out lk pend nextJ,
              Function.update bd 0 (packSec (d := d) false curSAck curSDat), .wait)
  | .recving M out lk pend j rcv =>
    let (a', res) := rcvStep rcv (getWDat (bd j.succ))
    let bd' := Function.update bd 0 (packSec (d := d) false (Function.update curSAck j a') curSDat)
    match res with
    | .inl rcv' => (.recving M out lk pend j rcv', bd', .wait)
    | .inr bs =>
      match decReqBits D bs with
      | .res u p q dg fd =>
        let M' := if M.isRes u p then M
          else match fd with
            | some vIdx => M.link u p vIdx q
            | none => (M.add u p dg q).1
        (.sending M' out none pend (nextRR j) j ⟨encRepBits D .ack, false⟩, bd', .wait)
      | req =>
        (.main M out lk (Function.update pend j (some req)) (nextRR j), bd', .wait)
  | .sending M out lk pend nextJ j snd =>
    let (s', res) := sndStep snd (getWAck (bd j.succ))
    let bd' := Function.update bd 0 (packSec (d := d) false curSAck (Function.update curSDat j s'))
    match res with
    | .inl snd' => (.sending M out lk pend nextJ j snd', bd', .wait)
    | .inr () => (.main M out lk pend nextJ, bd', .wait)

/-- Worker `j`'s transition function (agent `j.succ`). -/
noncomputable def wrkAct (n d D : ℕ) (j : Fin (d + 1)) (st : WrkState D)
    (v : View (Fin (d + 2) → ℕ) D) :
    WrkState D × (Fin (d + 2) → ℕ) × Action D :=
  let bd := v.board
  let myD := bd j.succ
  let wdat := getWDat myD
  let wack := getWAck myD
  let tok := getTok myD
  let lab := min (getLab myD) (2 * (d + 1))
  let keepBd := Function.update bd j.succ (packWrk wdat wack tok lab)
  match st with
  | .sendReq snd after =>
    if getOver (bd 0) then
      (.phase2 .init, Function.update bd j.succ (packWrk 0 0 tok 0), .wait)
    else
      let (w', res) := sndStep snd (getSAck (bd 0) j)
      let bd' := Function.update bd j.succ (packWrk w' wack tok 0)
      match res with
      | .inl snd' => (.sendReq snd' after, bd', .wait)
      | .inr () => (.recvRep (.recving [] false) after, bd', .wait)
  | .recvRep rcv after =>
    if getOver (bd 0) then
      (.phase2 .init, Function.update bd j.succ (packWrk 0 0 tok 0), .wait)
    else
      let (a', res) := rcvStep rcv (getSDat (bd 0) j)
      let bd' := Function.update bd j.succ (packWrk wdat a' tok 0)
      match res with
      | .inl rcv' => (.recvRep rcv' after, bd', .wait)
      | .inr bs =>
        match after, decRepBits D bs with
        | .wantTry, .tryPort u p pa ba => (.goOut u p pa ba pa, bd', .wait)
        | .wantLock u p q dg pa ba, .tourMap tour =>
          (.doTour u p q dg pa ba 0 tour none, bd', .wait)
        | .wantAck, .ack =>
          (.sendReq ⟨encReqBits D .idle, false⟩ .wantTry, bd', .wait)
        | _, _ => (.phase2 .init, bd', .wait)
  | .goOut u p pa ba rem =>
    match rem with
    | r :: rs => (.goOut u p pa ba rs, keepBd, .go r)
    | [] => (.atTarget u p pa ba, keepBd, .go p)
  | .atTarget u p pa ba =>
    let q := v.entry.getD p
    (.goBack u p q v.deg pa ba ba, Function.update bd j.succ (packWrk wdat wack 1 lab), .go q)
  | .goBack u p q dg pa ba rem =>
    match rem with
    | r :: rs => (.goBack u p q dg pa ba rs, keepBd, .go r)
    | [] => (.sendReq ⟨encReqBits D .lock, false⟩ (.wantLock u p q dg pa ba), keepBd, .wait)
  | .doTour u p q dg pa ba curU remTour fd =>
    let fd' := if tok = 1 then some curU else fd
    match remTour with
    | (r, u') :: rest => (.doTour u p q dg pa ba u' rest fd', keepBd, .go r)
    | [] => (.clearOut u p q dg pa ba fd' pa, keepBd, .wait)
  | .clearOut u p q dg pa ba fd rem =>
    match rem with
    | r :: rs => (.clearOut u p q dg pa ba fd rs, keepBd, .go r)
    | [] => (.clearAt u p q dg pa ba fd, keepBd, .go p)
  | .clearAt u p q dg _pa ba fd =>
    let q' := v.entry.getD p
    (.clearBack u p q dg fd ba, Function.update bd j.succ (packWrk wdat wack 0 lab), .go q')
  | .clearBack u p q dg fd rem =>
    match rem with
    | r :: rs => (.clearBack u p q dg fd rs, keepBd, .go r)
    | [] => (.sendReq ⟨encReqBits D (.res u p q dg fd), false⟩ .wantAck, keepBd, .wait)
  | .phase2 lst =>
    let r := loneAct n (d + 1) D lst ⟨v.deg, getLab myD, v.entry⟩
    (.phase2 r.1, Function.update bd j.succ (packWrk wdat wack tok (min r.2.1 (2 * (d + 1)))), r.2.2)

/-- Combined `d + 2`-agent digit protocol. -/
noncomputable def teamProto (n d D : ℕ) : Protocol (TeamState D d) (Fin (d + 2) → ℕ) D where
  init i :=
    match i with
    | 0 => .sec .init
    | j + 1 =>
      if h : j < d + 1 then
        .wrk ⟨j, h⟩ (.sendReq ⟨encReqBits D .idle, false⟩ .wantTry)
      else .sec .init
  board0 := fun _ => 0
  act s v :=
    match s with
    | .sec st =>
      let r := secAct n d D st v
      (.sec r.1, r.2.1, r.2.2)
    | .wrk j st =>
      let r := wrkAct n d D j st v
      (.wrk j r.1, r.2.1, r.2.2)

/-! ### Ownership, digit bounds, and simplex handshake invariant -/

lemma teamProto_own_init (n d D : ℕ) (i : Fin (d + 2)) :
    teamOwner ((teamProto n d D).init i.val) = i := by
  rcases i with ⟨iv, hi⟩
  cases iv with
  | zero => rfl
  | succ j =>
    have hj : j < d + 1 := by omega
    apply Fin.ext
    simp only [teamProto, hj, ↓reduceDIte, teamOwner, Fin.val_succ]

lemma teamProto_own_act (n d D : ℕ) (s : TeamState D d) (v : View (Fin (d + 2) → ℕ) D) :
    teamOwner ((teamProto n d D).act s v).1 = teamOwner s := by
  cases s <;> rfl

lemma getSAck_lt {d : ℕ} (x : ℕ) (j : Fin (d + 1)) : getSAck x j < 3 :=
  Nat.mod_lt _ (by decide)

lemma getWDat_lt (x : ℕ) : getWDat x < 7 := Nat.mod_lt _ (by decide)
lemma getWAck_lt (x : ℕ) : getWAck x < 3 := Nat.mod_lt _ (by decide)
lemma getTok_lt (x : ℕ) : getTok x < 2 := Nat.mod_lt _ (by decide)

lemma teamProto_own_board (n d D : ℕ) (s : TeamState D d) (v : View (Fin (d + 2) → ℕ) D) :
    (∀ j ≠ teamOwner s, ((teamProto n d D).act s v).2.1 j = v.board j) ∧
    ((teamProto n d D).act s v).2.1 (teamOwner s) < teamRadix d := by
  have hupd_ok : ∀ {k : ℕ} (f : Fin k → ℕ) (i : Fin k) (val : ℕ), val < teamRadix d →
      (∀ j ≠ i, Function.update f i val j = f j) ∧ Function.update f i val i < teamRadix d :=
    fun f i val hv => ⟨fun j hj => Function.update_of_ne hj _ _, by rw [Function.update_self]; exact hv⟩
  cases s with
  | sec st =>
    change (∀ j ≠ (0 : Fin (d + 2)), (secAct n d D st v).2.1 j = v.board j) ∧
      (secAct n d D st v).2.1 0 < teamRadix d
    have hcurA : ∀ i : Fin (d + 1), getSAck (v.board 0) i < 3 := fun i => getSAck_lt _ i
    have hcurD : ∀ i : Fin (d + 1), getSDat (v.board 0) i % 7 < 7 := fun i => Nat.mod_lt _ (by decide)
    cases st with
    | init =>
      exact hupd_ok _ 0 _ (packSec_lt _ _ _ (fun _ => by decide) (fun _ => by decide))
    | main M out lk pend nextJ =>
      unfold secAct; dsimp only
      split_ifs
      · exact hupd_ok _ 0 _ (packSec_lt _ _ _ (fun _ => by decide) (fun _ => by decide))
      · cases findRR nextJ (fun j => decide (getWDat (v.board j.succ) ≠ 0))
        · cases lk
          · cases findRR nextJ (fun j => decide (pend j = some .lock))
            · cases findRR nextJ (fun j => decide (pend j = some .idle)) <;>
              cases M.unres.filter (fun e => decide (e ∉ out)) <;>
              exact hupd_ok _ 0 _ (packSec_lt _ _ _ hcurA hcurD)
            · exact hupd_ok _ 0 _ (packSec_lt _ _ _ hcurA hcurD)
          · cases findRR nextJ (fun j => decide (pend j = some .idle)) <;>
            cases M.unres.filter (fun e => decide (e ∉ out)) <;>
            exact hupd_ok _ 0 _ (packSec_lt _ _ _ hcurA hcurD)
        · exact hupd_ok _ 0 _ (packSec_lt _ _ _ hcurA hcurD)
    | recving M out lk pend j rcv =>
      unfold secAct; dsimp only
      rcases hrc : rcvStep rcv (getWDat (v.board j.succ)) with ⟨a', res⟩
      have ha_lt : a' < 3 := by have := rcvStep_lt rcv (getWDat (v.board j.succ)); rw [hrc] at this; exact this
      have ha' : ∀ i : Fin (d + 1), Function.update (fun i => getSAck (v.board 0) i) j a' i < 3 := by
        intro i; by_cases hi : i = j
        · subst hi; rw [Function.update_self]; exact ha_lt
        · rw [Function.update_of_ne hi]; exact hcurA i
      cases res with
      | inl _ => exact hupd_ok v.board (0 : Fin (d + 2)) _ (packSec_lt _ _ _ ha' hcurD)
      | inr bs =>
        dsimp only
        cases decReqBits D bs <;>
        exact hupd_ok v.board (0 : Fin (d + 2)) _ (packSec_lt _ _ _ ha' hcurD)
    | sending M out lk pend nextJ j snd =>
      unfold secAct; dsimp only
      rcases hsn : sndStep snd (getWAck (v.board j.succ)) with ⟨s', res⟩
      have hs_lt : s' < 7 := by have := sndStep_lt snd (getWAck (v.board j.succ)); rw [hsn] at this; exact this
      have hd' : ∀ i : Fin (d + 1), Function.update (fun i => getSDat (v.board 0) i % 7) j s' i < 7 := by
        intro i; by_cases hi : i = j
        · subst hi; rw [Function.update_self]; exact hs_lt
        · rw [Function.update_of_ne hi]; exact hcurD i
      cases res <;> exact hupd_ok v.board (0 : Fin (d + 2)) _ (packSec_lt _ _ _ hcurA hd')
  | wrk j st =>
    change (∀ k ≠ j.succ, (wrkAct n d D j st v).2.1 k = v.board k) ∧
      (wrkAct n d D j st v).2.1 j.succ < teamRadix d
    have hwd := getWDat_lt (v.board j.succ)
    have hwa := getWAck_lt (v.board j.succ)
    have htk := getTok_lt (v.board j.succ)
    have hlb : min (getLab (v.board j.succ)) (2 * (d + 1)) ≤ 2 * (d + 1) := min_le_right _ _
    cases st with
    | sendReq snd after =>
      unfold wrkAct; dsimp only
      split_ifs
      · exact hupd_ok v.board j.succ _ (packWrk_lt (by decide) (by decide) htk (Nat.zero_le _))
      · rcases hsn : sndStep snd (getSAck (v.board 0) j) with ⟨w', res⟩
        have hw_lt : w' < 7 := by have := sndStep_lt snd (getSAck (v.board 0) j); rw [hsn] at this; exact this
        cases res <;> exact hupd_ok v.board j.succ _ (packWrk_lt hw_lt hwa htk (Nat.zero_le _))
    | recvRep rcv after =>
      unfold wrkAct; dsimp only
      split_ifs
      · exact hupd_ok v.board j.succ _ (packWrk_lt (by decide) (by decide) htk (Nat.zero_le _))
      · rcases hrc : rcvStep rcv (getSDat (v.board 0) j) with ⟨a', res⟩
        have ha_lt : a' < 3 := by have := rcvStep_lt rcv (getSDat (v.board 0) j); rw [hrc] at this; exact this
        cases res with
        | inl _ => exact hupd_ok v.board j.succ _ (packWrk_lt hwd ha_lt htk (Nat.zero_le _))
        | inr bs =>
          dsimp only
          cases after <;> cases decRepBits D bs <;>
          exact hupd_ok v.board j.succ _ (packWrk_lt hwd ha_lt htk (Nat.zero_le _))
    | goOut u p pa ba rem =>
      unfold wrkAct; dsimp only
      cases rem <;> exact hupd_ok _ j.succ _ (packWrk_lt hwd hwa htk hlb)
    | atTarget u p pa ba =>
      unfold wrkAct; dsimp only
      exact hupd_ok _ j.succ _ (packWrk_lt hwd hwa (by decide) hlb)
    | goBack u p q dg pa ba rem =>
      unfold wrkAct; dsimp only
      cases rem <;> exact hupd_ok _ j.succ _ (packWrk_lt hwd hwa htk hlb)
    | doTour u p q dg pa ba curU remTour fd =>
      unfold wrkAct; dsimp only
      cases remTour <;> exact hupd_ok _ j.succ _ (packWrk_lt hwd hwa htk hlb)
    | clearOut u p q dg pa ba fd rem =>
      unfold wrkAct; dsimp only
      cases rem <;> exact hupd_ok _ j.succ _ (packWrk_lt hwd hwa htk hlb)
    | clearAt u p q dg pa ba fd =>
      unfold wrkAct; dsimp only
      exact hupd_ok _ j.succ _ (packWrk_lt hwd hwa (by decide) hlb)
    | clearBack u p q dg fd rem =>
      unfold wrkAct; dsimp only
      cases rem <;> exact hupd_ok _ j.succ _ (packWrk_lt hwd hwa htk hlb)
    | phase2 lst =>
      unfold wrkAct; dsimp only
      exact hupd_ok _ j.succ _ (packWrk_lt hwd hwa htk (min_le_right _ _))

/-- Simplex handshake invariant between a sender (transmitting `bs`) and a receiver on `(dat, ack)`. -/
inductive HsPhase (bs : List Bool) : ℕ → ℕ → Option SndState → Option RcvState → Prop where
  | idle : HsPhase bs 0 0 (some ⟨bs, false⟩) none
  | idleRcv : HsPhase bs 0 0 (some ⟨bs, false⟩) (some (.recving [] false))
  | started : HsPhase bs (encSym false bs.head?) 0 (some ⟨bs, false⟩) none
  | mid (pre rem : List Bool) (par : Bool) (ack : ℕ) :
      bs = pre ++ rem → par = decide (pre.length % 2 = 1) →
      ((ack = 0 ∧ pre = []) ∨ (ack = ackSym (!par) ∧ pre ≠ [])) →
      HsPhase bs (encSym par rem.head?) ack (some ⟨rem, par⟩) (some (.recving pre.reverse par))
  | acked (pre : List Bool) (b : Bool) (rest : List Bool) (par : Bool) :
      bs = pre ++ b :: rest → par = decide (pre.length % 2 = 1) →
      HsPhase bs (encSym par (some b)) (ackSym par)
        (some ⟨b :: rest, par⟩) (some (.recving (b :: pre.reverse) (!par)))
  | eofAcked (par : Bool) :
      par = decide (bs.length % 2 = 1) →
      HsPhase bs (encSym par none) (ackSym par)
        (some ⟨[], par⟩) (some (.closing bs))
  | closing (par : Bool) :
      par = decide (bs.length % 2 = 1) →
      HsPhase bs 0 (ackSym par) none (some (.closing bs))

lemma hsPhase_snd_step {bs : List Bool} {dat ack : ℕ} {snd : SndState} {rcvOpt : Option RcvState}
    (h : HsPhase bs dat ack (some snd) rcvOpt) :
    match sndStep snd ack with
    | (dat', .inl snd') => HsPhase bs dat' ack (some snd') rcvOpt
    | (dat', .inr ()) => dat' = 0 ∧ HsPhase bs 0 ack none rcvOpt := by
  cases h with
  | idle =>
    have hne : (0 : ℕ) ≠ ackSym false := by decide
    simp only [sndStep, hne, ↓reduceIte]; exact .started
  | idleRcv =>
    have hne : (0 : ℕ) ≠ ackSym false := by decide
    simp only [sndStep, hne, ↓reduceIte]
    exact .mid [] bs false 0 (by simp) (by simp) (Or.inl ⟨rfl, rfl⟩)
  | started =>
    have hne : (0 : ℕ) ≠ ackSym false := by decide
    simp only [sndStep, hne, ↓reduceIte]; exact .started
  | mid pre rem par ack hbs hpar hack =>
    have hne : ack ≠ ackSym par := by
      rcases hack with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases par <;> decide
    simp only [sndStep, hne, ↓reduceIte]
    exact .mid pre rem par ack hbs hpar hack
  | acked pre b rest par hbs hpar =>
    simp only [sndStep, ↓reduceIte]
    have hrev : b :: pre.reverse = (pre ++ [b]).reverse := by simp
    rw [hrev]
    refine .mid (pre ++ [b]) rest (!par) (ackSym par) (by simpa using hbs) ?_ (Or.inr ⟨by simp, by simp⟩)
    cases par <;> simp at hpar ⊢ <;> omega
  | eofAcked par hpar =>
    have hstep : sndStep ⟨[], par⟩ (ackSym par) = (0, .inr ()) := by simp [sndStep]
    rw [hstep]
    exact ⟨rfl, .closing par hpar⟩

lemma hsPhase_rcv_step {bs : List Bool} {dat ack : ℕ} {sndOpt : Option SndState} {rcv : RcvState}
    (h : HsPhase bs dat ack sndOpt (some rcv)) :
    match rcvStep rcv dat with
    | (ack', .inl rcv') => HsPhase bs dat ack' sndOpt (some rcv')
    | (ack', .inr res) => ack' = 0 ∧ dat = 0 ∧ sndOpt = none ∧ res = bs := by
  cases h with
  | idleRcv =>
    simp only [rcvStep]
    exact .idleRcv
  | mid pre rem par ack hbs hpar hack =>
    simp only [rcvStep, decSym_encSym]
    cases rem with
    | nil =>
      simp only [List.head?_nil, List.reverse_reverse]
      have hbs' : pre = bs := by simpa using hbs.symm
      subst hbs'
      exact .eofAcked par hpar
    | cons b rest =>
      simp only [List.head?_cons]
      exact .acked pre b rest par hbs hpar
  | acked pre b rest par hbs hpar =>
    simp only [rcvStep, decSym_wrong_par]
    have hne : (b :: pre.reverse).isEmpty = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.not_not]
    exact .acked pre b rest par hbs hpar
  | eofAcked par hpar =>
    simp only [rcvStep, encSym_ne_zero, ↓reduceIte, ← hpar]
    exact .eofAcked par hpar
  | closing par hpar =>
    have hstep : rcvStep (.closing bs) 0 = (0, .inr bs) := by simp [rcvStep]
    rw [hstep]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Phase 2 projection: once worker `j` enters `.phase2 .init`, it runs `loneProto` -/

/-- Project a multi-agent schedule `σ` starting at `t₀` onto agent `j.succ`. -/
def projSched {d : ℕ} (j : Fin (d + 1)) (t₀ : ℕ) (σ : ℕ → Fin (d + 2) × Bool) :
    ℕ → Fin 1 × Bool :=
  fun s => (0, decide ((σ (t₀ + s)).1 = j.succ) && (σ (t₀ + s)).2)

lemma fair_projSched {d : ℕ} (j : Fin (d + 1)) (t₀ : ℕ) {σ : ℕ → Fin (d + 2) × Bool}
    (hσ : Fair σ) : Fair (projSched j t₀ σ) := by
  intro i s
  obtain ⟨t', ht', hact⟩ := hσ j.succ (t₀ + s)
  refine ⟨t' - t₀, by omega, ?_⟩
  have hadd : t₀ + (t' - t₀) = t' := by omega
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [projSched, hadd, hact]

/-- `loneAct` only reads `v.entry` in `shAtTarget` and `dpAtTarget`. -/
def isLoneAtTarget {D : ℕ} : LoneState D → Bool
  | .shAtTarget .. => true
  | .dpAtTarget .. => true
  | _ => false

lemma loneAct_entry_indep {n B D : ℕ} {st : LoneState D} (h : isLoneAtTarget st = false)
    (deg bd : ℕ) (e₁ e₂ : Option (Fin D)) :
    loneAct n B D st ⟨deg, bd, e₁⟩ = loneAct n B D st ⟨deg, bd, e₂⟩ := by
  cases st <;> simp [isLoneAtTarget] at h <;> rfl

/-- Once worker `j` is at `h` in `.phase2 .init` with `getLab = 0` everywhere, its evolution from
`t₀` onward agrees step-for-step with the 1-agent run of `loneProto n (d + 1) D`. -/
theorem phase2_proj {V : Type*} [Fintype V] {d D : ℕ}
    {G : PortGraph V D} {h b : V} (h2 : TwoConnected G) (hhb : h ≠ b)
    (hdn : d + 1 ≤ Fintype.card V) (j : Fin (d + 1)) (σ : ℕ → Fin (d + 2) × Bool) (t₀ : ℕ)
    (hpos₀ : (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).pos j.succ = h)
    (hst₀ : (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).status j.succ = .here)
    (hstate₀ : (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).state j.succ = .wrk j (.phase2 .init))
    (hlab₀ : ∀ x, getLab ((run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).board x j.succ) = 0)
    (hown_all : ∀ t (i : Fin (d + 2)),
      teamOwner ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).state i) = i) :
    let n := Fintype.card V
    let P := teamProto n d D
    let Q₂ := loneProto n (d + 1) D
    let σj := projSched j t₀ σ
    ∀ s,
      let c := run (net G) b h P σ (t₀ + s)
      let c₂ := run (net G) b h Q₂ σj s
      c.pos j.succ = c₂.pos 0 ∧
      c.status j.succ = c₂.status 0 ∧
      (c₂.entry 0 ≠ none → c.entry j.succ = c₂.entry 0) ∧
      (c₂.entry 0 = none → c₂.status 0 = .here → isLoneAtTarget (c₂.state 0) = false) ∧
      c.state j.succ = .wrk j (.phase2 (c₂.state 0)) ∧
      (∀ x, getLab (c.board x j.succ) = c₂.board x) := by
  intro n P Q₂ σj s
  classical
  have hspec := (loneProto_spec (B := d + 1) h2 hhb (Nat.succ_pos d) hdn).1 σj
  induction s with
  | zero =>
    refine ⟨by simpa [run, Papers.BlackHoleModel.init] using hpos₀,
      by simpa [run, Papers.BlackHoleModel.init] using hst₀,
      fun h0 => absurd rfl h0,
      fun _ _ => rfl,
      by simpa [run, Papers.BlackHoleModel.init, Q₂, loneProto] using hstate₀,
      fun x => by simpa [run, Papers.BlackHoleModel.init, Q₂, loneProto] using hlab₀ x⟩
  | succ s ih =>
    obtain ⟨hpos, hst, hent, hnat, hstate, hlab⟩ := ih
    set c := run (net G) b h P σ (t₀ + s)
    set c₂ := run (net G) b h Q₂ σj s
    have hbok_next : BoardOk (run (net G) b h Q₂ σj (s + 1)).board (2 * (d + 1)) := (hspec (s + 1)).1
    change (step (net G) b P c (σ (t₀ + s))).pos j.succ = (step (net G) b Q₂ c₂ (σj s)).pos 0 ∧
      (step (net G) b P c (σ (t₀ + s))).status j.succ = (step (net G) b Q₂ c₂ (σj s)).status 0 ∧
      ((step (net G) b Q₂ c₂ (σj s)).entry 0 ≠ none →
        (step (net G) b P c (σ (t₀ + s))).entry j.succ = (step (net G) b Q₂ c₂ (σj s)).entry 0) ∧
      ((step (net G) b Q₂ c₂ (σj s)).entry 0 = none →
        (step (net G) b Q₂ c₂ (σj s)).status 0 = .here →
        isLoneAtTarget ((step (net G) b Q₂ c₂ (σj s)).state 0) = false) ∧
      (step (net G) b P c (σ (t₀ + s))).state j.succ = .wrk j (.phase2 ((step (net G) b Q₂ c₂ (σj s)).state 0)) ∧
      ∀ x, getLab ((step (net G) b P c (σ (t₀ + s))).board x j.succ) = (step (net G) b Q₂ c₂ (σj s)).board x
    rcases hσ : σ (t₀ + s) with ⟨i, fl⟩
    by_cases hij : i = j.succ ∧ fl = true
    · obtain ⟨rfl, rfl⟩ := hij
      have hσj : σj s = (0, true) := by simp [σj, projSched, hσ]
      rw [hσj]
      cases hs : c₂.status 0 with
      | here =>
        have hs1 : c.status j.succ = .here := by rw [hst, hs]
        simp only [step, ↓reduceIte, hs, hs1, actStep]
        have hlone_eq : loneAct n (d + 1) D (c₂.state 0)
            ⟨(net G).degree (c.pos j.succ), getLab (c.board (c.pos j.succ) j.succ), c.entry j.succ⟩ =
            loneAct n (d + 1) D (c₂.state 0) (viewOf (net G) c₂ 0) := by
          rw [hpos, hlab]
          by_cases he : c₂.entry 0 = none
          · exact loneAct_entry_indep (hnat he hs) _ _ _ _
          · rw [hent he]; rfl
        have hlab_le : (loneAct n (d + 1) D (c₂.state 0) (viewOf (net G) c₂ 0)).2.1 ≤ 2 * (d + 1) := by
          have := hbok_next.1 (c₂.pos 0)
          change (step (net G) b Q₂ c₂ (σj s)).board (c₂.pos 0) ≤ 2 * (d + 1) at this
          rw [hσj] at this
          simpa [step, hs, actStep, Q₂, loneProto] using this
        have hmin : min (loneAct n (d + 1) D (c₂.state 0) (viewOf (net G) c₂ 0)).2.1 (2 * (d + 1)) =
            (loneAct n (d + 1) D (c₂.state 0) (viewOf (net G) c₂ 0)).2.1 := Nat.min_eq_left hlab_le
        refine ⟨hpos, ?_, hent, ?_, ?_, fun x => ?_⟩
        · simp only [Function.update_self, hstate, P, teamProto, wrkAct, Q₂, loneProto]
          change afterAct (net G) (c.pos j.succ)
            (loneAct n (d + 1) D (c₂.state 0)
              ⟨(net G).degree (c.pos j.succ), getLab (c.board (c.pos j.succ) j.succ), c.entry j.succ⟩).2.2 =
            afterAct (net G) (c₂.pos 0) (loneAct n (d + 1) D (c₂.state 0) (viewOf (net G) c₂ 0)).2.2
          rw [hlone_eq, hpos]
        · intro _ hsh
          simp only [Function.update_self, Q₂, loneProto] at hsh ⊢
          have hnot_at : ∀ (st : LoneState D) (v : View ℕ D),
              v.deg = (net G).degree (c₂.pos 0) →
              afterAct (net G) (c₂.pos 0) (loneAct n (d + 1) D st v).2.2 = .here →
              isLoneAtTarget (loneAct n (d + 1) D st v).1 = false := by
            intro st v hvdeg ha
            cases st with
            | init => rfl
            | roundStart M =>
              unfold loneAct at ha ⊢; dsimp only at ha ⊢; split_ifs at ha ⊢ <;> rfl
            | shWalk M rt cu bl ph nl dg tgt =>
              cases ph with
              | nil => cases rt <;> rfl
              | cons r rs =>
                unfold loneAct at ha ⊢; dsimp only at ha ⊢
                split_ifs at ha ⊢ with hr
                · simp [afterAct, ← hvdeg, hr] at ha
                · rfl
            | shAtTarget M rt cu bl cp pr nl dg tgt =>
              unfold loneAct at ha ⊢; dsimp only at ha ⊢; split_ifs at ha ⊢ <;> rfl
            | shScan M rt cu dg tgt am =>
              cases rt <;> rfl
            | dpLabel M rt cu X nl lm =>
              cases rt <;> rfl
            | dpWalk M rt cu X dx nl lm nc =>
              unfold loneAct at ha ⊢; dsimp only at ha ⊢
              split_ifs at ha ⊢
              · rfl
              · cases rt <;> rfl
            | dpDFS M rt ru X dx nl lm nc stk =>
              cases stk with
              | nil => rfl
              | cons fr rest =>
                rcases fr with ⟨u, ps, ret⟩
                unfold loneAct at ha ⊢; dsimp only at ha ⊢
                split_ifs at ha ⊢
                · cases ret <;> rfl
                · cases hdw : ps.dropWhile (fun p => M.isRes u p) with
                  | nil => cases ret <;> rfl
                  | cons p ps'' =>
                    simp only [hdw] at ha ⊢
                    split_ifs at ha ⊢ with hp
                    · rw [hvdeg] at hp; simp only [afterAct, hp, ↓reduceIte] at ha; cases ha
                    · rfl
            | dpAtTarget M rt ru X dx nl lm nc u p ps ret stk =>
              unfold loneAct; dsimp only; split_ifs <;> rfl
            | cleanup M rt =>
              cases rt <;> rfl
          exact hnot_at (c₂.state 0) (viewOf (net G) c₂ 0) rfl hsh
        · simp only [Function.update_self, hstate, P, teamProto, wrkAct, Q₂, loneProto]
          change TeamState.wrk j (WrkState.phase2 (loneAct n (d + 1) D (c₂.state 0)
              ⟨(net G).degree (c.pos j.succ), getLab (c.board (c.pos j.succ) j.succ), c.entry j.succ⟩).1) =
            TeamState.wrk j (WrkState.phase2 (loneAct n (d + 1) D (c₂.state 0) (viewOf (net G) c₂ 0)).1)
          rw [hlone_eq]
        · by_cases hxp : x = c.pos j.succ
          · subst hxp
            have hxp2 : c.pos j.succ = c₂.pos 0 := hpos
            simp only [Function.update_self, hstate, P, teamProto, wrkAct, Q₂, loneProto,
              getLab_packWrk (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
            rw [← hxp2, Function.update_self]
            change min (loneAct n (d + 1) D (c₂.state 0)
              ⟨(net G).degree (c.pos j.succ), getLab (c.board (c.pos j.succ) j.succ), c.entry j.succ⟩).2.1
              (2 * (d + 1)) = (loneAct n (d + 1) D (c₂.state 0) (viewOf (net G) c₂ 0)).2.1
            rw [hlone_eq, hmin]
          · have hxp2 : x ≠ c₂.pos 0 := by rwa [← hpos]
            simp only [Function.update_of_ne hxp, Function.update_of_ne hxp2, hlab]
      | transit p =>
        have hs1 : c.status j.succ = .transit p := by rw [hst, hs]
        simp only [step, ↓reduceIte, hs, hs1, arriveStep, hpos]
        by_cases hnb : (net G).nbr (c₂.pos 0) p = b
        · simp only [hnb, ↓reduceIte]
          refine ⟨hpos, by simp, hent, fun _ h => by simp at h, hstate, hlab⟩
        · simp only [hnb, ↓reduceIte]
          refine ⟨by simp, by simp, fun _ => by simp, fun h => by simp at h, hstate, hlab⟩
      | dead =>
        have hs1 : c.status j.succ = .dead := by rw [hst, hs]
        have hstep1 : step (net G) b P c (j.succ, true) = c := by simp [step, hs1]
        have hstep2 : step (net G) b Q₂ c₂ (0, true) = c₂ := by simp [step, hs]
        rw [hstep1, hstep2]
        exact ⟨hpos, hst, hent, hnat, hstate, hlab⟩
      | done out =>
        have hs1 : c.status j.succ = .done out := by rw [hst, hs]
        have hstep1 : step (net G) b P c (j.succ, true) = c := by simp [step, hs1]
        have hstep2 : step (net G) b Q₂ c₂ (0, true) = c₂ := by simp [step, hs]
        rw [hstep1, hstep2]
        exact ⟨hpos, hst, hent, hnat, hstate, hlab⟩
    · have hσj : σj s = (0, false) := by
        simp only [σj, projSched, hσ]
        by_cases hi : i = j.succ
        · subst hi; have hf : fl = false := by cases fl <;> simp_all
          simp [hf]
        · simp [hi]
      rw [hσj]; simp only [step, Bool.false_eq_true, ↓reduceIte]
      cases fl with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hpos, hst, hent, hnat, hstate, hlab⟩
      | true =>
        have hne : i ≠ j.succ := fun he => hij ⟨he, rfl⟩
        simp only [↓reduceIte]
        cases hsi : c.status i with
        | here =>
          simp only [actStep, Function.update_of_ne hne.symm]
          refine ⟨hpos, hst, hent, hnat, hstate, fun x => ?_⟩
          by_cases hxp : x = c.pos i
          · subst hxp; rw [Function.update_self]
            have hown_i := hown_all (t₀ + s) i
            have hother := (teamProto_own_board n d D (c.state i) (viewOf (net G) c i)).1 j.succ (by rw [hown_i]; exact hne.symm)
            rw [hother]; exact hlab _
          · rw [Function.update_of_ne hxp]; exact hlab x
        | transit p =>
          simp only [arriveStep]
          by_cases hnb : (net G).nbr (c.pos i) p = b <;>
            simp only [hnb, ↓reduceIte, Function.update_of_ne hne.symm] <;>
            exact ⟨hpos, hst, hent, hnat, hstate, hlab⟩
        | dead => exact ⟨hpos, hst, hent, hnat, hstate, hlab⟩
        | done out => exact ⟨hpos, hst, hent, hnat, hstate, hlab⟩

/-! ### Phase 1 global invariant (`TeamInv`), token budget, and death bound -/

section TeamProof
open Classical

def secMap {D d : ℕ} (dg₀ : ℕ) : SecState D d → GMap D
  | .init => GMap.init dg₀
  | .main M .. | .recving M .. | .sending M .. => M

def secOut {D d : ℕ} : SecState D d → List (ℕ × Fin D)
  | .init => []
  | .main _ out .. | .recving _ out .. | .sending _ out .. => out

def secLock {D d : ℕ} : SecState D d → Option (Fin (d + 1))
  | .init => none
  | .main _ _ lk .. | .recving _ _ lk .. | .sending _ _ lk .. => lk

def secPend {D d : ℕ} : SecState D d → Fin (d + 1) → Option (Req D)
  | .init => fun _ => none
  | .main _ _ _ pend .. | .recving _ _ _ pend .. | .sending _ _ _ pend .. => pend

def secRcvOf {D d : ℕ} (j : Fin (d + 1)) : SecState D d → Option RcvState
  | .recving _ _ _ _ j' rcv => if j' = j then some rcv else none
  | _ => none

def secSndOf {D d : ℕ} (j : Fin (d + 1)) : SecState D d → Option SndState
  | .sending _ _ _ _ _ j' snd => if j' = j then some snd else none
  | _ => none

def isPhase2 {D : ℕ} : WrkState D → Bool
  | .phase2 _ => true
  | _ => false

/-- Token budget per agent for `teamProto` in degree class `d`: `(2 * (d + 1) + 2) * (teamRadix d) ^ (d + 2)`. -/
def teamTau0 (d : ℕ) : ℕ := (2 * (d + 1) + 2) * (teamRadix d) ^ (d + 2)

/-- A Phase 1 move: a move by a worker that is not in `.phase2`. -/
def IsP1Move {V : Type*} {D d : ℕ}
    (c c' : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)) (i : Fin (d + 2)) : Prop :=
  IsMove c c' i ∧ match c.state i with | .wrk _ (.phase2 _) => False | _ => True

/-- A Phase 2 move by worker `j`. -/
def IsP2Move {V : Type*} {D d : ℕ}
    (c c' : Config V (TeamState D d) (Fin (d + 2) → ℕ) D (d + 2)) (j : Fin (d + 1)) : Prop :=
  IsMove c c' j.succ ∧ ∃ lst, c.state j.succ = .wrk j (.phase2 lst)

/-- Number of Phase 1 moves before `T`. -/
noncomputable def p1MovesBefore {V : Type*} {D d : ℕ} (N : Net V D) (b h : V)
    (n : ℕ) (σ : ℕ → Fin (d + 2) × Bool) (T : ℕ) : ℕ :=
  ((Finset.range T).filter (fun t =>
    IsP1Move (run N b h (teamProto n d D) σ t) (run N b h (teamProto n d D) σ (t + 1)) (σ t).1)).card

/-- Number of Phase 2 moves by worker `j` before `T`. -/
noncomputable def p2MovesBefore {V : Type*} {D d : ℕ} (N : Net V D) (b h : V)
    (n : ℕ) (σ : ℕ → Fin (d + 2) × Bool) (j : Fin (d + 1)) (T : ℕ) : ℕ :=
  ((Finset.range T).filter (fun t =>
    (σ t).1 = j.succ ∧
    IsP2Move (run N b h (teamProto n d D) σ t) (run N b h (teamProto n d D) σ (t + 1)) j)).card

/-- Every move is either a Phase 1 move or a Phase 2 move of some worker `j`. -/
lemma movesBefore_le_p1_add_p2 {V : Type*} {D d : ℕ} (N : Net V D) (b h : V)
    (n : ℕ) (σ : ℕ → Fin (d + 2) × Bool) (T : ℕ)
    (hown : ∀ t (i : Fin (d + 2)), teamOwner ((run N b h (teamProto n d D) σ t).state i) = i) :
    movesBefore N b h (teamProto n d D) σ T ≤
      p1MovesBefore N b h n σ T + ∑ j : Fin (d + 1), p2MovesBefore N b h n σ j T := by
  unfold movesBefore p1MovesBefore p2MovesBefore
  let S := (Finset.range T).filter (fun t =>
    IsMove (run N b h (teamProto n d D) σ t) (run N b h (teamProto n d D) σ (t + 1)) (σ t).1)
  let S1 := (Finset.range T).filter (fun t =>
    IsP1Move (run N b h (teamProto n d D) σ t) (run N b h (teamProto n d D) σ (t + 1)) (σ t).1)
  let S2 : Fin (d + 1) → Finset ℕ := fun j => (Finset.range T).filter (fun t =>
    (σ t).1 = j.succ ∧
    IsP2Move (run N b h (teamProto n d D) σ t) (run N b h (teamProto n d D) σ (t + 1)) j)
  have hsub : S ⊆ S1 ∪ Finset.univ.biUnion S2 := by
    intro t ht
    simp only [S, Finset.mem_filter] at ht
    obtain ⟨htR, hmv⟩ := ht
    cases hst : (run N b h (teamProto n d D) σ t).state (σ t).1 with
    | sec _ =>
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htR, hmv, by rw [hst]; trivial⟩)
    | wrk j wst =>
      have hj_eq : (σ t).1 = j.succ := by
        have := hown t (σ t).1; rw [hst] at this; exact this.symm
      cases wst with
      | phase2 lst =>
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
        refine Finset.mem_filter.mpr ⟨htR, hj_eq, ?_, lst, ?_⟩
        · rwa [← hj_eq]
        · rwa [← hj_eq]
      | _ =>
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htR, hmv, by rw [hst]; trivial⟩)
  calc S.card ≤ (S1 ∪ Finset.univ.biUnion S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + (Finset.univ.biUnion S2).card := Finset.card_union_le _ _
    _ ≤ S1.card + ∑ j : Fin (d + 1), (S2 j).card := Nat.add_le_add_left Finset.card_biUnion_le _

/-- Token budget follows from the board-shape invariants: every agent uses at most `teamTau0 d` tokens. -/
lemma budget_of_shape {V : Type*} [Fintype V] {d : ℕ} (h : V)
    (bd : V → Fin (d + 2) → ℕ)
    (hlt : ∀ x i, bd x i < teamRadix d)
    (hsec_off : ∀ x, x ≠ h → bd x 0 = 0)
    (hwrk_ch_off : ∀ j : Fin (d + 1), ∀ x, x ≠ h → getWDat (bd x j.succ) = 0 ∧ getWAck (bd x j.succ) = 0)
    (hwrk_tok : ∀ j : Fin (d + 1), (Finset.univ.filter (fun x : V => getTok (bd x j.succ) ≠ 0)).card ≤ 1)
    (hwrk_lab : ∀ j : Fin (d + 1), (Finset.univ.filter (fun x : V => getLab (bd x j.succ) ≠ 0)).card ≤ 2 * (d + 1))
    (i : Fin (d + 2)) :
    ∑ x : V, bd x i * (teamRadix d) ^ i.val ≤ teamTau0 d := by
  set R := teamRadix d
  have hRpos : 0 < R := teamRadix_pos d
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.val_zero]
    have hsum : ∑ x : V, bd x 0 * R ^ 0 = bd h 0 := by
      rw [Finset.sum_eq_single h]
      · simp
      · intro x _ hxh; simp [hsec_off x hxh]
      · intro hh; exact absurd (Finset.mem_univ h) hh
    rw [hsum]
    have h1 : bd h 0 < R := hlt h 0
    have h2 : R ≤ R ^ (d + 2) := Nat.le_self_pow (by omega) R
    unfold teamTau0
    nlinarith
  | succ j =>
    let nz : Finset V := Finset.univ.filter (fun x : V => bd x j.succ ≠ 0)
    have hnz_sub : nz ⊆ {h} ∪ Finset.univ.filter (fun x : V => getTok (bd x j.succ) ≠ 0) ∪
        Finset.univ.filter (fun x : V => getLab (bd x j.succ) ≠ 0) := by
      intro x hx
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases hxh : x = h
      · subst hxh; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      · obtain ⟨hwd, hwa⟩ := hwrk_ch_off j x hxh
        by_cases htk : getTok (bd x j.succ) ≠ 0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk⟩))
        · push Not at htk
          have hlb : getLab (bd x j.succ) ≠ 0 := by
            intro hlb0; apply hx
            unfold getWDat at hwd; unfold getWAck at hwa; unfold getTok at htk; unfold getLab at hlb0
            omega
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlb⟩)
    have hnz_card : nz.card ≤ 2 * (d + 1) + 2 := by
      have h1 := Finset.card_le_card hnz_sub
      have h2 := Finset.card_union_le ({h} ∪ Finset.univ.filter (fun x : V => getTok (bd x j.succ) ≠ 0))
        (Finset.univ.filter (fun x : V => getLab (bd x j.succ) ≠ 0))
      have h3 := Finset.card_union_le {h} (Finset.univ.filter (fun x : V => getTok (bd x j.succ) ≠ 0))
      have ht := hwrk_tok j
      have hl := hwrk_lab j
      simp only [Finset.card_singleton] at h3
      omega
    have hsum_eq : ∑ x : V, bd x j.succ * R ^ j.succ.val = ∑ x ∈ nz, bd x j.succ * R ^ j.succ.val := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hnx => ?_
      simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnx
      simp [hnx]
    rw [hsum_eq]
    have hpow_le : R * R ^ j.succ.val ≤ R ^ (d + 2) := by
      have hle : j.succ.val + 1 ≤ d + 2 := by have := j.isLt; simp [Fin.val_succ]; omega
      calc R * R ^ j.succ.val = R ^ (j.succ.val + 1) := by rw [pow_succ']
        _ ≤ R ^ (d + 2) := Nat.pow_le_pow_right hRpos hle
    calc ∑ x ∈ nz, bd x j.succ * R ^ j.succ.val
        ≤ ∑ _x ∈ nz, R * R ^ j.succ.val := Finset.sum_le_sum fun x _ =>
          Nat.mul_le_mul_right _ (le_of_lt (hlt x j.succ))
      _ = nz.card * (R * R ^ j.succ.val) := by simp
      _ ≤ (2 * (d + 1) + 2) * R ^ (d + 2) := Nat.mul_le_mul hnz_card hpow_le
      _ = teamTau0 d := rfl

/-- At most `G.degree b ≤ d` workers can die in Phase 1 when dead workers own distinct ports of
`M` leading to `b`. -/
lemma at_most_d_dead_p1 {V : Type*} [Fintype V] {d D : ℕ}
    {G : PortGraph V D} {h b : V} {M : GMap D} {emb : ℕ → V}
    (hc : MapCorrect G h b M emb) (hdeg_b : G.degree b ≤ d)
    (deadP1 : Finset (Fin (d + 1)))
    (assigned : Fin (d + 1) → Option (ℕ × Fin D))
    (hinj : ∀ j₁ j₂ e, assigned j₁ = some e → assigned j₂ = some e → j₁ = j₂)
    (hdead : ∀ j ∈ deadP1, ∃ u p, assigned j = some (u, p) ∧ u < M.sz ∧
      p.val < G.degree (emb u) ∧ G.nbr (emb u) p = b) :
    deadP1.card ≤ d := by
  by_cases hemp : deadP1 = ∅
  · simp [hemp]
  · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    obtain ⟨u₀, p₀, -, -, hp₀, -⟩ := hdead j₀ hj₀
    have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) p₀.isLt
    let f : Fin (d + 1) → Fin D := fun j =>
      if hj : j ∈ deadP1 then
        let u := (hdead j hj).choose
        let p := (hdead j hj).choose_spec.choose
        G.rev (emb u) p
      else ⟨0, hD⟩
    have hle : deadP1.card ≤ (Finset.univ.filter (fun q : Fin D => q.val < G.degree b)).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro j hj
        have hj' : j ∈ deadP1 := Finset.mem_coe.mp hj
        simp only [f, hj', ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hspec := (hdead j hj').choose_spec.choose_spec
        have hrev := G.rev_valid (emb (hdead j hj').choose) (hdead j hj').choose_spec.choose hspec.2.2.1
        rw [hspec.2.2.2] at hrev
        exact hrev
      · intro j₁ hj₁ j₂ hj₂ hfeq
        have hj₁' : j₁ ∈ deadP1 := Finset.mem_coe.mp hj₁
        have hj₂' : j₂ ∈ deadP1 := Finset.mem_coe.mp hj₂
        simp only [f, hj₁', hj₂', ↓reduceDIte] at hfeq
        set u₁ := (hdead j₁ hj₁').choose
        set p₁ := (hdead j₁ hj₁').choose_spec.choose
        have hs₁ := (hdead j₁ hj₁').choose_spec.choose_spec
        set u₂ := (hdead j₂ hj₂').choose
        set p₂ := (hdead j₂ hj₂').choose_spec.choose
        have hs₂ := (hdead j₂ hj₂').choose_spec.choose_spec
        have hrev1 : G.nbr b (G.rev (emb u₁) p₁) = emb u₁ := by
          rw [← hs₁.2.2.2]; exact G.rev_spec _ _ hs₁.2.2.1
        have hrev2 : G.nbr b (G.rev (emb u₂) p₂) = emb u₂ := by
          rw [← hs₂.2.2.2]; exact G.rev_spec _ _ hs₂.2.2.1
        have hemb_eq : emb u₁ = emb u₂ := by rw [← hrev1, hfeq, hrev2]
        have hu_eq : u₁ = u₂ := hc.emb_inj u₁ hs₁.2.1 u₂ hs₂.2.1 hemb_eq
        have hp_eq : p₁ = p₂ := by
          by_contra hne
          have := G.nbr_inj (emb u₁) p₁ p₂ hs₁.2.2.1 (by rw [hu_eq]; exact hs₂.2.2.1) hne
          exact this (by rw [hs₁.2.2.2, hu_eq, hs₂.2.2.2])
        exact hinj j₁ j₂ (u₁, p₁) hs₁.1 (by rw [hu_eq, hp_eq]; exact hs₂.1)
    have hcard_b : (Finset.univ.filter (fun q : Fin D => q.val < G.degree b)).card ≤ G.degree b := by
      have h1 : (Finset.univ.filter (fun q : Fin D => q.val < G.degree b)).card ≤
          (Finset.range (G.degree b)).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun q hq => Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2))
          (fun _ _ _ _ h => Fin.ext h)
      simpa using h1
    exact (hle.trans hcard_b).trans hdeg_b

end TeamProof

end MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs
