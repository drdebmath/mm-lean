module

public import MobilityMatters.Survey.MapConstruction.MergeTree.Complete

@[expose] public section

/-!
# MERGE-TREE: the phases, and their moves

Hub task 6809.

| [Das2007Map] | Lean | status |
|---|---|---|
| p.41, COMPARE-TOKEN | `cmp_safe` | PROVED |
| p.41, a defeated agent returns to its bridge and hands over its map | `handOver_safe` | PROVED |
| the phases, with phase `k` (failure) | `phase_safe` | PROVED |
| Theorem 5.3, p.45: `O(m)` moves in a phase | `phase_safe` (five times the length of the walk), `sum_cost_le` | PROVED |
-/

namespace MobilityMatters.Survey.MapConstruction.MergeTree

variable {n k : ℕ} {G : MapGraph n} {home : Fin k → Fin n} {F : Forest n k} {i : Fin k} {r : ℕ}

/-! ## Reading in the phase `r` -/

/-- Everything `i` has to write at a rank below `ρ` is written. -/
def Before (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) (i : Fin k) (ρ : Rank)
    (K : Set (Fact n)) : Prop := ∀ ρ' < ρ, ∀ f, Duty G home F i ρ' f → f ∈ K

theorem Before.mono {ρ : Rank} {K K' : Set (Fact n)} (h : Before G home F i ρ K) (hK : K ⊆ K') :
    Before G home F i ρ K' := fun ρ' h1 f h2 => hK (h ρ' h1 f h2)

theorem ltTok_iff (hF : Good G home F) {i j : Fin k} (hi : Act home F i) (hj : Act home F j) :
    ltTok ((nodesOf (F.L j)).length, (homsOf (F.L j)).length)
      ((nodesOf (F.L i)).length, (homsOf (F.L i)).length) ↔ T F j < T F i := by
  have h1 := hF.homs_le hi
  have h2 := hF.homs_le hj
  unfold ltTok T
  generalize (nodesOf (F.L i)).length = a at *
  generalize (nodesOf (F.L j)).length = b at *
  simp only
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · have : (b + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul] at this
      omega
    · omega
  · intro h
    rcases lt_trichotomy b a with h3 | rfl | h3
    · exact Or.inl h3
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (a + 1) * (k + 1) ≤ b * (k + 1) := Nat.mul_le_mul_right _ h3
      rw [Nat.add_mul] at this
      omega

theorem readTok_safe {P : ℕ × ℕ → Prog} {v : Fin n} {K : Set (Fact n)} {μ : ℕ}
    (hr : r < lastPhase G home F)
    (hD : Before G home F i (toLex (r, 1 + T (seq G F r) i)) K)
    (h : ∀ K', K ⊆ K' → Safe G (sys G home F) i
      (P (ncnt G F r ((seq G F r).own v), acnt G F r ((seq G F r).own v))) v K' μ) :
    Safe G (sys G home F) i (readTok r P) v K μ := by
  set t : ℕ × ℕ := (ncnt G F r ((seq G F r).own v), acnt G F r ((seq G F r).own v)) with ht
  refine .read (P := P t) (.tok r t.1 t.2) _ _ _ (lex_lt.2 (Or.inr ⟨rfl, by omega⟩))
    (Duty.tok hr rfl) hD (fun B x hB hKB hx => ?_) (h _ (Set.subset_insert _ _))
  have hu : ∀ t' : ℕ × ℕ, Sym.tok r t'.1 t'.2 ∈ x → t' = t := fun t' h' =>
    have h2 := hB.1 _ ((hx _).1 h')
    Prod.ext h2.1 h2.2
  exact ⟨⟨fun ⟨t', h'⟩ => hu t' h' ▸ h', fun h' => ⟨_, h'⟩⟩, fun h' => by rw [getTok_eq h' hu]⟩

theorem awaitDf_safe {P : Prog} {v : Fin n} {K : Set (Fact n)} {μ : ℕ} {d : Fin n × ℕ}
    (hr : r < lastPhase G home F) (hD : Before G home F i (toLex (r, 1 + T (seq G F r) i)) K)
    (hd : Bridge G F r ((seq G F r).own v) d)
    (hT : T (seq G F r) ((seq G F r).own v) < T (seq G F r) i)
    (h : Safe G (sys G home F) i P v (insert (v, .df r) K) μ) :
    Safe G (sys G home F) i (awaitDf r P) v K μ :=
  .read (P := P) (.df r) _ _ _ (lex_lt.2 (Or.inr ⟨rfl, by omega⟩)) (Duty.df hr rfl hd) hD
    (fun _ _ _ _ _ => ⟨Iff.rfl, fun _ => rfl⟩) h

theorem askAdd_yes {P P' : Prog} {w v : Fin n} {p q : ℕ} {K : Set (Fact n)} {μ : ℕ}
    (hd : Bridge G F r ((seq G F r).own v) (v, q)) (ho : opp G (v, q) = (w, p))
    (hK : (v, .df r) ∈ K) (h : Safe G (sys G home F) i P w K μ) :
    Safe G (sys G home F) i (askAdd r p P P') w K μ := by
  refine .test (P := P) (fun B x hB hKB hx => ⟨trivial, ite_eq_left ?_⟩) h
  have := hB.2 _ (hKB hK) _ ⟨v, r, (v, q), rfl, hd, rfl⟩
  rw [ho] at this
  exact (hx _).2 this

theorem askAdd_no {P P' : Prog} {w : Fin n} {p : ℕ} {K : Set (Fact n)} {μ : ℕ}
    (hd : ¬ Bridge G F r ((seq G F r).own (opp G (w, p)).1) (opp G (w, p)))
    (h : Safe G (sys G home F) i P' w K μ) :
    Safe G (sys G home F) i (askAdd r p P P') w K μ := by
  refine .test (P := P') (fun B x hB hKB hx => ⟨trivial, ite_eq_right fun h' => ?_⟩) h
  exact hd (hB.1 _ ((hx _).1 h')).2

theorem readMail_safe (hF : Good G home (seq G F r)) {P : List Item → Prog} {w v : Fin n}
    {p q : ℕ} {K : Set (Fact n)} {μ : ℕ}
    (hr : r < lastPhase G home F) (hD : Before G home F i (toLex (r, 1 + T (seq G F r) i)) K)
    (hd : Bridge G F r ((seq G F r).own v) (v, q)) (ho : opp G (v, q) = (w, p))
    (ho' : opp G (w, p) = (v, q)) (hT : T (seq G F r) ((seq G F r).own v) < T (seq G F r) i)
    (h : ∀ K', K ⊆ K' → Safe G (sys G home F) i
      (P ((handed G (seq G F r) ((seq G F r).own v)).map (proj G))) w K' μ) :
    Safe G (sys G home F) i (readMail r p P) w K μ := by
  set M := (handed G (seq G F r) ((seq G F r).own v)).map (proj G) with hM
  have hdu : Duty G home F ((seq G F r).own v) (toLex (r, 1 + T (seq G F r) ((seq G F r).own v)))
      (w, .mail r p M) := by
    have := Duty.mail hr (hF.own_act v) hd
    rwa [ho] at this
  refine .read (P := P M) (.mail r p M) _ _ _ (lex_lt.2 (Or.inr ⟨rfl, by omega⟩)) hdu hD
    (fun B x hB hKB hx => ?_) (h _ (Set.subset_insert _ _))
  have hu : ∀ M', Sym.mail r p M' ∈ x → M' = M := fun M' h' => by
    have h2 : M' = _ := hB.1 _ ((hx _).1 h')
    rw [h2, ho']
  exact ⟨⟨fun ⟨t', h'⟩ => hu t' h' ▸ h', fun h' => ⟨_, h'⟩⟩, fun h' => by rw [getMail_eq h' hu]⟩

/-! ## COMPARE-TOKEN -/

/-- What the agent remembers of its bridge is right, when `pre` is done. -/
def BrOK (G : MapGraph n) (F : Forest n k) (r : ℕ) (i : Fin k) (pre : List (GItem n k))
    (br : Option Br) (K : Set (Fact n)) : Prop :=
  (br = none ∧ ∀ x ∈ pre, ¬ big G (seq G F r) i x) ∨
    ∃ a d b, spl G (seq G F r) i = some (a, (false, .dart d), b) ∧
      br = some ⟨a.map (proj G), d.2, (opp G d).2,
        (a.flatMap (blk G (seq G F r) i)).map (proj G), b.map (proj G)⟩ ∧
      ∀ v, (seq G F r).own v = i → (v, .df r) ∈ K

theorem BrOK.mono {pre : List (GItem n k)} {br : Option Br} {K K' : Set (Fact n)}
    (h : BrOK G F r i pre br K) (hK : K ⊆ K') : BrOK G F r i pre br K' := by
  rcases h with h | ⟨a, d, b, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, d, b, h1, h2, fun v hv => hK (h3 v hv)⟩

theorem BrOK.snoc {pre : List (GItem n k)} {br : Option Br} {K : Set (Fact n)} {x : GItem n k}
    (h : BrOK G F r i pre br K) (hx : ¬ big G (seq G F r) i x ∨ br ≠ none) :
    BrOK G F r i (pre ++ [x]) br K := by
  rcases h with ⟨h1, h2⟩ | h
  · refine Or.inl ⟨h1, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact h2 y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact hx.resolve_right (fun h => h h1)
  · exact Or.inr h

theorem cmp_safe (hG : Good G home (seq G F r)) (hr : r < lastPhase G home F)
    (hi : Act home (seq G F r) i) {P : List Item → Option Br → Prog} {μ : ℕ} {K₀ : Set (Fact n)}
    (hP : ∀ K', K₀ ⊆ K' → ∀ br, BrOK G F r i ((seq G F r).L i) br K' →
      Safe G (sys G home F) i
        (P ((((seq G F r).L i).flatMap (blk G (seq G F r) i)).map (proj G)) br) (home i) K' μ)
    (todo pre : List (GItem n k)) (br : Option Br) (v : Fin n) (K : Set (Fact n)) (hK : K₀ ⊆ K)
    (hL : (seq G F r).L i = pre ++ todo) (hpre : Tour G home (home i) pre v)
    (htodo : Tour G home v todo (home i))
    (hD : Before G home F i (toLex (r, 1 + T (seq G F r) i)) K) (hbr : BrOK G F r i pre br K) :
    Safe G (sys G home F) i
      (cmp r (ncnt G F r i, acnt G F r i) P (todo.map (proj G)) (pre.map (proj G))
        ((pre.flatMap (blk G (seq G F r) i)).map (proj G)) br) v K
      (μ + 2 * dl todo + if br = none then dl ((seq G F r).L i) else 0) := by
  induction todo generalizing pre br v K with
  | nil =>
    cases htodo
    rw [List.append_nil] at hL
    rw [← hL] at hbr ⊢
    simp only [List.map_nil, cmp]
    exact (hP K hK br hbr).mono subset_rfl (by simp only [dl_nil]; omega)
  | cons x l ih =>
    obtain ⟨b, κ⟩ := x
    obtain ⟨h1, h2⟩ := htodo
    have hL' : (seq G F r).L i = (pre ++ [(b, κ)]) ++ l := by rw [hL]; simp
    have hxL : (b, κ) ∈ (seq G F r).L i := by rw [hL]; simp
    have hpre' : Tour G home (home i) (pre ++ [(b, κ)]) (tgt G home (b, κ)) :=
      (tour_append G home).2 ⟨v, hpre, h1, rfl⟩
    have h3 := fun br K hK hD hbr => ih (pre ++ [(b, κ)]) br _ K hK hL' hpre' h2 hD hbr
    have hmp : (pre ++ [(b, κ)]).map (proj G) = pre.map (proj G) ++ [proj G (b, κ)] := by simp
    have hfl : ((pre ++ [(b, κ)]).flatMap (blk G (seq G F r) i)).map (proj G) =
        (pre.flatMap (blk G (seq G F r) i)).map (proj G) ++
          (blk G (seq G F r) i (b, κ)).map (proj G) := by simp
    rw [hmp, hfl] at h3
    cases κ with
    | node w =>
      have h4 : tgt G home (b, Key.node (k := k) w) = v := by cases b <;> exact h1
      have h9 : proj G (b, Key.node (k := k) w) = .node := by cases b <;> rfl
      have h5 : blk G (seq G F r) i (b, Key.node w) = [(b, Key.node w)] := by cases b <;> rfl
      rw [h4, h5] at h3
      simp only [List.map_cons, List.map_nil, h9, cmp, dl_node] at h3 ⊢
      exact h3 br K hK hD (hbr.snoc (Or.inl (by cases b <;> exact id)))
    | hom w =>
      have h4 : tgt G home (b, Key.hom (n := n) w) = v := by cases b <;> exact h1
      have h9 : proj G (b, Key.hom (n := n) w) = .home := by cases b <;> rfl
      have h5 : blk G (seq G F r) i (b, Key.hom w) = [(b, Key.hom w)] := by cases b <;> rfl
      rw [h4, h5] at h3
      simp only [List.map_cons, List.map_nil, h9, cmp, dl_hom] at h3 ⊢
      exact h3 br K hK hD (hbr.snoc (Or.inl (by cases b <;> exact id)))
    | dart d =>
      obtain ⟨hd, hown⟩ := hG.mem_dart hi hxL
      simp only [src] at h1
      subst h1
      cases b with
      | true =>
        have h5 : blk G (seq G F r) i (true, Key.dart d) = [(true, Key.dart d)] := rfl
        rw [h5] at h3
        simp only [List.map_cons, List.map_nil, proj, cmp, dl_dart, tgt] at h3 ⊢
        exact (Safe.go hd (h3 br K hK hD (hbr.snoc (Or.inl id)))).mono subset_rfl (by omega)
      | false =>
        have hoo : opp G ((opp G d).1, (opp G d).2) = d := opp_opp G hd
        have hov := opp_valid G hd
        simp only [tgt, src] at h3
        simp only [List.map_cons, proj, cmp, dl_dart] at h3 ⊢
        have hja := hG.own_act (opp G d).1
        -- going back to the own node costs one move
        have back : ∀ {P' : Prog} {K' : Set (Fact n)} {ν : ℕ},
            Safe G (sys G home F) i P' d.1 K' ν →
            Safe G (sys G home F) i (.go (opp G d).2 P') (opp G d).1 K' (ν + 1) := by
          intro P' K' ν h
          refine .go hov ?_
          rw [hoo]; exact h
        refine (Safe.go (μ := μ + 2 * dl l + (if br = none then dl ((seq G F r).L i) else 0) + 1)
          hd (readTok_safe hr hD fun K₁ hK₁ => ?_)).mono subset_rfl (by omega)
        have hlt := ltTok_iff hG hi hja
        have hgt := ltTok_iff hG hja hi
        by_cases c1 : ltTok (ncnt G F r ((seq G F r).own (opp G d).1),
            acnt G F r ((seq G F r).own (opp G d).1)) (ncnt G F r i, acnt G F r i)
        · -- the Token there is smaller
          rw [ite_eq_left c1]
          have hT : T (seq G F r) ((seq G F r).own (opp G d).1) < T (seq G F r) i := hlt.1 c1
          have hnb : ¬ big G (seq G F r) i (false, .dart d) := fun h => by
            simp only [big] at h; omega
          have hbr' : ∃ e, Bridge G F r ((seq G F r).own (opp G d).1) e := by
            have := hG.small_defeated hov (by rw [hoo, hown]; exact hT)
            obtain ⟨⟨a, x, b⟩, hs⟩ := Option.ne_none_iff_exists'.1 this
            obtain ⟨e, rfl, -⟩ := spl_some hs
            exact ⟨e, a, b, hs⟩
          obtain ⟨e, he⟩ := hbr'
          refine awaitDf_safe hr (hD.mono hK₁) he hT (back ?_)
          have hsub : K ⊆ insert ((opp G d).1, .df r) K₁ := hK₁.trans (Set.subset_insert _ _)
          by_cases hB : Bridge G F r ((seq G F r).own (opp G d).1) (opp G d)
          · -- it asked to be added here
            have hJ : Joins G (seq G F r) i d := ⟨hT, hB⟩
            refine askAdd_yes (v := (opp G d).1) (q := (opp G d).2) hB hoo (Set.mem_insert _ _) ?_
            refine readMail_safe hG hr (hD.mono hsub) (v := (opp G d).1) (q := (opp G d).2) hB hoo
              rfl hT fun K₂ hK₂ => ?_
            have h6 := h3 br K₂ (hK.trans (hsub.trans hK₂)) (hD.mono (hsub.trans hK₂))
              ((hbr.mono (hsub.trans hK₂)).snoc (Or.inl hnb))
            have h7 : (blk G (seq G F r) i (false, .dart d)).map (proj G) =
                .tree d.2 (opp G d).2 ::
                  ((handed G (seq G F r) ((seq G F r).own (opp G d).1)).map (proj G) ++
                    [.tree (opp G d).2 d.2]) := by
              have h8 : opp G (opp G d) = d := hoo
              simp [blk, hJ, proj, h8]
            rw [h7] at h6
            exact h6
          · -- it goes elsewhere
            have hJ : ¬ Joins G (seq G F r) i d := fun h => hB h.2
            refine askAdd_no hB ?_
            have h6 := h3 br _ (hK.trans hsub) (hD.mono hsub) ((hbr.mono hsub).snoc (Or.inl hnb))
            have h7 : (blk G (seq G F r) i (false, .dart d)).map (proj G) =
                [.out d.2 (opp G d).2] := by simp [blk, hJ, proj]
            rw [h7] at h6
            exact h6
        rw [ite_eq_right c1]
        by_cases c2 : ltTok (ncnt G F r i, acnt G F r i) (ncnt G F r ((seq G F r).own (opp G d).1),
            acnt G F r ((seq G F r).own (opp G d).1)) ∧ br = none
        · -- the first larger Token: the agent is defeated
          rw [ite_eq_left c2]
          obtain ⟨c2, rfl⟩ := c2
          have hT : T (seq G F r) i < T (seq G F r) ((seq G F r).own (opp G d).1) := hgt.1 c2
          have hJ : ¬ Joins G (seq G F r) i d := fun h => by have := h.1; omega
          have h7 : (blk G (seq G F r) i (false, .dart d)).map (proj G) =
              [.out d.2 (opp G d).2] := by simp [blk, hJ, proj]
          rw [h7] at h3
          have hnb : ∀ x ∈ pre, ¬ big G (seq G F r) i x := by
            rcases hbr with h | ⟨_, _, _, _, h, _⟩
            · exact h.2
            · cases h
          have hs : spl G (seq G F r) i = some (pre, (false, .dart d), l) := by
            unfold spl; rw [hL]; exact splitFirst_eq hnb hT
          have hmem : ∀ x ∈ l ++ pre, x ∈ (seq G F r).L i := by
            intro x hx; rw [hL]; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
          have hdl : dl ((seq G F r).L i) = dl pre + (dl l + 1) := by rw [hL]; simp
          refine .put ⟨hov, ?_⟩ (fun c hc => ?_) ?_
          · change Bridge G F r ((seq G F r).own (opp G (opp G d)).1) (opp G (opp G d))
            rw [show opp G (opp G d) = d from hoo, hown]
            exact ⟨pre, l, hs⟩
          · obtain ⟨_, _, _, h, -⟩ := hc; cases h
          · refine (back (ν := μ + 2 * dl l + dl (l ++ pre)) ?_).mono subset_rfl
              (by simp only [ite_true, dl_append]; omega)
            rw [← List.map_append]
            refine writeT_safe (home := home) (e := d.1) (fun u => (seq G F r).own u = i)
              (fun _ _ => trivial) (fun u hu c hc => ?_) hown (l ++ pre) d.1 _
              ((tour_append G home).2 ⟨_, h2, hpre⟩) (fun x hx =>
                (hG.mem i hi _).1 (List.mem_map_of_mem (hmem x hx))) (subset_refl _)
              fun K₂ hK₂ hall _ => ?_
            · obtain ⟨v', r', d', h, ⟨a', b', hs'⟩, rfl⟩ := hc
              cases h
              rw [hu, hs] at hs'
              cases hs'
              exact Set.mem_insert _ _
            · have hsub : K ⊆ K₂ := (hK₁.trans (Set.subset_insert _ _)).trans hK₂
              have h6 := h3 (some ⟨pre.map (proj G), d.2, (opp G d).2,
                (pre.flatMap (blk G (seq G F r) i)).map (proj G), l.map (proj G)⟩) K₂
                (hK.trans hsub) (hD.mono hsub) (Or.inr ⟨pre, d, l, hs, rfl, fun u hu => ?_⟩)
              · exact h6.mono subset_rfl (by simp)
              · have h8 : Key.node u ∈ ((seq G F r).L i).map Prod.snd :=
                  (hG.mem i hi _).2 ⟨trivial, hu⟩
                rw [hL] at h8
                have h9 : Key.node u ∈ (l ++ pre).map Prod.snd := by
                  simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons,
                    reduceCtorEq, false_or] at h8 ⊢
                  exact h8.symm
                obtain ⟨x, hx, hx'⟩ := List.mem_map.1 h9
                have := hall x hx
                rw [hx'] at this
                exact this
        · -- an equal Token, or a larger one after the bridge
          rw [ite_eq_right c2]
          have hT : ¬ T (seq G F r) ((seq G F r).own (opp G d).1) < T (seq G F r) i :=
            fun h => c1 (hlt.2 h)
          have hJ : ¬ Joins G (seq G F r) i d := fun h => hT h.1
          have h7 : (blk G (seq G F r) i (false, .dart d)).map (proj G) =
              [.out d.2 (opp G d).2] := by simp [blk, hJ, proj]
          rw [h7] at h3
          refine back (h3 br K₁ (hK.trans hK₁) (hD.mono hK₁) ((hbr.mono hK₁).snoc ?_))
          by_cases hb : br = none
          · left
            intro h
            exact c2 ⟨hgt.2 h, hb⟩
          · exact Or.inr hb

/-! ## The end of a phase -/

theorem act_down (hF : Good G home F) {r r' : ℕ} (h : r ≤ r') (hi : Act home (seq G F r') i) :
    Act home (seq G F r) i := by
  induction r', h using Nat.le_induction with
  | base => exact hi
  | succ m _ ih => exact ih ((act_next (good_seq hF m) i).1 hi).1

theorem own_act_seq (hF : Good G home F) {v : Fin n} (h : (seq G F r).own v = i) :
    Act home (seq G F r) i := h ▸ (good_seq hF r).own_act v

/-- After its defeat and the handing over, an agent has written all it had to write. -/
theorem defeated_done (hF : Good G home F) (hr : r < lastPhase G home F) {d : Fin n × ℕ}
    (hd : Bridge G F r i d) {K : Set (Fact n)}
    (hD : Before G home F i (toLex (r, 1 + T (seq G F r) i)) K)
    (hdf : ∀ v, (seq G F r).own v = i → (v, .df r) ∈ K)
    (hm : ((opp G d).1, .mail r (opp G d).2 ((handed G (seq G F r) i).map (proj G))) ∈ K) :
    ∀ ρ f, Duty G home F i ρ f → f ∈ K := by
  have dead : ∀ r', r < r' → ¬ Act home (seq G F r') i := by
    intro r' h h'
    have h1 := (act_next (good_seq hF r) i).1 (act_down (r := r + 1) hF h h')
    obtain ⟨a, b, hs⟩ := hd
    rw [h1.2] at hs
    cases hs
  have low : ∀ r' x f, r' < r → Duty G home F i (toLex (r', x)) f → f ∈ K :=
    fun r' x f h h' => hD _ (lex_lt.2 (Or.inl h)) f h'
  intro ρ f hf
  cases hf with
  | @tok r' v hr' hv =>
    rcases lt_trichotomy r' r with h | rfl | h
    · exact low _ _ _ h (.tok hr' hv)
    · exact hD _ (lex_lt.2 (Or.inr ⟨rfl, by omega⟩)) _ (.tok hr' hv)
    · exact absurd (own_act_seq hF hv) (dead _ h)
  | @df r' v d' hr' hv hd' =>
    rcases lt_trichotomy r' r with h | rfl | h
    · exact low _ _ _ h (.df hr' hv hd')
    · exact hdf v hv
    · exact absurd (own_act_seq hF hv) (dead _ h)
  | @mail r' d' hr' hv hd' =>
    rcases lt_trichotomy r' r with h | rfl | h
    · exact low _ _ _ h (.mail hr' hv hd')
    · obtain ⟨a, b, hs⟩ := hd
      obtain ⟨a', b', hs'⟩ := hd'
      rw [hs] at hs'
      cases hs'
      exact hm
    · exact absurd hv (dead _ h)
  | lab _ hv => exact absurd (own_act_seq hF hv) (dead _ hr)
  | fin hv => exact absurd (own_act_seq hF hv) (dead _ hr)

theorem handOver_safe (hF : Good G home F) (hr : r < lastPhase G home F)
    (hi : Act home (seq G F r) i) {a b : List (GItem n k)} {d : Fin n × ℕ}
    (hs : spl G (seq G F r) i = some (a, (false, .dart d), b)) {K : Set (Fact n)}
    (hD : Before G home F i (toLex (r, 1 + T (seq G F r) i)) K)
    (hdf : ∀ v, (seq G F r).own v = i → (v, .df r) ∈ K) :
    Safe G (sys G home F) i
      (handOver r ((((seq G F r).L i).flatMap (blk G (seq G F r) i)).map (proj G))
        ⟨a.map (proj G), d.2, (opp G d).2, (a.flatMap (blk G (seq G F r) i)).map (proj G),
          b.map (proj G)⟩) (home i) K (dl ((seq G F r).L i)) := by
  have hG := good_seq hF r
  obtain ⟨d', h1, hL, hT⟩ := spl_some hs
  cases h1
  obtain ⟨hd, hown⟩ := spl_valid hG hi hs
  have hoo : opp G ((opp G d).1, (opp G d).2) = d := opp_opp G hd
  have hov := opp_valid G hd
  have hJ : ¬ Joins G (seq G F r) i d := fun h => by have := h.1; omega
  have hblk : blk G (seq G F r) i (false, .dart d) = [(false, .dart d)] := by simp [blk, hJ]
  have hM : ((((seq G F r).L i).flatMap (blk G (seq G F r) i)).map (proj G)).drop
      (((a.flatMap (blk G (seq G F r) i)).map (proj G)).length + 1) ++
        (a.flatMap (blk G (seq G F r) i)).map (proj G) =
      (handed G (seq G F r) i).map (proj G) := by
    rw [handed_eq hs, hL, List.flatMap_append, List.flatMap_cons, hblk, List.map_append,
      List.map_append, List.flatMap_append, List.map_append, List.drop_length_add_append]
    simp
  have hto := hG.tour i hi
  have hval : ∀ x ∈ (seq G F r).L i, VK G x.2 := fun x hx =>
    ((hG.mem i hi _).1 (List.mem_map_of_mem hx)).1
  have hdl : dl ((seq G F r).L i) = dl a + (dl b + 1) := by rw [hL]; simp
  rw [hL] at hto hval
  obtain ⟨m, h5, h6, h7⟩ := (tour_append G home).1 hto
  simp only [src] at h6
  subst h6
  unfold handOver
  simp only
  rw [hM]
  refine (walkT_safe (home := home) (μ := 1) (e := d.1) ?_ a (home i) h5
    (fun x hx => hval x (by simp [hx]))).mono subset_rfl (by omega)
  refine .go hd (.put ?_ (fun c hc => ?_) ?_)
  · change _ = (handed G (seq G F r) ((seq G F r).own (opp G (opp G d)).1)).map (proj G)
    rw [show opp G (opp G d) = d from hoo, hown]
  · obtain ⟨_, _, _, h, -⟩ := hc; cases h
  · refine passive_safe (v := d.1) (good_seq hF _) hov (by rw [hoo]) h7
      (fun x hx => hval x (by simp [hx])) ?_
    exact defeated_done hF hr ⟨a, b, hs⟩ (hD.mono (Set.subset_insert _ _))
      (fun v hv => Or.inr (hdf v hv)) (Set.mem_insert _ _)

/-! ## All phases -/

open Classical in
/-- The length of the walk of `i` in phase `r`, `0` if it is not active. -/
noncomputable def cost' (G : MapGraph n) (home : Fin k → Fin n) (F : Forest n k) (i : Fin k)
    (r : ℕ) : ℕ := if Act home (seq G F r) i then dl ((seq G F r).L i) else 0

theorem lastPhase_le : lastPhase G home F ≤ k - 1 := by
  classical
  exact Nat.find_min' _ (Or.inl rfl)

theorem lastPhase_spec : lastPhase G home F = k - 1 ∨
    ∃ i, Lead home (seq G F (lastPhase G home F)) i := by
  classical
  exact Nat.find_spec (p := fun r => r = k - 1 ∨ ∃ i, Lead home (seq G F r) i) ⟨k - 1, Or.inl rfl⟩

theorem lastPhase_min (h : r = k - 1 ∨ ∃ i, Lead home (seq G F r) i) :
    lastPhase G home F ≤ r := by
  classical
  exact Nat.find_min' _ h

theorem before_last {K : Set (Fact n)} (hD : Before G home F i (toLex (r, 0)) K)
    (h : r = lastPhase G home F) :
    ∀ ρ f, Duty G home F i ρ f → ρ < toLex (lastPhase G home F, 0) → f ∈ K :=
  fun ρ f h1 h2 => hD ρ (h ▸ h2) f h1

/-- **The phases are safe** ([Das2007Map] Theorems 5.1 to 5.3): at most five times the length of
its walk is moved by an active agent in a phase. -/
theorem phase_safe (hF : Good G home F) : ∀ (f r : ℕ) (K : Set (Fact n)), r + f = k - 1 →
    r ≤ lastPhase G home F → Act home (seq G F r) i → Before G home F i (toLex (r, 0)) K →
    Safe G (sys G home F) i (phase k f r (((seq G F r).L i).map (proj G))) (home i) K
      (5 * ∑ s ∈ Finset.Ico r (lastPhase G home F + 1), cost' G home F i s) := by
  intro f
  induction f with
  | zero =>
    intro r K hrf hrR hi hD
    have hR : r = lastPhase G home F := le_antisymm hrR (lastPhase_min (Or.inl (by omega)))
    have hG := good_seq hF r
    have hsum : dl ((seq G F r).L i) ≤
        ∑ s ∈ Finset.Ico r (lastPhase G home F + 1), cost' G home F i s := by
      have : cost' G home F i r = dl ((seq G F r).L i) := by simp [cost', hi]
      rw [← this]
      exact Finset.single_le_sum (f := cost' G home F i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    unfold phase
    rw [homeCount_proj]
    split_ifs with hl
    · subst hR
      exact (complete_safe hG ⟨hi, hl⟩ (before_last hD rfl)).mono subset_rfl
        (Nat.mul_le_mul (by omega) hsum)
    · have hno : ¬ ∃ l, Lead home (lastF G home F) l := by
        rintro ⟨l, h'⟩
        unfold lastF at h'
        rw [← hR] at h'
        have := h'.unique hG hi
        subst this
        exact hl h'.2
      have hfin : finVal G home (lastF G home F) = none := by unfold finVal; exact dite_eq_right hno
      have hval := fun x (hx : x ∈ (seq G F r).L i) =>
        (hG.mem i hi _).1 (List.mem_map_of_mem (f := Prod.snd) hx)
      refine (writeT_safe (home := home) (μ := 0) (K₀ := ∅) (fun u => (seq G F r).own u = i)
        (fun u _ => hfin.symm) ?_ hi _ (home i) K (hG.tour i hi) hval (Set.empty_subset _)
        fun K' hK' hall _ => ?_).mono subset_rfl (by omega)
      · rintro u - c ⟨_, _, _, h, -⟩; cases h
      · refine .stop ⟨fun h => absurd h hno, fun _ => rfl⟩ fun ρ f hf => ?_
        have low : ∀ r' x, r' < lastPhase G home F → (toLex (r', x) : Rank) < toLex (r, 0) :=
          fun r x h => lex_lt.2 (Or.inl (hR ▸ h))
        cases hf with
        | tok hr hv => exact hK' (hD _ (low _ _ hr) _ (.tok hr hv))
        | df hr hv hd => exact hK' (hD _ (low _ _ hr) _ (.df hr hv hd))
        | mail hr hv hd => exact hK' (hD _ (low _ _ hr) _ (.mail hr hv hd))
        | lab h hv => exact absurd h hno
        | @fin v hv =>
          unfold lastF at hv
          rw [← hR] at hv
          obtain ⟨x, hx, hx'⟩ := List.mem_map.1 ((hG.mem i hi (.node v)).2 ⟨trivial, hv⟩)
          have := hall x hx
          rw [hx'] at this
          rw [hfin]
          exact this
  | succ f ih =>
    intro r K hrf hrR hi hD
    have hG := good_seq hF r
    have hcr : cost' G home F i r = dl ((seq G F r).L i) := by simp [cost', hi]
    have hsum : ∑ s ∈ Finset.Ico r (lastPhase G home F + 1), cost' G home F i s =
        dl ((seq G F r).L i) +
          ∑ s ∈ Finset.Ico (r + 1) (lastPhase G home F + 1), cost' G home F i s := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), hcr]
    rw [hsum]
    unfold phase
    rw [homeCount_proj, nodeCount_proj]
    split_ifs with hl
    · have hR : r = lastPhase G home F :=
        le_antisymm hrR (lastPhase_min (Or.inr ⟨i, hi, hl⟩))
      subst hR
      exact (complete_safe hG ⟨hi, hl⟩ (before_last hD rfl)).mono subset_rfl (by unfold lastF; omega)
    · have hr : r < lastPhase G home F := by
        refine lt_of_le_of_ne hrR fun hR => ?_
        rcases lastPhase_spec (G := G) (home := home) (F := F) with h | ⟨l, h⟩
        · omega
        · rw [← hR] at h
          have := h.unique hG hi
          subst this
          exact hl h.2
      have hval := fun x (hx : x ∈ (seq G F r).L i) =>
        (hG.mem i hi _).1 (List.mem_map_of_mem (f := Prod.snd) hx)
      set S := ∑ s ∈ Finset.Ico (r + 1) (lastPhase G home F + 1), cost' G home F i s with hS
      -- WRITE-TOKEN
      refine (writeT_safe (home := home) (K₀ := ∅)
        (μ := (dl ((seq G F r).L i) + 5 * S) + 2 * dl ((seq G F r).L i) + dl ((seq G F r).L i))
        (fun u => (seq G F r).own u = i)
        (fun u hu => ?_) ?_ hi _ (home i) K (hG.tour i hi) hval (Set.empty_subset _)
        fun K' hK' hall _ => ?_).mono subset_rfl (by omega)
      · change _ = ncnt G F r _ ∧ _ = acnt G F r _
        rw [hu]; exact ⟨rfl, rfl⟩
      · rintro u - c ⟨_, _, _, h, -⟩; cases h
      have hD' : Before G home F i (toLex (r, 1 + T (seq G F r) i)) K' := by
        intro ρ hρ f hf
        have hf' := hf
        have low : ∀ {r' x}, (toLex (r', x) : Rank) < toLex (r, 1 + T (seq G F r) i) →
            Duty G home F i (toLex (r', x)) f → r' ≠ r → f ∈ K' := by
          intro r' x h1 h2 h3
          refine hK' (hD _ (lex_lt.2 (Or.inl ?_)) f h2)
          rcases lex_lt.1 h1 with h | h
          · exact h
          · exact absurd h.1 h3
        cases hf with
        | @tok r' v hr' hv =>
          by_cases h : r' = r
          · subst h
            obtain ⟨x, hx, hx'⟩ := List.mem_map.1 ((hG.mem i hi (.node v)).2 ⟨trivial, hv⟩)
            have := hall x hx
            rw [hx'] at this
            exact this
          · exact low hρ hf' h
        | @df r' v d' hr' hv hd' =>
          by_cases h : r' = r
          · subst h; exact absurd hρ (lt_irrefl _)
          · exact low hρ hf' h
        | @mail r' d' hr' hv hd' =>
          by_cases h : r' = r
          · subst h; exact absurd hρ (lt_irrefl _)
          · exact low hρ hf' h
        | lab _ hv => exact low hρ hf' (by omega)
        | fin hv => exact low hρ hf' (by omega)
      -- COMPARE-TOKEN
      refine cmp_safe hG hr hi (K₀ := K') (fun K'' hK'' br hbr => ?_) _ [] none (home i) K'
        subset_rfl rfl rfl (hG.tour i hi) hD' (Or.inl ⟨rfl, by simp⟩)
      have hD'' := hD'.mono hK''
      rcases hbr with ⟨rfl, hnb⟩ | ⟨a, d, b, hs, rfl, hdf⟩
      · -- the agent stays active
        have hs : spl G (seq G F r) i = none := splitFirst_none.2 hnb
        have hi' : Act home (seq G F (r + 1)) i := (act_next hG i).2 ⟨hi, hs⟩
        refine (ih (r + 1) K'' (by omega) hr hi' ?_).mono subset_rfl (by omega)
        intro ρ hρ f hf
        have hf' := hf
        have low : ∀ {r' x}, (toLex (r', x) : Rank) < toLex (r + 1, 0) →
            Duty G home F i (toLex (r', x)) f → r' ≠ r → f ∈ K'' := by
          intro r' x h1 h2 h3
          refine hD'' _ (lex_lt.2 (Or.inl ?_)) f h2
          rcases lex_lt.1 h1 with h | h <;> omega
        have nob : ∀ d, ¬ Bridge G F r i d := by
          rintro d ⟨a, b, h⟩; rw [hs] at h; cases h
        cases hf with
        | @tok r' v hr' hv =>
          by_cases h : r' = r
          · subst h; exact hD'' _ (lex_lt.2 (Or.inr ⟨rfl, by omega⟩)) _ hf'
          · exact low hρ hf' h
        | @df r' v d' hr' hv hd' =>
          by_cases h : r' = r
          · subst h; exact absurd hd' (nob _)
          · exact low hρ hf' h
        | @mail r' d' hr' hv hd' =>
          by_cases h : r' = r
          · subst h; exact absurd hd' (nob _)
          · exact low hρ hf' h
        | lab _ hv => exact low hρ hf' (by omega)
        | fin hv => exact low hρ hf' (by omega)
      · exact (handOver_safe hF hr hi hs hD'' hdf).mono subset_rfl (by omega)

/-- **The moves of all agents in a phase** ([Das2007Map] Theorem 5.3): the walks of the active
agents together have at most as many steps as the graph has ports. -/
theorem sum_cost_le (hF : Good G home F) (r : ℕ) :
    ∑ i, cost' G home F i r ≤ ∑ v, G.deg v := by
  classical
  have hG := good_seq hF r
  have h1 : ∀ i, cost' G home F i r ≤
      ((Finset.univ : Finset (Darts G)).filter fun d => (seq G F r).own d.1 = i).card := by
    intro i
    unfold cost'
    split_ifs with hi
    · exact dl_le G (hG.nodup i hi) (fun v => (seq G F r).own v = i) fun d hd => (hG.mem i hi _).1 hd
    · exact Nat.zero_le _
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun d : Darts G => (seq G F r).own d.1)
    (fun _ _ => Finset.mem_univ _), Finset.card_univ, card_darts]

end MobilityMatters.Survey.MapConstruction.MergeTree
