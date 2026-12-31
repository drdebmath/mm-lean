module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import MobilityMatters.Survey.BfsAgents.Shared.GvgoodSub

@[expose] public section

/-!
# bfs-agents / dispersed: the merged forest is a good start of the next phase (GuessVisitStepGood.lean, gvStep_good) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_good` | PROVED |
| forest depth from a lexicographic measure | `gvGood_depth` | PROVED |
| the merge rule, case by case | `gvS6_frame`, `gvS6_par_cases`, `gvGood_x5`, `gvGood_par` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A functional relation along which a lexicographic pair of measures strictly decreases has a
depth function below the size of the type (the number of strict ancestors). -/
theorem gvGood_depth {α : Type*} [Fintype α] (P : α → α → Prop) (μ1 μ2 : α → ℕ)
    (hμ : ∀ i j, P i j → μ1 j < μ1 i ∨ (μ1 j = μ1 i ∧ μ2 j < μ2 i))
    (hu : ∀ i j j', P i j → P i j' → j = j') :
    ∃ dp : α → ℕ, ∀ i, dp i < Fintype.card α ∧ ∀ j, P i j → dp i = dp j + 1 := by
  classical
  have htr : ∀ i k, Relation.TransGen P i k → μ1 k < μ1 i ∨ (μ1 k = μ1 i ∧ μ2 k < μ2 i) := by
    intro i k h
    induction h with
    | single h => exact hμ _ _ h
    | tail _ h ih => have := hμ _ _ h; omega
  have hirr : ∀ i, ¬ Relation.TransGen P i i := fun i h => by have := htr i i h; omega
  refine ⟨fun i => (Finset.univ.filter fun k => Relation.TransGen P i k).card,
    fun i => ⟨?_, ?_⟩⟩
  · exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ _, hirr i⟩)
  · intro j hij
    have hset : (Finset.univ.filter fun k => Relation.TransGen P i k) =
        insert j (Finset.univ.filter fun k => Relation.TransGen P j k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        obtain ⟨b, hb, hbk⟩ := Relation.TransGen.head'_iff.mp h
        obtain rfl := hu i j b hij hb
        exact Relation.reflTransGen_iff_eq_or_transGen.mp hbk
      · rintro (rfl | h)
        · exact Relation.TransGen.single hij
        · exact Relation.TransGen.head hij h
    dsimp only
    rw [hset, Finset.card_insert_of_notMem (by simp [hirr j])]

/-- A finite element of `WithTop ℕ` is the coercion of its value. -/
theorem gvGood_ut (x : WithTop ℕ) (h : x ≠ ⊤) : x = ((WithTop.untopD 0 x : ℕ) : WithTop ℕ) := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd rfl h
  | coe a => rfl

/-- The merge rule changes only the parent port. -/
theorem gvS6_frame (l : ℕ) (x : GvState) (st : ℕ) :
    (gvS6 l x st).ok = x.ok ∧ (gvS6 l x st).L = x.L ∧ (gvS6 l x st).B = x.B ∧
      (gvS6 l x st).fst = x.fst ∧ (gvS6 l x st).dst = x.dst := by
  unfold gvS6
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The parent port after the merge rule, case by case. -/
theorem gvS6_par_cases (l : ℕ) (x : GvState) (st : ℕ) (hd : x.dst = st) (hdec : x.dec = 1) :
    (x.aw ≠ ((x.dw : ℕ) : WithTop ℕ) → (gvS6 l x st).par = x.par) ∧
    (x.aw = ((x.dw : ℕ) : WithTop ℕ) → x.aport ≠ ⊤ →
      (gvS6 l x st).par = some (WithTop.untopD 0 x.aport)) ∧
    (x.aw = ((x.dw : ℕ) : WithTop ℕ) → x.aport = ⊤ → x.mtl = true → l = x.dw.unpair.1 →
      (gvS6 l x st).par = none) ∧
    (x.aw = ((x.dw : ℕ) : WithTop ℕ) → x.aport = ⊤ → ¬ (x.mtl = true ∧ l = x.dw.unpair.1) →
      (gvS6 l x st).par = some x.lport) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 => ?_⟩
  · rw [gvS6, ite_eq_right (fun h' => h h'.2.2)]
  · rw [gvS6, ite_eq_left ⟨hd, hdec, h1⟩, ite_eq_left h2]
  · rw [gvS6, ite_eq_left ⟨hd, hdec, h1⟩, ite_eq_right (not_not.mpr h2), ite_eq_left ⟨h3, h4⟩]
  · rw [gvS6, ite_eq_left ⟨hd, hdec, h1⟩, ite_eq_right (not_not.mpr h2), ite_eq_right h3]

/-- The fields of an agent at the merge offset `E5`, read from the stage ends. -/
theorem gvGood_x5 (w : GraphAgentInstance) (L B ph : ℕ) (rt : Fin w.team → Fin w.team)
    (dd : Fin w.team → ℕ) (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ)
    (lp : Fin w.team → ℕ) (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool) (h3 : GvAtS3 w L B ph aw ap ao) (h4 : GvAtS4 w L B ph rt aw)
    (h5 : GvAtS5 w L B ph rt lb lp aw ap) (i : Fin w.team) :
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).dst = ph + 1 ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).dec = 1 ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).aw = aw i ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).dw = WithTop.untopD 0 (aw (rt i)) ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).aport = ap i ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).lport = lp i ∧
    ((gvSt w L B (ph * gvPhi B + gvE5 L B) i).mtl = true ↔
      (ap i = ⊤ ∧ lb i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) ∧
        ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp i ∧ p.val < w.G.degree (w.start i) ∧
          w.G.nbr (w.start i) p = w.start j ∧
          WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt i)))) ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).par = (gvSt w L B (ph * gvPhi B) i).par ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).ok = (gvSt w L B (ph * gvPhi B) i).ok ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).L = (gvSt w L B (ph * gvPhi B) i).L ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).B = (gvSt w L B (ph * gvPhi B) i).B ∧
    (gvSt w L B (ph * gvPhi B + gvE5 L B) i).fst = ph + 1 := by
  obtain ⟨c, sd, md, ml, h3i⟩ := h3 i
  rw [h5 i, h4 i, h3i, h2 i, h1 i]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, decide_eq_true_iff, rfl, rfl, rfl, rfl, rfl⟩

/-- The parent port at the start of the next phase, case by case. -/
theorem gvGood_par (w : GraphAgentInstance) (L B ph : ℕ) (rt : Fin w.team → Fin w.team)
    (dd : Fin w.team → ℕ) (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ)
    (lp : Fin w.team → ℕ) (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool) (h3 : GvAtS3 w L B ph aw ap ao) (h4 : GvAtS4 w L B ph rt aw)
    (h5 : GvAtS5 w L B ph rt lb lp aw ap) (h6 : GvAtS6 w L B ph) (i : Fin w.team) :
    (aw i ≠ ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) →
      (gvSt w L B ((ph + 1) * gvPhi B) i).par = (gvSt w L B (ph * gvPhi B) i).par) ∧
    (aw i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) → ap i ≠ ⊤ →
      (gvSt w L B ((ph + 1) * gvPhi B) i).par = some (WithTop.untopD 0 (ap i))) ∧
    (aw i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) → ap i = ⊤ →
      (ap i = ⊤ ∧ lb i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) ∧
        ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp i ∧ p.val < w.G.degree (w.start i) ∧
          w.G.nbr (w.start i) p = w.start j ∧
          WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt i))) →
      w.labels i = (WithTop.untopD 0 (aw (rt i))).unpair.1 →
      (gvSt w L B ((ph + 1) * gvPhi B) i).par = none) ∧
    (aw i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) → ap i = ⊤ →
      (gvSt w L B ((ph + 1) * gvPhi B) i).par = none ∨
      ((gvSt w L B ((ph + 1) * gvPhi B) i).par = some (lp i) ∧
        ¬ ((ap i = ⊤ ∧ lb i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) ∧
          ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp i ∧ p.val < w.G.degree (w.start i) ∧
            w.G.nbr (w.start i) p = w.start j ∧
            WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt i))) ∧
          w.labels i = (WithTop.untopD 0 (aw (rt i))).unpair.1))) := by
  obtain ⟨hd, hdec, haw, hdw, hap, hlp, hmtl, hpar, -⟩ :=
    gvGood_x5 w L B ph rt dd h1 lb lp h2 aw ap ao h3 h4 h5 i
  obtain ⟨c1, c2, c3, c4⟩ :=
    gvS6_par_cases (w.labels i) (gvSt w L B (ph * gvPhi B + gvE5 L B) i) (ph + 1) hd hdec
  have hY : (gvSt w L B ((ph + 1) * gvPhi B) i).par =
      (gvS6 (w.labels i) (gvSt w L B (ph * gvPhi B + gvE5 L B) i) (ph + 1)).par := by
    rw [h6 i]
  simp only [haw, hdw, hap, hlp, hpar] at c1 c2 c3 c4
  refine ⟨fun h => hY.trans (c1 h), fun h h' => hY.trans (c2 h h'),
    fun h h' hM hl => hY.trans (c3 h h' (hmtl.mpr hM) hl), fun h h' => ?_⟩
  by_cases hM : (gvSt w L B (ph * gvPhi B + gvE5 L B) i).mtl = true ∧
      w.labels i = (WithTop.untopD 0 (aw (rt i))).unpair.1
  · exact Or.inl (hY.trans (c3 h h' hM.1 hM.2))
  · refine Or.inr ⟨hY.trans (c4 h h' hM), ?_⟩
    rwa [hmtl] at hM

/-- Every agent lies in the subtree of its root. -/
theorem gvGood_sub (w : GraphAgentInstance) (L B ph : ℕ) (hg : GvGood w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd) :
    ∀ (m : ℕ) (j : Fin w.team), dd j = m →
      Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j (rt j) := by
  exact gvForest_sub w L B ph hg rt dd hf

/-- The merged forest is a good start of the next phase. -/
theorem gvStep_good (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd)
    (h1 : GvAtS1 w L B ph rt dd) (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ)
    (hm : GvMwoe w rt lb lp) (h2 : GvAtS2 w L B ph lb lp) (aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool) (hca : GvCast w L B ph lb aw ap ao)
    (h3 : GvAtS3 w L B ph aw ap ao)
    (hr : ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B) i).par = none → aw i ≠ ⊤ ∧ ao i = true)
    (h4 : GvAtS4 w L B ph rt aw) (h5 : GvAtS5 w L B ph rt lb lp aw ap) (h6 : GvAtS6 w L B ph) :
    GvGood w L B (ph + 1) := by
  classical
  obtain ⟨hw, -, -, -, -, -, -, hg, -⟩ := hc
  obtain ⟨⟨-, hlab, -, -, hinj, -, -⟩, hteam⟩ := hw
  obtain ⟨W, hW⟩ : ∃ W : Fin w.team → ℕ, ∀ i, WithTop.untopD 0 (aw (rt i)) = W i :=
    ⟨_, fun _ => rfl⟩
  have hroot : ∀ i, aw (rt i) = ((W i : ℕ) : WithTop ℕ) := fun i => by
    rw [← hW]; exact gvGood_ut _ (hr (rt i) (hf i).1).1
  have hsub : ∀ j, Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j (rt j) :=
    fun j => gvGood_sub w L B ph hg rt dd hf _ j rfl
  have hle_root : ∀ j, aw (rt j) ≤ aw j := by
    intro j
    obtain ⟨k, hk, hkj⟩ := (hca j).2.1
    rw [hkj]
    exact (hca (rt j)).1 k (hk.trans (hsub j))
  have hle_lb : ∀ j, aw j ≤ lb j := fun j => (hca j).1 j Relation.ReflTransGen.refl
  have hap : ∀ j, ap j = ⊤ → lb j = aw j := by
    intro j h
    by_contra hne
    obtain ⟨q, c, hq, -⟩ := (hca j).2.2.2.1 hne
    rw [h] at hq
    exact WithTop.top_ne_coe hq
  have hwt : ∀ i j k, gvWt w i j = gvWt w i k → j = k := by
    intro i j k h
    apply hlab
    simp only [gvWt] at h
    rw [Nat.pair_eq_pair] at h
    omega
  have hrev : ∀ (i j : Fin w.team) (p : Fin w.D), p.val < w.G.degree (w.start i) →
      w.G.nbr (w.start i) p = w.start j →
      ∃ p' : Fin w.D, p'.val < w.G.degree (w.start j) ∧ w.G.nbr (w.start j) p' = w.start i :=
    fun i j p hp hpj => (w.compat _ _).mp ((w.compat _ _).mpr ⟨p, hp, hpj⟩).symm
  obtain ⟨μ2, hμ2⟩ : ∃ μ2 : Fin w.team → ℕ, ∀ i, μ2 i =
      if (gvSt w L B ((ph + 1) * gvPhi B) i).par = none then 0
      else if aw i = ((W i : ℕ) : WithTop ℕ) then w.n - dd i else w.n + dd i :=
    ⟨_, fun _ => rfl⟩
  have hcase : ∀ i, (gvSt w L B ((ph + 1) * gvPhi B) i).par = none ∨
      ∃ (p : Fin w.D) (j : Fin w.team), (gvSt w L B ((ph + 1) * gvPhi B) i).par = some p.val ∧
        p.val < w.G.degree (w.start i) ∧ w.G.nbr (w.start i) p = w.start j ∧
        (W j < W i ∨ (W j = W i ∧ μ2 j < μ2 i)) := by
    intro i
    obtain ⟨c1, c2, c3, c4⟩ := gvGood_par w L B ph rt dd h1 lb lp h2 aw ap ao h3 h4 h5 h6 i
    simp only [hW] at c1 c2 c3 c4
    have hddi := (hf i).2.1
    by_cases hon : aw i = ((W i : ℕ) : WithTop ℕ)
    · by_cases hapi : ap i = ⊤
      · have hlbi : lb i = ((W i : ℕ) : WithTop ℕ) := (hap i hapi).trans hon
        rcases c4 hon hapi with hYi | ⟨hYi, hM⟩
        · exact Or.inl hYi
        · right
          obtain ⟨p, j, hpv, hpd, hpj, hrtj, hlbj⟩ :=
            (hm i).2 (by rw [hlbi]; exact WithTop.coe_ne_top)
          have hWi : W i = gvWt w i j := by
            rw [hlbi] at hlbj; exact WithTop.coe_injective hlbj
          refine ⟨p, j, by rw [hYi, hpv], hpd, hpj, ?_⟩
          obtain ⟨p', hp'd, hp'j⟩ := hrev i j p hpd hpj
          have hlbj' : lb j ≤ ((gvWt w j i : ℕ) : WithTop ℕ) :=
            (hm j).1 p' i hp'd hp'j (fun h => hrtj h.symm)
          have hWj : W j ≤ W i := by
            have := (hroot j).symm.trans_le ((hle_root j).trans ((hle_lb j).trans hlbj'))
            rw [gvWt_comm, ← hWi] at this
            exact WithTop.coe_le_coe.mp this
          rcases Nat.lt_or_ge (W j) (W i) with hlt | hge
          · exact Or.inl hlt
          · have heq : W j = W i := le_antisymm hWj hge
            refine Or.inr ⟨heq, ?_⟩
            have hμi : μ2 i = w.n - dd i := by
              rw [hμ2, ite_eq_right (by rw [hYi]; simp), ite_eq_left hon]
            have hlbjW : lb j = ((W j : ℕ) : WithTop ℕ) := by
              refine le_antisymm (by rw [heq, hWi, gvWt_comm]; exact hlbj') ?_
              rw [← hroot j]; exact (hle_root j).trans (hle_lb j)
            have hawj : aw j = ((W j : ℕ) : WithTop ℕ) :=
              le_antisymm (hlbjW ▸ hle_lb j) (by rw [← hroot j]; exact hle_root j)
            have hapj : ap j = ⊤ := (hca j).2.2.1 (hlbjW.trans hawj.symm)
            have hlbjWt : lb j = ((gvWt w j i : ℕ) : WithTop ℕ) := by
              rw [hlbjW, heq, hWi, gvWt_comm]
            obtain ⟨p0, j0, hp0v, hp0d, hp0j, -, hlbj0⟩ :=
              (hm j).2 (by rw [hlbjW]; exact WithTop.coe_ne_top)
            have hj0 : j0 = i := hwt j j0 i (WithTop.coe_injective (hlbj0.symm.trans hlbjWt))
            rw [hj0] at hp0j
            have hli : w.labels i ≠ (W i).unpair.1 :=
              fun h => hM ⟨⟨hapi, hlbi, p, j, hpv, hpd, hpj, heq⟩, h⟩
            have hlj : w.labels j = (W j).unpair.1 := by
              rw [heq, hWi]
              rw [hWi] at hli
              simp only [gvWt, Nat.unpair_pair] at hli ⊢
              omega
            obtain ⟨-, -, cj3, -⟩ :=
              gvGood_par w L B ph rt dd h1 lb lp h2 aw ap ao h3 h4 h5 h6 j
            simp only [hW] at cj3
            have hYj := cj3 hawj hapj ⟨hapj, hlbjW, p0, i, hp0v, hp0d, hp0j, heq.symm⟩ hlj
            have hμj : μ2 j = 0 := by rw [hμ2, ite_eq_left hYj]
            rw [hμj, hμi]
            omega
      · right
        have hne : lb i ≠ aw i := fun h => hapi ((hca i).2.2.1 h)
        obtain ⟨q, c, hq, hqd, hqc, hpc, hawc⟩ := (hca i).2.2.2.1 hne
        have hYi := c2 hon hapi
        rw [hq] at hYi
        refine ⟨q, c, by rw [hYi]; rfl, hqd, hqc, ?_⟩
        obtain ⟨hrc, hdc⟩ := (hf c).2.2.2 i hpc
        have hWc : W c = W i := by rw [← hW, ← hW, hrc]
        refine Or.inr ⟨hWc, ?_⟩
        have hμi : μ2 i = w.n - dd i := by
          rw [hμ2, ite_eq_right (by rw [hYi]; simp), ite_eq_left hon]
        have honc : aw c = ((W c : ℕ) : WithTop ℕ) := by rw [hawc, hon, hWc]
        have hddc := (hf c).2.1
        have hμc : μ2 c ≤ w.n - dd c := by
          rw [hμ2]
          split_ifs <;> omega
        rw [hμi]
        omega
    · have hYi := c1 hon
      rcases (hg.1 i).2.2.2.2.2.2 with h0 | ⟨j, p, hp, hpd, hpj⟩
      · left; rw [hYi, h0]
      · right
        refine ⟨p, j, by rw [hYi, hp], hpd, hpj, ?_⟩
        obtain ⟨hrj, hdj⟩ := (hf i).2.2.2 j ⟨p, hp, hpd, hpj⟩
        refine Or.inr ⟨by rw [← hW, ← hW, hrj], ?_⟩
        have hμi : μ2 i = w.n + dd i := by
          rw [hμ2, ite_eq_right (by rw [hYi, hp]; simp), ite_eq_right hon]
        have hμj : μ2 j ≤ w.n + dd j := by
          rw [hμ2]
          split_ifs <;> omega
        omega
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, hok, hL, hB, hfst⟩ :=
      gvGood_x5 w L B ph rt dd h1 lb lp h2 aw ap ao h3 h4 h5 i
    obtain ⟨hd, -⟩ := gvGood_x5 w L B ph rt dd h1 lb lp h2 aw ap ao h3 h4 h5 i
    obtain ⟨f1, f2, f3, f4, f5⟩ :=
      gvS6_frame (w.labels i) (gvSt w L B (ph * gvPhi B + gvE5 L B) i) (ph + 1)
    have hP : (gvSt w L B ((ph + 1) * gvPhi B) i).par = none ∨
        ∃ j, GvPar w L B ((ph + 1) * gvPhi B) i j := by
      rcases hcase i with h | ⟨p, j, hp, hpd, hpj, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, p, hp, hpd, hpj⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hP⟩
    · rw [h6 i]; exact f1.trans (hok.trans (hg.1 i).1)
    · rw [h6 i]; exact f2.trans (hL.trans (hg.1 i).2.1)
    · rw [h6 i]; exact f3.trans (hB.trans (hg.1 i).2.2.1)
    · rw [h6 i]
    · rw [h6 i]; exact le_of_eq (f4.trans hfst)
    · rw [h6 i]; exact le_of_eq (f5.trans hd)
  · obtain ⟨dp, hdp⟩ := gvGood_depth (GvPar w L B ((ph + 1) * gvPhi B)) W μ2
      (by
        rintro i j ⟨p, hp, -, hpj⟩
        rcases hcase i with h | ⟨p', j', hp', -, hpj', hlt⟩
        · rw [h] at hp; exact absurd hp (by simp)
        · have hpp : p = p' := Fin.ext (Option.some.inj (hp.symm.trans hp'))
          subst hpp
          have hjj : j = j' := hinj (hpj.symm.trans hpj')
          subst hjj
          exact hlt)
      (by
        rintro i j j' ⟨p, hp, -, hpj⟩ ⟨p', hp', -, hpj'⟩
        have hpp : p = p' := Fin.ext (Option.some.inj (hp.symm.trans hp'))
        subst hpp
        exact hinj (hpj.symm.trans hpj'))
    refine ⟨dp, fun i => ⟨?_, (hdp i).2⟩⟩
    have := (hdp i).1
    rwa [Fintype.card_fin, hteam] at this

end MobilityMatters.Survey.BfsAgents.DispersedAbs
