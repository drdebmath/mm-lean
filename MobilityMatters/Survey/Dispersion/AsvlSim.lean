module

public import MobilityMatters.Survey.Dispersion.AsvlDFS
public import MobilityMatters.Survey.Dispersion.AsvlTree

@[expose] public section

/-!
# Asvl: the run follows the abstract DFS (paper Lemma 5) — 11 Nov 2026

Fix a leader `L` and a level `i`; write `σ = (i, lab L)` for its strength.  While `L` survives
rounds as a leader of level `i` (`Surv`), the run is simulated by the abstract DFS of
`AsvlTree.lean`:
* `Sim t B`: the tree nodes of `B` hold a settled agent of strength `≥ σ` (S1); a settled agent of
  strength exactly `σ` (a minion) on the tree carries the rotor of its node (S2); every minion is
  on the tree (S3);
* `Ex t A`: `L` stands on the head of the stack with `portOf = rotor` (an explore state);
* `Pr t A h rest`: `L` stands on the target of the probe from the head `h` (the scan count of `h`
  already counted in `Sim`), with `portOf` = the arrival port.

This file: the definitions and the per-round facts of the run used by the simulation (part A).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv nb_back rv_rv nb_inj)

/-- The chosen zombie settles, with the new strength and the port of the strongest leader. -/
theorem ruleCore_chosen {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × Rec} {O : Multiset (ℕ × Rec)}
    (hS : me.2.mode ≠ .S) {l : ℕ × Rec} (hl : amaxL (me ::ₘ O) = some l) (h1 : me.1 ≠ l.1)
    (h2 : 2 ≤ Multiset.card (me ::ₘ O)) (hso : settledOf (me ::ₘ O) = none)
    (hc : IsChosen me l (me ::ₘ O)) :
    (ruleCore deg arr me O).1.mode = .S ∧ (ruleCore deg arr me O).1.lv = newLv l (me ::ₘ O) ∧
      (ruleCore deg arr me O).1.leader = l.2.leader ∧
      (ruleCore deg arr me O).1.last = portOf l.2 := by
  unfold ruleCore
  dsimp only
  simp only [hl, hso, hS, h1, ↓reduceIte]
  rw [if_pos h2, if_pos hc]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A self-loop arrives by the port it leaves by. -/
theorem rv_self {n D : ℕ} (G : PortGraph (Fin n) D) {h : Fin n} {q : ℕ} (hq : q < G.degree h)
    (hself : nb G h q = h) : rv G h q = q := by
  have hb := nb_back G h hq
  rw [hself] at hb
  exact nb_inj G h hb.2 hq (hb.1.trans hself.symm)

namespace ARun

variable {n D k : ℕ} (R : ARun n D k)

/-! ## Strength relative to `σ = (i, lab L)` -/

/-- `σ ≤` the record. -/
def GeS (L : Fin k) (i : ℕ) (r : Rec) : Prop := i < r.lv ∨ (i = r.lv ∧ R.lab L ≤ r.leader)
/-- `σ <` the record. -/
def GtS (L : Fin k) (i : ℕ) (r : Rec) : Prop := i < r.lv ∨ (i = r.lv ∧ R.lab L < r.leader)
/-- The record has strength `σ` (a minion of `L` at level `i`). -/
def EqS (L : Fin k) (i : ℕ) (r : Rec) : Prop := r.lv = i ∧ r.leader = R.lab L

/-- `L` survives the round `t` as a leader of level `i`. -/
def Surv (L : Fin k) (i t : ℕ) : Prop :=
  (R.rc t L).mode = .L ∧ (R.rc (t + 1) L).mode = .L ∧ (R.rc t L).lv = i ∧ (R.rc (t + 1) L).lv = i

/-- `L` is a leader at `t` and `t + 1`, of level `i` at `t + 1` (the level at `t` may be lower). -/
def SurvW (L : Fin k) (i t : ℕ) : Prop :=
  (R.rc t L).mode = .L ∧ (R.rc (t + 1) L).mode = .L ∧ (R.rc (t + 1) L).lv = i

variable {R}

theorem Surv.w {L : Fin k} {i t : ℕ} (hs : R.Surv L i t) : R.SurvW L i t :=
  ⟨hs.1, hs.2.1, hs.2.2.2⟩

theorem surv_facts_w (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} (hs : R.SurvW L i t) :
    amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L) ∧
    newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t L)) = i ∧
    (R.sig t L).leader = R.lab L ∧ (R.sig t L).slot = t % 4 ∧
    portOf (R.sig t L) = portOf (R.rc t L) := by
  obtain ⟨h0, h1, h3⟩ := hs
  have hl := R.L_amax (R.core_all hn t).c2 h1
  obtain ⟨-, f2, -, -, -, -⟩ := R.amax_facts hl
  refine ⟨hl, ?_, R.sig_leader_L h0, ?_, portOf_eff _⟩
  · rw [← f2, R.sig_lv, h3]
  · rw [show (R.sig t L).slot = (R.rc t L).slot by unfold sig eff; split <;> rfl, R.slot_eq]

theorem surv_facts (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} (hs : R.Surv L i t) :
    amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L) ∧
    newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t L)) = i ∧
    (R.sig t L).lv = i ∧ (R.sig t L).leader = R.lab L ∧ (R.sig t L).slot = t % 4 ∧
    portOf (R.sig t L) = portOf (R.rc t L) ∧
    (∀ y, R.pos t y = R.pos t L → StrLe (R.sig t y) (R.sig t L)) := by
  obtain ⟨h0, h1, h2, h3⟩ := hs
  have hl := R.L_amax (R.core_all hn t).c2 h1
  obtain ⟨-, f2, -, -, -, -⟩ := R.amax_facts hl
  refine ⟨hl, ?_, by rw [R.sig_lv, h2], R.sig_leader_L h0, ?_, portOf_eff _,
    fun y hy => R.no_stronger hn h1 hy⟩
  · rw [← f2, R.sig_lv, h3]
  · rw [show (R.sig t L).slot = (R.rc t L).slot by unfold sig eff; split <;> rfl, R.slot_eq]

/-- A settled agent stays where it settled. -/
theorem set_pos {t : ℕ} {c : Fin k} (h : R.IsSet (t + 1) c) : R.pos (t + 1) c = R.pos t c := by
  by_cases h0 : R.IsSet t c
  · exact (R.set_step h0).2
  · obtain ⟨_, _, _, _, hp⟩ := R.settles h0 h
    exact hp

theorem ges_step {L : Fin k} {i t : ℕ} {c : Fin k} (hc : R.IsSet t c)
    (hg : R.GeS L i (R.rc t c)) : R.GeS L i (R.rc (t + 1) c) := by
  have := R.set_strength_mono hc
  rw [strLe_iff] at this
  unfold GeS at *; omega

theorem gts_step {L : Fin k} {i t : ℕ} {c : Fin k} (hc : R.IsSet t c)
    (hg : R.GtS L i (R.rc t c)) : R.GtS L i (R.rc (t + 1) c) := by
  have := R.set_strength_mono hc
  rw [strLe_iff] at this
  unfold GtS at *; omega

theorem ges_cases {L : Fin k} {i : ℕ} {r : Rec} (h : R.GeS L i r) : R.GtS L i r ∨ R.EqS L i r := by
  unfold GeS at h; unfold GtS EqS; omega

theorem not_gts_eqs {L : Fin k} {i : ℕ} {r : Rec} (h1 : R.GtS L i r) (h2 : R.EqS L i r) : False := by
  unfold GtS at h1; unfold EqS at h2; omega

/-- The strongest leader of a node whose leader field is `lab L` is `L`. -/
theorem amax_is {t : ℕ} {u : Fin n} {l : ℕ × Rec} (hl : amaxL (R.nodeE t u) = some l)
    {L : Fin k} (hld : l.2.leader = R.lab L) : l = (R.lab L, R.sig t L) ∧ R.pos t L = u := by
  obtain ⟨M, hMu, rfl, hMm, -⟩ := R.amax_agent hl
  have : R.lab M = R.lab L := by rw [← R.sig_leader_L hMm]; exact hld
  have hML : M = L := R.hlab this
  subst hML
  exact ⟨rfl, hMu⟩

/-! ## K2: new minions appear only on the node of their leader -/

/-- **A settled agent that takes the leader field `lab L` in a round** (it was not already
settled with that field and level) **stood on `L`'s node**, where `L` was the strongest leader;
it takes `L`'s port as its rotor. -/
theorem new_minion {t : ℕ} {L c : Fin k} (hc1 : R.IsSet (t + 1) c)
    (hlead : (R.rc (t + 1) c).leader = R.lab L)
    (hold : ¬ (R.IsSet t c ∧ (R.rc t c).leader = R.lab L ∧ (R.rc t c).lv = (R.rc (t + 1) c).lv)) :
    R.pos t L = R.pos t c ∧ (R.rc (t + 1) c).last = portOf (R.rc t L) ∧
      amaxL (R.nodeE t (R.pos t c)) = some (R.lab L, R.sig t L) ∧
      (R.rc (t + 1) c).lv = (R.rc (t + 1) L).lv := by
  by_cases hcS : R.IsSet t c
  · have hcS' : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact hcS
    have he := eff_settled (x := (R.lab c, R.rc t c)) hcS
    rcases hl : amaxL (R.nodeE t (R.pos t c)) with _ | l
    · obtain ⟨c1, c2, -⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t c))
        (arr := rv R.G (R.pos t c)) hcS' (Or.inl (by rw [R.allE_node]; exact hl))
      rw [← R.rc_succ, he] at c1 c2
      exact absurd ⟨hcS, by rw [← c2]; exact hlead, c1.symm⟩ hold
    · have hlc : amaxL (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) =
          some l := by rw [R.allE_node]; exact hl
      by_cases h2 : 2 ≤ Multiset.card (R.nodeE t (R.pos t c))
      · have hcc : 2 ≤ Multiset.card (eff (R.lab c, R.rc t c) ::ₘ
            (obsA R.lab (R.pos t) (R.rc t) c).map eff) := by rw [R.allE_node]; exact h2
        by_cases hm : (eff (R.lab c, R.rc t c)).2.lv = newLv l
            (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) ∧
            (eff (R.lab c, R.rc t c)).2.leader = l.2.leader
        · obtain ⟨c1, c2, -⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos t c))
            (arr := rv R.G (R.pos t c)) hcS' hlc hcc hm
          rw [← R.rc_succ, he] at c1 c2
          exact absurd ⟨hcS, by rw [← c2]; exact hlead, c1.symm⟩ hold
        · obtain ⟨c1, c2, c3⟩ := ruleCore_settled_capture (deg := R.G.degree (R.pos t c))
            (arr := rv R.G (R.pos t c)) hcS' hlc hcc hm
          rw [← R.rc_succ] at c1 c2 c3
          rw [R.allE_node] at c1
          obtain ⟨hleq, hLu⟩ := R.amax_is hl (by rw [← c2]; exact hlead)
          refine ⟨hLu, by rw [c3, hleq]; exact portOf_eff _, by rw [hleq], ?_⟩
          have hl' : amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L) := by
            rw [hLu, hl, hleq]
          obtain ⟨-, f2, -⟩ := R.amax_facts hl'
          rw [c1, hleq, ← R.sig_lv, f2, hLu]
      · obtain ⟨c1, c2, -⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t c))
          (arr := rv R.G (R.pos t c)) (O := (obsA R.lab (R.pos t) (R.rc t) c).map eff) hcS'
          (Or.inr (by rw [R.allE_node]; omega))
        rw [← R.rc_succ, he] at c1 c2
        exact absurd ⟨hcS, by rw [← c2]; exact hlead, c1.symm⟩ hold
  · have hS' : (eff (R.lab c, R.rc t c)).2.mode ≠ .S := by rw [eff_mode]; exact hcS
    have hm1 : (ruleCore (R.G.degree (R.pos t c)) (rv R.G (R.pos t c)) (eff (R.lab c, R.rc t c))
        ((obsA R.lab (R.pos t) (R.rc t) c).map eff)).1.mode = .S := by
      rw [← R.rc_succ]; exact hc1
    obtain ⟨l, hl, -, -, c1, c2, c3⟩ := ruleCore_other_S hS' hm1
    rw [← R.rc_succ] at c1 c2 c3
    rw [R.allE_node] at hl c1
    obtain ⟨hleq, hLu⟩ := R.amax_is hl (by rw [← c2]; exact hlead)
    refine ⟨hLu, by rw [c3, hleq]; exact portOf_eff _, hl.trans (by rw [hleq]), ?_⟩
    have hl' : amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L) := by
      rw [hLu, hl, hleq]
    obtain ⟨-, f2, -⟩ := R.amax_facts hl'
    rw [c1, hleq, ← R.sig_lv, f2, hLu]

/-! ## K3: the rotor of a minion -/

/-- A minion keeps its rotor when its leader is elsewhere. -/
theorem last_keep (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {c : Fin k} (hs : R.Surv L i t)
    (hcS : R.IsSet t c) (he : R.EqS L i (R.rc t c)) (he1 : R.EqS L i (R.rc (t + 1) c))
    (hne : R.pos t L ≠ R.pos t c) : (R.rc (t + 1) c).last = (R.rc t c).last := by
  obtain ⟨h0, h1, h2, h3⟩ := hs
  have hm : R.Minion t c L := ⟨hcS, by rw [he.1, h2], he.2⟩
  obtain ⟨-, -, hr⟩ := R.minion_next hn hm h0 h1 (by rw [h2, h3])
  rcases hr with ⟨-, hl | hl⟩ | hst
  · exact hl
  · exact absurd hl hne
  · exfalso
    unfold Stronger at hst; rw [R.sig_lv, R.sig_leader_L h0] at hst
    unfold EqS at he1; omega

/-- The rule applied to a minion on its leader's node. -/
theorem minion_here (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {c : Fin k} (hs : R.Surv L i t)
    (hcS : R.IsSet t c) (he : R.EqS L i (R.rc t c)) (hpos : R.pos t c = R.pos t L) :
    R.EqS L i (R.rc (t + 1) c) ∧
    (R.rc (t + 1) c).last = (if portOf (R.rc t L) = (R.rc t c).last ∧ t % 4 = 0 then
      (portOf (R.rc t L) + 1) % R.G.degree (R.pos t L) else (R.rc t c).last) := by
  obtain ⟨hl, hnl, hslv, hsld, hslot, hpo, -⟩ := surv_facts hn hs
  have hcL : c ≠ L := fun h => by
    subst h; unfold IsSet at hcS; rw [hs.1] at hcS; cases hcS
  have hcard := R.card_nodeE hcL hpos rfl
  have hcS' : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact hcS
  have he' := eff_settled (x := (R.lab c, R.rc t c)) hcS
  have hlc : amaxL (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) =
      some (R.lab L, R.sig t L) := by rw [R.allE_node, hpos]; exact hl
  have hcc : 2 ≤ Multiset.card (eff (R.lab c, R.rc t c) ::ₘ
      (obsA R.lab (R.pos t) (R.rc t) c).map eff) := by rw [R.allE_node, hpos]; exact hcard
  have hm' : (eff (R.lab c, R.rc t c)).2.lv = newLv (R.lab L, R.sig t L)
      (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) ∧
      (eff (R.lab c, R.rc t c)).2.leader = (R.lab L, R.sig t L).2.leader := by
    rw [R.allE_node, he', hpos, hnl]; exact ⟨he.1, by rw [he.2]; exact hsld.symm⟩
  obtain ⟨c1, c2, c3⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos t c))
    (arr := rv R.G (R.pos t c)) hcS' hlc hcc hm'
  rw [← R.rc_succ, he'] at c1 c2 c3
  refine ⟨⟨by rw [c1]; exact he.1, by rw [c2]; exact he.2⟩, ?_⟩
  rw [c3]
  dsimp only
  rw [hpo, hslot, Nat.mod_mod, hpos]

/-! ## K4/K5: the move and the port of the leader -/

theorem lead_next (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} (hs : R.SurvW L i t) :
    R.pos (t + 1) L = mvA R.G (R.pos t L)
        (moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L))) ∧
    portOf (R.rc (t + 1) L) =
      ((moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L))).map
        (rv R.G (R.pos t L))).getD (portOf (R.rc t L)) := by
  obtain ⟨hl, -, -, -, hpo⟩ := surv_facts_w hn hs
  obtain ⟨-, -, -, f4, f5, f6⟩ := R.amax_facts hl
  refine ⟨f6, ?_⟩
  rcases hmv : moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) with _ | p
  · rw [hmv] at f5
    rw [portOf_of_port f5 f4, hpo]; rfl
  · rw [hmv] at f5
    rw [portOf_of_pin f5]; rfl

/-- The move of the leader's group on a node with the settled agent `s`. -/
theorem lead_move_S (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} (hs : R.SurvW L i t) {s : Fin k}
    (hsS : R.IsSet t s) (hsp : R.pos t s = R.pos t L) :
    moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) =
      groupMove (R.G.degree (R.pos t L)) (R.sig t L) i (portOf (R.rc t L)) (R.rc t s) := by
  obtain ⟨hl, hnl, -, -, hpo⟩ := surv_facts_w hn hs
  have hsL : s ≠ L := fun h => by
    subst h; unfold IsSet at hsS; rw [hs.1] at hsS; cases hsS
  have hso : settledOf (R.nodeE t (R.pos t L)) = some (R.rc t s) := by
    rw [← hsp]; exact R.settledOf_node hsS
  rw [moveOf_amax_S hl hso (R.card_nodeE hsL hsp rfl), hnl, hpo]

theorem lead_move_noS (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} (hs : R.SurvW L i t)
    (hno : ∀ c, R.IsSet t c → R.pos t c ≠ R.pos t L) :
    moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) = none := by
  obtain ⟨hl, -⟩ := surv_facts_w hn hs
  exact moveOf_amax_noS hl (R.settledOf_node_none (fun a ha hsa => hno a hsa ha))

/-! ## K6: settling on an unsettled node -/

/-- **On a node without a settled agent, with another agent, the chosen zombie settles** as a
minion with the leader's port. -/
theorem settle_exists (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} (hs : R.SurvW L i t)
    (hno : ∀ c, R.IsSet t c → R.pos t c ≠ R.pos t L)
    (hother : ∃ a, a ≠ L ∧ R.pos t a = R.pos t L) :
    ∃ c, R.pos t c = R.pos t L ∧ R.IsSet (t + 1) c ∧ R.EqS L i (R.rc (t + 1) c) ∧
      (R.rc (t + 1) c).last = portOf (R.rc t L) ∧ R.pos (t + 1) c = R.pos t L := by
  obtain ⟨hl, hnl, hsld, -, hpo⟩ := surv_facts_w hn hs
  set S := Finset.univ.filter (fun a => a ≠ L ∧ R.pos t a = R.pos t L)
  have hne : S.Nonempty := by
    obtain ⟨a, ha1, ha2⟩ := hother
    exact ⟨a, by simp [S, ha1, ha2]⟩
  obtain ⟨c, hcS, hmin⟩ := S.exists_min_image R.lab hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hcS
  have hcset : ¬ R.IsSet t c := fun h => hno c h hcS.2
  have hS' : (eff (R.lab c, R.rc t c)).2.mode ≠ .S := by rw [eff_mode]; exact hcset
  have hso : settledOf (R.nodeE t (R.pos t L)) = none :=
    R.settledOf_node_none (fun a ha hsa => hno a hsa ha)
  have hcard := R.card_nodeE hcS.1 hcS.2 rfl
  have hchosen : IsChosen (eff (R.lab c, R.rc t c)) (R.lab L, R.sig t L)
      (R.nodeE t (R.pos t L)) := by
    refine ⟨fun h => hcS.1 (R.hlab h), ?_⟩
    intro y hy hyL _ hyc
    obtain ⟨a, ha, rfl⟩ := R.mem_nodeE_sig.mp hy
    have haL : a ≠ L := fun h => hyL (by rw [h])
    have := hmin a (by simp [S, haL, ha])
    have hac : R.lab a ≠ R.lab c := hyc
    show R.lab c < R.lab a
    omega
  have hall : eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff =
      R.nodeE t (R.pos t L) := by rw [R.allE_node, hcS.2]
  obtain ⟨m1, m2, m3, m4⟩ := ruleCore_chosen (deg := R.G.degree (R.pos t c))
    (arr := rv R.G (R.pos t c)) hS' (l := (R.lab L, R.sig t L)) (by rw [hall]; exact hl)
    (fun h => hcS.1 (R.hlab h)) (by rw [hall]; exact hcard) (by rw [hall]; exact hso)
    (by rw [hall]; exact hchosen)
  rw [← R.rc_succ] at m1 m2 m3 m4
  refine ⟨c, hcS.2, m1, ⟨by rw [m2, hall, hnl], by rw [m3]; exact hsld⟩, by rw [m4, hpo],
    (R.set_pos m1).trans hcS.2⟩

/-! ## The tree is smaller than the team -/

theorem card_lt {t : ℕ} {T : Finset (Fin n)} {L : Fin k} (hL : ¬ R.IsSet t L)
    (hT : ∀ v ∈ T, ∃ c, R.IsSet t c ∧ R.pos t c = v) : T.card < k := by
  have hk : 0 < k := Fin.pos L
  let f : Fin n → Fin k := fun v =>
    if h : ∃ c, R.IsSet t c ∧ R.pos t c = v then Classical.choose h else L
  have hf : ∀ v ∈ T, R.IsSet t (f v) ∧ R.pos t (f v) = v := by
    intro v hv
    have h := hT v hv
    simp only [f, dif_pos h]
    exact Classical.choose_spec h
  have := Finset.card_le_card_of_injOn (s := T) (t := Finset.univ.erase L) f ?_ ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  · intro v hv
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    intro h; exact hL (h ▸ (hf v hv).1)
  · intro v hv v' hv' he
    rw [← (hf v hv).2, ← (hf v' hv').2]
    exact congrArg (R.pos t) he

/-! ## The simulation relation -/

variable (R)

/-- **The simulation relation** between the run at `t` and the abstract state `B`. -/
structure Sim (L : Fin k) (i t : ℕ) (B : DSt n) : Prop where
  s1 : ∀ v ∈ B.tr, ∃ c, R.IsSet t c ∧ R.pos t c = v ∧ R.GeS L i (R.rc t c)
  s2 : ∀ c, R.IsSet t c → R.pos t c ∈ B.tr → R.EqS L i (R.rc t c) →
    (R.rc t c).last = B.rho R.G (R.pos t c)
  s3 : ∀ c, R.IsSet t c → R.EqS L i (R.rc t c) → R.pos t c ∈ B.tr

variable {R}

/-- **The simulation is kept** by a round in which `L` survives, given what happens on the new
tree nodes and on `L`'s node. -/
theorem sim_step (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {B B' : DSt n} (hS : R.Sim L i t B)
    (hs : R.Surv L i t) (htr : B.tr ⊆ B'.tr)
    (hnew : ∀ v ∈ B'.tr, v ∉ B.tr → ∃ c, R.IsSet (t + 1) c ∧ R.pos (t + 1) c = v ∧
      R.EqS L i (R.rc (t + 1) c) ∧ (R.rc (t + 1) c).last = B'.rho R.G v)
    (hLtr : R.pos t L ∈ B'.tr ∨ ∀ c, R.IsSet (t + 1) c → R.pos t c ≠ R.pos t L)
    (hrho : ∀ v ∈ B.tr, v ≠ R.pos t L → B'.rho R.G v = B.rho R.G v)
    (hloc : R.pos t L ∈ B.tr → ∀ c, R.IsSet t c → R.pos t c = R.pos t L →
      R.EqS L i (R.rc t c) → R.EqS L i (R.rc (t + 1) c) →
      (R.rc (t + 1) c).last = B'.rho R.G (R.pos t L)) :
    R.Sim L i (t + 1) B' := by
  have hL0 := hs.1
  -- the old minions stay minions or become stronger; a minion at `t + 1` was one at `t` or new
  have hcase : ∀ c, R.IsSet (t + 1) c → R.EqS L i (R.rc (t + 1) c) →
      (R.IsSet t c ∧ R.EqS L i (R.rc t c)) ∨
      (R.pos t L = R.pos t c ∧ (R.rc (t + 1) c).last = portOf (R.rc t L) ∧
        ¬ (R.IsSet t c ∧ R.EqS L i (R.rc t c))) := by
    intro c hc1 he1
    by_cases hold : R.IsSet t c ∧ R.EqS L i (R.rc t c)
    · exact Or.inl hold
    · right
      have hold' : ¬ (R.IsSet t c ∧ (R.rc t c).leader = R.lab L ∧
          (R.rc t c).lv = (R.rc (t + 1) c).lv) := by
        rintro ⟨h1, h2, h3⟩; exact hold ⟨h1, by rw [h3]; exact he1.1, h2⟩
      obtain ⟨p1, p2, -⟩ := R.new_minion hc1 he1.2 hold'
      exact ⟨p1, p2, hold⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    by_cases hvB : v ∈ B.tr
    · obtain ⟨c, hc, hcv, hcg⟩ := hS.s1 v hvB
      exact ⟨c, (R.set_step hc).1, (R.set_step hc).2.trans hcv, ges_step hc hcg⟩
    · obtain ⟨c, hc, hcv, hce, -⟩ := hnew v hv hvB
      refine ⟨c, hc, hcv, ?_⟩
      unfold GeS; unfold EqS at hce; omega
  · intro c hc1 hctr he1
    rw [R.set_pos hc1] at hctr ⊢
    rcases hcase c hc1 he1 with ⟨hc0, he0⟩ | ⟨hLc, hlast, hold⟩
    · have hvB := hS.s3 c hc0 he0
      by_cases hvL : R.pos t c = R.pos t L
      · rw [hvL]; exact hloc (hvL ▸ hvB) c hc0 hvL he0 he1
      · rw [last_keep hn hs hc0 he0 he1 (Ne.symm hvL), hS.s2 c hc0 hvB he0,
          hrho _ hvB hvL]
    · -- a new minion: on a new tree node
      rcases hLtr with - | hLtr
      swap; · exact absurd hLc.symm (hLtr c hc1)
      have hvB : R.pos t c ∉ B.tr := by
        intro hvB
        obtain ⟨d, hd, hdv, hdg⟩ := hS.s1 _ hvB
        by_cases hc0 : R.IsSet t c
        · have hcd : c = d := R.uniq t c d hc0 hd hdv.symm
          subst hcd
          rcases ges_cases hdg with hgt | heq
          · exact not_gts_eqs (gts_step hc0 hgt) he1
          · exact hold ⟨hc0, heq⟩
        · have hd1 := R.set_step hd
          have : d = c := R.uniq (t + 1) d c hd1.1 hc1 (by rw [hd1.2, hdv, R.set_pos hc1])
          subst this
          exact hc0 hd
      obtain ⟨c', hc', hc'v, -, hc'l⟩ := hnew _ hctr hvB
      have : c' = c := R.uniq (t + 1) c' c hc' hc1 (by rw [hc'v, R.set_pos hc1])
      subst this
      rw [← hc'l]
  · intro c hc1 he1
    rw [R.set_pos hc1]
    rcases hcase c hc1 he1 with ⟨hc0, he0⟩ | ⟨hLc, -, -⟩
    · exact htr (hS.s3 c hc0 he0)
    · rcases hLtr with hLtr | hLtr
      · rw [← hLc]; exact hLtr
      · exact absurd hLc.symm (hLtr c hc1)

/-- A weaker settled agent on `L`'s node is **captured**: it becomes a minion with `L`'s port. -/
theorem capture_here (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {c : Fin k} (hs : R.SurvW L i t)
    (hcS : R.IsSet t c) (hne : ¬ R.EqS L i (R.rc t c)) (hpos : R.pos t c = R.pos t L) :
    R.EqS L i (R.rc (t + 1) c) ∧ (R.rc (t + 1) c).last = portOf (R.rc t L) := by
  obtain ⟨hl, hnl, hsld, -, hpo⟩ := surv_facts_w hn hs
  have hcL : c ≠ L := fun h => by
    subst h; unfold IsSet at hcS; rw [hs.1] at hcS; cases hcS
  have hcard := R.card_nodeE hcL hpos rfl
  have hcS' : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact hcS
  have he' := eff_settled (x := (R.lab c, R.rc t c)) hcS
  have hlc : amaxL (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) =
      some (R.lab L, R.sig t L) := by rw [R.allE_node, hpos]; exact hl
  have hcc : 2 ≤ Multiset.card (eff (R.lab c, R.rc t c) ::ₘ
      (obsA R.lab (R.pos t) (R.rc t) c).map eff) := by rw [R.allE_node, hpos]; exact hcard
  have hm' : ¬ ((eff (R.lab c, R.rc t c)).2.lv = newLv (R.lab L, R.sig t L)
      (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) ∧
      (eff (R.lab c, R.rc t c)).2.leader = (R.lab L, R.sig t L).2.leader) := by
    rw [R.allE_node, he', hpos, hnl]
    rintro ⟨h1, h2⟩; exact hne ⟨h1, by rw [h2]; exact hsld⟩
  obtain ⟨c1, c2, c3⟩ := ruleCore_settled_capture (deg := R.G.degree (R.pos t c))
    (arr := rv R.G (R.pos t c)) hcS' hlc hcc hm'
  rw [← R.rc_succ] at c1 c2 c3
  rw [R.allE_node, hpos, hnl] at c1
  exact ⟨⟨c1, by rw [c2]; exact hsld⟩, by rw [c3]; exact hpo⟩

/-- On `L`'s node, a settled agent is not stronger than `σ`. -/
theorem not_gts_here (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {c : Fin k} (hs : R.Surv L i t)
    (hcS : R.IsSet t c) (hpos : R.pos t c = R.pos t L) : ¬ R.GtS L i (R.rc t c) := by
  obtain ⟨-, -, hslv, hsld, -, -, hmax⟩ := surv_facts hn hs
  have := hmax c hpos
  rw [R.sig_settled hcS, strLe_iff, hslv, hsld] at this
  unfold GtS; omega

end ARun

namespace DSt

variable {n D : ℕ} {G : PortGraph (Fin n) D} {A : DSt n}

theorem rho_succ_mod {h : Fin n} : (A.rho G h + 1) % G.degree h = A.pq G h := by
  unfold rho pq; rw [Nat.mod_add_mod]

end DSt

namespace ARun

variable {n D k : ℕ} (R : ARun n D k)

/-- **Explore state**: `L` on the head of the stack, its port the rotor of the head. -/
def Ex (L : Fin k) (i t : ℕ) (A : DSt n) : Prop :=
  A.Inv R.G ∧ R.Sim L i t A ∧ (∃ rest, A.stk = R.pos t L :: rest) ∧
    portOf (R.rc t L) = A.rho R.G (R.pos t L)

/-- **Probe state**: `L` on the target of the probe from the head `h`. -/
def Pr (L : Fin k) (i t : ℕ) (A : DSt n) (h : Fin n) (rest : List (Fin n)) : Prop :=
  A.Inv R.G ∧ A.stk = h :: rest ∧ A.cnt h < R.G.degree h ∧ R.Sim L i t (A.inc h) ∧
    R.pos t L = nb R.G h (A.pq R.G h) ∧ portOf (R.rc t L) = rv R.G h (A.pq R.G h) ∧
    (t % 4 = 1 ∨ ∀ c, R.IsSet t c → R.pos t c ≠ R.pos t L)

variable {R}

/-- In an explore state the head holds a minion whose rotor is `L`'s port. -/
theorem ex_minion (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {A : DSt n} (hE : R.Ex L i t A)
    (hs : R.Surv L i t) :
    ∃ c, R.IsSet t c ∧ R.pos t c = R.pos t L ∧ R.EqS L i (R.rc t c) ∧
      (R.rc t c).last = portOf (R.rc t L) := by
  obtain ⟨hI, hS, ⟨rest, hst⟩, hpo⟩ := hE
  obtain ⟨c, hc, hcv, hcg⟩ := hS.s1 _ (DSt.head_tr hI hst)
  have hne := not_gts_here hn hs hc hcv
  have heq : R.EqS L i (R.rc t c) := by
    rcases ges_cases hcg with h | h
    · exact absurd h hne
    · exact h
  refine ⟨c, hc, hcv, heq, ?_⟩
  rw [hS.s2 c hc (by rw [hcv]; exact DSt.head_tr hI hst) heq, hcv, hpo]

/-- **The scan of the head is not complete in an explore state** (closure: otherwise the tree is
the whole graph, with more nodes than settled agents). -/
theorem ex_cnt_lt (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {A : DSt n} (hE : R.Ex L i t A)
    (hs : R.Surv L i t) {rest : List (Fin n)} (hst : A.stk = R.pos t L :: rest) :
    A.cnt (R.pos t L) < R.G.degree (R.pos t L) := by
  obtain ⟨hI, hS, -, -⟩ := hE
  cases rest with
  | cons p rest' => exact (DSt.head_link hI hst).2.2.2.1
  | nil =>
    by_contra hge
    have heq : A.cnt (R.pos t L) = R.G.degree (R.pos t L) :=
      le_antisymm (hI.cnt_le _ (DSt.head_tr hI hst)) (by omega)
    have hall := DSt.tr_univ R.hconn (DSt.head_tr hI hst) (DSt.closure hI hst heq)
    have hLs : ¬ R.IsSet t L := by unfold IsSet; rw [hs.1]; decide
    have hlt := card_lt hLs (T := A.tr) (fun v hv => by
      obtain ⟨c, hc, hcv, -⟩ := hS.s1 v hv; exact ⟨c, hc, hcv⟩)
    have : A.tr = Finset.univ := Finset.eq_univ_of_forall hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hlt
    have := R.hkn
    omega

/-- **Explore state, slot ≠ 0**: nothing moves. -/
theorem ex_wait (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {A : DSt n} (hE : R.Ex L i t A)
    (hs : R.Surv L i t) (h0 : t % 4 ≠ 0) : R.Ex L i (t + 1) A := by
  obtain ⟨c, hc, hcv, hce, hcl⟩ := ex_minion hn hE hs
  obtain ⟨hI, hS, ⟨rest, hst⟩, hpo⟩ := hE
  have hmv : moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) = none := by
    rw [lead_move_S hn hs.w hc hcv]
    obtain ⟨-, -, -, hsld, hslot, -, -⟩ := surv_facts hn hs
    exact groupMove_wait ⟨hce.1, by rw [hce.2, hsld]⟩ hcl.symm (by rw [hslot]; omega)
  obtain ⟨n1, n2⟩ := lead_next hn hs.w
  rw [hmv] at n1 n2
  change R.pos (t + 1) L = R.pos t L at n1
  change portOf (R.rc (t + 1) L) = portOf (R.rc t L) at n2
  have hhtr := DSt.head_tr hI hst
  refine ⟨hI, ?_, ⟨rest, by rw [n1]; exact hst⟩, by rw [n2, n1, hpo]⟩
  refine sim_step hn hS hs subset_rfl (fun v hv hv' => absurd hv hv') (Or.inl hhtr)
    (fun _ _ _ => rfl) ?_
  intro _ c' hc' hc'v hc'e _
  obtain ⟨-, hl⟩ := minion_here hn hs hc' hc'e hc'v
  rw [hl, if_neg (fun h => h0 h.2), hS.s2 c' hc' (by rw [hc'v]; exact hhtr) hc'e, hc'v]

/-- **Explore state, slot 0**: the probe. -/
theorem ex_probe (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {A : DSt n} (hE : R.Ex L i t A)
    (hs : R.Surv L i t) (h0 : t % 4 = 0) {rest : List (Fin n)}
    (hst : A.stk = R.pos t L :: rest) : R.Pr L i (t + 1) A (R.pos t L) rest := by
  have hlt := ex_cnt_lt hn hE hs hst
  obtain ⟨c, hc, hcv, hce, hcl⟩ := ex_minion hn hE hs
  obtain ⟨hI, hS, -, hpo⟩ := hE
  have hmv : moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) =
      some (A.pq R.G (R.pos t L)) := by
    rw [lead_move_S hn hs.w hc hcv]
    obtain ⟨-, -, -, hsld, hslot, -, -⟩ := surv_facts hn hs
    rw [groupMove_fwd ⟨hce.1, by rw [hce.2, hsld]⟩ hcl.symm (by rw [hslot]; omega), hpo,
      DSt.rho_succ_mod]
  obtain ⟨n1, n2⟩ := lead_next hn hs.w
  rw [hmv] at n1 n2
  change R.pos (t + 1) L = nb R.G (R.pos t L) (A.pq R.G (R.pos t L)) at n1
  change portOf (R.rc (t + 1) L) = rv R.G (R.pos t L) (A.pq R.G (R.pos t L)) at n2
  have hhtr := DSt.head_tr hI hst
  refine ⟨hI, hst, hlt, ?_, n1, n2, Or.inl (by omega)⟩
  refine sim_step hn hS hs subset_rfl (fun v hv hv' => absurd hv hv') (Or.inl hhtr)
    (fun v _ hv => DSt.rho_inc_ne hv) ?_
  intro _ c' hc' hc'v hc'e _
  obtain ⟨-, hl⟩ := minion_here hn hs hc' hc'e hc'v
  have hc'l := hS.s2 c' hc' (by rw [hc'v]; exact hhtr) hc'e
  rw [hc'v] at hc'l
  rw [hl, if_pos ⟨by rw [hc'l, hpo], h0⟩, hpo, DSt.rho_succ_mod, DSt.rho_inc_self]

/-- **Probe state, resolution**: `L` meets the target. Either it waits alone (the probe state is
kept) or, if another agent is there, the state becomes an explore state of the abstract DFS
after one more probe (bounce, self-loop, pop or push). -/
theorem pr_step (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} {A : DSt n} {h : Fin n}
    {rest : List (Fin n)} (hP : R.Pr L i t A h rest) (hs : R.Surv L i t) :
    (R.Pr L i (t + 1) A h rest ∧ ¬ ∃ a, a ≠ L ∧ R.pos t a = R.pos t L) ∨
      ∃ A', R.Ex L i (t + 1) A' ∧ A'.F = A.F + 1 := by
  obtain ⟨hI, hst, hlt, hS, hw, ha, hslot⟩ := hP
  have hhtr := DSt.head_tr hI hst
  set q := A.pq R.G h with hq
  set w := nb R.G h q with hwdef
  have hqlt : q < R.G.degree h := DSt.pq_lt hI hhtr
  have hwb := nb_back R.G h hqlt
  have hrr := rv_rv R.G h hqlt
  rw [← hwdef] at hwb hrr
  obtain ⟨n1, n2⟩ := lead_next hn hs.w
  have hFinc : (A.inc h).F = A.F + 1 := DSt.F_inc hhtr
  by_cases hset : ∃ s, R.IsSet t s ∧ R.pos t s = R.pos t L
  · obtain ⟨s, hsS, hsp⟩ := hset
    have h1 : t % 4 = 1 := by
      rcases hslot with h1 | h1
      · exact h1
      · exact absurd hsp (h1 s hsS)
    right
    by_cases hwt : w ∈ A.tr
    · -- the target is a tree node: it holds a minion
      obtain ⟨c, hc, hcv, hcg⟩ := hS.s1 w hwt
      have hcv' : R.pos t c = R.pos t L := by rw [hcv, hw]
      have hce : R.EqS L i (R.rc t c) := by
        rcases ges_cases hcg with h' | h'
        · exact absurd h' (not_gts_here hn hs hc hcv')
        · exact h'
      have hcl : (R.rc t c).last = (A.inc h).rho R.G w := by
        rw [hS.s2 c hc (by rw [hcv]; exact hwt) hce, hcv]
      obtain ⟨-, -, -, hsld, hslot', -, -⟩ := surv_facts hn hs
      have hloc : ∀ B' : DSt n, B'.rho R.G w = (A.inc h).rho R.G w →
          R.pos t L ∈ (A.inc h).tr → ∀ c', R.IsSet t c' → R.pos t c' = R.pos t L →
          R.EqS L i (R.rc t c') → R.EqS L i (R.rc (t + 1) c') →
          (R.rc (t + 1) c').last = B'.rho R.G (R.pos t L) := by
        intro B' hB' _ c' hc' hc'v hc'e _
        obtain ⟨-, hl⟩ := minion_here hn hs hc' hc'e hc'v
        rw [hl, if_neg (fun h' => by omega), hS.s2 c' hc' (by rw [hc'v, hw]; exact hwt) hc'e,
          hc'v, hw, hB']
      by_cases hca : (R.rc t c).last = portOf (R.rc t L)
      · -- the minion points back: `L` stays
        have hmv : moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) = none := by
          rw [lead_move_S hn hs.w hc hcv']
          exact groupMove_wait ⟨hce.1, by rw [hce.2, hsld]⟩ hca.symm (by rw [hslot']; omega)
        rw [hmv] at n1 n2
        change R.pos (t + 1) L = R.pos t L at n1
        change portOf (R.rc (t + 1) L) = portOf (R.rc t L) at n2
        by_cases hwh : w = h
        · -- a self-loop
          have hself : nb R.G h q = h := hwh
          have hc2 := DSt.self_ok hI hst hlt hself
          refine ⟨A.inc h, ⟨DSt.inv_inc hI hst hlt (by rw [hself]; exact hhtr) hc2, ?_,
            ⟨rest, by rw [DSt.inc_stk, hst, n1, hw, hwh]⟩, ?_⟩, hFinc⟩
          · exact sim_step hn hS hs subset_rfl (fun v hv hv' => absurd hv hv')
              (Or.inl (by rw [hw]; exact hwt)) (fun _ _ _ => rfl) (hloc _ rfl)
          · rw [n2, n1, ha, hw, hwh, DSt.rho_inc_self, ← hq]
            exact rv_self R.G hqlt hself
        · -- the parent: pop
          have hρ : A.rho R.G w = rv R.G h q := by
            rw [← DSt.rho_inc_ne hwh, ← hcl, hca, ha]
          obtain ⟨rest', hr, heq⟩ := DSt.enter_class hI hst hlt hwt hwh hρ
          rw [hr] at hst
          obtain ⟨hI', hst'⟩ := DSt.inv_pop hI hst heq
          refine ⟨(A.inc h).pop, ⟨hI', ?_, ⟨rest', by rw [hst', n1, hw]⟩, ?_⟩,
            by rw [DSt.F_pop, hFinc]⟩
          · exact sim_step hn hS hs subset_rfl (fun v hv hv' => absurd hv hv')
              (Or.inl (by rw [hw]; exact hwt)) (fun _ _ _ => rfl) (hloc _ rfl)
          · rw [n2, n1, ha, hw, DSt.rho_pop, DSt.rho_inc_ne hwh, hρ]
      · -- the minion points elsewhere: bounce back to `h`
        have hmv : moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) =
            some (portOf (R.rc t L)) := by
          rw [lead_move_S hn hs.w hc hcv']
          unfold groupMove
          rw [if_neg (not_not.mpr ⟨hce.1, by rw [hce.2, hsld]⟩), if_pos (Ne.symm hca)]
        rw [hmv] at n1 n2
        change R.pos (t + 1) L = nb R.G (R.pos t L) (portOf (R.rc t L)) at n1
        change portOf (R.rc (t + 1) L) = rv R.G (R.pos t L) (portOf (R.rc t L)) at n2
        rw [ha, hw] at n1 n2
        rw [hwb.1] at n1
        rw [hrr] at n2
        have hc2 : rest = [] ∨ A.cnt h + 1 < R.G.degree h := by
          cases rest with
          | nil => exact Or.inl rfl
          | cons p rest' =>
            right
            by_contra hne
            have hbt := DSt.back_target hI hst (by omega)
            have hph : p ≠ h := by
              have hnd := hI.nodup; rw [hst] at hnd
              exact fun e => (List.nodup_cons.mp hnd).1 (by rw [e]; simp)
            apply hca
            rw [hcl, ha]
            change (A.inc h).rho R.G (nb R.G h q) = rv R.G h q
            rw [hbt.1, DSt.rho_inc_ne hph, ← hbt.2]
        refine ⟨A.inc h, ⟨DSt.inv_inc hI hst hlt hwt hc2, ?_,
          ⟨rest, by rw [DSt.inc_stk, hst, n1]⟩, ?_⟩, hFinc⟩
        · exact sim_step hn hS hs subset_rfl (fun v hv hv' => absurd hv hv')
            (Or.inl (by rw [hw]; exact hwt)) (fun _ _ _ => rfl) (hloc _ rfl)
        · rw [n2, n1, DSt.rho_inc_self]
    · -- a new node with a weaker settled agent: capture, push
      have hsne : ¬ R.EqS L i (R.rc t s) := fun he => hwt (by
        have := hS.s3 s hsS he; rw [hsp, hw] at this; exact this)
      obtain ⟨-, -, -, hsld, -, -, -⟩ := surv_facts hn hs
      have hmv : moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) = none := by
        rw [lead_move_S hn hs.w hsS hsp]
        apply groupMove_not_minion
        rintro ⟨h1', h2'⟩; exact hsne ⟨h1', by rw [h2', hsld]⟩
      rw [hmv] at n1 n2
      change R.pos (t + 1) L = R.pos t L at n1
      change portOf (R.rc (t + 1) L) = portOf (R.rc t L) at n2
      obtain ⟨hce, hcl⟩ := capture_here hn hs.w hsS hsne hsp
      have hs1 := R.set_step hsS
      have hwtr : w ∉ (A.inc h).tr := hwt
      have ha' : rv R.G h q < R.G.degree w := hwb.2
      refine ⟨(A.inc h).push w (rv R.G h q) h q,
        ⟨DSt.inv_push hI hst hlt rfl rfl rfl hwt, ?_, ⟨A.stk, by simp [DSt.push, n1, hw]⟩, ?_⟩,
        by rw [DSt.F_push hwtr, hFinc]⟩
      · refine sim_step hn hS hs (Finset.subset_insert _ _) ?_ (Or.inl (by
          simp [DSt.push, hw])) (fun v hv _ => DSt.rho_push_ne (fun e => hwt (e ▸ hv)))
          (fun h' => absurd (hw ▸ h') hwt)
        intro v hv hv'
        simp only [DSt.push, Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · exact ⟨s, hs1.1, by rw [hs1.2, hsp, hw], hce,
            by rw [hcl, ha, DSt.rho_push_self ha']⟩
        · exact absurd hv hv'
      · rw [n2, n1, ha, hw, DSt.rho_push_self ha']
  · -- no settled agent on the target
    push_neg at hset
    have hno : ∀ c, R.IsSet t c → R.pos t c ≠ R.pos t L := hset
    have hwt : w ∉ A.tr := fun hwt => by
      obtain ⟨c, hc, hcv, -⟩ := hS.s1 w hwt
      exact hno c hc (by rw [hcv, hw])
    have hmv := lead_move_noS hn hs.w hno
    rw [hmv] at n1 n2
    change R.pos (t + 1) L = R.pos t L at n1
    change portOf (R.rc (t + 1) L) = portOf (R.rc t L) at n2
    by_cases hother : ∃ a, a ≠ L ∧ R.pos t a = R.pos t L
    · -- settle a zombie, push
      right
      obtain ⟨c, hcp, hc1, hce, hcl, hcp1⟩ := settle_exists hn hs.w hno hother
      have hwtr : w ∉ (A.inc h).tr := hwt
      have ha' : rv R.G h q < R.G.degree w := hwb.2
      refine ⟨(A.inc h).push w (rv R.G h q) h q,
        ⟨DSt.inv_push hI hst hlt rfl rfl rfl hwt, ?_, ⟨A.stk, by simp [DSt.push, n1, hw]⟩, ?_⟩,
        by rw [DSt.F_push hwtr, hFinc]⟩
      · refine sim_step hn hS hs (Finset.subset_insert _ _) ?_ (Or.inl (by
          simp [DSt.push, hw])) (fun v hv _ => DSt.rho_push_ne (fun e => hwt (e ▸ hv)))
          (fun h' => absurd (hw ▸ h') hwt)
        intro v hv hv'
        simp only [DSt.push, Finset.mem_insert] at hv
        rcases hv with rfl | hv
        · exact ⟨c, hc1, by rw [hcp1, hw], hce, by rw [hcl, ha, DSt.rho_push_self ha']⟩
        · exact absurd hv hv'
      · rw [n2, n1, ha, hw, DSt.rho_push_self ha']
    · -- alone: wait
      left
      refine ⟨⟨hI, hst, hlt, ?_, by rw [n1, hw], by rw [n2, ha], Or.inr ?_⟩, hother⟩
      · refine sim_step hn hS hs subset_rfl (fun v hv hv' => absurd hv hv') (Or.inr ?_)
          (fun _ _ _ => rfl) (fun h' => absurd (hw ▸ h') hwt)
        intro c hc1 hcp
        have hcL : c ≠ L := fun e => by
          subst e; unfold IsSet at hc1; rw [hs.2.1] at hc1; cases hc1
        exact hother ⟨c, hcL, hcp⟩
      · intro c hc1 hcp
        have hcL : c ≠ L := fun e => by
          subst e; unfold IsSet at hc1; rw [hs.2.1] at hc1; cases hc1
        exact hother ⟨c, hcL, by rw [← R.set_pos hc1, hcp, n1]⟩

/-! ## The start of a level -/

/-- The level of every agent never decreases. -/
theorem lv_succ_ge (t : ℕ) (a : Fin k) : (R.rc t a).lv ≤ (R.rc (t + 1) a).lv := by
  by_cases h1 : R.IsSet (t + 1) a
  · by_cases h0 : R.IsSet t a
    · have := R.set_strength_mono h0
      rw [strLe_iff] at this; omega
    · have hS' : (eff (R.lab a, R.rc t a)).2.mode ≠ .S := by rw [eff_mode]; exact h0
      have hm1 : (ruleCore (R.G.degree (R.pos t a)) (rv R.G (R.pos t a)) (eff (R.lab a, R.rc t a))
          ((obsA R.lab (R.pos t) (R.rc t) a).map eff)).1.mode = .S := by
        rw [← R.rc_succ]; exact h1
      obtain ⟨l, hl, -, -, c1, -, -⟩ := ruleCore_other_S hS' hm1
      rw [← R.rc_succ] at c1
      rw [R.allE_def] at hl c1
      have h2 := R.lv_le_amax hl (rfl : R.pos t a = R.pos t a)
      have h3 := le_newLv l (R.allE t a)
      omega
  · exact R.lv_step h1

/-- **A settled agent with the leader field `lab L` has a level at most `L`'s.** -/
theorem lab_inv (L : Fin k) : ∀ t c, R.IsSet t c → (R.rc t c).leader = R.lab L →
    (R.rc t c).lv ≤ (R.rc t L).lv := by
  intro t
  induction t with
  | zero =>
    intro c hc
    unfold IsSet at hc; rw [R.hinit c] at hc; cases hc
  | succ t ih =>
    intro c hc1 hld
    by_cases hold : R.IsSet t c ∧ (R.rc t c).leader = R.lab L ∧ (R.rc t c).lv = (R.rc (t + 1) c).lv
    · obtain ⟨h0, h2, h3⟩ := hold
      rw [← h3]
      exact (ih c h0 h2).trans (lv_succ_ge t L)
    · obtain ⟨-, -, -, h⟩ := R.new_minion hc1 hld hold
      omega

variable (R)

/-- Somebody else stands on `L`'s node. -/
def Act (L : Fin k) (t : ℕ) : Prop := ∃ a, a ≠ L ∧ R.pos t a = R.pos t L

/-- **Empty state**: no minion of strength `σ` anywhere, `L` on a node without a settled agent. -/
def Zs (L : Fin k) (i t : ℕ) : Prop :=
  (∀ c, R.IsSet t c → ¬ R.EqS L i (R.rc t c)) ∧ (∀ c, R.IsSet t c → R.pos t c ≠ R.pos t L)

variable {R}

/-- The first minion of a level makes an explore state of the initial abstract state. -/
theorem ex_init (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} (hs : R.SurvW L i t)
    (hno : ∀ c, R.IsSet t c → ¬ R.EqS L i (R.rc t c))
    (hstay : R.pos (t + 1) L = R.pos t L) (hpo : portOf (R.rc (t + 1) L) = portOf (R.rc t L))
    {c : Fin k} (hc1 : R.IsSet (t + 1) c) (hcp : R.pos (t + 1) c = R.pos t L)
    (hce : R.EqS L i (R.rc (t + 1) c)) (hcl : (R.rc (t + 1) c).last = portOf (R.rc t L)) :
    R.Ex L i (t + 1) (DSt.init (R.pos t L) (portOf (R.rc t L))) := by
  have hp : portOf (R.rc t L) < R.G.degree (R.pos t L) := (R.core_all hn t).c4 L hs.1
  have hrho : (DSt.init (R.pos t L) (portOf (R.rc t L))).rho R.G (R.pos t L) =
      portOf (R.rc t L) := by
    simp [DSt.rho, DSt.init, Nat.mod_eq_of_lt hp]
  refine ⟨DSt.inv_init R.G hp, ⟨?_, ?_, ?_⟩, ⟨[], by simp [DSt.init, hstay]⟩,
    by rw [hpo, hstay, hrho]⟩
  · intro v hv
    simp only [DSt.init, Finset.mem_singleton] at hv
    subst hv
    exact ⟨c, hc1, hcp, by unfold GeS; unfold EqS at hce; omega⟩
  · intro c' hc' hc'v hc'e
    simp only [DSt.init, Finset.mem_singleton] at hc'v
    have : c' = c := R.uniq (t + 1) c' c hc' hc1 (by rw [hc'v, hcp])
    subst this
    rw [hc'v, hrho, hcl]
  · intro c' hc' hc'e
    simp only [DSt.init, Finset.mem_singleton]
    by_cases hold : R.IsSet t c' ∧ (R.rc t c').leader = R.lab L ∧
        (R.rc t c').lv = (R.rc (t + 1) c').lv
    · exact absurd ⟨hold.2.2.trans hc'e.1, hold.2.1⟩ (hno c' hold.1)
    · obtain ⟨hLc, -⟩ := R.new_minion hc' hc'e.2 hold
      rw [R.set_pos hc', ← hLc]

/-- **The empty state**: `L` waits alone, or the first minion settles. -/
theorem z_step (hn : 2 ≤ n) {L : Fin k} {i t : ℕ} (hZ : R.Zs L i t) (hs : R.Surv L i t) :
    (R.Zs L i (t + 1) ∧ ¬ R.Act L t) ∨
      R.Ex L i (t + 1) (DSt.init (R.pos t L) (portOf (R.rc t L))) := by
  have hmv := lead_move_noS hn hs.w hZ.2
  obtain ⟨n1, n2⟩ := lead_next hn hs.w
  rw [hmv] at n1 n2
  change R.pos (t + 1) L = R.pos t L at n1
  change portOf (R.rc (t + 1) L) = portOf (R.rc t L) at n2
  by_cases hact : R.Act L t
  · right
    obtain ⟨c, -, hc1, hce, hcl, hcp1⟩ := settle_exists hn hs.w hZ.2 hact
    exact ex_init hn hs.w hZ.1 n1 n2 hc1 hcp1 hce hcl
  · left
    have hL1 : ∀ c, R.IsSet (t + 1) c → c ≠ L := fun c hc e => by
      subst e; unfold IsSet at hc; rw [hs.2.1] at hc; cases hc
    refine ⟨⟨?_, ?_⟩, hact⟩
    · intro c hc1 hce
      by_cases hold : R.IsSet t c ∧ (R.rc t c).leader = R.lab L ∧
          (R.rc t c).lv = (R.rc (t + 1) c).lv
      · exact hZ.1 c hold.1 ⟨hold.2.2.trans hce.1, hold.2.1⟩
      · obtain ⟨hLc, -⟩ := R.new_minion hc1 hce.2 hold
        exact hact ⟨c, hL1 c hc1, hLc.symm⟩
    · intro c hc1 hcp
      exact hact ⟨c, hL1 c hc1, by rw [← R.set_pos hc1, hcp, n1]⟩

/-- **The round in which `L` rises to level `i`** makes an explore state of the initial abstract
state (the equal-level agent that made `L` rise is there, so a minion is captured or settled). -/
theorem rise_start (hn : 2 ≤ n) {L : Fin k} {t : ℕ} (hL1 : (R.rc (t + 1) L).mode = .L)
    (hlt : (R.rc t L).lv < (R.rc (t + 1) L).lv) :
    R.Ex L (R.rc (t + 1) L).lv (t + 1) (DSt.init (R.pos t L) (portOf (R.rc t L))) := by
  set i := (R.rc (t + 1) L).lv
  have hL0 : (R.rc t L).mode = .L := (R.L_step hL1).1
  have hs : R.SurvW L i t := ⟨hL0, hL1, rfl⟩
  obtain ⟨hl, hnl, hsld, -, hpo⟩ := surv_facts_w hn hs
  -- the minions of level `i` do not exist yet
  have hno : ∀ c, R.IsSet t c → ¬ R.EqS L i (R.rc t c) := fun c hc hce => by
    have := R.lab_inv L t c hc hce.2
    rw [hce.1] at this; omega
  -- an equal-level non-settled agent is there
  have hrise : newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t L)) ≠ (R.sig t L).lv := by
    rw [hnl, R.sig_lv]; omega
  obtain ⟨z, hz, hzL, hzS, -⟩ : ∃ z ∈ R.nodeE t (R.pos t L), z.1 ≠ R.lab L ∧ z.2.mode ≠ .S ∧
      z.2.lv = (R.sig t L).lv := by
    rcases newLv_cases (R.lab L, R.sig t L) (R.nodeE t (R.pos t L)) with h | ⟨-, h⟩
    · exact absurd h hrise
    · exact h
  obtain ⟨a, ha, rfl⟩ := R.mem_nodeE_sig.mp hz
  have haL : a ≠ L := fun e => hzL (by rw [e])
  have hmax : ∀ y, R.pos t y = R.pos t L → StrLe (R.sig t y) (R.sig t L) := by
    obtain ⟨M, hMu, hMe, -, hM⟩ := R.amax_agent hl
    have : M = L := R.hlab (congrArg Prod.fst hMe).symm
    subst this; exact hM
  obtain ⟨n1, n2⟩ := lead_next hn hs
  by_cases hset : ∃ s, R.IsSet t s ∧ R.pos t s = R.pos t L
  · obtain ⟨s, hsS, hsp⟩ := hset
    have hsne : ¬ R.EqS L i (R.rc t s) := hno s hsS
    have hmv : moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) = none := by
      rw [lead_move_S hn hs hsS hsp]
      apply groupMove_not_minion
      rintro ⟨h1', h2'⟩; exact hsne ⟨h1', by rw [h2', hsld]⟩
    rw [hmv] at n1 n2
    obtain ⟨hce, hcl⟩ := capture_here hn hs hsS hsne hsp
    have hs1 := R.set_step hsS
    exact ex_init hn hs hno n1 n2 hs1.1 (hs1.2.trans hsp) hce hcl
  · push_neg at hset
    have hmv := lead_move_noS hn hs hset
    rw [hmv] at n1 n2
    obtain ⟨c, -, hc1, hce, hcl, hcp1⟩ := settle_exists hn hs hset ⟨a, haL, ha⟩
    exact ex_init hn hs hno n1 n2 hc1 hcp1 hce hcl

/-! ## The potential and paper Lemma 5 -/

variable (R)

/-- **The DFS state of `L` at level `i` at round `t`, with potential at least `v`**: empty
(potential 0), explore (`5 F + phase + 1`) or probe (`5 F + 5`). -/
def DState (L : Fin k) (i t v : ℕ) : Prop :=
  (R.rc t L).mode = .L ∧
  ((v = 0 ∧ R.Zs L i t) ∨
   (∃ A, R.Ex L i t A ∧ v ≤ 5 * A.F + (t % 4 + 3) % 4 + 1) ∨
   (∃ A h rest, R.Pr L i t A h rest ∧ v ≤ 5 * A.F + 5))

variable {R}

/-- **One round**: the potential never drops, and rises in every round in which somebody else
stands on `L`'s node. -/
theorem dstate_step (hn : 2 ≤ n) {L : Fin k} {i t v : ℕ} (hD : R.DState L i t v)
    (hs : R.Surv L i t) : R.DState L i (t + 1) (v + if R.Act L t then 1 else 0) := by
  obtain ⟨-, hD⟩ := hD
  refine ⟨hs.2.1, ?_⟩
  rcases hD with ⟨rfl, hZ⟩ | ⟨A, hE, hv⟩ | ⟨A, h, rest, hP, hv⟩
  · rcases z_step hn hZ hs with ⟨hZ', hna⟩ | hE
    · left; simp [hna, hZ']
    · right; left
      refine ⟨_, hE, ?_⟩
      split_ifs <;> omega
  · have hact : R.Act L t := by
      obtain ⟨c, hc, hcv, -, -⟩ := ex_minion hn hE hs
      exact ⟨c, ⟨fun e => (by subst e; unfold IsSet at hc; rw [hs.1] at hc; cases hc), hcv⟩⟩
    rw [if_pos hact]
    by_cases h0 : t % 4 = 0
    · obtain ⟨rest, hst⟩ := hE.2.2.1
      right; right
      exact ⟨A, _, rest, ex_probe hn hE hs h0 hst, by rw [h0] at hv; omega⟩
    · right; left
      refine ⟨A, ex_wait hn hE hs h0, ?_⟩
      have : (t + 1) % 4 = t % 4 + 1 ∨ (t % 4 = 3 ∧ (t + 1) % 4 = 0) := by omega
      rcases this with h' | ⟨h3, h'⟩
      · rw [h']; have : t % 4 < 3 := by omega
        have : (t % 4 + 1 + 3) % 4 = (t % 4 + 3) % 4 + 1 := by omega
        omega
      · rw [h', h3] at *; omega
  · rcases pr_step hn hP hs with ⟨hP', hna⟩ | ⟨A', hE', hF⟩
    · right; right
      rw [if_neg (show ¬ R.Act L t from hna)]
      exact ⟨A, h, rest, hP', by omega⟩
    · right; left
      refine ⟨A', hE', ?_⟩
      rw [hF]; split_ifs <;> omega

/-- **Paper Lemma 5, counting form**: over rounds `t₀, …, t₀ + T - 1` in which `L` survives as
a leader of level `i`, the potential rises by the number of rounds in which somebody else stands
on `L`'s node. -/
theorem dstate_window (hn : 2 ≤ n) {L : Fin k} {i t₀ v₀ : ℕ} (hD : R.DState L i t₀ v₀) :
    ∀ T, (∀ j, j < T → R.Surv L i (t₀ + j)) →
      R.DState L i (t₀ + T) (v₀ + ((Finset.range T).filter (fun j => R.Act L (t₀ + j))).card) := by
  intro T
  induction T with
  | zero => intro _; simpa using hD
  | succ T ih =>
    intro hsv
    have h1 := dstate_step hn (ih (fun j hj => hsv j (by omega))) (hsv T (by omega))
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases ha : R.Act L (t₀ + T)
    · rw [if_pos ha, Finset.card_insert_of_notMem (by simp)]
      simpa [ha, add_assoc] using h1
    · rw [if_neg ha]
      simpa [ha, add_assoc] using h1

/-- The number of probes of a reachable abstract state is bounded by the sum of the degrees, by
`k D` and by `k²`. -/
theorem F_bounds {A : DSt n} (hI : A.Inv R.G) (hcard : A.tr.card < k) :
    A.F ≤ ∑ u, R.G.degree u ∧ A.F ≤ k * D ∧ A.F ≤ k * k := by
  have h1 := DSt.F_le_deg hI
  have h2 := DSt.F_le_sq hI
  refine ⟨h1.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)), ?_, ?_⟩
  · calc A.F ≤ ∑ v ∈ A.tr, R.G.degree v := h1
      _ ≤ ∑ _v ∈ A.tr, D := Finset.sum_le_sum fun v _ => R.G.degree_le v
      _ = A.tr.card * D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * D := Nat.mul_le_mul_right _ hcard.le
  · exact h2.trans (Nat.mul_le_mul hcard.le hcard.le)

/-- **The potential is bounded.** -/
theorem dstate_bound {L : Fin k} {i t v : ℕ} (hD : R.DState L i t v) :
    v ≤ 5 * (∑ u, R.G.degree u) + 5 ∧ v ≤ 5 * (k * D) + 5 ∧ v ≤ 5 * (k * k) + 5 := by
  obtain ⟨hLm, hD⟩ := hD
  have hLs : ¬ R.IsSet t L := by unfold IsSet; rw [hLm]; decide
  have key : ∀ (A : DSt n) (T : Finset (Fin n)), A.Inv R.G → T = A.tr →
      (∀ v ∈ T, ∃ c, R.IsSet t c ∧ R.pos t c = v ∧ R.GeS L i (R.rc t c)) →
      A.F ≤ ∑ u, R.G.degree u ∧ A.F ≤ k * D ∧ A.F ≤ k * k := by
    intro A T hI hT hS1
    subst hT
    exact F_bounds hI (card_lt hLs (fun v hv => by
      obtain ⟨c, hc, hcv, -⟩ := hS1 v hv; exact ⟨c, hc, hcv⟩))
  rcases hD with ⟨rfl, -⟩ | ⟨A, hE, hv⟩ | ⟨A, h, rest, hP, hv⟩
  · omega
  · have := key A A.tr hE.1 rfl hE.2.1.s1
    have : (t % 4 + 3) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    omega
  · have := key A A.tr hP.1 rfl hP.2.2.2.1.s1
    omega

/-- **Every leader has a DFS state at its current level**, in every round. -/
theorem dstate_exists (hn : 2 ≤ n) (L : Fin k) :
    ∀ t, (R.rc t L).mode = .L → ∃ v, R.DState L (R.rc t L).lv t v := by
  intro t
  induction t with
  | zero =>
    intro hL
    refine ⟨0, hL, Or.inl ⟨rfl, ?_, ?_⟩⟩
    · intro c hc; unfold IsSet at hc; rw [R.hinit c] at hc; cases hc
    · intro c hc; unfold IsSet at hc; rw [R.hinit c] at hc; cases hc
  | succ t ih =>
    intro hL1
    have hL0 : (R.rc t L).mode = .L := (R.L_step hL1).1
    rcases Nat.lt_or_ge (R.rc t L).lv (R.rc (t + 1) L).lv with hlt | hge
    · exact ⟨0, hL1, Or.inr (Or.inl ⟨_, rise_start hn hL1 hlt, Nat.zero_le _⟩)⟩
    · have heq : (R.rc t L).lv = (R.rc (t + 1) L).lv := le_antisymm (lv_succ_ge t L) hge
      obtain ⟨v, hv⟩ := ih hL0
      rw [heq] at hv
      exact ⟨_, dstate_step hn hv ⟨hL0, hL1, heq, rfl⟩⟩

/-- **Paper Lemma 5**: over any window of rounds in which `L` stays a leader of level `i`, the
rounds in which another agent stands on `L`'s node number at most `5 min(Σ deg, kD, k²) + 5`. -/
theorem active_bound (hn : 2 ≤ n) {L : Fin k} {i t₀ T : ℕ}
    (hsv : ∀ j, j < T → R.Surv L i (t₀ + j)) :
    let c := ((Finset.range T).filter (fun j => R.Act L (t₀ + j))).card
    c ≤ 5 * (∑ u, R.G.degree u) + 5 ∧ c ≤ 5 * (k * D) + 5 ∧ c ≤ 5 * (k * k) + 5 := by
  intro c
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [c]
  · have h0 := hsv 0 hT
    simp only [add_zero] at h0
    obtain ⟨v, hv⟩ := dstate_exists hn L t₀ h0.1
    rw [h0.2.2.1] at hv
    have hw := dstate_bound (dstate_window hn hv T hsv)
    omega

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
