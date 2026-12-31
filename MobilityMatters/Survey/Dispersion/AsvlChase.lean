module

public import MobilityMatters.Survey.Dispersion.AsvlStage

@[expose] public section

/-!
# Asvl: the stage-1 chase (paper Lemma 6, corrected argument) — 12 Nov 2026

Phase `i`.  A **carrier** is a non-settled agent of level `≥ i`; a node is a **target** (`T1`) if
it holds a settled agent of level `≥ i + 1` (`Sv`) or a carrier.  A zombie of `R_γ` (`B2`) stands
on a node that is not a target.  This file proves the one-round facts (part 1):
* J2 (`pair_sv`): a strongest leader with another carrier on its node gives the node a settled
  agent of level `≥ i + 1` in the next round (it rises, or it is already above `i`);
* J1, split by slot: a strongest leader does not move at slots 2–3 (`amax_still`); at slot 0 it
  moves only forward, along the rotor it sets (`amax_fwd`); a leader that did not move leaves the
  rotor of its node equal to its port (`stay_last`), so it does not move in the next round
  outside slot 0 (`stay2`); at slot 1 the rotor of its node is unchanged unless it stays
  (`slot1_last`), and a move is back through its arrival port (`bounce_port`);
* a leaderless group with a carrier stays outside slot 2 (`noamax_keep`) and moves along the
  pointer at slot 2 (`noamax_slot2`); no strongest leader appears on a node at slots 2–3
  (`noA_23`).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv nb_back rv_rv)

namespace ARun

variable {n D k : ℕ} {R : ARun n D k}

variable (R) in
/-- A carrier: non-settled, level `≥ i`. -/
def Car (i r : ℕ) (b : Fin k) : Prop := ¬ R.IsSet r b ∧ i ≤ (R.rc r b).lv

variable (R) in
/-- A settled agent of level `≥ i + 1` on `u`. -/
def Sv (i r : ℕ) (u : Fin n) : Prop :=
  ∃ c, R.IsSet r c ∧ R.pos r c = u ∧ i + 1 ≤ (R.rc r c).lv

variable (R) in
/-- **Stage-1 target**. -/
def T1 (i r : ℕ) (u : Fin n) : Prop := R.Sv i r u ∨ ∃ b, R.pos r b = u ∧ R.Car i r b

theorem sv_step {i r : ℕ} {u : Fin n} (h : R.Sv i r u) : R.Sv i (r + 1) u := by
  obtain ⟨c, hc, hcp, hcl⟩ := h
  exact ⟨c, (R.set_step hc).1, (R.set_step hc).2.trans hcp, hcl.trans (lv_succ_ge (R := R) r c)⟩

theorem sv_mono {i r : ℕ} {u : Fin n} (h : R.Sv i r u) : ∀ r', r ≤ r' → R.Sv i r' u := by
  intro r' hr
  induction r', hr using Nat.le_induction with
  | base => exact h
  | succ r' _ ih => exact sv_step ih

theorem sig_slot (t : ℕ) (L : Fin k) : (R.sig t L).slot = t % 4 := by
  rw [show (R.sig t L).slot = (R.rc t L).slot by unfold sig eff; split <;> rfl, R.slot_eq]

theorem amaxX_mode {r : ℕ} {X : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X)) : (R.rc r X).mode = .L := by
  rw [← R.sig_mode]; exact (amaxL_spec hl).2.1

theorem amax_max {r : ℕ} {X : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X)) :
    ∀ y, R.pos r y = R.pos r X → StrLe (R.sig r y) (R.sig r X) := by
  obtain ⟨M, -, hMe, -, hmax⟩ := R.amax_agent hl
  have : M = X := R.hlab (congrArg Prod.fst hMe).symm
  subst this; exact hmax

theorem amax_port {r : ℕ} {X : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X)) :
    R.pos (r + 1) X = mvA R.G (R.pos r X)
        (moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X))) ∧
    portOf (R.rc (r + 1) X) =
      ((moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X))).map
        (rv R.G (R.pos r X))).getD (portOf (R.rc r X)) := by
  obtain ⟨-, -, -, f4, f5, f6⟩ := R.amax_facts hl
  refine ⟨f6, ?_⟩
  rcases hmv : moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X)) with _ | p
  · rw [hmv] at f5; rw [portOf_of_port f5 f4]; exact portOf_eff _
  · rw [hmv] at f5; rw [portOf_of_pin f5]; rfl

/-- **J2**: a strongest leader with another carrier on its node: next round the node holds a
settled agent of level `≥ i + 1`. -/
theorem pair_sv (hn : 2 ≤ n) {i r : ℕ} {X b : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X)) (hb : b ≠ X)
    (hbp : R.pos r b = R.pos r X) (hbc : R.Car i r b) : R.Sv i (r + 1) (R.pos r X) := by
  have hXm := amaxX_mode hl
  obtain ⟨f1, f2, -⟩ := R.amax_facts hl
  have hbX := lv_le_of_strLe (amax_max hl b hbp)
  rw [R.sig_lv, R.sig_lv] at hbX
  have hN : i + 1 ≤ newLv (R.lab X, R.sig r X) (R.nodeE r (R.pos r X)) := by
    have hge := le_newLv (R.lab X, R.sig r X) (R.nodeE r (R.pos r X))
    dsimp only at hge; rw [R.sig_lv] at hge
    by_cases he : (R.rc r b).lv = (R.rc r X).lv
    · have : newLv (R.lab X, R.sig r X) (R.nodeE r (R.pos r X)) = (R.rc r X).lv + 1 := by
        unfold newLv
        rw [if_pos ⟨(R.lab b, R.sig r b), R.mem_nodeE_sig.mpr ⟨b, hbp, rfl⟩,
          fun e => hb (R.hlab e), by rw [R.sig_mode]; exact hbc.1,
          by show (R.sig r b).lv = (R.sig r X).lv; rw [R.sig_lv, R.sig_lv, he]⟩]
        dsimp only; rw [R.sig_lv]
      have := hbc.2; omega
    · have := hbc.2; omega
  by_cases hset : ∃ c, R.IsSet r c ∧ R.pos r c = R.pos r X
  · obtain ⟨c, hc, hcp⟩ := hset
    have hcX : c ≠ X := fun e => by subst e; unfold IsSet at hc; rw [hXm] at hc; cases hc
    obtain ⟨e1, -⟩ := R.set_next hc (by rw [hcp]; exact hl) (by
      rw [hcp]; exact R.card_nodeE hcX hcp rfl)
    refine ⟨c, (R.set_step hc).1, (R.set_step hc).2.trans hcp, ?_⟩
    rw [e1, hcp]; exact hN
  · push_neg at hset
    obtain ⟨c, -, hc1, hce, -, hcp1⟩ := settle_exists hn
      (⟨hXm, f1, rfl⟩ : R.SurvW X (R.rc (r + 1) X).lv r) hset ⟨b, hb, hbp⟩
    refine ⟨c, hc1, hcp1, ?_⟩
    rw [hce.1, ← R.sig_lv, f2]; exact hN

/-- On a node with a strongest leader and a matching minion, the minion's rotor is the leader's
port, except at slot 1 (from the DFS states). -/
theorem amax_minion_last (hn : 2 ≤ n) {r : ℕ} {X c : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X)) (hc : R.IsSet r c)
    (hcp : R.pos r c = R.pos r X)
    (hm : (R.rc r c).lv = newLv (R.lab X, R.sig r X) (R.nodeE r (R.pos r X)) ∧
      (R.rc r c).leader = R.lab X) :
    (R.rc r c).last = portOf (R.rc r X) ∨ r % 4 = 1 := by
  have hXm := amaxX_mode hl
  obtain ⟨f1, f2, -⟩ := R.amax_facts hl
  have hcX := lv_le_of_strLe (amax_max hl c hcp)
  rw [R.sig_settled hc, R.sig_lv] at hcX
  have hge := le_newLv (R.lab X, R.sig r X) (R.nodeE r (R.pos r X))
  dsimp only at hge; rw [R.sig_lv] at hge
  have hlv1 : (R.rc (r + 1) X).lv = (R.rc r X).lv := by
    rw [← R.sig_lv, f2]; have := hm.1; omega
  obtain ⟨v, -, hD⟩ := dstate_exists hn X r hXm
  have hs : R.Surv X (R.rc r X).lv r := ⟨hXm, f1, rfl, hlv1⟩
  rcases hD with ⟨-, hZ⟩ | ⟨A, hE, -⟩ | ⟨A, h, rest, hP, -⟩
  · exact absurd hcp (hZ.2 c hc)
  · left
    obtain ⟨c', hc', hc'p, -, hc'l⟩ := ex_minion hn hE hs
    have : c = c' := R.uniq r c c' hc hc' (hcp.trans hc'p.symm)
    subst this; exact hc'l
  · right
    rcases hP.2.2.2.2.2.2 with h1 | h1
    · exact h1
    · exact absurd hcp (h1 c hc)

/-- **A strongest leader does not move at slots 2 and 3.** -/
theorem amax_still (hn : 2 ≤ n) {r : ℕ} {X : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X))
    (h23 : r % 4 = 2 ∨ r % 4 = 3) :
    moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X)) = none := by
  have hXm := amaxX_mode hl
  by_cases hset : ∃ c, R.IsSet r c ∧ R.pos r c = R.pos r X
  · obtain ⟨c, hc, hcp⟩ := hset
    have hcX : c ≠ X := fun e => by subst e; unfold IsSet at hc; rw [hXm] at hc; cases hc
    have hso : settledOf (R.nodeE r (R.pos r X)) = some (R.rc r c) := by
      rw [← hcp]; exact R.settledOf_node hc
    rw [moveOf_amax_S hl hso (R.card_nodeE hcX hcp rfl)]
    by_cases hm : (R.rc r c).lv = newLv (R.lab X, R.sig r X) (R.nodeE r (R.pos r X)) ∧
        (R.rc r c).leader = (R.lab X, R.sig r X).2.leader
    · rcases amax_minion_last hn hl hc hcp ⟨hm.1, hm.2.trans (R.sig_leader_L hXm)⟩ with h | h
      · exact groupMove_wait hm ((portOf_eff (R.lab X, R.rc r X)).trans h.symm)
          (by rw [sig_slot]; omega)
      · omega
    · exact groupMove_not_minion hm
  · push_neg at hset
    exact moveOf_amax_noS hl (R.settledOf_node_none (fun a ha hs => hset a hs ha))

/-- **At slot 0 a strongest leader moves only forward**, to the node its minion's new rotor
names. -/
theorem amax_fwd (hn : 2 ≤ n) {r : ℕ} {X : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X)) (h0 : r % 4 = 0)
    (hmv : moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X)) ≠ none) :
    ∃ q, q < R.G.degree (R.pos r X) ∧
      moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X)) = some q ∧
      R.ptr (r + 1) (R.pos r X) = nb R.G (R.pos r X) q := by
  have hXm := amaxX_mode hl
  by_cases hset : ∃ c, R.IsSet r c ∧ R.pos r c = R.pos r X
  · obtain ⟨c, hc, hcp⟩ := hset
    have hcX : c ≠ X := fun e => by subst e; unfold IsSet at hc; rw [hXm] at hc; cases hc
    have hcard := R.card_nodeE hcX hcp rfl
    have hso : settledOf (R.nodeE r (R.pos r X)) = some (R.rc r c) := by
      rw [← hcp]; exact R.settledOf_node hc
    rw [moveOf_amax_S hl hso hcard] at hmv
    by_cases hm : (R.rc r c).lv = newLv (R.lab X, R.sig r X) (R.nodeE r (R.pos r X)) ∧
        (R.rc r c).leader = (R.lab X, R.sig r X).2.leader
    · have hlast : (R.rc r c).last = portOf (R.rc r X) := by
        rcases amax_minion_last hn hl hc hcp ⟨hm.1, hm.2.trans (R.sig_leader_L hXm)⟩ with h | h
        · exact h
        · omega
      have hpo : portOf (R.sig r X) = portOf (R.rc r X) := portOf_eff _
      have hslot : (R.sig r X).slot % 4 = 0 := by rw [sig_slot]; omega
      have hgm := groupMove_fwd (deg := R.G.degree (R.pos r X)) hm (hpo.trans hlast.symm) hslot
      have hmv' : moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X)) =
          some ((portOf (R.sig r X) + 1) % R.G.degree (R.pos r X)) := by
        rw [moveOf_amax_S hl hso hcard, hgm]
      -- the minion's rotor
      have hcS' : (eff (R.lab c, R.rc r c)).2.mode = .S := by rw [eff_mode]; exact hc
      have he := eff_settled (x := (R.lab c, R.rc r c)) hc
      have hlc : amaxL (eff (R.lab c, R.rc r c) ::ₘ (obsA R.lab (R.pos r) (R.rc r) c).map eff) =
          some (R.lab X, R.sig r X) := by rw [R.allE_node, hcp]; exact hl
      have hcc : 2 ≤ Multiset.card (eff (R.lab c, R.rc r c) ::ₘ
          (obsA R.lab (R.pos r) (R.rc r) c).map eff) := by rw [R.allE_node, hcp]; exact hcard
      have hm' : (eff (R.lab c, R.rc r c)).2.lv = newLv (R.lab X, R.sig r X)
          (eff (R.lab c, R.rc r c) ::ₘ (obsA R.lab (R.pos r) (R.rc r) c).map eff) ∧
          (eff (R.lab c, R.rc r c)).2.leader = (R.lab X, R.sig r X).2.leader := by
        rw [R.allE_node, he, hcp]; exact hm
      obtain ⟨-, -, c3⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos r c))
        (arr := rv R.G (R.pos r c)) hcS' hlc hcc hm'
      rw [← R.rc_succ, he] at c3
      dsimp only at c3
      rw [if_pos ⟨hpo.trans hlast.symm, hslot⟩, hcp] at c3
      have h1 := R.set_step hc
      have hp1 : R.pos (r + 1) c = R.pos r X := h1.2.trans hcp
      have hptr := ptr_eq (R := R) h1.1
      rw [hp1, c3] at hptr
      exact ⟨_, Nat.mod_lt _ (R.deg_pos hn _), hmv', hptr⟩
    · exact absurd (groupMove_not_minion hm) hmv
  · push_neg at hset
    exact absurd (moveOf_amax_noS hl (R.settledOf_node_none (fun a ha hs => hset a hs ha))) hmv

/-- **A leader that did not move** leaves the rotor of its node equal to its port. -/
theorem stay_last {r : ℕ} {X : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X))
    (hno : moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X)) = none) {c : Fin k}
    (hc1 : R.IsSet (r + 1) c) (hcp : R.pos (r + 1) c = R.pos r X) :
    (R.rc (r + 1) c).last = portOf (R.rc (r + 1) X) := by
  have hXm := amaxX_mode hl
  have hpo1 : portOf (R.rc (r + 1) X) = portOf (R.rc r X) := by
    have := (amax_port hl).2; rw [hno] at this; exact this
  rw [hpo1]
  have hc0p : R.pos r c = R.pos r X := by rw [← R.set_pos hc1, hcp]
  by_cases hc : R.IsSet r c
  · have hcX : c ≠ X := fun e => by subst e; unfold IsSet at hc; rw [hXm] at hc; cases hc
    have hcard := R.card_nodeE hcX hc0p rfl
    have hso : settledOf (R.nodeE r (R.pos r X)) = some (R.rc r c) := by
      rw [← hc0p]; exact R.settledOf_node hc
    have hcS' : (eff (R.lab c, R.rc r c)).2.mode = .S := by rw [eff_mode]; exact hc
    have he := eff_settled (x := (R.lab c, R.rc r c)) hc
    have hlc : amaxL (eff (R.lab c, R.rc r c) ::ₘ (obsA R.lab (R.pos r) (R.rc r) c).map eff) =
        some (R.lab X, R.sig r X) := by rw [R.allE_node, hc0p]; exact hl
    have hcc : 2 ≤ Multiset.card (eff (R.lab c, R.rc r c) ::ₘ
        (obsA R.lab (R.pos r) (R.rc r) c).map eff) := by rw [R.allE_node, hc0p]; exact hcard
    have hmv := hno
    rw [moveOf_amax_S hl hso hcard] at hmv
    by_cases hm : (eff (R.lab c, R.rc r c)).2.lv = newLv (R.lab X, R.sig r X)
        (eff (R.lab c, R.rc r c) ::ₘ (obsA R.lab (R.pos r) (R.rc r) c).map eff) ∧
        (eff (R.lab c, R.rc r c)).2.leader = (R.lab X, R.sig r X).2.leader
    · have hm2 : (R.rc r c).lv = newLv (R.lab X, R.sig r X) (R.nodeE r (R.pos r X)) ∧
          (R.rc r c).leader = (R.lab X, R.sig r X).2.leader := by
        rw [R.allE_node, he, hc0p] at hm; exact hm
      obtain ⟨-, -, c3⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos r c))
        (arr := rv R.G (R.pos r c)) hcS' hlc hcc hm
      rw [← R.rc_succ, he] at c3
      dsimp only at c3
      have hpl : portOf (R.sig r X) = (R.rc r c).last := by
        by_contra hne
        unfold groupMove at hmv
        rw [if_neg (not_not.mpr hm2), if_pos hne] at hmv; cases hmv
      have hsl : ¬ (R.sig r X).slot % 4 = 0 := by
        intro h0; rw [groupMove_fwd hm2 hpl h0] at hmv; cases hmv
      rw [c3, if_neg (fun h => hsl h.2), ← hpl]; exact portOf_eff _
    · obtain ⟨-, -, c3⟩ := ruleCore_settled_capture (deg := R.G.degree (R.pos r c))
        (arr := rv R.G (R.pos r c)) hcS' hlc hcc hm
      rw [← R.rc_succ] at c3
      rw [c3]; exact portOf_eff _
  · have hS' : (eff (R.lab c, R.rc r c)).2.mode ≠ .S := by rw [eff_mode]; exact hc
    have hm1 : (ruleCore (R.G.degree (R.pos r c)) (rv R.G (R.pos r c)) (eff (R.lab c, R.rc r c))
        ((obsA R.lab (R.pos r) (R.rc r) c).map eff)).1.mode = .S := by
      rw [← R.rc_succ]; exact hc1
    obtain ⟨l, hl', -, -, -, -, c3⟩ := ruleCore_other_S hS' hm1
    rw [← R.rc_succ] at c3
    rw [R.allE_node, hc0p, hl] at hl'
    cases hl'
    rw [c3]; exact portOf_eff _

/-- **A leader that stayed does not move in the next round outside slot 0.** -/
theorem stay2 {r : ℕ} {X : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X))
    (hno : moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X)) = none)
    (hl1 : amaxL (R.nodeE (r + 1) (R.pos (r + 1) X)) = some (R.lab X, R.sig (r + 1) X))
    (h0 : (r + 1) % 4 ≠ 0) :
    moveOf (R.G.degree (R.pos (r + 1) X)) (R.nodeE (r + 1) (R.pos (r + 1) X)) = none := by
  have hX1 := amaxX_mode hl1
  have hst : R.pos (r + 1) X = R.pos r X := by
    have := (amax_port hl).1; rw [hno] at this; exact this
  by_cases hset : ∃ c, R.IsSet (r + 1) c ∧ R.pos (r + 1) c = R.pos (r + 1) X
  · obtain ⟨c, hc, hcp⟩ := hset
    have hcX : c ≠ X := fun e => by subst e; unfold IsSet at hc; rw [hX1] at hc; cases hc
    have hso : settledOf (R.nodeE (r + 1) (R.pos (r + 1) X)) = some (R.rc (r + 1) c) := by
      rw [← hcp]; exact R.settledOf_node hc
    rw [moveOf_amax_S hl1 hso (R.card_nodeE hcX hcp rfl)]
    by_cases hm : (R.rc (r + 1) c).lv =
        newLv (R.lab X, R.sig (r + 1) X) (R.nodeE (r + 1) (R.pos (r + 1) X)) ∧
        (R.rc (r + 1) c).leader = (R.lab X, R.sig (r + 1) X).2.leader
    · have hlast := stay_last hl hno hc (hcp.trans hst)
      exact groupMove_wait hm ((portOf_eff (R.lab X, R.rc (r + 1) X)).trans hlast.symm)
        (by rw [sig_slot]; omega)
    · exact groupMove_not_minion hm
  · push_neg at hset
    exact moveOf_amax_noS hl1 (R.settledOf_node_none (fun a ha hs => hset a hs ha))

/-- **At slot 1** the rotor of a strongest leader's node is unchanged unless the leader stays. -/
theorem slot1_last {r : ℕ} {X : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X)) (h1 : r % 4 = 1)
    {c : Fin k} (hc : R.IsSet r c) (hcp : R.pos r c = R.pos r X) :
    (R.rc (r + 1) c).last = (R.rc r c).last ∨
      moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X)) = none := by
  have hXm := amaxX_mode hl
  have hcX : c ≠ X := fun e => by subst e; unfold IsSet at hc; rw [hXm] at hc; cases hc
  have hcard := R.card_nodeE hcX hcp rfl
  have hso : settledOf (R.nodeE r (R.pos r X)) = some (R.rc r c) := by
    rw [← hcp]; exact R.settledOf_node hc
  have hcS' : (eff (R.lab c, R.rc r c)).2.mode = .S := by rw [eff_mode]; exact hc
  have he := eff_settled (x := (R.lab c, R.rc r c)) hc
  have hlc : amaxL (eff (R.lab c, R.rc r c) ::ₘ (obsA R.lab (R.pos r) (R.rc r) c).map eff) =
      some (R.lab X, R.sig r X) := by rw [R.allE_node, hcp]; exact hl
  have hcc : 2 ≤ Multiset.card (eff (R.lab c, R.rc r c) ::ₘ
      (obsA R.lab (R.pos r) (R.rc r) c).map eff) := by rw [R.allE_node, hcp]; exact hcard
  by_cases hm : (eff (R.lab c, R.rc r c)).2.lv = newLv (R.lab X, R.sig r X)
      (eff (R.lab c, R.rc r c) ::ₘ (obsA R.lab (R.pos r) (R.rc r) c).map eff) ∧
      (eff (R.lab c, R.rc r c)).2.leader = (R.lab X, R.sig r X).2.leader
  · left
    obtain ⟨-, -, c3⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos r c))
      (arr := rv R.G (R.pos r c)) hcS' hlc hcc hm
    rw [← R.rc_succ, he] at c3
    dsimp only at c3
    rw [c3, if_neg (fun h => by have := h.2; rw [sig_slot] at this; omega)]
  · right
    rw [moveOf_amax_S hl hso hcard]
    apply groupMove_not_minion
    rw [R.allE_node, he, hcp] at hm; exact hm

/-- **At slot 1 a strongest leader moves only back through its arrival port.** -/
theorem bounce_port {r : ℕ} {X : Fin k}
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X)) (h1 : r % 4 = 1) {p : ℕ}
    (hmv : moveOf (R.G.degree (R.pos r X)) (R.nodeE r (R.pos r X)) = some p) :
    p = portOf (R.rc r X) := by
  have hXm := amaxX_mode hl
  by_cases hset : ∃ c, R.IsSet r c ∧ R.pos r c = R.pos r X
  · obtain ⟨c, hc, hcp⟩ := hset
    have hcX : c ≠ X := fun e => by subst e; unfold IsSet at hc; rw [hXm] at hc; cases hc
    have hso : settledOf (R.nodeE r (R.pos r X)) = some (R.rc r c) := by
      rw [← hcp]; exact R.settledOf_node hc
    rw [moveOf_amax_S hl hso (R.card_nodeE hcX hcp rfl)] at hmv
    unfold groupMove at hmv
    dsimp only at hmv
    split_ifs at hmv with ha hb hc'
    · cases hmv; exact portOf_eff _
    · exfalso; rw [sig_slot] at hc'; omega
  · push_neg at hset
    rw [moveOf_amax_noS hl (R.settledOf_node_none (fun a ha hs => hset a hs ha))] at hmv
    cases hmv

/-- A carrier in a leaderless group stays a carrier and does not become a leader. -/
theorem car_next_noA (hn : 2 ≤ n) {i r : ℕ} {b : Fin k} (hbc : R.Car i r b)
    (hno : amaxL (R.nodeE r (R.pos r b)) = none) :
    R.Car i (r + 1) b ∧ (R.rc (r + 1) b).mode ≠ .L := by
  refine ⟨⟨fun h1 => ?_, hbc.2.trans (lv_succ_ge (R := R) r b)⟩, fun hL => ?_⟩
  · obtain ⟨l, hl, -⟩ := R.settles hbc.1 h1
    rw [R.allE_eq, hno] at hl; cases hl
  · have := R.L_amax (R.core_all hn r).c2 hL
    rw [hno] at this; cases this

/-- **A leaderless group with a carrier stays outside slot 2** (or its node already holds a
settled agent of level `≥ i + 1`). -/
theorem noamax_keep (hn : 2 ≤ n) {i r : ℕ} {b : Fin k} (hbc : R.Car i r b)
    (hno : amaxL (R.nodeE r (R.pos r b)) = none) (h2 : r % 4 ≠ 2) :
    R.Sv i (r + 1) (R.pos r b) ∨
      (R.pos (r + 1) b = R.pos r b ∧ R.Car i (r + 1) b ∧ (R.rc (r + 1) b).mode ≠ .L) := by
  obtain ⟨s, hs, hsp⟩ := set_of_noA hn hbc.1 hno
  by_cases hsl : i + 1 ≤ (R.rc r s).lv
  · left; exact sv_step ⟨s, hs, hsp, hsl⟩
  · right
    refine ⟨?_, car_next_noA hn hbc hno⟩
    have hso : settledOf (R.nodeE r (R.pos r b)) = some (R.rc r s) := by
      rw [← hsp]; exact R.settledOf_node hs
    have hzm : zombieMove (R.rc r s) (R.nodeE r (R.pos r b)) = none := by
      unfold zombieMove
      rw [if_neg, if_neg]
      · rintro ⟨-, h⟩; rw [R.slot_eq] at h; exact h2 (by omega)
      · rintro ⟨h, -⟩
        have := h (R.lab b, R.sig r b) (R.mem_nodeE_sig.mpr ⟨b, rfl, rfl⟩)
          (by rw [R.sig_mode]; exact hbc.1)
        rw [R.sig_lv] at this
        have := hbc.2; omega
    have hmv : moveOf (R.G.degree (R.pos r b)) (R.nodeE r (R.pos r b)) = none := by
      unfold moveOf; rw [hno, hso]; simp only; split_ifs <;> simp [hzm]
    rw [(R.hstep r b).1, R.move_eq hbc.1, hmv]; rfl

/-- **At slot 2 a leaderless group with a carrier moves along the pointer.** -/
theorem noamax_slot2 (hn : 2 ≤ n) {i r : ℕ} {b : Fin k} (hbc : R.Car i r b)
    (hno : amaxL (R.nodeE r (R.pos r b)) = none) (h2 : r % 4 = 2) :
    R.pos (r + 1) b = R.ptr r (R.pos r b) ∧ R.Car i (r + 1) b ∧ (R.rc (r + 1) b).mode ≠ .L :=
  ⟨(noamax_move hn hbc.1 hno).2 h2, car_next_noA hn hbc hno⟩

/-- **No strongest leader appears on a node at slots 2–3.** -/
theorem noA_23 (hn : 2 ≤ n) {r : ℕ} {u : Fin n} (hno : amaxL (R.nodeE r u) = none)
    (h23 : r % 4 = 2 ∨ r % 4 = 3) : amaxL (R.nodeE (r + 1) u) = none := by
  cases h : amaxL (R.nodeE (r + 1) u) with
  | none => rfl
  | some l =>
    exfalso
    obtain ⟨b, hbp, rfl, hbm, -⟩ := R.amax_agent h
    have hl0 := R.L_amax (R.core_all hn r).c2 (show (R.rc (r + 1) b).mode = .L from hbm)
    have hst := (amax_port hl0).1
    rw [amax_still hn hl0 h23] at hst
    have : R.pos r b = u := by rw [← hbp]; exact hst.symm
    rw [this, hno] at hl0; cases hl0

/-! ## Part 2: walks, the cycle, the chase -/

theorem setN_step {r : ℕ} {u : Fin n} (h : R.SetN r u) : R.SetN (r + 1) u := by
  obtain ⟨c, hc, hcp⟩ := h
  exact ⟨c, (R.set_step hc).1, (R.set_step hc).2.trans hcp⟩

theorem ptr_of_last {r : ℕ} {c : Fin k} (hc : R.IsSet r c)
    (hl : (R.rc (r + 1) c).last = (R.rc r c).last) :
    R.ptr (r + 1) (R.pos r c) = R.ptr r (R.pos r c) := by
  have h1 := R.set_step hc
  have := ptr_eq (R := R) h1.1
  rw [h1.2, hl] at this
  rw [this, ptr_eq hc]

/-- A strongest leader that is not alone is a carrier, now and in the next round. -/
theorem amax_car {i r : ℕ} {X : Fin k} (hG : R.Good i r)
    (hl : amaxL (R.nodeE r (R.pos r X)) = some (R.lab X, R.sig r X)) (hA : ¬ R.Alone r X) :
    R.Car i r X ∧ R.Car i (r + 1) X ∧ (R.rc (r + 1) X).mode = .L := by
  have hXm := amaxX_mode hl
  have hlv := lv_ge_of_amax hG hl hA
  have f1 := (R.amax_facts hl).1
  exact ⟨⟨by unfold IsSet; rw [hXm]; decide, hlv⟩,
    ⟨by unfold IsSet; rw [f1]; decide, hlv.trans (lv_succ_ge (R := R) r X)⟩, f1⟩

theorem not_alone_of {r : ℕ} {X c : Fin k} (hcX : c ≠ X) (hcp : R.pos r c = R.pos r X) :
    ¬ R.Alone r X := fun hA => hcX (hA c hcp)

/-- **One round of a carrier that is not a leader**, outside slot 2. -/
theorem car_step (hn : 2 ≤ n) {i r : ℕ} {b : Fin k} (hbc : R.Car i r b)
    (hbL : (R.rc r b).mode ≠ .L) (h2 : r % 4 ≠ 2) :
    R.Sv i (r + 1) (R.pos r b) ∨
      (R.pos (r + 1) b = R.pos r b ∧ R.Car i (r + 1) b ∧ (R.rc (r + 1) b).mode ≠ .L) := by
  rcases hA : amaxL (R.nodeE r (R.pos r b)) with _ | l
  · exact noamax_keep hn hbc hA h2
  · obtain ⟨K, hKp, rfl, hKm, -⟩ := R.amax_agent hA
    have hl : amaxL (R.nodeE r (R.pos r K)) = some (R.lab K, R.sig r K) := by rw [hKp]; exact hA
    have hbK : b ≠ K := fun e => by subst e; exact hbL hKm
    left
    have := pair_sv hn hl hbK (hKp.symm ▸ rfl) hbc
    rwa [hKp] at this

theorem follow1 (hn : 2 ≤ n) {i r : ℕ} {b : Fin k} (hbc : R.Car i r b)
    (hbL : (R.rc r b).mode ≠ .L) (h1 : r % 4 = 1) : R.T1 i (r + 1) (R.pos r b) := by
  rcases car_step hn hbc hbL (by omega) with h | ⟨hp, hc, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, hp, hc⟩

theorem follow0 (hn : 2 ≤ n) {i r : ℕ} {b : Fin k} (hbc : R.Car i r b)
    (hbL : (R.rc r b).mode ≠ .L) (h0 : r % 4 = 0) : R.T1 i (r + 2) (R.pos r b) := by
  rcases car_step hn hbc hbL (by omega) with h | ⟨hp, hc, hL⟩
  · exact Or.inl (sv_step h)
  · have := follow1 hn hc hL (by omega)
    rwa [hp] at this

theorem follow3 (hn : 2 ≤ n) {i r : ℕ} {b : Fin k} (hbc : R.Car i r b)
    (hbL : (R.rc r b).mode ≠ .L) (h3 : r % 4 = 3) : R.T1 i (r + 3) (R.pos r b) := by
  rcases car_step hn hbc hbL (by omega) with h | ⟨hp, hc, hL⟩
  · exact Or.inl (sv_mono h _ (by omega))
  · have := follow0 hn hc hL (by omega)
    rwa [hp, show r + 1 + 2 = r + 3 by omega] at this

/-- **The pointer of a route node without a strongest leader** at a slot-2 round is the same
four rounds later, unless the node is then a target. -/
theorem lk (hn : 2 ≤ n) {i s : ℕ} (hG : R.Good i (s + 3)) (h2 : s % 4 = 2) {v : Fin n}
    (hv : R.SetN s v) (hno : amaxL (R.nodeE s v) = none) :
    R.T1 i (s + 4) v ∨ R.ptr (s + 4) v = R.ptr s v := by
  have hno1 : amaxL (R.nodeE (s + 1) v) = none := noA_23 hn hno (Or.inl h2)
  have hno2 : amaxL (R.nodeE (s + 2) v) = none := noA_23 hn hno1 (Or.inr (by omega))
  have hv1 : R.SetN (s + 1) v := setN_step hv
  have hv2 : R.SetN (s + 2) v := setN_step hv1
  have hv3 : R.SetN (s + 3) v := setN_step hv2
  have p1 : R.ptr (s + 1) v = R.ptr s v := ptr_keep hv hno
  have p2 : R.ptr (s + 2) v = R.ptr (s + 1) v := ptr_keep hv1 hno1
  have p3 : R.ptr (s + 3) v = R.ptr (s + 2) v := ptr_keep hv2 hno2
  rcases hA : amaxL (R.nodeE (s + 3) v) with _ | l
  · right; rw [show s + 4 = s + 3 + 1 by omega, ptr_keep hv3 hA, p3, p2, p1]
  · obtain ⟨X, hXp, rfl, -, -⟩ := R.amax_agent hA
    have hl : amaxL (R.nodeE (s + 3) (R.pos (s + 3) X)) = some (R.lab X, R.sig (s + 3) X) := by
      rw [hXp]; exact hA
    obtain ⟨c, hc, hcp⟩ := hv3
    have hcX : c ≠ X := fun e => by
      subst e; unfold IsSet at hc; rw [amaxX_mode hl] at hc; cases hc
    rcases slot1_last hl (by omega) hc (hcp.trans hXp.symm) with h | h
    · right
      have := ptr_of_last hc h
      rw [hcp] at this
      rw [show s + 4 = s + 3 + 1 by omega, this, p3, p2, p1]
    · left; right
      obtain ⟨-, hc1, -⟩ := amax_car hG hl (not_alone_of hcX (hcp.trans hXp.symm))
      have hst := (amax_port hl).1
      rw [h] at hst
      change R.pos (s + 3 + 1) X = R.pos (s + 3) X at hst
      exact ⟨X, by rw [show s + 4 = s + 3 + 1 by omega, hst, hXp], hc1⟩

/-- **The first target advances by at most one route step per cycle** (from a slot-2 round). -/
theorem en (hn : 2 ≤ n) {i s : ℕ} (hG : ∀ r, s ≤ r → R.Good i r) (h2 : s % 4 = 2) {v : Fin n}
    (hT : R.T1 i s v) : R.T1 i (s + 4) v ∨ R.T1 i (s + 4) (R.ptr (s + 4) v) := by
  have svL : ∀ {r u}, R.Sv i r u → r ≤ s + 4 → R.T1 i (s + 4) u :=
    fun h hr => Or.inl (sv_mono h _ hr)
  rcases hT with hS | ⟨b, rfl, hbc⟩
  · left; exact svL hS (by omega)
  rcases hA : amaxL (R.nodeE s (R.pos s b)) with _ | l
  · -- a leaderless group: it moves one step at slot 2 and its target stays there
    obtain ⟨hy, hbc1, hbL1⟩ := noamax_slot2 hn hbc hA h2
    have hT4 : R.T1 i (s + 4) (R.ptr s (R.pos s b)) := by
      have := follow3 hn hbc1 hbL1 (by omega)
      rwa [hy, show s + 1 + 3 = s + 4 by omega] at this
    rcases lk hn (hG (s + 3) (by omega)) h2 (set_of_noA hn hbc.1 hA) hA with h | h
    · left; exact h
    · right; rw [h]; exact hT4
  · obtain ⟨X, hXp, rfl, -, -⟩ := R.amax_agent hA
    have hl : amaxL (R.nodeE s (R.pos s X)) = some (R.lab X, R.sig s X) := by rw [hXp]; exact hA
    by_cases hoth : ∃ b', b' ≠ X ∧ R.pos s b' = R.pos s X ∧ R.Car i s b'
    · obtain ⟨b', hb'X, hb'p, hb'c⟩ := hoth
      left; rw [← hXp]; exact svL (pair_sv hn hl hb'X hb'p hb'c) (by omega)
    push_neg at hoth
    have hbX : b = X := by by_contra h; exact hoth b h hXp.symm hbc
    subst hbX
    set u := R.pos s b with hu
    -- round `s` (slot 2): stays
    have hst0 := (amax_port hl).1
    rw [amax_still hn hl (Or.inl h2)] at hst0
    change R.pos (s + 1) b = u at hst0
    have hc1 : R.Car i (s + 1) b :=
      ⟨by unfold IsSet; rw [(R.amax_facts hl).1]; decide, hbc.2.trans (lv_succ_ge (R := R) s b)⟩
    -- round `s + 1` (slot 3)
    rcases hA1 : amaxL (R.nodeE (s + 1) u) with _ | l1
    · rw [← hst0] at hA1
      rcases noamax_keep hn hc1 hA1 (by omega) with h | ⟨hp, hc2, hL2⟩
      · left; rw [← hst0]; exact svL h (by omega)
      · left
        have := follow0 hn hc2 hL2 (by omega)
        rwa [hp, hst0, show s + 1 + 1 + 2 = s + 4 by omega] at this
    obtain ⟨K, hKp, rfl, -, -⟩ := R.amax_agent hA1
    have hlK : amaxL (R.nodeE (s + 1) (R.pos (s + 1) K)) = some (R.lab K, R.sig (s + 1) K) := by
      rw [hKp]; exact hA1
    by_cases hKb : K = b
    swap
    · left
      have := pair_sv hn hlK (Ne.symm hKb) (by rw [hst0, hKp]) hc1
      rw [hKp] at this; exact svL this (by omega)
    subst hKb
    by_cases hoth1 : ∃ b', b' ≠ K ∧ R.pos (s + 1) b' = R.pos (s + 1) K ∧ R.Car i (s + 1) b'
    · obtain ⟨b', hb'X, hb'p, hb'c⟩ := hoth1
      left; have := pair_sv hn hlK hb'X hb'p hb'c; rw [hKp] at this; exact svL this (by omega)
    have hst1 := (amax_port hlK).1
    rw [amax_still hn hlK (Or.inr (by omega))] at hst1
    change R.pos (s + 2) K = R.pos (s + 1) K at hst1
    rw [hKp] at hst1
    have hc2 : R.Car i (s + 2) K :=
      ⟨by unfold IsSet; rw [(R.amax_facts hlK).1]; decide, hc1.2.trans (lv_succ_ge (R := R) _ K)⟩
    -- round `s + 2` (slot 0)
    rcases hA2 : amaxL (R.nodeE (s + 2) u) with _ | l2
    · rw [← hst1] at hA2
      rcases noamax_keep hn hc2 hA2 (by omega) with h | ⟨hp, hc3, hL3⟩
      · left; rw [← hst1]; exact svL h (by omega)
      · left
        have := follow1 hn hc3 hL3 (by omega)
        rwa [hp, hst1] at this
    obtain ⟨K2, hK2p, rfl, -, -⟩ := R.amax_agent hA2
    have hlK2 : amaxL (R.nodeE (s + 2) (R.pos (s + 2) K2)) =
        some (R.lab K2, R.sig (s + 2) K2) := by rw [hK2p]; exact hA2
    by_cases hK2b : K2 = K
    swap
    · left
      have := pair_sv hn hlK2 (Ne.symm hK2b) (by rw [hst1, hK2p]) hc2
      rw [hK2p] at this; exact svL this (by omega)
    subst hK2b
    by_cases hoth2 : ∃ b', b' ≠ K2 ∧ R.pos (s + 2) b' = R.pos (s + 2) K2 ∧ R.Car i (s + 2) b'
    · obtain ⟨b', hb'X, hb'p, hb'c⟩ := hoth2
      left; have := pair_sv hn hlK2 hb'X hb'p hb'c; rw [hK2p] at this
      exact svL this (by omega)
    have hc3 : R.Car i (s + 3) K2 :=
      ⟨by unfold IsSet; rw [(R.amax_facts hlK2).1]; decide, hc2.2.trans (lv_succ_ge (R := R) _ K2)⟩
    by_cases hmv : moveOf (R.G.degree (R.pos (s + 2) K2)) (R.nodeE (s + 2) (R.pos (s + 2) K2)) = none
    · -- it stays at slot 0, so it stays at slot 1 too (or the node becomes a target)
      have hst2 := (amax_port hlK2).1
      rw [hmv] at hst2
      change R.pos (s + 3) K2 = R.pos (s + 2) K2 at hst2
      left
      rcases hA3 : amaxL (R.nodeE (s + 3) (R.pos (s + 3) K2)) with _ | l3
      · rcases noamax_keep hn hc3 hA3 (by omega) with h | ⟨hp, hc4, -⟩
        · rw [hst2, hK2p] at h; exact Or.inl h
        · exact Or.inr ⟨K2, by rw [hp, hst2, hK2p], hc4⟩
      obtain ⟨K3, hK3p, rfl, -, -⟩ := R.amax_agent hA3
      have hlK3 : amaxL (R.nodeE (s + 3) (R.pos (s + 3) K3)) =
          some (R.lab K3, R.sig (s + 3) K3) := by rw [hK3p]; exact hA3
      by_cases hK3b : K3 = K2
      swap
      · have := pair_sv hn hlK3 (Ne.symm hK3b) hK3p.symm hc3
        rw [hK3p, hst2, hK2p] at this; exact Or.inl this
      rw [hK3b] at hlK3
      have hmv3 := stay2 (r := s + 2) hlK2 hmv hlK3 (by omega)
      have hst3 := (amax_port hlK3).1
      rw [hmv3] at hst3
      change R.pos (s + 3 + 1) K2 = R.pos (s + 3) K2 at hst3
      have hc4 : R.Car i (s + 4) K2 :=
        ⟨by unfold IsSet; rw [(R.amax_facts hlK3).1]; decide,
          hc3.2.trans (lv_succ_ge (R := R) _ K2)⟩
      exact Or.inr ⟨K2, by rw [show s + 4 = s + 3 + 1 by omega, hst3, hst2, hK2p], hc4⟩
    · -- forward at slot 0
      obtain ⟨q, hq, hmvq, hptr3⟩ := amax_fwd hn hlK2 (by omega) hmv
      obtain ⟨hst2, hpo3⟩ := amax_port hlK2
      rw [hmvq] at hst2 hpo3
      change R.pos (s + 3) K2 = nb R.G (R.pos (s + 2) K2) q at hst2
      change portOf (R.rc (s + 3) K2) = rv R.G (R.pos (s + 2) K2) q at hpo3
      rw [hK2p] at hst2 hpo3 hptr3 hq
      set w := nb R.G u q with hw
      have hback : nb R.G w (rv R.G u q) = u := (nb_back R.G u hq).1
      -- the settled agent of `u` (it exists: the group moved)
      have hsetu : R.SetN (s + 2) u := by
        by_contra hns
        apply hmv
        rw [hK2p]
        exact moveOf_amax_noS (by rw [← hK2p]; exact hlK2)
          (R.settledOf_node_none (fun a ha hs => hns ⟨a, hs, ha⟩))
      have hsetu3 := setN_step hsetu
      -- what is at `w` at `s + 4`
      have hW : R.T1 i (s + 4) w ∨ R.T1 i (s + 4) u := by
        rcases hA3 : amaxL (R.nodeE (s + 3) (R.pos (s + 3) K2)) with _ | l3
        · rcases noamax_keep hn hc3 hA3 (by omega) with h | ⟨hp, hc4, -⟩
          · rw [hst2] at h; left; exact Or.inl h
          · left; exact Or.inr ⟨K2, by rw [hp, hst2], hc4⟩
        obtain ⟨K3, hK3p, rfl, -, -⟩ := R.amax_agent hA3
        have hlK3 : amaxL (R.nodeE (s + 3) (R.pos (s + 3) K3)) =
            some (R.lab K3, R.sig (s + 3) K3) := by rw [hK3p]; exact hA3
        by_cases hK3b : K3 = K2
        swap
        · have := pair_sv hn hlK3 (Ne.symm hK3b) hK3p.symm hc3
          rw [hK3p, hst2] at this; left; exact Or.inl this
        rw [hK3b] at hlK3
        have hc4 : R.Car i (s + 4) K2 :=
          ⟨by unfold IsSet; rw [(R.amax_facts hlK3).1]; decide,
            hc3.2.trans (lv_succ_ge (R := R) _ K2)⟩
        obtain ⟨hst3, -⟩ := amax_port hlK3
        rcases hmv3 : moveOf (R.G.degree (R.pos (s + 3) K2)) (R.nodeE (s + 3) (R.pos (s + 3) K2))
          with _ | p
        · rw [hmv3] at hst3
          change R.pos (s + 3 + 1) K2 = R.pos (s + 3) K2 at hst3
          left; exact Or.inr ⟨K2, by rw [show s + 4 = s + 3 + 1 by omega, hst3, hst2], hc4⟩
        · have hp := bounce_port hlK3 (by omega) hmv3
          rw [hmv3] at hst3
          change R.pos (s + 3 + 1) K2 = nb R.G (R.pos (s + 3) K2) p at hst3
          right
          exact Or.inr ⟨K2, by rw [show s + 4 = s + 3 + 1 by omega, hst3, hp, hpo3, hst2, hback],
            hc4⟩
      -- the pointer of `u` at `s + 4`
      have hU : R.T1 i (s + 4) u ∨ R.ptr (s + 4) u = w := by
        obtain ⟨c, hc, hcp⟩ := hsetu3
        rcases hA3 : amaxL (R.nodeE (s + 3) u) with _ | l3
        · right
          rw [show s + 4 = s + 3 + 1 by omega, ptr_keep ⟨c, hc, hcp⟩ hA3,
            show s + 3 = s + 2 + 1 by omega, hptr3]
        · obtain ⟨K3, hK3p, rfl, -, -⟩ := R.amax_agent hA3
          have hlK3 : amaxL (R.nodeE (s + 3) (R.pos (s + 3) K3)) =
              some (R.lab K3, R.sig (s + 3) K3) := by rw [hK3p]; exact hA3
          have hcK : c ≠ K3 := fun e => by
            subst e; unfold IsSet at hc; rw [amaxX_mode hlK3] at hc; cases hc
          rcases slot1_last hlK3 (by omega) hc (hcp.trans hK3p.symm) with h | h
          · right
            have := ptr_of_last hc h
            rw [hcp] at this
            rw [show s + 4 = s + 3 + 1 by omega, this, show s + 3 = s + 2 + 1 by omega, hptr3]
          · left; right
            obtain ⟨-, hc5, -⟩ := amax_car (hG (s + 3) (by omega)) hlK3
              (not_alone_of hcK (hcp.trans hK3p.symm))
            have hst := (amax_port hlK3).1
            rw [h] at hst
            change R.pos (s + 3 + 1) K3 = R.pos (s + 3) K3 at hst
            exact ⟨K3, by rw [show s + 4 = s + 3 + 1 by omega, hst, hK3p], hc5⟩
      rcases hU with h | h
      · left; exact h
      · rcases hW with h' | h'
        · right; rw [h]; exact h'
        · left; exact h'

/-! ## Part 3: walks, the cycle, the chase -/

theorem b2_notT {i r : ℕ} {z : Fin k} (hB : R.B2 i r z) : ¬ R.T1 i r (R.pos r z) := by
  rintro (⟨c, -, hcp, hcl⟩ | ⟨b, hbp, hbS, hbl⟩)
  · exact hB.2.2.1 ⟨c, hcp, hcl⟩
  · have := hB.2.2.2.2 b hbp hbS; omega

theorem b2_set {i r : ℕ} {z : Fin k} (hG : R.Good i r) (hB : R.B2 i r z) :
    ∃ c, R.IsSet r c ∧ R.pos r c = R.pos r z ∧ i ≤ (R.rc r c).lv := by
  rcases hG z hB.1 with hA | ⟨c, hcp, hcl⟩
  · exact absurd hA hB.2.2.2.1
  · by_cases hc : R.IsSet r c
    · exact ⟨c, hc, hcp, hcl⟩
    · have := hB.2.2.2.2 c hcp hc; omega

/-- **An `R_γ` zombie moves along the pointer at slots 2 and 3** (a weak group). -/
theorem b2_move {i r : ℕ} {z : Fin k} (hG : R.Good i r) (hB : R.B2 i r z)
    (h23 : r % 4 = 2 ∨ r % 4 = 3) : R.pos (r + 1) z = R.ptr r (R.pos r z) := by
  obtain ⟨c, hc, hcp, hcl⟩ := b2_set hG hB
  have hso : settledOf (R.nodeE r (R.pos r z)) = some (R.rc r c) := by
    rw [← hcp]; exact R.settledOf_node hc
  have hcz : c ≠ z := fun e => hB.1 (e ▸ hc)
  have hcard := R.card_nodeE hcz hcp rfl
  have hzm : zombieMove (R.rc r c) (R.nodeE r (R.pos r z)) = some (R.rc r c).last := by
    unfold zombieMove
    rw [if_pos]
    refine ⟨?_, ?_⟩
    · intro y hy hyS
      obtain ⟨a, ha, rfl⟩ := R.mem_nodeE_sig.mp hy
      have hm : ¬ R.IsSet r a := by unfold IsSet; rw [← R.sig_mode]; exact hyS
      have := hB.2.2.2.2 a ha hm
      show (R.sig r a).lv < _
      rw [R.sig_lv]; omega
    · rw [R.slot_eq]; omega
  have hmv : moveOf (R.G.degree (R.pos r z)) (R.nodeE r (R.pos r z)) = some (R.rc r c).last := by
    unfold moveOf; rw [hB.2.1, hso]; simp only; rw [if_pos hcard, hzm]
  rw [(R.hstep r z).1, R.move_eq hB.1, hmv, ← hcp, ptr_eq hc]; rfl

/-- An `R_γ` zombie does not move at slots 0 and 1. -/
theorem b2_stay {i r : ℕ} {z : Fin k} (hn : 2 ≤ n) (hB : R.B2 i r z)
    (h01 : r % 4 = 0 ∨ r % 4 = 1) : R.pos (r + 1) z = R.pos r z := by
  obtain ⟨c, hc, hcp⟩ := set_of_noA hn hB.1 hB.2.1
  have hso : settledOf (R.nodeE r (R.pos r z)) = some (R.rc r c) := by
    rw [← hcp]; exact R.settledOf_node hc
  have hzm : zombieMove (R.rc r c) (R.nodeE r (R.pos r z)) = none := by
    unfold zombieMove
    rw [if_neg, if_neg]
    · rintro ⟨-, h⟩; rw [R.slot_eq] at h; omega
    · rintro ⟨-, h⟩; rw [R.slot_eq] at h; omega
  have hmv : moveOf (R.G.degree (R.pos r z)) (R.nodeE r (R.pos r z)) = none := by
    unfold moveOf; rw [hB.2.1, hso]; simp only; split_ifs <;> simp [hzm]
  rw [(R.hstep r z).1, R.move_eq hB.1, hmv]; rfl

theorem noA_of {t : ℕ} {u : Fin n} (h : ¬ R.HasA t u) : amaxL (R.nodeE t u) = none := by
  cases hh : amaxL (R.nodeE t u) with
  | none => rfl
  | some l => exact absurd ⟨l, hh⟩ h

/-- Along a route without strongest leaders, the settled agents keep level `≥ i`. -/
theorem walk (hn : 2 ≤ n) {i s : ℕ} {x : Fin n} {c0 : Fin k} (hc0 : R.IsSet s c0)
    (hc0p : R.pos s c0 = x) (hc0l : i ≤ (R.rc s c0).lv) :
    ∀ j, (∀ j', j' ≤ j → amaxL (R.nodeE s (R.route s x j')) = none) →
      ∃ c, R.IsSet s c ∧ R.pos s c = R.route s x j ∧ i ≤ (R.rc s c).lv := by
  intro j
  induction j with
  | zero => intro _; exact ⟨c0, hc0, hc0p, hc0l⟩
  | succ j ih =>
    intro hno
    obtain ⟨c, hc, hcp, hcl⟩ := ih (fun j' hj' => hno j' (by omega))
    have hA : ∀ j', j' ≤ j + 1 → ¬ R.HasA s (R.route s x j') := fun j' hj' ⟨l, hl⟩ => by
      rw [hno j' hj'] at hl; cases hl
    obtain ⟨c', hc', hc'p, hs⟩ := route_stepA hn hc (by rw [hcp]; exact hA j (by omega))
      (by rw [hcp, ← route_succ]; exact hA (j + 1) le_rfl)
    refine ⟨c', hc', by rw [hc'p, hcp, route_succ], ?_⟩
    have := lv_le_of_strLe hs; omega

/-- **The strongest leader where a route first meets one is a carrier** (C1). -/
theorem cover_amax (hn : 2 ≤ n) {i s : ℕ} {c : Fin k} (hc : R.IsSet s c)
    (hcl : i ≤ (R.rc s c).lv) (hno : amaxL (R.nodeE s (R.pos s c)) = none) {l : ℕ × Rec}
    (hl : amaxL (R.nodeE s (R.ptr s (R.pos s c))) = some l) :
    R.T1 i s (R.ptr s (R.pos s c)) := by
  have hC2 := (R.core_all hn s).c2
  rcases (R.core_all hn s).c1 c hc with ⟨b, hb, hbp, hbl, hbd, -⟩ | ⟨b, hbp, -, hbs⟩
  · exfalso
    have hmax := R.settled_max hC2 hc hno
    have hbmax : ∀ y, R.pos s y = R.pos s b → StrLe (R.sig s y) (R.sig s b) := by
      intro y hy
      refine strLe_trans (hmax y (by rw [hy, hbp])) ?_
      rw [R.sig_settled hc, strLe_iff, hbl, hbd]; omega
    obtain ⟨l', hl'⟩ := R.amaxL_of_leader rfl hb hbmax
    rw [hbp, hno] at hl'; cases hl'
  · obtain ⟨K, hKp, rfl, hKm, hmax⟩ := R.amax_agent hl
    rw [ptr_eq hc] at hKp
    have h1 := lv_le_of_strLe (strLe_trans hbs (hmax b (by rw [hbp, ptr_eq hc])))
    rw [R.sig_lv] at h1
    right
    exact ⟨K, by rw [hKp, ptr_eq hc], by unfold IsSet; rw [hKm]; decide, by omega⟩

/-- **A target within `k` route steps** of an `R_γ` zombie. -/
theorem near_init (hn : 2 ≤ n) {i s : ℕ} {z : Fin k} (hG : R.Good i s) (hB : R.B2 i s z) :
    ∃ j, j ≤ k ∧ R.T1 i s (R.route s (R.pos s z) j) := by
  classical
  obtain ⟨j1, hj1, hA1⟩ := route_amax hn s (Or.inl (set_of_noA hn hB.1 hB.2.1))
  have hex : ∃ j, R.HasA s (R.route s (R.pos s z) j) := ⟨j1, hA1⟩
  have hj0 : Nat.find hex ≤ j1 := Nat.find_min' hex hA1
  have hmin : ∀ j, j < Nat.find hex → ¬ R.HasA s (R.route s (R.pos s z) j) :=
    fun j hj => Nat.find_min hex hj
  have h0 : Nat.find hex ≠ 0 := by
    intro h; have := Nat.find_spec hex; rw [h, route_zero] at this
    obtain ⟨l, hl⟩ := this; rw [hB.2.1] at hl; cases hl
  obtain ⟨c0, hc0, hc0p, hc0l⟩ := b2_set hG hB
  obtain ⟨c, hc, hcp, hcl⟩ := walk hn hc0 hc0p hc0l (Nat.find hex - 1)
    (fun j' hj' => noA_of (hmin j' (by omega)))
  obtain ⟨l, hl⟩ := Nat.find_spec hex
  have hsucc : R.route s (R.pos s z) (Nat.find hex) = R.ptr s (R.pos s c) := by
    rw [hcp, ← route_succ, show Nat.find hex - 1 + 1 = Nat.find hex by omega]
  rw [hsucc] at hl
  refine ⟨Nat.find hex, by omega, ?_⟩
  rw [hsucc]
  exact cover_amax hn hc hcl (by rw [hcp]; exact noA_of (hmin _ (by omega))) hl

/-- **One cycle of the chase**: from a slot-2 round, while the zombie stays in `R_γ`, the
distance to the first target falls by one. -/
theorem cycle (hn : 2 ≤ n) {i s Dd : ℕ} (hG : ∀ r, s ≤ r → R.Good i r) (h2 : s % 4 = 2)
    {z : Fin k} (hB : ∀ q, q ≤ 4 → R.B2 i (s + q) z)
    (hN : ∃ j, j ≤ Dd ∧ R.T1 i s (R.route s (R.pos s z) j)) :
    ∃ j, j ≤ Dd - 1 ∧ R.T1 i (s + 4) (R.route (s + 4) (R.pos (s + 4) z) j) := by
  classical
  have hB0 : R.B2 i s z := by simpa using hB 0 (by omega)
  have hB1 : R.B2 i (s + 1) z := hB 1 (by omega)
  have hB2 : R.B2 i (s + 2) z := hB 2 (by omega)
  have hB3 : R.B2 i (s + 3) z := hB 3 (by omega)
  set x := R.pos s z with hx
  have hex : ∃ j, R.T1 i s (R.route s x j) := by obtain ⟨j, -, hj⟩ := hN; exact ⟨j, hj⟩
  have hdT := Nat.find_spec hex
  have hdD : Nat.find hex ≤ Dd := by obtain ⟨j, hjD, hj⟩ := hN; exact (Nat.find_min' hex hj).trans hjD
  have hmin : ∀ j, j < Nat.find hex → ¬ R.T1 i s (R.route s x j) :=
    fun j hj => Nat.find_min hex hj
  have hd1 : 1 ≤ Nat.find hex := by
    by_contra h0
    have : Nat.find hex = 0 := by omega
    rw [this, route_zero] at hdT; exact b2_notT hB0 hdT
  -- the prefix: no strongest leader, settled agents of level `≥ i`
  obtain ⟨c0, hc0, hc0p, hc0l⟩ := b2_set (hG s le_rfl) hB0
  have hpre : ∀ j, j < Nat.find hex → ∀ j', j' ≤ j →
      amaxL (R.nodeE s (R.route s x j')) = none := by
    intro j
    induction j with
    | zero =>
      intro _ j' hj'
      rw [show j' = 0 by omega, route_zero]; exact hB0.2.1
    | succ j ih =>
      intro hj j' hj'
      rcases Nat.lt_or_ge j' (j + 1) with h | h
      · exact ih (by omega) j' (by omega)
      · rw [show j' = j + 1 by omega]
        cases hA : amaxL (R.nodeE s (R.route s x (j + 1))) with
        | none => rfl
        | some l =>
          exfalso
          obtain ⟨c, hc, hcp, hcl⟩ := walk hn hc0 hc0p hc0l j (ih (by omega))
          have hA' : amaxL (R.nodeE s (R.ptr s (R.pos s c))) = some l := by
            rw [hcp, ← route_succ]; exact hA
          have := cover_amax hn hc hcl (by rw [hcp]; exact ih (by omega) j le_rfl) hA'
          rw [hcp, ← route_succ] at this
          exact hmin (j + 1) hj this
  have hnoA : ∀ j, j < Nat.find hex → amaxL (R.nodeE s (R.route s x j)) = none :=
    fun j hj => hpre j hj j le_rfl
  have hset : ∀ j, j < Nat.find hex → R.SetN s (R.route s x j) := by
    intro j hj
    obtain ⟨c, hc, hcp, -⟩ := walk hn hc0 hc0p hc0l j (hpre j hj)
    exact ⟨c, hc, hcp⟩
  -- the zombie's moves
  have p1 : R.pos (s + 1) z = R.route s x 1 := by
    rw [b2_move (hG s le_rfl) hB0 (Or.inl h2)]; rfl
  by_cases hd : Nat.find hex = 1
  · -- `d = 1` is impossible: the zombie would meet the target
    exfalso
    have hT1 : R.T1 i s (R.route s x 1) := by rw [← hd]; exact hdT
    have hn1 : ¬ R.T1 i (s + 1) (R.route s x 1) := by rw [← p1]; exact b2_notT hB1
    rcases hT1 with hS | ⟨b, hbp, hbc⟩
    · exact hn1 (Or.inl (sv_step hS))
    rcases hA : amaxL (R.nodeE s (R.pos s b)) with _ | l
    · obtain ⟨hy, hbc1, hbL1⟩ := noamax_slot2 hn hbc hA h2
      have hsN : R.SetN s (R.pos s b) := set_of_noA hn hbc.1 hA
      have p2 : R.pos (s + 2) z = R.pos (s + 1) b := by
        rw [b2_move (hG (s + 1) (by omega)) hB1 (Or.inr (by omega)), p1, ← hbp,
          ptr_keep hsN hA, hy]
      have hn2 := b2_notT hB2
      rw [p2] at hn2
      rcases car_step hn hbc1 hbL1 (by omega) with h | ⟨hp, hc2, -⟩
      · exact hn2 (Or.inl h)
      · exact hn2 (Or.inr ⟨b, hp, hc2⟩)
    · obtain ⟨K, hKp, rfl, hKm, -⟩ := R.amax_agent hA
      have hlK : amaxL (R.nodeE s (R.pos s K)) = some (R.lab K, R.sig s K) := by
        rw [hKp]; exact hA
      by_cases hbK : b = K
      · subst hbK
        have hst := (amax_port hlK).1
        rw [amax_still hn hlK (Or.inl h2)] at hst
        change R.pos (s + 1) b = R.pos s b at hst
        exact hn1 (Or.inr ⟨b, by rw [hst, hbp],
          ⟨by unfold IsSet; rw [(R.amax_facts hlK).1]; decide,
            hbc.2.trans (lv_succ_ge (R := R) s b)⟩⟩)
      · have := pair_sv hn hlK hbK hKp.symm hbc
        rw [hKp, hbp] at this
        exact hn1 (Or.inl this)
  have hd2 : 2 ≤ Nat.find hex := by omega
  have p2 : R.pos (s + 2) z = R.route s x 2 := by
    rw [b2_move (hG (s + 1) (by omega)) hB1 (Or.inr (by omega)), p1,
      ptr_keep (hset 1 (by omega)) (hnoA 1 (by omega)), ← route_succ]
  have p4 : R.pos (s + 4) z = R.route s x 2 := by
    rw [show s + 4 = s + 3 + 1 by omega, b2_stay hn hB3 (Or.inr (by omega)),
      show s + 3 = s + 2 + 1 by omega, b2_stay hn hB2 (Or.inl (by omega)), p2]
  have hprog := route_progress (s := s) (s' := s + 4) (x := x) (d := Nat.find hex) (e := 1)
    (R.T1 i (s + 4))
    (fun j hj => lk hn (hG (s + 3) (by omega)) h2 (hset j hj) (hnoA j hj))
    (by
      rcases en hn hG h2 hdT with h | h
      · exact ⟨0, Nat.zero_le _, by rw [route_zero]; exact h⟩
      · exact ⟨1, le_rfl, by rw [route_one]; exact h⟩)
  obtain ⟨j, hj, hT⟩ := hprog 2 hd2
  exact ⟨j, by omega, by rw [p4]; exact hT⟩

/-- **The stage-1 chase**: no agent stays in `R_γ` for `4 k + 5` consecutive rounds. -/
theorem chase1 (hn : 2 ≤ n) {i t₀ : ℕ} (hG : ∀ s, t₀ ≤ s → R.Good i s) (s : ℕ) (a : Fin k)
    (hs : t₀ ≤ s) : ¬ ∀ r, r ≤ 4 * k + 4 → R.B2 i (s + r) a := by
  intro hB
  set s0 := s + (6 - s % 4) % 4 with hs0
  have hs0m : s0 % 4 = 2 := by omega
  have hs0r : s ≤ s0 ∧ s0 ≤ s + 3 := by omega
  have hBat : ∀ t, s ≤ t → t ≤ s + 4 * k + 4 → R.B2 i t a := by
    intro t h1 h2
    have := hB (t - s) (by omega)
    rwa [show s + (t - s) = t by omega] at this
  have key : ∀ q, q ≤ k → ∃ j, j ≤ k - q ∧
      R.T1 i (s0 + 4 * q) (R.route (s0 + 4 * q) (R.pos (s0 + 4 * q) a) j) := by
    intro q
    induction q with
    | zero =>
      intro _
      simpa using near_init hn (hG s0 (by omega)) (hBat s0 (by omega) (by omega))
    | succ q ih =>
      intro hq
      have := cycle (R := R) hn (i := i) (s := s0 + 4 * q) (Dd := k - q) (z := a)
        (fun r hr => hG r (by omega)) (by omega)
        (fun q' hq' => hBat (s0 + 4 * q + q') (by omega) (by omega)) (ih (by omega))
      rwa [show s0 + 4 * q + 4 = s0 + 4 * (q + 1) by ring,
        show k - q - 1 = k - (q + 1) by omega] at this
  obtain ⟨j, hj, hT⟩ := key k le_rfl
  rw [show j = 0 by omega, route_zero] at hT
  exact b2_notT (hBat _ (by omega) (by omega)) hT

/-- **Dispersion time of Asvl** (paper Theorem 1, with explicit constants): on a graph with at
least two nodes, the agents stand on distinct nodes at every round from
`(⌊log₂ k⌋ + 1) (8 k + Bnd + 10)` on, `Bnd = 5 min(Σ deg, kD, k²) + 5`. -/
theorem dispersed (hn : 2 ≤ n) :
    ∀ t, (Nat.log 2 k + 1) * (4 * k + 4 + R.Bnd + 4 * k + 6) ≤ t →
      ∀ a b, a ≠ b → R.pos t a ≠ R.pos t b :=
  disp_time hn (W := 4 * k + 4) (fun _ _ hG s a hs => chase1 hn hG s a hs)

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
