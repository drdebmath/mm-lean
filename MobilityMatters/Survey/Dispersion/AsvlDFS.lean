module

public import MobilityMatters.Survey.Dispersion.AsvlCore

@[expose] public section

/-!
# Asvl: one leader's DFS (layer 5, first part) — 11 Nov 2026

`proof/dispersion-next-rows.md` §9.8.  The single-round transitions of a leader `L` that keeps its
level, in an *explore state* (`Explore t L h c`: `L` on `h` with a settled minion `c` whose rotor
is `L`'s port):
* `fwd_step`: in a slot-0 round the group leaves through `q = rotor + 1`, the minion's rotor
  becomes `q`, and `L` arrives with `pin = rev q`;
* `wait_step`: in another slot nothing moves and the explore state is kept.
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv nb_back rv_rv)

namespace ARun

variable {n D k : ℕ} (R : ARun n D k)

/-- `c` is a settled minion of the leader `L` at round `t`. -/
def Minion (t : ℕ) (c L : Fin k) : Prop :=
  R.IsSet t c ∧ (R.rc t c).lv = (R.rc t L).lv ∧ (R.rc t c).leader = R.lab L

/-- **Explore state**: the leader `L` stands on `h` with a settled minion `c` whose rotor is the
port of `L`. -/
def Explore (t : ℕ) (L : Fin k) (h : Fin n) (c : Fin k) : Prop :=
  (R.rc t L).mode = .L ∧ R.pos t L = h ∧ R.pos t c = h ∧ R.Minion t c L ∧
    (R.rc t c).last = portOf (R.rc t L)

/-- In an explore state with `L` keeping its level, `L` is the strongest leader and its minion
matches the minion test of the rule. -/
theorem explore_amax {t : ℕ} (hn : 2 ≤ n) {L : Fin k} {h : Fin n} {c : Fin k}
    (hE : R.Explore t L h c) (h1 : (R.rc (t + 1) L).mode = .L)
    (h2 : (R.rc (t + 1) L).lv = (R.rc t L).lv) :
    amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L) ∧
      2 ≤ Multiset.card (R.nodeE t (R.pos t L)) ∧
      settledOf (R.nodeE t (R.pos t L)) = some (R.rc t c) ∧
      (R.rc t c).lv = newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t L)) ∧
      (R.rc t c).leader = (R.sig t L).leader := by
  obtain ⟨hLm, hLh, hch, ⟨hcS, hclv, hcld⟩, -⟩ := hE
  have hl := R.L_amax (R.core_all hn t).c2 h1
  obtain ⟨-, f2, -, -, -, -⟩ := R.amax_facts hl
  have hcL : c ≠ L := fun h => by subst h; unfold IsSet at hcS; rw [hLm] at hcS; cases hcS
  refine ⟨hl, R.card_nodeE hcL (hch.trans hLh.symm) rfl, ?_, ?_, ?_⟩
  · rw [hLh, ← hch]; exact R.settledOf_node hcS
  · rw [hclv, ← h2, ← R.sig_lv, f2]
  · rw [hcld, R.sig_leader_L hLm]

/-- **The forward step.** -/
theorem fwd_step {t : ℕ} (hn : 2 ≤ n) {L : Fin k} {h : Fin n} {c : Fin k}
    (hE : R.Explore t L h c) (h0 : t % 4 = 0) (h1 : (R.rc (t + 1) L).mode = .L)
    (h2 : (R.rc (t + 1) L).lv = (R.rc t L).lv) :
    let q := (portOf (R.rc t L) + 1) % R.G.degree h
    q < R.G.degree h ∧ R.pos (t + 1) L = nb R.G h q ∧ (R.rc (t + 1) c).last = q ∧
      R.Minion (t + 1) c L ∧ (R.rc (t + 1) L).pin = some (rv R.G h q) ∧ R.pos (t + 1) c = h := by
  intro q
  obtain ⟨hl, hcard, hso, hmlv, hmld⟩ := R.explore_amax hn hE h1 h2
  obtain ⟨hLm, hLh, hch, ⟨hcS, hclv, hcld⟩, hlast⟩ := hE
  obtain ⟨-, f2, -, -, f5, f6⟩ := R.amax_facts hl
  have hpo : portOf (R.sig t L) = portOf (R.rc t L) := portOf_eff _
  have hslot : (R.sig t L).slot % 4 = 0 := by
    rw [show (R.sig t L).slot = (R.rc t L).slot by unfold sig eff; split <;> rfl, R.slot_eq]
    omega
  have hgm : groupMove (R.G.degree (R.pos t L)) (R.sig t L)
      (newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t L))) (portOf (R.sig t L)) (R.rc t c) =
      some ((portOf (R.sig t L) + 1) % R.G.degree (R.pos t L)) :=
    groupMove_fwd ⟨hmlv, hmld⟩ (by rw [hpo, hlast]) hslot
  rw [moveOf_amax_S hl hso hcard, hgm] at f5 f6
  rw [hpo, hLh] at f5 f6
  have hq : q < R.G.degree h := Nat.mod_lt _ (R.deg_pos hn h)
  -- the minion's rotor
  have hcS' : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact hcS
  have he := eff_settled (x := (R.lab c, R.rc t c)) hcS
  have hlc : amaxL (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) =
      some (R.lab L, R.sig t L) := by rw [R.allE_node, hch, ← hLh]; exact hl
  have hcc : 2 ≤ Multiset.card (eff (R.lab c, R.rc t c) ::ₘ
      (obsA R.lab (R.pos t) (R.rc t) c).map eff) := by rw [R.allE_node, hch, ← hLh]; exact hcard
  have hm' : (eff (R.lab c, R.rc t c)).2.lv = newLv (R.lab L, R.sig t L)
      (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) ∧
      (eff (R.lab c, R.rc t c)).2.leader = (R.lab L, R.sig t L).2.leader := by
    rw [R.allE_node, he, hch, ← hLh]; exact ⟨hmlv, hmld⟩
  obtain ⟨c1, c2, c3⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos t c))
    (arr := rv R.G (R.pos t c)) hcS' hlc hcc hm'
  rw [← R.rc_succ, he] at c1 c2 c3
  rw [c3, if_pos ⟨by rw [hpo, hlast], hslot⟩, hpo, hch]
  have hcS1 := R.set_step hcS
  refine ⟨hq, f6, rfl, ⟨hcS1.1, ?_, ?_⟩, f5, hcS1.2.trans hch⟩
  · rw [c1, hclv, h2]
  · rw [c2, hcld]

/-- **The waiting step**: outside slot 0, an explore state is kept. -/
theorem wait_step {t : ℕ} (hn : 2 ≤ n) {L : Fin k} {h : Fin n} {c : Fin k}
    (hE : R.Explore t L h c) (h0 : t % 4 ≠ 0) (h1 : (R.rc (t + 1) L).mode = .L)
    (h2 : (R.rc (t + 1) L).lv = (R.rc t L).lv) : R.Explore (t + 1) L h c := by
  obtain ⟨hl, hcard, hso, hmlv, hmld⟩ := R.explore_amax hn hE h1 h2
  obtain ⟨hLm, hLh, hch, ⟨hcS, hclv, hcld⟩, hlast⟩ := hE
  obtain ⟨-, f2, -, f4, f5, f6⟩ := R.amax_facts hl
  have hpo : portOf (R.sig t L) = portOf (R.rc t L) := portOf_eff _
  have hslot : ¬ (R.sig t L).slot % 4 = 0 := by
    rw [show (R.sig t L).slot = (R.rc t L).slot by unfold sig eff; split <;> rfl, R.slot_eq]
    omega
  have hgm : groupMove (R.G.degree (R.pos t L)) (R.sig t L)
      (newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t L))) (portOf (R.sig t L)) (R.rc t c) =
      none := groupMove_wait ⟨hmlv, hmld⟩ (by rw [hpo, hlast]) hslot
  rw [moveOf_amax_S hl hso hcard, hgm] at f5 f6
  have hcS' : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact hcS
  have he := eff_settled (x := (R.lab c, R.rc t c)) hcS
  have hlc : amaxL (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) =
      some (R.lab L, R.sig t L) := by rw [R.allE_node, hch, ← hLh]; exact hl
  have hcc : 2 ≤ Multiset.card (eff (R.lab c, R.rc t c) ::ₘ
      (obsA R.lab (R.pos t) (R.rc t) c).map eff) := by rw [R.allE_node, hch, ← hLh]; exact hcard
  have hm' : (eff (R.lab c, R.rc t c)).2.lv = newLv (R.lab L, R.sig t L)
      (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) ∧
      (eff (R.lab c, R.rc t c)).2.leader = (R.lab L, R.sig t L).2.leader := by
    rw [R.allE_node, he, hch, ← hLh]; exact ⟨hmlv, hmld⟩
  obtain ⟨c1, c2, c3⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos t c))
    (arr := rv R.G (R.pos t c)) hcS' hlc hcc hm'
  rw [← R.rc_succ, he] at c1 c2 c3
  have hcS1 := R.set_step hcS
  refine ⟨h1, by rw [f6]; exact hLh, hcS1.2.trans hch, ⟨hcS1.1, ?_, ?_⟩, ?_⟩
  · rw [c1, hclv, h2]
  · rw [c2, hcld]
  · rw [c3, if_neg (fun h' => hslot h'.2), portOf_of_port (by rw [f5]; rfl) f4, hpo, hlast]

/-- The strength of a leader as a record. -/
def lsig (t : ℕ) (L : Fin k) : Rec := R.sig t L

/-- **A leader that stays a leader sees no stronger agent on its node.** -/
theorem no_stronger {t : ℕ} (hn : 2 ≤ n) {L c : Fin k} (h1 : (R.rc (t + 1) L).mode = .L)
    (hc : R.pos t c = R.pos t L) : StrLe (R.sig t c) (R.sig t L) := by
  have hl := R.L_amax (R.core_all hn t).c2 h1
  obtain ⟨L', hL'u, hL'e, -, hmax⟩ := R.amax_agent hl
  have : L' = L := R.hlab (congrArg Prod.fst hL'e).symm
  subst this
  exact hmax c hc

/-- **A minion stays a minion with its rotor, moves its rotor under its own leader, or becomes
strictly stronger than its leader** (captured by another leader). -/
theorem minion_next {t : ℕ} (hn : 2 ≤ n) {c L : Fin k} (hm : R.Minion t c L)
    (hL : (R.rc t L).mode = .L) (h1 : (R.rc (t + 1) L).mode = .L)
    (h2 : (R.rc (t + 1) L).lv = (R.rc t L).lv) :
    R.IsSet (t + 1) c ∧ R.pos (t + 1) c = R.pos t c ∧
      ((R.Minion (t + 1) c L ∧ ((R.rc (t + 1) c).last = (R.rc t c).last ∨ R.pos t L = R.pos t c)) ∨
        Stronger (R.rc (t + 1) c) (R.sig t L)) := by
  obtain ⟨hcS, hclv, hcld⟩ := hm
  obtain ⟨s1, s2⟩ := R.set_step hcS
  refine ⟨s1, s2, ?_⟩
  have hcS' : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact hcS
  have he := eff_settled (x := (R.lab c, R.rc t c)) hcS
  have hsigL : R.sig t L = { R.rc t L with leader := R.lab L } := by
    unfold sig eff; simp [hL]
  rcases hl : amaxL (R.nodeE t (R.pos t c)) with _ | l
  · obtain ⟨c1, c2, c3⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t c))
      (arr := rv R.G (R.pos t c)) hcS' (Or.inl (by rw [R.allE_node]; exact hl))
    rw [← R.rc_succ, he] at c1 c2 c3
    exact Or.inl ⟨⟨s1, by rw [c1, hclv, h2], by rw [c2, hcld]⟩, Or.inl c3⟩
  · obtain ⟨M, hMu, rfl, hMm, hMmax⟩ := R.amax_agent hl
    by_cases h2c : 2 ≤ Multiset.card (R.nodeE t (R.pos t c))
    · have hlc : amaxL (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) =
          some (R.lab M, R.sig t M) := by rw [R.allE_node]; exact hl
      have hcc : 2 ≤ Multiset.card (eff (R.lab c, R.rc t c) ::ₘ
          (obsA R.lab (R.pos t) (R.rc t) c).map eff) := by rw [R.allE_node]; exact h2c
      by_cases hML : M = L
      · subst hML
        -- the leader is on the node: the minion test holds (no rise)
        have hlM : amaxL (R.nodeE t (R.pos t M)) = some (R.lab M, R.sig t M) := by
          rw [hMu]; exact hl
        obtain ⟨-, f2, -, -, -, -⟩ := R.amax_facts hlM
        have hm' : (eff (R.lab c, R.rc t c)).2.lv = newLv (R.lab M, R.sig t M)
            (eff (R.lab c, R.rc t c) ::ₘ (obsA R.lab (R.pos t) (R.rc t) c).map eff) ∧
            (eff (R.lab c, R.rc t c)).2.leader = (R.lab M, R.sig t M).2.leader := by
          rw [R.allE_node, he, ← hMu, ← f2, R.sig_lv, h2, R.sig_leader_L hL]
          exact ⟨hclv, hcld⟩
        obtain ⟨c1, c2, -⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos t c))
          (arr := rv R.G (R.pos t c)) hcS' hlc hcc hm'
        rw [← R.rc_succ, he] at c1 c2
        exact Or.inl ⟨⟨s1, by rw [c1, hclv, h2], by rw [c2, hcld]⟩, Or.inr hMu⟩
      · -- another leader, strictly stronger, captures (or already owns) the node
        right
        have hcM := hMmax c rfl
        have hMstr : Stronger (R.sig t M) (R.sig t L) := by
          rw [R.sig_settled hcS, strLe_iff] at hcM
          have e1 := R.sig_lv t M
          have e2 := R.sig_lv t L
          have e3 := R.sig_leader_L hMm
          have e4 := R.sig_leader_L hL
          have hne : R.lab M ≠ R.lab L := fun h => hML (R.hlab h)
          unfold Stronger
          omega
        have hnext := R.set_next hcS hl h2c
        have hge := le_newLv (R.lab M, R.sig t M) (R.nodeE t (R.pos t c))
        unfold Stronger at hMstr ⊢
        rw [hnext.1, hnext.2]
        simp only at hge hMstr ⊢
        omega
    · obtain ⟨c1, c2, c3⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t c))
        (arr := rv R.G (R.pos t c)) (O := (obsA R.lab (R.pos t) (R.rc t) c).map eff) hcS'
        (Or.inr (by rw [R.allE_node]; omega))
      rw [← R.rc_succ, he] at c1 c2 c3
      exact Or.inl ⟨⟨s1, by rw [c1, hclv, h2], by rw [c2, hcld]⟩, Or.inl c3⟩

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
