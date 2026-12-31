module

public import MobilityMatters.Survey.Dispersion.AsvlSim

@[expose] public section

/-!
# Asvl: the rotor structure of every level, live or frozen (paper Lemma 6, first part)

12 Nov 2026.  For every leader `M` and level `i`, in every round, the minions of strength
`σ = (i, lab M)` carry the rotors of an abstract DFS state `B` with head `h` (`Tree`):
* while `M` is a leader of level `i`, `B` is its DFS state (`AsvlSim`), and `M` stands on the
  head or on the head's target;
* once `M` is no longer a leader of level `i` (it died or rose), **the σ-minions never change
  again** (`frozen_step`) and the head, or the head's target, holds a settled agent strictly
  stronger than `σ` (`end_here`, `end_there`).
Every tree node reaches the head by the rotors (`DSt.Inv.reach`).  This is what makes the
`last`-routes of the settled agents acyclic (the route lemma).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv nb_back rv_rv nb_inj)

/-- The empty abstract state (no tree). -/
def DSt.empty (n : ℕ) : DSt n where
  stk := []
  tr := ∅
  e := fun _ => 0
  cnt := fun _ => 0
  par := id
  yp := fun _ => 0

namespace ARun

variable {n D k : ℕ} {R : ARun n D k}

/-- Two agents on a node: another agent besides `A`. -/
theorem other_of_card {t : ℕ} {u : Fin n} {A : Fin k}
    (h2 : 2 ≤ Multiset.card (R.nodeE t u)) : ∃ a, a ≠ A ∧ R.pos t a = u := by
  by_contra hno
  push_neg at hno
  unfold nodeE at h2
  rw [Multiset.card_map, Multiset.card_map, Finset.card_val] at h2
  have hsub : Finset.univ.filter (fun a => R.pos t a = u) ⊆ {A} := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_singleton]
    by_contra hne; exact hno a hne ha
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this; omega

/-- The leader field of a settled agent is the label of an agent. -/
theorem leader_lab : ∀ t c, R.IsSet t c → ∃ M, (R.rc t c).leader = R.lab M := by
  intro t
  induction t with
  | zero => intro c hc; unfold IsSet at hc; rw [R.hinit c] at hc; cases hc
  | succ t ih =>
    intro c hc1
    by_cases hcS : R.IsSet t c
    · have hcS' : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact hcS
      have he := eff_settled (x := (R.lab c, R.rc t c)) hcS
      have hplain : (amaxL (R.nodeE t (R.pos t c)) = none ∨
          Multiset.card (R.nodeE t (R.pos t c)) < 2) → ∃ M, (R.rc (t + 1) c).leader = R.lab M := by
        intro hc
        obtain ⟨-, c2, -⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t c))
          (arr := rv R.G (R.pos t c)) (O := (obsA R.lab (R.pos t) (R.rc t) c).map eff) hcS'
          (by rw [R.allE_node]; exact hc)
        rw [← R.rc_succ, he] at c2
        obtain ⟨M, hM⟩ := ih c hcS
        exact ⟨M, by rw [c2]; exact hM⟩
      rcases hl : amaxL (R.nodeE t (R.pos t c)) with _ | l
      · exact hplain (Or.inl hl)
      · by_cases h2 : 2 ≤ Multiset.card (R.nodeE t (R.pos t c))
        · obtain ⟨-, c2⟩ := R.set_next hcS hl h2
          obtain ⟨A, -, rfl, hAm, -⟩ := R.amax_agent hl
          exact ⟨A, by rw [c2]; exact R.sig_leader_L hAm⟩
        · exact hplain (Or.inr (by omega))
    · have hS' : (eff (R.lab c, R.rc t c)).2.mode ≠ .S := by rw [eff_mode]; exact hcS
      have hm1 : (ruleCore (R.G.degree (R.pos t c)) (rv R.G (R.pos t c)) (eff (R.lab c, R.rc t c))
          ((obsA R.lab (R.pos t) (R.rc t) c).map eff)).1.mode = .S := by
        rw [← R.rc_succ]; exact hc1
      obtain ⟨l, hl, -, -, -, c2, -⟩ := ruleCore_other_S hS' hm1
      rw [← R.rc_succ] at c2
      rw [R.allE_node] at hl
      obtain ⟨A, -, rfl, hAm, -⟩ := R.amax_agent hl
      exact ⟨A, by rw [c2]; exact R.sig_leader_L hAm⟩

/-! ## Frozen levels -/

/-- **A frozen level**: in a round after which `M` is not a leader of level `i`, every minion of
strength `σ = (i, lab M)` was one before, with the same rotor. -/
theorem frozen_step {M : Fin k} {i t : ℕ}
    (hns : ¬ ((R.rc (t + 1) M).mode = .L ∧ (R.rc (t + 1) M).lv = i)) {c : Fin k}
    (hc1 : R.IsSet (t + 1) c) (he1 : R.EqS M i (R.rc (t + 1) c)) :
    R.IsSet t c ∧ R.EqS M i (R.rc t c) ∧ (R.rc (t + 1) c).last = (R.rc t c).last := by
  by_cases hold : R.IsSet t c ∧ (R.rc t c).leader = R.lab M ∧
      (R.rc t c).lv = (R.rc (t + 1) c).lv
  · obtain ⟨h0, h2, h3⟩ := hold
    refine ⟨h0, ⟨h3.trans he1.1, h2⟩, ?_⟩
    have hcS' : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact h0
    have he := eff_settled (x := (R.lab c, R.rc t c)) h0
    have hplain : (amaxL (R.nodeE t (R.pos t c)) = none ∨
        Multiset.card (R.nodeE t (R.pos t c)) < 2) → (R.rc (t + 1) c).last = (R.rc t c).last := by
      intro hc
      obtain ⟨-, -, c3⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t c))
        (arr := rv R.G (R.pos t c)) (O := (obsA R.lab (R.pos t) (R.rc t) c).map eff) hcS'
        (by rw [R.allE_node]; exact hc)
      rw [← R.rc_succ, he] at c3
      exact c3
    -- if the strongest leader of the node gives `c` the field `lab M`, it is `M`, which survives
    have hsurv : ∀ l, amaxL (R.nodeE t (R.pos t c)) = some l → l.2.leader = R.lab M →
        newLv l (R.nodeE t (R.pos t c)) = i → False := by
      intro l hl hld hnl
      obtain ⟨hleq, hMu⟩ := R.amax_is hl hld
      have hl' : amaxL (R.nodeE t (R.pos t M)) = some (R.lab M, R.sig t M) := by
        rw [hMu, hl, hleq]
      obtain ⟨f1, f2, -⟩ := R.amax_facts hl'
      apply hns
      refine ⟨f1, ?_⟩
      rw [← R.sig_lv, f2, hMu, ← hleq, hnl]
    rcases hl : amaxL (R.nodeE t (R.pos t c)) with _ | l
    · exact hplain (Or.inl hl)
    · by_cases h2 : 2 ≤ Multiset.card (R.nodeE t (R.pos t c))
      · obtain ⟨e1, e2⟩ := R.set_next h0 hl h2
        exact (hsurv l hl (by rw [← e2]; exact he1.2) (by rw [← e1]; exact he1.1)).elim
      · exact hplain (Or.inr (by omega))
  · obtain ⟨hLc, -, hl, hlv⟩ := R.new_minion hc1 he1.2 hold
    exfalso
    apply hns
    have hl' : amaxL (R.nodeE t (R.pos t M)) = some (R.lab M, R.sig t M) := by rw [hLc]; exact hl
    exact ⟨(R.amax_facts hl').1, by rw [← hlv]; exact he1.1⟩

/-- **The round in which `M` stops being a leader of level `i`**, on its node: either a settled
agent there is already strictly stronger than `σ`, or the strongest leader `A` of the node gives
its new strength, strictly stronger than `σ`, to the settled agents of the node. -/
theorem end_cases (hn : 2 ≤ n) {M : Fin k} {i t : ℕ} (hM0 : (R.rc t M).mode = .L)
    (hMi : (R.rc t M).lv = i)
    (hns : ¬ ((R.rc (t + 1) M).mode = .L ∧ (R.rc (t + 1) M).lv = i)) :
    (∃ s, R.IsSet t s ∧ R.pos t s = R.pos t M ∧ R.GtS M i (R.rc t s)) ∨
    (∃ A, R.pos t A = R.pos t M ∧ (R.rc t A).mode = .L ∧
      amaxL (R.nodeE t (R.pos t M)) = some (R.lab A, R.sig t A) ∧
      2 ≤ Multiset.card (R.nodeE t (R.pos t M)) ∧
      (i < newLv (R.lab A, R.sig t A) (R.nodeE t (R.pos t M)) ∨
        (i = newLv (R.lab A, R.sig t A) (R.nodeE t (R.pos t M)) ∧ R.lab M < R.lab A))) := by
  have hC2 := (R.core_all hn t).c2
  have hsM : (R.sig t M).lv = i := by rw [R.sig_lv, hMi]
  have hsMl : (R.sig t M).leader = R.lab M := R.sig_leader_L hM0
  rcases hl : amaxL (R.nodeE t (R.pos t M)) with _ | l
  · left
    by_cases hset : ∃ s, R.IsSet t s ∧ R.pos t s = R.pos t M
    · obtain ⟨s, hs, hsp⟩ := hset
      refine ⟨s, hs, hsp, ?_⟩
      have hmax := R.settled_max hC2 hs (by rw [hsp]; exact hl)
      by_contra hng
      have hMmax : ∀ y, R.pos t y = R.pos t M → StrLe (R.sig t y) (R.sig t M) := by
        intro y hy
        have h1 := hmax y (by rw [hy, hsp])
        refine strLe_trans h1 ?_
        rw [R.sig_settled hs, strLe_iff, hsM, hsMl]
        unfold GtS at hng; omega
      obtain ⟨l', hl'⟩ := R.amaxL_of_leader rfl hM0 hMmax
      rw [hl] at hl'; cases hl'
    · push_neg at hset
      obtain ⟨l', hl'⟩ := R.v1 hC2 rfl hM0 (fun c hc hcs => hset c hcs hc)
      rw [hl] at hl'; cases hl'
  · right
    obtain ⟨A, hAu, rfl, hAm, hAmax⟩ := R.amax_agent hl
    have hge := le_newLv (R.lab A, R.sig t A) (R.nodeE t (R.pos t M))
    dsimp only at hge
    by_cases hAM : A = M
    · subst hAM
      obtain ⟨f1, f2, -⟩ := R.amax_facts hl
      have hne : newLv (R.lab A, R.sig t A) (R.nodeE t (R.pos t A)) ≠ i := fun h =>
        hns ⟨f1, by rw [← R.sig_lv, f2, h]⟩
      have hcard : 2 ≤ Multiset.card (R.nodeE t (R.pos t A)) := by
        rcases newLv_cases (R.lab A, R.sig t A) (R.nodeE t (R.pos t A)) with h | ⟨-, z, hz, hz1, -⟩
        · exact absurd (h.trans hsM) hne
        · obtain ⟨a, ha, rfl⟩ := R.mem_nodeE_sig.mp hz
          exact R.card_nodeE (fun e => hz1 (by rw [e])) ha rfl
      refine ⟨A, rfl, hAm, rfl, hcard, Or.inl ?_⟩
      omega
    · have hcard := R.card_nodeE hAM hAu rfl
      refine ⟨A, hAu, hAm, rfl, hcard, ?_⟩
      have h1 := hAmax M rfl
      rw [strLe_iff, hsM, hsMl, R.sig_leader_L hAm] at h1
      have hlab : R.lab A ≠ R.lab M := fun e => hAM (R.hlab e)
      omega

/-- At the end of the level, a settled agent on `M`'s node becomes strictly stronger than `σ`. -/
theorem end_here (hn : 2 ≤ n) {M : Fin k} {i t : ℕ} (hM0 : (R.rc t M).mode = .L)
    (hMi : (R.rc t M).lv = i)
    (hns : ¬ ((R.rc (t + 1) M).mode = .L ∧ (R.rc (t + 1) M).lv = i)) {c : Fin k}
    (hc : R.IsSet t c) (hcp : R.pos t c = R.pos t M) : R.GtS M i (R.rc (t + 1) c) := by
  rcases end_cases hn hM0 hMi hns with ⟨s, hs, hsp, hg⟩ | ⟨A, hAu, hAm, hl, hcard, hg⟩
  · have : c = s := R.uniq t c s hc hs (hcp.trans hsp.symm)
    subst this
    exact gts_step hc hg
  · obtain ⟨e1, e2⟩ := R.set_next hc (by rw [hcp]; exact hl) (by rw [hcp]; exact hcard)
    unfold GtS
    rw [e1, e2, hcp]
    dsimp only
    rw [R.sig_leader_L hAm]
    exact hg

/-- At the end of the level, `M`'s node holds a settled agent strictly stronger than `σ`. -/
theorem end_there (hn : 2 ≤ n) {M : Fin k} {i t : ℕ} (hM0 : (R.rc t M).mode = .L)
    (hMi : (R.rc t M).lv = i)
    (hns : ¬ ((R.rc (t + 1) M).mode = .L ∧ (R.rc (t + 1) M).lv = i)) :
    ∃ c, R.IsSet (t + 1) c ∧ R.pos (t + 1) c = R.pos t M ∧ R.GtS M i (R.rc (t + 1) c) := by
  by_cases hset : ∃ s, R.IsSet t s ∧ R.pos t s = R.pos t M
  · obtain ⟨s, hs, hsp⟩ := hset
    exact ⟨s, (R.set_step hs).1, (R.set_step hs).2.trans hsp, end_here hn hM0 hMi hns hs hsp⟩
  · push_neg at hset
    rcases end_cases hn hM0 hMi hns with ⟨s, hs, hsp, -⟩ | ⟨A, hAu, hAm, hl, hcard, hg⟩
    · exact absurd hsp (hset s hs)
    · have hl' : amaxL (R.nodeE t (R.pos t A)) = some (R.lab A, R.sig t A) := by
        rw [hAu]; exact hl
      obtain ⟨f1, f2, -⟩ := R.amax_facts hl'
      have hsw : R.SurvW A (R.rc (t + 1) A).lv t := ⟨hAm, f1, rfl⟩
      obtain ⟨a, haA, ha⟩ := other_of_card (A := A) hcard
      obtain ⟨c, -, hc1, hce, -, hcp⟩ := settle_exists hn hsw
        (fun c hc => by rw [hAu]; exact hset c hc) ⟨a, haA, by rw [ha, hAu]⟩
      refine ⟨c, hc1, by rw [hcp, hAu], ?_⟩
      unfold GtS
      rw [hce.1, hce.2, ← R.sig_lv, f2, hAu]
      exact hg

/-! ## The rotor structure of a level -/

variable (R)

/-- **The rotor structure of the level `i` of `M` at round `t`**: the abstract state `B` with
head `h` holds every minion of strength `σ` with its rotor; every tree node reaches the head by
the rotors; and `M` stands on the head or on its target, or the head or its target holds a
settled agent strictly stronger than `σ`, or there is no minion at all. -/
structure Tree (M : Fin k) (i t : ℕ) (B : DSt n) (h : Fin n) : Prop where
  t1 : ∀ c, R.IsSet t c → R.EqS M i (R.rc t c) →
    R.pos t c ∈ B.tr ∧ (R.rc t c).last = B.rho R.G (R.pos t c)
  t2 : ∀ v ∈ B.tr, Relation.ReflTransGen (B.Step R.G h) v h
  t4 : ∀ v ∈ B.tr, ∃ c, R.IsSet t c ∧ R.pos t c = v ∧ R.GeS M i (R.rc t c)
  t3 : ((R.rc t M).mode = .L ∧ (R.rc t M).lv = i ∧
        ((R.pos t M = h ∧ h ∈ B.tr) ∨ R.pos t M = nb R.G h (B.rho R.G h))) ∨
      (∃ c, R.IsSet t c ∧ R.pos t c = h ∧ R.GtS M i (R.rc t c)) ∨
      (∃ c, R.IsSet t c ∧ R.pos t c = nb R.G h (B.rho R.G h) ∧ R.GtS M i (R.rc t c)) ∨
      (∀ c, R.IsSet t c → ¬ R.EqS M i (R.rc t c))

variable {R}

/-- If no settled agent of round `t` is a minion of strength `σ = (i, lab M)`, the empty abstract
state `DSt.empty n` has the rotor structure `Tree` for any head `h` (last case of `t3`).  Used in
`tree_exists` for round `0` and for a level with no minions. -/
theorem tree_empty {M : Fin k} {i t : ℕ} (hno : ∀ c, R.IsSet t c → ¬ R.EqS M i (R.rc t c))
    (h : Fin n) : R.Tree M i t (DSt.empty n) h :=
  ⟨fun c hc he => absurd he (hno c hc), fun v hv => by simp [DSt.empty] at hv,
    fun v hv => by simp [DSt.empty] at hv, Or.inr (Or.inr (Or.inr hno))⟩

/-- **Every level has its rotor structure, in every round.** -/
theorem tree_exists (hn : 2 ≤ n) (M : Fin k) (i : ℕ) :
    ∀ t, ∃ B h, R.Tree M i t B h := by
  intro t
  induction t with
  | zero =>
    exact ⟨_, R.pos 0 M, tree_empty (fun c hc => by
      unfold IsSet at hc; rw [R.hinit c] at hc; cases hc) _⟩
  | succ t ih =>
    by_cases hS : (R.rc (t + 1) M).mode = .L ∧ (R.rc (t + 1) M).lv = i
    · obtain ⟨v, hD⟩ := dstate_exists hn M (t + 1) hS.1
      rw [hS.2] at hD
      obtain ⟨-, hD⟩ := hD
      rcases hD with ⟨-, hZ⟩ | ⟨A, hE, -⟩ | ⟨A, h, rest, hP, -⟩
      · exact ⟨_, R.pos (t + 1) M, tree_empty hZ.1 _⟩
      · obtain ⟨hI, hSim, ⟨rest, hst⟩, -⟩ := hE
        refine ⟨A, R.pos (t + 1) M, ⟨fun c hc he => ?_, hI.reach _ rest hst, hSim.s1,
          Or.inl ⟨hS.1, hS.2, Or.inl ⟨rfl, DSt.head_tr hI hst⟩⟩⟩⟩
        exact ⟨hSim.s3 c hc he, hSim.s2 c hc (hSim.s3 c hc he) he⟩
      · obtain ⟨hI, hst, -, hSim, hw, -, -⟩ := hP
        refine ⟨A.inc h, h, ⟨fun c hc he => ?_, ?_, hSim.s1,
          Or.inl ⟨hS.1, hS.2, Or.inr (by rw [DSt.rho_inc_self]; exact hw)⟩⟩⟩
        · exact ⟨hSim.s3 c hc he, hSim.s2 c hc (hSim.s3 c hc he) he⟩
        · exact DSt.reach_inc hI.reach hst h rest (by rw [DSt.inc_stk]; exact hst)
    · obtain ⟨B, h, hT⟩ := ih
      refine ⟨B, h, ⟨?_, hT.t2, ?_, ?_⟩⟩
      · intro c hc1 he1
        obtain ⟨h0, he0, hl⟩ := frozen_step hS hc1 he1
        rw [(R.set_step h0).2, hl]
        exact hT.t1 c h0 he0
      · intro v hv
        obtain ⟨c, hc, hcv, hcg⟩ := hT.t4 v hv
        exact ⟨c, (R.set_step hc).1, (R.set_step hc).2.trans hcv, ges_step hc hcg⟩
      · rcases hT.t3 with ⟨hM0, hMi, ⟨hMh, hhB⟩ | hMw⟩ | ⟨c, hc, hcp, hg⟩ | ⟨c, hc, hcp, hg⟩ | hno
        · right; left
          obtain ⟨c, hc, hcv, -⟩ := hT.t4 h hhB
          exact ⟨c, (R.set_step hc).1, (R.set_step hc).2.trans hcv,
            end_here hn hM0 hMi hS hc (hcv.trans hMh.symm)⟩
        · right; right; left
          obtain ⟨c, hc1, hcp, hg⟩ := end_there hn hM0 hMi hS
          exact ⟨c, hc1, hcp.trans hMw, hg⟩
        · right; left
          exact ⟨c, (R.set_step hc).1, (R.set_step hc).2.trans hcp, gts_step hc hg⟩
        · right; right; left
          exact ⟨c, (R.set_step hc).1, (R.set_step hc).2.trans hcp, gts_step hc hg⟩
        · right; right; right
          intro c hc1 he1
          obtain ⟨h0, he0, -⟩ := frozen_step hS hc1 he1
          exact hno c h0 he0

/-! ## Routes -/

variable (R)

/-- The node the settled agent of `v` points to (`v` itself if `v` has no settled agent). -/
noncomputable def ptr (t : ℕ) (v : Fin n) : Fin n :=
  if h : ∃ c, R.IsSet t c ∧ R.pos t c = v then nb R.G v (R.rc t (Classical.choose h)).last else v

/-- The `last`-route from `v`. -/
noncomputable def route (t : ℕ) (v : Fin n) (j : ℕ) : Fin n := (R.ptr t)^[j] v

/-- A node holding a leader. -/
def HasL (t : ℕ) (u : Fin n) : Prop := ∃ b, R.pos t b = u ∧ (R.rc t b).mode = .L

/-- A node holding a settled agent. -/
def SetN (t : ℕ) (u : Fin n) : Prop := ∃ c, R.IsSet t c ∧ R.pos t c = u

/-- A node with a strongest leader. -/
def HasA (t : ℕ) (u : Fin n) : Prop := ∃ l, amaxL (R.nodeE t u) = some l

variable {R}

/-- The pointer of the node of a settled agent `c` is the neighbour of that node along `c`'s `last`
port.  Used to unfold `ptr` in the route lemmas (`route_step`, `route_stepA`, `route_amax`) and
in `AsvlChase` and `AsvlStage`. -/
theorem ptr_eq {t : ℕ} {c : Fin k} (hc : R.IsSet t c) :
    R.ptr t (R.pos t c) = nb R.G (R.pos t c) (R.rc t c).last := by
  have h : ∃ c', R.IsSet t c' ∧ R.pos t c' = R.pos t c := ⟨c, hc, rfl⟩
  unfold ptr
  rw [dif_pos h]
  have := Classical.choose_spec h
  rw [R.uniq t _ c this.1 hc this.2]

/-- One more step of the `last`-route applies `ptr` to the node reached so far.  Used to unfold
routes step by step in `route_amax` and in `AsvlChase` and `AsvlStage`. -/
theorem route_succ (t : ℕ) (v : Fin n) (j : ℕ) :
    R.route t v (j + 1) = R.ptr t (R.route t v j) := by
  unfold route; rw [Function.iterate_succ_apply']

/-- The `last`-route makes no step at index `0`: it is still at its start node `v` (by `rfl`).  Used
in `AsvlChase`. -/
theorem route_zero (t : ℕ) (v : Fin n) : R.route t v 0 = v := rfl

/-- Routes compose: following `j + m` steps equals following `j` steps from `v`, then `m` more
steps.  Used in the periodicity argument of `route_amax` and in `AsvlStage`. -/
theorem route_add (t : ℕ) (v : Fin n) (j m : ℕ) :
    R.route t v (j + m) = R.route t (R.route t v j) m := by
  unfold route; rw [add_comm, Function.iterate_add_apply]

/-- One step of a route through a settled node without a leader: the next node holds a settled
agent at least as strong (C1). -/
theorem route_step (hn : 2 ≤ n) {t : ℕ} {c : Fin k} (hc : R.IsSet t c)
    (hnoL : ¬ R.HasL t (R.pos t c)) (hnoL' : ¬ R.HasL t (R.ptr t (R.pos t c))) :
    ∃ c', R.IsSet t c' ∧ R.pos t c' = R.ptr t (R.pos t c) ∧ StrLe (R.rc t c) (R.rc t c') := by
  rcases (R.core_all hn t).c1 c hc with ⟨b, hb, hbp, -⟩ | ⟨b, hbp, hbZ, hbs⟩
  · exact absurd ⟨b, hbp, hb⟩ hnoL
  · rw [ptr_eq hc] at hnoL' ⊢
    have hbS : R.IsSet t b := by
      unfold IsSet
      cases hm : (R.rc t b).mode with
      | L => exact absurd ⟨b, hbp, hm⟩ hnoL'
      | Z => exact absurd hm hbZ
      | S => rfl
    exact ⟨b, hbS, hbp, by rw [← R.sig_settled hbS]; exact hbs⟩

/-- A leader of level `i` standing with a minion of strength `(i, lab M)` makes the node have a
strongest leader. -/
theorem hasA_of_minion (hn : 2 ≤ n) {t : ℕ} {M c : Fin k} {i : ℕ} (hM0 : (R.rc t M).mode = .L)
    (hc : R.IsSet t c) (hcp : R.pos t c = R.pos t M) (hce : R.EqS M i (R.rc t c))
    (hMi : (R.rc t M).lv = i) : R.HasA t (R.pos t c) := by
  by_contra hno
  have hnone : amaxL (R.nodeE t (R.pos t c)) = none := by
    unfold HasA at hno; push_neg at hno
    cases h : amaxL (R.nodeE t (R.pos t c)) with
    | none => rfl
    | some l => exact absurd h (hno l)
  have hmax := R.settled_max (R.core_all hn t).c2 hc hnone
  have hMmax : ∀ y, R.pos t y = R.pos t M → StrLe (R.sig t y) (R.sig t M) := by
    intro y hy
    refine strLe_trans (hmax y (by rw [hy, hcp])) ?_
    rw [R.sig_settled hc, strLe_iff, R.sig_lv, hMi, R.sig_leader_L hM0, hce.1, hce.2]
    omega
  obtain ⟨l, hl⟩ := R.amaxL_of_leader rfl hM0 hMmax
  rw [← hcp, hnone] at hl; cases hl

/-- One step of a route through a settled node without a strongest leader, into a node without
one: the next node holds a settled agent at least as strong. -/
theorem route_stepA (hn : 2 ≤ n) {t : ℕ} {c : Fin k} (hc : R.IsSet t c)
    (hnoA : ¬ R.HasA t (R.pos t c)) (hnoA' : ¬ R.HasA t (R.ptr t (R.pos t c))) :
    ∃ c', R.IsSet t c' ∧ R.pos t c' = R.ptr t (R.pos t c) ∧ StrLe (R.rc t c) (R.rc t c') := by
  have hC2 := (R.core_all hn t).c2
  have none_of : ∀ u, ¬ R.HasA t u → amaxL (R.nodeE t u) = none := by
    intro u hu
    cases h : amaxL (R.nodeE t u) with
    | none => rfl
    | some l => exact absurd ⟨l, h⟩ hu
  rcases (R.core_all hn t).c1 c hc with ⟨b, hb, hbp, hbl, hbd, -⟩ | ⟨b, hbp, hbZ, hbs⟩
  · exfalso
    have hmax := R.settled_max hC2 hc (none_of _ hnoA)
    have hbmax : ∀ y, R.pos t y = R.pos t b → StrLe (R.sig t y) (R.sig t b) := by
      intro y hy
      refine strLe_trans (hmax y (by rw [hy, hbp])) ?_
      rw [R.sig_settled hc, strLe_iff, hbl, hbd]; omega
    obtain ⟨l, hl⟩ := R.amaxL_of_leader rfl hb hbmax
    exact hnoA ⟨l, by rw [← hbp]; exact hl⟩
  · rw [ptr_eq hc] at hnoA' ⊢
    cases hm : (R.rc t b).mode with
    | S => exact ⟨b, hm, hbp, by rw [← R.sig_settled hm]; exact hbs⟩
    | Z => exact absurd hm hbZ
    | L =>
      have hnone := none_of _ hnoA'
      by_cases hset : ∃ s, R.IsSet t s ∧ R.pos t s = R.pos t b
      · obtain ⟨s, hs, hsp⟩ := hset
        have hmax := R.settled_max hC2 hs (by rw [hsp, hbp]; exact hnone)
        refine ⟨s, hs, hsp.trans hbp, ?_⟩
        rw [← R.sig_settled hs]
        exact strLe_trans hbs (hmax b hsp.symm)
      · push_neg at hset
        obtain ⟨l, hl⟩ := R.v1 hC2 rfl hm (fun c' hc' hcs => hset c' hcs hc')
        rw [hbp, hnone] at hl; cases hl

/-- **The route lemma**: from a node holding a settled agent or a strongest leader, the
`last`-route reaches a node with a strongest leader within `k` steps. -/
theorem route_amax (hn : 2 ≤ n) (t : ℕ) {v : Fin n} (hv : R.SetN t v ∨ R.HasA t v) :
    ∃ j, j ≤ k ∧ R.HasA t (R.route t v j) := by
  by_contra H
  push_neg at H
  -- every route node up to `k` holds a settled agent
  have hset : ∀ j, j ≤ k → R.SetN t (R.route t v j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rcases hv with hv | hv
      · exact hv
      · exact absurd hv (H 0 (Nat.zero_le _))
    | succ j ih =>
      intro hj
      obtain ⟨c, hc, hcp⟩ := ih (by omega)
      obtain ⟨c', hc', hc'p, -⟩ := route_stepA hn hc (by rw [hcp]; exact H j (by omega))
        (by rw [hcp, ← route_succ]; exact H (j + 1) hj)
      exact ⟨c', hc', by rw [hc'p, hcp, route_succ]⟩
  -- strengths do not decrease along the route
  have hstep : ∀ j, j + 1 ≤ k → ∀ c c', R.IsSet t c → R.pos t c = R.route t v j →
      R.IsSet t c' → R.pos t c' = R.route t v (j + 1) → StrLe (R.rc t c) (R.rc t c') := by
    intro j hj c c' hc hcp hc' hc'p
    obtain ⟨d, hd, hdp, hs⟩ := route_stepA hn hc (by rw [hcp]; exact H j (by omega))
      (by rw [hcp, ← route_succ]; exact H (j + 1) hj)
    have : d = c' := R.uniq t d c' hd hc' (by rw [hdp, hc'p, hcp, route_succ])
    rw [← this]; exact hs
  have hchain : ∀ m j, j + m ≤ k → ∀ c c', R.IsSet t c → R.pos t c = R.route t v j →
      R.IsSet t c' → R.pos t c' = R.route t v (j + m) → StrLe (R.rc t c) (R.rc t c') := by
    intro m
    induction m with
    | zero =>
      intro j _ c c' hc hcp hc' hc'p
      have : c = c' := R.uniq t c c' hc hc' (by rw [hcp, hc'p]; rfl)
      rw [this]; exact strLe_refl _
    | succ m ih =>
      intro j hj c c' hc hcp hc' hc'p
      obtain ⟨d, hd, hdp⟩ := hset (j + m) (by omega)
      exact strLe_trans (ih j (by omega) c d hc hcp hd hdp)
        (hstep (j + m) (by omega) d c' hd hdp hc' (by rw [hc'p]; rfl))
  -- pigeonhole: two route positions `a < b ≤ k` on one node
  obtain ⟨a, b, hab, hbk, hrab⟩ : ∃ a b, a < b ∧ b ≤ k ∧ R.route t v a = R.route t v b := by
    let f : Fin (k + 1) → Fin k := fun j => Classical.choose (hset j.val (by omega))
    have hf : ∀ j : Fin (k + 1), R.IsSet t (f j) ∧ R.pos t (f j) = R.route t v j.val :=
      fun j => Classical.choose_spec (hset j.val (by omega))
    have hni : ¬ Function.Injective f := by
      intro hinj
      have := Fintype.card_le_of_injective f hinj
      simp at this
    obtain ⟨x, y, hxy, hne⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
      unfold Function.Injective at hni; push_neg at hni; exact hni
    have hr : R.route t v x.val = R.route t v y.val := by
      rw [← (hf x).2, ← (hf y).2, hxy]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨x.val, y.val, h, by omega, hr⟩
    · exact ⟨y.val, x.val, h, by omega, hr.symm⟩
  -- the strength `σ = (i, lab M)` of the node of position `a`
  obtain ⟨ca, hca, hcap⟩ := hset a (by omega)
  obtain ⟨M, hM⟩ := R.leader_lab t ca hca
  set i := (R.rc t ca).lv
  -- every position in `[a, b]` holds a minion of strength `σ`
  have heq : ∀ j, a ≤ j → j ≤ b → ∀ c, R.IsSet t c → R.pos t c = R.route t v j →
      R.EqS M i (R.rc t c) := by
    intro j hja hjb c hc hcp
    have h1 := hchain (j - a) a (by omega) ca c hca hcap hc (by rw [hcp]; congr 1; omega)
    have h2 := hchain (b - j) j (by omega) c ca hc hcp hca (by rw [hcap, hrab]; congr 1; omega)
    rw [strLe_iff] at h1 h2
    exact ⟨by omega, by omega⟩
  -- periodicity
  have hper : ∀ j, a ≤ j → ∃ j0, a ≤ j0 ∧ j0 < b ∧ R.route t v j = R.route t v j0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hja
      by_cases hjb : j < b
      · exact ⟨j, hja, hjb, rfl⟩
      · have hj : j = b + (j - b) := by omega
        have hr : R.route t v j = R.route t v (a + (j - b)) := by
          rw [hj, route_add, ← hrab, ← route_add]; congr 1; omega
        obtain ⟨j0, h1, h2, h3⟩ := ih (a + (j - b)) (by omega) (by omega)
        exact ⟨j0, h1, h2, hr.trans h3⟩
  have hcyc : ∀ j, a ≤ j → ∃ c, R.IsSet t c ∧ R.pos t c = R.route t v j ∧ R.EqS M i (R.rc t c) := by
    intro j hja
    obtain ⟨j0, h1, h2, h3⟩ := hper j hja
    obtain ⟨c, hc, hcp⟩ := hset j0 (by omega)
    exact ⟨c, hc, by rw [hcp, h3], heq j0 h1 h2.le c hc hcp⟩
  -- the rotor structure of the level
  obtain ⟨B, h, hT⟩ := tree_exists hn M i t
  have hnext : ∀ j, a ≤ j → R.route t v (j + 1) =
      nb R.G (R.route t v j) (B.rho R.G (R.route t v j)) := by
    intro j hja
    obtain ⟨c, hc, hcp, hce⟩ := hcyc j hja
    rw [route_succ, ← hcp, ptr_eq hc, (hT.t1 c hc hce).2]
  have hreach : ∀ x, Relation.ReflTransGen (B.Step R.G h) x h →
      (∃ j, a ≤ j ∧ x = R.route t v j) → ∃ j, a ≤ j ∧ h = R.route t v j := by
    intro x hx
    refine Relation.ReflTransGen.head_induction_on hx ?_ ?_
    · exact id
    · intro x' y hxy _ ih hj
      obtain ⟨j, hja, rfl⟩ := hj
      obtain ⟨-, -, hy⟩ := hxy
      exact ih ⟨j + 1, by omega, by rw [hy, hnext j hja]⟩
  obtain ⟨c0, hc0, hc0p, hc0e⟩ := hcyc a le_rfl
  have hatr : R.route t v a ∈ B.tr := by rw [← hc0p]; exact (hT.t1 c0 hc0 hc0e).1
  obtain ⟨jh, hjha, hhj⟩ := hreach _ (hT.t2 _ hatr) ⟨a, le_rfl, rfl⟩
  obtain ⟨j0, hj0a, hj0b, hj0⟩ := hper jh hjha
  rw [hj0] at hhj
  have hnh : nb R.G h (B.rho R.G h) = R.route t v (j0 + 1) := by
    rw [hhj, hnext j0 hj0a]
  rcases hT.t3 with ⟨hM0, hMi, ⟨hMh, -⟩ | hMw⟩ | ⟨c, hc, hcp, hg⟩ | ⟨c, hc, hcp, hg⟩ | hno
  · obtain ⟨c', hc', hc'p, hc'e⟩ := hcyc j0 hj0a
    exact H j0 (by omega) (by rw [← hc'p]; exact hasA_of_minion hn hM0 hc' (by rw [hc'p, ← hhj, hMh]) hc'e hMi)
  · obtain ⟨c', hc', hc'p, hc'e⟩ := hcyc (j0 + 1) (by omega)
    exact H (j0 + 1) (by omega)
      (by rw [← hc'p]; exact hasA_of_minion hn hM0 hc' (by rw [hc'p, ← hnh, hMw]) hc'e hMi)
  · obtain ⟨c', hc', hc'p, hc'e⟩ := hcyc j0 hj0a
    have : c = c' := R.uniq t c c' hc hc' (by rw [hcp, hc'p, hhj])
    subst this
    exact not_gts_eqs hg hc'e
  · obtain ⟨c', hc', hc'p, hc'e⟩ := hcyc (j0 + 1) (by omega)
    have : c = c' := R.uniq t c c' hc hc' (by rw [hcp, hc'p, hnh])
    subst this
    exact not_gts_eqs hg hc'e
  · exact hno c0 hc0 hc0e

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
