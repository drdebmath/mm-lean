module

public import MobilityMatters.Survey.Dispersion.AsvlCases

@[expose] public section

/-!
# Asvl: the core invariant (layer 4) — 11 Nov 2026

`proof/dispersion-next-rows.md` §9.6–9.7.  This file, first part: strengths of the agents of a
node, the strongest agent (`exists_max`), every node has a port when `n ≥ 2` (`deg_pos`), the
settled record of a node (`settledOf_node`).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv nb_back padj_nb)

namespace ARun

variable {n D k : ℕ} (R : ARun n D k)

/-- The strength of an agent, as the rule reads it. -/
def sig (t : ℕ) (a : Fin k) : Rec := (eff (R.lab a, R.rc t a)).2

theorem sig_lv (t : ℕ) (a : Fin k) : (R.sig t a).lv = (R.rc t a).lv := eff_pair_lv _ _

theorem sig_mode (t : ℕ) (a : Fin k) : (R.sig t a).mode = (R.rc t a).mode :=
  eff_mode (R.lab a, R.rc t a)

theorem sig_leader_L {t : ℕ} {a : Fin k} (h : (R.rc t a).mode = .L) :
    (R.sig t a).leader = R.lab a := by
  unfold sig eff; simp [h]

theorem sig_notL {t : ℕ} {a : Fin k} (h : (R.rc t a).mode ≠ .L) : R.sig t a = R.rc t a := by
  unfold sig eff; simp [h]

theorem sig_leader_lt (t : ℕ) (a : Fin k) : (R.sig t a).leader < k := by
  by_cases h : (R.rc t a).mode = .L
  · rw [R.sig_leader_L h]; exact R.hlabk a
  · rw [R.sig_notL h]; exact (R.fields t a).1

/-- The key of a strength: lexicographic order on `(lv, leader)` with `leader < k`. -/
def key (t : ℕ) (a : Fin k) : ℕ := (R.sig t a).lv * k + (R.sig t a).leader

theorem strLe_of_key {t : ℕ} {a b : Fin k} (h : R.key t a ≤ R.key t b) :
    StrLe (R.sig t a) (R.sig t b) := by
  rw [strLe_iff]
  unfold key at h
  have ha := R.sig_leader_lt t a
  have hb := R.sig_leader_lt t b
  rcases Nat.lt_trichotomy (R.sig t a).lv (R.sig t b).lv with hl | hl | hl
  · exact Or.inl hl
  · right; refine ⟨hl, ?_⟩; rw [hl] at h; omega
  · exfalso
    have : (R.sig t b).lv * k + k ≤ (R.sig t a).lv * k := by
      have := Nat.mul_le_mul_right k (show (R.sig t b).lv + 1 ≤ (R.sig t a).lv by omega)
      linarith
    omega

/-- **A strongest agent of a node.** -/
theorem exists_max {t : ℕ} {u : Fin n} (hne : ∃ a, R.pos t a = u) :
    ∃ x, R.pos t x = u ∧ ∀ y, R.pos t y = u → StrLe (R.sig t y) (R.sig t x) := by
  let S := Finset.univ.filter (fun a => R.pos t a = u)
  obtain ⟨a, ha⟩ := hne
  have hS : S.Nonempty := ⟨a, by simp [S, ha]⟩
  obtain ⟨x, hx, hmax⟩ := S.exists_max_image (R.key t) hS
  refine ⟨x, by simpa [S] using hx, fun y hy => R.strLe_of_key (hmax y (by simp [S, hy]))⟩

/-- The agents of a node, as the rule reads them, are the strengths of its agents. -/
theorem mem_nodeE_sig {t : ℕ} {u : Fin n} {x : ℕ × Rec} :
    x ∈ R.nodeE t u ↔ ∃ a, R.pos t a = u ∧ x = (R.lab a, R.sig t a) := by
  rw [R.mem_nodeE]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

/-- When `n ≥ 2`, every node has a port. -/
theorem deg_pos (hn : 2 ≤ n) (v : Fin n) : 0 < R.G.degree v := by
  obtain ⟨u, hu⟩ : ∃ u : Fin n, u ≠ v := by
    by_cases h : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [Fin.ext_iff] at h'; simp at h'; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by rw [Fin.ext_iff] at h'; simp at h'; omega⟩
  have hr := R.hconn v u
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨w, hvw, -⟩
  · exact absurd h.symm hu
  · obtain ⟨q, hq, -⟩ := padj_nb hvw
    omega

/-- The settled record a node shows is the record of its settled agent. -/
theorem settledOf_node {t : ℕ} {a : Fin k} (ha : R.IsSet t a) :
    settledOf (R.nodeE t (R.pos t a)) = some (R.rc t a) := by
  have hex : ∃ x ∈ R.nodeE t (R.pos t a), x.2.mode = .S :=
    ⟨eff (R.lab a, R.rc t a), (R.mem_nodeE).2 ⟨a, rfl, rfl⟩, by rw [eff_mode]; exact ha⟩
  unfold settledOf
  rw [dif_pos hex]
  obtain ⟨hm, hs⟩ := Classical.choose_spec hex
  obtain ⟨b, hb, hbe⟩ := (R.mem_nodeE).1 hm
  rw [← hbe] at hs ⊢
  rw [eff_mode] at hs
  have := R.uniq t b a hs ha hb
  subst this
  congr 1
  rw [eff_settled (x := (R.lab b, R.rc t b)) hs]

theorem settledOf_node_none {t : ℕ} {u : Fin n} (h : ∀ a, R.pos t a = u → ¬ R.IsSet t a) :
    settledOf (R.nodeE t u) = none := by
  unfold settledOf
  rw [dif_neg]
  rintro ⟨x, hx, hs⟩
  obtain ⟨a, ha, rfl⟩ := (R.mem_nodeE).1 hx
  rw [eff_mode] at hs
  exact h a ha hs

theorem card_nodeE {t : ℕ} {u : Fin n} {a b : Fin k} (hab : a ≠ b) (ha : R.pos t a = u)
    (hb : R.pos t b = u) : 2 ≤ Multiset.card (R.nodeE t u) := by
  unfold nodeE
  rw [Multiset.card_map, Multiset.card_map, Finset.card_val]
  have : ({a, b} : Finset (Fin k)) ⊆ Finset.univ.filter (fun c => R.pos t c = u) := by
    intro c hc; simp at hc; rcases hc with rfl | rfl <;> simp [ha, hb]
  have h2 := Finset.card_le_card this
  rw [Finset.card_pair hab] at h2
  exact h2

/-! ## Covered nodes, V1, settled-max -/

/-- Node `u` holds a leader or a settled agent of strength `≥ X`. -/
def Covered (t : ℕ) (u : Fin n) (X : Rec) : Prop :=
  ∃ b, R.pos t b = u ∧ (R.rc t b).mode ≠ .Z ∧ StrLe X (R.sig t b)

/-- **C2**: every zombie stands on a node covering its strength. -/
def C2 (t : ℕ) : Prop := ∀ z, (R.rc t z).mode = .Z → R.Covered t (R.pos t z) (R.sig t z)

theorem amaxL_of_leader {t : ℕ} {u : Fin n} {x : Fin k} (hx : R.pos t x = u)
    (hL : (R.rc t x).mode = .L) (hmax : ∀ y, R.pos t y = u → StrLe (R.sig t y) (R.sig t x)) :
    ∃ l, amaxL (R.nodeE t u) = some l := by
  unfold amaxL
  rw [dif_pos]
  · exact ⟨_, rfl⟩
  · refine ⟨(R.lab x, R.sig t x), (R.mem_nodeE_sig).2 ⟨x, hx, rfl⟩, by rw [R.sig_mode]; exact hL, ?_⟩
    intro y hy
    obtain ⟨c, hc, rfl⟩ := (R.mem_nodeE_sig).1 hy
    exact hmax c hc

/-- The strongest leader of a node is an agent of the node, stronger than every agent there. -/
theorem amax_agent {t : ℕ} {u : Fin n} {l : ℕ × Rec} (hl : amaxL (R.nodeE t u) = some l) :
    ∃ L, R.pos t L = u ∧ l = (R.lab L, R.sig t L) ∧ (R.rc t L).mode = .L ∧
      ∀ y, R.pos t y = u → StrLe (R.sig t y) (R.sig t L) := by
  obtain ⟨hm, hmode, hmax⟩ := amaxL_spec hl
  obtain ⟨L, hL, rfl⟩ := (R.mem_nodeE_sig).1 hm
  refine ⟨L, hL, rfl, by rw [← R.sig_mode]; exact hmode, fun y hy => ?_⟩
  exact hmax _ ((R.mem_nodeE_sig).2 ⟨y, hy, rfl⟩)

/-- **V1**: a node with a leader and no settled agent has a strongest leader. -/
theorem v1 {t : ℕ} (hC2 : R.C2 t) {u : Fin n} {a : Fin k} (ha : R.pos t a = u)
    (haL : (R.rc t a).mode = .L) (hno : ∀ c, R.pos t c = u → ¬ R.IsSet t c) :
    ∃ l, amaxL (R.nodeE t u) = some l := by
  obtain ⟨x, hx, hmax⟩ := R.exists_max ⟨a, ha⟩
  rcases hxm : (R.rc t x).mode with _ | _ | _
  · exact R.amaxL_of_leader hx hxm hmax
  · obtain ⟨b, hb, hbZ, hxb⟩ := hC2 x hxm
    rw [hx] at hb
    have hbL : (R.rc t b).mode = .L := by
      rcases hbm : (R.rc t b).mode with _ | _ | _
      · rfl
      · exact absurd hbm hbZ
      · exact absurd hbm (hno b hb)
    exact R.amaxL_of_leader hb hbL (fun y hy => strLe_trans (hmax y hy) hxb)
  · exact absurd hxm (hno x hx)

/-- **Settled-max**: on a node with a settled agent and no strongest leader, the settled agent is
at least as strong as every agent of the node. -/
theorem settled_max {t : ℕ} (hC2 : R.C2 t) {c : Fin k} (hc : R.IsSet t c)
    (hnone : amaxL (R.nodeE t (R.pos t c)) = none) :
    ∀ y, R.pos t y = R.pos t c → StrLe (R.sig t y) (R.sig t c) := by
  obtain ⟨x, hx, hmax⟩ := R.exists_max ⟨c, rfl⟩
  have hnoL : ∀ b, R.pos t b = R.pos t c → (R.rc t b).mode = .L →
      (∀ y, R.pos t y = R.pos t c → StrLe (R.sig t y) (R.sig t b)) → False := by
    intro b hb hbL hbmax
    obtain ⟨l, hl⟩ := R.amaxL_of_leader hb hbL hbmax
    rw [hnone] at hl; cases hl
  rcases hxm : (R.rc t x).mode with _ | _ | _
  · exact absurd (hnoL x hx hxm hmax) id
  · obtain ⟨b, hb, hbZ, hxb⟩ := hC2 x hxm
    rw [hx] at hb
    rcases hbm : (R.rc t b).mode with _ | _ | _
    · exact absurd (hnoL b hb hbm (fun y hy => strLe_trans (hmax y hy) hxb)) id
    · exact absurd hbm hbZ
    · have := R.uniq t b c hbm hc hb
      subst this
      exact fun y hy => strLe_trans (hmax y hy) hxb
  · have := R.uniq t x c hxm hc hx
    subst this
    exact hmax

/-! ## Node persistence -/

theorem allE_node (t : ℕ) (a : Fin k) :
    eff (R.lab a, R.rc t a) ::ₘ (obsA R.lab (R.pos t) (R.rc t) a).map eff =
      R.nodeE t (R.pos t a) := (R.allE_def t a).trans (R.allE_eq t a)

theorem sig_settled {t : ℕ} {c : Fin k} (hc : R.IsSet t c) : R.sig t c = R.rc t c := by
  unfold sig; rw [eff_settled (x := (R.lab c, R.rc t c)) hc]

/-- A settled agent on a node with a strongest leader and two agents takes that leader's new
strength (as a minion or by capture). -/
theorem set_next {t : ℕ} {c : Fin k} (hc : R.IsSet t c) {l : ℕ × Rec}
    (hl : amaxL (R.nodeE t (R.pos t c)) = some l)
    (h2 : 2 ≤ Multiset.card (R.nodeE t (R.pos t c))) :
    (R.rc (t + 1) c).lv = newLv l (R.nodeE t (R.pos t c)) ∧
      (R.rc (t + 1) c).leader = l.2.leader := by
  have he := eff_settled (x := (R.lab c, R.rc t c)) hc
  rw [R.rc_succ]
  rw [← R.allE_node] at hl h2 ⊢
  have hS : (eff (R.lab c, R.rc t c)).2.mode = .S := by rw [eff_mode]; exact hc
  by_cases hm : (eff (R.lab c, R.rc t c)).2.lv = newLv l (eff (R.lab c, R.rc t c) ::ₘ
      (obsA R.lab (R.pos t) (R.rc t) c).map eff) ∧ (eff (R.lab c, R.rc t c)).2.leader = l.2.leader
  · obtain ⟨h1, h2', -⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos t c))
      (arr := IDDFS.rv R.G (R.pos t c)) hS hl h2 hm
    exact ⟨h1.trans hm.1, h2'.trans hm.2⟩
  · obtain ⟨h1, h2', -⟩ := ruleCore_settled_capture (deg := R.G.degree (R.pos t c))
      (arr := IDDFS.rv R.G (R.pos t c)) hS hl h2 hm
    exact ⟨h1, h2'⟩

/-- The strongest leader of a node with no settled agent stays where it is. -/
theorem amax_stays {t : ℕ} {L : Fin k} (hLm : (R.rc t L).mode = .L)
    (hl : amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L))
    (hno : ∀ c, R.pos t c = R.pos t L → ¬ R.IsSet t c) : R.pos (t + 1) L = R.pos t L := by
  have hLS : ¬ R.IsSet t L := by unfold IsSet; rw [hLm]; decide
  rw [(R.hstep t L).1, R.move_eq hLS]
  unfold moveOf
  rw [hl, R.settledOf_node_none hno]
  rfl

/-- The strongest leader keeps its mode and its strength only grows. -/
theorem amax_sig {t : ℕ} {L : Fin k} (hl : amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L)) :
    (R.rc (t + 1) L).mode = .L ∧ StrLe (R.sig t L) (R.sig (t + 1) L) := by
  have hl' : amaxL (R.allE t L) = some (eff (R.lab L, R.rc t L)) := by rw [R.allE_eq]; exact hl
  obtain ⟨h1, h2⟩ := R.amax_next hl'
  refine ⟨h1, ?_⟩
  have hL : (R.rc t L).mode = .L := R.amax_mode hl' rfl
  rw [strLe_iff, R.sig_lv, R.sig_lv, R.sig_leader_L hL, R.sig_leader_L h1, h2]
  have := le_newLv (eff (R.lab L, R.rc t L)) (R.allE t L)
  rw [eff_pair_lv] at this
  omega

/-- **Node persistence (NP)**: a covered node stays covered. -/
theorem np {t : ℕ} (hC2 : R.C2 t) {u : Fin n} {X : Rec} (h : R.Covered t u X) :
    R.Covered (t + 1) u X := by
  obtain ⟨b, hbu, hbZ, hXb⟩ := h
  by_cases hbS : R.IsSet t b
  · obtain ⟨h1, h2⟩ := R.set_step hbS
    refine ⟨b, h2.trans hbu, by unfold IsSet at h1; rw [h1]; decide, strLe_trans hXb ?_⟩
    rw [R.sig_settled hbS, R.sig_settled h1]; exact R.set_strength_mono hbS
  have hbL : (R.rc t b).mode = .L := by
    rcases hbm : (R.rc t b).mode with _ | _ | _
    · rfl
    · exact absurd hbm hbZ
    · exact absurd hbm hbS
  by_cases hcs : ∃ c, R.pos t c = u ∧ R.IsSet t c
  · obtain ⟨c, hcu, hc⟩ := hcs
    obtain ⟨h1, h2⟩ := R.set_step hc
    have hcb : c ≠ b := fun h => hbS (h ▸ hc)
    refine ⟨c, h2.trans hcu, by unfold IsSet at h1; rw [h1]; decide, ?_⟩
    rcases hl : amaxL (R.nodeE t (R.pos t c)) with _ | l
    · have := R.settled_max hC2 hc hl b (hbu.trans hcu.symm)
      exact strLe_trans hXb (strLe_trans this (by
        rw [R.sig_settled hc, R.sig_settled h1]; exact R.set_strength_mono hc))
    · obtain ⟨L, hLu, rfl, hLm, hLmax⟩ := R.amax_agent hl
      have h2c := R.card_nodeE hcb rfl (hbu.trans hcu.symm)
      obtain ⟨hlv, hld⟩ := R.set_next hc hl h2c
      have hbL' := hLmax b (hbu.trans hcu.symm)
      refine strLe_trans hXb (strLe_trans hbL' ?_)
      rw [R.sig_settled h1, strLe_iff, hlv, hld]
      have := le_newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t c))
      simp only at this ⊢
      omega
  · push Not at hcs
    obtain ⟨l, hl⟩ := R.v1 hC2 hbu hbL (fun c hc => hcs c hc)
    obtain ⟨L, hLu, rfl, hLm, hLmax⟩ := R.amax_agent hl
    rw [← hLu] at hl
    have hstay := R.amax_stays hLm hl (fun c hc => hcs c (hc.trans hLu))
    obtain ⟨h1, h2⟩ := R.amax_sig hl
    exact ⟨L, hstay.trans hLu, by rw [h1]; decide,
      strLe_trans hXb (strLe_trans (hLmax b hbu) h2)⟩

/-! ## The moves -/

theorem moveOf_amax_noS {deg : ℕ} {all : Multiset (ℕ × Rec)} {l : ℕ × Rec}
    (hl : amaxL all = some l) (hs : settledOf all = none) : moveOf deg all = none := by
  unfold moveOf; rw [hl, hs]

theorem moveOf_amax_S {deg : ℕ} {all : Multiset (ℕ × Rec)} {l : ℕ × Rec} {s : Rec}
    (hl : amaxL all = some l) (hs : settledOf all = some s) (h2 : 2 ≤ Multiset.card all) :
    moveOf deg all = groupMove deg l.2 (newLv l all) (portOf l.2) s := by
  unfold moveOf; rw [hl, hs]; simp [h2]

theorem moveOf_noamax_S {deg : ℕ} {all : Multiset (ℕ × Rec)} {s : Rec}
    (hl : amaxL all = none) (hs : settledOf all = some s) :
    moveOf deg all = none ∨ moveOf deg all = some s.last := by
  unfold moveOf; rw [hl, hs]; dsimp only
  split_ifs
  · unfold zombieMove; split_ifs <;> simp
  · exact Or.inl rfl

theorem groupMove_cases (deg : ℕ) (l : Rec) (lv' p : ℕ) (s : Rec) :
    groupMove deg l lv' p s = none ∨ groupMove deg l lv' p s = some p ∨
      groupMove deg l lv' p s = some ((p + 1) % deg) := by
  unfold groupMove; split_ifs <;> simp

theorem portOf_of_pin {r : Rec} {p : ℕ} (h : r.pin = some p) : portOf r = p := by
  unfold portOf; rw [h]; rfl

theorem portOf_of_port {r : Rec} {p : ℕ} (h1 : r.pin = none) (h2 : r.port = some p) :
    portOf r = p := by
  unfold portOf; rw [h1, h2]; rfl

theorem portOf_eff (x : ℕ × Rec) : portOf (eff x).2 = portOf x.2 := by
  unfold eff; split <;> rfl

theorem pin_next (t : ℕ) (a : Fin k) :
    (R.rc (t + 1) a).pin = (outA R.G R.lab (R.pos t) (R.rc t) a).2.map (rv R.G (R.pos t a)) := by
  rw [R.rc_succ]; exact ruleCore_pin

/-- The core invariant. -/
structure Core (t : ℕ) : Prop where
  c1 : ∀ a, R.IsSet t a →
    (∃ b, (R.rc t b).mode = .L ∧ R.pos t b = R.pos t a ∧ (R.sig t b).lv = (R.rc t a).lv ∧
      (R.sig t b).leader = (R.rc t a).leader ∧ (R.rc t b).pin = none ∧
      (R.rc t b).port = some (R.rc t a).last) ∨
    R.Covered t (nb R.G (R.pos t a) (R.rc t a).last) (R.rc t a)
  c2 : R.C2 t
  c3 : ∀ a, R.IsSet t a → (R.rc t a).last < R.G.degree (R.pos t a)
  c4 : ∀ a, (R.rc t a).mode = .L → portOf (R.rc t a) < R.G.degree (R.pos t a)

/-- A leader after a round was the strongest leader of its node. -/
theorem L_amax {t : ℕ} (hC2 : R.C2 t) {a : Fin k} (h : (R.rc (t + 1) a).mode = .L) :
    amaxL (R.nodeE t (R.pos t a)) = some (R.lab a, R.sig t a) := by
  obtain ⟨haL, hc⟩ := R.L_step h
  rcases hc with ⟨hl, -⟩ | ⟨hl, -⟩
  · rw [← R.allE_eq]; exact hl
  · exfalso
    have hS : (eff (R.lab a, R.rc t a)).2.mode ≠ .S := by rw [eff_mode, haL]; decide
    have hcases := ruleCore_other_Z (deg := R.G.degree (R.pos t a))
      (arr := IDDFS.rv R.G (R.pos t a)) (me := eff (R.lab a, R.rc t a))
      (O := (obsA R.lab (R.pos t) (R.rc t) a).map eff) hS
      (fun l hl' => by rw [R.allE_def, hl] at hl'; cases hl')
      (by rw [← R.rc_succ, h]; decide)
    rw [← R.rc_succ, h] at hcases
    rcases hcases.2.2.2 with h' | ⟨-, hso⟩
    · cases h'
    · rw [R.allE_def, R.allE_eq] at hso
      have hno : ∀ c, R.pos t c = R.pos t a → ¬ R.IsSet t c := by
        intro c hc hcs
        rw [← hc, R.settledOf_node hcs] at hso; cases hso
      obtain ⟨l, hl'⟩ := R.v1 hC2 rfl haL hno
      rw [R.allE_eq] at hl; rw [hl] at hl'; cases hl'

theorem eff_eq_sig (t : ℕ) (a : Fin k) : eff (R.lab a, R.rc t a) = (R.lab a, R.sig t a) := rfl

/-- **C4 is kept.** -/
theorem c4_step {t : ℕ} (hC : R.Core t) (hn : 2 ≤ n) :
    ∀ a, (R.rc (t + 1) a).mode = .L → portOf (R.rc (t + 1) a) < R.G.degree (R.pos (t + 1) a) := by
  intro a ha
  have hl := R.L_amax hC.c2 ha
  have haL : (R.rc t a).mode = .L := (R.L_step ha).1
  have hp := hC.c4 a haL
  have hS : ¬ R.IsSet t a := by unfold IsSet; rw [haL]; decide
  obtain ⟨-, -, -, hport⟩ := ruleCore_amax_rec (deg := R.G.degree (R.pos t a))
    (arr := IDDFS.rv R.G (R.pos t a)) (me := eff (R.lab a, R.rc t a))
    (O := (obsA R.lab (R.pos t) (R.rc t) a).map eff) (by rw [R.allE_node]; exact hl) rfl
    (by rw [eff_mode]; exact haL)
  rw [← R.rc_succ] at hport
  have hpin := R.pin_next t a
  rw [R.move_eq hS] at hpin
  have hpos := (R.hstep t a).1
  rw [R.move_eq hS] at hpos
  have hpo : portOf (R.sig t a) = portOf (R.rc t a) := portOf_eff (R.lab a, R.rc t a)
  rcases hmv : moveOf (R.G.degree (R.pos t a)) (R.nodeE t (R.pos t a)) with _ | q
  · rw [hmv] at hpin hpos
    rw [portOf_of_port hpin hport, hpos, portOf_eff]; exact hp
  · rw [hmv] at hpin hpos
    have hq : q < R.G.degree (R.pos t a) := by
      by_cases hs : ∃ c, R.pos t c = R.pos t a ∧ R.IsSet t c
      · obtain ⟨c, hc, hcs⟩ := hs
        have hso := R.settledOf_node hcs
        rw [hc] at hso
        have hca : c ≠ a := fun h => hS (h ▸ hcs)
        rw [moveOf_amax_S hl hso (R.card_nodeE hca hc rfl)] at hmv
        rcases groupMove_cases (R.G.degree (R.pos t a)) (R.sig t a) _ _ (R.rc t c) with
          h | h | h <;> rw [h] at hmv <;> cases hmv
        · show portOf (R.sig t a) < _; rw [hpo]; exact hp
        · exact Nat.mod_lt _ (R.deg_pos hn _)
      · push Not at hs
        rw [moveOf_amax_noS hl (R.settledOf_node_none hs)] at hmv; cases hmv
    rw [portOf_of_pin (by rw [hpin]; rfl), hpos]
    exact (nb_back R.G _ hq).2

/-- The port of the strongest leader of a node is a port of that node. -/
theorem amax_port_lt {t : ℕ} (hC : R.Core t) {u : Fin n} {l : ℕ × Rec}
    (hl : amaxL (R.nodeE t u) = some l) : portOf l.2 < R.G.degree u := by
  obtain ⟨L, hLu, rfl, hLm, -⟩ := R.amax_agent hl
  show portOf (R.sig t L) < _
  rw [← hLu]
  have := portOf_eff (R.lab L, R.rc t L)
  unfold sig; rw [this]; exact hC.c4 L hLm

/-- **C3 is kept.** -/
theorem c3_step {t : ℕ} (hC : R.Core t) (hn : 2 ≤ n) :
    ∀ a, R.IsSet (t + 1) a → (R.rc (t + 1) a).last < R.G.degree (R.pos (t + 1) a) := by
  intro a ha
  have hdeg := R.deg_pos hn (R.pos t a)
  by_cases ha0 : R.IsSet t a
  · rw [(R.set_step ha0).2, R.rc_succ]
    have hS : (eff (R.lab a, R.rc t a)).2.mode = .S := by rw [eff_mode]; exact ha0
    have hlast : (eff (R.lab a, R.rc t a)).2.last = (R.rc t a).last := by
      rw [eff_settled (x := (R.lab a, R.rc t a)) ha0]
    have hc3 := hC.c3 a ha0
    rcases hl : amaxL (R.nodeE t (R.pos t a)) with _ | l
    · obtain ⟨-, -, h3⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t a))
        (arr := IDDFS.rv R.G (R.pos t a)) hS (Or.inl (by rw [R.allE_node]; exact hl))
      rw [h3, hlast]; exact hc3
    · have hp := R.amax_port_lt hC hl
      rw [← R.allE_node] at hl
      by_cases h2 : 2 ≤ Multiset.card (eff (R.lab a, R.rc t a) ::ₘ
          (obsA R.lab (R.pos t) (R.rc t) a).map eff)
      · by_cases hm : (eff (R.lab a, R.rc t a)).2.lv = newLv l (eff (R.lab a, R.rc t a) ::ₘ
            (obsA R.lab (R.pos t) (R.rc t) a).map eff) ∧
            (eff (R.lab a, R.rc t a)).2.leader = l.2.leader
        · obtain ⟨-, -, h3⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos t a))
            (arr := IDDFS.rv R.G (R.pos t a)) hS hl h2 hm
          rw [h3]; split_ifs
          · exact Nat.mod_lt _ hdeg
          · rw [hlast]; exact hc3
        · obtain ⟨-, -, h3⟩ := ruleCore_settled_capture (deg := R.G.degree (R.pos t a))
            (arr := IDDFS.rv R.G (R.pos t a)) hS hl h2 hm
          rw [h3]; exact hp
      · obtain ⟨-, -, h3⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t a))
          (arr := IDDFS.rv R.G (R.pos t a)) (O := (obsA R.lab (R.pos t) (R.rc t) a).map eff) hS
          (Or.inr (by omega))
        rw [h3, hlast]; exact hc3
  · obtain ⟨-, -, -, -, hp⟩ := R.settles ha0 ha
    rw [hp, R.rc_succ]
    have hS : (eff (R.lab a, R.rc t a)).2.mode ≠ .S := by rw [eff_mode]; exact ha0
    have hs : (ruleCore (R.G.degree (R.pos t a)) (IDDFS.rv R.G (R.pos t a)) (eff (R.lab a, R.rc t a))
        ((obsA R.lab (R.pos t) (R.rc t) a).map eff)).1.mode = .S := by rw [← R.rc_succ]; exact ha
    obtain ⟨l, hl, -, -, -, -, h3⟩ := ruleCore_other_S hS hs
    rw [h3]
    rw [R.allE_node] at hl
    exact R.amax_port_lt hC hl

theorem covered_mono {t : ℕ} {u : Fin n} {X Y : Rec} (hXY : StrLe X Y)
    (h : R.Covered t u Y) : R.Covered t u X := by
  obtain ⟨b, h1, h2, h3⟩ := h; exact ⟨b, h1, h2, strLe_trans hXY h3⟩

theorem strLe_refl (X : Rec) : StrLe X X := by rw [strLe_iff]; omega

/-- A zombie after a round has the strength it had before. -/
theorem zombie_next {t : ℕ} {z : Fin k} (hz : (R.rc (t + 1) z).mode = .Z) :
    StrLe (R.sig (t + 1) z) (R.sig t z) := by
  have hz0 : ¬ R.IsSet t z := by
    intro h; have := (R.set_step h).1; unfold IsSet at this; rw [hz] at this; cases this
  have hS : (eff (R.lab z, R.rc t z)).2.mode ≠ .S := by rw [eff_mode]; exact hz0
  have hnot : ∀ l, amaxL (eff (R.lab z, R.rc t z) ::ₘ (obsA R.lab (R.pos t) (R.rc t) z).map eff) =
      some l → (eff (R.lab z, R.rc t z)).1 ≠ l.1 := by
    intro l hl he
    rw [R.allE_def] at hl
    have := R.amax_self hl he
    subst this
    have := (R.amax_next hl).1
    rw [hz] at this; cases this
  obtain ⟨h1, h2, -, -⟩ := ruleCore_other_Z (deg := R.G.degree (R.pos t z))
    (arr := IDDFS.rv R.G (R.pos t z)) hS hnot (by rw [← R.rc_succ, hz]; decide)
  rw [← R.rc_succ] at h1 h2
  rw [R.sig_notL (by rw [hz]; decide), strLe_iff, h1, h2]
  unfold sig
  omega

/-- **C2 is kept.** -/
theorem c2_step {t : ℕ} (hC : R.Core t) : R.C2 (t + 1) := by
  intro z hz
  have hz0 : ¬ R.IsSet t z := by
    intro h; have := (R.set_step h).1; unfold IsSet at this; rw [hz] at this; cases this
  refine R.covered_mono (R.zombie_next hz) ?_
  rcases hl : amaxL (R.nodeE t (R.pos t z)) with _ | l
  · by_cases hcs : ∃ c, R.pos t c = R.pos t z ∧ R.IsSet t c
    · obtain ⟨c, hcz, hc⟩ := hcs
      have hmax := R.settled_max hC.c2 hc (by rw [hcz]; exact hl)
      have hzc := hmax z hcz.symm
      rw [R.sig_settled hc] at hzc hmax
      have hso := R.settledOf_node hc
      rw [hcz] at hso
      have hmv := (R.hstep t z).1
      rw [R.move_eq hz0] at hmv
      rcases moveOf_noamax_S (deg := R.G.degree (R.pos t z)) hl hso with h | h
      · rw [h] at hmv
        refine R.covered_mono hzc ?_
        rw [hmv]
        have := R.np hC.c2 (u := R.pos t z) ⟨c, hcz, by unfold IsSet at hc; rw [hc]; decide,
          by rw [R.sig_settled hc]; exact strLe_refl _⟩
        exact this
      · rw [h] at hmv
        refine R.covered_mono hzc ?_
        rw [hmv]
        rcases hC.c1 c hc with ⟨b, hbL, hbp, hblv, hbld, -, -⟩ | hcov
        · exfalso
          obtain ⟨l', hl'⟩ := R.amaxL_of_leader (u := R.pos t c) hbp hbL (fun y hy => by
            have := hmax y hy
            rw [strLe_iff] at this ⊢; rw [hblv, hbld]; exact this)
          rw [hcz, hl] at hl'; cases hl'
        · have := R.np hC.c2 hcov
          rw [hcz] at this; exact this
    · push Not at hcs
      exfalso
      rcases hzm : (R.rc t z).mode with _ | _ | _
      · obtain ⟨l', hl'⟩ := R.v1 hC.c2 rfl hzm (fun c hc => hcs c hc)
        rw [hl] at hl'; cases hl'
      · obtain ⟨b, hb, hbZ, -⟩ := hC.c2 z hzm
        rcases hbm : (R.rc t b).mode with _ | _ | _
        · obtain ⟨l', hl'⟩ := R.v1 hC.c2 hb hbm (fun c hc => hcs c hc)
          rw [hl] at hl'; cases hl'
        · exact hbZ hbm
        · exact hcs b hb hbm
      · exact hz0 hzm
  · obtain ⟨L, hLu, rfl, hLm, hLmax⟩ := R.amax_agent hl
    have hL0 : ¬ R.IsSet t L := by unfold IsSet; rw [hLm]; decide
    rw [← hLu] at hl
    obtain ⟨h1, h2⟩ := R.amax_sig hl
    have hpos := R.cohesion hz0 hL0 hLu.symm
    exact ⟨L, hpos.symm, by rw [h1]; decide, strLe_trans (hLmax z rfl) h2⟩

theorem groupMove_not_minion {deg : ℕ} {l : Rec} {lv' p : ℕ} {s : Rec}
    (h : ¬ (s.lv = lv' ∧ s.leader = l.leader)) : groupMove deg l lv' p s = none := by
  unfold groupMove; rw [if_pos h]

theorem groupMove_fwd {deg : ℕ} {l : Rec} {lv' p : ℕ} {s : Rec}
    (h : s.lv = lv' ∧ s.leader = l.leader) (hp : p = s.last) (hs : l.slot % 4 = 0) :
    groupMove deg l lv' p s = some ((p + 1) % deg) := by
  unfold groupMove; rw [if_neg (not_not.2 h), if_neg (not_not.2 hp), if_pos hs]

theorem groupMove_wait {deg : ℕ} {l : Rec} {lv' p : ℕ} {s : Rec}
    (h : s.lv = lv' ∧ s.leader = l.leader) (hp : p = s.last) (hs : ¬ l.slot % 4 = 0) :
    groupMove deg l lv' p s = none := by
  unfold groupMove; rw [if_neg (not_not.2 h), if_neg (not_not.2 hp), if_neg hs]

/-- **Everything about the strongest leader after a round.** -/
theorem amax_facts {t : ℕ} {L : Fin k}
    (hl : amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L)) :
    (R.rc (t + 1) L).mode = .L ∧
      (R.sig (t + 1) L).lv = newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t L)) ∧
      (R.sig (t + 1) L).leader = R.lab L ∧
      (R.rc (t + 1) L).port = some (portOf (R.sig t L)) ∧
      (R.rc (t + 1) L).pin =
        (moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L))).map (rv R.G (R.pos t L)) ∧
      R.pos (t + 1) L = mvA R.G (R.pos t L)
        (moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L))) := by
  have hl' : amaxL (R.allE t L) = some (eff (R.lab L, R.rc t L)) := by rw [R.allE_eq]; exact hl
  have hLm : (R.rc t L).mode = .L := R.amax_mode hl' rfl
  have hL0 : ¬ R.IsSet t L := by unfold IsSet; rw [hLm]; decide
  obtain ⟨h1, h2, -, h4⟩ := ruleCore_amax_rec (deg := R.G.degree (R.pos t L))
    (arr := IDDFS.rv R.G (R.pos t L)) (me := eff (R.lab L, R.rc t L))
    (O := (obsA R.lab (R.pos t) (R.rc t) L).map eff) (by rw [R.allE_node]; exact hl) rfl
    (by rw [eff_mode]; exact hLm)
  rw [← R.rc_succ] at h1 h2 h4
  rw [R.allE_node] at h2
  refine ⟨h1, by rw [R.sig_lv, h2]; rfl, R.sig_leader_L h1, h4, ?_, ?_⟩
  · rw [R.pin_next, R.move_eq hL0]
  · rw [(R.hstep t L).1, R.move_eq hL0]

/-- **C1 is kept.** -/
theorem c1_step {t : ℕ} (hC : R.Core t) :
    ∀ a, R.IsSet (t + 1) a →
      (∃ b, (R.rc (t + 1) b).mode = .L ∧ R.pos (t + 1) b = R.pos (t + 1) a ∧
        (R.sig (t + 1) b).lv = (R.rc (t + 1) a).lv ∧
        (R.sig (t + 1) b).leader = (R.rc (t + 1) a).leader ∧ (R.rc (t + 1) b).pin = none ∧
        (R.rc (t + 1) b).port = some (R.rc (t + 1) a).last) ∨
      R.Covered (t + 1) (nb R.G (R.pos (t + 1) a) (R.rc (t + 1) a).last) (R.rc (t + 1) a) := by
  intro a ha
  by_cases ha0 : R.IsSet t a
  · -- a was settled
    have hpa := (R.set_step ha0).2
    rw [hpa]
    have hS : (eff (R.lab a, R.rc t a)).2.mode = .S := by rw [eff_mode]; exact ha0
    have he := eff_settled (x := (R.lab a, R.rc t a)) ha0
    -- the target clause carried by node persistence, when nothing changes
    have keep : (R.rc (t + 1) a).lv = (R.rc t a).lv → (R.rc (t + 1) a).leader = (R.rc t a).leader →
        (R.rc (t + 1) a).last = (R.rc t a).last →
        R.Covered t (nb R.G (R.pos t a) (R.rc t a).last) (R.rc t a) →
        R.Covered (t + 1) (nb R.G (R.pos t a) (R.rc (t + 1) a).last) (R.rc (t + 1) a) := by
      intro h1 h2 h3 hcov
      rw [h3]
      refine R.covered_mono (by rw [strLe_iff, h1, h2]; omega) (R.np hC.c2 hcov)
    rcases hl : amaxL (R.nodeE t (R.pos t a)) with _ | l
    · obtain ⟨h1, h2, h3⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t a))
        (arr := IDDFS.rv R.G (R.pos t a)) hS (Or.inl (by rw [R.allE_node]; exact hl))
      rw [← R.rc_succ, he] at h1 h2 h3
      right
      rcases hC.c1 a ha0 with ⟨b, hbL, hbp, hblv, hbld, -, -⟩ | hcov
      · exfalso
        have hmax := R.settled_max hC.c2 ha0 hl
        obtain ⟨l', hl'⟩ := R.amaxL_of_leader hbp hbL (fun y hy => by
          have := hmax y hy
          rw [R.sig_settled ha0] at this
          rw [strLe_iff] at this ⊢; rw [hblv, hbld]; exact this)
        rw [hl] at hl'; cases hl'
      · exact keep h1 h2 h3 hcov
    · obtain ⟨L, hLu, rfl, hLm, hLmax⟩ := R.amax_agent hl
      have hlL : amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L) := by rw [hLu]; exact hl
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ := R.amax_facts hlL
      have hso := R.settledOf_node ha0
      by_cases h2 : 2 ≤ Multiset.card (R.nodeE t (R.pos t a))
      · have hmv : moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) =
            groupMove (R.G.degree (R.pos t a)) (R.sig t L)
              (newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t a))) (portOf (R.sig t L))
              (R.rc t a) := by
          rw [hLu]; exact moveOf_amax_S hl hso h2
        rw [hmv, hLu] at f5 f6
        rw [hLu] at f2
        have hl2 := hl
        rw [← R.allE_node] at hl2 h2
        by_cases hm : (R.rc t a).lv = newLv (R.lab L, R.sig t L) (R.nodeE t (R.pos t a)) ∧
            (R.rc t a).leader = (R.sig t L).leader
        · -- a minion
          have hm' : (eff (R.lab a, R.rc t a)).2.lv = newLv (R.lab L, R.sig t L)
              (eff (R.lab a, R.rc t a) ::ₘ (obsA R.lab (R.pos t) (R.rc t) a).map eff) ∧
              (eff (R.lab a, R.rc t a)).2.leader = (R.lab L, R.sig t L).2.leader := by
            rw [R.allE_node, he]; exact hm
          obtain ⟨h1, h2', h3⟩ := ruleCore_settled_minion (deg := R.G.degree (R.pos t a))
            (arr := IDDFS.rv R.G (R.pos t a)) hS hl2 h2 hm'
          rw [← R.rc_succ, he] at h1 h2' h3
          by_cases hf : portOf (R.sig t L) = (R.rc t a).last ∧ (R.sig t L).slot % 4 = 0
          · -- forward: the leader stands on the target
            have h3' : (R.rc (t + 1) a).last = (portOf (R.sig t L) + 1) % R.G.degree (R.pos t a) := by
              rw [h3]; exact if_pos hf
            right
            refine ⟨L, ?_, by rw [f1]; decide, ?_⟩
            · rw [f6, groupMove_fwd hm hf.1 hf.2, h3']; rfl
            · rw [strLe_iff, f2, f3, h1, h2', hm.1, hm.2, R.sig_leader_L hLm]; omega
          · have h3' : (R.rc (t + 1) a).last = (R.rc t a).last := by rw [h3]; exact if_neg hf
            rcases hC.c1 a ha0 with ⟨b, hbL, hbp, hblv, hbld, hbpin, hbport⟩ | hcov
            · -- the exempting leader is `L`, it waits
              have hbL' : b = L := by
                have : R.lab b = R.lab L := by
                  rw [← R.sig_leader_L hbL, hbld, hm.2, R.sig_leader_L hLm]
                exact R.hlab this
              subst hbL'
              have hpo : portOf (R.sig t b) = (R.rc t a).last := by
                rw [show portOf (R.sig t b) = portOf (R.rc t b) from portOf_eff _]
                exact portOf_of_port hbpin hbport
              have hsl : ¬ (R.sig t b).slot % 4 = 0 := fun h => hf ⟨hpo, h⟩
              have hwait := groupMove_wait (deg := R.G.degree (R.pos t a)) hm hpo hsl
              left
              refine ⟨b, f1, ?_, ?_, ?_, ?_, ?_⟩
              · rw [f6, hwait]; rfl
              · rw [f2, h1, hm.1]
              · rw [f3, h2', hm.2, R.sig_leader_L hLm]
              · rw [f5, hwait]; rfl
              · rw [f4, h3', hpo]
            · right; exact keep h1 h2' h3' hcov
        · -- a capture: `L` waits on the node
          have hm' : ¬ ((eff (R.lab a, R.rc t a)).2.lv = newLv (R.lab L, R.sig t L)
              (eff (R.lab a, R.rc t a) ::ₘ (obsA R.lab (R.pos t) (R.rc t) a).map eff) ∧
              (eff (R.lab a, R.rc t a)).2.leader = (R.lab L, R.sig t L).2.leader) := by
            rw [R.allE_node, he]; exact hm
          obtain ⟨h1, h2', h3⟩ := ruleCore_settled_capture (deg := R.G.degree (R.pos t a))
            (arr := IDDFS.rv R.G (R.pos t a)) hS hl2 h2 hm'
          rw [← R.rc_succ] at h1 h2' h3
          rw [R.allE_node] at h1
          have hstay := groupMove_not_minion (deg := R.G.degree (R.pos t a))
            (l := R.sig t L) (p := portOf (R.sig t L)) hm
          left
          refine ⟨L, f1, ?_, ?_, ?_, ?_, ?_⟩
          · rw [f6, hstay]; rfl
          · rw [f2, h1]
          · rw [f3, h2', R.sig_leader_L hLm]
          · rw [f5, hstay]; rfl
          · rw [f4, h3]
      · -- alone: nothing changes, and no exempting leader
        obtain ⟨h1, h2', h3⟩ := ruleCore_settled_plain (deg := R.G.degree (R.pos t a))
          (arr := IDDFS.rv R.G (R.pos t a)) (O := (obsA R.lab (R.pos t) (R.rc t) a).map eff) hS
          (Or.inr (by rw [R.allE_node]; omega))
        rw [← R.rc_succ, he] at h1 h2' h3
        right
        rcases hC.c1 a ha0 with ⟨b, hbL, hbp, -, -, -, -⟩ | hcov
        · exfalso
          have hba : b ≠ a := fun h => by
            subst h; unfold IsSet at ha0; rw [hbL] at ha0; cases ha0
          exact h2 (R.card_nodeE hba hbp rfl)
        · exact keep h1 h2' h3 hcov
  · -- a newly settled
    obtain ⟨l0, hl0, hso0, -, hp⟩ := R.settles ha0 ha
    rw [hp]
    have hS : (eff (R.lab a, R.rc t a)).2.mode ≠ .S := by rw [eff_mode]; exact ha0
    have hs : (ruleCore (R.G.degree (R.pos t a)) (IDDFS.rv R.G (R.pos t a))
        (eff (R.lab a, R.rc t a)) ((obsA R.lab (R.pos t) (R.rc t) a).map eff)).1.mode = .S := by
      rw [← R.rc_succ]; exact ha
    obtain ⟨l, hl, hso, -, h1, h2, h3⟩ := ruleCore_other_S hS hs
    rw [← R.rc_succ] at h1 h2 h3
    rw [R.allE_node] at h1 hl hso
    obtain ⟨L, hLu, rfl, hLm, -⟩ := R.amax_agent hl
    have hlL : amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L) := by rw [hLu]; exact hl
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := R.amax_facts hlL
    have hmv : moveOf (R.G.degree (R.pos t L)) (R.nodeE t (R.pos t L)) = none := by
      rw [hLu]; exact moveOf_amax_noS hl hso
    left
    refine ⟨L, f1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f6, hmv]; exact hLu
    · rw [f2, h1, hLu]
    · rw [f3, h2, R.sig_leader_L hLm]
    · rw [f5, hmv]; rfl
    · rw [f4, h3]

/-- **The core invariant holds in every round** (`n ≥ 2`). -/
theorem core_all (hn : 2 ≤ n) : ∀ t, R.Core t := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun a ha => ?_, fun z hz => ?_, fun a ha => ?_, fun a _ => ?_⟩
    · exfalso; unfold IsSet at ha; rw [R.hinit a] at ha; cases ha
    · exfalso; rw [R.hinit z] at hz; cases hz
    · exfalso; unfold IsSet at ha; rw [R.hinit a] at ha; cases ha
    · rw [R.hinit a]; exact R.deg_pos hn _
  | succ t ih => exact ⟨R.c1_step ih, R.c2_step ih, R.c3_step ih hn, R.c4_step ih hn⟩

theorem lv_le_of_strLe {X Y : Rec} (h : StrLe X Y) : X.lv ≤ Y.lv := by
  rw [strLe_iff] at h; omega

/-- **The virtual level of a non-settled agent never decreases** (paper Lemma 4): if some agent
of its node has level `≥ X`, so does some agent of its node one round later. -/
theorem vl_mono {t : ℕ} (hC : R.Core t) {a : Fin k} (ha : ¬ R.IsSet t a) {X : ℕ}
    (hX : ∃ b, R.pos t b = R.pos t a ∧ X ≤ (R.rc t b).lv) :
    ∃ b, R.pos (t + 1) b = R.pos (t + 1) a ∧ X ≤ (R.rc (t + 1) b).lv := by
  obtain ⟨b, hb, hXb⟩ := hX
  obtain ⟨x, hx, hmax⟩ := R.exists_max ⟨a, rfl⟩
  have hXx : X ≤ (R.rc t x).lv := by
    have := lv_le_of_strLe (hmax b hb); rw [R.sig_lv, R.sig_lv] at this; omega
  rcases hl : amaxL (R.nodeE t (R.pos t a)) with _ | l
  · by_cases hcs : ∃ c, R.pos t c = R.pos t a ∧ R.IsSet t c
    · obtain ⟨c, hca, hc⟩ := hcs
      have hcmax := R.settled_max hC.c2 hc (by rw [hca]; exact hl)
      have hXc : X ≤ (R.rc t c).lv := by
        have := lv_le_of_strLe (hcmax x (hx.trans hca.symm))
        rw [R.sig_lv, R.sig_lv] at this; omega
      have hso := R.settledOf_node hc
      rw [hca] at hso
      have hmv := (R.hstep t a).1
      rw [R.move_eq ha] at hmv
      rcases moveOf_noamax_S (deg := R.G.degree (R.pos t a)) hl hso with h | h
      · rw [h] at hmv
        obtain ⟨h1, h2⟩ := R.set_step hc
        refine ⟨c, by rw [h2, hca, hmv]; rfl, ?_⟩
        have := lv_le_of_strLe (R.set_strength_mono hc); omega
      · rw [h] at hmv
        rcases hC.c1 c hc with ⟨b', hbL, hbp, hblv, hbld, -, -⟩ | hcov
        · exfalso
          obtain ⟨l', hl'⟩ := R.amaxL_of_leader (u := R.pos t c) hbp hbL (fun y hy => by
            have := hcmax y hy
            rw [R.sig_settled hc] at this
            rw [strLe_iff] at this ⊢; rw [hblv, hbld]; exact this)
          rw [hca, hl] at hl'; cases hl'
        · obtain ⟨b', hb', -, hle⟩ := R.np hC.c2 hcov
          refine ⟨b', by rw [hb', hmv, hca]; rfl, ?_⟩
          have := lv_le_of_strLe hle; rw [R.sig_lv] at this; omega
    · push Not at hcs
      exfalso
      rcases ham : (R.rc t a).mode with _ | _ | _
      · obtain ⟨l', hl'⟩ := R.v1 hC.c2 rfl ham (fun c hc => hcs c hc)
        rw [hl] at hl'; cases hl'
      · obtain ⟨b', hb', hbZ, -⟩ := hC.c2 a ham
        rcases hbm : (R.rc t b').mode with _ | _ | _
        · obtain ⟨l', hl'⟩ := R.v1 hC.c2 hb' hbm (fun c hc => hcs c hc)
          rw [hl] at hl'; cases hl'
        · exact hbZ hbm
        · exact hcs b' hb' hbm
      · exact ha ham
  · obtain ⟨L, hLu, rfl, hLm, hLmax⟩ := R.amax_agent hl
    have hL0 : ¬ R.IsSet t L := by unfold IsSet; rw [hLm]; decide
    have hlL : amaxL (R.nodeE t (R.pos t L)) = some (R.lab L, R.sig t L) := by rw [hLu]; exact hl
    obtain ⟨-, h2⟩ := R.amax_sig hlL
    refine ⟨L, R.cohesion hL0 ha hLu, ?_⟩
    have h3 := lv_le_of_strLe (hLmax x hx)
    have h4 := lv_le_of_strLe h2
    rw [R.sig_lv, R.sig_lv] at h3
    rw [R.sig_lv, R.sig_lv] at h4
    omega

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
