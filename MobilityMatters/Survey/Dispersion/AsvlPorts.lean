module

public import MobilityMatters.Survey.Dispersion.AsvlChase

@[expose] public section

/-!
# Asvl: every stored port is below `n` (12 Nov 2026)

On a run with `n ≥ 2`: every move goes through a valid port (`move_valid`), a node has at most
`n` ports (`deg_le_n`), and so every record keeps `last < n`, `port < n`, `pin < n`
(`ports_lt`).  With levels and leader fields below `k ≤ n`, every register has at most
`8 size (n + 3)` bits (`reg_size_n`) — the memory of row `base_2` (`O(log n)`).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv nb_back)

section rulecases

variable {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × Rec} {O : Multiset (ℕ × Rec)}

/-- A non-settled agent that stays non-settled keeps its `last`. -/
theorem ruleCore_last_ns (hS : me.2.mode ≠ .S) (hS1 : (ruleCore deg arr me O).1.mode ≠ .S) :
    (ruleCore deg arr me O).1.last = me.2.last := by
  unfold ruleCore at hS1 ⊢
  dsimp only at hS1 ⊢
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs, hS, ↓reduceIte] at hS1 ⊢ <;> (try split_ifs at hS1 ⊢) <;>
    (try split at hS1 ⊢) <;> (try split_ifs at hS1 ⊢) <;> simp_all [tick]

/-- The `port` changes only for the strongest leader, to its port. -/
theorem ruleCore_port_cases :
    (ruleCore deg arr me O).1.port = me.2.port ∨
      ∃ l, amaxL (me ::ₘ O) = some l ∧ (ruleCore deg arr me O).1.port = some (portOf l.2) := by
  unfold ruleCore
  dsimp only
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs] <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, rfl, rfl⟩


/-- **A lone leader is the strongest leader.** At a node holding only the leader `x`, `amaxL`
selects `x` itself (no agent is `Stronger` than it). Used in `ruleCore_alone`. -/
theorem amaxL_single (x : ℕ × Rec) (hx : x.2.mode = .L) : amaxL (x ::ₘ 0) = some x := by
  unfold amaxL
  have h : ∃ y ∈ x ::ₘ 0, y.2.mode = .L ∧ IsMax y (x ::ₘ 0) :=
    ⟨x, Multiset.mem_cons_self _ _, hx, fun y hy => by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
      subst hy; unfold Stronger; omega⟩
  rw [dif_pos h]
  congr 1
  rcases Multiset.mem_cons.mp (Classical.choose_spec h).1 with e | e
  · exact e
  · exact absurd e (Multiset.notMem_zero _)

/-- **A lone leader sees no settled agent.** At a node holding only the leader `x` (mode `L`, not
`S`), `settledOf` is `none`. Used in `ruleCore_alone`. -/
theorem settledOf_single (x : ℕ × Rec) (hx : x.2.mode = .L) : settledOf (x ::ₘ 0) = none := by
  unfold settledOf
  rw [dif_neg]
  rintro ⟨y, hy, hS⟩
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
  subst hy; rw [hx] at hS; cases hS

/-- **A leader alone** keeps mode, level, `last`, and stores its port. -/
theorem ruleCore_alone (deg : ℕ) (arr : ℕ → ℕ) (x : ℕ × Rec) (hx : x.2.mode = .L) :
    (ruleCore deg arr x 0).1 =
      tick arr { x.2 with lv := x.2.lv, port := some (portOf x.2) } none := by
  unfold ruleCore
  dsimp only
  rw [amaxL_single x hx, settledOf_single x hx]
  simp only [hx, ↓reduceIte, Multiset.card_cons, Multiset.card_zero]
  have hnl : newLv x (x ::ₘ 0) = x.2.lv := by
    unfold newLv
    rw [if_neg]
    rintro ⟨z, hz, hz1, -⟩
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    exact hz1 (by rw [hz])
  rw [hnl]
  simp

end rulecases

namespace ARun

variable {n D k : ℕ} {R : ARun n D k}

/-- **A node has at most `n` ports** (distinct ports lead to distinct neighbours). -/
theorem deg_le_n (v : Fin n) : R.G.degree v ≤ n := by
  have := Fintype.card_le_of_injective
    (fun j : Fin (R.G.degree v) => R.G.nbr v ⟨j.val, lt_of_lt_of_le j.isLt (R.G.degree_le v)⟩)
    (fun a b hab => by
      by_contra hne
      exact R.G.nbr_inj v _ _ a.isLt b.isLt
        (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hab)
  simpa using this

/-- **Every move goes through a valid port.** -/
theorem move_valid (hn : 2 ≤ n) (t : ℕ) (a : Fin k) {q : ℕ}
    (hq : (outA R.G R.lab (R.pos t) (R.rc t) a).2 = some q) : q < R.G.degree (R.pos t a) := by
  have hC := R.core_all hn t
  by_cases ha : R.IsSet t a
  · have := (rule_settled (R.G.degree (R.pos t a)) (rv R.G (R.pos t a)) (R.lab a, R.rc t a)
      (obsA R.lab (R.pos t) (R.rc t) a) ha).2
    change (outA R.G R.lab (R.pos t) (R.rc t) a).2 = none at this
    rw [this] at hq; cases hq
  · rw [R.move_eq ha] at hq
    by_cases hset : ∃ c, R.IsSet t c ∧ R.pos t c = R.pos t a
    · obtain ⟨c, hc, hcp⟩ := hset
      have hso : settledOf (R.nodeE t (R.pos t a)) = some (R.rc t c) := by
        rw [← hcp]; exact R.settledOf_node hc
      have hc3 := hC.c3 c hc
      rw [hcp] at hc3
      rcases hl : amaxL (R.nodeE t (R.pos t a)) with _ | l
      · rcases moveOf_noamax_S hl hso with h | h <;> rw [h] at hq
        · cases hq
        · cases hq; exact hc3
      · have hp := R.amax_port_lt hC hl
        have hca : c ≠ a := fun e => ha (e ▸ hc)
        rw [moveOf_amax_S hl hso (R.card_nodeE hca hcp rfl)] at hq
        rcases groupMove_cases (R.G.degree (R.pos t a)) l.2 (newLv l (R.nodeE t (R.pos t a)))
            (portOf l.2) (R.rc t c) with h | h | h <;> rw [h] at hq
        · cases hq
        · cases hq; exact hp
        · cases hq; exact Nat.mod_lt _ (by omega)
    · push_neg at hset
      have hso := R.settledOf_node_none (t := t) (u := R.pos t a) (fun c hc hcs => hset c hcs hc)
      unfold moveOf at hq
      rw [hso] at hq
      rcases hl : amaxL (R.nodeE t (R.pos t a)) with _ | l <;> simp only [hl] at hq <;> cases hq

/-- **Every stored port is below `n`.** -/
theorem ports_lt (hn : 2 ≤ n) : ∀ t a, (R.rc t a).last < n ∧
    (∀ p, (R.rc t a).port = some p → p < n) ∧ (∀ p, (R.rc t a).pin = some p → p < n) := by
  intro t
  induction t with
  | zero =>
    intro a
    rw [R.hinit a]
    exact ⟨by show 0 < n; omega, fun p hp => (by cases hp), fun p hp => (by cases hp)⟩
  | succ t ih =>
    intro a
    have hC := R.core_all hn t
    have hC1 := R.core_all hn (t + 1)
    refine ⟨?_, ?_, ?_⟩
    · by_cases ha1 : R.IsSet (t + 1) a
      · exact lt_of_lt_of_le (hC1.c3 a ha1) (deg_le_n _)
      · have ha0 : ¬ R.IsSet t a := R.notS_of_succ ha1
        have hS : (eff (R.lab a, R.rc t a)).2.mode ≠ .S := by rw [eff_mode]; exact ha0
        have hS1 : (ruleCore (R.G.degree (R.pos t a)) (rv R.G (R.pos t a))
            (eff (R.lab a, R.rc t a)) ((obsA R.lab (R.pos t) (R.rc t) a).map eff)).1.mode ≠ .S := by
          rw [← R.rc_succ]; exact ha1
        have := ruleCore_last_ns hS hS1
        rw [← R.rc_succ] at this
        rw [this, show (eff (R.lab a, R.rc t a)).2.last = (R.rc t a).last by
          unfold eff; split <;> rfl]
        exact (ih a).1
    · intro p hp
      rcases ruleCore_port_cases (deg := R.G.degree (R.pos t a)) (arr := rv R.G (R.pos t a))
          (me := eff (R.lab a, R.rc t a)) (O := (obsA R.lab (R.pos t) (R.rc t) a).map eff)
        with h | ⟨l, hl, h⟩
      · rw [← R.rc_succ] at h
        rw [h, show (eff (R.lab a, R.rc t a)).2.port = (R.rc t a).port by
          unfold eff; split <;> rfl] at hp
        exact (ih a).2.1 p hp
      · rw [← R.rc_succ, hp] at h
        cases h
        rw [R.allE_node] at hl
        exact lt_of_lt_of_le (R.amax_port_lt hC hl) (deg_le_n _)
    · intro p hp
      rw [R.pin_next] at hp
      rcases hmv : (outA R.G R.lab (R.pos t) (R.rc t) a).2 with _ | q
      · rw [hmv] at hp; cases hp
      · rw [hmv] at hp
        cases hp
        have hq := move_valid hn t a hmv
        exact lt_of_lt_of_le (nb_back R.G _ hq).2 (deg_le_n _)

/-- **Every register has at most `8 size (n + 3)` bits.** -/
theorem reg_size_n (hn : 2 ≤ n) (t : ℕ) (a : Fin k) :
    Nat.size (enc (R.rc t a)) ≤ 8 * Nat.size (n + 3) := by
  apply size_enc_le
  have hF := R.fields t a
  obtain ⟨hl, hp, hq⟩ := ports_lt hn t a
  have hkn := R.hkn
  have hlv : (R.rc t a).lv < k :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (R.two_pow_lv_le t a)
  have hm : (R.rc t a).mode.code ≤ 2 := by cases (R.rc t a).mode <;> simp [Mode.code]
  have hpo : CoverDFS.oe (R.rc t a).port ≤ n + 3 := by
    cases h : (R.rc t a).port with
    | none => simp [CoverDFS.oe]
    | some p => have := hp p h; simp [CoverDFS.oe]; omega
  have hpi : CoverDFS.oe (R.rc t a).pin ≤ n + 3 := by
    cases h : (R.rc t a).pin with
    | none => simp [CoverDFS.oe]
    | some p => have := hq p h; simp [CoverDFS.oe]; omega
  exact ⟨by omega, by have := hF.slot_lt; omega, by omega, by have := hF.leader_lt; omega,
    by omega, hpo, hpi⟩

/-- **A lone agent** (`k = 1`): its record stays bounded by `4`. -/
theorem single_bounded (hk : k = 1) : ∀ t a, Bounded (R.rc t a) 4 ∧
    (R.rc t a).mode = .L ∧ (R.rc t a).lv = 0 ∧ (R.rc t a).last = 0 ∧
    ((R.rc t a).port = none ∨ (R.rc t a).port = some 0) ∧ (R.rc t a).pin = none ∧
    (R.rc t a).leader = 0 := by
  have hlab : ∀ a, R.lab a = 0 := fun a => by have := R.hlabk a; omega
  have hobs : ∀ t a, obsA R.lab (R.pos t) (R.rc t) a = 0 := by
    intro t a
    unfold obsA
    rw [Multiset.map_eq_zero, Finset.val_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hb
    exact hb.1 (Fin.ext (by have := a.isLt; have := b.isLt; omega))
  have bnd : ∀ r : Rec, r.mode = .L → r.lv = 0 → r.last = 0 → (r.port = none ∨ r.port = some 0) →
      r.pin = none → r.leader = 0 → r.slot < 4 → Bounded r 4 := by
    intro r h1 h2 h3 h4 h5 h6 h7
    refine ⟨by rw [h1]; simp [Mode.code], by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rcases h4 with h | h <;> rw [h] <;> simp [CoverDFS.oe]
    · rw [h5]; simp [CoverDFS.oe]
  intro t
  induction t with
  | zero =>
    intro a
    rw [R.hinit a]
    exact ⟨bnd {} rfl rfl rfl (Or.inl rfl) rfl rfl (by simp), rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩
  | succ t ih =>
    intro a
    obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := ih a
    have hstep := R.rc_succ t a
    rw [hobs, Multiset.map_zero] at hstep
    have hx : (eff (R.lab a, R.rc t a)).2.mode = .L := by rw [eff_mode]; exact h1
    rw [ruleCore_alone _ _ _ hx] at hstep
    have he : eff (R.lab a, R.rc t a) = (R.lab a, { R.rc t a with leader := R.lab a }) := by
      unfold eff; simp [h1]
    rw [he] at hstep
    have hpo : portOf { R.rc t a with leader := R.lab a } = 0 := by
      unfold portOf; simp only [h5, Option.orElse]
      rcases h4 with h | h <;> simp [h]
    have g1 : (R.rc (t + 1) a).mode = .L := by rw [hstep]; simp [tick, h1]
    have g2 : (R.rc (t + 1) a).lv = 0 := by rw [hstep]; simp [tick, h2]
    have g3 : (R.rc (t + 1) a).last = 0 := by rw [hstep]; simp [tick, h3]
    have g4 : (R.rc (t + 1) a).port = some 0 := by rw [hstep, ← hpo]; simp [tick]
    have g5 : (R.rc (t + 1) a).pin = none := by rw [hstep]; simp [tick]
    have g6 : (R.rc (t + 1) a).leader = 0 := by rw [hstep]; simp [tick, hlab]
    have hsl := (R.fields (t + 1) a).slot_lt
    exact ⟨bnd _ g1 g2 g3 (Or.inr g4) g5 g6 hsl, g1, g2, g3, Or.inr g4, g5, g6⟩

/-- **Every register has at most `8 size (n + 3)` bits**, for every team. -/
theorem reg_size_all (t : ℕ) (a : Fin k) : Nat.size (enc (R.rc t a)) ≤ 8 * Nat.size (n + 3) := by
  have hk := R.hkn
  have hk1 : 1 ≤ k := Fin.pos a
  by_cases h2 : 2 ≤ n
  · exact reg_size_n h2 t a
  · have : k = 1 := by omega
    have h := size_enc_le _ 4 (single_bounded (R := R) this t a).1
    have : Nat.size 4 ≤ Nat.size (n + 3) := Nat.size_le_size (by omega)
    omega

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
