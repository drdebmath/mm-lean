module

public import MobilityMatters.Survey.Dispersion.AsvlBasic

@[expose] public section

/-!
# Asvl: cohesion and field bounds (layer 3, second group) — 11 Nov 2026

* **Cohesion** (`ruleCore_move`, `ARun.cohesion`): the move of a non-settled agent depends only on
  the agents of its node (`moveOf`), so all the non-settled agents of a node take the same move.
  This is what makes a zombie travel with the group of a leader, used by the level bound and the
  chasing argument (`proof/dispersion-next-rows.md` §9.5).
* **Field bounds** (`ARun.fields`): in every round every record has `leader < k`, `slot < 4`, and
  ports (`last`, `port`, `pin`) at most `D` — the bounds of the register other than the level.
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound

/-- The move of the non-settled agents of a node, from the agents of the node. -/
noncomputable def moveOf (deg : ℕ) (all : Multiset (ℕ × Rec)) : Option ℕ :=
  match amaxL all, settledOf all with
  | some l, some s => if 2 ≤ Multiset.card all then groupMove deg l.2 (newLv l all) (portOf l.2) s
      else none
  | some _, none => none
  | none, some s => if 2 ≤ Multiset.card all then zombieMove s all else none
  | none, none => none

/-- The move component of `ruleCore` for a non-settled agent `me` is `moveOf` applied to the agents of
its node (`me` and the others `O`): it depends only on the node, not on `me` itself. Used in
`rule_move`. -/
theorem ruleCore_move (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec))
    (hme : me.2.mode ≠ .S) : (ruleCore deg arr me O).2 = moveOf deg (me ::ₘ O) := by
  unfold ruleCore moveOf
  dsimp only
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hme, ↓reduceIte]
  · split_ifs <;> rfl
  · by_cases h1 : me.1 = l.1 <;> simp only [h1, ↓reduceIte] <;> split_ifs <;> rfl
  · by_cases h1 : me.1 = l.1 <;> simp only [h1, ↓reduceIte] <;> split_ifs <;> rfl

/-- The move of `rule` for a non-settled agent is `moveOf` of the node agents after `eff`; this is
`ruleCore_move` transported through `eff`. Used in `ARun.move_eq`. -/
theorem rule_move (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec))
    (hme : me.2.mode ≠ .S) : (rule deg arr me O).2 = moveOf deg (eff me ::ₘ O.map eff) :=
  ruleCore_move deg arr (eff me) (O.map eff) (by rw [eff_mode]; exact hme)

/-! ## Field bounds -/

/-- The bounds of a record other than the level. -/
structure Fields (D k : ℕ) (r : Rec) : Prop where
  leader_lt : r.leader < k
  slot_lt : r.slot < 4
  last_le : r.last ≤ D + 1
  port_le : ∀ p, r.port = some p → p ≤ D
  pin_le : ∀ p, r.pin = some p → p ≤ D

/-- If `amaxL all = some l`, then `l` is an agent of the node, in mode `L`, and maximal (`IsMax`) in
`all`. Used in `ruleCore_fields` to get the leader's record. -/
theorem amaxL_spec {all : Multiset (ℕ × Rec)} {l : ℕ × Rec} (h : amaxL all = some l) :
    l ∈ all ∧ l.2.mode = .L ∧ IsMax l all := by
  unfold amaxL at h
  split at h
  · rename_i hex
    cases h
    exact ⟨(Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1,
      (Classical.choose_spec hex).2.2⟩
  · cases h

/-- If the `port` and `pin` fields of a record are at most `D`, then so is `portOf r`. Used in
`ruleCore_fields`. -/
theorem portOf_le {D : ℕ} {r : Rec} (h1 : ∀ p, r.port = some p → p ≤ D)
    (h2 : ∀ p, r.pin = some p → p ≤ D) : portOf r ≤ D := by
  unfold portOf
  cases hp : r.pin with
  | some q => simpa using h2 q hp
  | none =>
    cases hq : r.port with
    | some q => simpa using h1 q hq
    | none => simp

/-- **The rule keeps the field bounds**, when every agent of the node satisfies them, the leaders
carry their labels, labels are below `k`, and arrival ports are at most `D`. -/
theorem ruleCore_fields {D k deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × Rec} {O : Multiset (ℕ × Rec)}
    (hdeg : deg ≤ D) (harr : ∀ p, arr p ≤ D)
    (hall : ∀ x ∈ me ::ₘ O, Fields D k x.2) :
    Fields D k (ruleCore deg arr me O).1 := by
  have hme := hall me (Multiset.mem_cons_self _ _)
  have tickF : ∀ (r : Rec) (mv : Option ℕ), r.leader < k → r.last ≤ D + 1 →
      (∀ p, r.port = some p → p ≤ D) → Fields D k (tick arr r mv) := by
    intro r mv h1 h2 h3
    refine ⟨h1, Nat.mod_lt _ (by norm_num), h2, h3, ?_⟩
    intro p hp
    cases mv with
    | none => simp [tick] at hp
    | some q => simp [tick] at hp; rw [← hp]; exact harr q
  unfold ruleCore
  dsimp only
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs]
  · exact tickF _ _ hme.1 hme.3 hme.4
  · split_ifs <;> exact tickF _ _ hme.1 hme.3 hme.4
  all_goals
    obtain ⟨hlm, -, -⟩ := amaxL_spec hl
    have hlF := hall l hlm
    have hp : portOf l.2 ≤ D := portOf_le hlF.4 hlF.5
    have hmod : (portOf l.2 + 1) % deg ≤ D + 1 := by
      rcases Nat.eq_zero_or_pos deg with h0 | h0
      · rw [h0, Nat.mod_zero]; omega
      · exact ((Nat.mod_lt _ h0).le.trans hdeg).trans (by omega)
  · split_ifs <;> (try split) <;> (try split_ifs) <;>
      first
      | exact tickF _ _ hme.1 hme.3 hme.4
      | exact tickF _ _ hlF.1 (hp.trans (Nat.le_succ D)) hme.4
      | exact tickF _ _ hme.1 hmod hme.4
      | exact tickF _ _ hme.1 hme.3 (fun q hq => (Option.some.inj hq) ▸ hp)
  · split_ifs <;> (try split) <;> (try split_ifs) <;>
      first
      | exact tickF _ _ hme.1 hme.3 hme.4
      | exact tickF _ _ hlF.1 (hp.trans (Nat.le_succ D)) hme.4
      | exact tickF _ _ hme.1 hmod hme.4
      | exact tickF _ _ hme.1 hme.3 (fun q hq => (Option.some.inj hq) ▸ hp)

/-- `eff` preserves the field bounds, given that the agent's label is below `k`. Used in `ARun.fields`. -/
theorem eff_fields {D k : ℕ} {x : ℕ × Rec} (h : Fields D k x.2) (hx : x.1 < k) :
    Fields D k (eff x).2 := by
  unfold eff
  split
  · exact ⟨hx, h.2, h.3, h.4, h.5⟩
  · exact h

namespace ARun

variable {n D k : ℕ} (R : ARun n D k)

/-- The move of a non-settled agent is the move of its node. -/
theorem move_eq {t : ℕ} {i : Fin k} (hi : ¬ R.IsSet t i) :
    (outA R.G R.lab (R.pos t) (R.rc t) i).2 =
      moveOf (R.G.degree (R.pos t i)) (R.nodeE t (R.pos t i)) := by
  unfold outA
  rw [rule_move (me := (R.lab i, R.rc t i)) _ _ _ hi, ← R.allE_eq]
  rfl

/-- **Cohesion**: the non-settled agents of a node move together. -/
theorem cohesion {t : ℕ} {a b : Fin k} (ha : ¬ R.IsSet t a) (hb : ¬ R.IsSet t b)
    (hab : R.pos t a = R.pos t b) : R.pos (t + 1) a = R.pos (t + 1) b := by
  rw [(R.hstep t a).1, (R.hstep t b).1, R.move_eq ha, R.move_eq hb, hab]

/-- **The field bounds hold in every round.** -/
theorem fields : ∀ t i, Fields D k (R.rc t i) := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [R.hinit i]
    have hk : 0 < k := Fin.pos i
    exact ⟨hk, by norm_num, by simp, by simp, by simp⟩
  | succ t ih =>
    intro i
    rw [(R.hstep t i).2]
    unfold outA rule
    apply ruleCore_fields (R.G.degree_le _) (IDDFS.arrN_le D _)
    intro x hx
    change x ∈ R.allE t i at hx
    rw [R.allE_eq, R.mem_nodeE] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact eff_fields (ih a) (R.hlabk a)

/-- **Paper Lemma 3**: once the agents stand on distinct nodes, nobody moves. -/
theorem stable_step {t : ℕ} (hd : ∀ a b, a ≠ b → R.pos t a ≠ R.pos t b) :
    ∀ i, R.pos (t + 1) i = R.pos t i := by
  intro i
  by_cases hi : R.IsSet t i
  · exact (R.set_step hi).2
  · rw [(R.hstep t i).1, R.move_eq hi]
    have hcard : Multiset.card (R.nodeE t (R.pos t i)) = 1 := by
      unfold nodeE
      rw [Multiset.card_map, Multiset.card_map, Finset.card_val]
      rw [Finset.card_eq_one]
      refine ⟨i, ?_⟩
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ha; by_contra hne; exact hd a i hne ha
      · rintro rfl; rfl
    unfold moveOf
    split <;> simp_all [mvA]

/-- Once the agents stand on distinct nodes at round `t`, every agent stays at its node in all later
rounds, by induction on `stable_step`. Used in `asvl_time_le` (`AsvlSolver`). -/
theorem stable {t : ℕ} (hd : ∀ a b, a ≠ b → R.pos t a ≠ R.pos t b) :
    ∀ s, t ≤ s → ∀ i, R.pos s i = R.pos t i := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact fun i => rfl
  | succ s _ ih =>
    intro i
    have hd' : ∀ a b, a ≠ b → R.pos s a ≠ R.pos s b := by
      intro a b hab; rw [ih a, ih b]; exact hd a b hab
    rw [R.stable_step hd' i, ih i]

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
