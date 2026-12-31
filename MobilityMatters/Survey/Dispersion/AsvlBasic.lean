module

public import MobilityMatters.Survey.Dispersion.AsvlEngine

@[expose] public section

/-!
# Asvl: basic invariants of the run (layer 3, first group) — 11 Nov 2026

* the slot of every agent is the round mod 4 (`slot_eq`);
* a settled agent stays settled and never moves (`set_le`);
* an agent settles only on a node without a settled agent, as the chosen zombie of the strongest
  leader (`rule_mode_S`);
* **at most one settled agent per node** (`uniq`).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical
open MobilityMatters.Graphs.AgentsRound

/-! ## Cases of the rule -/

/-- One `tick` advances the slot of a record by one, modulo 4, whatever the arrival array `arr` and the optional move `mv` are. -/
theorem tick_slot (arr : ℕ → ℕ) (r : Rec) (mv : Option ℕ) :
    (tick arr r mv).slot = (r.slot + 1) % 4 := rfl

/-- Every branch of `ruleCore` produces a record whose slot is the old slot plus one, modulo 4: the rule core never changes the slot cycle, for any degree, arrival array, own entry and multiset of other agents. -/
theorem ruleCore_slot (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec)) :
    (ruleCore deg arr me O).1.slot = (me.2.slot + 1) % 4 := by
  unfold ruleCore
  dsimp only
  split <;> (repeat' split) <;> rfl

/-- The full rule (`ruleCore` after the `eff` normalisation) also advances the slot by one modulo 4; `eff` does not touch the slot of the record. -/
theorem rule_slot (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec)) :
    (rule deg arr me O).1.slot = (me.2.slot + 1) % 4 := by
  unfold rule; rw [ruleCore_slot]; unfold eff; split <;> rfl

/-- If the agent is already settled (`mode = .S`), `ruleCore` keeps it settled and returns no move (`none`), for any degree, arrival array and multiset of other agents. -/
theorem ruleCore_settled (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec))
    (h : me.2.mode = .S) :
    (ruleCore deg arr me O).1.mode = .S ∧ (ruleCore deg arr me O).2 = none := by
  unfold ruleCore
  dsimp only
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s' <;>
    simp only [h, ↓reduceIte] <;> (try split_ifs) <;> simp [tick, h]

/-- The normalisation `eff` leaves the mode of the record unchanged, so an agent is settled before `eff` iff it is settled after. -/
theorem eff_mode (x : ℕ × Rec) : (eff x).2.mode = x.2.mode := by
  unfold eff; split <;> rfl

theorem eff_fst (x : ℕ × Rec) : (eff x).1 = x.1 := rfl

theorem rule_settled (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec))
    (h : me.2.mode = .S) :
    (rule deg arr me O).1.mode = .S ∧ (rule deg arr me O).2 = none :=
  ruleCore_settled deg arr (eff me) (O.map eff) (by rw [eff_mode]; exact h)

/-- **An agent becomes settled only as the chosen zombie of the strongest leader, on a node
without a settled agent, and it stays.** -/
theorem ruleCore_mode_S (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec))
    (hme : me.2.mode ≠ .S) (h : (ruleCore deg arr me O).1.mode = .S) :
    ∃ l, amaxL (me ::ₘ O) = some l ∧ settledOf (me ::ₘ O) = none ∧
      IsChosen me l (me ::ₘ O) ∧ (ruleCore deg arr me O).2 = none := by
  unfold ruleCore at h ⊢
  dsimp only at h ⊢
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s' <;>
    simp only [hl, hs, hme, ↓reduceIte] at h ⊢
  · simp [tick] at h; exact absurd h hme
  · split_ifs at h <;> simp [tick] at h <;> exact absurd h hme
  · by_cases h1 : me.1 = l.1
    · simp only [h1, ↓reduceIte] at h; split_ifs at h <;> simp [tick] at h <;> exact absurd h hme
    · simp only [h1, ↓reduceIte] at h ⊢
      by_cases h2 : 2 ≤ (me ::ₘ O).card
      · simp only [h2, ↓reduceIte] at h ⊢
        by_cases h3 : IsChosen me l (me ::ₘ O)
        · simp only [h3, ↓reduceIte]; exact ⟨l, rfl, trivial, h3, trivial⟩
        · simp only [h3, ↓reduceIte] at h; simp [tick] at h
      · simp only [h2, ↓reduceIte] at h; simp [tick] at h
  · by_cases h1 : me.1 = l.1
    · simp only [h1, ↓reduceIte] at h; split_ifs at h <;> simp [tick] at h <;> exact absurd h hme
    · simp only [h1, ↓reduceIte] at h; split_ifs at h <;> simp [tick] at h

theorem settledOf_none {all : Multiset (ℕ × Rec)} (h : settledOf all = none) :
    ∀ x ∈ all, x.2.mode ≠ .S := by
  intro x hx hs
  unfold settledOf at h
  rw [dif_pos ⟨x, hx, hs⟩] at h
  cases h

theorem rule_mode_S (deg : ℕ) (arr : ℕ → ℕ) (me : ℕ × Rec) (O : Multiset (ℕ × Rec))
    (hme : me.2.mode ≠ .S) (h : (rule deg arr me O).1.mode = .S) :
    ∃ l, amaxL (eff me ::ₘ O.map eff) = some l ∧ settledOf (eff me ::ₘ O.map eff) = none ∧
      IsChosen (eff me) l (eff me ::ₘ O.map eff) ∧ (rule deg arr me O).2 = none :=
  ruleCore_mode_S deg arr (eff me) (O.map eff) (by rw [eff_mode]; exact hme) h

/-! ## The run -/

namespace ARun

variable {n D k : ℕ} (R : ARun n D k)

/-- The agents of the node of `i`, as the rule reads them. -/
noncomputable def allE (t : ℕ) (i : Fin k) : Multiset (ℕ × Rec) :=
  eff (R.lab i, R.rc t i) ::ₘ (obsA R.lab (R.pos t) (R.rc t) i).map eff

/-- The agents of a node, as the rule reads them. -/
noncomputable def nodeE (t : ℕ) (v : Fin n) : Multiset (ℕ × Rec) :=
  ((Finset.univ.filter (fun a => R.pos t a = v)).val.map (fun a => (R.lab a, R.rc t a))).map eff

theorem allE_eq (t : ℕ) (i : Fin k) : R.allE t i = R.nodeE t (R.pos t i) := by
  unfold allE nodeE obsA
  have hset : Finset.univ.filter (fun a => R.pos t a = R.pos t i) =
      insert i (Finset.univ.filter (fun a => a ≠ i ∧ R.pos t a = R.pos t i)) := by
    ext a; by_cases ha : a = i <;> simp [ha]
  rw [hset, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Multiset.map_cons]

theorem mem_nodeE {t : ℕ} {v : Fin n} {x : ℕ × Rec} :
    x ∈ R.nodeE t v ↔ ∃ a, R.pos t a = v ∧ eff (R.lab a, R.rc t a) = x := by
  unfold nodeE
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

theorem slot_eq : ∀ t i, (R.rc t i).slot = t % 4 := by
  intro t
  induction t with
  | zero => intro i; rw [R.hinit i]
  | succ t ih =>
    intro i
    rw [(R.hstep t i).2, outA, rule_slot, ih i]
    omega

/-- The agent is settled. -/
def IsSet (t : ℕ) (a : Fin k) : Prop := (R.rc t a).mode = .S

theorem set_step {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    R.IsSet (t + 1) a ∧ R.pos (t + 1) a = R.pos t a := by
  obtain ⟨h1, h2⟩ := R.hstep t a
  have := rule_settled (R.G.degree (R.pos t a)) (IDDFS.rv R.G (R.pos t a)) (R.lab a, R.rc t a)
    (obsA R.lab (R.pos t) (R.rc t) a) h
  refine ⟨by unfold IsSet; rw [h2]; exact this.1, ?_⟩
  rw [h1]; unfold outA; rw [this.2]; rfl

theorem set_le {t : ℕ} {a : Fin k} (h : R.IsSet t a) :
    ∀ s, t ≤ s → R.IsSet s a ∧ R.pos s a = R.pos t a := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ s _ ih =>
    obtain ⟨h1, h2⟩ := R.set_step ih.1
    exact ⟨h1, h2.trans ih.2⟩

/-- **A new settled agent** was the chosen zombie of the strongest leader, on a node without a
settled agent, and it stayed. -/
theorem settles {t : ℕ} {a : Fin k} (hn : ¬ R.IsSet t a) (hs : R.IsSet (t + 1) a) :
    ∃ l, amaxL (R.allE t a) = some l ∧ settledOf (R.allE t a) = none ∧
      IsChosen (eff (R.lab a, R.rc t a)) l (R.allE t a) ∧ R.pos (t + 1) a = R.pos t a := by
  obtain ⟨h1, h2⟩ := R.hstep t a
  have hs' : (outA R.G R.lab (R.pos t) (R.rc t) a).1.mode = .S := by
    unfold IsSet at hs; rw [h2] at hs; exact hs
  obtain ⟨l, hl, hso, hc, hmv⟩ := rule_mode_S (me := (R.lab a, R.rc t a)) _ _ _ hn hs'
  refine ⟨l, hl, hso, hc, ?_⟩
  rw [h1]; unfold outA; rw [hmv]; rfl

/-- **At most one settled agent per node.** -/
theorem uniq (t : ℕ) : ∀ a b, R.IsSet t a → R.IsSet t b → R.pos t a = R.pos t b → a = b := by
  induction t with
  | zero =>
    intro a _ ha
    exfalso; unfold IsSet at ha; rw [R.hinit a] at ha; cases ha
  | succ t ih =>
    intro a b ha hb hab
    by_cases ha0 : R.IsSet t a <;> by_cases hb0 : R.IsSet t b
    · rw [(R.set_step ha0).2, (R.set_step hb0).2] at hab
      exact ih a b ha0 hb0 hab
    · obtain ⟨l, -, hso, -, hp⟩ := R.settles hb0 hb
      rw [(R.set_step ha0).2, hp] at hab
      exfalso
      refine settledOf_none hso (eff (R.lab a, R.rc t a)) ?_ (by rw [eff_mode]; exact ha0)
      rw [R.allE_eq, R.mem_nodeE]; exact ⟨a, hab, rfl⟩
    · obtain ⟨l, -, hso, -, hp⟩ := R.settles ha0 ha
      rw [(R.set_step hb0).2, hp] at hab
      exfalso
      refine settledOf_none hso (eff (R.lab b, R.rc t b)) ?_ (by rw [eff_mode]; exact hb0)
      rw [R.allE_eq, R.mem_nodeE]; exact ⟨b, hab.symm, rfl⟩
    · obtain ⟨la, hla, -, hca, hpa⟩ := R.settles ha0 ha
      obtain ⟨lb, hlb, -, hcb, hpb⟩ := R.settles hb0 hb
      rw [hpa, hpb] at hab
      have he : R.allE t a = R.allE t b := by rw [R.allE_eq, R.allE_eq, hab]
      rw [he, hlb] at hla
      cases hla
      by_contra hne
      have hbm : eff (R.lab b, R.rc t b) ∈ R.allE t a := by
        rw [R.allE_eq, R.mem_nodeE]; exact ⟨b, hab.symm, rfl⟩
      have ham : eff (R.lab a, R.rc t a) ∈ R.allE t b := by
        rw [R.allE_eq, R.mem_nodeE]; exact ⟨a, hab, rfl⟩
      have hlab : R.lab a ≠ R.lab b := fun h => hne (R.hlab h)
      rw [he] at hbm
      have h1 := hca.2 _ (he ▸ hbm) hcb.1 (by rw [eff_mode]; exact hb0) (by exact Ne.symm hlab)
      have h2 := hcb.2 _ ham hca.1 (by rw [eff_mode]; exact ha0) (by exact hlab)
      simp only [eff_fst] at h1 h2
      omega

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
