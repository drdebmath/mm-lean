module

public import MobilityMatters.Survey.Dispersion.AsvlCohesion

@[expose] public section

/-!
# Asvl: the level bound (layer 3, third group) — 11 Nov 2026

Every level stays at most `log₂ k` (`ARun.two_pow_lv_le`).  Proof (`proof/dispersion-next-rows.md`
§9.5, tested by `search/dispersion-asvl/shield.py`): `R i t` is the set of agents that were
leaders of level `≥ i` at some round `≤ t`.  A leader rises from `i` to `i + 1` only as the
strongest leader of its node, with another non-settled agent of level `i` there (its *victim*).
From then on the victim is a non-leader of level `i`, and it is **shielded**: settled, or with a
non-settled agent of level `≥ i + 1` on its node.  So a victim serves once, the victims of one
round are distinct, and `2 |R (i+1) t| ≤ |R i t|`.

This file: the facts of the rule on levels and modes (first part).
-/

namespace MobilityMatters.Survey.Dispersion.Asvl

open Classical

/-! ## The rule on levels and modes -/

section rulefacts

variable {deg : ℕ} {arr : ℕ → ℕ} {me : ℕ × Rec} {O : Multiset (ℕ × Rec)}

theorem newLv_cases (l : ℕ × Rec) (all : Multiset (ℕ × Rec)) :
    newLv l all = l.2.lv ∨ (newLv l all = l.2.lv + 1 ∧
      ∃ z ∈ all, z.1 ≠ l.1 ∧ z.2.mode ≠ .S ∧ z.2.lv = l.2.lv) := by
  unfold newLv
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

theorem le_newLv (l : ℕ × Rec) (all : Multiset (ℕ × Rec)) : l.2.lv ≤ newLv l all := by
  rcases newLv_cases l all with h | ⟨h, -⟩ <;> omega

/-- The new level is the old one or the new level of the strongest leader. -/
theorem ruleCore_lv :
    (ruleCore deg arr me O).1.lv = me.2.lv ∨
      ∃ l, amaxL (me ::ₘ O) = some l ∧ (ruleCore deg arr me O).1.lv = newLv l (me ::ₘ O) := by
  unfold ruleCore
  dsimp only
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs]
  · exact Or.inl rfl
  · split_ifs <;> exact Or.inl rfl
  all_goals
    split_ifs <;> (try split) <;> (try split_ifs) <;>
      first
      | exact Or.inl rfl
      | exact Or.inr ⟨l, rfl, rfl⟩
      | exact Or.inr ⟨l, rfl, trivial⟩
      | (right; exact ⟨l, rfl, by simp [tick]⟩)

/-- **A leader after the round was a leader before**; it is the strongest leader of its node, or
no leader is strongest and nothing changed. -/
theorem ruleCore_L (hme : me.2.mode ≠ .S) (h : (ruleCore deg arr me O).1.mode = .L) :
    me.2.mode = .L ∧
      ((∃ l, amaxL (me ::ₘ O) = some l ∧ me.1 = l.1 ∧
        (ruleCore deg arr me O).1.lv = newLv l (me ::ₘ O)) ∨
       (amaxL (me ::ₘ O) = none ∧ (ruleCore deg arr me O).1.lv = me.2.lv)) := by
  unfold ruleCore at h ⊢
  dsimp only at h ⊢
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs, hme, ↓reduceIte] at h ⊢
  · simp [tick] at h; exact ⟨h, Or.inr ⟨trivial, rfl⟩⟩
  · split_ifs at h <;> simp [tick] at h
  · by_cases h1 : me.1 = l.1
    · simp only [h1, ↓reduceIte] at h ⊢
      split_ifs at h ⊢ <;> simp [tick] at h <;> exact ⟨h, Or.inl ⟨l, rfl, rfl, rfl⟩⟩
    · simp only [h1, ↓reduceIte] at h; split_ifs at h <;> simp [tick] at h
  · by_cases h1 : me.1 = l.1
    · simp only [h1, ↓reduceIte] at h ⊢
      split_ifs at h ⊢ <;> simp [tick] at h <;> exact ⟨h, Or.inl ⟨l, rfl, rfl, rfl⟩⟩
    · simp only [h1, ↓reduceIte] at h; split_ifs at h <;> simp [tick] at h

/-- A non-settled agent that is neither settled nor a leader after the round keeps its level. -/
theorem ruleCore_Z (hme : me.2.mode ≠ .S)
    (hamax : ∀ l, amaxL (me ::ₘ O) = some l → me.1 = l.1 → me.2.mode = .L)
    (h1 : (ruleCore deg arr me O).1.mode ≠ .S)
    (h2 : (ruleCore deg arr me O).1.mode ≠ .L) : (ruleCore deg arr me O).1.lv = me.2.lv := by
  unfold ruleCore at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  rcases hl : amaxL (me ::ₘ O) with _ | l <;> rcases hs : settledOf (me ::ₘ O) with _ | s <;>
    simp only [hl, hs, hme, ↓reduceIte] at h1 h2 ⊢
  · rfl
  · split_ifs <;> rfl
  all_goals
    by_cases hm : me.1 = l.1
    · have := hamax l hl hm
      simp only [hm, ↓reduceIte] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> (try split at h1 h2 ⊢) <;> simp_all [tick]
    · simp only [hm, ↓reduceIte] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> (try rfl) <;> simp_all [tick]

/-- A non-leader never becomes a leader. -/
theorem ruleCore_notL (hme : me.2.mode ≠ .L) : (ruleCore deg arr me O).1.mode ≠ .L := by
  intro h
  by_cases hs : me.2.mode = .S
  · rw [(ruleCore_settled deg arr me O hs).1] at h; cases h
  · exact hme (ruleCore_L hs h).1

/-- The strongest leader keeps its mode and takes the new level. -/
theorem ruleCore_amax {l : ℕ × Rec} (hl : amaxL (me ::ₘ O) = some l) (h1 : me.1 = l.1)
    (hL : me.2.mode = .L) :
    (ruleCore deg arr me O).1.mode = .L ∧ (ruleCore deg arr me O).1.lv = newLv l (me ::ₘ O) := by
  have hS : me.2.mode ≠ .S := by rw [hL]; decide
  unfold ruleCore
  dsimp only
  rcases hs : settledOf (me ::ₘ O) with _ | s <;> simp only [hl, hs, hS, h1, ↓reduceIte] <;>
    split_ifs <;> (try split) <;> simp [tick, hL]

end rulefacts

/-! ## The run -/

namespace ARun

variable {n D k : ℕ} (R : ARun n D k)

theorem eff_lv' (x : ℕ × Rec) : (eff x).2.lv = x.2.lv := by unfold eff; split <;> rfl

@[simp] theorem eff_pair_lv (a : ℕ) (r : Rec) : (eff (a, r)).2.lv = r.lv := by
  unfold eff; split <;> rfl

theorem rc_succ (t : ℕ) (i : Fin k) :
    R.rc (t + 1) i = (ruleCore (R.G.degree (R.pos t i)) (IDDFS.rv R.G (R.pos t i))
      (eff (R.lab i, R.rc t i)) ((obsA R.lab (R.pos t) (R.rc t) i).map eff)).1 :=
  (R.hstep t i).2

theorem allE_def (t : ℕ) (i : Fin k) :
    eff (R.lab i, R.rc t i) ::ₘ (obsA R.lab (R.pos t) (R.rc t) i).map eff = R.allE t i := rfl

/-- The strongest leader of a node with the label of `i` is `i`. -/
theorem amax_self {t : ℕ} {i : Fin k} {l : ℕ × Rec} (hl : amaxL (R.allE t i) = some l)
    (h : R.lab i = l.1) : l = eff (R.lab i, R.rc t i) := by
  obtain ⟨hm, -, -⟩ := amaxL_spec hl
  rw [R.allE_eq, R.mem_nodeE] at hm
  obtain ⟨a, -, rfl⟩ := hm
  have : a = i := R.hlab (by rw [h]; rfl)
  rw [this]

theorem amax_mode {t : ℕ} {i : Fin k} {l : ℕ × Rec} (hl : amaxL (R.allE t i) = some l)
    (h : R.lab i = l.1) : (R.rc t i).mode = .L := by
  have h1 := (amaxL_spec hl).2.1
  rw [R.amax_self hl h, eff_mode] at h1
  exact h1

theorem allE_same {t : ℕ} {a b : Fin k} (h : R.pos t a = R.pos t b) : R.allE t a = R.allE t b := by
  rw [R.allE_eq, R.allE_eq, h]

theorem notS_of_succ {t : ℕ} {i : Fin k} (h : ¬ R.IsSet (t + 1) i) : ¬ R.IsSet t i :=
  fun h' => h (R.set_step h').1

/-- **A leader after a round**: it was a leader, and it was the strongest leader of its node (and
took the new level) or no leader was strongest (and kept its level). -/
theorem L_step {t : ℕ} {i : Fin k} (h : (R.rc (t + 1) i).mode = .L) :
    (R.rc t i).mode = .L ∧
      ((amaxL (R.allE t i) = some (eff (R.lab i, R.rc t i)) ∧
        (R.rc (t + 1) i).lv = newLv (eff (R.lab i, R.rc t i)) (R.allE t i)) ∨
       (amaxL (R.allE t i) = none ∧ (R.rc (t + 1) i).lv = (R.rc t i).lv)) := by
  have hS : (eff (R.lab i, R.rc t i)).2.mode ≠ .S := by
    intro hs; rw [eff_mode] at hs
    have := (R.set_step hs).1
    unfold IsSet at this; rw [h] at this; cases this
  rw [R.rc_succ] at h ⊢
  obtain ⟨hL, hc⟩ := ruleCore_L hS h
  rw [eff_mode] at hL
  refine ⟨hL, ?_⟩
  rw [R.allE_def] at hc
  rcases hc with ⟨l, hl, h1, h2⟩ | ⟨h1, h2⟩
  · have := R.amax_self hl h1
    subst this
    exact Or.inl ⟨hl, h2⟩
  · exact Or.inr ⟨h1, by rw [h2, eff_lv']⟩

theorem notL_step {t : ℕ} {i : Fin k} (h : (R.rc t i).mode ≠ .L) :
    (R.rc (t + 1) i).mode ≠ .L := by
  rw [R.rc_succ]
  exact ruleCore_notL (by rw [eff_mode]; exact h)

theorem Z_step {t : ℕ} {i : Fin k} (h1 : ¬ R.IsSet (t + 1) i)
    (h2 : (R.rc (t + 1) i).mode ≠ .L) : (R.rc (t + 1) i).lv = (R.rc t i).lv := by
  have h0 := R.notS_of_succ h1
  have h1' := h1
  unfold IsSet at h1'
  rw [R.rc_succ] at h1' h2 ⊢
  rw [← eff_lv' (R.lab i, R.rc t i)]
  exact ruleCore_Z (by rw [eff_mode]; exact h0)
    (fun l hl hm => by
      rw [R.allE_def] at hl
      rw [eff_mode]; exact R.amax_mode hl hm) h1' h2

/-- The strongest leader of a node stays a leader and takes the new level. -/
theorem amax_next {t : ℕ} {b : Fin k} (hl : amaxL (R.allE t b) = some (eff (R.lab b, R.rc t b))) :
    (R.rc (t + 1) b).mode = .L ∧
      (R.rc (t + 1) b).lv = newLv (eff (R.lab b, R.rc t b)) (R.allE t b) := by
  have hL : (R.rc t b).mode = .L := R.amax_mode hl rfl
  rw [R.rc_succ]
  exact ruleCore_amax (by rw [R.allE_def]; exact hl) rfl (by rw [eff_mode]; exact hL)

/-- The level of a non-settled agent never decreases. -/
theorem lv_step {t : ℕ} {i : Fin k} (h : ¬ R.IsSet (t + 1) i) :
    (R.rc t i).lv ≤ (R.rc (t + 1) i).lv := by
  by_cases hL : (R.rc (t + 1) i).mode = .L
  · rcases (R.L_step hL).2 with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2, ← eff_lv' (R.lab i, R.rc t i)]; exact le_newLv _ _
    · omega
  · rw [R.Z_step h hL]

theorem lv_mono {t : ℕ} {i : Fin k} (h : ¬ R.IsSet t i) : ∀ s, s ≤ t → (R.rc s i).lv ≤ (R.rc t i).lv := by
  intro s hs
  induction t, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih => exact (ih (R.notS_of_succ h)).trans (R.lv_step h)

/-! ## Reached levels -/

/-- The agent `a` was a leader of level at least `j` at some round `≤ t`. -/
def Reached (j t : ℕ) (a : Fin k) : Prop := ∃ s, s ≤ t ∧ (R.rc s a).mode = .L ∧ j ≤ (R.rc s a).lv

theorem reached_mono {j t t' : ℕ} {a : Fin k} (h : R.Reached j t a) (ht : t ≤ t') :
    R.Reached j t' a := by
  obtain ⟨s, hs, h1, h2⟩ := h; exact ⟨s, hs.trans ht, h1, h2⟩

/-- A non-settled agent's level is a level it reached as a leader. -/
theorem reached_own : ∀ t i, ¬ R.IsSet t i → R.Reached (R.rc t i).lv t i := by
  intro t
  induction t with
  | zero =>
    intro i _
    refine ⟨0, le_rfl, ?_, le_rfl⟩
    rw [R.hinit i]
  | succ t ih =>
    intro i hi
    by_cases hL : (R.rc (t + 1) i).mode = .L
    · exact ⟨t + 1, le_rfl, hL, le_rfl⟩
    · rw [R.Z_step hi hL]
      exact R.reached_mono (ih i (R.notS_of_succ hi)) (Nat.le_succ t)

/-- Every level is a level some agent reached as a leader. -/
theorem reached_any : ∀ t i, ∃ b, R.Reached (R.rc t i).lv t b := by
  intro t
  induction t with
  | zero => intro i; exact ⟨i, 0, le_rfl, by rw [R.hinit i], le_rfl⟩
  | succ t ih =>
    intro i
    have hc := ruleCore_lv (deg := R.G.degree (R.pos t i)) (arr := IDDFS.rv R.G (R.pos t i))
      (me := eff (R.lab i, R.rc t i)) (O := (obsA R.lab (R.pos t) (R.rc t) i).map eff)
    rw [← R.rc_succ, R.allE_def] at hc
    rcases hc with h | ⟨l, hl, h⟩
    · rw [h, eff_lv']
      obtain ⟨b, hb⟩ := ih i
      exact ⟨b, R.reached_mono hb (Nat.le_succ t)⟩
    · obtain ⟨hm, -, -⟩ := amaxL_spec hl
      rw [R.allE_eq, R.mem_nodeE] at hm
      obtain ⟨b, hbp, rfl⟩ := hm
      have hlb : amaxL (R.allE t b) = some (eff (R.lab b, R.rc t b)) := by
        rw [R.allE_eq, hbp, ← R.allE_eq]; exact hl
      obtain ⟨h1, h2⟩ := R.amax_next hlb
      refine ⟨b, t + 1, le_rfl, h1, ?_⟩
      rw [h, h2, R.allE_same hbp]

/-! ## Victims and the halving of the reached sets -/

/-- The agents that reached level `j` by round `t`. -/
noncomputable def Rset (j t : ℕ) : Finset (Fin k) := Finset.univ.filter (fun a => R.Reached j t a)

/-- A **victim** of level `i` at round `t`: reached `i`, never `i + 1`, not a leader, and
shielded (settled, or with a non-settled agent of level `≥ i + 1` on its node). -/
def Vict (i t : ℕ) (z : Fin k) : Prop :=
  R.Reached i t z ∧ ¬ R.Reached (i + 1) t z ∧ (R.rc t z).mode ≠ .L ∧
    (R.IsSet t z ∨ ((R.rc t z).lv = i ∧
      ∃ y, y ≠ z ∧ R.pos t y = R.pos t z ∧ ¬ R.IsSet t y ∧ i + 1 ≤ (R.rc t y).lv))

theorem mem_allE {t : ℕ} {a c : Fin k} (h : R.pos t c = R.pos t a) :
    eff (R.lab c, R.rc t c) ∈ R.allE t a := by
  rw [R.allE_eq, R.mem_nodeE]; exact ⟨c, h, rfl⟩

/-- The strongest leader of a node is at least as strong as every agent of the node, in level. -/
theorem lv_le_amax {t : ℕ} {a c : Fin k} {l : ℕ × Rec} (hl : amaxL (R.allE t a) = some l)
    (h : R.pos t c = R.pos t a) : (R.rc t c).lv ≤ l.2.lv := by
  have hmax := (amaxL_spec hl).2.2 _ (R.mem_allE h)
  unfold Stronger at hmax
  simp only [eff_pair_lv] at hmax
  omega

/-- **Shielding is kept.** -/
theorem vict_step {i t : ℕ} {z : Fin k} (h : R.Vict i t z) : R.Vict i (t + 1) z := by
  obtain ⟨hr, hnr, hL, hsh⟩ := h
  refine ⟨R.reached_mono hr (Nat.le_succ t), ?_, R.notL_step hL, ?_⟩
  · rintro ⟨s, hs, h1, h2⟩
    rcases Nat.lt_or_ge s (t + 1) with hs' | hs'
    · exact hnr ⟨s, by omega, h1, h2⟩
    · rw [show s = t + 1 by omega] at h1; exact R.notL_step hL h1
  rcases hsh with hS | ⟨hlv, y, hyz, hyp, hyS, hyl⟩
  · exact Or.inl (R.set_step hS).1
  by_cases hzS : R.IsSet (t + 1) z
  · exact Or.inl hzS
  right
  have hz0 : ¬ R.IsSet t z := R.notS_of_succ hzS
  refine ⟨by rw [R.Z_step hzS (R.notL_step hL), hlv], ?_⟩
  by_cases hyS' : R.IsSet (t + 1) y
  · obtain ⟨l, hl, -, -, -⟩ := R.settles hyS hyS'
    obtain ⟨hm, -, -⟩ := amaxL_spec hl
    rw [R.allE_eq, R.mem_nodeE] at hm
    obtain ⟨b, hbp, rfl⟩ := hm
    have hlb : amaxL (R.allE t b) = some (eff (R.lab b, R.rc t b)) := by
      rw [R.allE_same hbp]; exact hl
    obtain ⟨hbL, hblv⟩ := R.amax_next hlb
    have hyb : (R.rc t y).lv ≤ (R.rc t b).lv := by
      have := R.lv_le_amax hl rfl
      simpa only [eff_pair_lv] using this
    have hb0 : ¬ R.IsSet t b := by
      intro hs; unfold IsSet at hs; rw [R.amax_mode hlb rfl] at hs; cases hs
    have hb1 : ¬ R.IsSet (t + 1) b := by
      intro hs; unfold IsSet at hs; rw [hbL] at hs; cases hs
    have hblv' : i + 1 ≤ (R.rc (t + 1) b).lv := by
      rw [hblv]; have := le_newLv (eff (R.lab b, R.rc t b)) (R.allE t b)
      simp only [eff_pair_lv] at this; omega
    refine ⟨b, ?_, R.cohesion hb0 hz0 (hbp.trans hyp), hb1, hblv'⟩
    rintro rfl
    have := R.Z_step hzS (R.notL_step hL)
    omega
  · exact ⟨y, hyz, R.cohesion hyS hz0 hyp, hyS', hyl.trans (R.lv_step hyS')⟩

/-- **A rise from `i` to `i + 1`** happens as the strongest leader of the node, with a victim. -/
theorem rise {i t : ℕ} {a : Fin k} (h1 : R.Reached (i + 1) (t + 1) a)
    (h2 : ¬ R.Reached (i + 1) t a) :
    ∃ z, z ≠ a ∧ R.pos t z = R.pos t a ∧ ¬ R.IsSet t z ∧ (R.rc t z).lv = i ∧
      amaxL (R.allE t a) = some (eff (R.lab a, R.rc t a)) ∧
      (R.rc (t + 1) a).mode = .L ∧ (R.rc (t + 1) a).lv = i + 1 ∧ (R.rc t a).lv = i := by
  obtain ⟨s, hs, hL, hlv⟩ := h1
  have hst : s = t + 1 := by
    by_contra hne; exact h2 ⟨s, by omega, hL, hlv⟩
  subst hst
  obtain ⟨hLt, hc⟩ := R.L_step hL
  have hlt : (R.rc t a).lv ≤ i := by
    by_contra hgt; exact h2 ⟨t, le_rfl, hLt, by omega⟩
  rcases hc with ⟨hamax, hnew⟩ | ⟨-, hsame⟩
  · rcases newLv_cases (eff (R.lab a, R.rc t a)) (R.allE t a) with he | ⟨he, z, hz, hz1, hz2, hz3⟩
    · simp only [eff_pair_lv] at he; omega
    · simp only [eff_pair_lv] at he hz3
      rw [R.allE_eq, R.mem_nodeE] at hz
      obtain ⟨c, hcp, rfl⟩ := hz
      rw [eff_mode] at hz2
      simp only [eff_pair_lv] at hz3
      refine ⟨c, fun h => hz1 (by rw [h]), hcp, hz2, by omega, hamax, hL, by omega, by omega⟩
  · omega

/-- A non-strongest agent of a node does not become a leader. -/
theorem notL_of_amax {t : ℕ} {a z : Fin k} (hza : z ≠ a) (hp : R.pos t z = R.pos t a)
    (hamax : amaxL (R.allE t a) = some (eff (R.lab a, R.rc t a))) :
    (R.rc (t + 1) z).mode ≠ .L := by
  intro hL
  rcases (R.L_step hL).2 with ⟨h, -⟩ | ⟨h, -⟩
  · rw [R.allE_same hp, hamax] at h
    have := congrArg Prod.fst (Option.some.inj h)
    exact hza (R.hlab this.symm)
  · rw [R.allE_same hp, hamax] at h; cases h

theorem new_vict {i t : ℕ} {a z : Fin k} (hza : z ≠ a) (hp : R.pos t z = R.pos t a)
    (hz0 : ¬ R.IsSet t z) (hzl : (R.rc t z).lv = i)
    (hamax : amaxL (R.allE t a) = some (eff (R.lab a, R.rc t a)))
    (haL : (R.rc (t + 1) a).mode = .L) (halv : (R.rc (t + 1) a).lv = i + 1) :
    R.Vict i (t + 1) z := by
  have hnL := R.notL_of_amax hza hp hamax
  refine ⟨R.reached_mono (hzl ▸ R.reached_own t z hz0) (Nat.le_succ t), ?_, hnL, ?_⟩
  · rintro ⟨s, hs, h1, h2⟩
    rcases Nat.lt_or_ge s (t + 1) with hs' | hs'
    · have := R.lv_mono hz0 s (by omega); omega
    · rw [show s = t + 1 by omega] at h1; exact hnL h1
  by_cases hzS : R.IsSet (t + 1) z
  · exact Or.inl hzS
  right
  have ha0 : ¬ R.IsSet t a := by
    intro hs; unfold IsSet at hs; rw [R.amax_mode hamax rfl] at hs; cases hs
  have ha1 : ¬ R.IsSet (t + 1) a := by
    intro hs; unfold IsSet at hs; rw [haL] at hs; cases hs
  refine ⟨by rw [R.Z_step hzS hnL, hzl], a, Ne.symm hza, R.cohesion ha0 hz0 hp.symm, ha1,
    by omega⟩

/-- **The victim invariant**: some set of victims of level `i` is as large as the set of agents
that reached `i + 1`. -/
theorem vic_exists (i : ℕ) : ∀ t, ∃ Vic : Finset (Fin k), (∀ z ∈ Vic, R.Vict i t z) ∧
    (R.Rset (i + 1) t).card ≤ Vic.card := by
  intro t
  induction t with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    have : R.Rset (i + 1) 0 = ∅ := by
      ext a
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨s, hs, -, h2⟩
      rw [show s = 0 by omega, R.hinit a] at h2
      simp at h2
    simp [this]
  | succ t ih =>
    obtain ⟨Vic, hV, hc⟩ := ih
    classical
    let N := R.Rset (i + 1) (t + 1) \ R.Rset (i + 1) t
    have hN : ∀ a ∈ N, ∃ z, z ≠ a ∧ R.pos t z = R.pos t a ∧ ¬ R.IsSet t z ∧ (R.rc t z).lv = i ∧
        amaxL (R.allE t a) = some (eff (R.lab a, R.rc t a)) ∧
        (R.rc (t + 1) a).mode = .L ∧ (R.rc (t + 1) a).lv = i + 1 ∧ (R.rc t a).lv = i := by
      intro a ha
      simp only [N, Rset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact R.rise ha.1 ha.2
    by_cases hk : Nonempty (Fin k)
    swap
    · refine ⟨∅, by simp, ?_⟩
      have : R.Rset (i + 1) (t + 1) = ∅ := by
        ext a; exact absurd ⟨a⟩ hk
      simp [this]
    choose! vf hvf using hN
    refine ⟨Vic ∪ N.image vf, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact R.vict_step (hV z hz)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hvf a ha
        exact R.new_vict h1 h2 h3 h4 h5 h6 h7
    · have hinj : Set.InjOn vf N := by
        intro a ha b hb hab
        obtain ⟨-, h2a, -, -, h5a, -, -, -⟩ := hvf a ha
        obtain ⟨-, h2b, -, -, h5b, -, -, -⟩ := hvf b hb
        have hpab : R.pos t a = R.pos t b := by rw [← h2a, ← h2b, hab]
        rw [R.allE_same hpab, h5b] at h5a
        have := congrArg Prod.fst (Option.some.inj h5a)
        exact R.hlab this.symm
      have hdisj : Disjoint Vic (N.image vf) := by
        rw [Finset.disjoint_left]
        intro z hzV hzI
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hzI
        obtain ⟨-, h2, h3, h4, h5, -, -, h8⟩ := hvf a ha
        obtain ⟨-, -, -, hsh⟩ := hV _ hzV
        rcases hsh with hS | ⟨-, y, -, hyp, -, hyl⟩
        · exact h3 hS
        · have := R.lv_le_amax h5 (hyp.trans h2)
          simp only [eff_pair_lv] at this
          omega
      have hsub : R.Rset (i + 1) (t + 1) ⊆ R.Rset (i + 1) t ∪ N := by
        intro a ha
        by_cases h : a ∈ R.Rset (i + 1) t
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ha, h⟩)
      calc (R.Rset (i + 1) (t + 1)).card ≤ (R.Rset (i + 1) t ∪ N).card := Finset.card_le_card hsub
        _ ≤ (R.Rset (i + 1) t).card + N.card := Finset.card_union_le _ _
        _ ≤ Vic.card + (N.image vf).card := by rw [Finset.card_image_of_injOn hinj]; omega
        _ = (Vic ∪ N.image vf).card := (Finset.card_union_of_disjoint hdisj).symm

/-- **Halving**: `2 |R (i+1) t| ≤ |R i t|`. -/
theorem halve (i t : ℕ) : 2 * (R.Rset (i + 1) t).card ≤ (R.Rset i t).card := by
  obtain ⟨Vic, hV, hc⟩ := R.vic_exists i t
  have h1 : Vic ⊆ R.Rset i t := fun z hz => by
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hV z hz).1
  have h2 : R.Rset (i + 1) t ⊆ R.Rset i t := fun a ha => by
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨s, hs, h1, h2⟩ := ha; exact ⟨s, hs, h1, by omega⟩
  have hd : Disjoint Vic (R.Rset (i + 1) t) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
    exact (hV z hz).2.1 hz'
  have := Finset.card_le_card (Finset.union_subset h1 h2)
  rw [Finset.card_union_of_disjoint hd] at this
  omega

theorem pow_card (i t : ℕ) : 2 ^ i * (R.Rset i t).card ≤ k := by
  induction i with
  | zero => simpa using (Finset.card_le_univ (R.Rset 0 t)).trans (by simp)
  | succ i ih =>
    have := R.halve i t
    calc 2 ^ (i + 1) * (R.Rset (i + 1) t).card = 2 ^ i * (2 * (R.Rset (i + 1) t).card) := by ring
      _ ≤ 2 ^ i * (R.Rset i t).card := Nat.mul_le_mul_left _ this
      _ ≤ k := ih

/-- **The level bound**: every level is at most `log₂ k` (`2 ^ lv ≤ k`). -/
theorem two_pow_lv_le (t : ℕ) (a : Fin k) : 2 ^ (R.rc t a).lv ≤ k := by
  obtain ⟨b, hb⟩ := R.reached_any t a
  have hmem : b ∈ R.Rset (R.rc t a).lv t := by
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hb
  have h1 : 1 ≤ (R.Rset (R.rc t a).lv t).card := Finset.card_pos.2 ⟨b, hmem⟩
  have := R.pow_card (R.rc t a).lv t
  calc 2 ^ (R.rc t a).lv = 2 ^ (R.rc t a).lv * 1 := by ring
    _ ≤ 2 ^ (R.rc t a).lv * (R.Rset (R.rc t a).lv t).card := Nat.mul_le_mul_left _ h1
    _ ≤ k := this

/-- **The register of every agent has at most `8 size (k + D + 4)` bits.** -/
theorem reg_size (t : ℕ) (a : Fin k) : Nat.size (enc (R.rc t a)) ≤ 8 * Nat.size (k + D + 4) := by
  apply size_enc_le
  have hF := R.fields t a
  have hlv : (R.rc t a).lv < k :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (R.two_pow_lv_le t a)
  have hm : (R.rc t a).mode.code ≤ 2 := by cases (R.rc t a).mode <;> simp [Mode.code]
  have hp : CoverDFS.oe (R.rc t a).port ≤ D + 1 := by
    cases h : (R.rc t a).port with
    | none => simp [CoverDFS.oe]
    | some p => have := hF.4 p h; simp [CoverDFS.oe]; omega
  have hq : CoverDFS.oe (R.rc t a).pin ≤ D + 1 := by
    cases h : (R.rc t a).pin with
    | none => simp [CoverDFS.oe]
    | some p => have := hF.5 p h; simp [CoverDFS.oe]; omega
  exact ⟨by omega, by have := hF.2; omega, by omega, by have := hF.1; omega,
    by have := hF.3; omega, by omega, by omega⟩

end ARun

end MobilityMatters.Survey.Dispersion.Asvl
